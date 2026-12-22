/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Block Summation, Gauss' Digamma Multiplication Formula, and Balanced Rational-Block Series

This module develops four interconnected tools for block summation, the digamma function `ψ`,
and conditionally convergent rational series:

1. **Block summation & convergence equivalence**: finite block decomposition
   `Finset.sum_range_mul_eq_sum_sum_digamma_multiplication`, index-shift identity
   `Finset.sum_Icc_one_eq_sum_range`,
   the equivalence `Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks` in topological
   abelian groups when terms tend to zero, its `HasSum` corollary
   `Filter.tendsto_sum_range_of_hasSum_blocks`, `Filter.tendsto_sum_Icc_one_iff_tendsto_sum_range`,
   and the sharpness witness `Real.not_tendsto_sum_range_neg_one_pow_despite_blocks`.
2. **Arithmetic-progression harmonic sums, shifted digamma asymptotics, and Gauss multiplication**:
   `Real.sum_range_inv_mul_add`, `Real.sum_range_inv_mul_add_of_pos`,
   `Real.sum_range_one_div_mul_add`, `Real.sum_range_one_div_mul_add_of_pos`,
   `Real.tendsto_digamma_add_sub_log`, `Real.tendsto_digamma_nat_add_sub_log`,
   `Complex.sum_range_digamma_add_div`, `Real.sum_range_digamma_add_div`,
   `Real.sum_range_digamma_add_div_of_pos`, base cases `Real.sum_range_digamma_add_div_one` and
   `Real.sum_range_digamma_add_div_two`, and the alternating arithmetic-progression identity
   `Real.sum_range_two_mul_alternating_digamma`.
3. **Balanced rational-block series**: absolute summability `Real.summable_abs_ratBlock_series`,
   partial-sum limit `Real.tendsto_sum_range_ratBlock_series`, unconditional evaluation
   `Real.hasSum_ratBlock_series`, and the unbalanced divergence witness
   `Real.not_summable_ratBlock_unbalanced`.
4. **Alternating harmonic series & alternating digamma evaluation**:
   `Real.tendsto_sum_range_alternatingHarmonic`, `Real.tendsto_sum_Icc_alternatingHarmonic`, and
   `Real.sum_Icc_alternating_digamma_eq_log_two`.

## Main declarations

* `Finset.sum_range_mul_eq_sum_sum_digamma_multiplication`, `Finset.sum_Icc_one_eq_sum_range`:
  finite block splitting and `Icc 1 N` to `range N` reindexing.
* `Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks`,
  `Filter.tendsto_sum_range_of_hasSum_blocks`, `Filter.tendsto_sum_Icc_one_iff_tendsto_sum_range`:
  block convergence equivalence in topological additive groups.
* `Real.not_tendsto_sum_range_neg_one_pow_despite_blocks`: sharpness witness for `a i = (-1) ^ i`.
* `Real.sum_range_inv_mul_add`, `Real.sum_range_inv_mul_add_of_pos`,
  `Real.sum_range_one_div_mul_add`, `Real.sum_range_one_div_mul_add_of_pos`: arithmetic-progression
  harmonic sums via `Real.digamma`.
* `Real.tendsto_digamma_add_sub_log`, `Real.tendsto_digamma_nat_add_sub_log`: shifted digamma
  logarithmic asymptotics.
* `Complex.sum_range_digamma_add_div`, `Real.sum_range_digamma_add_div`,
  `Real.sum_range_digamma_add_div_of_pos`, `Real.sum_range_digamma_add_div_one`,
  `Real.sum_range_digamma_add_div_two`, `Real.sum_range_two_mul_alternating_digamma`: Gauss'
  digamma multiplication formula, base cases, and alternating specialization.
* `Real.summable_abs_ratBlock_series`, `Real.tendsto_sum_range_ratBlock_series`,
  `Real.hasSum_ratBlock_series`, `Real.not_summable_ratBlock_unbalanced`: balanced rational-block
  series convergence, evaluation, and unbalanced divergence witness.
* `Real.tendsto_sum_range_alternatingHarmonic`, `Real.tendsto_sum_Icc_alternatingHarmonic`,
  `Real.sum_Icc_alternating_digamma_eq_log_two`: alternating harmonic limit `log 2` and finite
  alternating digamma evaluation.

## References

* Maxim Gilula, *A Class of Simple Rearrangements of the Alternating Harmonic Series*,
  arXiv:2107.01364 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

/-! ### 1. Block Summation and Convergence Equivalence -/

namespace Finset

/-- Partition a finite sum over `Finset.range (m * n)` into `m` consecutive blocks of length
`n`. -/
theorem sum_range_mul_eq_sum_sum_digamma_multiplication {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m n : ℕ) :
    ∑ i ∈ Finset.range (m * n), f i =
      ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, f (n * k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_comm m n]

/-- Shift a finite sum over `Finset.Icc 1 N` to a sum over `Finset.range N`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ i ∈ Finset.range N, f (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm]

end Finset

namespace Filter

private lemma tendsto_mul_const_nat_atTop {n : ℕ} (hn : 0 < n) :
    Tendsto (fun M : ℕ ↦ M * n) atTop atTop :=
  tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_right M hn) tendsto_id

/-- In a topological abelian group, if `a i → 0`, then the partial sums `∑ i < N, a i` converge
to `L` if and only if the `n`-blocked partial sums `∑ k < M, ∑ j < n, a (n * k + j)` converge to
`L`, for any fixed `n > 0`. -/
theorem tendsto_sum_range_iff_tendsto_sum_range_blocks {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {a : ℕ → E} (ha : Tendsto a atTop (𝓝 0))
    {n : ℕ} (hn : 0 < n) {L : E} :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i) atTop (𝓝 L) ↔
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range n, a (n * k + j))
        atTop (𝓝 L) := by
  constructor
  · intro hS
    have hmul := hS.comp (tendsto_mul_const_nat_atTop hn)
    refine hmul.congr fun M ↦ ?_
    exact Finset.sum_range_mul_eq_sum_sum_digamma_multiplication a M n
  · intro hB
    have hq : Tendsto (fun N : ℕ ↦ N / n) atTop atTop :=
      Nat.tendsto_div_const_atTop hn.ne'
    have hmain : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range (N / n), ∑ j ∈ Finset.range n, a (n * k + j))
        atTop (𝓝 L) := hB.comp hq
    have hrem_fixed : ∀ r ∈ Finset.range n,
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range r, a (n * (N / n) + j)) atTop (𝓝 0) := by
      intro r _
      have hterm : ∀ j ∈ Finset.range r,
          Tendsto (fun N : ℕ ↦ a (n * (N / n) + j)) atTop (𝓝 0) := by
        intro j _
        refine ha.comp ?_
        have hmul : Tendsto (fun N : ℕ ↦ n * (N / n)) atTop atTop :=
          tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left (N / n) hn) hq
        exact tendsto_atTop_mono (fun N ↦ Nat.le_add_right (n * (N / n)) j) hmul
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range r) hterm
    have hrem : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N % n), a (n * (N / n) + j))
        atTop (𝓝 0) := by
      rw [tendsto_iff_eventually]
      intro p hp
      have hall : ∀ᶠ N in atTop, ∀ r ∈ Finset.range n,
          p (∑ j ∈ Finset.range r, a (n * (N / n) + j)) :=
        (Filter.eventually_all_finset (Finset.range n)).mpr
          fun r hr ↦ (tendsto_iff_eventually.mp (hrem_fixed r hr)) hp
      filter_upwards [hall] with N hN
      exact hN (N % n) (Finset.mem_range.mpr (Nat.mod_lt N hn))
    have hsum := hmain.add hrem
    rw [add_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    have hdiv : (N / n) * n + N % n = N := by
      rw [mul_comm, Nat.div_add_mod]
    conv_rhs => rw [← hdiv]
    rw [Finset.sum_range_add, Finset.sum_range_mul_eq_sum_sum_digamma_multiplication,
      mul_comm (N / n) n]

/-- If `a i → 0` in a topological abelian group and the `n`-blocked series has unconditional sum
`L` (`n > 0`), then the unblocked partial sums `∑ i < N, a i` converge to `L`. -/
theorem tendsto_sum_range_of_hasSum_blocks {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {a : ℕ → E} (ha : Tendsto a atTop (𝓝 0)) {n : ℕ} (hn : 0 < n)
    {L : E} (hsum : HasSum (fun k ↦ ∑ j ∈ Finset.range n, a (n * k + j)) L) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i) atTop (𝓝 L) :=
  (tendsto_sum_range_iff_tendsto_sum_range_blocks ha hn).mpr hsum.tendsto_sum_nat

/-- Convergence of partial sums over `Finset.Icc 1 N` is equivalent to convergence of shifted
partial sums over `Finset.range N`. -/
theorem tendsto_sum_Icc_one_iff_tendsto_sum_range {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {f : ℕ → E} {L : E} :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, f i) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f (i + 1)) atTop (𝓝 L) := by
  simp_rw [Finset.sum_Icc_one_eq_sum_range]

end Filter

namespace Real

/-- Sharpness witness for `Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks`: the sequence
`a i = (-1) ^ i` has identically zero blocks of length `2` (hence `HasSum ... 0`), yet its
unblocked partial sums do not converge to any real limit. -/
theorem not_tendsto_sum_range_neg_one_pow_despite_blocks :
    (∀ k : ℕ, ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (2 * k + j) = 0) ∧
      HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (2 * k + j)) 0 ∧
      ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i) atTop (𝓝 L) := by
  have hzero : ∀ k : ℕ, ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (2 * k + j) = 0 := by
    intro k
    simp [Finset.sum_range_succ, pow_add, pow_mul]
  refine ⟨hzero, ?_, ?_⟩
  · simpa only [hzero] using hasSum_zero
  · rintro ⟨L, hL⟩
    have heven : Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (2 * M), (-1 : ℝ) ^ i) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M (by norm_num)) tendsto_id)
    have hodd : Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ i) atTop
        (𝓝 L) :=
      hL.comp (tendsto_atTop_mono (fun M ↦ by dsimp; omega) tendsto_id)
    have heven_val : ∀ M : ℕ, ∑ i ∈ Finset.range (2 * M), (-1 : ℝ) ^ i = 0 := by
      intro M
      rw [mul_comm, Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
      simp [hzero]
    have hodd_val : ∀ M : ℕ, ∑ i ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ i = 1 := by
      intro M
      rw [Finset.sum_range_succ, heven_val M, zero_add, pow_mul]
      norm_num
    have hL0 : L = 0 := tendsto_nhds_unique heven (by simp [heven_val])
    have hL1 : L = 1 := tendsto_nhds_unique hodd (by simp [hodd_val])
    linarith

end Real

/-! ### 2. Arithmetic-Progression Harmonic Sums, Asymptotics, and Gauss Multiplication -/

namespace Real

private lemma ne_neg_nat_of_add_nat_ne_zero {x : ℝ} (hreg : ∀ k : ℕ, x + k ≠ 0) :
    ∀ k : ℕ, x ≠ -(k : ℝ) := by
  intro k hk
  exact hreg k (by linear_combination hk)

/-- Finite arithmetic-progression reciprocal sum in terms of `Real.digamma`, for regular
parameters `a ≠ 0` and `∀ k : ℕ, b / a + k ≠ 0`. -/
theorem sum_range_inv_mul_add {a b : ℝ} (ha : a ≠ 0) (hreg : ∀ k : ℕ, b / a + k ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a * k + b)⁻¹ = (digamma (b / a + N) - digamma (b / a)) / a := by
  rw [digamma_apply_add_nat (ne_neg_nat_of_add_nat_ne_zero hreg) N, add_sub_cancel_left,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : b / a + k ≠ 0 := hreg k
  field_simp
  ring

/-- Finite arithmetic-progression reciprocal sum in terms of `Real.digamma` for positive
parameters `0 < a` and `0 < b`. -/
theorem sum_range_inv_mul_add_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a * k + b)⁻¹ = (digamma (b / a + N) - digamma (b / a)) / a :=
  sum_range_inv_mul_add ha.ne' (fun k ↦ by positivity) N

/-- Finite arithmetic-progression reciprocal sum (`1 / (a * k + b)` form) via `Real.digamma`,
for regular parameters `a ≠ 0` and `∀ k : ℕ, b / a + k ≠ 0`. -/
theorem sum_range_one_div_mul_add {a b : ℝ} (ha : a ≠ 0) (hreg : ∀ k : ℕ, b / a + k ≠ 0)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (a * k + b) = (digamma (b / a + N) - digamma (b / a)) / a := by
  simp_rw [one_div]
  exact sum_range_inv_mul_add ha hreg N

/-- Finite arithmetic-progression reciprocal sum (`1 / (a * k + b)` form) via `Real.digamma`
for positive parameters `0 < a` and `0 < b`. -/
theorem sum_range_one_div_mul_add_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (a * k + b) = (digamma (b / a + N) - digamma (b / a)) / a :=
  sum_range_one_div_mul_add ha.ne' (fun k ↦ by positivity) N

/-- Shifted real digamma asymptotic: `Real.digamma (x + s) - Real.log x → 0` as `x → ∞` for any
real shift `s`. -/
theorem tendsto_digamma_add_sub_log (s : ℝ) :
    Tendsto (fun x : ℝ ↦ digamma (x + s) - log x) atTop (𝓝 0) := by
  have hxs : Tendsto (fun x : ℝ ↦ x + s) atTop atTop :=
    tendsto_atTop_add_const_right atTop s tendsto_id
  have hdiff : Tendsto (fun x : ℝ ↦ digamma (x + s) - log (x + s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp hxs)
    filter_upwards [hxs.eventually_gt_atTop 0] with x hx
    simpa only [Function.comp_apply, one_div] using abs_digamma_sub_log_le hx
  have hcomb := hdiff.add (tendsto_log_comp_add_sub_log s)
  rw [add_zero] at hcomb
  refine hcomb.congr fun x ↦ ?_
  ring

/-- Natural-number shifted real digamma asymptotic: `Real.digamma (N + s) - Real.log N → 0` as
`N → ∞` for any real shift `s`. -/
theorem tendsto_digamma_nat_add_sub_log (s : ℝ) :
    Tendsto (fun N : ℕ ↦ digamma ((N : ℝ) + s) - log N) atTop (𝓝 0) :=
  (tendsto_digamma_add_sub_log s).comp tendsto_natCast_atTop_atTop

end Real

namespace Complex

private lemma nonpole_add_div_of_mul {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ∀ k : ℕ, (m : ℂ) * z + k ≠ 0) (j : ℕ) :
    ∀ k : ℕ, z + (j : ℂ) / m ≠ -(k : ℂ) := by
  intro k hk
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (m : ℂ) * (z + (j : ℂ) / m) = (m : ℂ) * -(k : ℂ) := by rw [hk]
  field_simp at h1
  apply hz (j + m * k)
  push_cast
  linear_combination h1

private lemma nonpole_mul {m : ℕ} {z : ℂ} (hz : ∀ k : ℕ, (m : ℂ) * z + k ≠ 0) :
    ∀ k : ℕ, (m : ℂ) * z ≠ -(k : ℂ) := by
  intro k hk
  exact hz k (by linear_combination hk)

private lemma tendsto_harmonic_mul_sub_harmonic {m : ℕ} (hm : 0 < m) :
    Tendsto (fun M : ℕ ↦ ((harmonic (M * m) : ℚ) : ℝ) - ((harmonic M : ℚ) : ℝ))
      atTop (𝓝 (Real.log m)) := by
  have hm_top : Tendsto (fun M : ℕ ↦ M * m) atTop atTop :=
    Filter.tendsto_mul_const_nat_atTop hm
  have h1 : Tendsto (fun M : ℕ ↦ ((harmonic (M * m) : ℚ) : ℝ) - Real.log (M * m : ℕ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp hm_top
  have h2 : Tendsto (fun M : ℕ ↦ ((harmonic M : ℚ) : ℝ) - Real.log M)
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hsub := (h1.sub h2).add_const (Real.log m)
  rw [sub_self, zero_add] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Nat.cast_mul, Real.log_mul hM_pos.ne' hm_pos.ne']
  ring

/-- **Gauss' digamma multiplication formula** on `ℂ`: for every `m > 0` and every `z : ℂ` with
`m * z ∉ -ℕ`, `∑ j < m, ψ(z + j / m) = m * (ψ(m * z) - log m)`. -/
theorem sum_range_digamma_add_div {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ∀ k : ℕ, (m : ℂ) * z + k ≠ 0) :
    ∑ j ∈ Finset.range m, digamma (z + (j : ℂ) / m) =
      (m : ℂ) * (digamma (m * z) - log m) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hA_term : ∀ j ∈ Finset.range m,
      Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (1 / ((k : ℂ) + 1) - 1 / (z + (j : ℂ) / m + k)))
        atTop (𝓝 (digamma (z + (j : ℂ) / m) + Real.eulerMascheroniConstant)) := by
    intro j _
    have hsum := (summable_gaussSeries (z + (j : ℂ) / m)).hasSum.tendsto_sum_nat
    have heq := digamma_eq_gaussSeries (nonpole_add_div_of_mul hm hz j)
    rw [show digamma (z + (j : ℂ) / m) + Real.eulerMascheroniConstant =
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + (j : ℂ) / m + n)) by rw [heq]; ring]
    exact hsum
  have hA : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range m,
        (1 / ((k : ℂ) + 1) - 1 / (z + (j : ℂ) / m + k)))
      atTop (𝓝 (∑ j ∈ Finset.range m,
        (digamma (z + (j : ℂ) / m) + Real.eulerMascheroniConstant))) := by
    have hsum := tendsto_finsetSum (Finset.range m) hA_term
    refine hsum.congr fun M ↦ ?_
    exact Finset.sum_comm
  have hB_base : Tendsto
      (fun N : ℕ ↦ (m : ℂ) * ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / ((m : ℂ) * z + n)))
      atTop (𝓝 ((m : ℂ) * (digamma (m * z) + Real.eulerMascheroniConstant))) := by
    refine tendsto_const_nhds.mul ?_
    have hsum := (summable_gaussSeries ((m : ℂ) * z)).hasSum.tendsto_sum_nat
    have heq := digamma_eq_gaussSeries (nonpole_mul hz)
    rw [show digamma ((m : ℂ) * z) + Real.eulerMascheroniConstant =
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((m : ℂ) * z + n)) by rw [heq]; ring]
    exact hsum
  have hB : Tendsto
      (fun M : ℕ ↦ (m : ℂ) * ∑ n ∈ Finset.range (M * m),
        (1 / ((n : ℂ) + 1) - 1 / ((m : ℂ) * z + n)))
      atTop (𝓝 ((m : ℂ) * (digamma (m * z) + Real.eulerMascheroniConstant))) :=
    hB_base.comp (Filter.tendsto_mul_const_nat_atTop hm)
  have hdiff_eq : ∀ M : ℕ,
      (m : ℂ) * ∑ n ∈ Finset.range (M * m), (1 / ((n : ℂ) + 1) - 1 / ((m : ℂ) * z + n)) -
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range m,
          (1 / ((k : ℂ) + 1) - 1 / (z + (j : ℂ) / m + k)) =
      (m : ℂ) * ((((harmonic (M * m) : ℚ) : ℝ) - ((harmonic M : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro M
    rw [Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
    simp_rw [Finset.sum_sub_distrib]
    have hcancel : (m : ℂ) * ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range m,
          (1 / ((m : ℂ) * z + ↑(m * k + j))) =
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range m, (1 / (z + (j : ℂ) / m + k)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hden : z + (j : ℂ) / m + k ≠ 0 := by
        intro hk
        exact nonpole_add_div_of_mul hm hz j k (by linear_combination hk)
      have hden' : (m : ℂ) * z + ↑(m * k + j) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hz (m * k + j)
      push_cast
      field_simp
      ring
    have hharm1 : (m : ℂ) * ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range m,
          (1 / ((↑(m * k + j) : ℂ) + 1)) =
        (m : ℂ) * (((harmonic (M * m) : ℚ) : ℝ) : ℂ) := by
      rw [← Finset.sum_range_mul_eq_sum_sum_digamma_multiplication
        (fun n ↦ 1 / ((n : ℂ) + 1)) M m, harmonic]
      push_cast [one_div]
      rfl
    have hharm2 : ∑ k ∈ Finset.range M, ∑ _j ∈ Finset.range m, (1 / ((k : ℂ) + 1)) =
        (m : ℂ) * (((harmonic M : ℚ) : ℝ) : ℂ) := by
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum, harmonic]
      push_cast [one_div]
      rfl
    rw [mul_sub, hcancel, hharm1, hharm2]
    push_cast
    ring
  have hdiff_lim : Tendsto
      (fun M : ℕ ↦
        (m : ℂ) * ∑ n ∈ Finset.range (M * m), (1 / ((n : ℂ) + 1) - 1 / ((m : ℂ) * z + n)) -
          ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range m,
            (1 / ((k : ℂ) + 1) - 1 / (z + (j : ℂ) / m + k)))
      atTop (𝓝 ((m : ℂ) * log m)) := by
    simp_rw [hdiff_eq]
    have hR := continuous_ofReal.continuousAt.tendsto.comp (tendsto_harmonic_mul_sub_harmonic hm)
    have hC := hR.const_mul (m : ℂ)
    rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg m)]
    exact hC.congr fun M ↦ rfl
  have hlim_eq := tendsto_nhds_unique (hB.sub hA) hdiff_lim
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlim_eq
  linear_combination -hlim_eq

end Complex

namespace Real

/-- **Gauss' digamma multiplication formula** on `ℝ`: for every `m > 0` and every `x : ℝ` with
`m * x ∉ -ℕ`, `∑ j < m, ψ(x + j / m) = m * (ψ(m * x) - log m)`. -/
theorem sum_range_digamma_add_div {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : ∀ k : ℕ, (m : ℝ) * x + k ≠ 0) :
    ∑ j ∈ Finset.range m, digamma (x + (j : ℝ) / m) = (m : ℝ) * (digamma (m * x) - log m) := by
  apply Complex.ofReal_injective
  have hxC : ∀ k : ℕ, (m : ℂ) * (x : ℂ) + k ≠ 0 := by
    intro k hk
    exact hx k (by exact_mod_cast hk)
  have hC := Complex.sum_range_digamma_add_div hm hxC
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    ← Complex.digamma_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_log (Nat.cast_nonneg m), Complex.ofReal_natCast]
  simpa only [← Complex.digamma_ofReal, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_natCast] using hC

/-- **Gauss' digamma multiplication formula** on `(0, ∞)`. -/
theorem sum_range_digamma_add_div_of_pos {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ Finset.range m, digamma (x + (j : ℝ) / m) = (m : ℝ) * (digamma (m * x) - log m) :=
  sum_range_digamma_add_div hm (fun k ↦ by positivity)

/-- Base-case witness `m = 1` of Gauss' digamma multiplication formula. -/
theorem sum_range_digamma_add_div_one (x : ℝ) :
    ∑ j ∈ Finset.range 1, digamma (x + (j : ℝ) / 1) = (1 : ℝ) * (digamma (1 * x) - log 1) := by
  simp

/-- Base-case witness `m = 2` (Legendre's duplication formula for real digamma). -/
theorem sum_range_digamma_add_div_two {x : ℝ} (hx : 0 < x) :
    digamma x + digamma (x + 1 / 2) = 2 * (digamma (2 * x) - log 2) := by
  have h := sum_range_digamma_add_div_of_pos (by norm_num : 0 < 2) hx
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa using h

/-- Alternating arithmetic-progression digamma sum over `2 * M` nodes, obtained by splitting even
and odd indices and applying Gauss' digamma multiplication formula of order `M`. -/
theorem sum_range_two_mul_alternating_digamma {M : ℕ} (hM : 0 < M) (s : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ (n * s) * digamma ((n + α) / (2 * M)) =
      (M : ℝ) * (digamma (α / 2) + (-1 : ℝ) ^ s * digamma ((α + 1) / 2) -
        (1 + (-1 : ℝ) ^ s) * log M) := by
  rw [mul_comm 2 M, Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
  have hsplit : ∀ k : ℕ,
      ∑ j ∈ Finset.range 2,
          (-1 : ℝ) ^ ((2 * k + j) * s) * digamma (((2 * k + j : ℕ) + α) / (2 * M)) =
        digamma (α / (2 * M) + (k : ℝ) / M) +
          (-1 : ℝ) ^ s * digamma ((α + 1) / (2 * M) + (k : ℝ) / M) := by
    intro k
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hpow_even : (-1 : ℝ) ^ ((2 * k + 0) * s) = 1 := by
      rw [add_zero, mul_right_comm, mul_assoc, pow_mul]
      norm_num
    have hpow_odd : (-1 : ℝ) ^ ((2 * k + 1) * s) = (-1 : ℝ) ^ s := by
      rw [add_mul, one_mul, pow_add, mul_right_comm, mul_assoc, pow_mul]
      norm_num
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have ha1 : (((2 * k + 0 : ℕ) : ℝ) + α) / (2 * (M : ℝ)) =
        α / (2 * (M : ℝ)) + (k : ℝ) / M := by
      push_cast
      field_simp
      ring
    have ha2 : (((2 * k + 1 : ℕ) : ℝ) + α) / (2 * (M : ℝ)) =
        (α + 1) / (2 * (M : ℝ)) + (k : ℝ) / M := by
      push_cast
      field_simp
      ring
    rw [hpow_even, hpow_odd, one_mul, ha1, ha2]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_range_digamma_add_div_of_pos hM (show 0 < α / (2 * M) by positivity)
  have h2 := sum_range_digamma_add_div_of_pos hM (show 0 < (α + 1) / (2 * M) by positivity)
  have hm0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [show (M : ℝ) * (α / (2 * M)) = α / 2 by field_simp] at h1
  rw [show (M : ℝ) * ((α + 1) / (2 * M)) = (α + 1) / 2 by field_simp] at h2
  rw [h1, h2]
  ring

/-! ### 3. Balanced Rational-Block Series -/

/-- Absolute summability of balanced rational-block series: when `a i > 0`, `b i > 0`, and
`∑ i, c i / a i = 0`, the blocks `∑ i, c i / (a i * k + b i)` are absolutely summable over
`k : ℕ`. -/
theorem summable_abs_ratBlock_series {ι : Type*} [Fintype ι] {a b c : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∑ i : ι, c i / a i = 0) :
    Summable (fun k : ℕ ↦ |∑ i : ι, c i / (a i * k + b i)|) := by
  let C : ℝ := ∑ i : ι, |c i| * b i / a i ^ 2
  have hmaj : Summable (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hp1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hp1.mul_left C
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hmaj
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub0 : ∑ i : ι, c i / (a i * ((k + 1 : ℕ) : ℝ)) = 0 := by
    have heq : ∀ i : ι, c i / (a i * ((k + 1 : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ)⁻¹ * (c i / a i) := by
      intro i
      ring
    simp_rw [heq, ← Finset.mul_sum, hc, mul_zero]
  have hdiff : ∑ i : ι, c i / (a i * ((k + 1 : ℕ) : ℝ) + b i) =
      ∑ i : ι, (c i / (a i * ((k + 1 : ℕ) : ℝ) + b i) - c i / (a i * ((k + 1 : ℕ) : ℝ))) := by
    rw [Finset.sum_sub_distrib, hsub0, sub_zero]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : ι, |c i / (a i * ((k + 1 : ℕ) : ℝ) + b i) - c i / (a i * ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ i : ι, |c i| * b i / a i ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hai : 0 < a i := ha i
      have hbi : 0 < b i := hb i
      have hden1 : 0 < a i * ((k + 1 : ℕ) : ℝ) + b i := by positivity
      have hden2 : 0 < a i * ((k + 1 : ℕ) : ℝ) := by positivity
      have hterm : c i / (a i * ((k + 1 : ℕ) : ℝ) + b i) - c i / (a i * ((k + 1 : ℕ) : ℝ)) =
          -(c i * b i) / ((a i * ((k + 1 : ℕ) : ℝ) + b i) * (a i * ((k + 1 : ℕ) : ℝ))) := by
        field_simp
        ring
      rw [hterm, abs_div, abs_neg, abs_mul, abs_of_pos hbi,
        abs_of_pos (mul_pos hden1 hden2)]
      have hprod : a i ^ 2 * ((k : ℝ) + 1) ^ 2 ≤
          (a i * ((k + 1 : ℕ) : ℝ) + b i) * (a i * ((k + 1 : ℕ) : ℝ)) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1]
        nlinarith [mul_pos hbi (mul_pos hai hkpos)]
      calc
        |c i| * b i / ((a i * ((k + 1 : ℕ) : ℝ) + b i) * (a i * ((k + 1 : ℕ) : ℝ)))
            ≤ |c i| * b i / (a i ^ 2 * ((k : ℝ) + 1) ^ 2) := by
          gcongr
        _ = |c i| * b i / a i ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
          ring
    _ = C / ((k : ℝ) + 1) ^ 2 := by
      rw [← Finset.sum_mul, div_eq_mul_inv]

/-- Partial-sum limit of a balanced rational-block series via `Real.digamma`. -/
theorem tendsto_sum_range_ratBlock_series {ι : Type*} [Fintype ι] {a b c : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∑ i : ι, c i / a i = 0) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∑ i : ι, c i / (a i * k + b i)) atTop
      (𝓝 (- ∑ i : ι, (c i / a i) * digamma (b i / a i))) := by
  have hsum_eq : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ∑ i : ι, c i / (a i * k + b i) =
        ∑ i : ι, (c i / a i) * (digamma ((N : ℝ) + b i / a i) - log N) -
          ∑ i : ι, (c i / a i) * digamma (b i / a i) := by
    intro N
    rw [Finset.sum_comm]
    have hlog0 : ∑ i : ι, (c i / a i) * log N = 0 := by
      rw [← Finset.sum_mul, hc, zero_mul]
    calc
      ∑ i : ι, ∑ k ∈ Finset.range N, c i / (a i * k + b i)
          = ∑ i : ι, c i * ∑ k ∈ Finset.range N, 1 / (a i * k + b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum, div_eq_mul_inv, one_mul]
      _ = ∑ i : ι, (c i / a i) * (digamma (b i / a i + N) - digamma (b i / a i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_range_one_div_mul_add_of_pos (ha i) (hb i) N]
        ring
      _ = ∑ i : ι, (c i / a i) * (digamma ((N : ℝ) + b i / a i) - log N) -
          ∑ i : ι, (c i / a i) * digamma (b i / a i) := by
        rw [← sub_zero (∑ i : ι, (c i / a i) * (digamma (b i / a i + N) - digamma (b i / a i))),
          ← hlog0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_comm (b i / a i) (N : ℝ)]
        ring
  simp_rw [hsum_eq]
  have hlim : Tendsto
      (fun N : ℕ ↦ ∑ i : ι, (c i / a i) * (digamma ((N : ℝ) + b i / a i) - log N))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦
        (tendsto_digamma_nat_add_sub_log (b i / a i)).const_mul (c i / a i)
  simpa only [zero_sub] using hlim.sub_const (∑ i : ι, (c i / a i) * digamma (b i / a i))

/-- Exact unconditional sum of a balanced rational-block series: when `a i > 0`, `b i > 0`, and
`∑ i, c i / a i = 0`, the series sums to `- ∑ i, (c i / a i) * Real.digamma (b i / a i)`. -/
theorem hasSum_ratBlock_series {ι : Type*} [Fintype ι] {a b c : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∑ i : ι, c i / a i = 0) :
    HasSum (fun k : ℕ ↦ ∑ i : ι, c i / (a i * k + b i))
      (- ∑ i : ι, (c i / a i) * digamma (b i / a i)) :=
  (summable_abs_ratBlock_series ha hb hc).of_abs.hasSum_iff_tendsto_nat.mpr
    (tendsto_sum_range_ratBlock_series ha hb hc)

/-- Sharpness witness for `Real.summable_abs_ratBlock_series`: without the balance condition
`∑ i, c i / a i = 0` (taking `a = ![1]`, `b = ![1]`, `c = ![1]` on `Fin 1`), the series diverges. -/
theorem not_summable_ratBlock_unbalanced :
    ¬ Summable (fun k : ℕ ↦
      ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i / ((![1] : Fin 1 → ℝ) i * k + (![1] : Fin 1 → ℝ) i)) := by
  have heq : (fun k : ℕ ↦
      ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i / ((![1] : Fin 1 → ℝ) i * k + (![1] : Fin 1 → ℝ) i)) =
      fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    ext k
    simp [Nat.cast_add, Nat.cast_one]
  rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1]
  exact Real.not_summable_one_div_natCast

/-! ### 4. Alternating Harmonic Series and Alternating Digamma Evaluation -/

/-- The partial sums `∑ n < N, (-1) ^ n / (n + 1)` of the alternating harmonic series converge to
`Real.log 2`. -/
theorem tendsto_sum_range_alternatingHarmonic :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1))
      atTop (𝓝 (log 2)) := by
  have hterm : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1)‖) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      ext n
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_div]
    rw [hnorm]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  rw [Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks hterm (by norm_num : 0 < 2)]
  have hblock : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range 2,
        (-1 : ℝ) ^ (2 * k + j) / (((2 * k + j : ℕ) : ℝ) + 1) =
      ((harmonic (M * 2) : ℚ) : ℝ) - ((harmonic M : ℚ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show (M + 1) * 2 = M * 2 + 1 + 1 by ring,
        harmonic_succ, harmonic_succ, harmonic_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hp0 : (-1 : ℝ) ^ (2 * M + 0) = 1 := by
        rw [add_zero, pow_mul]
        norm_num
      have hp1 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have hM2 : 2 * (M : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      rw [hp0, hp1]
      field_simp
      ring
  simp_rw [hblock]
  exact Complex.tendsto_harmonic_mul_sub_harmonic (by norm_num : 0 < 2)

/-- The `1`-indexed partial sums `∑ n ∈ Finset.Icc 1 N, (-1) ^ (n + 1) / n` of the alternating
harmonic series converge to `Real.log 2`. -/
theorem tendsto_sum_Icc_alternatingHarmonic :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ))
      atTop (𝓝 (log 2)) := by
  rw [Filter.tendsto_sum_Icc_one_iff_tendsto_sum_range]
  refine tendsto_sum_range_alternatingHarmonic.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast
  rw [add_assoc n 1 1, pow_add, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, mul_one]

/-- Alternating finite digamma evaluation at rational nodes `j / (2 * N)`: for every `N > 0`,
`(1 / (2 * N)) * ∑ j ∈ Finset.Icc 1 (2 * N), (-1) ^ j * Real.digamma (j / (2 * N)) = Real.log 2`.
-/
theorem sum_Icc_alternating_digamma_eq_log_two {N : ℕ} (hN : 0 < N) :
    (1 / (2 * (N : ℝ))) * ∑ j ∈ Finset.Icc 1 (2 * N), (-1 : ℝ) ^ j * digamma ((j : ℝ) / (2 * N)) =
      log 2 := by
  rw [Finset.sum_Icc_one_eq_sum_range]
  have hneg :
      ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ (n + 1) * digamma (((n + 1 : ℕ) : ℝ) / (2 * N)) =
      - ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ (n * 1) * digamma ((n + 1 : ℝ) / (2 * N)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    rw [pow_succ, mul_one]
    ring
  rw [hneg, sum_range_two_mul_alternating_digamma hN 1 zero_lt_one]
  have hdup := sum_range_digamma_add_div_two (show (0 : ℝ) < 1 / 2 by norm_num)
  have hhalf : digamma (1 / 2) - digamma 1 = -2 * log 2 := by
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h1, h2] at hdup
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, pow_one, show (1 : ℝ) + -1 = 0 by norm_num,
    zero_mul, sub_zero, neg_one_mul, ← sub_eq_add_neg, hhalf]
  field_simp

end Real
