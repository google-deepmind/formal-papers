module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Alternating Maclaurin Bounds and Power-Reduction Identities for Sine and Cosine

This module develops two general-purpose tools for real trigonometric polynomials and analytic
inequalities, following Malešević–Makragić (2016, *J. Math. Inequal.* 10(3), 849–876) and
Malešević–Jovanović (2024, *Cubo* 26(1), 1–19):

1. **Alternating Maclaurin polynomial bounds**: truncated Maclaurin polynomials
   `Real.sinMaclaurinPoly k t` and `Real.cosMaclaurinPoly k t`, parity-alternating upper/lower
   bounds and two-step monotonicity chains on $t^2 \le (2k + 2)(2k + 3)$ (sine) and
   $t^2 \le (2k + 1)(2k + 2)$ (cosine), strictness for $t \neq 0$, and endpoint equalities.
2. **Trigonometric power-reduction identities**: exact closed-form expansions of
   $(\cos x)^n (\sin x)^m$ across all four parity combinations $(n, m) \pmod 2$.

## Main declarations

* `Real.sinMaclaurinPoly`, `Real.cosMaclaurinPoly`: $k$-term Maclaurin partial sums of
  `Real.sin` and `Real.cos`, with `_def`, `_zero`, `_succ`, `_eval_zero`, `_neg`, and `k = 1..4`
  evaluation lemmas, plus two-step difference and monotonicity lemmas (`_add_two`, etc.).
* `Real.sinMaclaurin_le_sin`, `Real.sin_le_sinMaclaurin`, `Real.sinMaclaurin_lt_sin`,
  `Real.sin_lt_sinMaclaurin`, `Real.sin_le_sinMaclaurin_of_nonpos`,
  `Real.sinMaclaurin_le_sin_of_nonpos`, `Real.sin_lt_sinMaclaurin_of_neg`,
  `Real.sinMaclaurin_lt_sin_of_neg`, `Real.cosMaclaurin_le_cos`, `Real.cos_le_cosMaclaurin`,
  `Real.cosMaclaurin_lt_cos`, `Real.cos_lt_cosMaclaurin`, and the six `Set.Icc` interval chains.
* `Real.cos_pow_mul_sin_pow_even_even`, `Real.cos_pow_mul_sin_pow_odd_even`,
  `Real.cos_pow_mul_sin_pow_even_odd`, `Real.cos_pow_mul_sin_pow_odd_odd`: power-reduction
  identities for $(\cos x)^n (\sin x)^m$.

## References

* Bojan Banjac, Branko Malesevic, Milos Micovic, Bojana Mihailovic, Milica Savatovic, *The best
  possible constants approach for Wilker-Cusa-Huygens inequalities via stratification*,
  arXiv:2404.05733 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Nat

namespace Real

/-! ### Part 1: Maclaurin polynomials for sine and cosine -/

/-- The `k`-term Maclaurin polynomial of `Real.sin` at `t`:
`∑ i ∈ Finset.range k, (-1) ^ i * t ^ (2 * i + 1) / (2 * i + 1)!`. -/
noncomputable def sinMaclaurinPoly (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * t ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)

/-- The `k`-term Maclaurin polynomial of `Real.cos` at `t`:
`∑ i ∈ Finset.range k, (-1) ^ i * t ^ (2 * i) / (2 * i)!`. -/
noncomputable def cosMaclaurinPoly (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ)

/-- Unfolding identity for `Real.sinMaclaurinPoly`. -/
theorem sinMaclaurinPoly_def (k : ℕ) (t : ℝ) :
    sinMaclaurinPoly k t =
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * t ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) := by
  rfl

/-- Unfolding identity for `Real.cosMaclaurinPoly`. -/
theorem cosMaclaurinPoly_def (k : ℕ) (t : ℝ) :
    cosMaclaurinPoly k t =
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * t ^ (2 * i) / ((2 * i).factorial : ℝ) := by
  rfl

/-- The `0`-term sine Maclaurin polynomial vanishes identically. -/
@[simp]
theorem sinMaclaurinPoly_zero (t : ℝ) : sinMaclaurinPoly 0 t = 0 := by
  rw [sinMaclaurinPoly_def, Finset.range_zero, Finset.sum_empty]

/-- The `0`-term cosine Maclaurin polynomial vanishes identically. -/
@[simp]
theorem cosMaclaurinPoly_zero (t : ℝ) : cosMaclaurinPoly 0 t = 0 := by
  rw [cosMaclaurinPoly_def, Finset.range_zero, Finset.sum_empty]

/-- Recurrence step for `Real.sinMaclaurinPoly`. -/
theorem sinMaclaurinPoly_succ (k : ℕ) (t : ℝ) :
    sinMaclaurinPoly (k + 1) t =
      sinMaclaurinPoly k t + (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  rw [sinMaclaurinPoly_def, sinMaclaurinPoly_def, Finset.sum_range_succ]

/-- Recurrence step for `Real.cosMaclaurinPoly`. -/
theorem cosMaclaurinPoly_succ (k : ℕ) (t : ℝ) :
    cosMaclaurinPoly (k + 1) t =
      cosMaclaurinPoly k t + (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  rw [cosMaclaurinPoly_def, cosMaclaurinPoly_def, Finset.sum_range_succ]

/-- Every sine Maclaurin polynomial vanishes at `0`. -/
@[simp]
theorem sinMaclaurinPoly_eval_zero (k : ℕ) : sinMaclaurinPoly k 0 = 0 := by
  rw [sinMaclaurinPoly_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

/-- Every nonempty cosine Maclaurin polynomial evaluates to `1` at `0`. -/
@[simp]
theorem cosMaclaurinPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) : cosMaclaurinPoly k 0 = 1 := by
  induction k, hk using Nat.le_induction with
  | base => rw [cosMaclaurinPoly_succ, cosMaclaurinPoly_zero]; norm_num
  | succ m _ ih => rw [cosMaclaurinPoly_succ, ih]; simp [zero_pow (by omega : 2 * m ≠ 0)]

/-- `Real.sinMaclaurinPoly k` is an odd function of `t`. -/
@[simp]
theorem sinMaclaurinPoly_neg (k : ℕ) (t : ℝ) :
    sinMaclaurinPoly k (-t) = -sinMaclaurinPoly k t := by
  rw [sinMaclaurinPoly_def, sinMaclaurinPoly_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Odd.neg_pow ⟨i, rfl⟩]; ring

/-- `Real.cosMaclaurinPoly k` is an even function of `t`. -/
@[simp]
theorem cosMaclaurinPoly_neg (k : ℕ) (t : ℝ) :
    cosMaclaurinPoly k (-t) = cosMaclaurinPoly k t := by
  rw [cosMaclaurinPoly_def, cosMaclaurinPoly_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Even.neg_pow ⟨i, two_mul i⟩]

/-- Explicit form of `Real.sinMaclaurinPoly 1`. -/
@[simp]
theorem sinMaclaurinPoly_one (t : ℝ) : sinMaclaurinPoly 1 t = t := by
  rw [sinMaclaurinPoly_succ, sinMaclaurinPoly_zero]; norm_num

/-- Explicit form of `Real.sinMaclaurinPoly 2`. -/
@[simp]
theorem sinMaclaurinPoly_two (t : ℝ) : sinMaclaurinPoly 2 t = t - t ^ 3 / 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_one]
  norm_num [Nat.factorial]; ring

/-- Explicit form of `Real.sinMaclaurinPoly 3`. -/
@[simp]
theorem sinMaclaurinPoly_three (t : ℝ) :
    sinMaclaurinPoly 3 t = t - t ^ 3 / 6 + t ^ 5 / 120 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_two]
  norm_num [Nat.factorial]

/-- Explicit form of `Real.sinMaclaurinPoly 4`. -/
@[simp]
theorem sinMaclaurinPoly_four (t : ℝ) :
    sinMaclaurinPoly 4 t = t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 := by
  conv_lhs => rw [show (4 : ℕ) = 3 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_three]
  norm_num [Nat.factorial]; ring

/-- Explicit form of `Real.cosMaclaurinPoly 1`. -/
@[simp]
theorem cosMaclaurinPoly_one (t : ℝ) : cosMaclaurinPoly 1 t = 1 := by
  rw [cosMaclaurinPoly_succ, cosMaclaurinPoly_zero]; norm_num

/-- Explicit form of `Real.cosMaclaurinPoly 2`. -/
@[simp]
theorem cosMaclaurinPoly_two (t : ℝ) : cosMaclaurinPoly 2 t = 1 - t ^ 2 / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_one]
  norm_num [Nat.factorial]; ring

/-- Explicit form of `Real.cosMaclaurinPoly 3`. -/
@[simp]
theorem cosMaclaurinPoly_three (t : ℝ) :
    cosMaclaurinPoly 3 t = 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_two]
  norm_num [Nat.factorial]

/-- Explicit form of `Real.cosMaclaurinPoly 4`. -/
@[simp]
theorem cosMaclaurinPoly_four (t : ℝ) :
    cosMaclaurinPoly 4 t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 := by
  conv_lhs => rw [show (4 : ℕ) = 3 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_three]
  norm_num [Nat.factorial]; ring

private lemma sinTerm_pair_eq (j : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) +
        (-1 : ℝ) ^ (j + 1) * t ^ (2 * (j + 1) + 1) / ((2 * (j + 1) + 1).factorial : ℝ) =
      (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) *
        (1 - t ^ 2 / ((2 * j + 2 : ℝ) * (2 * j + 3))) := by
  have hfac : ((2 * (j + 1) + 1).factorial : ℝ) =
      ((2 * j + 2 : ℝ) * (2 * j + 3)) * ((2 * j + 1).factorial : ℝ) := by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hden0 : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
  have hden1 : (2 * j + 2 : ℝ) * (2 * j + 3) ≠ 0 := by positivity
  rw [hfac, show t ^ (2 * (j + 1) + 1) = t ^ (2 * j + 1) * t ^ 2 by ring, pow_succ]
  field_simp; ring

private lemma cosTerm_pair_eq (j : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ) +
        (-1 : ℝ) ^ (j + 1) * t ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) =
      (-1 : ℝ) ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ) *
        (1 - t ^ 2 / ((2 * j + 1 : ℝ) * (2 * j + 2))) := by
  have hfac : ((2 * (j + 1)).factorial : ℝ) =
      ((2 * j + 1 : ℝ) * (2 * j + 2)) * ((2 * j).factorial : ℝ) := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hden0 : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have hden1 : (2 * j + 1 : ℝ) * (2 * j + 2) ≠ 0 := by positivity
  rw [hfac, show t ^ (2 * (j + 1)) = t ^ (2 * j) * t ^ 2 by ring, pow_succ]
  field_simp; ring

/-- Two-step difference formula for `Real.sinMaclaurinPoly`. -/
theorem sinMaclaurinPoly_add_two (k : ℕ) (t : ℝ) :
    sinMaclaurinPoly (k + 2) t - sinMaclaurinPoly k t =
      (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (1 - t ^ 2 / ((2 * k + 2 : ℝ) * (2 * k + 3))) := by
  rw [sinMaclaurinPoly_succ (k + 1), sinMaclaurinPoly_succ k, add_assoc, add_sub_cancel_left]
  exact sinTerm_pair_eq k t

/-- Two-step difference formula for `Real.cosMaclaurinPoly`. -/
theorem cosMaclaurinPoly_add_two (k : ℕ) (t : ℝ) :
    cosMaclaurinPoly (k + 2) t - cosMaclaurinPoly k t =
      (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ) *
        (1 - t ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2))) := by
  rw [cosMaclaurinPoly_succ (k + 1), cosMaclaurinPoly_succ k, add_assoc, add_sub_cancel_left]
  exact cosTerm_pair_eq k t

/-- Endpoint equality `sinMaclaurinPoly (k + 2) t = sinMaclaurinPoly k t` when
`t ^ 2 = (2 * k + 2) * (2 * k + 3)`. -/
theorem sinMaclaurinPoly_add_two_eq_of_sq_eq {k : ℕ} {t : ℝ}
    (ht : t ^ 2 = (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly (k + 2) t = sinMaclaurinPoly k t := by
  have hsub := sinMaclaurinPoly_add_two k t
  rw [ht, div_self (by positivity), sub_self, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Endpoint equality `cosMaclaurinPoly (k + 2) t = cosMaclaurinPoly k t` when
`t ^ 2 = (2 * k + 1) * (2 * k + 2)`. -/
theorem cosMaclaurinPoly_add_two_eq_of_sq_eq {k : ℕ} {t : ℝ}
    (ht : t ^ 2 = (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cosMaclaurinPoly (k + 2) t = cosMaclaurinPoly k t := by
  have hsub := cosMaclaurinPoly_add_two k t
  rw [ht, div_self (by positivity), sub_self, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Two-step upward monotonicity of `Real.sinMaclaurinPoly` for even `k` and `0 ≤ t`. -/
theorem sinMaclaurinPoly_le_add_two {k : ℕ} (hk : Even k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly k t ≤ sinMaclaurinPoly (k + 2) t := by
  rw [← sub_nonneg, sinMaclaurinPoly_add_two, hk.neg_one_pow, one_mul]
  have hfac : 0 ≤ 1 - t ^ 2 / ((2 * k + 2 : ℝ) * (2 * k + 3)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht)
  positivity

/-- Two-step downward monotonicity of `Real.sinMaclaurinPoly` for odd `k` and `0 ≤ t`. -/
theorem sinMaclaurinPoly_add_two_le {k : ℕ} (hk : Odd k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly (k + 2) t ≤ sinMaclaurinPoly k t := by
  rw [← sub_nonneg, ← neg_sub, sinMaclaurinPoly_add_two, hk.neg_one_pow,
    neg_one_mul, neg_div, neg_mul, neg_neg]
  have hfac : 0 ≤ 1 - t ^ 2 / ((2 * k + 2 : ℝ) * (2 * k + 3)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht)
  positivity

/-- Two-step upward monotonicity of `Real.cosMaclaurinPoly` for even `k`. -/
theorem cosMaclaurinPoly_le_add_two {k : ℕ} (hk : Even k) {t : ℝ}
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cosMaclaurinPoly k t ≤ cosMaclaurinPoly (k + 2) t := by
  rw [← sub_nonneg, cosMaclaurinPoly_add_two, hk.neg_one_pow, one_mul]
  have hfac : 0 ≤ 1 - t ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht)
  have hsq : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  positivity

/-- Two-step downward monotonicity of `Real.cosMaclaurinPoly` for odd `k`. -/
theorem cosMaclaurinPoly_add_two_le {k : ℕ} (hk : Odd k) {t : ℝ}
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cosMaclaurinPoly (k + 2) t ≤ cosMaclaurinPoly k t := by
  rw [← sub_nonneg, ← neg_sub, cosMaclaurinPoly_add_two, hk.neg_one_pow,
    neg_one_mul, neg_div, neg_mul, neg_neg]
  have hfac : 0 ≤ 1 - t ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht)
  have hsq : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  positivity

/-! ### Part 2: Alternating Maclaurin bounds for sine and cosine -/

private lemma hasSum_tail_pairs {a : ℕ → ℝ} {s : ℝ} (ha : HasSum a s) (k : ℕ) :
    HasSum (fun m ↦ a (k + 2 * m) + a (k + 2 * m + 1)) (s - ∑ i ∈ Finset.range k, a i) := by
  have htail := (hasSum_nat_add_iff' k).2 ha
  have he : Summable fun m ↦ a (2 * m + k) :=
    htail.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun m ↦ a (2 * m + 1 + k) :=
    htail.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have htsum := (he.hasSum.even_add_odd ho.hasSum).unique htail
  exact (htsum ▸ he.hasSum.add ho.hasSum).congr_fun fun m ↦ by congr 1 <;> ring_nf

private lemma sin_sub_sinMaclaurinPoly_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun m ↦
      (-1 : ℝ) ^ k * (t ^ (2 * (k + 2 * m) + 1) / ((2 * (k + 2 * m) + 1).factorial : ℝ) *
        (1 - t ^ 2 / ((2 * (k + 2 * m) + 2 : ℝ) * (2 * (k + 2 * m) + 3)))))
      (sin t - sinMaclaurinPoly k t) := by
  have hpair := hasSum_tail_pairs (Real.hasSum_sin t) k
  rw [← sinMaclaurinPoly_def] at hpair
  refine hpair.congr_fun fun m ↦ ?_
  rw [sinTerm_pair_eq (k + 2 * m) t,
    show (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k by rw [pow_add, pow_mul]; norm_num]
  push_cast; ring

private lemma cos_sub_cosMaclaurinPoly_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun m ↦
      (-1 : ℝ) ^ k * (t ^ (2 * (k + 2 * m)) / ((2 * (k + 2 * m)).factorial : ℝ) *
        (1 - t ^ 2 / ((2 * (k + 2 * m) + 1 : ℝ) * (2 * (k + 2 * m) + 2)))))
      (cos t - cosMaclaurinPoly k t) := by
  have hpair := hasSum_tail_pairs (Real.hasSum_cos t) k
  rw [← cosMaclaurinPoly_def] at hpair
  refine hpair.congr_fun fun m ↦ ?_
  rw [cosTerm_pair_eq (k + 2 * m) t,
    show (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k by rw [pow_add, pow_mul]; norm_num]
  push_cast; ring

private lemma sin_tail_term_nonneg {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) (m : ℕ) :
    0 ≤ t ^ (2 * (k + 2 * m) + 1) / ((2 * (k + 2 * m) + 1).factorial : ℝ) *
      (1 - t ^ 2 / ((2 * (k + 2 * m) + 2 : ℝ) * (2 * (k + 2 * m) + 3))) := by
  have hle : (2 * k + 2 : ℝ) * (2 * k + 3) ≤ (2 * (k + 2 * m) + 2 : ℝ) * (2 * (k + 2 * m) + 3) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hfac : 0 ≤ 1 - t ^ 2 / ((2 * (k + 2 * m) + 2 : ℝ) * (2 * (k + 2 * m) + 3)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (ht.trans hle))
  positivity

private lemma sin_tail_term_one_pos {k : ℕ} {t : ℝ} (ht0 : 0 < t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    0 < t ^ (2 * (k + 2) + 1) / ((2 * (k + 2) + 1).factorial : ℝ) *
      (1 - t ^ 2 / ((2 * (k + 2) + 2 : ℝ) * (2 * (k + 2) + 3))) := by
  have hlt : (2 * k + 2 : ℝ) * (2 * k + 3) < (2 * (k + 2) + 2 : ℝ) * (2 * (k + 2) + 3) :=
    mul_lt_mul' (by linarith) (by linarith) (by positivity) (by positivity)
  have hfac : 0 < 1 - t ^ 2 / ((2 * (k + 2) + 2 : ℝ) * (2 * (k + 2) + 3)) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (ht.trans_lt hlt))
  positivity

private lemma cos_tail_term_nonneg {k : ℕ} {t : ℝ}
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) (m : ℕ) :
    0 ≤ t ^ (2 * (k + 2 * m)) / ((2 * (k + 2 * m)).factorial : ℝ) *
      (1 - t ^ 2 / ((2 * (k + 2 * m) + 1 : ℝ) * (2 * (k + 2 * m) + 2))) := by
  have hle : (2 * k + 1 : ℝ) * (2 * k + 2) ≤ (2 * (k + 2 * m) + 1 : ℝ) * (2 * (k + 2 * m) + 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hfac : 0 ≤ 1 - t ^ 2 / ((2 * (k + 2 * m) + 1 : ℝ) * (2 * (k + 2 * m) + 2)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (ht.trans hle))
  have hpow : 0 ≤ t ^ (2 * (k + 2 * m)) := by rw [pow_mul]; positivity
  positivity

private lemma cos_tail_term_one_pos {k : ℕ} {t : ℝ} (ht0 : t ≠ 0)
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    0 < t ^ (2 * (k + 2)) / ((2 * (k + 2)).factorial : ℝ) *
      (1 - t ^ 2 / ((2 * (k + 2) + 1 : ℝ) * (2 * (k + 2) + 2))) := by
  have hlt : (2 * k + 1 : ℝ) * (2 * k + 2) < (2 * (k + 2) + 1 : ℝ) * (2 * (k + 2) + 2) :=
    mul_lt_mul' (by linarith) (by linarith) (by positivity) (by positivity)
  have hfac : 0 < 1 - t ^ 2 / ((2 * (k + 2) + 1 : ℝ) * (2 * (k + 2) + 2)) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (ht.trans_lt hlt))
  have hpow : 0 < t ^ (2 * (k + 2)) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero ht0) _
  positivity

/-- Lower Maclaurin bound for `Real.sin`: for even `k`, `0 ≤ t`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sinMaclaurinPoly k t ≤ sin t`. -/
theorem sinMaclaurin_le_sin {k : ℕ} (hk : Even k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly k t ≤ sin t := by
  have hsum := sin_sub_sinMaclaurinPoly_hasSum k t
  rw [hk.neg_one_pow] at hsum
  simp_rw [one_mul] at hsum
  rw [← sub_nonneg, ← hsum.tsum_eq]
  exact tsum_nonneg (sin_tail_term_nonneg ht0 ht)

/-- Upper Maclaurin bound for `Real.sin`: for odd `k`, `0 ≤ t`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sin t ≤ sinMaclaurinPoly k t`. -/
theorem sin_le_sinMaclaurin {k : ℕ} (hk : Odd k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sin t ≤ sinMaclaurinPoly k t := by
  have hsum := (sin_sub_sinMaclaurinPoly_hasSum k t).neg
  rw [hk.neg_one_pow] at hsum
  simp_rw [neg_one_mul, neg_neg, neg_sub] at hsum
  rw [← sub_nonneg, ← hsum.tsum_eq]
  exact tsum_nonneg (sin_tail_term_nonneg ht0 ht)

/-- Strict lower Maclaurin bound for `Real.sin`: for even `k`, `0 < t`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sinMaclaurinPoly k t < sin t`. -/
theorem sinMaclaurin_lt_sin {k : ℕ} (hk : Even k) {t : ℝ} (ht0 : 0 < t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly k t < sin t := by
  have hsum := sin_sub_sinMaclaurinPoly_hasSum k t
  rw [hk.neg_one_pow] at hsum
  simp_rw [one_mul] at hsum
  rw [← sub_pos, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (sin_tail_term_nonneg ht0.le ht) 1
    (by simpa [mul_one] using sin_tail_term_one_pos ht0 ht)

/-- Strict upper Maclaurin bound for `Real.sin`: for odd `k`, `0 < t`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sin t < sinMaclaurinPoly k t`. -/
theorem sin_lt_sinMaclaurin {k : ℕ} (hk : Odd k) {t : ℝ} (ht0 : 0 < t)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sin t < sinMaclaurinPoly k t := by
  have hsum := (sin_sub_sinMaclaurinPoly_hasSum k t).neg
  rw [hk.neg_one_pow] at hsum
  simp_rw [neg_one_mul, neg_neg, neg_sub] at hsum
  rw [← sub_pos, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (sin_tail_term_nonneg ht0.le ht) 1
    (by simpa [mul_one] using sin_tail_term_one_pos ht0 ht)

/-- Upper Maclaurin bound for `Real.sin` on nonpositive `t`: for even `k`, `t ≤ 0`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sin t ≤ sinMaclaurinPoly k t`. -/
theorem sin_le_sinMaclaurin_of_nonpos {k : ℕ} (hk : Even k) {t : ℝ} (ht0 : t ≤ 0)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sin t ≤ sinMaclaurinPoly k t := by
  have h := sinMaclaurin_le_sin hk (neg_nonneg.mpr ht0) (by rwa [neg_sq])
  rw [sinMaclaurinPoly_neg] at h; linarith [sin_neg t]

/-- Lower Maclaurin bound for `Real.sin` on nonpositive `t`: for odd `k`, `t ≤ 0`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sinMaclaurinPoly k t ≤ sin t`. -/
theorem sinMaclaurin_le_sin_of_nonpos {k : ℕ} (hk : Odd k) {t : ℝ} (ht0 : t ≤ 0)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly k t ≤ sin t := by
  have h := sin_le_sinMaclaurin hk (neg_nonneg.mpr ht0) (by rwa [neg_sq])
  rw [sinMaclaurinPoly_neg] at h; linarith [sin_neg t]

/-- Strict upper Maclaurin bound for `Real.sin` on negative `t`: for even `k`, `t < 0`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sin t < sinMaclaurinPoly k t`. -/
theorem sin_lt_sinMaclaurin_of_neg {k : ℕ} (hk : Even k) {t : ℝ} (ht0 : t < 0)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sin t < sinMaclaurinPoly k t := by
  have h := sinMaclaurin_lt_sin hk (neg_pos.mpr ht0) (by rwa [neg_sq])
  rw [sinMaclaurinPoly_neg] at h; linarith [sin_neg t]

/-- Strict lower Maclaurin bound for `Real.sin` on negative `t`: for odd `k`, `t < 0`, and
`t ^ 2 ≤ (2 * k + 2) * (2 * k + 3)`, `sinMaclaurinPoly k t < sin t`. -/
theorem sinMaclaurin_lt_sin_of_neg {k : ℕ} (hk : Odd k) {t : ℝ} (ht0 : t < 0)
    (ht : t ^ 2 ≤ (2 * k + 2 : ℝ) * (2 * k + 3)) :
    sinMaclaurinPoly k t < sin t := by
  have h := sin_lt_sinMaclaurin hk (neg_pos.mpr ht0) (by rwa [neg_sq])
  rw [sinMaclaurinPoly_neg] at h; linarith [sin_neg t]

/-- Lower Maclaurin bound for `Real.cos`: for even `k` and
`t ^ 2 ≤ (2 * k + 1) * (2 * k + 2)`, `cosMaclaurinPoly k t ≤ cos t`. -/
theorem cosMaclaurin_le_cos {k : ℕ} (hk : Even k) {t : ℝ}
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cosMaclaurinPoly k t ≤ cos t := by
  have hsum := cos_sub_cosMaclaurinPoly_hasSum k t
  rw [hk.neg_one_pow] at hsum
  simp_rw [one_mul] at hsum
  rw [← sub_nonneg, ← hsum.tsum_eq]
  exact tsum_nonneg (cos_tail_term_nonneg ht)

/-- Upper Maclaurin bound for `Real.cos`: for odd `k` and
`t ^ 2 ≤ (2 * k + 1) * (2 * k + 2)`, `cos t ≤ cosMaclaurinPoly k t`. -/
theorem cos_le_cosMaclaurin {k : ℕ} (hk : Odd k) {t : ℝ}
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cos t ≤ cosMaclaurinPoly k t := by
  have hsum := (cos_sub_cosMaclaurinPoly_hasSum k t).neg
  rw [hk.neg_one_pow] at hsum
  simp_rw [neg_one_mul, neg_neg, neg_sub] at hsum
  rw [← sub_nonneg, ← hsum.tsum_eq]
  exact tsum_nonneg (cos_tail_term_nonneg ht)

/-- Strict lower Maclaurin bound for `Real.cos`: for even `k`, `t ≠ 0`, and
`t ^ 2 ≤ (2 * k + 1) * (2 * k + 2)`, `cosMaclaurinPoly k t < cos t`. -/
theorem cosMaclaurin_lt_cos {k : ℕ} (hk : Even k) {t : ℝ} (ht0 : t ≠ 0)
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cosMaclaurinPoly k t < cos t := by
  have hsum := cos_sub_cosMaclaurinPoly_hasSum k t
  rw [hk.neg_one_pow] at hsum
  simp_rw [one_mul] at hsum
  rw [← sub_pos, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (cos_tail_term_nonneg ht) 1
    (by simpa [mul_one] using cos_tail_term_one_pos ht0 ht)

/-- Strict upper Maclaurin bound for `Real.cos`: for odd `k`, `t ≠ 0`, and
`t ^ 2 ≤ (2 * k + 1) * (2 * k + 2)`, `cos t < cosMaclaurinPoly k t`. -/
theorem cos_lt_cosMaclaurin {k : ℕ} (hk : Odd k) {t : ℝ} (ht0 : t ≠ 0)
    (ht : t ^ 2 ≤ (2 * k + 1 : ℝ) * (2 * k + 2)) :
    cos t < cosMaclaurinPoly k t := by
  have hsum := (cos_sub_cosMaclaurinPoly_hasSum k t).neg
  rw [hk.neg_one_pow] at hsum
  simp_rw [neg_one_mul, neg_neg, neg_sub] at hsum
  rw [← sub_pos, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (cos_tail_term_nonneg ht) 1
    (by simpa [mul_one] using cos_tail_term_one_pos ht0 ht)

private lemma sq_le_of_mem_Icc_sqrt {t R : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Icc (-Real.sqrt R) (Real.sqrt R)) : t ^ 2 ≤ R := by
  have hsq : |t| ^ 2 ≤ (Real.sqrt R) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
  simpa [sq_abs, Real.sq_sqrt hR] using hsq

private lemma sin_radius_le_add_two (k : ℕ) :
    (2 * k + 2 : ℝ) * (2 * k + 3) ≤ (2 * (k + 2 : ℕ) + 2 : ℝ) * (2 * (k + 2 : ℕ) + 3) := by
  push_cast; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith

private lemma cos_radius_le_add_two (k : ℕ) :
    (2 * k + 1 : ℝ) * (2 * k + 2) ≤ (2 * (k + 2 : ℕ) + 1 : ℝ) * (2 * (k + 2 : ℕ) + 2) := by
  push_cast; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith

/-- Interval chain for even-index `sinMaclaurinPoly` on `[0, √((2k + 2)(2k + 3))]`. -/
theorem sinMaclaurin_le_sinMaclaurin_add_two_le_sin {k : ℕ} (hk : Even k) {t : ℝ}
    (ht : t ∈ Icc 0 (Real.sqrt ((2 * k + 2 : ℝ) * (2 * k + 3)))) :
    sinMaclaurinPoly k t ≤ sinMaclaurinPoly (k + 2) t ∧ sinMaclaurinPoly (k + 2) t ≤ sin t := by
  have hsq := sq_le_of_mem_Icc_sqrt (by positivity)
    ⟨by linarith [Real.sqrt_nonneg ((2 * k + 2 : ℝ) * (2 * k + 3)), ht.1], ht.2⟩
  exact ⟨sinMaclaurinPoly_le_add_two hk ht.1 hsq,
    sinMaclaurin_le_sin (hk.add even_two) ht.1 (hsq.trans (sin_radius_le_add_two k))⟩

/-- Interval chain for odd-index `sinMaclaurinPoly` on `[0, √((2k + 2)(2k + 3))]`. -/
theorem sin_le_sinMaclaurin_add_two_le_sinMaclaurin {k : ℕ} (hk : Odd k) {t : ℝ}
    (ht : t ∈ Icc 0 (Real.sqrt ((2 * k + 2 : ℝ) * (2 * k + 3)))) :
    sin t ≤ sinMaclaurinPoly (k + 2) t ∧ sinMaclaurinPoly (k + 2) t ≤ sinMaclaurinPoly k t := by
  have hsq := sq_le_of_mem_Icc_sqrt (by positivity)
    ⟨by linarith [Real.sqrt_nonneg ((2 * k + 2 : ℝ) * (2 * k + 3)), ht.1], ht.2⟩
  exact ⟨sin_le_sinMaclaurin (hk.add_even even_two) ht.1 (hsq.trans (sin_radius_le_add_two k)),
    sinMaclaurinPoly_add_two_le hk ht.1 hsq⟩

/-- Interval chain for even-index `sinMaclaurinPoly` on `[-√((2k + 2)(2k + 3)), 0]`. -/
theorem sin_le_sinMaclaurin_add_two_le_sinMaclaurin_of_nonpos {k : ℕ} (hk : Even k) {t : ℝ}
    (ht : t ∈ Icc (-Real.sqrt ((2 * k + 2 : ℝ) * (2 * k + 3))) 0) :
    sin t ≤ sinMaclaurinPoly (k + 2) t ∧ sinMaclaurinPoly (k + 2) t ≤ sinMaclaurinPoly k t := by
  obtain ⟨h1, h2⟩ := sinMaclaurin_le_sinMaclaurin_add_two_le_sin hk
    ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
  simp only [sinMaclaurinPoly_neg, sin_neg] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Interval chain for odd-index `sinMaclaurinPoly` on `[-√((2k + 2)(2k + 3)), 0]`. -/
theorem sinMaclaurin_le_sinMaclaurin_add_two_le_sin_of_nonpos {k : ℕ} (hk : Odd k) {t : ℝ}
    (ht : t ∈ Icc (-Real.sqrt ((2 * k + 2 : ℝ) * (2 * k + 3))) 0) :
    sinMaclaurinPoly k t ≤ sinMaclaurinPoly (k + 2) t ∧ sinMaclaurinPoly (k + 2) t ≤ sin t := by
  obtain ⟨h1, h2⟩ := sin_le_sinMaclaurin_add_two_le_sinMaclaurin hk
    ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
  simp only [sinMaclaurinPoly_neg, sin_neg] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Interval chain for even-index `cosMaclaurinPoly` on
`[-√((2k + 1)(2k + 2)), √((2k + 1)(2k + 2))]`. -/
theorem cosMaclaurin_le_cosMaclaurin_add_two_le_cos {k : ℕ} (hk : Even k) {t : ℝ}
    (ht : t ∈ Icc (-Real.sqrt ((2 * k + 1 : ℝ) * (2 * k + 2)))
      (Real.sqrt ((2 * k + 1 : ℝ) * (2 * k + 2)))) :
    cosMaclaurinPoly k t ≤ cosMaclaurinPoly (k + 2) t ∧ cosMaclaurinPoly (k + 2) t ≤ cos t := by
  have hsq := sq_le_of_mem_Icc_sqrt (by positivity) ht
  exact ⟨cosMaclaurinPoly_le_add_two hk hsq,
    cosMaclaurin_le_cos (hk.add even_two) (hsq.trans (cos_radius_le_add_two k))⟩

/-- Interval chain for odd-index `cosMaclaurinPoly` on
`[-√((2k + 1)(2k + 2)), √((2k + 1)(2k + 2))]`. -/
theorem cos_le_cosMaclaurin_add_two_le_cosMaclaurin {k : ℕ} (hk : Odd k) {t : ℝ}
    (ht : t ∈ Icc (-Real.sqrt ((2 * k + 1 : ℝ) * (2 * k + 2)))
      (Real.sqrt ((2 * k + 1 : ℝ) * (2 * k + 2)))) :
    cos t ≤ cosMaclaurinPoly (k + 2) t ∧ cosMaclaurinPoly (k + 2) t ≤ cosMaclaurinPoly k t := by
  have hsq := sq_le_of_mem_Icc_sqrt (by positivity) ht
  exact ⟨cos_le_cosMaclaurin (hk.add_even even_two) (hsq.trans (cos_radius_le_add_two k)),
    cosMaclaurinPoly_add_two_le hk hsq⟩

/-! ### Part 3: Trigonometric power-reduction identities -/

private noncomputable def trigRedCoeff (n m k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ (k - j) * (n.choose j : ℝ) * (m.choose (k - j) : ℝ)

private lemma trigRedCoeff_eq_double_sum (n m k : ℕ) :
    trigRedCoeff n m k =
      ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        if i + l = k then (-1 : ℝ) ^ l * (n.choose i : ℝ) * (m.choose l : ℝ) else 0 := by
  let F (i : ℕ) : ℝ :=
    if i ≤ k then (-1 : ℝ) ^ (k - i) * (n.choose i : ℝ) * (m.choose (k - i) : ℝ) else 0
  have hinner (i : ℕ) :
      (∑ l ∈ Finset.range (m + 1),
        if i + l = k then (-1 : ℝ) ^ l * (n.choose i : ℝ) * (m.choose l : ℝ) else 0) = F i := by
    dsimp [F]
    split_ifs with hik
    · by_cases hm : k - i ≤ m
      · rw [Finset.sum_eq_single (k - i)]
        · exact ite_eq_left_iff.mpr fun hne ↦ absurd (Nat.add_sub_of_le hik) hne
        · exact fun l _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega : l = k - i) hne
        · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hm), Nat.cast_zero, mul_zero]
        exact Finset.sum_eq_zero fun l hl ↦
          ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hl; omega
    · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  simp_rw [hinner]
  rcases le_or_gt k n with hkn | hnk
  · rw [show n + 1 = (k + 1) + (n - k) by omega, Finset.sum_range_add]
    have hz : (∑ i ∈ Finset.range (n - k), F (k + 1 + i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hz, add_zero, trigRedCoeff]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Finset.mem_range] at hi; omega) h).symm
  · rw [trigRedCoeff, show k + 1 = (n + 1) + (k - n) by omega, Finset.sum_range_add]
    have hz : (∑ i ∈ Finset.range (k - n),
        (-1 : ℝ) ^ (k - (n + 1 + i)) * (n.choose (n + 1 + i) : ℝ) *
          (m.choose (k - (n + 1 + i)) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + i)]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Finset.mem_range] at hi; omega) h).symm

private lemma trigRedCoeff_symm (n m k : ℕ) (hk : k ≤ n + m) :
    trigRedCoeff n m (n + m - k) = (-1 : ℝ) ^ m * trigRedCoeff n m k := by
  rw [trigRedCoeff_eq_double_sum, trigRedCoeff_eq_double_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hi hl
  have hin : i ≤ n := Nat.lt_succ_iff.mp hi
  have hlm : l ≤ m := Nat.lt_succ_iff.mp hl
  simp only [Nat.add_one_sub_one, mul_ite, mul_zero]
  split_ifs with h1 h2 h2
  · rw [Nat.choose_symm hin, Nat.choose_symm hlm,
      show (-1 : ℝ) ^ (m - l) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ l by
        rw [show m = (m - l) + l by omega, pow_add]; simp [mul_assoc, ← mul_pow]]
    ring
  · omega
  · omega
  · rfl

private lemma trigRedCoeff_eq_coeff_sum (b n m k : ℕ) :
    (-1 : ℝ) ^ b * trigRedCoeff n m k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * (n.choose j : ℝ) * (m.choose (k - j) : ℝ) := by
  rw [trigRedCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (-1 : ℝ) ^ b * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ (b + k + j) := by
    rw [show b + k + j = (b + (k - j)) + 2 * j by omega, pow_add, pow_add, pow_mul]; norm_num
  rw [← mul_assoc, ← mul_assoc, hpow]

private lemma cos_pow_mul_sin_pow_complex (n m : ℕ) (x : ℝ) :
    (cos x : ℂ) ^ n * (sin x : ℂ) ^ m =
      ((-Complex.I) ^ m / (2 : ℂ) ^ (n + m)) *
        ∑ k ∈ Finset.range (n + m + 1),
          (trigRedCoeff n m k : ℂ) *
            Complex.exp ((((n + m : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I) := by
  let z : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : (cos x : ℂ) = (z⁻¹ + z) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; simp [z, ← Complex.exp_neg, neg_mul, add_comm]
  have hsin : (sin x : ℂ) = (-z⁻¹ + z) * (-Complex.I) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]; simp only [z, ← Complex.exp_neg, neg_mul]; ring
  rw [hcos, hsin, div_pow, div_pow, mul_pow, pow_add]
  have hfac :
      ((z⁻¹ + z) ^ n / (2 : ℂ) ^ n) * (((-z⁻¹ + z) ^ m * (-Complex.I) ^ m) / (2 : ℂ) ^ m) =
        ((-Complex.I) ^ m / ((2 : ℂ) ^ n * (2 : ℂ) ^ m)) *
          ((z⁻¹ + z) ^ n * (-z⁻¹ + z) ^ m) := by ring
  rw [hfac]; congr 1
  rw [add_pow, add_pow, Finset.sum_mul_sum]
  have hzpow (q : ℤ) : z ^ q = Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I) := by
    rw [← Complex.exp_intCast_mul, mul_assoc]
  have hexp (i l : ℕ) (hi : i ≤ n) (hl : l ≤ m) :
      ((z⁻¹) ^ i * z ^ (n - i) * (n.choose i : ℂ)) *
          ((-z⁻¹) ^ l * z ^ (m - l) * (m.choose l : ℂ)) =
        ((-1 : ℂ) ^ l * (n.choose i : ℂ) * (m.choose l : ℂ)) *
          Complex.exp ((((n + m : ℕ) : ℤ) - 2 * ((i + l : ℕ) : ℤ)) * (x : ℂ) * Complex.I) := by
    rw [show (-z⁻¹) ^ l = (-1 : ℂ) ^ l * (z⁻¹) ^ l by rw [neg_eq_neg_one_mul, mul_pow]]
    have hpow : (z⁻¹) ^ i * z ^ (n - i) * ((z⁻¹) ^ l * z ^ (m - l)) =
        z ^ (((n + m : ℕ) : ℤ) - 2 * ((i + l : ℕ) : ℤ)) := by
      simp only [inv_pow]
      simp only [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz]
      congr 1; zify [hi, hl]; omega
    calc ((z⁻¹) ^ i * z ^ (n - i) * (n.choose i : ℂ)) *
          ((-1 : ℂ) ^ l * (z⁻¹) ^ l * z ^ (m - l) * (m.choose l : ℂ))
        = ((-1 : ℂ) ^ l * (n.choose i : ℂ) * (m.choose l : ℂ)) *
            ((z⁻¹) ^ i * z ^ (n - i) * ((z⁻¹) ^ l * z ^ (m - l))) := by ring
      _ = ((-1 : ℂ) ^ l * (n.choose i : ℂ) * (m.choose l : ℂ)) *
            z ^ (((n + m : ℕ) : ℤ) - 2 * ((i + l : ℕ) : ℤ)) := by rw [hpow]
      _ = _ := by rw [hzpow]; push_cast; rfl
  calc (∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        ((z⁻¹) ^ i * z ^ (n - i) * (n.choose i : ℂ)) *
          ((-z⁻¹) ^ l * z ^ (m - l) * (m.choose l : ℂ)))
      = ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.range (n + m + 1),
            if i + l = k then
              ((-1 : ℂ) ^ l * (n.choose i : ℂ) * (m.choose l : ℂ)) *
                Complex.exp ((((n + m : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I)
            else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_range] at hi hl
        rw [hexp i l (by omega) (by omega), Finset.sum_ite_eq]
        exact (ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm).symm
    _ = ∑ k ∈ Finset.range (n + m + 1), (trigRedCoeff n m k : ℂ) *
          Complex.exp ((((n + m : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I) := by
        simp_rw [Finset.sum_comm (s := Finset.range (m + 1)) (t := Finset.range (n + m + 1))]
        rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.range (n + m + 1))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hite (i l : ℕ) :
            (if i + l = k then
                ((-1 : ℂ) ^ l * (n.choose i : ℂ) * (m.choose l : ℂ)) *
                  Complex.exp ((((n + m : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I)
              else 0) =
              (if i + l = k then (-1 : ℂ) ^ l * (n.choose i : ℂ) * (m.choose l : ℂ) else 0) *
                Complex.exp ((((n + m : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I) := by
          split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_mul]
        congr 1; rw [trigRedCoeff_eq_double_sum]; norm_cast

private lemma sum_range_two_mul_succ (f : ℕ → ℂ) (s : ℕ) :
    (∑ k ∈ Finset.range (2 * s + 1), f k) =
      (∑ k ∈ Finset.range s, (f k + f (2 * s - k))) + f s := by
  rw [show 2 * s + 1 = (s + 1) + s by omega, Finset.sum_range_add, Finset.sum_range_succ,
    ← Finset.sum_range_reflect (fun k ↦ f (s + 1 + k)) s]
  have href :
      (∑ k ∈ Finset.range s, f (s + 1 + (s - 1 - k))) = ∑ k ∈ Finset.range s, f (2 * s - k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; congr 1; omega
  rw [href, add_right_comm, Finset.sum_add_distrib]

private lemma sum_range_two_mul_add_two (f : ℕ → ℂ) (s : ℕ) :
    (∑ k ∈ Finset.range (2 * s + 2), f k) =
      ∑ k ∈ Finset.range (s + 1), (f k + f (2 * s + 1 - k)) := by
  rw [show 2 * s + 2 = (s + 1) + (s + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun k ↦ f (s + 1 + k)) (s + 1)]
  have href :
      (∑ k ∈ Finset.range (s + 1), f (s + 1 + (s + 1 - 1 - k))) =
        ∑ k ∈ Finset.range (s + 1), f (2 * s + 1 - k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; congr 1; omega
  rw [href, Finset.sum_add_distrib]

private lemma trigRed_cos_sum_eq {n b N : ℕ} (hN : N = n + 2 * b) (s : ℕ) (hs : 2 * s ≤ N + 1)
    (x : ℝ) :
    ∑ k ∈ Finset.range s,
        ((trigRedCoeff n (2 * b) k : ℂ) *
            Complex.exp ((((N : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I) +
          (trigRedCoeff n (2 * b) (N - k) : ℂ) *
            Complex.exp ((((N : ℕ) : ℤ) - 2 * ((N - k : ℕ) : ℤ)) * (x : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range s, 2 * (trigRedCoeff n (2 * b) k : ℂ) *
        Complex.cos (((n + 2 * b - 2 * k : ℕ) : ℂ) * (x : ℂ)) := by
  subst hN
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : 2 * k ≤ n + 2 * b := by rw [Finset.mem_range] at hk; omega
  rw [trigRedCoeff_symm n (2 * b) k (by omega), (even_two_mul b).neg_one_pow, one_mul]
  have he1 : ((((n + 2 * b : ℕ) : ℤ) - 2 * (k : ℤ)) : ℂ) * (x : ℂ) =
      ((n + 2 * b - 2 * k : ℕ) : ℂ) * (x : ℂ) := by rw [Nat.cast_sub hk']; push_cast; ring
  have he2 : ((((n + 2 * b : ℕ) : ℤ) - 2 * ((n + 2 * b - k : ℕ) : ℤ)) : ℂ) * (x : ℂ) =
      -(((n + 2 * b - 2 * k : ℕ) : ℂ) * (x : ℂ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hk']; push_cast; ring
  rw [he1, he2, ← mul_add, Complex.cos]; ring

private lemma trigRed_sin_sum_eq {n b N : ℕ} (hN : N = n + (2 * b + 1)) (s : ℕ)
    (hs : 2 * s ≤ N + 1) (x : ℝ) :
    ∑ k ∈ Finset.range s,
        ((trigRedCoeff n (2 * b + 1) k : ℂ) *
            Complex.exp ((((N : ℕ) : ℤ) - 2 * (k : ℤ)) * (x : ℂ) * Complex.I) +
          (trigRedCoeff n (2 * b + 1) (N - k) : ℂ) *
            Complex.exp ((((N : ℕ) : ℤ) - 2 * ((N - k : ℕ) : ℤ)) * (x : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range s, 2 * Complex.I * (trigRedCoeff n (2 * b + 1) k : ℂ) *
        Complex.sin (((n + (2 * b + 1) - 2 * k : ℕ) : ℂ) * (x : ℂ)) := by
  subst hN
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : 2 * k ≤ n + (2 * b + 1) := by rw [Finset.mem_range] at hk; omega
  rw [trigRedCoeff_symm n (2 * b + 1) k (by omega), (odd_two_mul_add_one b).neg_one_pow,
    neg_one_mul]
  have he1 : ((((n + (2 * b + 1) : ℕ) : ℤ) - 2 * (k : ℤ)) : ℂ) * (x : ℂ) =
      ((n + (2 * b + 1) - 2 * k : ℕ) : ℂ) * (x : ℂ) := by rw [Nat.cast_sub hk']; push_cast; ring
  have he2 : ((((n + (2 * b + 1) : ℕ) : ℤ) - 2 * ((n + (2 * b + 1) - k : ℕ) : ℤ)) : ℂ) *
      (x : ℂ) = -(((n + (2 * b + 1) - 2 * k : ℕ) : ℂ) * (x : ℂ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hk']; push_cast; ring
  rw [he1, he2, Complex.sin]; push_cast
  ring_nf; rw [Complex.I_sq]; ring

private lemma trigRed_cos_re (n m b s : ℕ) (hge : 1 ≤ n + m) (x : ℝ) :
    ((-1 : ℂ) ^ b / (2 : ℂ) ^ (n + m) *
        ∑ k ∈ Finset.range s,
          2 * (trigRedCoeff n m k : ℂ) * Complex.cos (((n + m - 2 * k : ℕ) : ℂ) * (x : ℂ))).re =
      ∑ k ∈ Finset.range s, ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * (n.choose j : ℝ) * (m.choose (k - j) : ℝ) *
          cos (((n + m - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (n + m - 1) := by
  have hcast (q : ℕ) : Complex.cos ((q : ℂ) * (x : ℂ)) = ((cos ((q : ℝ) * x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
  have hmul :
      (-1 : ℂ) ^ b / (2 : ℂ) ^ (n + m) *
          ∑ k ∈ Finset.range s,
            2 * (trigRedCoeff n m k : ℂ) * Complex.cos (((n + m - 2 * k : ℕ) : ℂ) * (x : ℂ)) =
        ((∑ k ∈ Finset.range s, ((-1 : ℝ) ^ b * trigRedCoeff n m k) *
          cos (((n + m - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (n + m - 1) : ℝ) : ℂ) := by
    simp_rw [hcast]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : (2 : ℂ) ^ (n + m) = 2 * (2 : ℂ) ^ (n + m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hge, pow_add, pow_one, mul_comm]
    have hne : (2 : ℂ) ^ (n + m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h2]; field_simp
  rw [hmul, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trigRedCoeff_eq_coeff_sum, Finset.sum_mul]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

private lemma trigRed_sin_re (n m b s : ℕ) (hge : 1 ≤ n + m) (x : ℝ) :
    ((-1 : ℂ) ^ b * (-Complex.I) / (2 : ℂ) ^ (n + m) *
        ∑ k ∈ Finset.range s,
          2 * Complex.I * (trigRedCoeff n m k : ℂ) *
            Complex.sin (((n + m - 2 * k : ℕ) : ℂ) * (x : ℂ))).re =
      ∑ k ∈ Finset.range s, ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * (n.choose j : ℝ) * (m.choose (k - j) : ℝ) *
          sin (((n + m - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (n + m - 1) := by
  have hcast (q : ℕ) : Complex.sin ((q : ℂ) * (x : ℂ)) = ((sin ((q : ℝ) * x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_sin]
  have hmul :
      (-1 : ℂ) ^ b * (-Complex.I) / (2 : ℂ) ^ (n + m) *
          ∑ k ∈ Finset.range s,
            2 * Complex.I * (trigRedCoeff n m k : ℂ) *
              Complex.sin (((n + m - 2 * k : ℕ) : ℂ) * (x : ℂ)) =
        ((∑ k ∈ Finset.range s, ((-1 : ℝ) ^ b * trigRedCoeff n m k) *
          sin (((n + m - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (n + m - 1) : ℝ) : ℂ) := by
    simp_rw [hcast]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : (2 : ℂ) ^ (n + m) = 2 * (2 : ℂ) ^ (n + m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hge, pow_add, pow_one, mul_comm]
    have hne : (2 : ℂ) ^ (n + m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h2]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [hmul, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trigRedCoeff_eq_coeff_sum, Finset.sum_mul]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- Power-reduction identity for `(cos x) ^ (2 * a) * (sin x) ^ (2 * b)`. -/
theorem cos_pow_mul_sin_pow_even_even (a b : ℕ) (x : ℝ) :
    cos x ^ (2 * a) * sin x ^ (2 * b) =
      (∑ k ∈ Finset.range (a + b), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a).choose j : ℝ) * ((2 * b).choose (k - j) : ℝ) *
          cos (((2 * a + 2 * b - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (2 * a + 2 * b - 1)) +
      ∑ j ∈ Finset.range (a + b + 1),
        (-1 : ℝ) ^ (a + j) * ((2 * a).choose j : ℝ) *
          ((2 * b).choose (a + b - j) : ℝ) / (2 : ℝ) ^ (2 * a + 2 * b) := by
  rcases eq_or_ne (a + b) 0 with hab | hab
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp
  have hc := cos_pow_mul_sin_pow_complex (2 * a) (2 * b) x
  have hs : 2 * a + 2 * b = 2 * (a + b) := by omega
  have hmid :
      (trigRedCoeff (2 * a) (2 * b) (a + b) : ℂ) *
          Complex.exp ((((2 * (a + b) : ℕ) : ℤ) - 2 * ((a + b : ℕ) : ℤ)) *
            (x : ℂ) * Complex.I) = (trigRedCoeff (2 * a) (2 * b) (a + b) : ℂ) := by
    have hz : (((2 * (a + b) : ℕ) : ℤ) - 2 * ((a + b : ℕ) : ℤ) : ℂ) = 0 := by push_cast; ring
    rw [hz, zero_mul, zero_mul, Complex.exp_zero, mul_one]
  rw [hs, sum_range_two_mul_succ _ (a + b), trigRed_cos_sum_eq hs.symm (a + b) (by omega) x,
    hmid, ← hs, show (-Complex.I) ^ (2 * b) = (-1 : ℂ) ^ b by
      rw [pow_mul, neg_sq, Complex.I_sq]] at hc
  have hre := congrArg Complex.re hc
  have hlhs : ((cos x : ℂ) ^ (2 * a) * (sin x : ℂ) ^ (2 * b)).re =
      cos x ^ (2 * a) * sin x ^ (2 * b) := by norm_cast
  have hmid_re :
      ((-1 : ℂ) ^ b / (2 : ℂ) ^ (2 * a + 2 * b) *
          (trigRedCoeff (2 * a) (2 * b) (a + b) : ℂ)).re =
        ((-1 : ℝ) ^ b * trigRedCoeff (2 * a) (2 * b) (a + b)) / (2 : ℝ) ^ (2 * a + 2 * b) := by
    rw [show (-1 : ℂ) ^ b / (2 : ℂ) ^ (2 * a + 2 * b) *
          (trigRedCoeff (2 * a) (2 * b) (a + b) : ℂ) =
        ((((-1 : ℝ) ^ b * trigRedCoeff (2 * a) (2 * b) (a + b)) /
          (2 : ℝ) ^ (2 * a + 2 * b) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hlhs, mul_add, Complex.add_re, trigRed_cos_re (2 * a) (2 * b) b (a + b) (by omega) x,
    hmid_re] at hre
  rw [hre]; congr 1
  rw [trigRedCoeff_eq_coeff_sum]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (-1 : ℝ) ^ (b + (a + b) + j) = (-1 : ℝ) ^ (a + j) by
    rw [show b + (a + b) + j = (a + j) + 2 * b by omega, pow_add,
      (even_two_mul b).neg_one_pow, mul_one]]

/-- Power-reduction identity for `(cos x) ^ (2 * a + 1) * (sin x) ^ (2 * b)`. -/
theorem cos_pow_mul_sin_pow_odd_even (a b : ℕ) (x : ℝ) :
    cos x ^ (2 * a + 1) * sin x ^ (2 * b) =
      ∑ k ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a + 1).choose j : ℝ) * ((2 * b).choose (k - j) : ℝ) *
          cos (((2 * a + 1 + 2 * b - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (2 * a + 2 * b) := by
  have hc := cos_pow_mul_sin_pow_complex (2 * a + 1) (2 * b) x
  have hs : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by omega
  rw [hs, sum_range_two_mul_add_two _ (a + b),
    trigRed_cos_sum_eq hs.symm (a + b + 1) (by omega) x, ← hs,
    show (-Complex.I) ^ (2 * b) = (-1 : ℂ) ^ b by rw [pow_mul, neg_sq, Complex.I_sq]] at hc
  have hre := congrArg Complex.re hc
  have hlhs : ((cos x : ℂ) ^ (2 * a + 1) * (sin x : ℂ) ^ (2 * b)).re =
      cos x ^ (2 * a + 1) * sin x ^ (2 * b) := by norm_cast
  rw [hlhs, trigRed_cos_re (2 * a + 1) (2 * b) b (a + b + 1) (by omega) x,
    show 2 * a + 1 + 2 * b - 1 = 2 * a + 2 * b by omega] at hre
  exact hre

/-- Power-reduction identity for `(cos x) ^ (2 * a) * (sin x) ^ (2 * b + 1)`. -/
theorem cos_pow_mul_sin_pow_even_odd (a b : ℕ) (x : ℝ) :
    cos x ^ (2 * a) * sin x ^ (2 * b + 1) =
      ∑ k ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a).choose j : ℝ) * ((2 * b + 1).choose (k - j) : ℝ) *
          sin (((2 * a + (2 * b + 1) - 2 * k : ℕ) : ℝ) * x) / (2 : ℝ) ^ (2 * a + 2 * b) := by
  have hc := cos_pow_mul_sin_pow_complex (2 * a) (2 * b + 1) x
  have hs : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by omega
  rw [hs, sum_range_two_mul_add_two _ (a + b),
    trigRed_sin_sum_eq hs.symm (a + b + 1) (by omega) x, ← hs,
    show (-Complex.I) ^ (2 * b + 1) = (-1 : ℂ) ^ b * (-Complex.I) by
      rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]] at hc
  have hre := congrArg Complex.re hc
  have hlhs : ((cos x : ℂ) ^ (2 * a) * (sin x : ℂ) ^ (2 * b + 1)).re =
      cos x ^ (2 * a) * sin x ^ (2 * b + 1) := by norm_cast
  rw [hlhs, trigRed_sin_re (2 * a) (2 * b + 1) b (a + b + 1) (by omega) x,
    show 2 * a + (2 * b + 1) - 1 = 2 * a + 2 * b by omega] at hre
  exact hre

/-- Power-reduction identity for `(cos x) ^ (2 * a + 1) * (sin x) ^ (2 * b + 1)`. -/
theorem cos_pow_mul_sin_pow_odd_odd (a b : ℕ) (x : ℝ) :
    cos x ^ (2 * a + 1) * sin x ^ (2 * b + 1) =
      ∑ k ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (b + k + j) * ((2 * a + 1).choose j : ℝ) *
          ((2 * b + 1).choose (k - j) : ℝ) *
          sin (((2 * a + 1 + (2 * b + 1) - 2 * k : ℕ) : ℝ) * x) /
            (2 : ℝ) ^ (2 * a + 2 * b + 1) := by
  have hc := cos_pow_mul_sin_pow_complex (2 * a + 1) (2 * b + 1) x
  have hs : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by omega
  have hmid : trigRedCoeff (2 * a + 1) (2 * b + 1) (a + b + 1) = 0 := by
    have hsym := trigRedCoeff_symm (2 * a + 1) (2 * b + 1) (a + b + 1) (by omega)
    rw [show 2 * a + 1 + (2 * b + 1) - (a + b + 1) = a + b + 1 by omega,
      (odd_two_mul_add_one b).neg_one_pow, neg_one_mul] at hsym
    linarith
  rw [hs, sum_range_two_mul_succ _ (a + b + 1),
    trigRed_sin_sum_eq hs.symm (a + b + 1) (by omega) x, hmid, Complex.ofReal_zero, zero_mul,
    add_zero, ← hs, show (-Complex.I) ^ (2 * b + 1) = (-1 : ℂ) ^ b * (-Complex.I) by
      rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]] at hc
  have hre := congrArg Complex.re hc
  have hlhs : ((cos x : ℂ) ^ (2 * a + 1) * (sin x : ℂ) ^ (2 * b + 1)).re =
      cos x ^ (2 * a + 1) * sin x ^ (2 * b + 1) := by norm_cast
  rw [hlhs, trigRed_sin_re (2 * a + 1) (2 * b + 1) b (a + b + 1) (by omega) x,
    show 2 * a + 1 + (2 * b + 1) - 1 = 2 * a + 2 * b + 1 by omega] at hre
  exact hre

end Real
