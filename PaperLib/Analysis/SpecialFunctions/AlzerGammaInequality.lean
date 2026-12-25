module

public import PaperLib.Analysis.SpecialFunctions.AlzerInequality

/-!
# Alzer's Two-Sided Incomplete Gamma Inequality (Integer-Order API)

This module provides the integer-order specialization of Alzer's two-sided exponential-power
bounds from `PaperLib.Analysis.SpecialFunctions.AlzerInequality` (`Alzer 1997`, *Math. Comp.*
**66**, 771–778, Theorem 1):
$$
  1 - (1 - e^{-x})^n \le Q(n, x) \le 1 - (1 - e^{-\eta_n x})^n
  \qquad (n \ge 1,\ x \ge 0),
$$
where $\eta_n = (n!)^{-1/n}$ (`Real.alzerScale n`, defined as `Real.alzerLowerConst n`).

## Main declarations

- `Real.alzerScale`: the Alzer exponential scaling factor $\eta_n = \mathrm{alzerLowerConst}(n)$,
  with unfolding lemma `Real.alzerScale_def` and positivity/range bounds `Real.alzerScale_pos`,
  `Real.alzerScale_lt_one`, `Real.alzerScale_le_one`, `Real.alzerScale_rpow_natCast`.
- `Real.one_sub_one_sub_exp_pow_le_regularizedUpperGamma`: lower bound
  $1 - (1 - e^{-x})^n \le Q(n, x)$ for $n \ge 1$ and $x \ge 0$.
- `Real.regularizedUpperGamma_le_one_sub_one_sub_exp_pow`: upper bound
  $Q(n, x) \le 1 - (1 - e^{-\eta_n x})^n$ for $n \ge 1$ and $x \ge 0$.
- `Real.exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow`: finite Poisson tail sum upper bound
  for all $n \in \mathbb{N}$ and $x \ge 0$ (complementing
  `Real.one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial` from `AlzerInequality`).
- `Real.alzer_gamma_equality_one`, `Real.alzer_gamma_strict_two`: exact equality at $n = 1$
  and non-degeneracy witness (`alzerScale 2 < 1` with both bounds) at $n = 2, x = 1$.

## References

* Seyed Mohammad Azimi-Abarghouyi, Harpreet S. Dhillon, Leandros Tassiulas, *Fundamentals of
  Clustered Molecular Nanonetworks*, arXiv:2208.14213 (2022) (source licensed under CC0 1.0).
-/

noncomputable section

public section

namespace Real

/-! ### Alzer exponential scaling factor -/

/-- The Alzer exponential scaling constant `η_n = (n!) ^ (-1 / n)` for `n : ℕ`,
defined as the integer specialization of `Real.alzerLowerConst`. -/
@[expose] def alzerScale (n : ℕ) : ℝ :=
  alzerLowerConst n

/-- Definitional unfolding of `Real.alzerScale`. -/
theorem alzerScale_def (n : ℕ) :
    alzerScale n = ((n.factorial : ℝ)) ^ (-(1 / (n : ℝ))) :=
  alzerLowerConst_natCast_eq n

/-- At `n = 0`, `Real.alzerScale 0 = 1`. -/
@[simp, grind =]
theorem alzerScale_zero : alzerScale 0 = 1 := by
  simpa [alzerScale] using alzerLowerConst_zero

/-- At `n = 1`, `Real.alzerScale 1 = 1`. -/
@[simp, grind =]
theorem alzerScale_one : alzerScale 1 = 1 := by
  simpa [alzerScale] using alzerLowerConst_one

/-- `Real.alzerScale n` is strictly positive for every `n : ℕ`. -/
theorem alzerScale_pos (n : ℕ) : 0 < alzerScale n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact alzerLowerConst_pos (Nat.cast_pos.2 hn)

/-- Raising `Real.alzerScale n` to the `n`-th power recovers `(n!)⁻¹` for `1 ≤ n`. -/
theorem alzerScale_rpow_natCast {n : ℕ} (hn : 1 ≤ n) :
    alzerScale n ^ n = ((n.factorial : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  rw [alzerScale_def, ← rpow_natCast, ← rpow_mul hfac_pos.le]
  have hexp : -(1 / (n : ℝ)) * (n : ℝ) = (-1 : ℝ) := by
    rw [neg_mul, one_div_mul_cancel hn_pos.ne']
  rw [hexp, rpow_neg_one]

/-- For every `n ≥ 2`, `Real.alzerScale n < 1`. -/
theorem alzerScale_lt_one {n : ℕ} (hn : 2 ≤ n) : alzerScale n < 1 :=
  alzerLowerConst_lt_one (by exact_mod_cast hn)

/-- For every `n : ℕ`, `Real.alzerScale n ≤ 1`. -/
theorem alzerScale_le_one (n : ℕ) : alzerScale n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact alzerLowerConst_le_one (Nat.one_le_cast.2 hn)

/-! ### Alzer's two-sided inequalities -/

/-- **Alzer's lower bound** (`Alzer 1997`, Theorem 1): for every positive integer `n ≥ 1` and
`x ≥ 0`, `1 - (1 - exp (-x)) ^ n ≤ Real.regularizedUpperGamma n x`. -/
theorem one_sub_one_sub_exp_pow_le_regularizedUpperGamma
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ n ≤ regularizedUpperGamma n x := by
  simpa [rpow_natCast] using regularizedUpperGamma_ge_one_sub (Nat.one_le_cast.2 hn) hx

/-- **Alzer's upper bound** (`Alzer 1997`, Theorem 1): for every positive integer `n ≥ 1` and
`x ≥ 0`, `Real.regularizedUpperGamma n x ≤ 1 - (1 - exp (-Real.alzerScale n * x)) ^ n`. -/
theorem regularizedUpperGamma_le_one_sub_one_sub_exp_pow
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    regularizedUpperGamma n x ≤ 1 - (1 - Real.exp (-alzerScale n * x)) ^ n := by
  simpa [alzerScale, neg_mul, rpow_natCast] using
    regularizedUpperGamma_le_one_sub (Nat.one_le_cast.2 hn) hx

/-! ### Finite Poisson upper-tail sum form -/

/-- Upper Alzer inequality expressed directly on the finite Poisson upper-tail sum
`exp (-x) * ∑ k ∈ Finset.range n, x ^ k / k!` for every `n : ℕ` and `x ≥ 0`. -/
theorem exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) ≤
      1 - (1 - Real.exp (-alzerScale n * x)) ^ n := by
  simpa [alzerScale, neg_mul] using exp_mul_sum_div_factorial_le_one_sub_exp_pow n hx

/-! ### Special cases -/

/-- At `n = 1`, both Alzer bounds coincide with `exp (-x)`. -/
theorem alzer_gamma_equality_one {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ 1 = regularizedUpperGamma 1 x ∧
      regularizedUpperGamma 1 x = 1 - (1 - Real.exp (-alzerScale 1 * x)) ^ 1 := by
  rw [regularizedUpperGamma_one_left hx, alzerScale_one]
  simp

/-- At `n = 2` and `x = 1`, both Alzer inequalities hold and `alzerScale 2 < 1`. -/
theorem alzer_gamma_strict_two :
    alzerScale 2 < 1 ∧
      1 - (1 - Real.exp (-1)) ^ 2 ≤ regularizedUpperGamma 2 1 ∧
      regularizedUpperGamma 2 1 ≤ 1 - (1 - Real.exp (-alzerScale 2 * 1)) ^ 2 :=
  ⟨alzerScale_lt_one le_rfl,
    one_sub_one_sub_exp_pow_le_regularizedUpperGamma (by norm_num) zero_le_one,
    regularizedUpperGamma_le_one_sub_one_sub_exp_pow (by norm_num) zero_le_one⟩

end Real

end

end
