module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Cesàro Kernels and Discrete Fractional Binomial Coefficients

Defines the Cesàro kernel (discrete fractional binomial coefficient)
`DiscreteFractional.cesaroKernel` of arbitrary real order $\nu \in \mathbb{R}$ and integer lag
$j \in \mathbb{N}$ via the binomial-ring multichoose operation `Ring.multichoose ν j`. Unlike the
naive Gamma-ratio formula $\Gamma(\nu + j) / (\Gamma(\nu)\,\Gamma(j + 1))$, which degenerates to
$0$ at nonpositive integer orders $\nu \in -\mathbb{N}$ under totalized Gamma division by zero,
defining `cesaroKernel` combinatorially via ascending Pochhammer polynomials preserves exact
boundary behavior at every $\nu \in \mathbb{R}$, including the Kronecker identity
$k^0(j) = \delta_{j, 0}$ and the backward-difference kernel $k^{-1}(j)$.

## Main declarations

* `DiscreteFractional.cesaroKernel`, `DiscreteFractional.cesaroKernel_def`,
  `DiscreteFractional.cesaroKernel_apply`: Cesàro kernel $k^\nu(j) = \mathrm{multichoose}(\nu, j)$
  and its definitional unfolding lemmas.
* `DiscreteFractional.cesaroKernel_zero_right`, `DiscreteFractional.cesaroKernel_one_right`,
  `DiscreteFractional.cesaroKernel_zero_left`, `DiscreteFractional.cesaroKernel_one_left`,
  `DiscreteFractional.cesaroKernel_neg_one`, `DiscreteFractional.cesaroKernel_two_left`,
  `DiscreteFractional.cesaroKernel_natCast_succ`, `DiscreteFractional.cesaroKernel_natCast`: exact
  closed-form evaluations at boundary lags and integer orders.
* `DiscreteFractional.cesaroKernel_eq_ascPochhammer`,
  `DiscreteFractional.cesaroKernel_eq_prod_range`,
  `DiscreteFractional.cesaroKernel_succ_right`, `DiscreteFractional.cesaroKernel_succ_succ`,
  `DiscreteFractional.cesaroKernel_succ_left`: Pochhammer closed form, ratio recurrence in $j$,
  Pascal relation, and cumulative-sum recurrence in $\nu$.
* `DiscreteFractional.cesaroKernel_pos`, `DiscreteFractional.cesaroKernel_nonneg`,
  `DiscreteFractional.one_le_cesaroKernel`, `DiscreteFractional.cesaroKernel_succ_le_of_le_one`,
  `DiscreteFractional.cesaroKernel_mono_left`:
  positivity, nonnegativity, and monotonicity regimes for $\nu \ge 0$.
* `DiscreteFractional.cesaroKernel_eq_gamma_div`,
  `DiscreteFractional.cesaroKernel_eq_gamma_div_of_pos`,
  `DiscreteFractional.cesaroKernel_eq_gammaChoose`,
  `DiscreteFractional.gamma_div_zero_zero_ne_cesaroKernel`,
  `DiscreteFractional.gamma_div_neg_one_one_ne_cesaroKernel`: exact Euler Gamma-ratio bridge away
  from nonpositive integer poles and sharp totalized-Gamma contrast witnesses.
* `DiscreteFractional.sum_antidiagonal_cesaroKernel`,
  `DiscreteFractional.sum_range_cesaroKernel_mul`,
  `DiscreteFractional.sum_range_cesaroKernel_neg_cancel`: unconditional Chu–Vandermonde Cauchy
  product / semigroup convolution identity for all $\alpha, \beta \in \mathbb{R}$.
* `DiscreteFractional.contDiff_cesaroKernel`, `DiscreteFractional.continuous_cesaroKernel`:
  $C^\infty$-smoothness and continuity in the fractional order $\nu \in \mathbb{R}$.

## References

* J. Alberto Conejero, Òscar Garibo-i-Orts, Carlos Lizama, *Recovering discrete delayed
  fractional equations from trajectories*, arXiv:2309.03830 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset Polynomial

namespace DiscreteFractional

/-! ### Definition and Core Algebraic Evaluations -/

/-- The Cesàro kernel (discrete fractional binomial coefficient) of real order `ν : ℝ` at lag
`j : ℕ`, defined combinatorially via `Ring.multichoose ν j`. For `ν > 0` it equals
`Γ(ν + j) / (Γ(ν) * Γ(j + 1))`, while at `ν = 0` it yields the exact Kronecker delta
`if j = 0 then 1 else 0`. -/
noncomputable def cesaroKernel (ν : ℝ) (j : ℕ) : ℝ :=
  Ring.multichoose ν j

/-- Function-level definitional unfolding of `DiscreteFractional.cesaroKernel`. -/
theorem cesaroKernel_def (ν : ℝ) : cesaroKernel ν = fun j ↦ Ring.multichoose ν j := by
  rfl

/-- Pointwise definitional unfolding of `DiscreteFractional.cesaroKernel`. -/
theorem cesaroKernel_apply (ν : ℝ) (j : ℕ) : cesaroKernel ν j = Ring.multichoose ν j := by
  rfl

/-- At lag `j = 0`, the Cesàro kernel equals `1` for every real order `ν`. -/
@[simp, grind =] theorem cesaroKernel_zero_right (ν : ℝ) : cesaroKernel ν 0 = 1 := by
  rw [cesaroKernel_apply, Ring.multichoose_zero_right]

/-- At lag `j = 1`, the Cesàro kernel equals the order `ν`. -/
@[simp, grind =] theorem cesaroKernel_one_right (ν : ℝ) : cesaroKernel ν 1 = ν := by
  rw [cesaroKernel_apply, Ring.multichoose_one_right]

/-- At order `ν = 0`, the Cesàro kernel reduces to the Kronecker delta `δ_{j, 0}`. -/
@[simp, grind =] theorem cesaroKernel_zero_left (j : ℕ) :
    cesaroKernel 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp
  | succ k =>
    rw [cesaroKernel_apply, Ring.multichoose_zero_succ]
    simp

/-- At order `ν = 1`, the Cesàro kernel is identically `1` for every lag `j`. -/
@[simp, grind =] theorem cesaroKernel_one_left (j : ℕ) : cesaroKernel 1 j = 1 := by
  rw [cesaroKernel_apply, Ring.multichoose_one]

/-- At order `ν = -1`, the Cesàro kernel is the first backward-difference kernel
`1, -1, 0, 0, ...`. -/
@[simp, grind =] theorem cesaroKernel_neg_one (j : ℕ) :
    cesaroKernel (-1) j = if j = 0 then 1 else if j = 1 then -1 else 0 := by
  have hneg := Ring.choose_neg' (-1 : ℝ) j
  rw [neg_neg] at hneg
  have hchoose : Ring.choose (1 : ℝ) j = ((Nat.choose 1 j : ℕ) : ℝ) := by
    simpa only [Nat.cast_one] using Ring.choose_natCast (R := ℝ) 1 j
  have hpow : (Int.negOnePow j • Ring.multichoose (-1 : ℝ) j) =
      (-1 : ℝ) ^ j * cesaroKernel (-1) j := by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, cesaroKernel_apply]
  rw [hchoose, hpow] at hneg
  have hmul : cesaroKernel (-1) j = (-1 : ℝ) ^ j * ((Nat.choose 1 j : ℕ) : ℝ) := by
    have := congrArg ((-1 : ℝ) ^ j * ·) hneg
    simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using this.symm
  rcases j with _ | _ | k
  · simp [hmul]
  · simp [hmul]
  · have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hmul, h0]

/-- At order `ν = 2`, the Cesàro kernel evaluates linearly to `j + 1`. -/
theorem cesaroKernel_two_left (j : ℕ) : cesaroKernel 2 j = (j : ℝ) + 1 := by
  rw [cesaroKernel_apply, Ring.multichoose_two]

/-- At positive integer order `n + 1 : ℕ`, the Cesàro kernel coincides with the binomial
coefficient `(n + j).choose j`. -/
theorem cesaroKernel_natCast_succ (n j : ℕ) :
    cesaroKernel ((n + 1 : ℕ) : ℝ) j = ((Nat.choose (n + j) j : ℕ) : ℝ) := by
  rw [cesaroKernel_apply, Ring.multichoose_eq,
    show (((n + 1 : ℕ) : ℝ) + (j : ℝ) - 1) = ((n + j : ℕ) : ℝ) by push_cast; ring,
    Ring.choose_natCast]

/-- At any natural number order `n : ℕ`, the Cesàro kernel coincides with
`((n + j - 1).choose j : ℝ)` (including `n = 0`, where both sides equal `δ_{j, 0}`). -/
theorem cesaroKernel_natCast (n j : ℕ) :
    cesaroKernel (n : ℝ) j = ((Nat.choose (n + j - 1) j : ℕ) : ℝ) := by
  cases n with
  | zero =>
    cases j with
    | zero => simp
    | succ k => simp
  | succ n =>
    simpa [Nat.succ_add, Nat.add_sub_cancel] using cesaroKernel_natCast_succ n j

/-- Exact ascending Pochhammer representation `cesaroKernel ν j = (ascPochhammer ℝ j).eval ν / j!`.
-/
theorem cesaroKernel_eq_ascPochhammer (ν : ℝ) (j : ℕ) :
    cesaroKernel ν j = (ascPochhammer ℝ j).eval ν / (Nat.factorial j : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ν j
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, ← cesaroKernel_apply] at h
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact h)

private lemma eval_ascPochhammer_eq_prod_range (ν : ℝ) (j : ℕ) :
    (ascPochhammer ℝ j).eval ν = ∏ m ∈ Finset.range j, (ν + m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Explicit finite-product representation
`cesaroKernel ν j = (∏ m ∈ Finset.range j, (ν + m)) / j!`. -/
theorem cesaroKernel_eq_prod_range (ν : ℝ) (j : ℕ) :
    cesaroKernel ν j = (∏ m ∈ Finset.range j, (ν + m)) / (Nat.factorial j : ℝ) := by
  rw [cesaroKernel_eq_ascPochhammer, eval_ascPochhammer_eq_prod_range]

/-- Multiplicative step recurrence in the lag parameter `j`:
`cesaroKernel ν (j + 1) = (ν + j) / (j + 1) * cesaroKernel ν j`. -/
theorem cesaroKernel_succ_right (ν : ℝ) (j : ℕ) :
    cesaroKernel ν (j + 1) = (ν + (j : ℝ)) / ((j : ℝ) + 1) * cesaroKernel ν j := by
  rw [cesaroKernel_eq_ascPochhammer, cesaroKernel_eq_ascPochhammer,
    ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- Pascal-type identity for `cesaroKernel`:
`cesaroKernel (ν + 1) (j + 1) = cesaroKernel ν (j + 1) + cesaroKernel (ν + 1) j`. -/
theorem cesaroKernel_succ_succ (ν : ℝ) (j : ℕ) :
    cesaroKernel (ν + 1) (j + 1) = cesaroKernel ν (j + 1) + cesaroKernel (ν + 1) j := by
  simp only [cesaroKernel_apply]
  exact Ring.multichoose_succ_succ ν j

/-- Cumulative-sum identity in the order parameter `ν`:
`cesaroKernel (ν + 1) j = ∑ m ∈ Finset.range (j + 1), cesaroKernel ν m`. -/
theorem cesaroKernel_succ_left (ν : ℝ) (j : ℕ) :
    cesaroKernel (ν + 1) j = ∑ m ∈ Finset.range (j + 1), cesaroKernel ν m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cesaroKernel_succ_succ, ih, Finset.sum_range_succ (fun m ↦ cesaroKernel ν m) (j + 1),
      add_comm]

/-! ### Positivity, Nonnegativity, and Monotonicity Regimes -/

/-- For every strictly positive order `ν > 0` and every lag `j : ℕ`, `cesaroKernel ν j > 0`. -/
theorem cesaroKernel_pos {ν : ℝ} (hν : 0 < ν) (j : ℕ) : 0 < cesaroKernel ν j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cesaroKernel_succ_right]
    have hnum : 0 < ν + (j : ℝ) := by positivity
    have hden : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    exact mul_pos (div_pos hnum hden) ih

/-- For every nonnegative order `ν ≥ 0` and every lag `j : ℕ`, `cesaroKernel ν j ≥ 0`. -/
theorem cesaroKernel_nonneg {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) : 0 ≤ cesaroKernel ν j := by
  rcases hν.eq_or_lt with rfl | hpos
  · rw [cesaroKernel_zero_left]
    split_ifs <;> norm_num
  · exact (cesaroKernel_pos hpos j).le

/-- When `1 ≤ ν`, the Cesàro kernel satisfies `1 ≤ cesaroKernel ν j` for every lag `j`. -/
theorem one_le_cesaroKernel {ν : ℝ} (hν : 1 ≤ ν) (j : ℕ) : 1 ≤ cesaroKernel ν j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cesaroKernel_succ_right]
    have hratio : 1 ≤ (ν + (j : ℝ)) / ((j : ℝ) + 1) := by
      rw [one_le_div (by positivity)]
      linarith
    exact one_le_mul_of_one_le_of_one_le hratio ih

/-- When `0 ≤ ν` and `ν ≤ 1`, the Cesàro kernel is nonincreasing in the lag `j`:
`cesaroKernel ν (j + 1) ≤ cesaroKernel ν j`. -/
theorem cesaroKernel_succ_le_of_le_one {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (j : ℕ) :
    cesaroKernel ν (j + 1) ≤ cesaroKernel ν j := by
  rw [cesaroKernel_succ_right]
  have hratio : (ν + (j : ℝ)) / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact mul_le_of_le_one_left (cesaroKernel_nonneg hν0 j) hratio

/-- Monotonicity of `cesaroKernel` in the order parameter `ν` on `[0, ∞)`:
if `0 ≤ α` and `α ≤ β`, then `cesaroKernel α j ≤ cesaroKernel β j`. -/
theorem cesaroKernel_mono_left {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (j : ℕ) :
    cesaroKernel α j ≤ cesaroKernel β j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cesaroKernel_succ_right, cesaroKernel_succ_right]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) ih
      (cesaroKernel_nonneg hα j) (div_nonneg (by linarith) (by positivity))

/-! ### Euler Gamma-Quotient Bridge and Pole-Contrast Witnesses -/

/-- Exact Gamma-quotient formula for `cesaroKernel ν j` whenever `Real.Gamma ν ≠ 0`
(i.e. whenever `ν ∉ {0, -1, -2, ...}`):
`cesaroKernel ν j = Real.Gamma (ν + j) / (Real.Gamma ν * Real.Gamma (j + 1))`. -/
theorem cesaroKernel_eq_gamma_div {ν : ℝ} (hν : Real.Gamma ν ≠ 0) (j : ℕ) :
    cesaroKernel ν j = Real.Gamma (ν + j) / (Real.Gamma ν * Real.Gamma (j + 1)) := by
  induction j with
  | zero =>
    simp [hν]
  | succ j ih =>
    have hadd : ν + (j : ℝ) ≠ 0 := by
      intro h0
      apply hν
      have hneg : ν = -(j : ℝ) := eq_neg_of_add_eq_zero_left h0
      rw [hneg]
      exact Real.Gamma_neg_nat_eq_zero j
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj_gamma : Real.Gamma ((j : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
    rw [cesaroKernel_succ_right, ih]
    have hG1 : Real.Gamma (ν + ((j + 1 : ℕ) : ℝ)) = (ν + (j : ℝ)) * Real.Gamma (ν + (j : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Real.Gamma_add_one hadd
    have hG2 : Real.Gamma (((j + 1 : ℕ) : ℝ) + 1) =
        ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Real.Gamma_add_one hj_pos.ne'
    rw [hG1, hG2]
    field_simp [hν, hj_gamma, hj_pos.ne']

/-- Exact Gamma-quotient formula for `cesaroKernel ν j` on the positive half-line `ν > 0`. -/
theorem cesaroKernel_eq_gamma_div_of_pos {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    cesaroKernel ν j = Real.Gamma (ν + j) / (Real.Gamma ν * Real.Gamma (j + 1)) :=
  cesaroKernel_eq_gamma_div (Real.Gamma_pos_of_pos hν).ne' j

/-- Identification of `cesaroKernel ν j` with `Real.gammaChoose (ν + j - 1) j` whenever
`Real.Gamma ν ≠ 0`. -/
theorem cesaroKernel_eq_gammaChoose {ν : ℝ} (hν : Real.Gamma ν ≠ 0) (j : ℕ) :
    cesaroKernel ν j = Real.gammaChoose (ν + j - 1) j := by
  rw [cesaroKernel_eq_gamma_div hν j, Real.gammaChoose_def]
  have h1 : ν + (j : ℝ) - 1 + 1 = ν + (j : ℝ) := by ring
  have h2 : ν + (j : ℝ) - 1 - (j : ℝ) + 1 = ν := by ring
  rw [h1, h2, mul_comm (Real.Gamma ((j : ℝ) + 1)) (Real.Gamma ν)]

/-- Totalized-Gamma sharpness witness at `ν = 0, j = 0`: Mathlib's totalized Gamma formula
evaluates to `0`, whereas `cesaroKernel 0 0 = 1`. -/
theorem gamma_div_zero_zero_ne_cesaroKernel :
    Real.Gamma (0 + (0 : ℕ)) / (Real.Gamma 0 * Real.Gamma ((0 : ℕ) + 1)) ≠
      cesaroKernel 0 0 := by
  simp

/-- Second totalized-Gamma sharpness witness at `ν = -1, j = 1`: the naive Gamma ratio gives `0`
whereas `cesaroKernel (-1) 1 = -1`. -/
theorem gamma_div_neg_one_one_ne_cesaroKernel :
    Real.Gamma (-1 + (1 : ℕ)) / (Real.Gamma (-1) * Real.Gamma ((1 : ℕ) + 1)) ≠
      cesaroKernel (-1) 1 := by
  simp

/-! ### Unconditional Chu–Vandermonde Semigroup Identity -/

private lemma neg_one_pow_mul_cesaroKernel (ν : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * cesaroKernel ν k = Ring.choose (-ν) k := by
  have h := Ring.choose_neg' ν k
  have hz : (Int.negOnePow k • Ring.multichoose ν k : ℝ) =
      (-1 : ℝ) ^ k * cesaroKernel ν k := by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, cesaroKernel_apply]
  exact (hz.symm.trans h.symm)

/-- Antidiagonal Cauchy-product (Chu–Vandermonde) semigroup identity for Cesàro kernels, valid
unconditionally for all real orders `α, β : ℝ` and all `n : ℕ`. -/
theorem sum_antidiagonal_cesaroKernel (α β : ℝ) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, cesaroKernel α ij.1 * cesaroKernel β ij.2 =
      cesaroKernel (α + β) n := by
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  apply mul_left_cancel₀ hsign
  rw [Finset.mul_sum]
  have hterm : ∀ ij ∈ Finset.antidiagonal n,
      (-1 : ℝ) ^ n * (cesaroKernel α ij.1 * cesaroKernel β ij.2) =
        Ring.choose (-α) ij.1 * Ring.choose (-β) ij.2 := by
    intro ij hij
    have hadd : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [← hadd, pow_add]
    calc
      (-1 : ℝ) ^ ij.1 * (-1 : ℝ) ^ ij.2 * (cesaroKernel α ij.1 * cesaroKernel β ij.2)
          = ((-1 : ℝ) ^ ij.1 * cesaroKernel α ij.1) * ((-1 : ℝ) ^ ij.2 * cesaroKernel β ij.2) :=
          by ring
      _ = Ring.choose (-α) ij.1 * Ring.choose (-β) ij.2 := by
          rw [neg_one_pow_mul_cesaroKernel, neg_one_pow_mul_cesaroKernel]
  rw [Finset.sum_congr rfl hterm, ← Ring.add_choose_eq n (Commute.all (-α) (-β)),
    ← neg_add α β, ← neg_one_pow_mul_cesaroKernel]

/-- Index-range Cauchy-product semigroup identity for Cesàro kernels:
`∑ j ∈ Finset.range (n + 1), cesaroKernel α (n - j) * cesaroKernel β j = cesaroKernel (α + β) n`,
valid for all `α, β : ℝ` and `n : ℕ`. -/
theorem sum_range_cesaroKernel_mul (α β : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cesaroKernel α (n - j) * cesaroKernel β j =
      cesaroKernel (α + β) n := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ cesaroKernel α y * cesaroKernel β x), ← Finset.Nat.sum_antidiagonal_swap]
  exact sum_antidiagonal_cesaroKernel α β n

/-- Exact inverse cancellation between `cesaroKernel ν` and `cesaroKernel (-ν)` for every
real order `ν : ℝ`. -/
theorem sum_range_cesaroKernel_neg_cancel (ν : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cesaroKernel ν (n - j) * cesaroKernel (-ν) j =
      if n = 0 then 1 else 0 := by
  rw [sum_range_cesaroKernel_mul, add_neg_cancel, cesaroKernel_zero_left]

/-! ### Smoothness and Continuity in the Fractional Order -/

/-- For each fixed lag `j : ℕ`, the map `ν ↦ cesaroKernel ν j` is `C^∞` (and `C^k` for any
`k : WithTop ℕ∞`) on `ℝ`. -/
theorem contDiff_cesaroKernel (k : WithTop ℕ∞) (j : ℕ) :
    ContDiff ℝ k (fun ν : ℝ ↦ cesaroKernel ν j) := by
  have heq : (fun ν : ℝ ↦ cesaroKernel ν j) =
      fun ν ↦ (Nat.factorial j : ℝ)⁻¹ * (ascPochhammer ℕ j).aeval ν := by
    ext ν
    rw [cesaroKernel_eq_ascPochhammer, div_eq_mul_inv, mul_comm, Polynomial.aeval_def,
      ← ascPochhammer_map (algebraMap ℕ ℝ) j, Polynomial.eval_map]
  rw [heq]
  exact contDiff_const.mul ((ascPochhammer ℕ j).contDiff_aeval k)

/-- For each fixed lag `j : ℕ`, the map `ν ↦ cesaroKernel ν j` is continuous on `ℝ`. -/
theorem continuous_cesaroKernel (j : ℕ) : Continuous (fun ν : ℝ ↦ cesaroKernel ν j) :=
  (contDiff_cesaroKernel 0 j).continuous

/-! ### Explicit Half-Order Witnesses -/

/-- Explicit evaluations of `cesaroKernel` at fractional orders `ν = 1 / 2` and `ν = -1 / 2`. -/
theorem cesaroKernel_half_witnesses :
    cesaroKernel (1 / 2) 0 = 1 ∧
      cesaroKernel (1 / 2) 1 = 1 / 2 ∧
        cesaroKernel (1 / 2) 2 = 3 / 8 ∧
          cesaroKernel (-1 / 2) 1 = -1 / 2 ∧
            cesaroKernel (-1 / 2) 2 = -1 / 8 := by
  have h12 : cesaroKernel (1 / 2) 1 = 1 / 2 := cesaroKernel_one_right (1 / 2)
  have h12_2 : cesaroKernel (1 / 2) 2 = 3 / 8 := by
    rw [cesaroKernel_succ_right, h12]; norm_num
  have hm12 : cesaroKernel (-1 / 2) 1 = -1 / 2 := cesaroKernel_one_right (-1 / 2)
  have hm12_2 : cesaroKernel (-1 / 2) 2 = -1 / 8 := by
    rw [cesaroKernel_succ_right, hm12]; norm_num
  exact ⟨cesaroKernel_zero_right _, h12, h12_2, hm12, hm12_2⟩

end DiscreteFractional
