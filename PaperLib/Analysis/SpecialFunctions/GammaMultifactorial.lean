module

public import PaperLib.Data.Nat.MultiFactorial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Rational-Argument Gamma Shifts and Multifactorial Product Formulas

This module establishes finite ascending-product identities for the real and complex Gamma
functions under natural-number shifts and expresses $\Gamma(n + r/p)$ in terms of the $p$-th
multifactorial `Nat.multiFactorial` from `PaperLib.Data.Nat.MultiFactorial`:

- General shift product $\Gamma(s + n) = \left(\prod_{j=0}^{n-1} (s + j)\right) \Gamma(s)$ over
  $\mathbb{R}$ and $\mathbb{C}$ whenever $s + k \neq 0$ for all $k < n$, together with the
  positive-argument specialization reusing `Real.prod_range_add_mul_Gamma`.
- General rational-shift products $\Gamma(n + a/b) = \Gamma(a/b) \frac{\prod_{i=0}^{n-1}
  (b i + a)}{b^n}$ and the unit-numerator specialization $\Gamma(n + 1/p) =
  \Gamma(1/p) \frac{(pn - (p - 1))!^{(p)}}{p^n}$.
- Residue-class multifactorial Gamma formula $\Gamma((n + 1) + r/p) =
  \Gamma(r/p) \frac{(pn + r)!^{(p)}}{p^{n+1}}$ for $1 \le r \le p$, self-shift scaling
  $\Gamma((\beta + 1)/\beta) = \Gamma(1/\beta)/\beta$, and concrete/boundary sharpness witnesses.

## Main declarations

- `Real.Gamma_add_natCast_eq_prod`, `Real.Gamma_add_natCast_eq_prod_of_pos`,
  `Real.Gamma_add_div_eq_prod`, `Real.Gamma_add_one_div_eq_prod`,
  `Real.Gamma_add_one_div_eq_multiFactorial`,
  `Real.Gamma_natCast_add_natCast_div_eq_multiFactorial`,
  `Real.Gamma_add_one_div_self`.
- `Complex.Gamma_add_natCast_eq_prod`, `Complex.Gamma_add_div_eq_prod`,
  `Complex.Gamma_add_one_div_eq_prod`, `Complex.Gamma_add_one_div_eq_multiFactorial`,
  `Complex.Gamma_natCast_add_natCast_div_eq_multiFactorial`, `Complex.Gamma_add_one_div_self`.
- `Real.Gamma_add_one_div_three_witness`, `Real.Gamma_add_natCast_zero_witness`.

## References

* Precious Ugo Abara, Sandra Hirche, *Fisher Information of a Family of Generalized Normal
  Distributions*, arXiv:2011.08683 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-- Shifting `Real.Gamma` by `n : ℕ` multiplies by the ascending product
$\prod_{j=0}^{n-1} (s + j)$ whenever $s + k \neq 0$ for every $k < n$. -/
theorem Gamma_add_natCast_eq_prod (n : ℕ) {s : ℝ} (hs : ∀ k : ℕ, k < n → s + k ≠ 0) :
    Gamma (s + n) = (∏ j ∈ Finset.range n, (s + j)) * Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : s + (n : ℝ) ≠ 0 := hs n (Nat.lt_succ_self n)
    have hs' : ∀ k : ℕ, k < n → s + (k : ℝ) ≠ 0 := fun k hk ↦ hs k (Nat.lt_succ_of_lt hk)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one hsn, ih hs', Finset.prod_range_succ]
    ring

/-- Shifting `Real.Gamma` at a positive argument `0 < s` by `n : ℕ`. -/
theorem Gamma_add_natCast_eq_prod_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Gamma (s + n) = (∏ j ∈ Finset.range n, (s + j)) * Gamma s :=
  (prod_range_add_mul_Gamma hs n).symm

/-- Ascending-product formula for $\Gamma(n + a/b)$ whenever $b \neq 0$ and $a + k b \neq 0$ for
all $k < n$. -/
theorem Gamma_add_div_eq_prod (n : ℕ) {a b : ℝ} (hb : b ≠ 0)
    (hab : ∀ k : ℕ, k < n → a + k * b ≠ 0) :
    Gamma ((n : ℝ) + a / b) =
      Gamma (a / b) * (∏ i ∈ Finset.range n, (b * i + a)) / b ^ n := by
  have hshift : ∀ k : ℕ, k < n → a / b + (k : ℝ) ≠ 0 := by
    intro k hk
    have hne : a + (k : ℝ) * b ≠ 0 := hab k hk
    have heq : a / b + (k : ℝ) = (a + (k : ℝ) * b) / b := by
      field_simp [hb]
    rw [heq]
    exact div_ne_zero hne hb
  have hprod : ∏ j ∈ Finset.range n, (a / b + (j : ℝ)) =
      (∏ j ∈ Finset.range n, (b * (j : ℝ) + a)) / b ^ n := by
    have hterm : ∀ j ∈ Finset.range n, a / b + (j : ℝ) = (b * (j : ℝ) + a) / b := by
      intro j _
      field_simp [hb]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [add_comm (n : ℝ) (a / b), Gamma_add_natCast_eq_prod n hshift, hprod]
  ring

/-- Ascending-product formula for $\Gamma(n + 1/p)$ with positive natural denominator $p > 0$. -/
theorem Gamma_add_one_div_eq_prod {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Gamma ((n : ℝ) + 1 / (p : ℝ)) =
      Gamma (1 / (p : ℝ)) * ((∏ i ∈ Finset.range n, (p * i + 1) : ℕ) : ℝ) / (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hab : ∀ k : ℕ, k < n → (1 : ℝ) + (k : ℝ) * (p : ℝ) ≠ 0 := fun k _ ↦ by positivity
  rw [Gamma_add_div_eq_prod n hp_pos.ne' hab]
  push_cast
  rfl

/-- Multifactorial representation of $\Gamma(n + 1/p)$: for any $p > 0$ and $n \in \mathbb{N}$,
$\Gamma(n + 1/p) = \Gamma(1/p) \frac{(pn - (p - 1))!^{(p)}}{p^n}$. -/
theorem Gamma_add_one_div_eq_multiFactorial {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Gamma ((n : ℝ) + 1 / (p : ℝ)) =
      Gamma (1 / (p : ℝ)) * (Nat.multiFactorial p (p * n - (p - 1)) : ℝ) / (p : ℝ) ^ n := by
  rw [Nat.multiFactorial_mul_sub_pred_eq_prod hp n, Gamma_add_one_div_eq_prod hp n]

/-- Multifactorial representation of $\Gamma((n + 1) + r/p)$ for any residue $1 \le r \le p$:
$\Gamma((n + 1) + r/p) = \Gamma(r/p) \frac{(pn + r)!^{(p)}}{p^{n+1}}$. -/
theorem Gamma_natCast_add_natCast_div_eq_multiFactorial {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (n : ℕ) :
    Gamma (((n + 1 : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) =
      Gamma ((r : ℝ) / (p : ℝ)) * (Nat.multiFactorial p (p * n + r) : ℝ) /
        (p : ℝ) ^ (n + 1) := by
  have hp : 0 < p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hab : ∀ k : ℕ, k < n + 1 → (r : ℝ) + (k : ℝ) * (p : ℝ) ≠ 0 := fun k _ ↦ by positivity
  rw [Gamma_add_div_eq_prod (n + 1) hp_pos.ne' hab,
    Nat.multiFactorial_mul_add_eq_prod hr1 hrp n]
  push_cast
  rfl

/-- Self-shift identity $\Gamma((\beta + 1)/\beta) = \Gamma(1/\beta)/\beta$ for any nonzero
$\beta \in \mathbb{R}$. -/
theorem Gamma_add_one_div_self {β : ℝ} (hβ : β ≠ 0) :
    Gamma ((β + 1) / β) = Gamma (1 / β) / β := by
  have harg : (β + 1) / β = 1 / β + 1 := by field_simp [hβ]; ring
  rw [harg, Gamma_add_one (one_div_ne_zero hβ)]
  ring

/-- Concrete witness evaluating `Real.Gamma (2 + 1/3)` via `Nat.multiFactorial 3 4 = 4`. -/
theorem Gamma_add_one_div_three_witness :
    Gamma ((2 : ℝ) + 1 / (3 : ℝ)) = Gamma (1 / (3 : ℝ)) * 4 / 9 := by
  have h := Gamma_add_one_div_eq_multiFactorial (p := 3) (by norm_num) 2
  have hm : Nat.multiFactorial 3 (3 * 2 - (3 - 1)) = 4 := by
    rw [show 3 * 2 - (3 - 1) = 4 by norm_num,
      Nat.multiFactorial_of_pos (by norm_num) (by norm_num),
      show 4 - 3 = 1 by norm_num, Nat.multiFactorial_one, mul_one]
  rw [hm] at h
  norm_num at h ⊢
  exact h

/-- Sharpness witness for the non-pole condition in `Real.Gamma_add_natCast_eq_prod`: at $s = 0$
and $n = 1$, $\Gamma(0 + 1) = 1 \neq 0 = \left(\prod_{j=0}^{0} (0 + j)\right)\Gamma(0)$. -/
theorem Gamma_add_natCast_zero_witness :
    Gamma (0 + (1 : ℕ)) ≠ (∏ j ∈ Finset.range 1, ((0 : ℝ) + j)) * Gamma 0 := by
  simp

end Real

namespace Complex

/-- Shifting `Complex.Gamma` by `n : ℕ` multiplies by the ascending product
$\prod_{j=0}^{n-1} (s + j)$ whenever $s + k \neq 0$ for every $k < n$. -/
theorem Gamma_add_natCast_eq_prod (n : ℕ) {s : ℂ} (hs : ∀ k : ℕ, k < n → s + k ≠ 0) :
    Gamma (s + n) = (∏ j ∈ Finset.range n, (s + j)) * Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : s + (n : ℂ) ≠ 0 := hs n (Nat.lt_succ_self n)
    have hs' : ∀ k : ℕ, k < n → s + (k : ℂ) ≠ 0 := fun k hk ↦ hs k (Nat.lt_succ_of_lt hk)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ hsn, ih hs', Finset.prod_range_succ]
    ring

/-- Ascending-product formula for $\Gamma(n + a/b)$ over $\mathbb{C}$ whenever $b \neq 0$ and
$a + k b \neq 0$ for all $k < n$. -/
theorem Gamma_add_div_eq_prod (n : ℕ) {a b : ℂ} (hb : b ≠ 0)
    (hab : ∀ k : ℕ, k < n → a + k * b ≠ 0) :
    Gamma ((n : ℂ) + a / b) =
      Gamma (a / b) * (∏ i ∈ Finset.range n, (b * i + a)) / b ^ n := by
  have hshift : ∀ k : ℕ, k < n → a / b + (k : ℂ) ≠ 0 := by
    intro k hk
    have hne : a + (k : ℂ) * b ≠ 0 := hab k hk
    have heq : a / b + (k : ℂ) = (a + (k : ℂ) * b) / b := by
      field_simp [hb]
    rw [heq]
    exact div_ne_zero hne hb
  have hprod : ∏ j ∈ Finset.range n, (a / b + (j : ℂ)) =
      (∏ j ∈ Finset.range n, (b * (j : ℂ) + a)) / b ^ n := by
    have hterm : ∀ j ∈ Finset.range n, a / b + (j : ℂ) = (b * (j : ℂ) + a) / b := by
      intro j _
      field_simp [hb]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [add_comm (n : ℂ) (a / b), Gamma_add_natCast_eq_prod n hshift, hprod]
  ring

/-- Ascending-product formula for $\Gamma(n + 1/p)$ over $\mathbb{C}$ for $p > 0$. -/
theorem Gamma_add_one_div_eq_prod {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Gamma ((n : ℂ) + 1 / (p : ℂ)) =
      Gamma (1 / (p : ℂ)) * ((∏ i ∈ Finset.range n, (p * i + 1) : ℕ) : ℂ) / (p : ℂ) ^ n := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hab : ∀ k : ℕ, k < n → (1 : ℂ) + (k : ℂ) * (p : ℂ) ≠ 0 := by
    intro k _
    have hnat : (1 + k * p : ℕ) ≠ 0 := by omega
    have hcast : ((1 + k * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcast
  rw [Gamma_add_div_eq_prod n hp_ne hab]
  push_cast
  rfl

/-- Multifactorial representation of $\Gamma(n + 1/p)$ over $\mathbb{C}$ for $p > 0$. -/
theorem Gamma_add_one_div_eq_multiFactorial {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Gamma ((n : ℂ) + 1 / (p : ℂ)) =
      Gamma (1 / (p : ℂ)) * (Nat.multiFactorial p (p * n - (p - 1)) : ℂ) / (p : ℂ) ^ n := by
  rw [Nat.multiFactorial_mul_sub_pred_eq_prod hp n, Gamma_add_one_div_eq_prod hp n]

/-- Multifactorial representation of $\Gamma((n + 1) + r/p)$ over $\mathbb{C}$ for $1 \le r \le p$.
-/
theorem Gamma_natCast_add_natCast_div_eq_multiFactorial {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (n : ℕ) :
    Gamma (((n + 1 : ℕ) : ℂ) + (r : ℂ) / (p : ℂ)) =
      Gamma ((r : ℂ) / (p : ℂ)) * (Nat.multiFactorial p (p * n + r) : ℂ) /
        (p : ℂ) ^ (n + 1) := by
  have hp : 0 < p := by omega
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hab : ∀ k : ℕ, k < n + 1 → (r : ℂ) + (k : ℂ) * (p : ℂ) ≠ 0 := by
    intro k _
    have hnat : r + k * p ≠ 0 := by omega
    have hcast : ((r + k * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_mul] using hcast
  rw [Gamma_add_div_eq_prod (n + 1) hp_ne hab, Nat.multiFactorial_mul_add_eq_prod hr1 hrp n]
  push_cast
  rfl

/-- Self-shift identity $\Gamma((\beta + 1)/\beta) = \Gamma(1/\beta)/\beta$ for any nonzero
$\beta \in \mathbb{C}$. -/
theorem Gamma_add_one_div_self {β : ℂ} (hβ : β ≠ 0) :
    Gamma ((β + 1) / β) = Gamma (1 / β) / β := by
  have harg : (β + 1) / β = 1 / β + 1 := by field_simp [hβ]; ring
  rw [harg, Gamma_add_one _ (one_div_ne_zero hβ)]
  ring

end Complex
