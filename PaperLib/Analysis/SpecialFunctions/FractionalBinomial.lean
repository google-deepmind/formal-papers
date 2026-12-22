module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Fractional Binomial Sums and the Gerhold--Simon Conjecture

Develops the Gamma-quotient factorization of the generalized real binomial coefficient
`Real.gammaChoose` (`PaperLib.Analysis.SpecialFunctions.GammaBinomial`) under standard Lean
axioms and formulates the open Gerhold--Simon conjecture on lower bounds for fractional binomial
sums of order $\alpha > 2$, proving the unconditional $k = 1$ case and sharpness of the constant
$2^{\alpha - 1}$.

## Main declarations

* `Real.gammaChoose_div_gamma`: Gamma quotient identity
  $\binom{a}{b}_\Gamma / \Gamma(a + 1) = (\Gamma(b + 1) \Gamma(a - b + 1))^{-1}$ for $a > -1$.
* `Real.GerholdSimonConjectureAt`, `Real.GerholdSimonConjecture`,
  `Real.gerholdSimonConjectureAt_def`, `Real.gerholdSimonConjectureAt_iff`,
  `Real.gerholdSimonConjecture_def`, `Real.gerholdSimonConjecture_iff`,
  `Real.GerholdSimonConjecture.le`: open conjecture of Gerhold and Simon (*Monatsh. Math.* 201
  (2023), 795--807) for fractional binomial sums with $\alpha > 2$.
* `Real.gerholdSimonConjectureAt_one`, `Real.one_add_rpow_div_le_two_rpow_sub_one`,
  `Real.sSup_one_add_rpow_div_one_add_rpow`, `Real.exists_gt_mul_gammaChoose_sum_one_of_lt`:
  unconditional $k = 1$ theorem and sharpness of the constant $2^{\alpha - 1}$.

## References

* Stefan Gerhold, Thomas Simon, *A converse to the neo-classical inequality with an application
  to the Mittag-Leffler function*, arXiv:2111.02747 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### Gamma Quotient Identity for Generalized Binomial Coefficients -/

/-- Gamma quotient identity $\binom{a}{b}_\Gamma / \Gamma(a + 1) =
(\Gamma(b + 1)\,\Gamma(a - b + 1))^{-1}$ for $a > -1$. -/
theorem gammaChoose_div_gamma {a : ℝ} (ha : -1 < a) (b : ℝ) :
    gammaChoose a b / Gamma (a + 1) = 1 / (Gamma (b + 1) * Gamma (a - b + 1)) := by
  rw [gammaChoose_def]
  have hG : Gamma (a + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hG]

/-! ### The Gerhold--Simon Conjecture and $k = 1$ Sharpness -/

/-- Pointwise instance at $(k, \alpha)$ of the Gerhold--Simon lower bound
$(x + y)^{\alpha k} \le 2^{\alpha - 1} \sum_{j=0}^k \binom{\alpha k}{\alpha j}
x^{\alpha j} y^{\alpha(k - j)}$ for all $x, y \ge 0$ (Gerhold and Simon, *Monatsh. Math.* 201
(2023), 795--807). -/
def GerholdSimonConjectureAt (k : ℕ) (α : ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
    (x + y) ^ (α * (k : ℝ)) ≤
      (2 : ℝ) ^ (α - 1) *
        ∑ j ∈ Finset.range (k + 1),
          gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))

/-- Definitional unfolding of `Real.GerholdSimonConjectureAt`. -/
theorem gerholdSimonConjectureAt_def (k : ℕ) (α : ℝ) :
    GerholdSimonConjectureAt k α =
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
        (x + y) ^ (α * (k : ℝ)) ≤
          (2 : ℝ) ^ (α - 1) *
            ∑ j ∈ Finset.range (k + 1),
              gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
                x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) := by rfl

/-- Characterization of `Real.GerholdSimonConjectureAt`. -/
@[simp, grind =]
theorem gerholdSimonConjectureAt_iff {k : ℕ} {α : ℝ} :
    GerholdSimonConjectureAt k α ↔
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
        (x + y) ^ (α * (k : ℝ)) ≤
          (2 : ℝ) ^ (α - 1) *
            ∑ j ∈ Finset.range (k + 1),
              gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
                x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) := Iff.rfl

/-- Open conjecture of Stefan Gerhold and Thomas Simon (*Monatsh. Math.* 201 (2023), 795--807):
for every integer $k \ge 1$, every real $\alpha > 2$, and all $x, y \ge 0$,
$$(x + y)^{\alpha k} \le 2^{\alpha - 1} \sum_{j=0}^k \binom{\alpha k}{\alpha j}
  x^{\alpha j} y^{\alpha(k - j)}.$$ -/
def GerholdSimonConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃α : ℝ⦄, 2 < α → GerholdSimonConjectureAt k α

/-- Definitional unfolding of `Real.GerholdSimonConjecture`. -/
theorem gerholdSimonConjecture_def :
    GerholdSimonConjecture =
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃α : ℝ⦄, 2 < α → GerholdSimonConjectureAt k α := by rfl

/-- Characterization of `Real.GerholdSimonConjecture`. -/
@[simp, grind =]
theorem gerholdSimonConjecture_iff :
    GerholdSimonConjecture ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃α : ℝ⦄, 2 < α → GerholdSimonConjectureAt k α := Iff.rfl

/-- Conditional instantiation of `Real.GerholdSimonConjecture` at given parameters $k \ge 1$,
$\alpha > 2$, and $x, y \ge 0$. -/
theorem GerholdSimonConjecture.le (h : GerholdSimonConjecture) {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : 2 < α) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (α * (k : ℝ)) ≤
      (2 : ℝ) ^ (α - 1) *
        ∑ j ∈ Finset.range (k + 1),
          gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) :=
  h hk hα hx hy

/-- Unconditional $k = 1$ case: for every $\alpha \ge 1$, `GerholdSimonConjectureAt 1 α` holds,
i.e., $(x + y)^\alpha \le 2^{\alpha - 1} (x^\alpha + y^\alpha)$ for all $x, y \ge 0$. -/
theorem gerholdSimonConjectureAt_one {α : ℝ} (hα : 1 ≤ α) :
    GerholdSimonConjectureAt 1 α := by
  intro x y hx hy
  have hαm1 : -1 < α := by linarith
  rw [Nat.cast_one, mul_one]
  have hsum : (∑ j ∈ Finset.range (1 + 1),
      gammaChoose α (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
        y ^ (α * ((1 - j : ℕ) : ℝ))) = y ^ α + x ^ α := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [gammaChoose_zero_right_of_lt hαm1, gammaChoose_self_of_lt hαm1]
  rw [hsum]
  have hconv := (convexOn_rpow hα).2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
    div_rpow (add_nonneg hx hy) zero_le_two] at hconv
  have h2pos : 0 < (2 : ℝ) ^ α := rpow_pos_of_pos zero_lt_two α
  have hmul := (div_le_iff₀ h2pos).mp hconv
  have h2pow : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, rpow_add zero_lt_two, rpow_one]
  rw [h2pow] at hmul
  linarith

/-- For $\alpha \ge 1$ and $\lambda \ge 0$,
$(1 + \lambda)^\alpha / (1 + \lambda^\alpha) \le 2^{\alpha - 1}$. -/
theorem one_add_rpow_div_le_two_rpow_sub_one {α lam : ℝ} (hα : 1 ≤ α) (hlam : 0 ≤ lam) :
    (1 + lam) ^ α / (1 + lam ^ α) ≤ (2 : ℝ) ^ (α - 1) := by
  have hden : 0 < 1 + lam ^ α := by positivity
  rw [div_le_iff₀ hden]
  have h1 := gerholdSimonConjectureAt_one hα zero_le_one hlam
  have hαm1 : -1 < α := by linarith
  rw [Nat.cast_one, mul_one, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.cast_zero, mul_zero, rpow_zero, mul_one, Nat.sub_zero, Nat.cast_one,
    one_rpow, Nat.sub_self, gammaChoose_zero_right_of_lt hαm1, gammaChoose_self_of_lt hαm1] at h1
  linarith

/-- Sharpness of the constant $2^{\alpha - 1}$: for every $\alpha \ge 1$,
$$\sup_{\lambda \in (0, 1]} \frac{(1 + \lambda)^\alpha}{1 + \lambda^\alpha} = 2^{\alpha - 1}.$$ -/
theorem sSup_one_add_rpow_div_one_add_rpow {α : ℝ} (hα : 1 ≤ α) :
    sSup ((fun lam : ℝ ↦ (1 + lam) ^ α / (1 + lam ^ α)) '' Set.Ioc 0 1) =
      (2 : ℝ) ^ (α - 1) := by
  refine IsGreatest.csSup_eq ⟨⟨1, Set.right_mem_Ioc.mpr zero_lt_one, ?_⟩, ?_⟩
  · dsimp only
    rw [one_rpow, show (1 : ℝ) + 1 = 2 by norm_num,
      show (2 : ℝ) ^ α = (2 : ℝ) ^ (α - 1) * 2 by
        rw [← rpow_add_one two_ne_zero, sub_add_cancel]]
    exact mul_div_cancel_right₀ _ two_ne_zero
  · rintro _ ⟨lam, hlam, rfl⟩
    exact one_add_rpow_div_le_two_rpow_sub_one hα hlam.1.le

/-- No smaller constant $C < 2^{\alpha - 1}$ can replace $2^{\alpha - 1}$ at $k = 1$: at
$x = y = 1$, $C \sum_{j=0}^1 \binom{\alpha}{\alpha j} x^{\alpha j} y^{\alpha(1 - j)} <
(x + y)^\alpha$. -/
theorem exists_gt_mul_gammaChoose_sum_one_of_lt {α C : ℝ} (hα : -1 < α)
    (hC : C < (2 : ℝ) ^ (α - 1)) :
    ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
      C * (∑ j ∈ Finset.range (1 + 1),
          gammaChoose (α * (1 : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
            y ^ (α * ((1 - j : ℕ) : ℝ))) <
        (x + y) ^ (α * (1 : ℝ)) := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  rw [mul_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, rpow_zero, mul_one, Nat.sub_zero, Nat.cast_one,
    one_rpow, Nat.sub_self, gammaChoose_zero_right_of_lt hα, gammaChoose_self_of_lt hα]
  rw [show (1 : ℝ) + 1 = 2 by norm_num,
    show (2 : ℝ) ^ α = (2 : ℝ) ^ (α - 1) * 2 by
      rw [← rpow_add_one two_ne_zero, sub_add_cancel]]
  linarith

end Real
