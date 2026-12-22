module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Determinant
import TauCeti.Combinatorics.Enumerative.Catalan.Hankel
import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation

/-!
# Generalized Real Gamma-Binomial Coefficients, Scaled Beta Integrals, and Catalan Limits

This module develops generalized real binomial coefficients via Euler's Gamma function
(`Real.gammaChoose`), scaled Euler Beta integrals on `(0, M)`, `(0, M]`, `[0, M]`, and `(0, ∞)`,
central binomial $n$-th root limits, and algebraic and asymptotic identities for Catalan numbers
and adjacent central binomial coefficients.

The generalized real binomial coefficient extends `Nat.choose` to all $a, b \in \mathbb{R}$ by
$$\binom{a}{b}_{\Gamma} := \frac{\Gamma(a + 1)}{\Gamma(b + 1)\,\Gamma(a - b + 1)},$$
so `gammaChoose (n : ℝ) (k : ℝ) = (n.choose k : ℝ)` holds unconditionally for all
$n, k \in \mathbb{N}$ (including $n < k$, where both sides vanish). Scaled Beta integrals reuse
`TauCeti.integral_rpow_mul_one_sub_rpow` and `TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff`;
central binomial $n$-th root limits use `Nat.four_pow_le_two_mul_add_one_mul_centralBinom` and
`Nat.centralBinom_le_four_pow`; Catalan identities reuse `Nat.add_two_mul_catalan_succ` and
`Nat.catalan_pos` from `TauCeti.Combinatorics.Enumerative.Catalan.Basic`.

## Main declarations

* `Real.gammaChoose`, `Real.gammaChoose_def`, `Real.gammaChoose_sub`,
  `Real.gammaChoose_eq_zero_iff`, `Real.gammaChoose_ne_zero_iff`, `Real.gammaChoose_zero_right`,
  `Real.gammaChoose_zero_right_of_lt`, `Real.gammaChoose_self`, `Real.gammaChoose_self_of_lt`,
  `Real.gammaChoose_one_right`, `Real.gammaChoose_one_right_of_nonneg`,
  `Real.gammaChoose_neg_succ_right`, `Real.gammaChoose_pos`, `Real.gammaChoose_ne_zero`,
  `Real.gammaChoose_nonneg`, `Real.gammaChoose_natCast`, `Real.gammaChoose_add_one_left`,
  `Real.gammaChoose_add_one_right`, `Real.gammaChoose_add_one_add_one`,
  `Real.gammaChoose_add_one_eq_add`, `Real.inv_gammaChoose_eq_mul_beta`,
  `Real.gammaChoose_eq_inv_mul_beta`, `Real.beta_eq_one_div_mul_gammaChoose`,
  `Real.gammaChoose_add_left_eq`, `Real.gammaChoose_add_right_eq`,
  `Real.gammaChoose_add_right_comm`, `Real.gammaChoose_add_pos`, `Real.gammaChoose_add_left_pos`.
* `Real.integrableOn_Ioo_rpow_mul_one_sub_div_rpow_iff`,
  `Real.integrableOn_Ioo_rpow_mul_one_sub_div_rpow`,
  `Real.integrableOn_Ioc_rpow_mul_one_sub_div_rpow`,
  `Real.intervalIntegrable_rpow_mul_one_sub_div_rpow`,
  `Real.intervalIntegral_rpow_mul_one_sub_div_rpow`,
  `Real.integral_Ioo_rpow_mul_one_sub_div_rpow`, `Real.integral_Ioc_rpow_mul_one_sub_div_rpow`,
  `Real.integral_Ioo_mul_rpow_mul_one_sub_div_rpow`,
  `Real.integral_Ioc_mul_rpow_mul_one_sub_div_rpow`,
  `Real.integral_Ioo_rpow_mul_sub_rpow`, `Real.integral_Ioc_rpow_mul_sub_rpow`,
  `Real.integrableOn_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow`,
  `Real.integral_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow`,
  `Real.integrableOn_Ioi_mul_rpow_mul_indicator_Icc_one_sub_div_rpow`,
  `Real.integral_Ioi_mul_rpow_mul_indicator_Icc_one_sub_div_rpow`,
  `Real.integrableOn_Ioi_mul_rpow_mul_max_zero_one_sub_div_rpow`,
  `Real.integral_Ioi_mul_rpow_mul_max_zero_one_sub_div_rpow`,
  `Real.gammaChoose_mul_integral_Ioi_indicator_Icc`.
* `Real.tendsto_centralBinom_rpow_inv`, `Real.tendsto_choose_two_mul_rpow_inv`,
  `Real.tendsto_centralBinom_rpow_div`, `Real.tendsto_centralBinom_rpow_two_div`,
  `Real.tendsto_choose_two_mul_rpow_two_div`.
* `Nat.choose_two_mul_add_two_eq`, `Nat.add_two_mul_choose_two_mul_add_two`,
  `Nat.catalan_succ_cast_eq`, `Nat.catalan_sub_one_div_catalan`,
  `Nat.catalan_sub_one_sq_div_catalan_sq`, `Nat.choose_two_mul_add_two_div_choose_two_mul`,
  `Real.tendsto_choose_two_mul_add_two_div_choose_two_mul`,
  `Real.tendsto_catalan_succ_div_catalan`, `Real.tendsto_catalan_rpow_inv`.
* `Real.gammaChoose_zero_zero`, `Real.gammaChoose_four_two`, `Real.gammaChoose_one_neg_one`,
  `Real.gammaChoose_neg_one_zero`, `Real.gammaChoose_neg_one_neg_half`,
  `Real.integral_Ioo_rpow_mul_one_sub_div_rpow_example`,
  `Real.not_integrableOn_Ioo_rpow_mul_one_sub_div_rpow_neg_one`,
  `Real.not_integrableOn_Ioi_max_zero_one_sub_div_rpow_zero`.

## References

* Sameer M. Ikhdair, *Approximated l-states of the Manning-Rosen potential by Nikiforov-Uvarov
  method*, arXiv:1110.3153 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Real

/-! ### Generalized real Gamma-binomial coefficients -/

/-- The generalized real binomial coefficient defined via Euler's Gamma function:
`gammaChoose a b = Γ(a + 1) / (Γ(b + 1) * Γ(a - b + 1))`. -/
noncomputable def gammaChoose (a b : ℝ) : ℝ :=
  Gamma (a + 1) / (Gamma (b + 1) * Gamma (a - b + 1))

/-- Definitional expansion of `Real.gammaChoose`. -/
theorem gammaChoose_def (a b : ℝ) :
    gammaChoose a b = Gamma (a + 1) / (Gamma (b + 1) * Gamma (a - b + 1)) :=
  (rfl)

/-- Symmetry of `Real.gammaChoose`: $\binom{a}{a - b}_\Gamma = \binom{a}{b}_\Gamma$ for all
$a, b \in \mathbb{R}$. -/
theorem gammaChoose_sub (a b : ℝ) : gammaChoose a (a - b) = gammaChoose a b := by
  rw [gammaChoose_def, gammaChoose_def, sub_sub_cancel, mul_comm (Gamma (a - b + 1))]

/-- Under Mathlib's totalized division in $\mathbb{R}$, $\binom{a}{b}_\Gamma = 0$ iff at least one
of the three Gamma factors vanishes. -/
theorem gammaChoose_eq_zero_iff (a b : ℝ) :
    gammaChoose a b = 0 ↔
      Gamma (a + 1) = 0 ∨ Gamma (b + 1) = 0 ∨ Gamma (a - b + 1) = 0 := by
  rw [gammaChoose_def, div_eq_zero_iff, mul_eq_zero]

/-- Characterization of nonvanishing of `Real.gammaChoose`. -/
theorem gammaChoose_ne_zero_iff (a b : ℝ) :
    gammaChoose a b ≠ 0 ↔
      Gamma (a + 1) ≠ 0 ∧ Gamma (b + 1) ≠ 0 ∧ Gamma (a - b + 1) ≠ 0 := by
  rw [ne_eq, gammaChoose_eq_zero_iff]
  push Not
  rfl

/-- Right zero identity: $\binom{a}{0}_\Gamma = 1$ whenever $\Gamma(a + 1) \ne 0$. -/
@[simp, grind =]
theorem gammaChoose_zero_right {a : ℝ} (ha : Gamma (a + 1) ≠ 0) : gammaChoose a 0 = 1 := by
  rw [gammaChoose_def, zero_add, sub_zero, Gamma_one, one_mul, div_self ha]

/-- Right zero identity for $a > -1$: $\binom{a}{0}_\Gamma = 1$. -/
theorem gammaChoose_zero_right_of_lt {a : ℝ} (ha : -1 < a) : gammaChoose a 0 = 1 :=
  gammaChoose_zero_right (Gamma_pos_of_pos (by linarith)).ne'

/-- Diagonal identity: $\binom{a}{a}_\Gamma = 1$ whenever $\Gamma(a + 1) \ne 0$. -/
@[simp, grind =]
theorem gammaChoose_self {a : ℝ} (ha : Gamma (a + 1) ≠ 0) : gammaChoose a a = 1 := by
  rw [← gammaChoose_sub, sub_self, gammaChoose_zero_right ha]

/-- Diagonal identity for $a > -1$: $\binom{a}{a}_\Gamma = 1$. -/
theorem gammaChoose_self_of_lt {a : ℝ} (ha : -1 < a) : gammaChoose a a = 1 :=
  gammaChoose_self (Gamma_pos_of_pos (by linarith)).ne'

/-- Evaluation at $b = 1$: $\binom{a}{1}_\Gamma = a$ whenever $\Gamma(a) \ne 0$. -/
@[simp, grind =]
theorem gammaChoose_one_right {a : ℝ} (ha : Gamma a ≠ 0) : gammaChoose a 1 = a := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ Gamma_zero)
  rw [gammaChoose_def, show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial,
    Nat.factorial_one, Nat.cast_one, one_mul, sub_add_cancel, Gamma_add_one ha0,
    mul_div_cancel_right₀ a ha]

/-- Evaluation at $b = 1$ for every $a \ge 0$: $\binom{a}{1}_\Gamma = a$ (including $a = 0$). -/
theorem gammaChoose_one_right_of_nonneg {a : ℝ} (ha : 0 ≤ a) : gammaChoose a 1 = a := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp [gammaChoose_def, Gamma_zero]
  · exact gammaChoose_one_right (Gamma_pos_of_pos hpos).ne'

/-- At any negative integer $b = -n - 1$, $\binom{a}{-n - 1}_\Gamma = 0$. -/
@[simp, grind =]
theorem gammaChoose_neg_succ_right (a : ℝ) (n : ℕ) : gammaChoose a (-(n : ℝ) - 1) = 0 := by
  rw [gammaChoose_def, show -(n : ℝ) - 1 + 1 = -(n : ℝ) by ring,
    Gamma_neg_nat_eq_zero, zero_mul, div_zero]

/-- Strict positivity: $\binom{a}{b}_\Gamma > 0$ whenever $a > -1$, $b > -1$, and $a - b > -1$.
All three strict bounds are necessary (see `Real.gammaChoose_neg_one_neg_half`). -/
theorem gammaChoose_pos {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (hab : -1 < a - b) :
    0 < gammaChoose a b := by
  rw [gammaChoose_def]
  exact div_pos (Gamma_pos_of_pos (by linarith))
    (mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith)))

/-- Nonvanishing of `Real.gammaChoose` when $a > -1$, $b > -1$, and $a - b > -1$. -/
theorem gammaChoose_ne_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (hab : -1 < a - b) :
    gammaChoose a b ≠ 0 :=
  (gammaChoose_pos ha hb hab).ne'

/-- Nonnegativity of `Real.gammaChoose` when $a \ge -1$, $b \ge -1$, and $a - b \ge -1$. -/
theorem gammaChoose_nonneg {a b : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) (hab : -1 ≤ a - b) :
    0 ≤ gammaChoose a b := by
  rw [gammaChoose_def]
  exact div_nonneg (Gamma_nonneg_of_nonneg (by linarith))
    (mul_nonneg (Gamma_nonneg_of_nonneg (by linarith)) (Gamma_nonneg_of_nonneg (by linarith)))

/-- Compatibility with `Nat.choose`: for all $n, k \in \mathbb{N}$ (without requiring $k \le n$),
`gammaChoose (n : ℝ) (k : ℝ) = (n.choose k : ℝ)`. -/
@[simp, grind =]
theorem gammaChoose_natCast (n k : ℕ) : gammaChoose (n : ℝ) (k : ℝ) = (n.choose k : ℝ) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [gammaChoose_def, ← Nat.cast_sub hkn, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
      Gamma_nat_eq_factorial]
    have hfac : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [eq_comm, eq_div_iff (mul_ne_zero hk_ne hnk_ne), ← mul_assoc, hfac]
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, gammaChoose_def]
    have harg : (n : ℝ) - (k : ℝ) + 1 = -((k - n - 1 : ℕ) : ℝ) := by
      have h : (n : ℝ) + ((k - n - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast (show n + (k - n - 1) + 1 = k by omega)
      linarith
    rw [harg, Gamma_neg_nat_eq_zero, mul_zero, div_zero]

/-- Upper shift identity: $\binom{a + 1}{b}_\Gamma = \frac{a + 1}{a - b + 1} \binom{a}{b}_\Gamma$
whenever $a + 1 \ne 0$ and $a - b + 1 \ne 0$. -/
theorem gammaChoose_add_one_left {a b : ℝ} (ha : a + 1 ≠ 0) (hab : a - b + 1 ≠ 0) :
    gammaChoose (a + 1) b = (a + 1) / (a - b + 1) * gammaChoose a b := by
  rw [gammaChoose_def, gammaChoose_def, show a + 1 + 1 = (a + 1) + 1 by ring,
    show a + 1 - b + 1 = (a - b + 1) + 1 by ring, Gamma_add_one ha, Gamma_add_one hab]
  by_cases h1 : Gamma (b + 1) = 0; · simp [h1]
  by_cases h2 : Gamma (a - b + 1) = 0; · simp [h2]
  field_simp [hab, h1, h2]

/-- Lower shift identity: $\binom{a}{b + 1}_\Gamma = \frac{a - b}{b + 1} \binom{a}{b}_\Gamma$
whenever $b + 1 \ne 0$ and $a - b \ne 0$. -/
theorem gammaChoose_add_one_right {a b : ℝ} (hb : b + 1 ≠ 0) (hab : a - b ≠ 0) :
    gammaChoose a (b + 1) = (a - b) / (b + 1) * gammaChoose a b := by
  rw [gammaChoose_def, gammaChoose_def, show b + 1 + 1 = (b + 1) + 1 by ring,
    show a - (b + 1) + 1 = a - b by ring, Gamma_add_one hb, Gamma_add_one hab]
  by_cases h1 : Gamma (b + 1) = 0; · simp [h1]
  by_cases h2 : Gamma (a - b) = 0; · simp [h2]
  field_simp [hb, hab, h1, h2]

/-- Absorption identity:
$\binom{a + 1}{b + 1}_\Gamma = \frac{a + 1}{b + 1} \binom{a}{b}_\Gamma$ whenever $a + 1 \ne 0$
and $b + 1 \ne 0$. -/
theorem gammaChoose_add_one_add_one {a b : ℝ} (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0) :
    gammaChoose (a + 1) (b + 1) = (a + 1) / (b + 1) * gammaChoose a b := by
  rw [gammaChoose_def, gammaChoose_def, show a + 1 + 1 = (a + 1) + 1 by ring,
    show b + 1 + 1 = (b + 1) + 1 by ring, show a + 1 - (b + 1) + 1 = a - b + 1 by ring,
    Gamma_add_one ha, Gamma_add_one hb]
  by_cases h1 : Gamma (b + 1) = 0; · simp [h1]
  by_cases h2 : Gamma (a - b + 1) = 0; · simp [h2]
  field_simp [hb, h1, h2]

/-- Pascal's identity: $\binom{a + 1}{b + 1}_\Gamma = \binom{a}{b}_\Gamma + \binom{a}{b + 1}_\Gamma$
whenever $a + 1 \ne 0$, $b + 1 \ne 0$, and $a - b \ne 0$. -/
theorem gammaChoose_add_one_eq_add {a b : ℝ} (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0)
    (hab : a - b ≠ 0) :
    gammaChoose (a + 1) (b + 1) = gammaChoose a b + gammaChoose a (b + 1) := by
  rw [gammaChoose_add_one_add_one ha hb, gammaChoose_add_one_right hb hab]
  field_simp [hb]
  ring

/-- Reciprocal relation with Euler's beta function:
$\binom{a}{b}_\Gamma^{-1} = (a + 1) \cdot \mathrm{B}(b + 1, a - b + 1)$ whenever $a + 1 \ne 0$. -/
theorem inv_gammaChoose_eq_mul_beta {a b : ℝ} (ha : a + 1 ≠ 0) :
    (gammaChoose a b)⁻¹ = (a + 1) * ProbabilityTheory.beta (b + 1) (a - b + 1) := by
  rw [gammaChoose_def, ProbabilityTheory.beta, inv_div,
    show b + 1 + (a - b + 1) = (a + 1) + 1 by ring, Gamma_add_one ha]
  by_cases hΓ : Gamma (a + 1) = 0; · simp [hΓ]
  field_simp [ha, hΓ]

/-- Expression of `Real.gammaChoose` via Euler's beta function:
$\binom{a}{b}_\Gamma = \bigl((a + 1) \cdot \mathrm{B}(b + 1, a - b + 1)\bigr)^{-1}$ whenever
$a + 1 \ne 0$. -/
theorem gammaChoose_eq_inv_mul_beta {a b : ℝ} (ha : a + 1 ≠ 0) :
    gammaChoose a b = ((a + 1) * ProbabilityTheory.beta (b + 1) (a - b + 1))⁻¹ := by
  rw [← inv_gammaChoose_eq_mul_beta ha, inv_inv]

/-- Relation between Euler's beta function and the shifted Gamma-binomial coefficient:
$\mathrm{B}(p, r + 1) = \frac{1}{p \binom{p + r}{r}_\Gamma}$ for every $p \ne 0$. -/
theorem beta_eq_one_div_mul_gammaChoose {p r : ℝ} (hp : p ≠ 0) :
    ProbabilityTheory.beta p (r + 1) = 1 / (p * gammaChoose (p + r) r) := by
  rw [ProbabilityTheory.beta, gammaChoose_def, show p + r - r + 1 = p + 1 by ring,
    show p + (r + 1) = p + r + 1 by ring, Gamma_add_one hp]
  by_cases hpΓ : Gamma p = 0; · simp [hpΓ]
  by_cases hrΓ : Gamma (r + 1) = 0; · simp [hrΓ]
  by_cases hprΓ : Gamma (p + r + 1) = 0; · simp [hprΓ]
  field_simp [hp, hpΓ, hrΓ, hprΓ]

/-- Explicit Gamma-quotient formula for `gammaChoose (r + p) r`. -/
theorem gammaChoose_add_left_eq (r p : ℝ) :
    gammaChoose (r + p) r = Gamma (r + p + 1) / (Gamma (r + 1) * Gamma (p + 1)) := by
  rw [gammaChoose_def, add_sub_cancel_left]

/-- Explicit Gamma-quotient formula for `gammaChoose (p + r) r`. -/
theorem gammaChoose_add_right_eq (p r : ℝ) :
    gammaChoose (p + r) r = Gamma (p + r + 1) / (Gamma (r + 1) * Gamma (p + 1)) := by
  rw [gammaChoose_def, add_sub_cancel_right]

/-- Commutativity of the lower index: $\binom{p + r}{r}_\Gamma = \binom{p + r}{p}_\Gamma$. -/
theorem gammaChoose_add_right_comm (p r : ℝ) :
    gammaChoose (p + r) r = gammaChoose (p + r) p := by
  rw [← gammaChoose_sub (p + r) r, add_sub_cancel_right]

/-- Positivity of `gammaChoose (p + r) r` for $p \ge 0$ and $r > -1$. -/
theorem gammaChoose_add_pos {p r : ℝ} (hp : 0 ≤ p) (hr : -1 < r) :
    0 < gammaChoose (p + r) r :=
  gammaChoose_pos (by linarith) hr (by linarith)

/-- Positivity of `gammaChoose (r + p) r` for $r > -1$ and $p \ge 0$. -/
theorem gammaChoose_add_left_pos {r p : ℝ} (hr : -1 < r) (hp : 0 ≤ p) :
    0 < gammaChoose (r + p) r :=
  gammaChoose_pos (by linarith) hr (by linarith)

/-! ### Scaled Euler Beta integrals -/

section ScaledBeta

variable {M p r : ℝ}

/-- Sharp integrability criterion for `t ^ (p - 1) * (1 - t / M) ^ r` on `(0, M)` when `0 < M`:
integrable if and only if `0 < p` and `-1 < r`. -/
theorem integrableOn_Ioo_rpow_mul_one_sub_div_rpow_iff (hM : 0 < M) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t / M) ^ r) (Ioo 0 M) ↔ 0 < p ∧ -1 < r := by
  have hunit : IsUnit (M ^ (p - 1)) := isUnit_iff_ne_zero.mpr (rpow_pos_of_pos hM _).ne'
  have hscale :
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t / M) ^ r) (Ioo 0 M) ↔
        IntegrableOn (fun t : ℝ ↦ (t / M) ^ (p - 1) * (1 - t / M) ^ r) (Ioo 0 M) := by
    have hcongr :
        IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t / M) ^ r) (Ioo 0 M) ↔
          IntegrableOn
            (fun t : ℝ ↦ M ^ (p - 1) * ((t / M) ^ (p - 1) * (1 - t / M) ^ r)) (Ioo 0 M) := by
      refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      rw [div_rpow ht.1.le hM.le, ← mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos hM _).ne']
    rw [hcongr, IntegrableOn, integrable_const_mul_iff hunit]
    rfl
  rw [hscale, ← intervalIntegrable_iff_integrableOn_Ioo_of_le hM.le]
  have hcomp :
      IntervalIntegrable (fun t : ℝ ↦ (t / M) ^ (p - 1) * (1 - t / M) ^ r) volume 0 M ↔
        IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 1) * (1 - u) ^ r) volume 0 1 := by
    have hiff := IntervalIntegrable.comp_mul_left_iff
      (f := fun u : ℝ ↦ u ^ (p - 1) * (1 - u) ^ r) (a := (0 : ℝ)) (b := 1) (c := M⁻¹)
      (inv_ne_zero hM.ne')
    simpa only [zero_div, div_inv_eq_mul, zero_mul, one_mul, inv_mul_eq_div] using hiff
  rw [hcomp, intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  simpa only [add_sub_cancel_right, show (0 : ℝ) < r + 1 ↔ -1 < r by
    constructor <;> intro h <;> linarith] using
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := p) (b := r + 1)

/-- Integrability of `t ^ (p - 1) * (1 - t / M) ^ r` on `(0, M)` for `0 < M`, `0 < p`, `-1 < r`. -/
theorem integrableOn_Ioo_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t / M) ^ r) (Ioo 0 M) :=
  (integrableOn_Ioo_rpow_mul_one_sub_div_rpow_iff hM).2 ⟨hp, hr⟩

/-- Integrability of `t ^ (p - 1) * (1 - t / M) ^ r` on `(0, M]` for `0 < M`, `0 < p`, `-1 < r`. -/
theorem integrableOn_Ioc_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t / M) ^ r) (Ioc 0 M) :=
  (integrableOn_Ioo_rpow_mul_one_sub_div_rpow hM hp hr).congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Interval integrability of `t ^ (p - 1) * (1 - t / M) ^ r` on `[0, M]` for `0 < M`, `0 < p`,
`-1 < r`. -/
theorem intervalIntegrable_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1) * (1 - t / M) ^ r) volume 0 M :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hM.le).2
    (integrableOn_Ioo_rpow_mul_one_sub_div_rpow hM hp hr)

/-- Scaled Euler Beta interval integral: for $M > 0$, $p > 0$, and $r > -1$,
$\int_0^M t^{p - 1} (1 - t / M)^r\,\mathrm{d}t = M^p / (p \binom{p + r}{r}_\Gamma)$. -/
theorem intervalIntegral_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in (0 : ℝ)..M, t ^ (p - 1) * (1 - t / M) ^ r =
      M ^ p / (p * gammaChoose (p + r) r) := by
  have hcongr :
      ∫ t in (0 : ℝ)..M, t ^ (p - 1) * (1 - t / M) ^ r =
        ∫ t in (0 : ℝ)..M, M ^ (p - 1) * ((t / M) ^ (p - 1) * (1 - t / M) ^ r) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hM.le] at ht
    rw [div_rpow ht.1.le hM.le, ← mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos hM _).ne']
  have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := M)
    (f := fun u : ℝ ↦ u ^ (p - 1) * (1 - u) ^ r) hM.ne'
  simp only [zero_div, div_self hM.ne', smul_eq_mul] at hcomp
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hp (show (0 : ℝ) < r + 1 by linarith)
  simp only [add_sub_cancel_right] at hbeta
  rw [hcongr, intervalIntegral.integral_const_mul, hcomp, hbeta,
    beta_eq_one_div_mul_gammaChoose hp.ne']
  have hMp : M ^ (p - 1) * M = M ^ p := by
    rw [rpow_sub_one hM.ne', div_mul_cancel₀ _ hM.ne']
  calc M ^ (p - 1) * (M * (1 / (p * gammaChoose (p + r) r)))
      = (M ^ (p - 1) * M) * (1 / (p * gammaChoose (p + r) r)) := by ring
    _ = M ^ p / (p * gammaChoose (p + r) r) := by rw [hMp, mul_one_div]

/-- Scaled Euler Beta set integral on `(0, M)`. -/
theorem integral_Ioo_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in Ioo (0 : ℝ) M, t ^ (p - 1) * (1 - t / M) ^ r =
      M ^ p / (p * gammaChoose (p + r) r) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le]
  exact intervalIntegral_rpow_mul_one_sub_div_rpow hM hp hr

/-- Scaled Euler Beta set integral on `(0, M]`. -/
theorem integral_Ioc_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in Ioc (0 : ℝ) M, t ^ (p - 1) * (1 - t / M) ^ r =
      M ^ p / (p * gammaChoose (p + r) r) := by
  rw [integral_Ioc_eq_integral_Ioo]
  exact integral_Ioo_rpow_mul_one_sub_div_rpow hM hp hr

/-- Weighted scaled Euler Beta set integral on `(0, M)`:
$\int_{(0, M)} p \, t^{p - 1} (1 - t / M)^r\,\mathrm{d}t = M^p / \binom{p + r}{r}_\Gamma$. -/
theorem integral_Ioo_mul_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in Ioo (0 : ℝ) M, p * t ^ (p - 1) * (1 - t / M) ^ r =
      M ^ p / gammaChoose (p + r) r := by
  have heq :
      ∫ t in Ioo (0 : ℝ) M, p * t ^ (p - 1) * (1 - t / M) ^ r =
        p * ∫ t in Ioo (0 : ℝ) M, t ^ (p - 1) * (1 - t / M) ^ r := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [heq, integral_Ioo_rpow_mul_one_sub_div_rpow hM hp hr]
  have hgc : gammaChoose (p + r) r ≠ 0 := (gammaChoose_add_pos hp.le hr).ne'
  field_simp [hp.ne', hgc]

/-- Weighted scaled Euler Beta set integral on `(0, M]`. -/
theorem integral_Ioc_mul_rpow_mul_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * (1 - t / M) ^ r =
      M ^ p / gammaChoose (p + r) r := by
  rw [integral_Ioc_eq_integral_Ioo]
  exact integral_Ioo_mul_rpow_mul_one_sub_div_rpow hM hp hr

/-- Unnormalized scaled Euler Beta integral on `(0, M)`:
$\int_{(0, M)} t^{p - 1} (M - t)^r\,\mathrm{d}t = M^{p + r} / (p \binom{p + r}{r}_\Gamma)$. -/
theorem integral_Ioo_rpow_mul_sub_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in Ioo (0 : ℝ) M, t ^ (p - 1) * (M - t) ^ r =
      M ^ (p + r) / (p * gammaChoose (p + r) r) := by
  have heq :
      ∫ t in Ioo (0 : ℝ) M, t ^ (p - 1) * (M - t) ^ r =
        M ^ r * ∫ t in Ioo (0 : ℝ) M, t ^ (p - 1) * (1 - t / M) ^ r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsub : M - t = M * (1 - t / M) := by field_simp [hM.ne']
    rw [hsub, mul_rpow hM.le (sub_nonneg.mpr ((div_le_one hM).2 ht.2.le))]
    ring
  rw [heq, integral_Ioo_rpow_mul_one_sub_div_rpow hM hp hr, mul_div_assoc', ← rpow_add hM,
    add_comm r p]

/-- Unnormalized scaled Euler Beta integral on `(0, M]`. -/
theorem integral_Ioc_rpow_mul_sub_rpow (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    ∫ t in Ioc (0 : ℝ) M, t ^ (p - 1) * (M - t) ^ r =
      M ^ (p + r) / (p * gammaChoose (p + r) r) := by
  rw [integral_Ioc_eq_integral_Ioo]
  exact integral_Ioo_rpow_mul_sub_rpow hM hp hr

private lemma indicator_Ioi_mul_indicator_Iic (M : ℝ) (f g : ℝ → ℝ) :
    (Ioi (0 : ℝ)).indicator (fun t ↦ f t * (Iic M).indicator g t) =
      (Ioc (0 : ℝ) M).indicator (fun t ↦ f t * g t) := by
  ext t
  by_cases ht0 : 0 < t <;> by_cases htM : t ≤ M <;>
    simp [Set.indicator, Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc, ht0, htM]

private lemma eqOn_indicator_Icc_Iic (M : ℝ) (g : ℝ → ℝ) :
    EqOn (Icc (0 : ℝ) M |>.indicator g) ((Iic M).indicator g) (Ioi 0) := by
  intro t ht
  by_cases htM : t ≤ M <;> simp [Set.indicator, Set.mem_Icc, Set.mem_Iic, ht.le, htM]

private lemma max_zero_rpow_eq_indicator_Iic (hM : 0 < M) (hr : 0 < r) (t : ℝ) :
    (max 0 (1 - t / M)) ^ r = (Iic M).indicator (fun t ↦ (1 - t / M) ^ r) t := by
  by_cases htM : t ≤ M
  · have hnn : 0 ≤ 1 - t / M := sub_nonneg.mpr ((div_le_one hM).2 htM)
    simp [Set.indicator, Set.mem_Iic, htM, max_eq_right hnn]
  · have hlt : 1 < t / M := (one_lt_div hM).2 (lt_of_not_ge htM)
    simp [Set.indicator, Set.mem_Iic, htM, max_eq_left (show 1 - t / M ≤ 0 by linarith),
      zero_rpow hr.ne']

/-- Integrability of the weighted `Iic M`-indicator Beta kernel on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p)
    (hr : -1 < r) :
    IntegrableOn
      (fun t : ℝ ↦ p * t ^ (p - 1) * (Iic M).indicator (fun t ↦ (1 - t / M) ^ r) t) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_mul_indicator_Iic M (fun t ↦ p * t ^ (p - 1)) (fun t ↦ (1 - t / M) ^ r),
    integrable_indicator_iff measurableSet_Ioc]
  exact IntegrableOn.congr_fun
    ((integrableOn_Ioc_rpow_mul_one_sub_div_rpow hM hp hr).const_mul p)
    (fun _ _ ↦ by ring) measurableSet_Ioc

/-- Half-line `Iic M`-indicator form of the weighted scaled Euler Beta integral. -/
theorem integral_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p)
    (hr : -1 < r) :
    ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * (Iic M).indicator (fun t ↦ (1 - t / M) ^ r) t =
      M ^ p / gammaChoose (p + r) r := by
  rw [← integral_indicator measurableSet_Ioi,
    indicator_Ioi_mul_indicator_Iic M (fun t ↦ p * t ^ (p - 1)) (fun t ↦ (1 - t / M) ^ r),
    integral_indicator measurableSet_Ioc]
  exact integral_Ioc_mul_rpow_mul_one_sub_div_rpow hM hp hr

/-- Integrability of the weighted `[0, M]`-indicator Beta kernel on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_rpow_mul_indicator_Icc_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p)
    (hr : -1 < r) :
    IntegrableOn
      (fun t : ℝ ↦ p * t ^ (p - 1) * (Icc 0 M).indicator (fun t ↦ (1 - t / M) ^ r) t) (Ioi 0) :=
  (integrableOn_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow hM hp hr).congr_fun
    (fun t ht ↦ by rw [eqOn_indicator_Icc_Iic M _ ht]) measurableSet_Ioi

/-- Half-line `[0, M]`-indicator form of the weighted scaled Euler Beta integral. -/
theorem integral_Ioi_mul_rpow_mul_indicator_Icc_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p)
    (hr : -1 < r) :
    ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * (Icc 0 M).indicator (fun t ↦ (1 - t / M) ^ r) t =
      M ^ p / gammaChoose (p + r) r := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [eqOn_indicator_Icc_Iic M _ ht]]
  exact integral_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow hM hp hr

/-- Normalization identity for the `[0, M]`-indicator Beta kernel on `(0, ∞)`:
$\binom{p + r}{r}_\Gamma \int_0^\infty p \, t^{p - 1} \mathbf{1}_{[0, M]}(t)
  (1 - t / M)^r\,\mathrm{d}t = M^p$. -/
theorem gammaChoose_mul_integral_Ioi_indicator_Icc (hM : 0 < M) (hp : 0 < p) (hr : -1 < r) :
    gammaChoose (p + r) r *
        ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * (Icc 0 M).indicator (fun t ↦ (1 - t / M) ^ r) t =
      M ^ p := by
  rw [integral_Ioi_mul_rpow_mul_indicator_Icc_one_sub_div_rpow hM hp hr,
    mul_div_cancel₀ _ (gammaChoose_add_pos hp.le hr).ne']

/-- Integrability of `p * t ^ (p - 1) * (max 0 (1 - t / M)) ^ r` on `(0, ∞)` for `0 < M`, `0 < p`,
and `0 < r`. Strict positivity `0 < r` is essential because `0 ^ (0 : ℝ) = 1`
(see `Real.not_integrableOn_Ioi_max_zero_one_sub_div_rpow_zero`). -/
theorem integrableOn_Ioi_mul_rpow_mul_max_zero_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p)
    (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * (max 0 (1 - t / M)) ^ r) (Ioi 0) :=
  (integrableOn_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow hM hp (by linarith)).congr_fun
    (fun t _ ↦ by simp only [max_zero_rpow_eq_indicator_Iic hM hr]) measurableSet_Ioi

/-- Half-line positive-part form of the weighted scaled Euler Beta integral for $M > 0$, $p > 0$,
and $r > 0$. -/
theorem integral_Ioi_mul_rpow_mul_max_zero_one_sub_div_rpow (hM : 0 < M) (hp : 0 < p) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * (max 0 (1 - t / M)) ^ r =
      M ^ p / gammaChoose (p + r) r := by
  simp_rw [max_zero_rpow_eq_indicator_Iic hM hr]
  exact integral_Ioi_mul_rpow_mul_indicator_Iic_one_sub_div_rpow hM hp (by linarith)

end ScaledBeta

/-! ### Central binomial $n$-th root limits -/

/-- The $n$-th root of the central binomial coefficient tends to $4$:
$\lim_{n \to \infty} \binom{2n}{n}^{1 / n} = 4$. -/
theorem tendsto_centralBinom_rpow_inv :
    Tendsto (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
  have hden : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have haff : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have hbase :=
      (tendsto_rpow_div_mul_add 1 (1 / 2) (-(1 / 2)) (by norm_num)).comp haff
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp only [Function.comp_apply]
    congr 1
    ring
  have hlo : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (2 * (n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
    simpa only [div_one, Pi.div_def] using tendsto_const_nhds.div hden one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ (Nat.centralBinom n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
      linarith
    have h := rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [div_rpow (by positivity) (by positivity), ← rpow_natCast,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_one_div_cancel hn_pos.ne', rpow_one] at h
    exact h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (Nat.centralBinom n : ℝ) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast Nat.centralBinom_le_four_pow n
    have h := rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      mul_one_div_cancel hn_pos.ne', rpow_one] at h
    exact h

/-- The $n$-th root of `(2 * n).choose n` tends to $4$. -/
theorem tendsto_choose_two_mul_rpow_inv :
    Tendsto (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
  simpa only [Nat.centralBinom_eq_two_mul_choose] using tendsto_centralBinom_rpow_inv

/-- For any real exponent $c \in \mathbb{R}$,
$\lim_{n \to \infty} \binom{2n}{n}^{c / n} = 4^c$. -/
theorem tendsto_centralBinom_rpow_div (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) ^ (c / (n : ℝ))) atTop (𝓝 ((4 : ℝ) ^ c)) := by
  have h := tendsto_centralBinom_rpow_inv.rpow_const (Or.inl (by norm_num : (4 : ℝ) ≠ 0)) (p := c)
  refine h.congr fun n ↦ ?_
  rw [← rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]

/-- The $(2 / n)$-th power of the central binomial coefficient tends to $16$. -/
theorem tendsto_centralBinom_rpow_two_div :
    Tendsto (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) ^ (2 / (n : ℝ))) atTop (𝓝 16) := by
  simpa only [show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num] using tendsto_centralBinom_rpow_div 2

/-- The $(2 / n)$-th power of `(2 * n).choose n` tends to $16$. -/
theorem tendsto_choose_two_mul_rpow_two_div :
    Tendsto (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ (2 / (n : ℝ))) atTop (𝓝 16) := by
  simpa only [Nat.centralBinom_eq_two_mul_choose] using tendsto_centralBinom_rpow_two_div

end Real

namespace Nat

/-! ### Catalan and adjacent central binomial identities -/

/-- Adjacent central binomial identity: $\binom{2n + 2}{n} = (n + 1) C_{n + 1}$. -/
theorem choose_two_mul_add_two_eq (n : ℕ) :
    (2 * n + 2).choose n = (n + 1) * catalan (n + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n + 2 by omega)
  have hchoose := Nat.choose_succ_right_eq (2 * n + 2) n
  rw [show 2 * n + 2 - n = n + 2 by omega] at hchoose
  have hcb : (2 * n + 2).choose (n + 1) = (n + 1).centralBinom := by
    rw [centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 2 by omega]
  calc
    (2 * n + 2).choose n * (n + 2)
      = (2 * n + 2).choose (n + 1) * (n + 1) := hchoose.symm
    _ = (n + 1).centralBinom * (n + 1) := by rw [hcb]
    _ = ((n + 2) * catalan (n + 1)) * (n + 1) := by rw [← succ_mul_catalan_eq_centralBinom]
    _ = (n + 1) * catalan (n + 1) * (n + 2) := by ring

/-- Exact integer relation between $\binom{2n + 2}{n}$ and $\binom{2n}{n}$:
$(n + 2) \binom{2n + 2}{n} = 2 (2n + 1) \binom{2n}{n}$. -/
theorem add_two_mul_choose_two_mul_add_two (n : ℕ) :
    (n + 2) * (2 * n + 2).choose n = 2 * (2 * n + 1) * (2 * n).choose n := by
  calc
    (n + 2) * (2 * n + 2).choose n
      = (n + 2) * ((n + 1) * catalan (n + 1)) := by rw [choose_two_mul_add_two_eq]
    _ = (n + 1) * ((n + 2) * catalan (n + 1)) := by ring
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [add_two_mul_catalan_succ]
    _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by ring
    _ = 2 * (2 * n + 1) * (2 * n).choose n := by
      rw [succ_mul_catalan_eq_centralBinom, centralBinom_eq_two_mul_choose]

/-- First-order recurrence for Catalan numbers in any characteristic-zero field:
$C_{n + 1} = \frac{4n + 2}{n + 2} C_n$. -/
theorem catalan_succ_cast_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (catalan (n + 1) : K) = (4 * (n : K) + 2) / ((n : K) + 2) * (catalan n : K) := by
  have hnat : ((n + 2 : ℕ) : K) * (catalan (n + 1) : K) =
      (2 * (2 * n + 1) : ℕ) * (catalan n : K) := by
    exact_mod_cast add_two_mul_catalan_succ n
  have hden : (n : K) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  push_cast at hnat
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm (catalan (n + 1) : K)]
  linear_combination hnat

/-- Consecutive Catalan ratio $C_{n - 1} / C_n = \frac{n + 1}{2 (2n - 1)}$ for $n \ge 1$ in any
characteristic-zero field. -/
theorem catalan_sub_one_div_catalan {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (catalan (n - 1) : K) / (catalan n : K) = ((n : K) + 1) / (2 * (2 * (n : K) - 1)) := by
  obtain ⟨m, rfl⟩ := exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hcat_ne : (catalan (m + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos (m + 1)).ne'
  have hrec : ((m + 2 : ℕ) : K) * (catalan (m + 1) : K) =
      ((2 * (2 * m + 1) : ℕ) : K) * (catalan m : K) := by
    exact_mod_cast add_two_mul_catalan_succ m
  have hodd_ne : 2 * (2 * ((m + 1 : ℕ) : K) - 1) ≠ 0 := by
    have h : 2 * (2 * ((m + 1 : ℕ) : K) - 1) = ((2 * (2 * m + 1) : ℕ) : K) := by
      push_cast; ring
    rw [h]
    exact_mod_cast (show 2 * (2 * m + 1) ≠ 0 by omega)
  rw [show m + 1 - 1 = m by omega, div_eq_div_iff hcat_ne hodd_ne]
  push_cast at hrec ⊢
  linear_combination -hrec

/-- Squared consecutive Catalan ratio
$C_{n - 1}^2 / C_n^2 = \frac{(n + 1)^2}{4 (2n - 1)^2}$ for $n \ge 1$ in any
characteristic-zero field. -/
theorem catalan_sub_one_sq_div_catalan_sq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (catalan (n - 1) : K) ^ 2 / (catalan n : K) ^ 2 =
      ((n : K) + 1) ^ 2 / (4 * (2 * (n : K) - 1) ^ 2) := by
  rw [← div_pow, catalan_sub_one_div_catalan hn, div_pow, mul_pow]
  ring

/-- Rational ratio of $\binom{2n + 2}{n}$ to $\binom{2n}{n}$ in any characteristic-zero field:
$\frac{\binom{2n + 2}{n}}{\binom{2n}{n}} = \frac{4n + 2}{n + 2}$. -/
theorem choose_two_mul_add_two_div_choose_two_mul {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((2 * n + 2).choose n : K) / ((2 * n).choose n : K) = (4 * (n : K) + 2) / ((n : K) + 2) := by
  have hnat : ((n + 2 : ℕ) : K) * ((2 * n + 2).choose n : K) =
      ((2 * (2 * n + 1) : ℕ) : K) * ((2 * n).choose n : K) := by
    exact_mod_cast add_two_mul_choose_two_mul_add_two n
  have hcb_ne : ((2 * n).choose n : K) ≠ 0 := by exact_mod_cast (centralBinom_pos n).ne'
  have hden_ne : (n : K) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  rw [div_eq_div_iff hcb_ne hden_ne]
  push_cast at hnat
  linear_combination hnat

end Nat

namespace Real

private theorem tendsto_four_mul_add_two_div_add_two :
    Tendsto (fun n : ℕ ↦ (4 * (n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 4) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (4 : ℝ) - 6 / ((n : ℝ) + 2)) atTop (𝓝 (4 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn2]
  ring

/-- Asymptotic ratio of adjacent central binomial coefficients:
$\lim_{n \to \infty} \binom{2n + 2}{n} / \binom{2n}{n} = 4$. -/
theorem tendsto_choose_two_mul_add_two_div_choose_two_mul :
    Tendsto (fun n : ℕ ↦ ((2 * n + 2).choose n : ℝ) / ((2 * n).choose n : ℝ)) atTop (𝓝 4) :=
  tendsto_four_mul_add_two_div_add_two.congr fun n ↦
    (Nat.choose_two_mul_add_two_div_choose_two_mul n).symm

/-- Asymptotic ratio of consecutive Catalan numbers:
$\lim_{n \to \infty} C_{n + 1} / C_n = 4$. -/
theorem tendsto_catalan_succ_div_catalan :
    Tendsto (fun n : ℕ ↦ (catalan (n + 1) : ℝ) / (catalan n : ℝ)) atTop (𝓝 4) := by
  refine tendsto_four_mul_add_two_div_add_two.congr fun n ↦ ?_
  have hcat_ne : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.catalan_pos n).ne'
  rw [Nat.catalan_succ_cast_eq, mul_div_cancel_right₀ _ hcat_ne]

/-- The $n$-th root of the Catalan numbers tends to $4$:
$\lim_{n \to \infty} C_n^{1 / n} = 4$. -/
theorem tendsto_catalan_rpow_inv :
    Tendsto (fun n : ℕ ↦ (catalan n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
  have hden_aff : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine ((tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp only [Function.comp_apply, one_mul, add_neg_cancel_right]
  have hdiv :
      Tendsto (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) ^ (1 / (n : ℝ)) /
          ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 (4 / 1)) :=
    tendsto_centralBinom_rpow_inv.div hden_aff one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun n ↦ ?_
  have hcat : (catalan n : ℝ) = (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) := by
    have h : ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    rw [eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0), mul_comm]
    exact h
  rw [hcat, div_rpow (Nat.cast_nonneg _) (by positivity)]

/-! ### Explicit evaluations and non-vacuity / sharpness witnesses -/

/-- Explicit boundary evaluation $\binom{0}{0}_\Gamma = 1$. -/
theorem gammaChoose_zero_zero : gammaChoose 0 0 = 1 :=
  gammaChoose_zero_right_of_lt (by norm_num)

/-- Explicit integer evaluation $\binom{4}{2}_\Gamma = 6$. -/
theorem gammaChoose_four_two : gammaChoose 4 2 = 6 := by
  have h := gammaChoose_natCast 4 2
  norm_num [Nat.choose] at h
  exact h

/-- Explicit pole evaluation $\binom{1}{-1}_\Gamma = 0$ witnessing vanishing at negative integer
lower index. -/
theorem gammaChoose_one_neg_one : gammaChoose 1 (-1) = 0 := by
  simpa only [Nat.cast_zero, neg_zero, zero_sub] using gammaChoose_neg_succ_right 1 0

/-- Sharpness witness for `Real.gammaChoose_zero_right`: at $a = -1$, $\Gamma(a + 1) = 0$,
so $\binom{-1}{0}_\Gamma = 0 \ne 1$. -/
theorem gammaChoose_neg_one_zero : gammaChoose (-1) 0 = 0 := by
  rw [gammaChoose_def]
  norm_num [Gamma_zero]

/-- Sharpness witness for `Real.gammaChoose_pos`: at $a = -1$ and $b = -1/2$, both $b > -1$ and
$a - b > -1$ hold, yet $\binom{-1}{-1/2}_\Gamma = 0$, showing $-1 < a$ cannot be omitted. -/
theorem gammaChoose_neg_one_neg_half : gammaChoose (-1) (-1 / 2) = 0 := by
  rw [gammaChoose_def]
  norm_num [Gamma_zero]

/-- Explicit scaled Euler Beta integral evaluation:
$\int_{(0, 3)} t (1 - t / 3)\,\mathrm{d}t = 3 / 2$. -/
theorem integral_Ioo_rpow_mul_one_sub_div_rpow_example :
    ∫ t in Ioo (0 : ℝ) 3, t ^ ((2 : ℝ) - 1) * (1 - t / 3) ^ (1 : ℝ) = 3 / 2 := by
  rw [integral_Ioo_rpow_mul_one_sub_div_rpow (by norm_num) (by norm_num) (by norm_num),
    show (2 : ℝ) + 1 = 3 by norm_num, gammaChoose_one_right_of_nonneg (by norm_num)]
  norm_num

/-- Sharpness witness for `Real.integrableOn_Ioo_rpow_mul_one_sub_div_rpow`: at $r = -1$,
$(1 - t)^{-1}$ is not integrable on $(0, 1)$. -/
theorem not_integrableOn_Ioo_rpow_mul_one_sub_div_rpow_neg_one :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t / 1) ^ (-1 : ℝ)) (Ioo 0 1) := by
  rw [integrableOn_Ioo_rpow_mul_one_sub_div_rpow_iff zero_lt_one]
  norm_num

/-- Sharpness witness for `Real.integrableOn_Ioi_mul_rpow_mul_max_zero_one_sub_div_rpow`:
at $r = 0$, `0 ^ (0 : ℝ) = 1`, so `1 * t ^ (1 - 1) * (max 0 (1 - t / 1)) ^ 0 = 1` on `(0, ∞)`,
which is not integrable. -/
theorem not_integrableOn_Ioi_max_zero_one_sub_div_rpow_zero :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * t ^ ((1 : ℝ) - 1) * (max 0 (1 - t / 1)) ^ (0 : ℝ))
      (Ioi 0) := by
  intro h
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) :=
    h.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  rw [integrableOn_const_iff] at hconst
  simp [Real.volume_Ioi] at hconst

end Real
