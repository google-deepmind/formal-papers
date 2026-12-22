/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Optimality of Binary Power Control for Two-User Interference Channels

This module formalizes the optimality of binary (on/off) transmit power control for two-user
single-hop Gaussian interference channels under treating interference as noise ($\mathrm{TIN}$),
established independently by Gjendemsjø, Gesbert, Øien, and Kiani (2008) and Ebrahimi,
Maddah-Ali, and Khandani (2006), under standard Lean axioms.

For nonnegative channel power gains $a_{11}, a_{12}, a_{21}, a_{22} \ge 0$ and normalized unit
receiver noise variances, maximizing the base-$b$ sum rate ($b > 1$)
$$R_b(p_1, p_2) = \log_b\!\left(1 + \frac{a_{11} p_1}{1 + a_{12} p_2}\right)
  + \log_b\!\left(1 + \frac{a_{22} p_2}{1 + a_{21} p_1}\right)$$
over a rectangular power box $[0, P_1] \times [0, P_2]$ reduces to maximizing the multiplicative
effective-$\mathrm{SINR}$ factor
$$\Gamma(p_1, p_2) = \left(1 + \frac{a_{11} p_1}{1 + a_{12} p_2}\right)
  \left(1 + \frac{a_{22} p_2}{1 + a_{21} p_1}\right).$$
Along each coordinate $p_1 \in [0, \infty)$ with $p_2 \ge 0$ fixed, $\Gamma(\cdot, p_2)$ is
monotone nondecreasing when $a_{21}(1 + a_{12} p_2) \le a_{11}$ and convex when
$a_{11} \le a_{21}(1 + a_{12} p_2)$. Consequently, the global maximum of $R_b$ over
$[0, P_1] \times [0, P_2]$ is always attained at one of the three nonzero binary power-allocation
corners $(P_1, 0)$, $(0, P_2)$, or $(P_1, P_2)$.

## Main definitions

* `InformationTheory.twoUserSinrFactor`: the multiplicative effective-$\mathrm{SINR}$ factor
  $\Gamma(p_1, p_2)$ for a two-user Gaussian interference channel.
* `InformationTheory.twoUserTinSumRate`: the base-$b$ $\mathrm{TIN}$ sum rate $R_b(p_1, p_2)$.

## Main results

* `InformationTheory.twoUserTinSumRate_eq_logb_twoUserSinrFactor`,
  `InformationTheory.twoUserTinSumRate_le_iff_twoUserSinrFactor_le`, and
  `InformationTheory.twoUserTinSumRate_lt_iff_twoUserSinrFactor_lt`: logarithmic factorization and
  order equivalence between $R_b$ and $\Gamma$ for $b > 1$.
* `InformationTheory.monotoneOn_twoUserSinrFactor_left` and
  `InformationTheory.convexOn_twoUserSinrFactor_left`: coordinatewise monotonicity-vs-convexity
  dichotomy on $[0, \infty)$.
* `InformationTheory.twoUserSinrFactor_le_max_left`,
  `InformationTheory.twoUserSinrFactor_le_max_right`,
  `InformationTheory.twoUserTinSumRate_le_max_left`, and
  `InformationTheory.twoUserTinSumRate_le_max_right`: coordinatewise endpoint dominance.
* `InformationTheory.twoUserTinSumRate_le_binary_corners`,
  `InformationTheory.isGreatest_twoUserTinSumRate_Icc`, and
  `InformationTheory.csSup_twoUserTinSumRate_Icc_eq_corners`: global optimality of binary corner
  allocations over $[0, P_1] \times [0, P_2]$.
* `InformationTheory.strictMonoOn_twoUserTinSumRate_diag`,
  `InformationTheory.twoUserTinSumRate_half_lt_single_of_le`,
  `InformationTheory.twoUserTinSumRate_full_lt_single_iff`, and
  `InformationTheory.twoUserTinSumRate_diag_lt_single_of_lt`: symmetric interference switching
  threshold $1 + a P < c^2 P^2$ and strict suboptimality of interior equal-power splitting.

## References

* A. Gjendemsjø, D. Gesbert, G. E. Øien, and S. G. Kiani, *Binary power control for sum rate
  maximization over multiple interfering links*, IEEE Trans. Wireless Commun. **7** (2008),
  no. 8, 3164–3173.
* M. Ebrahimi, M. A. Maddah-Ali, and A. K. Khandani, *Power allocation and asymptotic achievable
  sum-rates in single-hop wireless networks*, Proc. 40th Annual Conf. Information Sciences and
  Systems (CISS), 2006, 498–503.
* A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011,
  doi:10.1017/cbo9781139030687, ISBN 978-1-107-00873-1.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Yao-Chia Chan, Pouya Pezeshkpour, Chunhua Geng, Syed A. Jafar, *The Extremal GDoF Gain of
  Optimal versus Binary Power Control in $K$ User Interference Networks Is $\Theta(\sqrt{K})$*,
  arXiv:2205.02216 (2022) (source licensed under CC BY 4.0).

## Tags

information theory, interference channel, binary power control, treating interference as noise,
sum rate
-/

public section

noncomputable section

namespace InformationTheory

/-! ### 1. Multiplicative SINR Factor and Treating-Interference-as-Noise Sum Rate -/

section BasicAPI

/-- The multiplicative effective-$\mathrm{SINR}$ factor
$(1 + a_{11} p_1 / (1 + a_{12} p_2))(1 + a_{22} p_2 / (1 + a_{21} p_1))$ of a two-user Gaussian
interference channel with normalized unit noise variances, direct channel power gains
$a_{11}, a_{22}$, cross-link interference gains $a_{12}, a_{21}$, and transmit powers $p_1, p_2$
under treating interference as noise. -/
def twoUserSinrFactor (a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ) : ℝ :=
  (1 + a₁₁ * p₁ / (1 + a₁₂ * p₂)) * (1 + a₂₂ * p₂ / (1 + a₂₁ * p₁))

/-- Definitional expansion of `InformationTheory.twoUserSinrFactor`. -/
theorem twoUserSinrFactor_def (a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ =
      (1 + a₁₁ * p₁ / (1 + a₁₂ * p₂)) * (1 + a₂₂ * p₂ / (1 + a₂₁ * p₁)) := by
  rfl

/-- When user $1$ is silent ($p_1 = 0$), the multiplicative $\mathrm{SINR}$ factor reduces to
single-user link $2$'s factor $1 + a_{22} p_2$. -/
@[simp]
theorem twoUserSinrFactor_zero_left (a₁₁ a₁₂ a₂₁ a₂₂ p₂ : ℝ) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂ = 1 + a₂₂ * p₂ := by
  simp [twoUserSinrFactor_def]

/-- When user $2$ is silent ($p_2 = 0$), the multiplicative $\mathrm{SINR}$ factor reduces to
single-user link $1$'s factor $1 + a_{11} p_1$. -/
@[simp]
theorem twoUserSinrFactor_zero_right (a₁₁ a₁₂ a₂₁ a₂₂ p₁ : ℝ) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ 0 = 1 + a₁₁ * p₁ := by
  simp [twoUserSinrFactor_def]

/-- When both transmitters are silent ($p_1 = p_2 = 0$), the multiplicative $\mathrm{SINR}$
factor equals $1$. -/
theorem twoUserSinrFactor_zero_zero (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 0 = 1 := by
  simp

/-- User-permutation symmetry of `InformationTheory.twoUserSinrFactor`: swapping users $1$ and $2$
permutes $(a_{11}, a_{12}, a_{21}, a_{22}, p_1, p_2)$ to
$(a_{22}, a_{21}, a_{12}, a_{11}, p_2, p_1)$. -/
theorem twoUserSinrFactor_symm (a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ) :
    twoUserSinrFactor a₂₂ a₂₁ a₁₂ a₁₁ p₂ p₁ = twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ := by
  rw [twoUserSinrFactor_def, twoUserSinrFactor_def, mul_comm]

private lemma one_le_link_factor {a c p q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    1 ≤ 1 + a * p / (1 + c * q) := by
  have hden : 0 < 1 + c * q := by positivity
  have hdiv : 0 ≤ a * p / (1 + c * q) := div_nonneg (mul_nonneg ha hp) hden.le
  linarith

/-- For nonnegative channel gains and transmit powers, the multiplicative $\mathrm{SINR}$ factor
is at least $1$. -/
theorem one_le_twoUserSinrFactor {a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    1 ≤ twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ := by
  rw [twoUserSinrFactor_def]
  have h₁ := one_le_link_factor ha₁₁ ha₁₂ hp₁ hp₂
  have h₂ := one_le_link_factor ha₂₂ ha₂₁ hp₂ hp₁
  nlinarith

/-- For nonnegative channel gains and transmit powers, the multiplicative $\mathrm{SINR}$ factor
is strictly positive. -/
theorem twoUserSinrFactor_pos {a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    0 < twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ :=
  lt_of_lt_of_le zero_lt_one (one_le_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂)

/-- The base-$b$ achievable sum rate
$\log_b(1 + a_{11} p_1 / (1 + a_{12} p_2)) + \log_b(1 + a_{22} p_2 / (1 + a_{21} p_1))$ of a
two-user Gaussian interference channel with normalized unit receiver noise variances under
treating interference as noise ($\mathrm{TIN}$). -/
def twoUserTinSumRate (b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ) : ℝ :=
  Real.logb b (1 + a₁₁ * p₁ / (1 + a₁₂ * p₂)) + Real.logb b (1 + a₂₂ * p₂ / (1 + a₂₁ * p₁))

/-- Definitional expansion of `InformationTheory.twoUserTinSumRate`. -/
theorem twoUserTinSumRate_def (b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ =
      Real.logb b (1 + a₁₁ * p₁ / (1 + a₁₂ * p₂)) +
        Real.logb b (1 + a₂₂ * p₂ / (1 + a₂₁ * p₁)) := by
  rfl

/-- When user $1$ is silent ($p_1 = 0$), the $\mathrm{TIN}$ sum rate reduces to single-user link
$2$'s rate $\log_b(1 + a_{22} p_2)$. -/
@[simp]
theorem twoUserTinSumRate_zero_left (b a₁₁ a₁₂ a₂₁ a₂₂ p₂ : ℝ) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂ = Real.logb b (1 + a₂₂ * p₂) := by
  simp [twoUserTinSumRate_def]

/-- When user $2$ is silent ($p_2 = 0$), the $\mathrm{TIN}$ sum rate reduces to single-user link
$1$'s rate $\log_b(1 + a_{11} p_1)$. -/
@[simp]
theorem twoUserTinSumRate_zero_right (b a₁₁ a₁₂ a₂₁ a₂₂ p₁ : ℝ) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ 0 = Real.logb b (1 + a₁₁ * p₁) := by
  simp [twoUserTinSumRate_def]

/-- When both transmitters are silent ($p_1 = p_2 = 0$), the $\mathrm{TIN}$ sum rate is zero. -/
theorem twoUserTinSumRate_zero_zero (b a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 0 = 0 := by
  simp

/-- User-permutation symmetry of `InformationTheory.twoUserTinSumRate`. -/
theorem twoUserTinSumRate_symm (b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ) :
    twoUserTinSumRate b a₂₂ a₂₁ a₁₂ a₁₁ p₂ p₁ = twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ := by
  rw [twoUserTinSumRate_def, twoUserTinSumRate_def, add_comm]

/-- For nonnegative channel gains and transmit powers, the $\mathrm{TIN}$ sum rate equals the
base-$b$ logarithm of `InformationTheory.twoUserSinrFactor`. -/
theorem twoUserTinSumRate_eq_logb_twoUserSinrFactor {b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ =
      Real.logb b (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂) := by
  rw [twoUserTinSumRate_def, twoUserSinrFactor_def]
  have h₁ : 1 + a₁₁ * p₁ / (1 + a₁₂ * p₂) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_link_factor ha₁₁ ha₁₂ hp₁ hp₂))
  have h₂ : 1 + a₂₂ * p₂ / (1 + a₂₁ * p₁) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_link_factor ha₂₂ ha₂₁ hp₂ hp₁))
  exact (Real.logb_mul h₁ h₂).symm

/-- For logarithm base $b > 1$ and nonnegative channel gains and transmit powers, the
$\mathrm{TIN}$ sum rate is nonnegative. -/
theorem twoUserTinSumRate_nonneg {b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    0 ≤ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ := by
  rw [twoUserTinSumRate_eq_logb_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂]
  exact Real.logb_nonneg hb (one_le_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂)

/-- Order equivalence between `InformationTheory.twoUserTinSumRate` (with base $b > 1$) and
`InformationTheory.twoUserSinrFactor` for nonnegative channel gains and transmit powers. -/
theorem twoUserTinSumRate_le_iff_twoUserSinrFactor_le {b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ q₁ q₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q₁ q₂ ↔
      twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤ twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ q₁ q₂ := by
  rw [twoUserTinSumRate_eq_logb_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂,
    twoUserTinSumRate_eq_logb_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hq₁ hq₂]
  exact Real.logb_le_logb (hb := hb)
    (twoUserSinrFactor_pos ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂)
    (twoUserSinrFactor_pos ha₁₁ ha₁₂ ha₂₁ ha₂₂ hq₁ hq₂)

/-- Strict order equivalence between `InformationTheory.twoUserTinSumRate` (with base $b > 1$) and
`InformationTheory.twoUserSinrFactor` for nonnegative channel gains and transmit powers. -/
theorem twoUserTinSumRate_lt_iff_twoUserSinrFactor_lt {b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ q₁ q₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ < twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q₁ q₂ ↔
      twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ < twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ q₁ q₂ := by
  rw [twoUserTinSumRate_eq_logb_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂,
    twoUserTinSumRate_eq_logb_twoUserSinrFactor ha₁₁ ha₁₂ ha₂₁ ha₂₂ hq₁ hq₂]
  exact Real.logb_lt_logb_iff hb
    (twoUserSinrFactor_pos ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂)
    (twoUserSinrFactor_pos ha₁₁ ha₁₂ ha₂₁ ha₂₂ hq₁ hq₂)

end BasicAPI

/-! ### 2. Coordinatewise Monotonicity, Convexity, and Endpoint Dominance -/

section CoordinatewiseDominance

private lemma twoUserSinrFactor_sub_mul_denoms {a₁₁ a₁₂ a₂₁ a₂₂ x y p₂ : ℝ}
    (hd₁₂ : 1 + a₁₂ * p₂ ≠ 0) (hx : 1 + a₂₁ * x ≠ 0) (hy : 1 + a₂₁ * y ≠ 0) :
    (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ y p₂ - twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ x p₂) *
        ((1 + a₁₂ * p₂) * (1 + a₂₁ * x) * (1 + a₂₁ * y)) =
      (y - x) * (a₁₁ * (1 + a₂₁ * x) * (1 + a₂₁ * y) +
        a₂₂ * p₂ * (a₁₁ - a₂₁ * (1 + a₁₂ * p₂))) := by
  rw [twoUserSinrFactor_def, twoUserSinrFactor_def]
  grind

private lemma twoUserSinrFactor_convex_comb_mul_denoms {a₁₁ a₁₂ a₂₁ a₂₂ x y p₂ u v : ℝ}
    (huv : u + v = 1) (hd₁₂ : 1 + a₁₂ * p₂ ≠ 0) (hx : 1 + a₂₁ * x ≠ 0) (hy : 1 + a₂₁ * y ≠ 0)
    (hxy : 1 + a₂₁ * (u * x + v * y) ≠ 0) :
    (u * twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ x p₂ +
        v * twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ y p₂ -
        twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ (u * x + v * y) p₂) *
      ((1 + a₁₂ * p₂) * (1 + a₂₁ * x) * (1 + a₂₁ * y) * (1 + a₂₁ * (u * x + v * y))) =
      u * v * a₂₁ * a₂₂ * p₂ * (y - x) ^ 2 * (a₂₁ * (1 + a₁₂ * p₂) - a₁₁) := by
  have hu : u = 1 - v := eq_sub_of_add_eq huv
  subst hu
  rw [twoUserSinrFactor_def, twoUserSinrFactor_def, twoUserSinrFactor_def]
  grind

/-- In the weak cross-interference regime $a_{21}(1 + a_{12} p_2) \le a_{11}$, the function
$p_1 \mapsto \mathrm{twoUserSinrFactor}(a_{11}, a_{12}, a_{21}, a_{22}, p_1, p_2)$ is monotone
nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_twoUserSinrFactor_left {a₁₁ a₁₂ a₂₁ a₂₂ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (hp₂ : 0 ≤ p₂)
    (hmono : a₂₁ * (1 + a₁₂ * p₂) ≤ a₁₁) :
    MonotoneOn (fun p₁ ↦ twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hd₁₂ : 0 < 1 + a₁₂ * p₂ := by positivity
  have hdx : 0 < 1 + a₂₁ * x := by positivity
  have hdy : 0 < 1 + a₂₁ * y := by positivity
  have hden : 0 < (1 + a₁₂ * p₂) * (1 + a₂₁ * x) * (1 + a₂₁ * y) := by positivity
  have hid := twoUserSinrFactor_sub_mul_denoms (a₁₁ := a₁₁) (a₂₂ := a₂₂)
    hd₁₂.ne' hdx.ne' hdy.ne'
  have hrhs : 0 ≤ (y - x) * (a₁₁ * (1 + a₂₁ * x) * (1 + a₂₁ * y) +
      a₂₂ * p₂ * (a₁₁ - a₂₁ * (1 + a₁₂ * p₂))) := by
    refine mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg ?_ ?_)
    · positivity
    · exact mul_nonneg (mul_nonneg ha₂₂ hp₂) (sub_nonneg.mpr hmono)
  rw [← hid] at hrhs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hrhs hden)

/-- In the strong cross-interference regime $a_{11} \le a_{21}(1 + a_{12} p_2)$, the function
$p_1 \mapsto \mathrm{twoUserSinrFactor}(a_{11}, a_{12}, a_{21}, a_{22}, p_1, p_2)$ is convex on
$[0, \infty)$. -/
theorem convexOn_twoUserSinrFactor_left {a₁₁ a₁₂ a₂₁ a₂₂ p₂ : ℝ}
    (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂) (hp₂ : 0 ≤ p₂)
    (hconv : a₁₁ ≤ a₂₁ * (1 + a₁₂ * p₂)) :
    ConvexOn ℝ (Set.Ici 0) (fun p₁ ↦ twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂) := by
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hd₁₂ : 0 < 1 + a₁₂ * p₂ := by positivity
  have hdx : 0 < 1 + a₂₁ * x := by positivity
  have hdy : 0 < 1 + a₂₁ * y := by positivity
  have hdxy : 0 < 1 + a₂₁ * (u * x + v * y) := by positivity
  have hden :
      0 < (1 + a₁₂ * p₂) * (1 + a₂₁ * x) * (1 + a₂₁ * y) * (1 + a₂₁ * (u * x + v * y)) := by
    positivity
  have hid := twoUserSinrFactor_convex_comb_mul_denoms (a₁₁ := a₁₁) (a₂₂ := a₂₂)
    huv hd₁₂.ne' hdx.ne' hdy.ne' hdxy.ne'
  have hrhs :
      0 ≤ u * v * a₂₁ * a₂₂ * p₂ * (y - x) ^ 2 * (a₂₁ * (1 + a₁₂ * p₂) - a₁₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hconv)
  rw [← hid] at hrhs
  have hsub := sub_nonneg.mp (nonneg_of_mul_nonneg_left hrhs hden)
  simpa [smul_eq_mul] using hsub

/-- Coordinatewise endpoint dominance in $p_1$: for fixed $p_2 \ge 0$, nonnegative channel gains,
and $p_1 \in [0, P_1]$, `twoUserSinrFactor` at $(p_1, p_2)$ never exceeds the maximum of its values
at the endpoints $(0, p_2)$ and $(P_1, p_2)$. -/
theorem twoUserSinrFactor_le_max_left {a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : p₁ ∈ Set.Icc 0 P₁) (hp₂ : 0 ≤ p₂) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂)
        (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂) := by
  have hP₁ : 0 ≤ P₁ := hp₁.1.trans hp₁.2
  rcases eq_or_lt_of_le hP₁ with rfl | hP₁_pos
  · have hp₁_zero : p₁ = 0 := le_antisymm hp₁.2 hp₁.1
    subst hp₁_zero
    exact le_max_left _ _
  · rcases le_total (a₂₁ * (1 + a₁₂ * p₂)) a₁₁ with hmono | hconv
    · exact (monotoneOn_twoUserSinrFactor_left ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₂ hmono
        hp₁.1 hP₁ hp₁.2).trans (le_max_right _ _)
    · have hconvOn := convexOn_twoUserSinrFactor_left (a₁₁ := a₁₁) ha₁₂ ha₂₁ ha₂₂ hp₂ hconv
      set t : ℝ := p₁ / P₁
      have ht0 : 0 ≤ t := div_nonneg hp₁.1 hP₁_pos.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hP₁_pos).mpr hp₁.2)
      have hcomb : (1 - t) • (0 : ℝ) + t • P₁ = p₁ := by
        simp [t, smul_eq_mul, div_mul_cancel₀ _ hP₁_pos.ne']
      have hineq := hconvOn.2 (le_rfl : (0 : ℝ) ≤ 0) hP₁ ht1 ht0 (sub_add_cancel 1 t)
      rw [hcomb] at hineq
      simp only [smul_eq_mul] at hineq
      calc
        twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂
          ≤ (1 - t) * twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂ +
              t * twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂ := hineq
        _ ≤ (1 - t) * max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂)
              (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂) +
            t * max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂)
              (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂)
              (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂) := by ring

/-- Coordinatewise endpoint dominance in $p_2$: for fixed $p_1 \ge 0$, nonnegative channel gains,
and $p_2 \in [0, P_2]$, `twoUserSinrFactor` at $(p_1, p_2)$ never exceeds the maximum of its values
at $(p_1, 0)$ and $(p_1, P_2)$. -/
theorem twoUserSinrFactor_le_max_right {a₁₁ a₁₂ a₂₁ a₂₂ P₂ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ∈ Set.Icc 0 P₂) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ 0)
        (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ P₂) := by
  rw [← twoUserSinrFactor_symm a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂,
    ← twoUserSinrFactor_symm a₁₁ a₁₂ a₂₁ a₂₂ p₁ 0,
    ← twoUserSinrFactor_symm a₁₁ a₁₂ a₂₁ a₂₂ p₁ P₂]
  exact twoUserSinrFactor_le_max_left ha₂₂ ha₂₁ ha₁₂ ha₁₁ hp₂ hp₁

/-- Coordinatewise endpoint dominance of `InformationTheory.twoUserTinSumRate` in $p_1 \in [0, P_1]$
for base $b > 1$. -/
theorem twoUserTinSumRate_le_max_left {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₁ p₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : p₁ ∈ Set.Icc 0 P₁) (hp₂ : 0 ≤ p₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂)
        (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂) := by
  have hP₁ : 0 ≤ P₁ := hp₁.1.trans hp₁.2
  rcases le_max_iff.mp (twoUserSinrFactor_le_max_left ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂) with h0 | hP
  · exact le_max_of_le_left
      ((twoUserTinSumRate_le_iff_twoUserSinrFactor_le hb ha₁₁ ha₁₂ ha₂₁ ha₂₂
        hp₁.1 hp₂ le_rfl hp₂).mpr h0)
  · exact le_max_of_le_right
      ((twoUserTinSumRate_le_iff_twoUserSinrFactor_le hb ha₁₁ ha₁₂ ha₂₁ ha₂₂
        hp₁.1 hp₂ hP₁ hp₂).mpr hP)

/-- Coordinatewise endpoint dominance of `InformationTheory.twoUserTinSumRate` in $p_2 \in [0, P_2]$
for base $b > 1$. -/
theorem twoUserTinSumRate_le_max_right {b a₁₁ a₁₂ a₂₁ a₂₂ P₂ p₁ p₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ∈ Set.Icc 0 P₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ 0)
        (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ P₂) := by
  rw [← twoUserTinSumRate_symm b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂,
    ← twoUserTinSumRate_symm b a₁₁ a₁₂ a₂₁ a₂₂ p₁ 0,
    ← twoUserTinSumRate_symm b a₁₁ a₁₂ a₂₁ a₂₂ p₁ P₂]
  exact twoUserTinSumRate_le_max_left hb ha₂₂ ha₂₁ ha₁₂ ha₁₁ hp₂ hp₁

end CoordinatewiseDominance

/-! ### 3. Global Optimality of Binary Corner Allocations over Rectangular Power Boxes -/

section CornerOptimality

/-- Over the power box $[0, P_1] \times [0, P_2]$, `InformationTheory.twoUserSinrFactor` is bounded
above by the maximum over the three nonzero binary corners $(P_1, 0)$, $(0, P_2)$, and
$(P_1, P_2)$. -/
theorem twoUserSinrFactor_le_corner {a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : p₁ ∈ Set.Icc 0 P₁) (hp₂ : p₂ ∈ Set.Icc 0 P₂) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
        (max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
          (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂)) := by
  have hP₁ : 0 ≤ P₁ := hp₁.1.trans hp₁.2
  have h₀ : twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 0 ≤ twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0 := by
    simp only [twoUserSinrFactor_zero_right]
    linarith [mul_nonneg ha₁₁ hP₁]
  calc
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂
      ≤ max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 p₂)
          (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ p₂) :=
        twoUserSinrFactor_le_max_left ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂.1
    _ ≤ max (max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 0)
            (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂))
          (max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
            (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂)) :=
        max_le_max
          (twoUserSinrFactor_le_max_right ha₁₁ ha₁₂ ha₂₁ ha₂₂ le_rfl hp₂)
          (twoUserSinrFactor_le_max_right ha₁₁ ha₁₂ ha₂₁ ha₂₂ hP₁ hp₂)
    _ ≤ max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
          (max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
            (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂)) := by
        refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
        · exact h₀.trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact le_max_left _ _
        · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Over the power box $[0, P_1] \times [0, P_2]$, `InformationTheory.twoUserSinrFactor` is bounded
above by the maximum over all four binary corners $(0, 0)$, $(P_1, 0)$, $(0, P_2)$, and
$(P_1, P_2)$. -/
theorem twoUserSinrFactor_le_four_corners {a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ p₁ p₂ : ℝ}
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : p₁ ∈ Set.Icc 0 P₁) (hp₂ : p₂ ∈ Set.Icc 0 P₂) :
    twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 0)
        (max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
          (max (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
            (twoUserSinrFactor a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂))) :=
  (twoUserSinrFactor_le_corner ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂).trans (le_max_right _ _)

/-- Optimality of binary power control (Gjendemsjø–Gesbert–Øien–Kiani /
Ebrahimi–Maddah-Ali–Khandani): for $b > 1$, nonnegative channel gains, and any transmit power pair
$(p_1, p_2) \in [0, P_1] \times [0, P_2]$, the $\mathrm{TIN}$ sum rate never exceeds the maximum
over the three nonzero binary corners $(P_1, 0)$, $(0, P_2)$, and $(P_1, P_2)$. -/
theorem twoUserTinSumRate_le_binary_corners {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ p₁ p₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : p₁ ∈ Set.Icc 0 P₁) (hp₂ : p₂ ∈ Set.Icc 0 P₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
        (max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
          (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂)) := by
  have hP₁ : 0 ≤ P₁ := hp₁.1.trans hp₁.2
  have hP₂ : 0 ≤ P₂ := hp₂.1.trans hp₂.2
  have hcorner := twoUserSinrFactor_le_corner ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂
  rcases le_max_iff.mp hcorner with h10 | hrest
  · exact le_max_of_le_left
      ((twoUserTinSumRate_le_iff_twoUserSinrFactor_le hb ha₁₁ ha₁₂ ha₂₁ ha₂₂
        hp₁.1 hp₂.1 hP₁ le_rfl).mpr h10)
  · rcases le_max_iff.mp hrest with h02 | h12
    · exact le_max_of_le_right (le_max_of_le_left
        ((twoUserTinSumRate_le_iff_twoUserSinrFactor_le hb ha₁₁ ha₁₂ ha₂₁ ha₂₂
          hp₁.1 hp₂.1 le_rfl hP₂).mpr h02))
    · exact le_max_of_le_right (le_max_of_le_right
        ((twoUserTinSumRate_le_iff_twoUserSinrFactor_le hb ha₁₁ ha₁₂ ha₂₁ ha₂₂
          hp₁.1 hp₂.1 hP₁ hP₂).mpr h12))

/-- Four-corner upper bound on `InformationTheory.twoUserTinSumRate` over
$[0, P_1] \times [0, P_2]$ for $b > 1$. -/
theorem twoUserTinSumRate_le_four_corners {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ p₁ p₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hp₁ : p₁ ∈ Set.Icc 0 P₁) (hp₂ : p₂ ∈ Set.Icc 0 P₂) :
    twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p₁ p₂ ≤
      max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 0)
        (max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
          (max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
            (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂))) :=
  (twoUserTinSumRate_le_binary_corners hb ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂).trans (le_max_right _ _)

private lemma binaryCorners_subset_box {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    ({0, P₁} : Set ℝ) ×ˢ ({0, P₂} : Set ℝ) ⊆ Set.Icc 0 P₁ ×ˢ Set.Icc 0 P₂ := by
  rintro ⟨q₁, q₂⟩ ⟨hq₁ | hq₁, hq₂ | hq₂⟩ <;> subst hq₁ <;> subst hq₂
  · exact ⟨⟨le_rfl, hP₁⟩, ⟨le_rfl, hP₂⟩⟩
  · exact ⟨⟨le_rfl, hP₁⟩, ⟨hP₂, le_rfl⟩⟩
  · exact ⟨⟨hP₁, le_rfl⟩, ⟨le_rfl, hP₂⟩⟩
  · exact ⟨⟨hP₁, le_rfl⟩, ⟨hP₂, le_rfl⟩⟩

private lemma exists_binary_corner_eq_max {α : Type*} [LinearOrder α] (f : ℝ × ℝ → α)
    (P₁ P₂ : ℝ) :
    ∃ p ∈ ({0, P₁} : Set ℝ) ×ˢ ({0, P₂} : Set ℝ),
      f p = max (f (P₁, 0)) (max (f (0, P₂)) (f (P₁, P₂))) := by
  rcases max_choice (f (P₁, 0)) (max (f (0, P₂)) (f (P₁, P₂))) with h1 | h2
  · exact ⟨(P₁, 0), ⟨Or.inr rfl, Or.inl rfl⟩, h1.symm⟩
  · rcases max_choice (f (0, P₂)) (f (P₁, P₂)) with h2a | h2b
    · exact ⟨(0, P₂), ⟨Or.inl rfl, Or.inr rfl⟩, (h2.trans h2a).symm⟩
    · exact ⟨(P₁, P₂), ⟨Or.inr rfl, Or.inr rfl⟩, (h2.trans h2b).symm⟩

/-- The maximum of the three nonzero binary corner rates is the greatest value of
`InformationTheory.twoUserTinSumRate` over the rectangular power box
$[0, P_1] \times [0, P_2]$. -/
theorem isGreatest_twoUserTinSumRate_Icc_max {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    IsGreatest
      ((fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) ''
        (Set.Icc 0 P₁ ×ˢ Set.Icc 0 P₂))
      (max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
        (max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
          (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp_mem, hp_eq⟩ := exists_binary_corner_eq_max
      (fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) P₁ P₂
    exact ⟨p, binaryCorners_subset_box hP₁ hP₂ hp_mem, hp_eq⟩
  · rintro _ ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩
    exact twoUserTinSumRate_le_binary_corners hb ha₁₁ ha₁₂ ha₂₁ ha₂₂ hp₁ hp₂

/-- Attainment of the global maximum of `InformationTheory.twoUserTinSumRate` over
$[0, P_1] \times [0, P_2]$ at a binary corner $(p_1, p_2) \in \{0, P_1\} \times \{0, P_2\}$. -/
theorem isGreatest_twoUserTinSumRate_Icc {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    ∃ p ∈ ({0, P₁} : Set ℝ) ×ˢ ({0, P₂} : Set ℝ),
      IsGreatest
        ((fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) ''
          (Set.Icc 0 P₁ ×ˢ Set.Icc 0 P₂))
        (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p.1 p.2) := by
  have hmax' := isGreatest_twoUserTinSumRate_Icc_max hb ha₁₁ ha₁₂ ha₂₁ ha₂₂ hP₁ hP₂
  obtain ⟨p, hp_mem, hp_eq⟩ := exists_binary_corner_eq_max
    (fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) P₁ P₂
  exact ⟨p, hp_mem, hp_eq ▸ hmax'⟩

/-- The supremum of `InformationTheory.twoUserTinSumRate` over $[0, P_1] \times [0, P_2]$ equals
the maximum over the three nonzero binary corners $(P_1, 0)$, $(0, P_2)$, and $(P_1, P_2)$. -/
theorem csSup_twoUserTinSumRate_Icc {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    sSup ((fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) ''
        (Set.Icc 0 P₁ ×ˢ Set.Icc 0 P₂)) =
      max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ 0)
        (max (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ 0 P₂)
          (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂)) :=
  (isGreatest_twoUserTinSumRate_Icc_max hb ha₁₁ ha₁₂ ha₂₁ ha₂₂ hP₁ hP₂).csSup_eq

/-- Reducing box optimization to finite binary search: the supremum of
`InformationTheory.twoUserTinSumRate` over $[0, P_1] \times [0, P_2]$ equals its supremum over the
four-element binary corner set $\{0, P_1\} \times \{0, P_2\}$. -/
theorem csSup_twoUserTinSumRate_Icc_eq_corners {b a₁₁ a₁₂ a₂₁ a₂₂ P₁ P₂ : ℝ}
    (hb : 1 < b) (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    sSup ((fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) ''
        (Set.Icc 0 P₁ ×ˢ Set.Icc 0 P₂)) =
      sSup ((fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) ''
        (({0, P₁} : Set ℝ) ×ˢ ({0, P₂} : Set ℝ))) := by
  obtain ⟨p, hp_mem, hp_max⟩ :=
    isGreatest_twoUserTinSumRate_Icc hb ha₁₁ ha₁₂ ha₂₁ ha₂₂ hP₁ hP₂
  have hsub := binaryCorners_subset_box hP₁ hP₂
  have hp_max_corners :
      IsGreatest ((fun q : ℝ × ℝ ↦ twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ q.1 q.2) ''
        (({0, P₁} : Set ℝ) ×ˢ ({0, P₂} : Set ℝ)))
        (twoUserTinSumRate b a₁₁ a₁₂ a₂₁ a₂₂ p.1 p.2) :=
    ⟨⟨p, hp_mem, rfl⟩, fun _ hy ↦ hp_max.2 (Set.image_mono hsub hy)⟩
  rw [hp_max.csSup_eq, hp_max_corners.csSup_eq]

end CornerOptimality

/-! ### 4. Symmetric Interference Switching Threshold and Suboptimality of Interior Equal Power -/

section SymmetricInterference

private lemma twoUserSinrFactor_diag_eq_sq (a c p : ℝ) :
    twoUserSinrFactor a c c a p p = (1 + a * p / (1 + c * p)) ^ 2 := by
  rw [twoUserSinrFactor_def, sq]

private lemma twoUserSinrFactor_single_sub_half_mul_denom {a c P : ℝ} (hcP : 2 + c * P ≠ 0) :
    (twoUserSinrFactor a c c a P 0 - twoUserSinrFactor a c c a (P / 2) (P / 2)) *
        (2 + c * P) ^ 2 =
      a * P ^ 2 * (2 * c + c ^ 2 * P - a) := by
  rw [twoUserSinrFactor_zero_right, twoUserSinrFactor_diag_eq_sq]
  grind

private lemma twoUserSinrFactor_single_sub_full_mul_denom {a c P : ℝ} (hcP : 1 + c * P ≠ 0) :
    (twoUserSinrFactor a c c a P 0 - twoUserSinrFactor a c c a P P) * (1 + c * P) ^ 2 =
      a * P * (c ^ 2 * P ^ 2 - a * P - 1) := by
  rw [twoUserSinrFactor_zero_right, twoUserSinrFactor_diag_eq_sq]
  grind

/-- Along the equal-power diagonal $(p, p)$ with $p \ge 0$, the symmetric $\mathrm{TIN}$ sum rate
is strictly increasing whenever $b > 1$, the direct gain $a$ is strictly positive, and the
cross-interference gain $c$ is nonnegative; hence no interior equal-power allocation $(p, p)$ with
$0 \le p < P$ can be optimal on $[0, P]^2$. -/
theorem strictMonoOn_twoUserTinSumRate_diag {b a c : ℝ}
    (hb : 1 < b) (ha : 0 < a) (hc : 0 ≤ c) :
    StrictMonoOn (fun p ↦ twoUserTinSumRate b a c c a p p) (Set.Ici 0) := by
  intro p hp q hq hpq
  have hp0 : 0 ≤ p := hp
  have hq0 : 0 ≤ q := hq
  rw [twoUserTinSumRate_lt_iff_twoUserSinrFactor_lt hb ha.le hc hc ha.le hp0 hp0 hq0 hq0,
    twoUserSinrFactor_diag_eq_sq, twoUserSinrFactor_diag_eq_sq]
  have hdp : 0 < 1 + c * p := by positivity
  have hdq : 0 < 1 + c * q := by positivity
  have hstep : a * p / (1 + c * p) < a * q / (1 + c * q) := by
    rw [div_lt_div_iff₀ hdp hdq]
    have hpos : 0 < a * (q - p) := mul_pos ha (sub_pos.mpr hpq)
    nlinarith
  have hbase_pos : 0 ≤ 1 + a * p / (1 + c * p) := by positivity
  exact pow_lt_pow_left₀ (by linarith) hbase_pos two_ne_zero

/-- Strict suboptimality of interior equal-power splitting in strong symmetric interference: when
$b > 1$, $0 < a \le c$, and $P > 0$, splitting the power budget equally at the interior point
$(P / 2, P / 2)$ achieves a strictly smaller $\mathrm{TIN}$ sum rate than single-user transmission
at $(P, 0)$. -/
theorem twoUserTinSumRate_half_lt_single_of_le {b a c P : ℝ}
    (hb : 1 < b) (ha : 0 < a) (hac : a ≤ c) (hP : 0 < P) :
    twoUserTinSumRate b a c c a (P / 2) (P / 2) < twoUserTinSumRate b a c c a P 0 := by
  have hc : 0 ≤ c := ha.le.trans hac
  have hPhalf : 0 ≤ P / 2 := by positivity
  rw [twoUserTinSumRate_lt_iff_twoUserSinrFactor_lt hb ha.le hc hc ha.le hPhalf hPhalf hP.le le_rfl]
  have hden : 0 < 2 + c * P := by positivity
  have hden2 : 0 < (2 + c * P) ^ 2 := by positivity
  have hid := twoUserSinrFactor_single_sub_half_mul_denom (a := a) hden.ne'
  have hrhs : 0 < a * P ^ 2 * (2 * c + c ^ 2 * P - a) := by
    refine mul_pos (by positivity) ?_
    have hc2P : 0 ≤ c ^ 2 * P := by positivity
    linarith
  rw [← hid] at hrhs
  exact sub_pos.mp (pos_of_mul_pos_left hrhs hden2.le)

/-- Exact binary power-control switching threshold in a symmetric two-user interference channel
($a_{11} = a_{22} = a > 0$, $a_{12} = a_{21} = c \ge 0$, $P > 0$, $b > 1$): single-user
transmission $(P, 0)$ strictly outperforms simultaneous full-power transmission $(P, P)$ if and
only if $1 + a P < c^2 P^2$. -/
theorem twoUserTinSumRate_full_lt_single_iff {b a c P : ℝ}
    (hb : 1 < b) (ha : 0 < a) (hc : 0 ≤ c) (hP : 0 < P) :
    twoUserTinSumRate b a c c a P P < twoUserTinSumRate b a c c a P 0 ↔
      1 + a * P < c ^ 2 * P ^ 2 := by
  rw [twoUserTinSumRate_lt_iff_twoUserSinrFactor_lt hb ha.le hc hc ha.le hP.le hP.le hP.le le_rfl]
  have hden : 0 < 1 + c * P := by positivity
  have hden2 : 0 < (1 + c * P) ^ 2 := by positivity
  have haP : 0 < a * P := mul_pos ha hP
  have hid := twoUserSinrFactor_single_sub_full_mul_denom (a := a) hden.ne'
  constructor
  · intro hlt
    have hmul : 0 < (twoUserSinrFactor a c c a P 0 - twoUserSinrFactor a c c a P P) *
        (1 + c * P) ^ 2 := mul_pos (sub_pos.mpr hlt) hden2
    rw [hid] at hmul
    have hsub : 0 < c ^ 2 * P ^ 2 - a * P - 1 := pos_of_mul_pos_right hmul haP.le
    linarith
  · intro hthresh
    have hmul : 0 < a * P * (c ^ 2 * P ^ 2 - a * P - 1) := mul_pos haP (by linarith)
    rw [← hid] at hmul
    exact sub_pos.mp (pos_of_mul_pos_left hmul hden2.le)

/-- Above the symmetric strong-interference threshold $1 + a P < c^2 P^2$, every symmetric
equal-power allocation $(p, p)$ with $p \in [0, P]$ is strictly dominated by single-user
transmission $(P, 0)$. -/
theorem twoUserTinSumRate_diag_lt_single_of_lt {b a c P p : ℝ}
    (hb : 1 < b) (ha : 0 < a) (hc : 0 ≤ c) (hP : 0 < P)
    (hthresh : 1 + a * P < c ^ 2 * P ^ 2) (hp : p ∈ Set.Icc 0 P) :
    twoUserTinSumRate b a c c a p p < twoUserTinSumRate b a c c a P 0 := by
  have hfull := (twoUserTinSumRate_full_lt_single_iff hb ha hc hP).mpr hthresh
  rcases eq_or_lt_of_le hp.2 with rfl | hpP
  · exact hfull
  · exact (strictMonoOn_twoUserTinSumRate_diag hb ha hc hp.1 hP.le hpP).trans hfull

end SymmetricInterference

end InformationTheory

end
