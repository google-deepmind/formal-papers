module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ArithmeticFunction.ColossallyAbundant.Pillars
import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Robin's Criterion for the Riemann Hypothesis

This module establishes unconditional base cases and sharpness results for Robin's inequality
$G(n) = \sigma_1(n) / (n \log\log n) < e^\gamma$ ($n > 5040$) under standard Lean axioms,
derives Robin's 1984 forward criterion (`RiemannHypothesis → PaperLib.Nat.RobinInequality`) as
`PaperLib.Nat.robinInequality_of_rh` from the canonical pillar
`PaperLib.Nat.robin_divisor_sum_inequality`, and deduces its standard pointwise, multiplicative,
and asymptotic corollaries:

1. **Unconditional base cases and sharpness witnesses** (proved under standard Lean axioms, zero
   megatheorem axioms):
   - the concrete threshold witness $G(5041) < e^\gamma$ via $5041 = 71^2$;
   - the infinite prime family $G(p) < e^\gamma$ for every prime $p \ge 23$;
   - sharpness of the strict threshold $5040 < n$ via $e^\gamma < G(5040)$;
   - sharpness of the constant $e^\gamma$ via Gronwall's lower oscillation theorem.
2. **Robin's criterion wrapper (`@[megatheorem_corollary]`)**: `PaperLib.Nat.robinInequality_of_rh`,
   asserting `RiemannHypothesis → PaperLib.Nat.RobinInequality` directly from the canonical pillar
   `PaperLib.Nat.robin_divisor_sum_inequality` (G. Robin, *Grandes valeurs de la fonction somme des
   diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. (9) **63** (1984), no. 2, 187–213,
   Théorème 1).
3. **Standard corollaries** (tagged `@[megatheorem_corollary]`): the pointwise quotient bound
   $G(n) < e^\gamma$ for $n > 5040$, the multiplicative divisor-sum bound
   $\sigma_1(n) < e^\gamma n \log\log n$ for $n > 5040$, and Ramanujan's asymptotic inequality
   `PaperLib.Nat.RamanujanInequality` under the Riemann Hypothesis.

## Main results

- Unconditional base cases & sharpness (`namespace PaperLib.Nat`):
  `PaperLib.Nat.robinQuotient_5041_lt_exp_eulerMascheroni`,
  `PaperLib.Nat.robinQuotient_lt_exp_eulerMascheroni_of_prime`,
  `PaperLib.Nat.not_forall_ge_5040_robinQuotient_lt`,
  `PaperLib.Nat.not_exists_forall_robinQuotient_lt_of_lt_exp_eulerMascheroni`.
- Robin's criterion & corollaries (`namespace PaperLib.Nat`):
  `PaperLib.Nat.robinInequality_of_rh`,
  `PaperLib.Nat.robinQuotient_lt_exp_eulerMascheroni_of_rh`,
  `PaperLib.Nat.sigma_one_lt_exp_eulerMascheroni_mul_of_rh`,
  `PaperLib.Nat.ramanujanInequality_of_riemannHypothesis_via_robin`.

## References

* Gennadiy Kalyabin, *Remainder in the Modified Mertens Formula and Ramanujan Inequality*,
  arXiv:2201.02663 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat
open scoped ArithmeticFunction.sigma

/-! ### 1. Unconditional Base Cases and Sharpness Witnesses -/

section BaseCasesAndSharpness

private lemma exp_nat_lt_of_pow_lt {k : ℕ} {x : ℝ} (h : (272 / 100 : ℝ) ^ k < x) :
    Real.exp (k : ℝ) < x := by
  have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ k ≤ (272 / 100 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he.le k
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  exact hpow.trans_lt h

/-- Concrete base case immediately above Robin's threshold $5040$: $G(5041) < e^\gamma$, proved
unconditionally under standard Lean axioms using $5041 = 71^2$. -/
theorem robinQuotient_5041_lt_exp_eulerMascheroni :
    (5041 : ℕ).robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have h71 : Nat.Prime 71 := by decide
  have hI_rat : (5041 : ℕ).abundancyIndex = 5113 / 5041 := by
    rw [show (5041 : ℕ) = 71 ^ 2 by norm_num, h71.abundancyIndex_pow_eq_sub_div 2]
    norm_num
  have hI : ((5041 : ℕ).abundancyIndex : ℝ) = 5113 / 5041 := by
    rw [hI_rat]
    norm_num
  have hlog5041 : (8 : ℝ) < Real.log ((5041 : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_nat_lt_of_pow_lt (k := 8) (by norm_num)
  have hll5041 : (2 : ℝ) < Real.log (Real.log ((5041 : ℕ) : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact (exp_nat_lt_of_pow_lt (k := 2) (by norm_num : (272 / 100 : ℝ) ^ 2 < 8)).trans hlog5041
  rw [robinQuotient_def, hI]
  calc (5113 / 5041 : ℝ) / Real.log (Real.log ((5041 : ℕ) : ℝ))
      < (5113 / 5041 : ℝ) / 2 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hll5041
    _ < 178 / 100 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant := Real.exp_eulerMascheroniConstant_gt

/-- Infinite family of prime base cases: every prime $p \ge 23$ satisfies $G(p) < e^\gamma$,
proved unconditionally under standard Lean axioms. -/
theorem robinQuotient_lt_exp_eulerMascheroni_of_prime {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    p.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hp_real : (23 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp23
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hI : (p.abundancyIndex : ℝ) = 1 + 1 / (p : ℝ) := by
    have hpow := hp.cast_abundancyIndex_pow_eq_geom_sum_real 1
    rw [pow_one] at hpow
    simpa [Finset.sum_range_succ] using hpow
  have hI_le : (p.abundancyIndex : ℝ) ≤ 24 / 23 := by
    rw [hI]
    have hdiv : (1 : ℝ) / (p : ℝ) ≤ 1 / 23 :=
      one_div_le_one_div_of_le (by norm_num) hp_real
    linarith
  have hlogp : (3 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hp_pos]
    exact (exp_nat_lt_of_pow_lt (k := 3)
      (by norm_num : (272 / 100 : ℝ) ^ 3 < 23)).trans_le hp_real
  have hllp : (1 : ℝ) < Real.log (Real.log (p : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hI_pos : (0 : ℝ) < (p.abundancyIndex : ℝ) := by
    rw [hI]
    positivity
  rw [robinQuotient_def]
  calc (p.abundancyIndex : ℝ) / Real.log (Real.log (p : ℝ))
      < (p.abundancyIndex : ℝ) / 1 := div_lt_div_of_pos_left hI_pos zero_lt_one hllp
    _ = (p.abundancyIndex : ℝ) := div_one _
    _ ≤ 24 / 23 := hI_le
    _ < 178 / 100 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant := Real.exp_eulerMascheroniConstant_gt

/-- Sharpness of Robin's strict threshold $5040 < n$: the non-strict bound $5040 \le n$ fails at
$n = 5040$ because $e^\gamma < G(5040)$. -/
theorem not_forall_ge_5040_robinQuotient_lt :
    ¬ ∀ n : ℕ, 5040 ≤ n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  fun h ↦ lt_asymm (h 5040 le_rfl) exp_eulerMascheroniConstant_lt_robinQuotient_5040

/-- Sharpness of the constant $e^\gamma$ in Robin's and Ramanujan's inequalities: by Gronwall's
lower oscillation theorem, no constant $c < e^\gamma$ eventually upper-bounds $G(n)$. -/
theorem not_exists_forall_robinQuotient_lt_of_lt_exp_eulerMascheroni {c : ℝ}
    (hc : c < Real.exp Real.eulerMascheroniConstant) :
    ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → n.robinQuotient < c := by
  rintro ⟨n₀, hn₀⟩
  have hfreq := frequently_gt_sub_robinQuotient (sub_pos.mpr hc)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn_ge, hn_gt⟩ := hfreq (n₀ + 1)
  have hlt := hn₀ n (by omega)
  linarith

end BaseCasesAndSharpness

/-! ### 2. Robin's Criterion Wrapper -/

section RobinCriterionSection

/-- **Robin's criterion (forward direction, 1984)**: if the Riemann Hypothesis holds, then
Robin's inequality $G(n) = \sigma_1(n) / (n \log\log n) < e^\gamma$ holds for every integer
$n > 5040$ (derived directly from `PaperLib.Nat.robin_divisor_sum_inequality`, G. Robin, *Grandes
valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. (9)
**63** (1984), no. 2, 187–213, Théorème 1). -/
@[megatheorem_corollary]
theorem robinInequality_of_rh (hRH : RiemannHypothesis) :
    RobinInequality :=
  fun _ hn ↦ robin_divisor_sum_inequality hRH hn

end RobinCriterionSection

/-! ### 3. Corollaries of Robin's Criterion -/

section RobinCorollaries

/-- Pointwise form of Robin's inequality under the Riemann Hypothesis: every integer $n > 5040$
satisfies $G(n) < e^\gamma$. -/
@[megatheorem_corollary]
theorem robinQuotient_lt_exp_eulerMascheroni_of_rh (hRH : RiemannHypothesis) {n : ℕ}
    (hn : 5040 < n) :
    n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  robinInequality_of_rh hRH n hn

/-- Multiplicative form of Robin's inequality under the Riemann Hypothesis: every integer
$n > 5040$ satisfies $\sigma_1(n) < e^\gamma n \log\log n$. -/
@[megatheorem_corollary]
theorem sigma_one_lt_exp_eulerMascheroni_mul_of_rh (hRH : RiemannHypothesis) {n : ℕ}
    (hn : 5040 < n) :
    (σ 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt : (1 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hn_real : (5040 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt
  have hden_pos : 0 < (n : ℝ) * Real.log (Real.log (n : ℝ)) := mul_pos hn_pos hll_pos
  have hrob := robinQuotient_lt_exp_eulerMascheroni_of_rh hRH hn
  rw [robinQuotient_eq_sigma_div, div_lt_iff₀ hden_pos] at hrob
  linarith [mul_assoc (Real.exp Real.eulerMascheroniConstant) (n : ℝ)
    (Real.log (Real.log (n : ℝ)))]

/-- Ramanujan's asymptotic inequality follows from the Riemann Hypothesis via Robin's criterion
(with explicit threshold $n_0 = 5040$). -/
@[megatheorem_corollary]
theorem ramanujanInequality_of_riemannHypothesis_via_robin (hRH : RiemannHypothesis) :
    RamanujanInequality :=
  (robinInequality_of_rh hRH).ramanujanInequality

end RobinCorollaries

end PaperLib.Nat
