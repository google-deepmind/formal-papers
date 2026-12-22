module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.ZetaZeros

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Effective Gaussian Criteria, Oscillation Records, and Disproof of Mertens's Conjecture

This module establishes the canonical `PaperLib` missing-pillar megatheorems for effective upper
bounds on the smallest counterexample $\mathfrak{x}$ to Mertens's conjecture and asymptotic
oscillation bounds for $q(x) = M(x) x^{-1/2}$, paired with unmarked base-case and
hypothesis-sharpness theorems proved under standard Lean axioms and `@[megatheorem_corollary]`
consequences:

1. **Unmarked base-case and hypothesis-sharpness witnesses** (under standard Lean axioms):
   - Sub-unit threshold base case: for every $X > 1$ and $c < 1$, there exists $x \in (1, X)$ with
     $c < |q(x)|$.
   - Lower-range sharpness counterexample: for every $y \in [0, 4]$,
     $\exp(y + \sqrt{y}) \le e^6 < 2500$ and no $x \in (1, \exp(y + \sqrt{y})]$ satisfies
     $1 \le |q(x)|$, refuting counterexample existence below $\exp(y + \sqrt{y})$ when $y \ge e^7$
     (together with the $> 1$ sum threshold) is dropped.
   - Magnitude sharpness barrier: for every $X > 1$, no $x \in (1, X)$ satisfies
     $X^{1/2} \le |q(x)|$.
2. **Canonical megatheorem pillars** (peer-reviewed published theorems):
   - `PaperLib.ArithmeticFunction.pintz_effective_mertens` (Pintz 1987, *Astérisque* 147–148,
     325–333, Lemma 4 and Theorem).
   - `PaperLib.ArithmeticFunction.saouter_teRiele_effective_mertens` (Saouter–te Riele 2014,
     *Math. Comp.* 83, 421–433, Lemma E and Theorem 1).
   - `PaperLib.ArithmeticFunction.hurst_mertensQuotient_oscillation_bounds` (Hurst 2018,
     *Math. Comp.* 87, 1013–1028, Theorem 1.1).
3. **Standard corollaries** (tagged `@[megatheorem_corollary]`):
   Pintz and Saouter–te Riele upper bounds on $\mathfrak{x}$, the tightened $0.99$-persistence
   bound $\mathfrak{x} < \exp(y + 2\sqrt{k y}) - \frac{99}{100}\alpha \exp(y/2 + \sqrt{k y})$,
   nonemptiness of `mertensCounterexampleSet`, refutation of `MertensConjecture`, squarefree integer
   attainment of $\mathfrak{x} > 2500$, and positive/negative oscillation bounds from Hurst's
   theorem.

## Main declarations

- `PaperLib.ArithmeticFunction.exists_mem_Ioo_abs_mertensQuotient_gt_of_lt_one`,
  `PaperLib.ArithmeticFunction.exp_add_sqrt_le_exp_six_and_lt_2500`,
  `PaperLib.ArithmeticFunction.not_exists_mem_Ioc_one_le_abs_mertensQuotient_of_le_four`,
  `PaperLib.ArithmeticFunction.not_forall_nonneg_exists_mem_Ioo_one_lt_abs_mertensQuotient`,
  `PaperLib.ArithmeticFunction.not_exists_mem_Ioo_rpow_half_le_abs_mertensQuotient`
- `PaperLib.ArithmeticFunction.pintz_effective_mertens`,
  `PaperLib.ArithmeticFunction.saouter_teRiele_effective_mertens`,
  `PaperLib.ArithmeticFunction.hurst_mertensQuotient_oscillation_bounds`
- `PaperLib.ArithmeticFunction.smallestMertensCounterexample_lt_of_pintzSum`,
  `PaperLib.ArithmeticFunction.smallestMertensCounterexample_lt_exp_add_sqrt_of_pintzSum`,
  `PaperLib.ArithmeticFunction.smallestMertensCounterexample_lt_of_saouterTeRieleSum`,
  `PaperLib.ArithmeticFunction.smallestMertensCounterexample_lt_exp_add_sqrt_of_saouterTeRieleSum`,
  `PaperLib.ArithmeticFunction.smallestMertensCounterexample_lt_tightened_of_saouterTeRieleSum`,
  `PaperLib.ArithmeticFunction.exists_ge_mertensQuotient_ge_hurst`,
  `PaperLib.ArithmeticFunction.exists_ge_mertensQuotient_le_hurst`,
  `PaperLib.ArithmeticFunction.nonempty_mertensCounterexampleSet`,
  `PaperLib.ArithmeticFunction.not_mertensConjecture`,
  `PaperLib.ArithmeticFunction.gt_2500_smallestMertensCounterexample_unconditional`,
  `PaperLib.ArithmeticFunction.exists_nat_squarefree_smallestMertensCounterexample_gt_2500`

## References

* Seungki Kim, Phong Q. Nguyen, *On counterexamples to the Mertens conjecture*, arXiv:2502.21021
  (2025) (source licensed under CC BY 4.0).
-/

public section

open ArithmeticFunction

namespace PaperLib.ArithmeticFunction

/-! ### 1. Base-Case and Hypothesis-Sharpness Witnesses Under Standard Lean Axioms -/

section SharpnessWitnesses

/-- Sub-unit threshold base case: for every $X > 1$ and every sub-unit threshold $c < 1$, there
exists $x \in (1, X)$ satisfying $c < |q(x)|$. -/
theorem exists_mem_Ioo_abs_mertensQuotient_gt_of_lt_one {X c : ℝ} (hX : 1 < X) (hc : c < 1) :
    ∃ x ∈ Set.Ioo 1 X, c < |mertensQuotient x| := by
  set d : ℝ := max c (1 / 2)
  have hd_pos : 0 < d := lt_max_of_lt_right (by norm_num)
  have hd_lt_one : d < 1 := max_lt hc (by norm_num)
  have hd_sq_lt : d ^ 2 < 1 := by nlinarith
  have hd_inv_gt : 1 < 1 / d ^ 2 := (one_lt_div (sq_pos_of_pos hd_pos)).mpr hd_sq_lt
  set U : ℝ := min X (min 2 (1 / d ^ 2))
  have hU_gt : 1 < U := lt_min hX (lt_min (by norm_num) hd_inv_gt)
  set x : ℝ := (1 + U) / 2
  have hx1 : 1 < x := by dsimp only [x]; linarith
  have hxU : x < U := by dsimp only [x]; linarith
  have hxX : x < X := hxU.trans_le (min_le_left _ _)
  have hx2 : x < 2 := hxU.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxd : x < 1 / d ^ 2 := hxU.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨x, ⟨hx1, hxX⟩, ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hfloor : ⌊x⌋₊ = 1 :=
    (Nat.floor_eq_iff hx_pos.le).mpr ⟨by norm_num; exact hx1.le, by norm_num; exact hx2⟩
  have hmert : mertens x = 1 := by simp [mertens_def, hfloor]
  rw [mertensQuotient_eq_div_sqrt hx_pos.le, hmert, abs_div, abs_one,
    abs_of_pos (Real.sqrt_pos.mpr hx_pos)]
  have hxd_mul : x * d ^ 2 < 1 := (lt_div_iff₀ (sq_pos_of_pos hd_pos)).mp hxd
  have hsq_prod : (d * Real.sqrt x) ^ 2 < 1 := by
    calc (d * Real.sqrt x) ^ 2 = Real.sqrt x ^ 2 * d ^ 2 := by ring
      _ = x * d ^ 2 := by rw [Real.sq_sqrt hx_pos.le]
      _ < 1 := hxd_mul
  have hd_mul_lt : d * Real.sqrt x < 1 := by
    nlinarith [mul_nonneg hd_pos.le (Real.sqrt_nonneg x)]
  have hd_lt_q : d < 1 / Real.sqrt x :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr hx_pos)).mpr hd_mul_lt
  exact (le_max_left c (1 / 2)).trans_lt hd_lt_q

/-- Elementary exponential bound: for every $y \in [0, 4]$,
$1 \le \exp(y + \sqrt{y}) \le e^6 < 2500$. -/
theorem exp_add_sqrt_le_exp_six_and_lt_2500 {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    1 ≤ Real.exp (y + Real.sqrt y) ∧
      Real.exp (y + Real.sqrt y) ≤ Real.exp 6 ∧ Real.exp 6 < 2500 := by
  have hsqrt : Real.sqrt y ≤ 2 := by
    calc Real.sqrt y ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hy4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨Real.one_le_exp (add_nonneg hy0 (Real.sqrt_nonneg y)),
    Real.exp_le_exp.mpr (by linarith), ?_⟩
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [hexp6]
  calc Real.exp 1 ^ 6 < 3 ^ 6 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
    _ < 2500 := by norm_num

/-- Hypothesis-sharpness counterexample for the lower range bound $y \ge e^7$: for every
$y \in [0, 4]$, $1 \le \exp(y + \sqrt{y})$ and no $x \in (1, \exp(y + \sqrt{y})]$ satisfies
$1 \le |q(x)|$. -/
theorem not_exists_mem_Ioc_one_le_abs_mertensQuotient_of_le_four {y : ℝ}
    (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    1 ≤ Real.exp (y + Real.sqrt y) ∧
      ¬ ∃ x ∈ Set.Ioc 1 (Real.exp (y + Real.sqrt y)), 1 ≤ |mertensQuotient x| := by
  obtain ⟨hle1, hle6, hlt2500⟩ := exp_add_sqrt_le_exp_six_and_lt_2500 hy0 hy4
  refine ⟨hle1, ?_⟩
  rintro ⟨x, ⟨hx1, hx_hi⟩, hq⟩
  have hx2500 : x ≤ 2500 := hx_hi.trans (hle6.trans hlt2500.le)
  exact (abs_mertensQuotient_lt_one_of_le_2500 hx1 hx2500).not_ge hq

/-- Negated-implication sharpness witness: dropping the lower range bound $y \ge e^7$ (together with
the $> 1$ sum threshold) in counterexample existence below $\exp(y + \sqrt{y})$ is false (witnessed
at $y = 4$). -/
theorem not_forall_nonneg_exists_mem_Ioo_one_lt_abs_mertensQuotient :
    ¬ ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp 50000 →
      ∃ x ∈ Set.Ioo 1 (Real.exp (y + Real.sqrt y)), 1 < |mertensQuotient x| := by
  intro h
  have h4_le : (4 : ℝ) ≤ Real.exp 50000 := by
    have h1 : (50000 : ℝ) < Real.exp 50000 := by linarith [Real.add_one_le_exp (50000 : ℝ)]
    linarith
  obtain ⟨x, ⟨hx1, hx_hi⟩, hq⟩ := h 4 (by norm_num) h4_le
  exact (not_exists_mem_Ioc_one_le_abs_mertensQuotient_of_le_four (y := 4)
    (by norm_num) le_rfl).2 ⟨x, ⟨hx1, hx_hi.le⟩, hq.le⟩

/-- Magnitude sharpness barrier: for every $X > 1$, $1 < X^{1/2}$ and no $x \in (1, X)$
satisfies $X^{1/2} \le |q(x)|$. -/
theorem not_exists_mem_Ioo_rpow_half_le_abs_mertensQuotient {X : ℝ} (hX : 1 < X) :
    1 < X ^ (1 / 2 : ℝ) ∧ ¬ ∃ x ∈ Set.Ioo 1 X, X ^ (1 / 2 : ℝ) ≤ |mertensQuotient x| := by
  refine ⟨by simpa using Real.rpow_lt_rpow zero_le_one hX (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
  rintro ⟨x, ⟨hx1, hxX⟩, hq⟩
  have hx0 : 0 ≤ x := (zero_lt_one.trans hx1).le
  have hle : |mertensQuotient x| ≤ x ^ (1 / 2 : ℝ) := abs_mertensQuotient_le_rpow_half hx0
  have hlt : x ^ (1 / 2 : ℝ) < X ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hx0 hxX (by norm_num)
  linarith

end SharpnessWitnesses

/-! ### 2. Canonical Megatheorem Pillars -/

section MegatheoremPillars

/-- **Pintz's Effective Mertens Criterion** (János Pintz, *An effective disproof of the Mertens
conjecture*, Astérisque 147–148 (1987), 325–333): for every $y \in [e^7, e^{50000}]$ satisfying
$1 + e^{-40} < |h_P(y)|$, there exists $x \in (1, \exp(y + 2\sqrt{1.5 \times 10^{-6}\,y}))$ such
that $|h_P(y)| - e^{-40} < |q(x)|$. -/
megatheorem pintz_effective_mertens :
    ∀ {y : ℝ}, y ∈ Set.Icc (Real.exp 7) (Real.exp 50000) →
      1 + 1 / Real.exp 40 < |pintzSum y| →
      ∃ x ∈ Set.Ioo 1 (Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y))),
        |pintzSum y| - 1 / Real.exp 40 < |mertensQuotient x|

/-- **Saouter–te Riele's Refined Effective Mertens Criterion** (Yannick Saouter and Herman te Riele,
*Improved results on the Mertens conjecture*, Math. Comp. 83 (2014), 421–433): for every
$y \in [e^7, e^{100}]$ satisfying $1 + 6 \times 10^{-8} < |h_{\mathrm{StR}}(y)| \le \frac{11}{10}$,
there exists $x \in (1, \exp(y + 2\sqrt{3 \times 10^{-9}\,y}))$ such that
$|h_{\mathrm{StR}}(y)| - 6 \times 10^{-8} < |q(x)|$. -/
megatheorem saouter_teRiele_effective_mertens :
    ∀ {y : ℝ}, y ∈ Set.Icc (Real.exp 7) (Real.exp 100) →
      1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y| →
      |saouterTeRieleSum y| ≤ (11 / 10 : ℝ) →
      ∃ x ∈ Set.Ioo 1 (Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y))),
        |saouterTeRieleSum y| - (6 / 10 ^ 8 : ℝ) < |mertensQuotient x|

/-- **Hurst's Asymptotic Oscillation Bounds for the Mertens Quotient** (Greg Hurst, *Computations of
the Mertens function and improved bounds on the Mertens conjecture*, Math. Comp. 87 (2018),
1013–1028): $\limsup_{x \to \infty} q(x) \ge 1.826054$ and
$\liminf_{x \to \infty} q(x) \le -1.837625$. -/
megatheorem hurst_mertensQuotient_oscillation_bounds :
    (∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ (1826054 / 10 ^ 6 : ℝ) ≤ mertensQuotient x) ∧
    (∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ mertensQuotient x ≤ -(1837625 / 10 ^ 6 : ℝ))

end MegatheoremPillars

/-! ### 3. Standard Corollaries -/

section Corollaries

private lemma two_mul_sqrt_mul_lt_sqrt {k y : ℝ} (hk0 : 0 ≤ k) (hk : 4 * k < 1) (hy : 0 < y) :
    2 * Real.sqrt (k * y) < Real.sqrt y := by
  have h1 : 2 * Real.sqrt (k * y) = Real.sqrt (4 * k) * Real.sqrt y := by
    rw [Real.sqrt_mul hk0, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [h1]
  have hlt1 : Real.sqrt (4 * k) < 1 := by
    calc Real.sqrt (4 * k) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hk
      _ = 1 := Real.sqrt_one
  exact mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hy) hlt1

/-- Under Pintz's hypotheses on $y \in [e^7, e^{50000}]$, the smallest counterexample satisfies
$\mathfrak{x} < \exp(y + 2\sqrt{1.5 \times 10^{-6}\,y})$. -/
@[megatheorem_corollary]
theorem smallestMertensCounterexample_lt_of_pintzSum {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 50000)) (hP : 1 + Real.exp (-40) < |pintzSum y|) :
    smallestMertensCounterexample <
      Real.exp (y + 2 * Real.sqrt ((3 / (2 * 10 ^ 6) : ℝ) * y)) := by
  have hP' : 1 + 1 / Real.exp 40 < |pintzSum y| := by rwa [one_div, ← Real.exp_neg]
  obtain ⟨x, ⟨hx1, hx_hi⟩, hq⟩ := pintz_effective_mertens hy hP'
  have hx_mem : x ∈ mertensCounterexampleSet :=
    mem_mertensCounterexampleSet_iff_one_le_abs_mertensQuotient.mpr ⟨hx1, by linarith⟩
  exact (isLeast_smallestMertensCounterexample ⟨x, hx_mem⟩ |>.2 hx_mem).trans_lt hx_hi

/-- **Pintz's Effective Upper Bound ($\exp(y + \sqrt{y})$ form)**: if $y \in [e^7, e^{50000}]$
satisfies $1 + e^{-40} < |h_P(y)|$, then $\mathfrak{x} < \exp(y + \sqrt{y})$. -/
@[megatheorem_corollary]
theorem smallestMertensCounterexample_lt_exp_add_sqrt_of_pintzSum {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 50000)) (hP : 1 + Real.exp (-40) < |pintzSum y|) :
    smallestMertensCounterexample < Real.exp (y + Real.sqrt y) := by
  have hy_pos : 0 < y := (Real.exp_pos 7).trans_le hy.1
  refine (smallestMertensCounterexample_lt_of_pintzSum hy hP).trans (Real.exp_lt_exp.mpr ?_)
  linarith [two_mul_sqrt_mul_lt_sqrt (k := 3 / (2 * 10 ^ 6)) (by norm_num) (by norm_num) hy_pos]

/-- Under Saouter–te Riele's hypotheses on $y \in [e^7, e^{100}]$ with
$|h_{\mathrm{StR}}(y)| \le \frac{11}{10}$, the smallest counterexample satisfies
$\mathfrak{x} < \exp(y + 2\sqrt{3 \times 10^{-9}\,y})$. -/
@[megatheorem_corollary]
theorem smallestMertensCounterexample_lt_of_saouterTeRieleSum {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 100))
    (hS : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y|)
    (hS_le : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample <
      Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) := by
  obtain ⟨x, ⟨hx1, hx_hi⟩, hq⟩ := saouter_teRiele_effective_mertens hy hS hS_le
  have hx_mem : x ∈ mertensCounterexampleSet :=
    mem_mertensCounterexampleSet_iff_one_le_abs_mertensQuotient.mpr ⟨hx1, by linarith⟩
  exact (isLeast_smallestMertensCounterexample ⟨x, hx_mem⟩ |>.2 hx_mem).trans_lt hx_hi

/-- Simplified $\exp(y + \sqrt{y})$ corollary of Saouter–te Riele's effective Mertens criterion:
for $y \in [e^7, e^{100}]$ with $1 + 6 \times 10^{-8} < |h_{\mathrm{StR}}(y)| \le \frac{11}{10}$,
one has $\mathfrak{x} < \exp(y + \sqrt{y})$. -/
@[megatheorem_corollary]
theorem smallestMertensCounterexample_lt_exp_add_sqrt_of_saouterTeRieleSum {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 100))
    (hS : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y|)
    (hS_le : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample < Real.exp (y + Real.sqrt y) := by
  have hy_pos : 0 < y := (Real.exp_pos 7).trans_le hy.1
  refine (smallestMertensCounterexample_lt_of_saouterTeRieleSum hy hS hS_le).trans
    (Real.exp_lt_exp.mpr ?_)
  linarith [two_mul_sqrt_mul_lt_sqrt (k := 3 / 10 ^ 9) (by norm_num) (by norm_num) hy_pos]

/-- **Tightened $0.99$-persistence upper bound on $\mathfrak{x}$**: for $y \in [e^7, e^{100}]$
with $|h_{\mathrm{StR}}(y)| \le \frac{11}{10}$ and excess
$\alpha = |h_{\mathrm{StR}}(y)| - (1 + 6 \times 10^{-8}) > 0$ satisfying
$200(\alpha + 1) \le \alpha \exp(y / 2 + \sqrt{3 \times 10^{-9}\,y})$, one has
$\mathfrak{x} < \exp(y + 2\sqrt{3 \times 10^{-9}\,y}) -
\frac{99}{100}\alpha \exp(y / 2 + \sqrt{3 \times 10^{-9}\,y})$. -/
@[megatheorem_corollary]
theorem smallestMertensCounterexample_lt_tightened_of_saouterTeRieleSum {y : ℝ}
    (hy : y ∈ Set.Icc (Real.exp 7) (Real.exp 100))
    (hS : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y|)
    (hS_le : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ))
    (hmod : 200 * ((|saouterTeRieleSum y| - (1 + 6 / 10 ^ 8 : ℝ)) + 1) ≤
      (|saouterTeRieleSum y| - (1 + 6 / 10 ^ 8 : ℝ)) *
        Real.exp (y / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * y))) :
    smallestMertensCounterexample <
      Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) -
        (99 / 100 : ℝ) * (|saouterTeRieleSum y| - (1 + 6 / 10 ^ 8 : ℝ)) *
          Real.exp (y / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) := by
  set α : ℝ := |saouterTeRieleSum y| - (1 + 6 / 10 ^ 8 : ℝ)
  set X : ℝ := Real.exp (y + 2 * Real.sqrt ((3 / 10 ^ 9 : ℝ) * y))
  have hX_half : X ^ (1 / 2 : ℝ) = Real.exp (y / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) := by
    dsimp only [X]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hX : 1 ≤ (1 - (99 / 100 : ℝ)) * α * X ^ (1 / 2 : ℝ) := by
    rw [hX_half]
    have hmod' : 200 * (α + 1) ≤ α * Real.exp (y / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) := hmod
    calc (1 : ℝ) ≤ (1 / 100 : ℝ) * (200 * (α + 1)) := by linarith
      _ ≤ (1 / 100 : ℝ) * (α * Real.exp (y / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * y))) :=
          mul_le_mul_of_nonneg_left hmod' (by norm_num)
      _ = (1 - (99 / 100 : ℝ)) * α * Real.exp (y / 2 + Real.sqrt ((3 / 10 ^ 9 : ℝ) * y)) := by
          ring
  obtain ⟨x, hx_mem, hq⟩ := saouter_teRiele_effective_mertens hy hS hS_le
  have hq' : 1 + α ≤ |mertensQuotient x| := by dsimp only [α]; linarith
  rw [← hX_half]
  exact smallestMertensCounterexample_lt_sub_mul_rpow (c := (99 / 100 : ℝ)) hα_pos
    (by norm_num) (by norm_num) hX ⟨x, hx_mem, hq'⟩

/-- Positive asymptotic oscillation bound (Hurst 2018): for every $X \in \mathbb{R}$ there exists
$x \ge X$ with $1.826054 \le q(x)$. -/
@[megatheorem_corollary]
theorem exists_ge_mertensQuotient_ge_hurst (X : ℝ) :
    ∃ x : ℝ, X ≤ x ∧ (1826054 / 10 ^ 6 : ℝ) ≤ mertensQuotient x :=
  hurst_mertensQuotient_oscillation_bounds.1 X

/-- Negative asymptotic oscillation bound (Hurst 2018): for every $X \in \mathbb{R}$ there exists
$x \ge X$ with $q(x) \le -1.837625$. -/
@[megatheorem_corollary]
theorem exists_ge_mertensQuotient_le_hurst (X : ℝ) :
    ∃ x : ℝ, X ≤ x ∧ mertensQuotient x ≤ -(1837625 / 10 ^ 6 : ℝ) :=
  hurst_mertensQuotient_oscillation_bounds.2 X

/-- The set `mertensCounterexampleSet` of counterexamples to Mertens's conjecture is nonempty. -/
@[megatheorem_corollary]
theorem nonempty_mertensCounterexampleSet : mertensCounterexampleSet.Nonempty := by
  obtain ⟨x, hx2, hq⟩ := exists_ge_mertensQuotient_ge_hurst 2
  have hx1 : 1 < x := by linarith
  have habs : 1 ≤ |mertensQuotient x| := (by norm_num : (1 : ℝ) ≤ 1826054 / 10 ^ 6).trans
    (hq.trans (le_abs_self _))
  exact ⟨x, mem_mertensCounterexampleSet_iff_one_le_abs_mertensQuotient.mpr ⟨hx1, habs⟩⟩

/-- **Disproof of Mertens's Conjecture**: `MertensConjecture` is false. -/
@[megatheorem_corollary]
theorem not_mertensConjecture : ¬ MertensConjecture :=
  not_mertensConjecture_iff_nonempty.mpr nonempty_mertensCounterexampleSet

/-- The smallest counterexample $\mathfrak{x}$ to Mertens's conjecture strictly exceeds $2500$. -/
@[megatheorem_corollary]
theorem gt_2500_smallestMertensCounterexample_unconditional :
    2500 < smallestMertensCounterexample :=
  gt_2500_smallestMertensCounterexample nonempty_mertensCounterexampleSet

/-- The smallest counterexample $\mathfrak{x}$ to Mertens's conjecture is attained at a squarefree
integer $N > 2500$ satisfying $N < M_{\mathbb{N}}(N)^2$. -/
@[megatheorem_corollary]
theorem exists_nat_squarefree_smallestMertensCounterexample_gt_2500 :
    ∃ N : ℕ, Squarefree N ∧ 2500 < N ∧ smallestMertensCounterexample = (N : ℝ) ∧
      (N : ℤ) < mertensNat N ^ 2 := by
  obtain ⟨N, heq, _, hsq, hstrict⟩ :=
    exists_nat_squarefree_smallestMertensCounterexample nonempty_mertensCounterexampleSet
  have hgt : 2500 < N := by
    have hR : ((2500 : ℕ) : ℝ) < (N : ℝ) := by
      simpa [heq] using gt_2500_smallestMertensCounterexample_unconditional
    exact Nat.cast_lt.mp hR
  have hsq_lt : (N : ℤ) < mertensNat N ^ 2 := by
    have hrpow_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < |mertens N| ^ 2 :=
      pow_lt_pow_left₀ hstrict (by positivity) (by decide)
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg N), sq_abs, mertens_natCast] at hrpow_sq
    exact_mod_cast hrpow_sq
  exact ⟨N, hsq, hgt, heq, hsq_lt⟩

end Corollaries

end PaperLib.ArithmeticFunction
