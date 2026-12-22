module

public import PaperLib.NumberTheory.Diophantine.BalancingSequence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Binet Representation, Growth Bounds, and Quadratic Unit Norms for Balancing-Like Sequences

This module develops the real-analytic and Diophantine theory of the balancing-like sequence
`PaperLib.Int.balancingLikeSeq` ($x_n(A)$) and its companion sequence
`PaperLib.Int.balancingCompanionSeq` ($y_n(A)$) via their real quadratic characteristic roots:

1. **Linear companion relations (`namespace PaperLib.Int`)**: Expresses $y_n(A)$ linearly in terms
   of adjacent terms of $(x_n(A))$ via $y_n(A) = 2 x_{n+1}(A) - A x_n(A)$ for all $n \ge 0$ and
   $y_n(A) = x_{n+1}(A) - x_{n-1}(A)$ for all $n \ge 1$.
2. **Characteristic roots and minimal dominant root (`namespace PaperLib.Int`,
   `namespace PaperLib.Real`)**: Defines the dominant root `PaperLib.Int.balancingRoot`
   ($\gamma(A) = (A + \sqrt{A^2 - 4}) / 2$), the recessive conjugate root
   `PaperLib.Int.balancingConj` ($\delta(A) = (A - \sqrt{A^2 - 4}) / 2$), and the minimal dominant
   root `PaperLib.Real.minBalancingRoot` ($\psi = (3 + \sqrt{5}) / 2 = \gamma(3) > 2 > 1$), and
   establishes Vieta's identities, quadratic root equations, strict monotonicity of
   $A \mapsto \gamma(A)$ on $[2, \infty) \cap \mathbb{Z}$, and the two-sided order bounds
   $0 < \delta(A) < 1 < \psi \le \gamma(A)$ and $A - 1 < \gamma(A) < A$ for $A \ge 3$.
3. **Binet formulas and exponential growth bounds (`namespace PaperLib.Int`)**: Proves the Binet
   identities $\sqrt{A^2 - 4}\, x_n(A) = \gamma(A)^n - \delta(A)^n$,
   $x_n(A) = (\gamma(A)^n - \delta(A)^n) / \sqrt{A^2 - 4}$ ($A \ge 3$), and
   $y_n(A) = \gamma(A)^n + \delta(A)^n$ ($A \ge 2$), the two-sided exponential bounds
   $\gamma(A)^{n-2} \le \gamma(A)^{n-1} \le x_n(A) < \gamma(A)^n$ ($n \ge 1$, with strict lower
   bound for $n \ge 2$), and the proper-multiple quotient estimate
   $\gamma(A)^{(l-1) d} < x_{l d}(A) / x_d(A)$ for $d \ge 1$ and $l \ge 2$.
4. **Irrationality of discriminants and root powers (`namespace PaperLib.Int`)**: Shows for
   $A \ge 3$ that $A^2 - 4$ is not an integer square, $\sqrt{A^2 - 4}$ is irrational, every
   positive power $\gamma(A)^d$ ($d \ge 1$) is irrational, and $c_1 \gamma(A)^d + c_2 \ne 0$
   whenever $c_1 \ne 0$.
5. **Galois-conjugate symmetry, quadratic norm integrality, and Liouville bounds
   (`namespace PaperLib.Int`)**: Evaluates $P(\gamma(A)) \pm P(\delta(A))$ and the Galois norm
   $P(\gamma(A)) P(\delta(A)) = W^2 - A W V + V^2 \in \mathbb{Z}$ for every $P \in \mathbb{Z}[X]$,
   deduces conjugate vanishing symmetry $P(\gamma(A)) = 0 \iff P(\delta(A)) = 0$ and the product
   lower bound $|P(\gamma(A))| \cdot |P(\delta(A))| \ge 1$ when $P(\gamma(A)) \ne 0$, and transfers
   these to sparse integer linear combinations $\sum_{r=1}^k c_r \gamma(A)^{e_r}$ and effective
   quadratic-irrationality bounds for $\gamma(A)^d$.

## Main definitions

* `PaperLib.Int.balancingRoot`, `PaperLib.Int.balancingConj`: dominant and recessive characteristic
  roots of $X^2 - A X + 1$.
* `PaperLib.Real.minBalancingRoot`: the minimal dominant root $\psi = (3 + \sqrt{5}) / 2$.

## Main results

* `PaperLib.Int.balancingCompanionSeq_eq_two_mul_sub`, `PaperLib.Int.balancingCompanionSeq_eq_sub`:
  linear formulas expressing `PaperLib.Int.balancingCompanionSeq` in terms of
  `PaperLib.Int.balancingLikeSeq`.
* `PaperLib.Int.sub_mul_cast_balancingLikeSeq`, `PaperLib.Int.sqrt_mul_cast_balancingLikeSeq`,
  `PaperLib.Int.binet_balancingLikeSeq`, `PaperLib.Int.binet_balancingCompanionSeq`: Binet
  representations of `PaperLib.Int.balancingLikeSeq` and `PaperLib.Int.balancingCompanionSeq`.
* `PaperLib.Int.balancingRoot_pow_sub_one_le_balancingLikeSeq`,
  `PaperLib.Int.balancingRoot_pow_sub_one_lt_balancingLikeSeq`,
  `PaperLib.Int.balancingLikeSeq_lt_balancingRoot_pow`,
  `PaperLib.Int.balancingLikeSeq_le_balancingRoot_pow`,
  `PaperLib.Int.balancingRoot_zpow_sub_two_le_balancingLikeSeq`,
  `PaperLib.Int.balancingRoot_pow_lt_div_balancingLikeSeq`: exponential and proper-multiple
  quotient bounds.
* `PaperLib.Int.not_isSquare_sq_sub_four`, `PaperLib.Int.irrational_sqrt_sq_sub_four`,
  `PaperLib.Int.irrational_balancingRoot_pow`, `PaperLib.Int.mul_balancingRoot_pow_add_ne_zero`:
  non-squareness and irrationality of $\sqrt{A^2 - 4}$ and $\gamma(A)^d$.
* `PaperLib.Int.aeval_balancingRoot_add_aeval_balancingConj`,
  `PaperLib.Int.aeval_balancingRoot_sub_aeval_balancingConj`,
  `PaperLib.Int.aeval_balancingRoot_eq_zero_iff`,
  `PaperLib.Int.aeval_balancingRoot_mul_aeval_balancingConj_eq_int`,
  `PaperLib.Int.one_le_abs_aeval_balancingRoot_mul`: Galois trace, difference, vanishing
  equivalence, and norm integrality for integer polynomials.
* `PaperLib.Int.sum_balancingRoot_pow_eq_zero_iff`, `PaperLib.Int.abs_sum_balancingConj_pow_le`,
  `PaperLib.Int.inv_mul_le_abs_sum_balancingRoot_pow`,
  `PaperLib.Int.inv_two_mul_le_abs_mul_balancingRoot_pow_add`,
  `PaperLib.Int.inv_two_mul_max_le_abs_balancingRoot_pow_sub_div`: sparse exponential-sum and
  Liouville lower bounds for powers of `PaperLib.Int.balancingRoot`.

## References

* G. K. Panda and P. K. Ray, *Cobalancing numbers and cobalancers*, Int. J. Math. Math. Sci.
  2005 (2005), 1189–1200, DOI: `10.1155/ijmms.2005.1189`.
* G. K. Panda, *Sequence balancing and cobalancing numbers*, The Fibonacci Quarterly 45 (2007),
  265–271, DOI: `10.1080/00150517.2007.12428219`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs 104, AMS, 2003, DOI: `10.1090/surv/104`.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, DOI: `10.1007/978-3-662-03983-0`.
* Bijan Kumar Patel, Prashant Tiwari, *Diophantine Equation with Balancing-like Sequences
  Associated to the Pillai-Tijdeman-type Problem*, arXiv:2105.15127 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Int

/-! ### Linear companion relations -/

/-- For every $A \in \mathbb{Z}$ and $n \in \mathbb{N}$, the companion term $y_n(A)$ satisfies
$y_n(A) = 2 x_{n+1}(A) - A x_n(A)$. -/
theorem balancingCompanionSeq_eq_two_mul_sub (A : ℤ) (n : ℕ) :
    balancingCompanionSeq A n = 2 * balancingLikeSeq A (n + 1) - A * balancingLikeSeq A n := by
  induction n using _root_.Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [balancingCompanionSeq_one, show (1 + 1 : ℕ) = 2 from rfl, balancingLikeSeq_two,
      balancingLikeSeq_one]
    ring
  | more n ih0 ih1 =>
    rw [balancingCompanionSeq_add_two, ih0, ih1, show n + 2 + 1 = (n + 1) + 2 from rfl,
      balancingLikeSeq_add_two A (n + 1), balancingLikeSeq_add_two A n]
    ring

/-- For every $A \in \mathbb{Z}$ and $n \ge 1$, the companion term $y_n(A)$ satisfies
$y_n(A) = x_{n+1}(A) - x_{n-1}(A)$. -/
theorem balancingCompanionSeq_eq_sub (A : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    balancingCompanionSeq A n = balancingLikeSeq A (n + 1) - balancingLikeSeq A (n - 1) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  rw [balancingCompanionSeq_eq_two_mul_sub, show m + 1 + 1 = m + 2 from rfl,
    _root_.Nat.add_sub_cancel, balancingLikeSeq_add_two]
  ring

/-! ### Characteristic roots -/

/-- The **dominant characteristic root** $\gamma(A) = (A + \sqrt{A^2 - 4}) / 2 \in \mathbb{R}$
associated with an integer parameter $A \in \mathbb{Z}$ (the larger real root of
$X^2 - A X + 1 = 0$ when $A \ge 2$). -/
@[expose]
noncomputable def balancingRoot (A : ℤ) : ℝ :=
  ((A : ℝ) + _root_.Real.sqrt ((A : ℝ) ^ 2 - 4)) / 2

/-- Defining formula for `PaperLib.Int.balancingRoot`. -/
theorem balancingRoot_def (A : ℤ) :
    balancingRoot A = ((A : ℝ) + _root_.Real.sqrt ((A : ℝ) ^ 2 - 4)) / 2 := rfl

/-- At the parabolic boundary $A = 2$, `PaperLib.Int.balancingRoot 2` equals $1$. -/
@[simp, grind =]
theorem balancingRoot_at_two : balancingRoot 2 = 1 := by
  rw [balancingRoot_def]
  norm_num

/-- The **recessive (conjugate) characteristic root**
$\delta(A) = (A - \sqrt{A^2 - 4}) / 2 \in \mathbb{R}$ associated with an integer parameter
$A \in \mathbb{Z}$ (the smaller real root of $X^2 - A X + 1 = 0$ when $A \ge 2$). -/
@[expose]
noncomputable def balancingConj (A : ℤ) : ℝ :=
  ((A : ℝ) - _root_.Real.sqrt ((A : ℝ) ^ 2 - 4)) / 2

/-- Defining formula for `PaperLib.Int.balancingConj`. -/
theorem balancingConj_def (A : ℤ) :
    balancingConj A = ((A : ℝ) - _root_.Real.sqrt ((A : ℝ) ^ 2 - 4)) / 2 := rfl

/-- At the parabolic boundary $A = 2$, `PaperLib.Int.balancingConj 2` equals $1$. -/
@[simp, grind =]
theorem balancingConj_at_two : balancingConj 2 = 1 := by
  rw [balancingConj_def]
  norm_num

end PaperLib.Int

namespace PaperLib.Real

/-! ### Minimal dominant balancing root -/

/-- The **minimal dominant balancing root** $\psi = (3 + \sqrt{5}) / 2 \in \mathbb{R}$, matching
`PaperLib.Int.balancingRoot 3` at the smallest hyperbolic parameter $A = 3$. -/
@[expose]
noncomputable def minBalancingRoot : ℝ :=
  (3 + _root_.Real.sqrt 5) / 2

/-- Defining formula for `PaperLib.Real.minBalancingRoot`. -/
theorem minBalancingRoot_def : minBalancingRoot = (3 + _root_.Real.sqrt 5) / 2 := rfl

/-- `PaperLib.Real.minBalancingRoot` coincides with `PaperLib.Int.balancingRoot 3`. -/
theorem minBalancingRoot_eq_balancingRoot_three :
    minBalancingRoot = PaperLib.Int.balancingRoot 3 := by
  rw [minBalancingRoot_def, PaperLib.Int.balancingRoot_def]
  norm_num

/-- Strict lower bound $2 < \psi$ for `PaperLib.Real.minBalancingRoot`. -/
theorem two_lt_minBalancingRoot : 2 < minBalancingRoot := by
  have h5 : (1 : ℝ) < _root_.Real.sqrt 5 := by
    rw [← _root_.Real.sqrt_one]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [minBalancingRoot_def]
  linarith

/-- Strict lower bound $1 < \psi$ for `PaperLib.Real.minBalancingRoot`. -/
theorem one_lt_minBalancingRoot : 1 < minBalancingRoot :=
  by linarith [two_lt_minBalancingRoot]

/-- The real logarithm of `PaperLib.Real.minBalancingRoot` is strictly positive. -/
theorem log_minBalancingRoot_pos : 0 < _root_.Real.log minBalancingRoot :=
  _root_.Real.log_pos one_lt_minBalancingRoot

end PaperLib.Real

namespace PaperLib.Int

/-! ### Algebraic and order properties of the characteristic roots -/

private lemma sq_sub_four_nonneg {A : ℤ} (hA : 2 ≤ A) : 0 ≤ (A : ℝ) ^ 2 - 4 := by
  have hA' : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  nlinarith

private lemma balancingRoot_pos_of_two_le {A : ℤ} (hA : 2 ≤ A) : 0 < balancingRoot A := by
  have hA' : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hsqrt : 0 ≤ Real.sqrt ((A : ℝ) ^ 2 - 4) := Real.sqrt_nonneg _
  rw [balancingRoot_def]
  linarith

private lemma balancingRoot_mul_balancingConj_aux {A : ℤ} (hA : 2 ≤ A) :
    balancingRoot A * balancingConj A = 1 := by
  have hsq : Real.sqrt ((A : ℝ) ^ 2 - 4) ^ 2 = (A : ℝ) ^ 2 - 4 :=
    Real.sq_sqrt (sq_sub_four_nonneg hA)
  rw [balancingRoot_def, balancingConj_def]
  linear_combination -hsq / 4

private lemma balancingRoot_sq_sub_aux {A : ℤ} (hA : 2 ≤ A) :
    balancingRoot A ^ 2 - (A : ℝ) * balancingRoot A + 1 = 0 := by
  have hsq : Real.sqrt ((A : ℝ) ^ 2 - 4) ^ 2 = (A : ℝ) ^ 2 - 4 :=
    Real.sq_sqrt (sq_sub_four_nonneg hA)
  rw [balancingRoot_def]
  linear_combination hsq / 4

/-- Vieta sum identity $\gamma(A) + \delta(A) = A$ for $A \ge 2$. -/
theorem balancingRoot_add_balancingConj {A : ℤ} (hA : 2 ≤ A) :
    balancingRoot A + balancingConj A = (A : ℝ) := by
  refine mul_left_cancel₀ (balancingRoot_pos_of_two_le hA).ne' ?_
  linear_combination balancingRoot_sq_sub_aux hA + balancingRoot_mul_balancingConj_aux hA

/-- Difference identity $\gamma(A) - \delta(A) = \sqrt{A^2 - 4}$ for $A \ge 2$. -/
theorem balancingRoot_sub_balancingConj {A : ℤ} (hA : 2 ≤ A) :
    balancingRoot A - balancingConj A = Real.sqrt ((A : ℝ) ^ 2 - 4) := by
  have hdiff_nonneg : 0 ≤ balancingRoot A - balancingConj A := by
    rw [balancingRoot_def, balancingConj_def]
    linarith [Real.sqrt_nonneg ((A : ℝ) ^ 2 - 4)]
  have hsq : (balancingRoot A - balancingConj A) ^ 2 = (A : ℝ) ^ 2 - 4 := by
    have hsum := balancingRoot_add_balancingConj hA
    have hmul := balancingRoot_mul_balancingConj_aux hA
    linear_combination (balancingRoot A + balancingConj A + (A : ℝ)) * hsum - 4 * hmul
  rw [← hsq, Real.sqrt_sq hdiff_nonneg]

/-- Vieta product identity $\gamma(A) \delta(A) = 1$ for $A \ge 2$. -/
theorem balancingRoot_mul_balancingConj {A : ℤ} (hA : 2 ≤ A) :
    balancingRoot A * balancingConj A = 1 :=
  balancingRoot_mul_balancingConj_aux hA

/-- Reciprocal identity $\delta(A) = \gamma(A)^{-1}$ for $A \ge 2$. -/
theorem balancingConj_eq_inv_balancingRoot {A : ℤ} (hA : 2 ≤ A) :
    balancingConj A = (balancingRoot A)⁻¹ :=
  eq_inv_of_mul_eq_one_right (balancingRoot_mul_balancingConj hA)

/-- Reciprocal power identity $\delta(A)^n = (\gamma(A)^n)^{-1}$ for $A \ge 2$ and
$n \in \mathbb{N}$. -/
theorem balancingConj_pow_eq_inv {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    balancingConj A ^ n = (balancingRoot A ^ n)⁻¹ := by
  rw [balancingConj_eq_inv_balancingRoot hA, inv_pow]

/-- Dominant characteristic polynomial equation $\gamma(A)^2 - A \gamma(A) + 1 = 0$ for
$A \ge 2$. -/
theorem balancingRoot_sq_sub {A : ℤ} (hA : 2 ≤ A) :
    balancingRoot A ^ 2 - (A : ℝ) * balancingRoot A + 1 = 0 :=
  balancingRoot_sq_sub_aux hA

/-- Recessive characteristic polynomial equation $\delta(A)^2 - A \delta(A) + 1 = 0$ for
$A \ge 2$. -/
theorem balancingConj_sq_sub {A : ℤ} (hA : 2 ≤ A) :
    balancingConj A ^ 2 - (A : ℝ) * balancingConj A + 1 = 0 := by
  rw [← balancingRoot_add_balancingConj hA, ← balancingRoot_mul_balancingConj hA]
  ring

/-- `PaperLib.Int.balancingRoot` is strictly increasing on $\{A \in \mathbb{Z} : 2 \le A\}$. -/
theorem strictMonoOn_balancingRoot : StrictMonoOn balancingRoot (Set.Ici 2) := by
  intro A₁ hA₁ A₂ _ hlt
  have hA₁_le : (2 : ℝ) ≤ (A₁ : ℝ) := by exact_mod_cast hA₁
  have hA_lt : (A₁ : ℝ) < (A₂ : ℝ) := by exact_mod_cast hlt
  have hsqrt : Real.sqrt ((A₁ : ℝ) ^ 2 - 4) < Real.sqrt ((A₂ : ℝ) ^ 2 - 4) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  rw [balancingRoot_def, balancingRoot_def]
  linarith

/-- For $A \ge 3$, $\sqrt{A^2 - 4}$ is strictly positive. -/
theorem sqrt_sq_sub_four_pos {A : ℤ} (hA : 3 ≤ A) : 0 < Real.sqrt ((A : ℝ) ^ 2 - 4) := by
  have hA' : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- For $A \ge 3$, $1 < \sqrt{A^2 - 4}$. -/
theorem one_lt_sqrt_sq_sub_four {A : ℤ} (hA : 3 ≤ A) : 1 < Real.sqrt ((A : ℝ) ^ 2 - 4) := by
  have hA' : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)

private lemma sub_two_lt_sqrt_sq_sub_four {A : ℤ} (hA : 3 ≤ A) :
    (A : ℝ) - 2 < Real.sqrt ((A : ℝ) ^ 2 - 4) := by
  have hA' : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  rw [← Real.sqrt_sq (by linarith : 0 ≤ (A : ℝ) - 2)]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma sqrt_sq_sub_four_lt_cast {A : ℤ} (hA : 3 ≤ A) :
    Real.sqrt ((A : ℝ) ^ 2 - 4) < (A : ℝ) := by
  have hA' : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ (A : ℝ))]
  exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)

/-- For $A \ge 3$, the recessive root $\delta(A)$ is strictly positive. -/
theorem balancingConj_pos {A : ℤ} (hA : 3 ≤ A) : 0 < balancingConj A := by
  have hlt := sqrt_sq_sub_four_lt_cast hA
  rw [balancingConj_def]
  linarith

/-- For $A \ge 3$, the recessive root satisfies $\delta(A) < 1$. -/
theorem balancingConj_lt_one {A : ℤ} (hA : 3 ≤ A) : balancingConj A < 1 := by
  have hgt := sub_two_lt_sqrt_sq_sub_four hA
  rw [balancingConj_def]
  linarith

/-- For $A \ge 3$, `PaperLib.Real.minBalancingRoot` is a lower bound for
`PaperLib.Int.balancingRoot A`. -/
theorem minBalancingRoot_le_balancingRoot {A : ℤ} (hA : 3 ≤ A) :
    PaperLib.Real.minBalancingRoot ≤ balancingRoot A := by
  rw [PaperLib.Real.minBalancingRoot_eq_balancingRoot_three]
  exact strictMonoOn_balancingRoot.monotoneOn (by simp) (by simp; omega) hA

/-- For $A \ge 3$, the dominant root satisfies $1 < \gamma(A)$. -/
theorem one_lt_balancingRoot {A : ℤ} (hA : 3 ≤ A) : 1 < balancingRoot A :=
  Real.one_lt_minBalancingRoot.trans_le (minBalancingRoot_le_balancingRoot hA)

/-- For $A \ge 3$, the dominant root $\gamma(A)$ is strictly positive. -/
theorem balancingRoot_pos {A : ℤ} (hA : 3 ≤ A) : 0 < balancingRoot A :=
  by linarith [one_lt_balancingRoot hA]

/-- For $A \ge 3$, the dominant root satisfies $A - 1 < \gamma(A)$. -/
theorem sub_one_lt_balancingRoot {A : ℤ} (hA : 3 ≤ A) : (A : ℝ) - 1 < balancingRoot A := by
  have hgt := sub_two_lt_sqrt_sq_sub_four hA
  rw [balancingRoot_def]
  linarith

/-- For $A \ge 3$, the dominant root satisfies $\gamma(A) < A$. -/
theorem balancingRoot_lt_cast {A : ℤ} (hA : 3 ≤ A) : balancingRoot A < (A : ℝ) := by
  have hlt := sqrt_sq_sub_four_lt_cast hA
  rw [balancingRoot_def]
  linarith

/-! ### Binet formulas and exponential growth bounds -/

/-- Cleared-denominator Binet identity $(\gamma(A) - \delta(A)) x_n(A) = \gamma(A)^n - \delta(A)^n$
for $A \ge 2$ and $n \in \mathbb{N}$. -/
theorem sub_mul_cast_balancingLikeSeq {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    (balancingRoot A - balancingConj A) * (balancingLikeSeq A n : ℝ) =
      balancingRoot A ^ n - balancingConj A ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [balancingLikeSeq_add_two]
    push_cast
    have hstep :
        (balancingRoot A - balancingConj A) *
            ((A : ℝ) * (balancingLikeSeq A (n + 1) : ℝ) - (balancingLikeSeq A n : ℝ)) =
          (A : ℝ) * ((balancingRoot A - balancingConj A) * (balancingLikeSeq A (n + 1) : ℝ)) -
            (balancingRoot A - balancingConj A) * (balancingLikeSeq A n : ℝ) := by ring
    rw [hstep, ih1, ih0]
    have hγ := balancingRoot_sq_sub hA
    have hδ := balancingConj_sq_sub hA
    linear_combination -balancingRoot A ^ n * hγ + balancingConj A ^ n * hδ

/-- Cleared-denominator Binet identity $\sqrt{A^2 - 4}\, x_n(A) = \gamma(A)^n - \delta(A)^n$ for
$A \ge 2$ and $n \in \mathbb{N}$. -/
theorem sqrt_mul_cast_balancingLikeSeq {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    Real.sqrt ((A : ℝ) ^ 2 - 4) * (balancingLikeSeq A n : ℝ) =
      balancingRoot A ^ n - balancingConj A ^ n := by
  rw [← balancingRoot_sub_balancingConj hA, sub_mul_cast_balancingLikeSeq hA]

/-- Binet formula $x_n(A) = (\gamma(A)^n - \delta(A)^n) / \sqrt{A^2 - 4}$ for
`PaperLib.Int.balancingLikeSeq` when $A \ge 3$. -/
theorem binet_balancingLikeSeq {A : ℤ} (hA : 3 ≤ A) (n : ℕ) :
    (balancingLikeSeq A n : ℝ) =
      (balancingRoot A ^ n - balancingConj A ^ n) / Real.sqrt ((A : ℝ) ^ 2 - 4) := by
  rw [eq_div_iff (sqrt_sq_sub_four_pos hA).ne', mul_comm]
  exact sqrt_mul_cast_balancingLikeSeq (by omega) n

/-- Binet formula $y_n(A) = \gamma(A)^n + \delta(A)^n$ for `PaperLib.Int.balancingCompanionSeq` when
$A \ge 2$. -/
theorem binet_balancingCompanionSeq {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    (balancingCompanionSeq A n : ℝ) = balancingRoot A ^ n + balancingConj A ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [balancingCompanionSeq_zero]
    norm_num
  | one =>
    rw [balancingCompanionSeq_one, pow_one, pow_one, balancingRoot_add_balancingConj hA]
  | more n ih0 ih1 =>
    rw [balancingCompanionSeq_add_two]
    push_cast
    rw [ih1, ih0]
    have hγ := balancingRoot_sq_sub hA
    have hδ := balancingConj_sq_sub hA
    linear_combination -balancingRoot A ^ n * hγ - balancingConj A ^ n * hδ

private lemma balancingRoot_pow_sub_one_lt_aux {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
    balancingRoot A ^ (n - 1) < (balancingLikeSeq A n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show m + 2 - 1 = m + 1 by omega]
  have hdiff_pos : 0 < balancingRoot A - balancingConj A := by
    rw [balancingRoot_sub_balancingConj (by omega)]
    exact sqrt_sq_sub_four_pos hA
  refine _root_.lt_of_mul_lt_mul_left ?_ hdiff_pos.le
  rw [sub_mul_cast_balancingLikeSeq (by omega)]
  have hmul := balancingRoot_mul_balancingConj (by omega : 2 ≤ A)
  have hγ_ge : 1 ≤ balancingRoot A ^ m := one_le_pow₀ (one_lt_balancingRoot hA).le
  have hδ_lt : balancingConj A ^ (m + 2) < 1 :=
    pow_lt_one₀ (balancingConj_pos hA).le (balancingConj_lt_one hA) (by omega)
  have hid :
      (balancingRoot A ^ (m + 2) - balancingConj A ^ (m + 2)) -
          (balancingRoot A - balancingConj A) * balancingRoot A ^ (m + 1) =
        balancingRoot A ^ m - balancingConj A ^ (m + 2) := by
    linear_combination balancingRoot A ^ m * hmul
  linarith

/-- Exponential lower bound $\gamma(A)^{n-1} \le x_n(A)$ for $A \ge 3$ and $n \ge 1$. -/
theorem balancingRoot_pow_sub_one_le_balancingLikeSeq {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    balancingRoot A ^ (n - 1) ≤ (balancingLikeSeq A n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · exact (balancingRoot_pow_sub_one_lt_aux hA hlt).le

/-- Strict exponential lower bound $\gamma(A)^{n-1} < x_n(A)$ for $A \ge 3$ and $n \ge 2$. -/
theorem balancingRoot_pow_sub_one_lt_balancingLikeSeq {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
    balancingRoot A ^ (n - 1) < (balancingLikeSeq A n : ℝ) :=
  balancingRoot_pow_sub_one_lt_aux hA hn

/-- Strict exponential upper bound $x_n(A) < \gamma(A)^n$ for $A \ge 3$ and $n \ge 1$. -/
theorem balancingLikeSeq_lt_balancingRoot_pow {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    (balancingLikeSeq A n : ℝ) < balancingRoot A ^ n := by
  have hx_pos : (0 : ℝ) < (balancingLikeSeq A n : ℝ) := by
    exact_mod_cast balancingLikeSeq_pos (by omega) hn
  have hmul :
      (balancingLikeSeq A n : ℝ) <
        Real.sqrt ((A : ℝ) ^ 2 - 4) * (balancingLikeSeq A n : ℝ) :=
    lt_mul_of_one_lt_left hx_pos (one_lt_sqrt_sq_sub_four hA)
  rw [sqrt_mul_cast_balancingLikeSeq (by omega) n] at hmul
  have hδ_pos : 0 < balancingConj A ^ n := pow_pos (balancingConj_pos hA) n
  linarith

/-- Exponential upper bound $x_n(A) \le \gamma(A)^n$ for $A \ge 3$ and $n \ge 1$. -/
theorem balancingLikeSeq_le_balancingRoot_pow {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    (balancingLikeSeq A n : ℝ) ≤ balancingRoot A ^ n :=
  (balancingLikeSeq_lt_balancingRoot_pow hA hn).le

/-- Shifted integer-exponent lower bound $\gamma(A)^{n-2} \le x_n(A)$ in $\mathbb{R}$ for $A \ge 3$
and $n \ge 1$. -/
theorem balancingRoot_zpow_sub_two_le_balancingLikeSeq {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    balancingRoot A ^ ((n : ℤ) - 2) ≤ (balancingLikeSeq A n : ℝ) := by
  calc balancingRoot A ^ ((n : ℤ) - 2)
      ≤ balancingRoot A ^ (((n - 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (one_lt_balancingRoot hA).le (by omega)
    _ = balancingRoot A ^ (n - 1) := zpow_natCast _ _
    _ ≤ (balancingLikeSeq A n : ℝ) := balancingRoot_pow_sub_one_le_balancingLikeSeq hA hn

/-- Proper-multiple quotient lower bound $\gamma(A)^{(l-1) d} < x_{l d}(A) / x_d(A)$ for $A \ge 3$,
$d \ge 1$, and $l \ge 2$. -/
theorem balancingRoot_pow_lt_div_balancingLikeSeq {A : ℤ} (hA : 3 ≤ A) {d l : ℕ} (hd : 1 ≤ d)
    (hl : 2 ≤ l) :
    balancingRoot A ^ ((l - 1) * d) <
      (balancingLikeSeq A (l * d) : ℝ) / (balancingLikeSeq A d : ℝ) := by
  have hxd_pos : (0 : ℝ) < (balancingLikeSeq A d : ℝ) := by
    exact_mod_cast balancingLikeSeq_pos (by omega) hd
  rw [lt_div_iff₀ hxd_pos]
  have hs_pos : 0 < Real.sqrt ((A : ℝ) ^ 2 - 4) := sqrt_sq_sub_four_pos hA
  refine _root_.lt_of_mul_lt_mul_left ?_ hs_pos.le
  rw [← mul_left_comm, sqrt_mul_cast_balancingLikeSeq (by omega) d,
    sqrt_mul_cast_balancingLikeSeq (by omega) (l * d)]
  have hsplit : l * d = (l - 1) * d + d := by
    calc l * d = (l - 1 + 1) * d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
      _ = (l - 1) * d + d := by ring
  rw [hsplit, pow_add, pow_add]
  have hk_ne : (l - 1) * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hγk : 1 < balancingRoot A ^ ((l - 1) * d) :=
    one_lt_pow₀ (one_lt_balancingRoot hA) hk_ne
  have hδk : balancingConj A ^ ((l - 1) * d) < 1 :=
    pow_lt_one₀ (balancingConj_pos hA).le (balancingConj_lt_one hA) hk_ne
  have hδd : 0 < balancingConj A ^ d := pow_pos (balancingConj_pos hA) d
  have hpos :
      0 < balancingConj A ^ d *
        (balancingRoot A ^ ((l - 1) * d) - balancingConj A ^ ((l - 1) * d)) :=
    mul_pos hδd (by linarith)
  linarith

/-! ### Non-square discriminant and irrationality of root powers -/

/-- For every integer $A \ge 3$, $A^2 - 4$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_sq_sub_four {A : ℤ} (hA : 3 ≤ A) : ¬ IsSquare (A ^ 2 - 4) := by
  rintro ⟨m, hm⟩
  have hsq : |m| ^ 2 = A ^ 2 - 4 := by
    rw [sq_abs, sq, ← hm]
  rcases le_or_gt |m| (A - 1) with hle | hgt
  · have _ : 0 ≤ |m| := abs_nonneg m
    nlinarith
  · nlinarith [show A ≤ |m| by omega]

/-- For every integer $A \ge 3$, $\sqrt{A^2 - 4}$ is irrational. -/
theorem irrational_sqrt_sq_sub_four {A : ℤ} (hA : 3 ≤ A) :
    Irrational (Real.sqrt ((A : ℝ) ^ 2 - 4)) := by
  have hcast : ((A : ℝ) ^ 2 - 4) = ((A ^ 2 - 4 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, irrational_sqrt_intCast_iff_of_nonneg (by nlinarith)]
  exact not_isSquare_sq_sub_four hA

/-- For every integer $A \ge 3$ and every $d \ge 1$, $\gamma(A)^d$ is irrational. -/
theorem irrational_balancingRoot_pow {A : ℤ} (hA : 3 ≤ A) {d : ℕ} (hd : 1 ≤ d) :
    Irrational (balancingRoot A ^ d) := by
  have hxd_ne : balancingLikeSeq A d ≠ 0 := (balancingLikeSeq_pos (by omega) hd).ne'
  have hsub := sqrt_mul_cast_balancingLikeSeq (by omega : 2 ≤ A) d
  have hadd := binet_balancingCompanionSeq (by omega : 2 ≤ A) d
  have heq :
      balancingRoot A ^ d =
        ((balancingCompanionSeq A d : ℝ) +
          (balancingLikeSeq A d : ℝ) * Real.sqrt ((A : ℝ) ^ 2 - 4)) / (2 : ℕ) := by
    push_cast
    linarith
  rw [heq]
  exact (((irrational_sqrt_sq_sub_four hA).intCast_mul hxd_ne).intCast_add
    (balancingCompanionSeq A d)).div_natCast (by norm_num)

/-- For $A \ge 3$, $d \ge 1$, and $c_1, c_2 \in \mathbb{Z}$ with $c_1 \ne 0$,
$c_1 \gamma(A)^d + c_2 \ne 0$. -/
theorem mul_balancingRoot_pow_add_ne_zero {A : ℤ} (hA : 3 ≤ A) {d : ℕ} (hd : 1 ≤ d) {c₁ c₂ : ℤ}
    (hc₁ : c₁ ≠ 0) :
    (c₁ : ℝ) * balancingRoot A ^ d + (c₂ : ℝ) ≠ 0 :=
  (((irrational_balancingRoot_pow hA hd).intCast_mul hc₁).add_intCast c₂).ne_zero

/-! ### Conjugate symmetry, Galois norm, and lower bounds on root-power sums -/

private lemma aeval_eq_sum_support (x : ℝ) (P : Polynomial ℤ) :
    Polynomial.aeval x P = ∑ i ∈ P.support, (P.coeff i : ℝ) * x ^ i := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [eq_intCast]

/-- Galois-conjugate trace
$P(\gamma(A)) + P(\delta(A)) = \sum_{i \in P.\mathrm{support}} p_i y_i(A)$ for any
$P \in \mathbb{Z}[X]$ and $A \ge 2$. -/
theorem aeval_balancingRoot_add_aeval_balancingConj {A : ℤ} (hA : 2 ≤ A) (P : Polynomial ℤ) :
    Polynomial.aeval (balancingRoot A) P + Polynomial.aeval (balancingConj A) P =
      ((∑ i ∈ P.support, P.coeff i * balancingCompanionSeq A i : ℤ) : ℝ) := by
  rw [aeval_eq_sum_support, aeval_eq_sum_support, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [binet_balancingCompanionSeq hA i, mul_add]

/-- Galois-conjugate difference
$P(\gamma(A)) - P(\delta(A)) = (\sum_{i \in P.\mathrm{support}} p_i x_i(A)) \sqrt{A^2 - 4}$ for any
$P \in \mathbb{Z}[X]$ and $A \ge 2$. -/
theorem aeval_balancingRoot_sub_aeval_balancingConj {A : ℤ} (hA : 2 ≤ A) (P : Polynomial ℤ) :
    Polynomial.aeval (balancingRoot A) P - Polynomial.aeval (balancingConj A) P =
      ((∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i : ℤ) : ℝ) *
        Real.sqrt ((A : ℝ) ^ 2 - 4) := by
  rw [aeval_eq_sum_support, aeval_eq_sum_support, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← sqrt_mul_cast_balancingLikeSeq hA i]
  ring

/-- Conjugate vanishing symmetry: for $A \ge 3$ and $P \in \mathbb{Z}[X]$, $P(\gamma(A)) = 0$ if
and only if $P(\delta(A)) = 0$. -/
theorem aeval_balancingRoot_eq_zero_iff {A : ℤ} (hA : 3 ≤ A) (P : Polynomial ℤ) :
    Polynomial.aeval (balancingRoot A) P = 0 ↔ Polynomial.aeval (balancingConj A) P = 0 := by
  set U : ℤ := ∑ i ∈ P.support, P.coeff i * balancingCompanionSeq A i
  set V : ℤ := ∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i
  have hadd :
      Polynomial.aeval (balancingRoot A) P + Polynomial.aeval (balancingConj A) P = (U : ℝ) :=
    aeval_balancingRoot_add_aeval_balancingConj (by omega) P
  have hsub :
      Polynomial.aeval (balancingRoot A) P - Polynomial.aeval (balancingConj A) P =
        (V : ℝ) * Real.sqrt ((A : ℝ) ^ 2 - 4) :=
    aeval_balancingRoot_sub_aeval_balancingConj (by omega) P
  constructor <;> intro h0
  · have hUV : (V : ℝ) * Real.sqrt ((A : ℝ) ^ 2 - 4) + (U : ℝ) = 0 := by linarith
    have hV0 : V = 0 := by
      by_contra hV
      exact (((irrational_sqrt_sq_sub_four hA).intCast_mul hV).add_intCast U).ne_zero
        (by simpa only [mul_comm (V : ℝ)] using hUV)
    have hU0 : (U : ℝ) = 0 := by
      rw [hV0, Int.cast_zero, zero_mul, zero_add] at hUV
      exact hUV
    linarith
  · have hUV : (U : ℝ) - (V : ℝ) * Real.sqrt ((A : ℝ) ^ 2 - 4) = 0 := by linarith
    have hV0 : V = 0 := by
      by_contra hV
      exact (((irrational_sqrt_sq_sub_four hA).intCast_mul hV).intCast_sub U).ne_zero hUV
    have hU0 : (U : ℝ) = 0 := by
      rw [hV0, Int.cast_zero, zero_mul, sub_zero] at hUV
      exact hUV
    linarith

/-- Galois norm integrality for $A \ge 2$ and $P \in \mathbb{Z}[X]$: setting
$V = \sum_i p_i x_i(A)$ and $W = \sum_i p_i x_{i+1}(A)$, one has
$P(\gamma(A)) P(\delta(A)) = W^2 - A W V + V^2 \in \mathbb{Z}$. -/
theorem aeval_balancingRoot_mul_aeval_balancingConj_eq_int {A : ℤ} (hA : 2 ≤ A)
    (P : Polynomial ℤ) :
    Polynomial.aeval (balancingRoot A) P * Polynomial.aeval (balancingConj A) P =
      (((∑ i ∈ P.support, P.coeff i * balancingLikeSeq A (i + 1)) ^ 2 -
          A * (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A (i + 1)) *
            (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i) +
          (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i) ^ 2 : ℤ) : ℝ) := by
  set U : ℤ := ∑ i ∈ P.support, P.coeff i * balancingCompanionSeq A i
  set V : ℤ := ∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i
  set W : ℤ := ∑ i ∈ P.support, P.coeff i * balancingLikeSeq A (i + 1)
  have hU : U = 2 * W - A * V := by
    have hsum :
        U = ∑ i ∈ P.support,
          (2 * (P.coeff i * balancingLikeSeq A (i + 1)) -
            A * (P.coeff i * balancingLikeSeq A i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [balancingCompanionSeq_eq_two_mul_sub A i]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hadd :
      Polynomial.aeval (balancingRoot A) P + Polynomial.aeval (balancingConj A) P = (U : ℝ) :=
    aeval_balancingRoot_add_aeval_balancingConj hA P
  have hsub :
      Polynomial.aeval (balancingRoot A) P - Polynomial.aeval (balancingConj A) P =
        (V : ℝ) * Real.sqrt ((A : ℝ) ^ 2 - 4) :=
    aeval_balancingRoot_sub_aeval_balancingConj hA P
  have hsq : Real.sqrt ((A : ℝ) ^ 2 - 4) ^ 2 = (A : ℝ) ^ 2 - 4 :=
    Real.sq_sqrt (sq_sub_four_nonneg hA)
  have hU_real : (U : ℝ) = 2 * (W : ℝ) - (A : ℝ) * (V : ℝ) := by
    rw [hU]
    push_cast
    ring
  push_cast
  linear_combination
    ((Polynomial.aeval (balancingRoot A) P + Polynomial.aeval (balancingConj A) P +
        (U : ℝ)) * hadd -
      (Polynomial.aeval (balancingRoot A) P - Polynomial.aeval (balancingConj A) P +
        (V : ℝ) * Real.sqrt ((A : ℝ) ^ 2 - 4)) * hsub +
      ((U : ℝ) + 2 * (W : ℝ) - (A : ℝ) * (V : ℝ)) * hU_real -
      (V : ℝ) ^ 2 * hsq) / 4

/-- Nonvanishing Galois-norm lower bound: for $A \ge 3$ and $P \in \mathbb{Z}[X]$, if
$P(\gamma(A)) \ne 0$ then $1 \le |P(\gamma(A))| \cdot |P(\delta(A))|$. -/
theorem one_le_abs_aeval_balancingRoot_mul {A : ℤ} (hA : 3 ≤ A) {P : Polynomial ℤ}
    (hP : Polynomial.aeval (balancingRoot A) P ≠ 0) :
    1 ≤ |Polynomial.aeval (balancingRoot A) P| * |Polynomial.aeval (balancingConj A) P| := by
  have hP_conj : Polynomial.aeval (balancingConj A) P ≠ 0 :=
    (aeval_balancingRoot_eq_zero_iff hA P).not.mp hP
  have hmul_ne :
      Polynomial.aeval (balancingRoot A) P * Polynomial.aeval (balancingConj A) P ≠ 0 :=
    mul_ne_zero hP hP_conj
  set N : ℤ :=
    (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A (i + 1)) ^ 2 -
      A * (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A (i + 1)) *
        (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i) +
      (∑ i ∈ P.support, P.coeff i * balancingLikeSeq A i) ^ 2
  have hN_eq :
      Polynomial.aeval (balancingRoot A) P * Polynomial.aeval (balancingConj A) P = (N : ℝ) :=
    aeval_balancingRoot_mul_aeval_balancingConj_eq_int (by omega) P
  have hN_ne : N ≠ 0 := by
    intro hN0
    apply hmul_ne
    rw [hN_eq, hN0, Int.cast_zero]
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hN_ne
  rwa [← hN_eq, abs_mul] at h1

private noncomputable def sparseIntPoly {k : ℕ} (c : Fin k → ℤ) (e : Fin k → ℕ) : Polynomial ℤ :=
  ∑ r : Fin k, Polynomial.C (c r) * Polynomial.X ^ e r

private lemma aeval_sparseIntPoly (x : ℝ) {k : ℕ} (c : Fin k → ℤ) (e : Fin k → ℕ) :
    Polynomial.aeval x (sparseIntPoly c e) = ∑ r : Fin k, (c r : ℝ) * x ^ e r := by
  simp only [sparseIntPoly, map_sum, map_mul, eq_intCast, map_intCast, map_pow,
    Polynomial.aeval_X]

/-- Conjugate vanishing symmetry for sparse integer linear combinations of powers of
`PaperLib.Int.balancingRoot` and `PaperLib.Int.balancingConj` when $A \ge 3$. -/
theorem sum_balancingRoot_pow_eq_zero_iff {A : ℤ} (hA : 3 ≤ A) {k : ℕ} (c : Fin k → ℤ)
    (e : Fin k → ℕ) :
    ∑ r : Fin k, (c r : ℝ) * balancingRoot A ^ e r = 0 ↔
      ∑ r : Fin k, (c r : ℝ) * balancingConj A ^ e r = 0 := by
  rw [← aeval_sparseIntPoly, ← aeval_sparseIntPoly]
  exact aeval_balancingRoot_eq_zero_iff hA (sparseIntPoly c e)

/-- Triangle-inequality upper bound $|\sum_{r=1}^k c_r \delta(A)^{e_r}| \le k Y$ when $A \ge 3$
and $|c_r| \le Y$ for all $r$. -/
theorem abs_sum_balancingConj_pow_le {A : ℤ} (hA : 3 ≤ A) {k : ℕ} {c : Fin k → ℤ} {Y : ℝ}
    (hY : 0 ≤ Y) (hc : ∀ r, |(c r : ℝ)| ≤ Y) (e : Fin k → ℕ) :
    |∑ r : Fin k, (c r : ℝ) * balancingConj A ^ e r| ≤ (k : ℝ) * Y := by
  calc |∑ r : Fin k, (c r : ℝ) * balancingConj A ^ e r|
      ≤ ∑ r : Fin k, |(c r : ℝ) * balancingConj A ^ e r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ Finset.univ.card • Y := by
        refine Finset.sum_le_card_nsmul Finset.univ _ Y fun r _ ↦ ?_
        rw [abs_mul, abs_of_pos (pow_pos (balancingConj_pos hA) (e r))]
        simpa only [mul_one] using
          mul_le_mul (hc r) (pow_le_one₀ (balancingConj_pos hA).le (balancingConj_lt_one hA).le)
            (pow_nonneg (balancingConj_pos hA).le (e r)) hY
    _ = (k : ℝ) * Y := by simp

/-- Nonvanishing lower bound $1 / (k Y) \le |\sum_{r=1}^k c_r \gamma(A)^{e_r}|$ for sparse integer
linear combinations of powers of `PaperLib.Int.balancingRoot` when $A \ge 3$, $k \ge 1$, and
$Y > 0$. -/
theorem inv_mul_le_abs_sum_balancingRoot_pow {A : ℤ} (hA : 3 ≤ A) {k : ℕ} (hk : 1 ≤ k)
    {c : Fin k → ℤ} {Y : ℝ} (hY : 0 < Y) (hc : ∀ r, |(c r : ℝ)| ≤ Y) {e : Fin k → ℕ}
    (hne : ∑ r : Fin k, (c r : ℝ) * balancingRoot A ^ e r ≠ 0) :
    1 / ((k : ℝ) * Y) ≤ |∑ r : Fin k, (c r : ℝ) * balancingRoot A ^ e r| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkY_pos : 0 < (k : ℝ) * Y := mul_pos hk_pos hY
  rw [div_le_iff₀ hkY_pos]
  have hP_ne : Polynomial.aeval (balancingRoot A) (sparseIntPoly c e) ≠ 0 := by
    rwa [aeval_sparseIntPoly]
  have hnorm := one_le_abs_aeval_balancingRoot_mul hA hP_ne
  rw [aeval_sparseIntPoly, aeval_sparseIntPoly] at hnorm
  have hconj := abs_sum_balancingConj_pow_le hA hY.le hc e
  calc (1 : ℝ)
      ≤ |∑ r : Fin k, (c r : ℝ) * balancingRoot A ^ e r| *
          |∑ r : Fin k, (c r : ℝ) * balancingConj A ^ e r| := hnorm
    _ ≤ |∑ r : Fin k, (c r : ℝ) * balancingRoot A ^ e r| * ((k : ℝ) * Y) :=
        mul_le_mul_of_nonneg_left hconj (abs_nonneg _)

/-- Two-term linear-form lower bound $1 / (2 Y) \le |c_1 \gamma(A)^d + c_2|$ for $A \ge 3$,
$d \ge 1$, $c_1 \ne 0$, and $\max(|c_1|, |c_2|) \le Y$. -/
theorem inv_two_mul_le_abs_mul_balancingRoot_pow_add {A : ℤ} (hA : 3 ≤ A) {d : ℕ} (hd : 1 ≤ d)
    {c₁ c₂ : ℤ} (hc₁ : c₁ ≠ 0) {Y : ℝ} (hY : 0 < Y) (hc₁Y : |(c₁ : ℝ)| ≤ Y)
    (hc₂Y : |(c₂ : ℝ)| ≤ Y) :
    1 / (2 * Y) ≤ |(c₁ : ℝ) * balancingRoot A ^ d + (c₂ : ℝ)| := by
  let c : Fin 2 → ℤ := fun i ↦ if i = 0 then c₁ else c₂
  let e : Fin 2 → ℕ := fun i ↦ if i = 0 then d else 0
  have hsum :
      ∑ r : Fin 2, (c r : ℝ) * balancingRoot A ^ e r =
        (c₁ : ℝ) * balancingRoot A ^ d + (c₂ : ℝ) := by
    rw [Fin.sum_univ_two]
    simp [c, e]
  have hc_bound : ∀ r : Fin 2, |(c r : ℝ)| ≤ Y := by
    intro r
    by_cases hr : r = 0
    · simpa [c, hr] using hc₁Y
    · simpa [c, hr] using hc₂Y
  have hne : ∑ r : Fin 2, (c r : ℝ) * balancingRoot A ^ e r ≠ 0 := by
    rw [hsum]
    exact mul_balancingRoot_pow_add_ne_zero hA hd hc₁
  have hbound :=
    inv_mul_le_abs_sum_balancingRoot_pow hA (by omega : 1 ≤ 2) hY hc_bound hne
  simpa only [Nat.cast_ofNat, hsum] using hbound

/-- Effective Liouville rational-approximation lower bound
$1 / (2 q \max(|p|, q)) \le |\gamma(A)^d - p / q|$ for $A \ge 3$, $d \ge 1$, $p \in \mathbb{Z}$,
and $q \ge 1$. -/
theorem inv_two_mul_max_le_abs_balancingRoot_pow_sub_div {A : ℤ} (hA : 3 ≤ A) {d : ℕ} (hd : 1 ≤ d)
    (p : ℤ) {q : ℤ} (hq : 1 ≤ q) :
    1 / (2 * (q : ℝ) * max |(p : ℝ)| (q : ℝ)) ≤ |balancingRoot A ^ d - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hY_pos : 0 < max |(p : ℝ)| (q : ℝ) := lt_of_lt_of_le hq_pos (le_max_right _ _)
  have hqY : |(q : ℝ)| ≤ max |(p : ℝ)| (q : ℝ) := by
    rw [abs_of_pos hq_pos]
    exact le_max_right _ _
  have hpY : |((-p : ℤ) : ℝ)| ≤ max |(p : ℝ)| (q : ℝ) := by
    rw [Int.cast_neg, abs_neg]
    exact le_max_left _ _
  have hlin :=
    inv_two_mul_le_abs_mul_balancingRoot_pow_add hA hd (by omega : q ≠ 0) hY_pos hqY hpY
  have hfactor :
      |(q : ℝ) * balancingRoot A ^ d + ((-p : ℤ) : ℝ)| =
        (q : ℝ) * |balancingRoot A ^ d - (p : ℝ) / (q : ℝ)| := by
    calc |(q : ℝ) * balancingRoot A ^ d + ((-p : ℤ) : ℝ)|
        = |(q : ℝ) * (balancingRoot A ^ d - (p : ℝ) / (q : ℝ))| := by
            congr 1
            rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', Int.cast_neg]
            ring
      _ = (q : ℝ) * |balancingRoot A ^ d - (p : ℝ) / (q : ℝ)| := by
            rw [abs_mul, abs_of_pos hq_pos]
  rw [hfactor] at hlin
  rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hq_pos) hY_pos)]
  have hlin' := (div_le_iff₀ (mul_pos (by norm_num) hY_pos)).mp hlin
  linarith

end PaperLib.Int
