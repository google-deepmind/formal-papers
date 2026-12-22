module

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Norm-Minus-One Real Lucas Sequences, Binet Bounds, and Quadratic Norm Estimates

This module develops the real characteristic roots
$\alpha_r = \frac{r + \sqrt{r^2 + 4}}{2}$ and $\beta_r = \frac{r - \sqrt{r^2 + 4}}{2}$ of
$X^2 - r X - 1 \in \mathbb{Z}[X]$ and the associated norm-minus-one integer Lucas sequence
$U_n(r) = L_n(r, -1)$ (`lucasSeqInt r (-1) n`) under standard Lean axioms:

1. **Characteristic roots and enclosures**: algebraic identities $\alpha_r + \beta_r = r$,
   $\alpha_r - \beta_r = \sqrt{r^2 + 4}$, $\alpha_r \beta_r = -1$, $\beta_r = -\alpha_r^{-1}$,
   $\alpha_r^2 = r \alpha_r + 1$, $\beta_r^2 = r \beta_r + 1$, strict monotonicity of
   $r \mapsto \alpha_r$, golden-ratio specialization at $r = 1$, and root enclosures
   $\varphi \le \alpha_r$, $r < \alpha_r < r + 1$, and $|\beta_r| = \alpha_r^{-1} < 1$ for
   $r \ge 1$.
2. **Fibonacci bridges, positivity, and monotonicity**: specialization $U_n(1) = F_n$, evaluation
   $F_n(r) = U_n(r)$ of `Polynomial.fibonacciPoly`, nonnegativity, positivity, monotonicity, and
   strict monotonicity on $\{n \ge 1\}$ ($r \ge 2$) and $\{n \ge 2\}$ ($r \ge 1$).
3. **Real Binet formula and exponential growth**: division-free and fractional real Binet formulas,
   uniform power-difference bound $|\alpha_r^k - \beta_r^k| < 2 \alpha_r^s$, and exponential
   sandwich $\alpha_r^{n - 2} \le U_n(r) \le \alpha_r^{n - 1}$ for $r \ge 1$ and $n \ge 1$.
4. **Addition law, coprimality, and strong divisibility**: convolution identity
   $U_{m + k + 1}(r) = U_{k + 1}(r) U_{m + 1}(r) + U_k(r) U_m(r)$, consecutive coprimality, index
   divisibility, and strong divisibility $\gcd(U_n(r), U_m(r)) = |U_{\gcd(n, m)}(r)|$.
5. **Power linearization, irrationality, minimal polynomial, and quadratic norm bound**:
   $\alpha_r^n = U_n(r) \alpha_r + U_{n - 1}(r)$, irrationality of $\alpha_r$ and $\beta_r$ for
   $r \ge 1$, minimal-polynomial divisibility $X^2 - r X - 1 \mid P \iff P(\alpha_r) = 0 \iff
   P(\beta_r) = 0$ in $\mathbb{Z}[X]$, integrality of $P(\alpha_r) P(\beta_r)$, and the Galois norm
   lower bound $|P(\alpha_r)| \cdot |P(\beta_r)| \ge 1$ when $r \ge 1$ and $P(\alpha_r) \ne 0$.

## Main declarations

* `lucasCharRootPos`, `lucasCharRootNeg`, `lucasCharRootPos_one`, `lucasCharRootNeg_one`.
* `lucasCharRootPos_add_neg`, `lucasCharRootPos_sub_neg`, `lucasCharRootPos_mul_neg`,
  `lucasCharRootNeg_eq_neg_inv`, `lucasCharRootNeg_pow_eq_neg_inv_pow`, `lucasCharRootPos_sq`,
  `lucasCharRootNeg_sq`.
* `lucasCharRootPos_mono`, `goldenRatio_le_lucasCharRootPos`, `one_lt_lucasCharRootPos`,
  `lt_lucasCharRootPos`, `lucasCharRootPos_lt_add_one`, `neg_one_lt_lucasCharRootNeg`,
  `lucasCharRootNeg_lt_zero`, `abs_lucasCharRootNeg`, `abs_lucasCharRootNeg_lt_one`.
* `lucasSeqInt_one_neg_one`, `eval_fibonacciPoly_eq_lucasSeqInt`, `lucasSeqInt_neg_one_nonneg`,
  `lucasSeqInt_neg_one_pos`, `lucasSeqInt_neg_one_mono`, `lucasSeqInt_neg_one_strictMonoOn_one`,
  `lucasSeqInt_neg_one_strictMonoOn_two`.
* `sub_mul_cast_lucasSeqInt_neg_one_real`, `cast_lucasSeqInt_neg_one_real`,
  `abs_pow_sub_pow_lucasCharRoot_lt_two_mul`, `lucasCharRootPos_zpow_sub_two_le`,
  `le_lucasCharRootPos_pow_sub_one`.
* `lucasSeqInt_neg_one_add`, `isCoprime_lucasSeqInt_neg_one_succ`,
  `lucasSeqInt_neg_one_dvd_of_dvd`, `gcd_lucasSeqInt_neg_one`, `natCast_gcd_lucasSeqInt_neg_one`.
* `lucasCharRootPos_pow_eq`, `lucasCharRootNeg_pow_eq`, `irrational_lucasCharRootPos`,
  `irrational_lucasCharRootNeg`, `lucasCharPoly_dvd_iff_aeval_lucasCharRootPos_eq_zero`,
  `aeval_lucasCharRootNeg_eq_zero_iff`, `exists_int_eq_aeval_mul_aeval_lucasCharRoot`,
  `one_le_abs_aeval_mul_abs_aeval_lucasCharRoot`.

## References

* Mahadi Ddamulira, Florian Luca, Robert Tichy, *On the Shorey-Tijdeman Diophantine equation
  involving terms of Lucas sequences*, arXiv:2105.01569 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Polynomial

namespace LehmerSequence

section CharRoots

/-- The positive real characteristic root $\alpha_r = \frac{r + \sqrt{r^2 + 4}}{2}$ of
$X^2 - r X - 1 = 0$ for an integer parameter $r \in \mathbb{Z}$. -/
noncomputable def lucasCharRootPos (r : ℤ) : ℝ :=
  ((r : ℝ) + Real.sqrt ((r : ℝ) ^ 2 + 4)) / 2

/-- Definitional unfolding of `lucasCharRootPos`. -/
lemma lucasCharRootPos_def (r : ℤ) :
    lucasCharRootPos r = ((r : ℝ) + Real.sqrt ((r : ℝ) ^ 2 + 4)) / 2 := rfl

/-- The negative real characteristic root $\beta_r = \frac{r - \sqrt{r^2 + 4}}{2}$ of
$X^2 - r X - 1 = 0$ for an integer parameter $r \in \mathbb{Z}$. -/
noncomputable def lucasCharRootNeg (r : ℤ) : ℝ :=
  ((r : ℝ) - Real.sqrt ((r : ℝ) ^ 2 + 4)) / 2

/-- Definitional unfolding of `lucasCharRootNeg`. -/
lemma lucasCharRootNeg_def (r : ℤ) :
    lucasCharRootNeg r = ((r : ℝ) - Real.sqrt ((r : ℝ) ^ 2 + 4)) / 2 := rfl

@[simp, grind =]
theorem lucasCharRootPos_one : lucasCharRootPos 1 = Real.goldenRatio := by
  rw [lucasCharRootPos_def, Real.goldenRatio]; norm_num

@[simp, grind =]
theorem lucasCharRootNeg_one : lucasCharRootNeg 1 = Real.goldenConj := by
  rw [lucasCharRootNeg_def, Real.goldenConj]; norm_num

/-- Positivity $\alpha_r > 0$ for every integer $r \in \mathbb{Z}$. -/
theorem lucasCharRootPos_pos (r : ℤ) : 0 < lucasCharRootPos r := by
  have habs : |(r : ℝ)| < Real.sqrt ((r : ℝ) ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [lucasCharRootPos_def]
  linarith [neg_abs_le (r : ℝ)]

/-- Non-vanishing $\alpha_r \ne 0$ for every integer $r \in \mathbb{Z}$. -/
theorem lucasCharRootPos_ne_zero (r : ℤ) : lucasCharRootPos r ≠ 0 :=
  (lucasCharRootPos_pos r).ne'

/-- Vieta sum relation $\alpha_r + \beta_r = r$. -/
theorem lucasCharRootPos_add_neg (r : ℤ) : lucasCharRootPos r + lucasCharRootNeg r = (r : ℝ) := by
  rw [lucasCharRootPos_def, lucasCharRootNeg_def]; ring

/-- Root difference $\alpha_r - \beta_r = \sqrt{r^2 + 4}$. -/
theorem lucasCharRootPos_sub_neg (r : ℤ) :
    lucasCharRootPos r - lucasCharRootNeg r = Real.sqrt ((r : ℝ) ^ 2 + 4) := by
  rw [lucasCharRootPos_def, lucasCharRootNeg_def]; ring

/-- Vieta product relation $\alpha_r \beta_r = -1$. -/
theorem lucasCharRootPos_mul_neg (r : ℤ) : lucasCharRootPos r * lucasCharRootNeg r = -1 := by
  rw [lucasCharRootPos_def, lucasCharRootNeg_def]
  have hsq : Real.sqrt ((r : ℝ) ^ 2 + 4) ^ 2 = (r : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- Conjugate reciprocal identity $\beta_r = -\alpha_r^{-1}$. -/
theorem lucasCharRootNeg_eq_neg_inv (r : ℤ) : lucasCharRootNeg r = -(lucasCharRootPos r)⁻¹ := by
  apply mul_left_cancel₀ (lucasCharRootPos_ne_zero r)
  rw [lucasCharRootPos_mul_neg, mul_neg, mul_inv_cancel₀ (lucasCharRootPos_ne_zero r)]

/-- Conjugate power identity $\beta_r^n = ((-\alpha_r)^{-1})^n$. -/
theorem lucasCharRootNeg_pow_eq_neg_inv_pow (r : ℤ) (n : ℕ) :
    lucasCharRootNeg r ^ n = (-(lucasCharRootPos r))⁻¹ ^ n := by
  rw [lucasCharRootNeg_eq_neg_inv, inv_neg]

/-- Characteristic quadratic relation $\alpha_r^2 = r \alpha_r + 1$. -/
theorem lucasCharRootPos_sq (r : ℤ) :
    lucasCharRootPos r ^ 2 = (r : ℝ) * lucasCharRootPos r + 1 := by
  linear_combination lucasCharRootPos r * lucasCharRootPos_add_neg r - lucasCharRootPos_mul_neg r

/-- Characteristic quadratic relation $\beta_r^2 = r \beta_r + 1$. -/
theorem lucasCharRootNeg_sq (r : ℤ) :
    lucasCharRootNeg r ^ 2 = (r : ℝ) * lucasCharRootNeg r + 1 := by
  linear_combination lucasCharRootNeg r * lucasCharRootPos_add_neg r - lucasCharRootPos_mul_neg r

/-- Negativity $\beta_r < 0$ for every integer $r \in \mathbb{Z}$. -/
theorem lucasCharRootNeg_lt_zero (r : ℤ) : lucasCharRootNeg r < 0 := by
  rw [lucasCharRootNeg_eq_neg_inv]
  exact neg_lt_zero.mpr (inv_pos.mpr (lucasCharRootPos_pos r))

/-- Modulus of the negative root $|\beta_r| = \alpha_r^{-1}$. -/
theorem abs_lucasCharRootNeg (r : ℤ) : |lucasCharRootNeg r| = (lucasCharRootPos r)⁻¹ := by
  rw [lucasCharRootNeg_eq_neg_inv, abs_neg, abs_of_pos (inv_pos.mpr (lucasCharRootPos_pos r))]

/-- Strict lower bound $r < \alpha_r$ for every integer $r \in \mathbb{Z}$. -/
theorem lt_lucasCharRootPos (r : ℤ) : (r : ℝ) < lucasCharRootPos r := by
  linarith [lucasCharRootPos_add_neg r, lucasCharRootNeg_lt_zero r]

/-- Strict monotonicity of $r \mapsto \alpha_r$ on $\mathbb{Z}$. -/
theorem lucasCharRootPos_strictMono : StrictMono lucasCharRootPos := by
  intro r₁ r₂ hr
  by_contra! hle
  have hinv : (lucasCharRootPos r₁)⁻¹ ≤ (lucasCharRootPos r₂)⁻¹ :=
    inv_anti₀ (lucasCharRootPos_pos r₂) hle
  have h1 := lucasCharRootPos_add_neg r₁
  have h2 := lucasCharRootPos_add_neg r₂
  rw [lucasCharRootNeg_eq_neg_inv] at h1 h2
  have hr' : (r₁ : ℝ) < (r₂ : ℝ) := Int.cast_lt.mpr hr
  linarith

/-- Monotonicity of $r \mapsto \alpha_r$ on $\mathbb{Z}$. -/
theorem lucasCharRootPos_mono : Monotone lucasCharRootPos :=
  lucasCharRootPos_strictMono.monotone

/-- Golden-ratio lower bound $\varphi \le \alpha_r$ for every $r \ge 1$. -/
theorem goldenRatio_le_lucasCharRootPos {r : ℤ} (hr : 1 ≤ r) :
    Real.goldenRatio ≤ lucasCharRootPos r := by
  rw [← lucasCharRootPos_one]
  exact lucasCharRootPos_mono hr

/-- Strict dominance $1 < \alpha_r$ for every $r \ge 1$. -/
theorem one_lt_lucasCharRootPos {r : ℤ} (hr : 1 ≤ r) : 1 < lucasCharRootPos r :=
  Real.one_lt_goldenRatio.trans_le (goldenRatio_le_lucasCharRootPos hr)

/-- Upper enclosure $\alpha_r < r + 1$ for every $r \ge 1$. -/
theorem lucasCharRootPos_lt_add_one {r : ℤ} (hr : 1 ≤ r) : lucasCharRootPos r < (r : ℝ) + 1 := by
  have hinv : (lucasCharRootPos r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_lucasCharRootPos hr)
  have hsum := lucasCharRootPos_add_neg r
  rw [lucasCharRootNeg_eq_neg_inv] at hsum
  linarith

/-- Lower enclosure $-1 < \beta_r$ for every $r \ge 1$. -/
theorem neg_one_lt_lucasCharRootNeg {r : ℤ} (hr : 1 ≤ r) : -1 < lucasCharRootNeg r := by
  rw [lucasCharRootNeg_eq_neg_inv, neg_lt_neg_iff]
  exact inv_lt_one_of_one_lt₀ (one_lt_lucasCharRootPos hr)

/-- Contraction bound $|\beta_r| < 1$ for every $r \ge 1$. -/
theorem abs_lucasCharRootNeg_lt_one {r : ℤ} (hr : 1 ≤ r) : |lucasCharRootNeg r| < 1 := by
  rw [abs_lucasCharRootNeg]
  exact inv_lt_one_of_one_lt₀ (one_lt_lucasCharRootPos hr)

end CharRoots

section BridgesAndPositivity

/-- Additive recurrence $U_{n + 2}(r) = r U_{n + 1}(r) + U_n(r)$ for `lucasSeqInt r (-1)`. -/
theorem lucasSeqInt_neg_one_add_two (r : ℤ) (n : ℕ) :
    lucasSeqInt r (-1) (n + 2) = r * lucasSeqInt r (-1) (n + 1) + lucasSeqInt r (-1) n := by
  rw [lucasSeqInt_add_two]; ring

@[grind =]
theorem lucasSeqInt_one_neg_one (n : ℕ) : lucasSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeqInt_neg_one_add_two, ih1, ih0, Nat.fib_add_two]; push_cast; ring

/-- Evaluating the $n$-th Fibonacci polynomial over $\mathbb{Z}$ at $r$ gives $U_n(r)$. -/
theorem eval_fibonacciPoly_eq_lucasSeqInt (r : ℤ) (n : ℕ) :
    (Polynomial.fibonacciPoly ℤ n).eval r = lucasSeqInt r (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [Polynomial.fibonacciPoly_add_two, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, ih1, ih0, lucasSeqInt_neg_one_add_two]

/-- Nonnegativity $0 \le U_n(r)$ for all $r \ge 1$ and $n \ge 0$. -/
theorem lucasSeqInt_neg_one_nonneg {r : ℤ} (hr : 1 ≤ r) (n : ℕ) : 0 ≤ lucasSeqInt r (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeqInt_neg_one_add_two]
    exact add_nonneg (mul_nonneg (by omega) ih1) ih0

/-- Positivity $0 < U_n(r)$ for all $r \ge 1$ and $n \ge 1$. -/
theorem lucasSeqInt_neg_one_pos {r : ℤ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    0 < lucasSeqInt r (-1) n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp
    · rw [lucasSeqInt_neg_one_add_two]
      have hpos := ih (by omega)
      have hnn := lucasSeqInt_neg_one_nonneg hr k
      nlinarith

/-- Nondecreasing monotonicity of $n \mapsto U_n(r)$ on $\mathbb{N}$ for $r \ge 1$. -/
theorem lucasSeqInt_neg_one_mono {r : ℤ} (hr : 1 ≤ r) : Monotone (lucasSeqInt r (-1)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | k
  · simp
  · rw [lucasSeqInt_neg_one_add_two]
    have h1 := lucasSeqInt_neg_one_pos hr (n := k + 1) (by omega)
    have h0 := lucasSeqInt_neg_one_nonneg hr k
    nlinarith

/-- Strict monotonicity of $n \mapsto U_n(r)$ on $\{n \mid 1 \le n\}$ when $r \ge 2$. -/
theorem lucasSeqInt_neg_one_strictMonoOn_one {r : ℤ} (hr : 2 ≤ r) :
    StrictMonoOn (lucasSeqInt r (-1)) {n : ℕ | 1 ≤ n} := by
  have hsm : StrictMono fun k : ℕ ↦ lucasSeqInt r (-1) (k + 1) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rcases k with _ | m
    · rw [lucasSeqInt_two, lucasSeqInt_one]; omega
    · rw [show m + 1 + 1 + 1 = (m + 1) + 2 from rfl, lucasSeqInt_neg_one_add_two r (m + 1)]
      have h1 := lucasSeqInt_neg_one_pos (by omega : 1 ≤ r) (n := m + 2) (by omega)
      have h0 := lucasSeqInt_neg_one_pos (by omega : 1 ≤ r) (n := m + 1) (by omega)
      nlinarith
  intro a ha b hb hab
  have hlt : a - 1 < b - 1 := by simp only [Set.mem_ofPred_eq] at ha hb; omega
  simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using hsm hlt

/-- Strict monotonicity of $n \mapsto U_n(r)$ on $\{n \mid 2 \le n\}$ when $r \ge 1$. -/
theorem lucasSeqInt_neg_one_strictMonoOn_two {r : ℤ} (hr : 1 ≤ r) :
    StrictMonoOn (lucasSeqInt r (-1)) {n : ℕ | 2 ≤ n} := by
  have hsm : StrictMono fun k : ℕ ↦ lucasSeqInt r (-1) (k + 2) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [show k + 1 + 2 = (k + 1) + 2 from rfl, lucasSeqInt_neg_one_add_two r (k + 1)]
    have h1 := lucasSeqInt_neg_one_pos hr (n := k + 2) (by omega)
    have h0 := lucasSeqInt_neg_one_pos hr (n := k + 1) (by omega)
    nlinarith
  intro a ha b hb hab
  have hlt : a - 2 < b - 2 := by simp only [Set.mem_ofPred_eq] at ha hb; omega
  simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using hsm hlt

end BridgesAndPositivity

section BinetAndGrowth

/-- Division-free real Binet formula $(\alpha_r - \beta_r) U_n(r) = \alpha_r^n - \beta_r^n$. -/
theorem sub_mul_cast_lucasSeqInt_neg_one_real (r : ℤ) (n : ℕ) :
    (lucasCharRootPos r - lucasCharRootNeg r) * (lucasSeqInt r (-1) n : ℝ) =
      lucasCharRootPos r ^ n - lucasCharRootNeg r ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeqInt_neg_one_add_two]; push_cast
    calc (lucasCharRootPos r - lucasCharRootNeg r) *
            ((r : ℝ) * lucasSeqInt r (-1) (n + 1) + lucasSeqInt r (-1) n)
        = (lucasCharRootPos r + lucasCharRootNeg r) *
            ((lucasCharRootPos r - lucasCharRootNeg r) * lucasSeqInt r (-1) (n + 1)) -
          (lucasCharRootPos r * lucasCharRootNeg r) *
            ((lucasCharRootPos r - lucasCharRootNeg r) * lucasSeqInt r (-1) n) := by
          rw [lucasCharRootPos_add_neg, lucasCharRootPos_mul_neg]; ring
      _ = lucasCharRootPos r ^ (n + 2) - lucasCharRootNeg r ^ (n + 2) := by
          rw [ih1, ih0]; ring

/-- Real Binet formula $U_n(r) = \frac{\alpha_r^n - \beta_r^n}{\alpha_r - \beta_r}$. -/
theorem cast_lucasSeqInt_neg_one_real (r : ℤ) (n : ℕ) :
    (lucasSeqInt r (-1) n : ℝ) =
      (lucasCharRootPos r ^ n - lucasCharRootNeg r ^ n) /
        (lucasCharRootPos r - lucasCharRootNeg r) := by
  have hne : lucasCharRootPos r - lucasCharRootNeg r ≠ 0 := by
    rw [lucasCharRootPos_sub_neg]; positivity
  rw [eq_div_iff hne, mul_comm, sub_mul_cast_lucasSeqInt_neg_one_real]

/-- Power-difference bound $|\alpha_r^k - \beta_r^k| < 2 \alpha_r^s$ for $r \ge 1$, $s \ge 1$, and
$k \le s$. -/
theorem abs_pow_sub_pow_lucasCharRoot_lt_two_mul {r : ℤ} {s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hks : k ≤ s) :
    |lucasCharRootPos r ^ k - lucasCharRootNeg r ^ k| < 2 * lucasCharRootPos r ^ s := by
  have hα1 : 1 < lucasCharRootPos r := one_lt_lucasCharRootPos hr
  have hαk : lucasCharRootPos r ^ k ≤ lucasCharRootPos r ^ s := pow_le_pow_right₀ hα1.le hks
  have hβk : |lucasCharRootNeg r| ^ k ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (abs_lucasCharRootNeg_lt_one hr).le
  have h1s : 1 < lucasCharRootPos r ^ s := one_lt_pow₀ hα1 (by omega)
  calc |lucasCharRootPos r ^ k - lucasCharRootNeg r ^ k|
      ≤ |lucasCharRootPos r ^ k| + |lucasCharRootNeg r ^ k| := abs_sub _ _
    _ = lucasCharRootPos r ^ k + |lucasCharRootNeg r| ^ k := by
        rw [abs_of_pos (pow_pos (lucasCharRootPos_pos r) k), abs_pow]
    _ < 2 * lucasCharRootPos r ^ s := by linarith

private lemma le_lucasCharRootPos_pow_aux {r : ℤ} (hr : 1 ≤ r) (m : ℕ) :
    (lucasSeqInt r (-1) (m + 1) : ℝ) ≤ lucasCharRootPos r ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [lucasSeqInt_two, pow_one]
    exact (lt_lucasCharRootPos r).le
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, lucasSeqInt_neg_one_add_two]; push_cast
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    calc (r : ℝ) * lucasSeqInt r (-1) (m + 2) + lucasSeqInt r (-1) (m + 1)
        ≤ (r : ℝ) * lucasCharRootPos r ^ (m + 1) + lucasCharRootPos r ^ m := by
          gcongr
      _ = lucasCharRootPos r ^ m * ((r : ℝ) * lucasCharRootPos r + 1) := by ring
      _ = lucasCharRootPos r ^ (m + 2) := by rw [← lucasCharRootPos_sq, ← pow_add]

/-- Exponential upper bound $U_n(r) \le \alpha_r^{n - 1}$ for $r \ge 1$ and $n \ge 1$. -/
theorem le_lucasCharRootPos_pow_sub_one {r : ℤ} {n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (lucasSeqInt r (-1) n : ℝ) ≤ lucasCharRootPos r ^ (n - 1) := by
  simpa [Nat.sub_add_cancel hn] using le_lucasCharRootPos_pow_aux hr (n - 1)

private lemma lucasCharRootPos_pow_le_aux {r : ℤ} (hr : 1 ≤ r) (k : ℕ) :
    lucasCharRootPos r ^ k ≤ (lucasSeqInt r (-1) (k + 2) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, lucasSeqInt_two]
    exact_mod_cast hr
  | one =>
    rw [pow_one, show (1 + 2 : ℕ) = 3 from rfl, lucasSeqInt_three]
    have hlt := lucasCharRootPos_lt_add_one hr
    have hr2 : (r : ℝ) + 1 ≤ ((r ^ 2 - (-1) : ℤ) : ℝ) := by
      exact_mod_cast (by nlinarith : r + 1 ≤ r ^ 2 - (-1))
    linarith
  | more k ih0 ih1 =>
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, lucasSeqInt_neg_one_add_two]; push_cast
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    calc lucasCharRootPos r ^ (k + 2)
        = lucasCharRootPos r ^ k * ((r : ℝ) * lucasCharRootPos r + 1) := by
          rw [← lucasCharRootPos_sq, ← pow_add]
      _ = (r : ℝ) * lucasCharRootPos r ^ (k + 1) + lucasCharRootPos r ^ k := by ring
      _ ≤ (r : ℝ) * lucasSeqInt r (-1) (k + 3) + lucasSeqInt r (-1) (k + 2) := by gcongr

/-- Exponential lower bound $\alpha_r^{n - 2} \le U_n(r)$ for $r \ge 1$ and $n \ge 1$. -/
theorem lucasCharRootPos_zpow_sub_two_le {r : ℤ} {n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    lucasCharRootPos r ^ ((n : ℤ) - 2) ≤ (lucasSeqInt r (-1) n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, show (1 : ℤ) - 2 = -1 by omega, zpow_neg_one, lucasSeqInt_one,
      Int.cast_one]
    exact (inv_lt_one_of_one_lt₀ (one_lt_lucasCharRootPos hr)).le
  · have hsub : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
    simpa [show n - 2 + 2 = n by omega] using lucasCharRootPos_pow_le_aux hr (n - 2)

end BinetAndGrowth

section AdditionAndStrongDivisibility

/-- Addition law $U_{m + k + 1}(r) = U_{k + 1}(r) U_{m + 1}(r) + U_k(r) U_m(r)$. -/
theorem lucasSeqInt_neg_one_add (r : ℤ) (m k : ℕ) :
    lucasSeqInt r (-1) (m + k + 1) =
      lucasSeqInt r (-1) (k + 1) * lucasSeqInt r (-1) (m + 1) +
        lucasSeqInt r (-1) k * lucasSeqInt r (-1) m := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [lucasSeqInt_two, lucasSeqInt_one, lucasSeqInt_neg_one_add_two]; ring
  | more k ih0 ih1 =>
    rw [show m + (k + 2) + 1 = (m + k + 1) + 2 by omega, lucasSeqInt_neg_one_add_two,
      show m + k + 1 + 1 = m + (k + 1) + 1 by omega, ih1, ih0,
      show k + 2 + 1 = (k + 1) + 2 from rfl, lucasSeqInt_neg_one_add_two r (k + 1),
      lucasSeqInt_neg_one_add_two r k]
    ring

/-- Consecutive terms $U_{n + 1}(r)$ and $U_n(r)$ are coprime in $\mathbb{Z}$ for all $r$ and $n$.
-/
theorem isCoprime_lucasSeqInt_neg_one_succ (r : ℤ) (n : ℕ) :
    IsCoprime (lucasSeqInt r (-1) (n + 1)) (lucasSeqInt r (-1) n) := by
  induction n with
  | zero => simp [isCoprime_one_left]
  | succ n ih =>
    obtain ⟨a, b, hab⟩ := ih
    exact ⟨b, a - b * r, by rw [lucasSeqInt_neg_one_add_two]; linear_combination hab⟩

/-- Index divisibility implies term divisibility: if $d \mid n$, then $U_d(r) \mid U_n(r)$. -/
theorem lucasSeqInt_neg_one_dvd_of_dvd (r : ℤ) {d n : ℕ} (h : d ∣ n) :
    lucasSeqInt r (-1) d ∣ lucasSeqInt r (-1) n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl := zero_dvd_iff.mp h; exact dvd_rfl
  · obtain ⟨q, rfl⟩ := h
    induction q with
    | zero => simp
    | succ q ih =>
      have hidx : d * (q + 1) = d * q + (d - 1) + 1 := by rw [mul_add, mul_one]; omega
      rw [hidx, lucasSeqInt_neg_one_add, Nat.sub_add_cancel hd]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private lemma gcd_lucasSeqInt_neg_one_step (r : ℤ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Int.gcd (lucasSeqInt r (-1) n) (lucasSeqInt r (-1) m) =
      Int.gcd (lucasSeqInt r (-1) (n - m)) (lucasSeqInt r (-1) m) := by
  have hn : n = (n - m) + (m - 1) + 1 := by omega
  have h1 := lucasSeqInt_neg_one_add r (n - m) (m - 1)
  rw [← hn, Nat.sub_add_cancel hm] at h1
  have hg1 : Int.gcd (lucasSeqInt r (-1) n) (lucasSeqInt r (-1) m) =
      Int.gcd (lucasSeqInt r (-1) (m - 1) * lucasSeqInt r (-1) (n - m))
        (lucasSeqInt r (-1) m) := by
    rw [h1, add_comm]
    exact Int.gcd_add_mul_left_left (lucasSeqInt r (-1) m) _ (lucasSeqInt r (-1) (n - m + 1))
  have hcop : Nat.Coprime (lucasSeqInt r (-1) (m - 1)).natAbs (lucasSeqInt r (-1) m).natAbs := by
    obtain ⟨u, v, huv⟩ := (isCoprime_lucasSeqInt_neg_one_succ r (m - 1)).symm
    rw [Nat.sub_add_cancel hm] at huv
    have hdvd1 : (Int.gcd (lucasSeqInt r (-1) (m - 1)) (lucasSeqInt r (-1) m) : ℤ) ∣ 1 := by
      have hdvd := dvd_add
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left (lucasSeqInt r (-1) (m - 1))
          (lucasSeqInt r (-1) m)) u)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (lucasSeqInt r (-1) (m - 1))
          (lucasSeqInt r (-1) m)) v)
      rwa [huv] at hdvd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
  rw [hg1, Int.gcd, Int.gcd, Int.natAbs_mul]
  exact hcop.gcd_mul_left_cancel _

/-- Strong divisibility $\gcd(U_n(r), U_m(r)) = |U_{\gcd(n, m)}(r)|$ for all $r \in \mathbb{Z}$
and $n, m \in \mathbb{N}$. -/
theorem gcd_lucasSeqInt_neg_one (r : ℤ) (n m : ℕ) :
    Int.gcd (lucasSeqInt r (-1) n) (lucasSeqInt r (-1) m) =
      (lucasSeqInt r (-1) (Nat.gcd n m)).natAbs := by
  suffices h : ∀ s n m : ℕ, n + m = s →
      Int.gcd (lucasSeqInt r (-1) n) (lucasSeqInt r (-1) m) =
        (lucasSeqInt r (-1) (Nat.gcd n m)).natAbs from h (n + m) n m rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n m hs
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · rw [Int.gcd_comm, gcd_lucasSeqInt_neg_one_step r hn hnm.le,
        ih ((m - n) + n) (by omega) (m - n) n rfl, Nat.gcd_sub_self_left hnm.le, Nat.gcd_comm]
    · simp
    · rw [gcd_lucasSeqInt_neg_one_step r hm hmn.le,
        ih ((n - m) + m) (by omega) (n - m) m rfl, Nat.gcd_sub_self_left hmn.le]

/-- Positive-parameter strong divisibility $\gcd(U_n(r), U_m(r)) = U_{\gcd(n, m)}(r)$ in
$\mathbb{Z}$ when $r \ge 1$. -/
theorem natCast_gcd_lucasSeqInt_neg_one {r : ℤ} (hr : 1 ≤ r) (n m : ℕ) :
    (Int.gcd (lucasSeqInt r (-1) n) (lucasSeqInt r (-1) m) : ℤ) =
      lucasSeqInt r (-1) (Nat.gcd n m) := by
  rw [gcd_lucasSeqInt_neg_one]
  exact Int.natAbs_of_nonneg (lucasSeqInt_neg_one_nonneg hr _)

end AdditionAndStrongDivisibility

section MinimalPolyAndNorm

private lemma lucasCharRootPos_pow_succ_eq (r : ℤ) (m : ℕ) :
    lucasCharRootPos r ^ (m + 1) =
      (lucasSeqInt r (-1) (m + 1) : ℝ) * lucasCharRootPos r + (lucasSeqInt r (-1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, show m + 1 + 1 = m + 2 from rfl, lucasSeqInt_neg_one_add_two]
    push_cast
    linear_combination (lucasSeqInt r (-1) (m + 1) : ℝ) * lucasCharRootPos_sq r

/-- Power linearization $\alpha_r^n = U_n(r) \alpha_r + U_{n - 1}(r)$ for all $n \ge 1$. -/
theorem lucasCharRootPos_pow_eq (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    lucasCharRootPos r ^ n =
      (lucasSeqInt r (-1) n : ℝ) * lucasCharRootPos r + (lucasSeqInt r (-1) (n - 1) : ℝ) := by
  simpa [Nat.sub_add_cancel hn] using lucasCharRootPos_pow_succ_eq r (n - 1)

private lemma lucasCharRootNeg_pow_succ_eq (r : ℤ) (m : ℕ) :
    lucasCharRootNeg r ^ (m + 1) =
      (lucasSeqInt r (-1) (m + 1) : ℝ) * lucasCharRootNeg r + (lucasSeqInt r (-1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, show m + 1 + 1 = m + 2 from rfl, lucasSeqInt_neg_one_add_two]
    push_cast
    linear_combination (lucasSeqInt r (-1) (m + 1) : ℝ) * lucasCharRootNeg_sq r

/-- Power linearization $\beta_r^n = U_n(r) \beta_r + U_{n - 1}(r)$ for all $n \ge 1$. -/
theorem lucasCharRootNeg_pow_eq (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    lucasCharRootNeg r ^ n =
      (lucasSeqInt r (-1) n : ℝ) * lucasCharRootNeg r + (lucasSeqInt r (-1) (n - 1) : ℝ) := by
  simpa [Nat.sub_add_cancel hn] using lucasCharRootNeg_pow_succ_eq r (n - 1)

private lemma irrational_sqrt_sq_add_four {r : ℤ} (hr : 1 ≤ r) :
    Irrational (Real.sqrt ((r : ℝ) ^ 2 + 4)) := by
  have hcast : (r : ℝ) ^ 2 + 4 = ((r ^ 2 + 4 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, irrational_sqrt_intCast_iff_of_nonneg (by positivity)]
  rintro ⟨s, hs⟩
  have habs : r ^ 2 + 4 = |s| * |s| := by rw [abs_mul_abs_self, ← hs]
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hgt : r < |s| := by nlinarith
  have hlt : |s| < r + 2 := by nlinarith
  have heq : |s| = r + 1 := by omega
  rw [heq] at habs
  have h2r : 2 * r = 3 := by linarith [show (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 by ring]
  omega

/-- Irrationality of $\alpha_r$ for every integer $r \ge 1$. -/
theorem irrational_lucasCharRootPos {r : ℤ} (hr : 1 ≤ r) : Irrational (lucasCharRootPos r) := by
  have h := (irrational_sqrt_sq_add_four hr).intCast_add r
  convert h.div_ratCast (q := 2) (by norm_num) using 1
  rw [lucasCharRootPos_def]; push_cast; ring

/-- Irrationality of $\beta_r$ for every integer $r \ge 1$. -/
theorem irrational_lucasCharRootNeg {r : ℤ} (hr : 1 ≤ r) : Irrational (lucasCharRootNeg r) := by
  have h := (irrational_lucasCharRootPos hr).intCast_sub r
  convert h using 1
  linarith [lucasCharRootPos_add_neg r]

private noncomputable def lucasCharPoly (r : ℤ) : ℤ[X] :=
  Polynomial.X ^ 2 - Polynomial.C r * Polynomial.X - 1

private lemma monic_and_natDegree_lucasCharPoly (r : ℤ) :
    (lucasCharPoly r).Monic ∧ (lucasCharPoly r).natDegree = 2 := by
  have hle : (lucasCharPoly r).natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    simp only [lucasCharPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> omega
  have hc2 : (lucasCharPoly r).coeff 2 = 1 := by
    simp only [lucasCharPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have hge : 2 ≤ (lucasCharPoly r).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero)
  have hdeg : (lucasCharPoly r).natDegree = 2 := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc2], hdeg⟩

private lemma aeval_lucasCharRootPos_lucasCharPoly (r : ℤ) :
    Polynomial.aeval (lucasCharRootPos r) (lucasCharPoly r) = 0 := by
  rw [lucasCharPoly, map_sub, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_intCast, map_one]
  linarith [lucasCharRootPos_sq r]

private lemma aeval_lucasCharRootNeg_lucasCharPoly (r : ℤ) :
    Polynomial.aeval (lucasCharRootNeg r) (lucasCharPoly r) = 0 := by
  rw [lucasCharPoly, map_sub, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_intCast, map_one]
  linarith [lucasCharRootNeg_sq r]

private lemma modByMonic_lucasCharPoly_eq (r : ℤ) (P : ℤ[X]) :
    P %ₘ lucasCharPoly r =
      Polynomial.C ((P %ₘ lucasCharPoly r).coeff 1) * Polynomial.X +
        Polynomial.C ((P %ₘ lucasCharPoly r).coeff 0) := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_lucasCharPoly r
  have hne1 : lucasCharPoly r ≠ 1 := fun h1 ↦ by
    rw [h1, Polynomial.natDegree_one] at hdeg; omega
  have hlt : (P %ₘ lucasCharPoly r).natDegree < 2 :=
    hdeg ▸ Polynomial.natDegree_modByMonic_lt P hmon hne1
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases k with _ | _ | k
  · simp
  · simp
  · have hk0 : (P %ₘ lucasCharPoly r).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hk0]

private lemma aeval_eq_modByMonic_coeff (r : ℤ) (P : ℤ[X]) :
    Polynomial.aeval (lucasCharRootPos r) P =
        ((P %ₘ lucasCharPoly r).coeff 1 : ℝ) * lucasCharRootPos r +
          ((P %ₘ lucasCharPoly r).coeff 0 : ℝ) ∧
      Polynomial.aeval (lucasCharRootNeg r) P =
        ((P %ₘ lucasCharPoly r).coeff 1 : ℝ) * lucasCharRootNeg r +
          ((P %ₘ lucasCharPoly r).coeff 0 : ℝ) := by
  have hdiv := Polynomial.modByMonic_add_div P (lucasCharPoly r)
  have hrem := modByMonic_lucasCharPoly_eq r P
  refine ⟨?_, ?_⟩
  · have h := congrArg (Polynomial.aeval (lucasCharRootPos r)) hdiv
    rw [map_add, map_mul, aeval_lucasCharRootPos_lucasCharPoly, zero_mul, add_zero, hrem] at h
    simpa [eq_intCast] using h.symm
  · have h := congrArg (Polynomial.aeval (lucasCharRootNeg r)) hdiv
    rw [map_add, map_mul, aeval_lucasCharRootNeg_lucasCharPoly, zero_mul, add_zero, hrem] at h
    simpa [eq_intCast] using h.symm

private lemma int_linear_eq_zero_of_irrational {x : ℝ} (hx : Irrational x) {a b : ℤ}
    (h : (a : ℝ) * x + (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    simpa [ha] using h
  · exfalso
    have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hx_eq : x = ((-(b : ℚ) / (a : ℚ) : ℚ) : ℝ) := by
      push_cast; field_simp [ha_r]; linarith
    exact hx ⟨-(b : ℚ) / (a : ℚ), hx_eq.symm⟩

/-- Minimal-polynomial divisibility over $\mathbb{Z}[X]$: for $r \ge 1$,
$X^2 - r X - 1 \mid P \iff P(\alpha_r) = 0$. -/
theorem lucasCharPoly_dvd_iff_aeval_lucasCharRootPos_eq_zero {r : ℤ} (hr : 1 ≤ r) (P : ℤ[X]) :
    (Polynomial.X ^ 2 - Polynomial.C r * Polynomial.X - 1 : ℤ[X]) ∣ P ↔
      Polynomial.aeval (lucasCharRootPos r) P = 0 := by
  change lucasCharPoly r ∣ P ↔ _
  have hmon := (monic_and_natDegree_lucasCharPoly r).1
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon, (aeval_eq_modByMonic_coeff r P).1]
  refine ⟨fun h0 ↦ by simp [h0], fun h0 ↦ ?_⟩
  obtain ⟨ha, hb⟩ := int_linear_eq_zero_of_irrational (irrational_lucasCharRootPos hr) h0
  rw [modByMonic_lucasCharPoly_eq r P, ha, hb]
  simp

/-- Conjugate root vanishing equivalence: for $r \ge 1$ and $P \in \mathbb{Z}[X]$,
$P(\beta_r) = 0 \iff P(\alpha_r) = 0$. -/
theorem aeval_lucasCharRootNeg_eq_zero_iff {r : ℤ} (hr : 1 ≤ r) (P : ℤ[X]) :
    Polynomial.aeval (lucasCharRootNeg r) P = 0 ↔ Polynomial.aeval (lucasCharRootPos r) P = 0 := by
  obtain ⟨hpos, hneg⟩ := aeval_eq_modByMonic_coeff r P
  rw [hpos, hneg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := int_linear_eq_zero_of_irrational (irrational_lucasCharRootNeg hr) h
    simp [ha, hb]
  · obtain ⟨ha, hb⟩ := int_linear_eq_zero_of_irrational (irrational_lucasCharRootPos hr) h
    simp [ha, hb]

/-- Galois norm integrality: for every $r \in \mathbb{Z}$ and $P \in \mathbb{Z}[X]$, the conjugate
product $P(\alpha_r) P(\beta_r)$ is an integer. -/
theorem exists_int_eq_aeval_mul_aeval_lucasCharRoot (r : ℤ) (P : ℤ[X]) :
    ∃ m : ℤ, Polynomial.aeval (lucasCharRootPos r) P * Polynomial.aeval (lucasCharRootNeg r) P =
      (m : ℝ) := by
  obtain ⟨hpos, hneg⟩ := aeval_eq_modByMonic_coeff r P
  set a : ℤ := (P %ₘ lucasCharPoly r).coeff 1
  set b : ℤ := (P %ₘ lucasCharPoly r).coeff 0
  refine ⟨-a ^ 2 + a * b * r + b ^ 2, ?_⟩
  rw [hpos, hneg]
  calc ((a : ℝ) * lucasCharRootPos r + (b : ℝ)) * ((a : ℝ) * lucasCharRootNeg r + (b : ℝ))
      = (a : ℝ) ^ 2 * (lucasCharRootPos r * lucasCharRootNeg r) +
          (a : ℝ) * (b : ℝ) * (lucasCharRootPos r + lucasCharRootNeg r) + (b : ℝ) ^ 2 := by ring
    _ = ((-a ^ 2 + a * b * r + b ^ 2 : ℤ) : ℝ) := by
        rw [lucasCharRootPos_mul_neg, lucasCharRootPos_add_neg]; push_cast; ring

/-- Galois norm lower bound: for $r \ge 1$ and $P \in \mathbb{Z}[X]$ with $P(\alpha_r) \ne 0$,
$|P(\alpha_r)| \cdot |P(\beta_r)| \ge 1$. -/
theorem one_le_abs_aeval_mul_abs_aeval_lucasCharRoot {r : ℤ} {P : ℤ[X]} (hr : 1 ≤ r)
    (hP : Polynomial.aeval (lucasCharRootPos r) P ≠ 0) :
    1 ≤ |Polynomial.aeval (lucasCharRootPos r) P| *
      |Polynomial.aeval (lucasCharRootNeg r) P| := by
  have hPneg : Polynomial.aeval (lucasCharRootNeg r) P ≠ 0 :=
    mt (aeval_lucasCharRootNeg_eq_zero_iff hr P).mp hP
  obtain ⟨m, hm⟩ := exists_int_eq_aeval_mul_aeval_lucasCharRoot r P
  have hm_ne : m ≠ 0 := by
    intro h0
    apply mul_ne_zero hP hPneg
    simpa [h0] using hm
  rw [← abs_mul, hm, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hm_ne

end MinimalPolyAndNorm

end LehmerSequence
