module

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Generalized Fibonomial Coefficients and $(s, t)$-Catalan Numbers

This module develops the algebraic and analytic theory of the characteristic roots $\varphi_{s,t}$,
$\varphi'_{s,t}$ and root ratio $q = \varphi'_{s,t} / \varphi_{s,t}$ of the two-parameter Horadam
recurrence $w_{n+2} = s w_{n+1} + t w_n$, together with the complex-indexed generalized Fibonacci
numbers $\{\alpha\}_{s,t}$, $(s, t)$-Fibonacci factorials $\{n\}_{s,t}!$, generalized Fibonomial
coefficients $\left\{\begin{smallmatrix}\alpha\\k\end{smallmatrix}\right\}_{s,t}$, natural-index
Fibonomial coefficients $\left\{\begin{smallmatrix}n\\k\end{smallmatrix}\right\}_{s,t}$, and
$(s, t)$-Catalan numbers $C_{\{n\}}$.

Working over $\mathbb{C}$ with `LinearRecurrence.lucasU s (-t)` for natural indices and principal
complex powers for arbitrary $\alpha \in \mathbb{C}$, we prove the characteristic-root identities,
real hyperbolic specializations ($s > 0$, $s^2 + 4 t > 0$) showing $\varphi_{s,t} > 0$ and
$\lVert q \rVert < 1$, the Binet bridge $\{n\}_{s,t} = U_n(s, -t)$, the reflection law
$\{-\alpha\}_{s,t} = -(-t)^{-\alpha} \{\alpha\}_{s,t}$, the $q$-binomial and $q$-Pochhammer
representations of central Fibonomials, $(s, t)$-Catalan numbers, and generalized Fibonomials, and
the half-integer specializations at $\alpha = \pm 1/2$ together with concrete non-vacuity and
sharpness witnesses.

## Main declarations

* `LucasSequence.fibConst`, `LucasSequence.fibConstConj`, `LucasSequence.fibRatio`,
  `LucasSequence.genFib`, `LucasSequence.fibFactorial`, `LucasSequence.genFibonomial`,
  `LucasSequence.fibonomial`, `LucasSequence.stCatalan`: core definitions with `_def` and `@[simp]`
  boundary APIs.
* `LucasSequence.fibConst_add_fibConstConj`, `LucasSequence.fibConst_sub_fibConstConj`,
  `LucasSequence.fibConst_mul_fibConstConj`, `LucasSequence.fibConstConj_eq_neg_div`,
  `LucasSequence.fibConst_sq_sub`, `LucasSequence.fibRatio_mul_fibConst_sq`: characteristic-root
  relations over $\mathbb{C}$.
* `LucasSequence.fibConst_real_eq`, `LucasSequence.fibConstConj_real_eq`,
  `LucasSequence.fibConst_pos_of_real`, `LucasSequence.fibConst_ne_zero_of_real`,
  `LucasSequence.norm_fibRatio_lt_one_of_real`,
  `LucasSequence.fibConst_sub_fibConstConj_ne_zero_of_real`,
  `LucasSequence.lucasU_ne_zero_of_real`: real hyperbolic specializations.
* `LucasSequence.genFib_natCast`, `LucasSequence.genFib_neg_cpow_of_real`,
  `LucasSequence.genFib_neg_of_real`, `LucasSequence.genFib_eq_sub_qPow`,
  `LucasSequence.genFib_eq_sub_qPow_of_real`: Binet, reflection, and $q$-power identities.
* `LucasSequence.fibonomial_eq_fibFactorial_div`, `LucasSequence.fibonomial_self_of_ne`,
  `LucasSequence.fibonomial_symm`, `LucasSequence.fibonomial_eq_qBinom`,
  `LucasSequence.fibonomial_two_mul_self_eq_qBinom`,
  `LucasSequence.qBinom_two_mul_self_eq_qPochhammer`, `LucasSequence.genFibonomial_eq_qPochhammer`,
  `LucasSequence.genFibonomial_half_eq_qPochhammer`,
  `LucasSequence.genFibonomial_half_eq_qBinom_div_qPochhammer`,
  `LucasSequence.genFibonomial_half_eq_fibonomial_div_qPochhammer`,
  `LucasSequence.genFibonomial_half_succ_eq_stCatalan_div_qPochhammer`,
  `LucasSequence.genFibonomial_neg_half_eq_qPochhammer`,
  `LucasSequence.genFibonomial_neg_half_eq_qBinom_div_qPochhammer`,
  `LucasSequence.genFibonomial_neg_half_eq_fibonomial_div_qPochhammer`,
  `LucasSequence.stCatalan_eq_qBinom`, `LucasSequence.stCatalan_eq_qPochhammer`: $q$-binomial and
  $q$-Pochhammer factorizations for Fibonomials and $(s, t)$-Catalan numbers.
* `LucasSequence.fibonomial_one_one_four_two`, `LucasSequence.stCatalan_one_one_two`,
  `LucasSequence.fibonomial_three_neg_two_four_two`, `LucasSequence.stCatalan_three_neg_two_two`,
  `LucasSequence.genFib_two_neg_one_one_ne_lucasU`, `LucasSequence.norm_fibRatio_two_neg_one`,
  `LucasSequence.genFibonomial_one_zero_one_one_ne`: concrete evaluations and sharpness witnesses.

## References

* Ronald Orozco López, *Interesting Deformed $q$-Series Involving The Central Fibonomial
  Coefficient*, arXiv:2504.07352 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LucasSequence

open LinearRecurrence

/-! ### Core definitions and boundary lemmas -/

/-- The primary characteristic root $\varphi_{s,t} = (s + (s^2 + 4 t)^{1/2}) / 2$ of the
recurrence $w_{n+2} = s w_{n+1} + t w_n$ over $\mathbb{C}$. -/
noncomputable def fibConst (s t : ℂ) : ℂ := (s + (s ^ 2 + 4 * t) ^ (1 / 2 : ℂ)) / 2

/-- The conjugate characteristic root $\varphi'_{s,t} = (s - (s^2 + 4 t)^{1/2}) / 2$ of the
recurrence $w_{n+2} = s w_{n+1} + t w_n$ over $\mathbb{C}$. -/
noncomputable def fibConstConj (s t : ℂ) : ℂ := (s - (s ^ 2 + 4 * t) ^ (1 / 2 : ℂ)) / 2

/-- The characteristic root ratio $q = \varphi'_{s,t} / \varphi_{s,t}$ over $\mathbb{C}$. -/
noncomputable def fibRatio (s t : ℂ) : ℂ := fibConstConj s t / fibConst s t

/-- The generalized Fibonacci number $\{\alpha\}_{s,t} =
(\varphi_{s,t}^\alpha - \varphi'_{s,t}{}^\alpha) / (\varphi_{s,t} - \varphi'_{s,t})$ for
$\alpha \in \mathbb{C}$. -/
noncomputable def genFib (s t α : ℂ) : ℂ :=
  (fibConst s t ^ α - fibConstConj s t ^ α) / (fibConst s t - fibConstConj s t)

/-- The $(s, t)$-Fibonacci factorial $\{n\}_{s,t}! = \prod_{k=1}^n U_k(s, -t)$ over $\mathbb{C}$.
-/
noncomputable def fibFactorial (s t : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 n, lucasU s (-t) k

/-- The generalized Fibonomial coefficient $\left\{\begin{smallmatrix}\alpha\\k\end{smallmatrix}
\right\}_{s,t} = \frac{\prod_{j=0}^{k-1} \{\alpha - j\}_{s,t}}{\prod_{j=0}^{k-1}
\{j + 1\}_{s,t}}$ for $\alpha \in \mathbb{C}$ and $k \in \mathbb{N}$. -/
noncomputable def genFibonomial (s t α : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, genFib s t (α - j)) / (∏ j ∈ Finset.range k, genFib s t (j + 1))

/-- The $(s, t)$-Fibonomial coefficient $\left\{\begin{smallmatrix}n\\k\end{smallmatrix}
\right\}_{s,t}$ for $n, k \in \mathbb{N}$. -/
noncomputable def fibonomial (s t : ℂ) (n k : ℕ) : ℂ := genFibonomial s t n k

/-- The $(s, t)$-Catalan number $C_{\{n\}} = \left\{\begin{smallmatrix}2n\\n\end{smallmatrix}
\right\}_{s,t} / U_{n+1}(s, -t)$ over $\mathbb{C}$. -/
noncomputable def stCatalan (s t : ℂ) (n : ℕ) : ℂ :=
  fibonomial s t (2 * n) n / lucasU s (-t) (n + 1)

/-- Defining formula for `LucasSequence.fibConst`. -/
theorem fibConst_def (s t : ℂ) :
    fibConst s t = (s + (s ^ 2 + 4 * t) ^ (1 / 2 : ℂ)) / 2 := rfl

/-- Defining formula for `LucasSequence.fibConstConj`. -/
theorem fibConstConj_def (s t : ℂ) :
    fibConstConj s t = (s - (s ^ 2 + 4 * t) ^ (1 / 2 : ℂ)) / 2 := rfl

/-- Defining formula for `LucasSequence.fibRatio`. -/
theorem fibRatio_def (s t : ℂ) : fibRatio s t = fibConstConj s t / fibConst s t := rfl

/-- Defining formula for `LucasSequence.genFib`. -/
theorem genFib_def (s t α : ℂ) :
    genFib s t α =
      (fibConst s t ^ α - fibConstConj s t ^ α) / (fibConst s t - fibConstConj s t) := rfl

/-- Defining product formula for `LucasSequence.fibFactorial`. -/
theorem fibFactorial_def (s t : ℂ) (n : ℕ) :
    fibFactorial s t n = ∏ k ∈ Finset.Icc 1 n, lucasU s (-t) k := rfl

/-- Defining quotient formula for `LucasSequence.genFibonomial`. -/
theorem genFibonomial_def (s t α : ℂ) (k : ℕ) :
    genFibonomial s t α k =
      (∏ j ∈ Finset.range k, genFib s t (α - j)) /
        (∏ j ∈ Finset.range k, genFib s t (j + 1)) := rfl

/-- Defining formula for `LucasSequence.fibonomial`. -/
theorem fibonomial_def (s t : ℂ) (n k : ℕ) :
    fibonomial s t n k = genFibonomial s t n k := rfl

/-- Defining formula for `LucasSequence.stCatalan`. -/
theorem stCatalan_def (s t : ℂ) (n : ℕ) :
    stCatalan s t n = fibonomial s t (2 * n) n / lucasU s (-t) (n + 1) := rfl

/-- Base case $\{0\}_{s,t} = 0$. -/
@[simp, grind =]
theorem genFib_zero (s t : ℂ) : genFib s t 0 = 0 := by simp [genFib_def]

/-- Base case $\{0\}_{s,t}! = 1$. -/
@[simp, grind =]
theorem fibFactorial_zero (s t : ℂ) : fibFactorial s t 0 = 1 := by simp [fibFactorial_def]

/-- Base case $\{1\}_{s,t}! = 1$. -/
@[simp, grind =]
theorem fibFactorial_one (s t : ℂ) : fibFactorial s t 1 = 1 := by simp [fibFactorial_def]

/-- Successor recurrence $\{n + 1\}_{s,t}! = \{n\}_{s,t}! \cdot U_{n + 1}(s, -t)$. -/
@[grind =]
theorem fibFactorial_succ (s t : ℂ) (n : ℕ) :
    fibFactorial s t (n + 1) = fibFactorial s t n * lucasU s (-t) (n + 1) := by
  rw [fibFactorial_def, fibFactorial_def, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Base case $\left\{\begin{smallmatrix}\alpha\\0\end{smallmatrix}\right\}_{s,t} = 1$. -/
@[simp, grind =]
theorem genFibonomial_zero (s t α : ℂ) : genFibonomial s t α 0 = 1 := by
  simp [genFibonomial_def]

/-- Base case $\left\{\begin{smallmatrix}n\\0\end{smallmatrix}\right\}_{s,t} = 1$. -/
@[simp, grind =]
theorem fibonomial_zero (s t : ℂ) (n : ℕ) : fibonomial s t n 0 = 1 := by
  simp [fibonomial_def]

/-- Base case $C_{\{0\}} = 1$. -/
@[simp, grind =]
theorem stCatalan_zero (s t : ℂ) : stCatalan s t 0 = 1 := by
  simp [stCatalan_def]

/-! ### Characteristic-root identities -/

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

/-- Sum of characteristic roots $\varphi_{s,t} + \varphi'_{s,t} = s$. -/
theorem fibConst_add_fibConstConj (s t : ℂ) : fibConst s t + fibConstConj s t = s := by
  rw [fibConst_def, fibConstConj_def]
  ring

/-- Difference of characteristic roots $\varphi_{s,t} - \varphi'_{s,t} = (s^2 + 4 t)^{1/2}$. -/
theorem fibConst_sub_fibConstConj (s t : ℂ) :
    fibConst s t - fibConstConj s t = (s ^ 2 + 4 * t) ^ (1 / 2 : ℂ) := by
  rw [fibConst_def, fibConstConj_def]
  ring

/-- Nonvanishing of $\varphi_{s,t} - \varphi'_{s,t}$ whenever $s^2 + 4 t \ne 0$. -/
theorem fibConst_sub_fibConstConj_ne_zero {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) :
    fibConst s t - fibConstConj s t ≠ 0 := by
  rw [fibConst_sub_fibConstConj]
  intro h
  have hsq : ((s ^ 2 + 4 * t) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = 0 := by rw [h, zero_pow two_ne_zero]
  rw [cpow_half_sq] at hsq
  exact hdisc hsq

/-- Base case $\{1\}_{s,t} = 1$ whenever $s^2 + 4 t \ne 0$. -/
@[simp, grind =]
theorem genFib_one_of_ne {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) : genFib s t 1 = 1 := by
  rw [genFib_def, Complex.cpow_one, Complex.cpow_one,
    div_self (fibConst_sub_fibConstConj_ne_zero hdisc)]

/-- Column-one evaluation $\left\{\begin{smallmatrix}\alpha\\1\end{smallmatrix}\right\}_{s,t} =
\{\alpha\}_{s,t}$ whenever $s^2 + 4 t \ne 0$. -/
theorem genFibonomial_one_of_ne {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) (α : ℂ) :
    genFibonomial s t α 1 = genFib s t α := by
  simp [genFibonomial_def, genFib_one_of_ne hdisc]

/-- Product of characteristic roots $\varphi_{s,t} \varphi'_{s,t} = -t$. -/
theorem fibConst_mul_fibConstConj (s t : ℂ) : fibConst s t * fibConstConj s t = -t := by
  rw [fibConst_def, fibConstConj_def]
  have hsq := cpow_half_sq (s ^ 2 + 4 * t)
  linear_combination -hsq / 4

/-- Nonvanishing of $\varphi_{s,t}$ whenever $t \ne 0$. -/
theorem fibConst_ne_zero_of_ne_zero {s t : ℂ} (ht : t ≠ 0) : fibConst s t ≠ 0 := by
  intro h
  have hm := fibConst_mul_fibConstConj s t
  rw [h, zero_mul] at hm
  exact ht (neg_eq_zero.mp hm.symm)

/-- Nonvanishing of $\varphi'_{s,t}$ whenever $t \ne 0$. -/
theorem fibConstConj_ne_zero_of_ne_zero {s t : ℂ} (ht : t ≠ 0) : fibConstConj s t ≠ 0 := by
  intro h
  have hm := fibConst_mul_fibConstConj s t
  rw [h, mul_zero] at hm
  exact ht (neg_eq_zero.mp hm.symm)

/-- Conjugate-root quotient formula $\varphi'_{s,t} = -t / \varphi_{s,t}$ when
$\varphi_{s,t} \ne 0$. -/
theorem fibConstConj_eq_neg_div {s t : ℂ} (hφ : fibConst s t ≠ 0) :
    fibConstConj s t = -t / fibConst s t := by
  rw [eq_div_iff hφ, mul_comm]
  exact fibConst_mul_fibConstConj s t

/-- Characteristic quadratic identity $\varphi_{s,t}^2 = s \varphi_{s,t} + t$. -/
theorem fibConst_sq (s t : ℂ) : fibConst s t ^ 2 = s * fibConst s t + t := by
  have hs := fibConst_add_fibConstConj s t
  have hm := fibConst_mul_fibConstConj s t
  linear_combination fibConst s t * hs - hm

/-- Characteristic quadratic identity $\varphi_{s,t}^2 - s \varphi_{s,t} - t = 0$. -/
theorem fibConst_sq_sub (s t : ℂ) : fibConst s t ^ 2 - s * fibConst s t - t = 0 := by
  linear_combination fibConst_sq s t

/-- Characteristic quadratic identity $\varphi'_{s,t}{}^2 = s \varphi'_{s,t} + t$. -/
theorem fibConstConj_sq (s t : ℂ) : fibConstConj s t ^ 2 = s * fibConstConj s t + t := by
  have hs := fibConst_add_fibConstConj s t
  have hm := fibConst_mul_fibConstConj s t
  linear_combination fibConstConj s t * hs - hm

/-- Ratio-square identity $q \varphi_{s,t}^2 = -t$, holding unconditionally for all
$s, t \in \mathbb{C}$. -/
theorem fibRatio_mul_fibConst_sq (s t : ℂ) : fibRatio s t * fibConst s t ^ 2 = -t := by
  rw [fibRatio_def]
  by_cases hφ : fibConst s t = 0
  · have hm := fibConst_mul_fibConstConj s t
    rw [hφ, zero_mul] at hm
    rw [hφ, div_zero, zero_mul, ← hm]
  · rw [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ hφ,
      mul_comm, fibConst_mul_fibConstConj]

/-- Nonvanishing of $1 - q$ when $\varphi_{s,t} \ne 0$ and $s^2 + 4 t \ne 0$. -/
theorem fibRatio_ne_one {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0) :
    fibRatio s t ≠ 1 := by
  intro hq
  rw [fibRatio_def, div_eq_one_iff_eq hφ] at hq
  exact fibConst_sub_fibConstConj_ne_zero hdisc (sub_eq_zero.mpr hq.symm)

/-! ### Real hyperbolic specializations -/

private lemma ofReal_cpow_half {d : ℝ} (hd : 0 ≤ d) :
    ((d : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt d : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hd (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]

/-- Real formula $\varphi_{s,t} = (s + \sqrt{s^2 + 4 t}) / 2$ for $s, t \in \mathbb{R}$ with
$s^2 + 4 t \ge 0$. -/
theorem fibConst_real_eq {s t : ℝ} (hdisc : 0 ≤ s ^ 2 + 4 * t) :
    fibConst (s : ℂ) t = ↑((s + Real.sqrt (s ^ 2 + 4 * t)) / 2) := by
  rw [fibConst_def]
  have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ofReal_cpow_half hdisc]
  push_cast
  rfl

/-- Real formula $\varphi'_{s,t} = (s - \sqrt{s^2 + 4 t}) / 2$ for $s, t \in \mathbb{R}$ with
$s^2 + 4 t \ge 0$. -/
theorem fibConstConj_real_eq {s t : ℝ} (hdisc : 0 ≤ s ^ 2 + 4 * t) :
    fibConstConj (s : ℂ) t = ↑((s - Real.sqrt (s ^ 2 + 4 * t)) / 2) := by
  rw [fibConstConj_def]
  have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ofReal_cpow_half hdisc]
  push_cast
  rfl

/-- Strict positivity of the real part of $\varphi_{s,t}$ when $s > 0$ and $s^2 + 4 t \ge 0$. -/
theorem fibConst_pos_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 ≤ s ^ 2 + 4 * t) :
    0 < (fibConst (s : ℂ) t).re := by
  rw [fibConst_real_eq hdisc, Complex.ofReal_re]
  linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]

/-- Vanishing of the imaginary part of $\varphi_{s,t}$ when $s, t \in \mathbb{R}$ satisfy
$s^2 + 4 t \ge 0$. -/
theorem fibConst_im_of_real {s t : ℝ} (hdisc : 0 ≤ s ^ 2 + 4 * t) :
    (fibConst (s : ℂ) t).im = 0 := by
  rw [fibConst_real_eq hdisc, Complex.ofReal_im]

/-- Nonvanishing of $\varphi_{s,t}$ when $s, t \in \mathbb{R}$ satisfy $s > 0$ and
$s^2 + 4 t \ge 0$. -/
theorem fibConst_ne_zero_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 ≤ s ^ 2 + 4 * t) :
    fibConst (s : ℂ) t ≠ 0 := by
  intro h
  have hre := fibConst_pos_of_real hs hdisc
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Nonvanishing of $\varphi_{s,t} - \varphi'_{s,t}$ when $s, t \in \mathbb{R}$ satisfy
$s^2 + 4 t > 0$. -/
theorem fibConst_sub_fibConstConj_ne_zero_of_real {s t : ℝ} (hdisc : 0 < s ^ 2 + 4 * t) :
    fibConst (s : ℂ) t - fibConstConj (s : ℂ) t ≠ 0 := by
  refine fibConst_sub_fibConstConj_ne_zero ?_
  have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_ne_zero]
  exact hdisc.ne'

/-- Strict contraction $\lVert q \rVert < 1$ of the root ratio $q = \varphi'_{s,t} / \varphi_{s,t}$
in the real hyperbolic regime $s > 0$ and $s^2 + 4 t > 0$. -/
theorem norm_fibRatio_lt_one_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) :
    ‖fibRatio (s : ℂ) t‖ < 1 := by
  rw [fibRatio_def, fibConst_real_eq hdisc.le, fibConstConj_real_eq hdisc.le,
    norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  set d : ℝ := Real.sqrt (s ^ 2 + 4 * t)
  have hd : 0 < d := Real.sqrt_pos.mpr hdisc
  have hden : 0 < (s + d) / 2 := by linarith
  rw [abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- Nonvanishing of the root ratio $q = \varphi'_{s,t} / \varphi_{s,t}$ for real $s > 0$,
$t \ne 0$, and $s^2 + 4 t \ge 0$. -/
theorem fibRatio_ne_zero_of_real {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 ≤ s ^ 2 + 4 * t) : fibRatio (s : ℂ) t ≠ 0 := by
  rw [fibRatio_def]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  exact div_ne_zero (fibConstConj_ne_zero_of_ne_zero htC) (fibConst_ne_zero_of_real hs hdisc)

/-- Nonvanishing of $1 - q$ in the real hyperbolic regime $s > 0$ and $s^2 + 4 t > 0$. -/
theorem fibRatio_ne_one_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) :
    fibRatio (s : ℂ) t ≠ 1 := by
  intro h
  have hnorm := norm_fibRatio_lt_one_of_real hs hdisc
  rw [h, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-! ### Binet bridge, reflection law, and $q$-power identities -/

/-- Natural-number Binet bridge: $\{n\}_{s,t} = U_n(s, -t)$ for all $n \in \mathbb{N}$ whenever
$s^2 + 4 t \ne 0$. -/
theorem genFib_natCast {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    genFib s t n = lucasU s (-t) n := by
  rw [genFib_def, Complex.cpow_natCast, Complex.cpow_natCast]
  have hbin := sub_mul_lucasU_eq_sub_pow (fibConst s t) (fibConstConj s t) n
  rw [fibConst_add_fibConstConj, fibConst_mul_fibConstConj, mul_comm] at hbin
  exact div_eq_of_eq_mul (fibConst_sub_fibConstConj_ne_zero hdisc) hbin.symm

private lemma mul_cpow_of_pos {a : ℝ} (ha : 0 < a) (b r : ℂ) :
    ((a : ℂ) * b) ^ r = (a : ℂ) ^ r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, Complex.zero_cpow hr, mul_zero]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have harg : (a : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg ha.le
  have hlog : Complex.log ((a : ℂ) * b) = Complex.log (a : ℂ) + Complex.log b :=
    Complex.log_mul ha0 hb (by
      rw [harg, zero_add]
      exact ⟨Complex.neg_pi_lt_arg b, Complex.arg_le_pi b⟩)
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb, hlog, add_mul, Complex.exp_add]

/-- Complex reflection identity $\{-\alpha\}_{s,t} = -(-t)^{-\alpha} \{\alpha\}_{s,t}$ in the
real hyperbolic regime $s > 0$, $t \ne 0$, $s^2 + 4 t > 0$, for every $\alpha \in \mathbb{C}$. -/
theorem genFib_neg_cpow_of_real {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) :
    genFib (s : ℂ) t (-α) = -((-t : ℂ) ^ (-α)) * genFib s t α := by
  have hφ_ne : fibConst (s : ℂ) t ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  have hφ'_ne : fibConstConj (s : ℂ) t ≠ 0 :=
    fibConstConj_ne_zero_of_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hφ_pow : fibConst (s : ℂ) t ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hφ_ne)
  have hφ'_pow : fibConstConj (s : ℂ) t ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hφ'_ne)
  have hprod : (-t : ℂ) ^ α = fibConst (s : ℂ) t ^ α * fibConstConj (s : ℂ) t ^ α := by
    have hr : 0 < (s + Real.sqrt (s ^ 2 + 4 * t)) / 2 := by
      linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]
    have hφ_eq : fibConst (s : ℂ) t = (((s + Real.sqrt (s ^ 2 + 4 * t)) / 2 : ℝ) : ℂ) :=
      fibConst_real_eq hdisc.le
    have hmul : (-t : ℂ) = (((s + Real.sqrt (s ^ 2 + 4 * t)) / 2 : ℝ) : ℂ) *
        fibConstConj (s : ℂ) t := by
      rw [← hφ_eq, fibConst_mul_fibConstConj]
    rw [hmul, mul_cpow_of_pos hr, hφ_eq]
  rw [genFib_def, genFib_def, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, hprod]
  field_simp [hφ_pow, hφ'_pow, fibConst_sub_fibConstConj_ne_zero_of_real hdisc]
  ring

/-- Real reflection identity $\{-\alpha\}_{s,t} = -(-t)^{-\alpha} \{\alpha\}_{s,t}$ in the real
hyperbolic regime $s > 0$, $t \ne 0$, $s^2 + 4 t > 0$, for every $\alpha \in \mathbb{R}$. -/
theorem genFib_neg_of_real {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (α : ℝ) :
    genFib (s : ℂ) t (-α) = -((-t : ℂ) ^ (-α : ℂ)) * genFib s t α := by
  simpa using genFib_neg_cpow_of_real hs ht hdisc (α : ℂ)

/-- Factorized $q$-power representation
$\{\alpha\}_{s,t} = \varphi_{s,t}^{\alpha - 1} (1 - q^\alpha) / (1 - q)$ whenever
$\mathrm{Re}(\varphi_{s,t}) > 0$, $\mathrm{Im}(\varphi_{s,t}) = 0$, and $s^2 + 4 t \ne 0$. -/
theorem genFib_eq_sub_qPow {s t : ℂ} (hφ_re : 0 < (fibConst s t).re)
    (hφ_im : (fibConst s t).im = 0) (hdisc : s ^ 2 + 4 * t ≠ 0) (α : ℂ) :
    genFib s t α = fibConst s t ^ (α - 1) * (1 - fibRatio s t ^ α) / (1 - fibRatio s t) := by
  have hφ_ne : fibConst s t ≠ 0 := fun h ↦ by simp [h] at hφ_re
  have hφ_real : fibConst s t = ((fibConst s t).re : ℂ) := by
    apply Complex.ext <;> simp [hφ_im]
  have hφ'_eq : fibConstConj s t = ((fibConst s t).re : ℂ) * fibRatio s t := by
    rw [← hφ_real, fibRatio_def, mul_div_cancel₀ _ hφ_ne]
  have hφ'_pow : fibConstConj s t ^ α = fibConst s t ^ α * fibRatio s t ^ α := by
    rw [hφ'_eq, mul_cpow_of_pos hφ_re, ← hφ_real]
  have hφ_split : fibConst s t ^ α = fibConst s t ^ (α - 1) * fibConst s t := by
    calc
      fibConst s t ^ α = fibConst s t ^ ((α - 1) + 1) := by ring_nf
      _ = fibConst s t ^ (α - 1) * fibConst s t ^ (1 : ℂ) := Complex.cpow_add (α - 1) 1 hφ_ne
      _ = fibConst s t ^ (α - 1) * fibConst s t := by rw [Complex.cpow_one]
  have hsub : fibConst s t - fibConstConj s t = fibConst s t * (1 - fibRatio s t) := by
    rw [fibRatio_def]; field_simp [hφ_ne]
  have h1q : 1 - fibRatio s t ≠ 0 := sub_ne_zero.mpr (fibRatio_ne_one hφ_ne hdisc).symm
  rw [genFib_def, hφ'_pow, hφ_split, hsub]
  field_simp [hφ_ne, h1q]

/-- Real hyperbolic $q$-power representation
$\{\alpha\}_{s,t} = \varphi_{s,t}^{\alpha - 1} (1 - q^\alpha) / (1 - q)$ for $s, t \in \mathbb{R}$
with $s > 0$ and $s^2 + 4 t > 0$. -/
theorem genFib_eq_sub_qPow_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) :
    genFib (s : ℂ) t α =
      fibConst s t ^ (α - 1) * (1 - fibRatio s t ^ α) / (1 - fibRatio s t) := by
  have hdiscC : (s : ℂ) ^ 2 + 4 * (t : ℂ) ≠ 0 := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]
    exact hdisc.ne'
  exact genFib_eq_sub_qPow (fibConst_pos_of_real hs hdisc.le) (fibConst_im_of_real hdisc.le)
    hdiscC α

/-- Expression $\{\alpha\}_{s,t} = \varphi_{s,t}^{\alpha - 1} [\alpha]_q$ in terms of
`QCalculus.qNumber` for real $s > 0$ and $s^2 + 4 t > 0$. -/
theorem genFib_eq_cpow_mul_qNumber_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (α : ℂ) :
    genFib (s : ℂ) t α = fibConst s t ^ (α - 1) * QCalculus.qNumber (fibRatio s t) α := by
  rw [genFib_eq_sub_qPow_of_real hs hdisc α, QCalculus.qNumber_def, mul_div_assoc]

/-- Expression $U_{n + 1}(s, -t) = \varphi_{s,t}^n [n + 1]_q$ in terms of `QAnalogue.qInt`
whenever $\varphi_{s,t} \ne 0$ and $s^2 + 4 t \ne 0$. -/
theorem lucasU_succ_eq_pow_mul_qInt {s t : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    lucasU s (-t) (n + 1) = fibConst s t ^ n * QAnalogue.qInt (fibRatio s t) (n + 1) := by
  have hq1 : fibRatio s t ≠ 1 := fibRatio_ne_one hφ hdisc
  have h1q : 1 - fibRatio s t ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hbin := sub_mul_lucasU_eq_sub_pow (fibConst s t) (fibConstConj s t) (n + 1)
  rw [fibConst_add_fibConstConj, fibConst_mul_fibConstConj] at hbin
  have hsub : fibConst s t - fibConstConj s t = fibConst s t * (1 - fibRatio s t) := by
    rw [fibRatio_def]; field_simp [hφ]
  have hpow : fibConst s t ^ (n + 1) - fibConstConj s t ^ (n + 1) =
      fibConst s t ^ (n + 1) * (1 - fibRatio s t ^ (n + 1)) := by
    rw [fibRatio_def, div_pow]
    field_simp [pow_ne_zero (n + 1) hφ]
  rw [QCalculus.qInt_eq_one_sub_pow_div hq1]
  rw [hsub, hpow] at hbin
  apply mul_left_cancel₀ (fibConst_sub_fibConstConj_ne_zero hdisc)
  have hsub' : (s ^ 2 + 4 * t) ^ (1 / 2 : ℂ) = fibConst s t * (1 - fibRatio s t) := by
    rw [← fibConst_sub_fibConstConj, hsub]
  calc
    (fibConst s t - fibConstConj s t) * lucasU s (-t) (n + 1)
      = fibConst s t ^ (n + 1) * (1 - fibRatio s t ^ (n + 1)) := by rw [hsub]; exact hbin
    _ = fibConst s t * (1 - fibRatio s t) *
          (fibConst s t ^ n * ((1 - fibRatio s t ^ (n + 1)) / (1 - fibRatio s t))) := by
          rw [pow_succ']; field_simp [h1q]
    _ = (fibConst s t - fibConstConj s t) *
          (fibConst s t ^ n * ((1 - fibRatio s t ^ (n + 1)) / (1 - fibRatio s t))) := by
          rw [fibConst_sub_fibConstConj, hsub']

/-- Nonvanishing of $U_n(s, -t)$ for $n \ge 1$ in the real hyperbolic regime $s > 0$ and
$s^2 + 4 t > 0$. -/
theorem lucasU_ne_zero_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    {n : ℕ} (hn : 1 ≤ n) : lucasU (s : ℂ) (-t) n ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdiscC : (s : ℂ) ^ 2 + 4 * (t : ℂ) ≠ 0 := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]; exact hdisc.ne'
  rw [lucasU_succ_eq_pow_mul_qInt (fibConst_ne_zero_of_real hs hdisc.le) hdiscC]
  exact mul_ne_zero (pow_ne_zero m (fibConst_ne_zero_of_real hs hdisc.le))
    (QCalculus.qInt_ne_zero_of_norm_lt_one (norm_fibRatio_lt_one_of_real hs hdisc)
      (Nat.succ_ne_zero m))

/-- Nonvanishing of the $(s, t)$-Fibonacci factorial $\{n\}_{s,t}!$ in the real hyperbolic regime
$s > 0$ and $s^2 + 4 t > 0$. -/
theorem fibFactorial_ne_zero_of_real {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) : fibFactorial (s : ℂ) t n ≠ 0 := by
  rw [fibFactorial_def, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact lucasU_ne_zero_of_real hs hdisc hk.1

/-! ### Fibonomial, generalized Fibonomial, and $(s, t)$-Catalan identities -/

private lemma prod_range_sub_eq_prod_Icc {R : Type*} [CommMonoid R] (f : ℕ → R) {n k : ℕ}
    (hkn : k ≤ n) :
    ∏ j ∈ Finset.range k, f (n - j) = ∏ i ∈ Finset.Icc (n - k + 1) n, f i := by
  refine Finset.prod_bij (fun j _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩

private lemma prod_Icc_split {R : Type*} [CommMonoid R] (f : ℕ → R) {n k : ℕ} (hkn : k ≤ n) :
    (∏ i ∈ Finset.Icc 1 (n - k), f i) * (∏ i ∈ Finset.Icc (n - k + 1) n, f i) =
      ∏ i ∈ Finset.Icc 1 n, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hkn
    have hsplit1 : Finset.Icc 1 (n - k) = insert (n - k) (Finset.Icc 1 (n - (k + 1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : n - k ∉ Finset.Icc 1 (n - (k + 1)) := by simp only [Finset.mem_Icc]; omega
    have hsplit2 : Finset.Icc (n - (k + 1) + 1) n =
        insert (n - k) (Finset.Icc (n - k + 1) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : n - k ∉ Finset.Icc (n - k + 1) n := by simp only [Finset.mem_Icc]; omega
    rw [hsplit2, Finset.prod_insert hnot2, ← mul_assoc,
      mul_comm (∏ i ∈ Finset.Icc 1 (n - (k + 1)), f i) (f (n - k)),
      ← Finset.prod_insert hnot1, ← hsplit1, ih hk]

private lemma sum_range_sub_sub_sum_range (n k : ℕ) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range k, (n - j - 1) = ∑ j ∈ Finset.range k, j + k * (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (Nat.le_of_succ_le hkn)]
    have hk : k ≤ n := Nat.le_of_succ_le hkn
    have h1 : n - (k + 1) ≤ n - k := by omega
    have h2 : 1 ≤ n - k := by omega
    have hsub : n - (k + 1) = n - k - 1 := by omega
    rw [← hsub]
    zify [hkn, hk, h1, h2]
    ring

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    linarith

/-- Factorial quotient formula
$\left\{\begin{smallmatrix}n\\k\end{smallmatrix}\right\}_{s,t} =
\frac{\{n\}_{s,t}!}{\{k\}_{s,t}! \, \{n - k\}_{s,t}!}$ for $k \le n$ when $s^2 + 4 t \ne 0$ and
$U_j(s, -t) \ne 0$ for all $1 \le j \le n$. -/
theorem fibonomial_eq_fibFactorial_div {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) (hne : ∀ j ∈ Finset.Icc 1 n, lucasU s (-t) j ≠ 0) :
    fibonomial s t n k =
      fibFactorial s t n / (fibFactorial s t k * fibFactorial s t (n - k)) := by
  have hnum : ∏ j ∈ Finset.range k, genFib s t ((n : ℂ) - j) =
      ∏ i ∈ Finset.Icc (n - k + 1) n, lucasU s (-t) i := by
    have hcongr : ∏ j ∈ Finset.range k, genFib s t ((n : ℂ) - j) =
        ∏ j ∈ Finset.range k, lucasU s (-t) (n - j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := (Finset.mem_range.mp hj).le.trans hkn
      rw [← Nat.cast_sub hjle, genFib_natCast hdisc]
    rw [hcongr, prod_range_sub_eq_prod_Icc _ hkn]
  have hden : ∏ j ∈ Finset.range k, genFib s t ((j : ℂ) + 1) = fibFactorial s t k := by
    rw [fibFactorial_def]
    have hcongr : ∏ j ∈ Finset.range k, genFib s t ((j : ℂ) + 1) =
        ∏ j ∈ Finset.range k, lucasU s (-t) (j + 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Nat.cast_succ, genFib_natCast hdisc]
    rw [hcongr]
    exact Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun _ _ ↦ rfl)
  have hk_ne : fibFactorial s t k ≠ 0 := by
    rw [fibFactorial_def, Finset.prod_ne_zero_iff]
    intro j hj
    exact hne j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hkn⟩)
  have hnk_ne : fibFactorial s t (n - k) ≠ 0 := by
    rw [fibFactorial_def, Finset.prod_ne_zero_iff]
    intro j hj
    exact hne j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Nat.sub_le n k)⟩)
  have hsplit := prod_Icc_split (fun i ↦ lucasU s (-t) i) hkn
  rw [← fibFactorial_def s t n, ← fibFactorial_def s t (n - k)] at hsplit
  rw [fibonomial_def, genFibonomial_def, hnum, hden, ← hsplit]
  field_simp [hk_ne, hnk_ne]

/-- Self-index Fibonomial identity $\left\{\begin{smallmatrix}n\\n\end{smallmatrix}\right\}_{s,t}
= 1$ when $s^2 + 4 t \ne 0$ and $U_j(s, -t) \ne 0$ for all $1 \le j \le n$. -/
theorem fibonomial_self_of_ne {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) {n : ℕ}
    (hne : ∀ j ∈ Finset.Icc 1 n, lucasU s (-t) j ≠ 0) :
    fibonomial s t n n = 1 := by
  have hn_ne : fibFactorial s t n ≠ 0 := by
    rw [fibFactorial_def, Finset.prod_ne_zero_iff]
    exact fun j hj ↦ hne j hj
  rw [fibonomial_eq_fibFactorial_div hdisc (le_refl n) hne, Nat.sub_self, fibFactorial_zero,
    mul_one, div_self hn_ne]

/-- Symmetry $\left\{\begin{smallmatrix}n\\n - k\end{smallmatrix}\right\}_{s,t} =
\left\{\begin{smallmatrix}n\\k\end{smallmatrix}\right\}_{s,t}$ for $k \le n$ when $s^2 + 4 t \ne 0$
and $U_j(s, -t) \ne 0$ for all $1 \le j \le n$. -/
theorem fibonomial_symm {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (hne : ∀ j ∈ Finset.Icc 1 n, lucasU s (-t) j ≠ 0) :
    fibonomial s t n (n - k) = fibonomial s t n k := by
  rw [fibonomial_eq_fibFactorial_div hdisc (Nat.sub_le n k) hne,
    fibonomial_eq_fibFactorial_div hdisc hkn hne, Nat.sub_sub_self hkn,
    mul_comm (fibFactorial s t (n - k))]

/-- Real hyperbolic factorial quotient formula for $\left\{\begin{smallmatrix}n\\k
\end{smallmatrix}\right\}_{s,t}$ when $s > 0$ and $s^2 + 4 t > 0$. -/
theorem fibonomial_eq_fibFactorial_div_of_real {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) {n k : ℕ} (hkn : k ≤ n) :
    fibonomial (s : ℂ) t n k =
      fibFactorial s t n / (fibFactorial s t k * fibFactorial s t (n - k)) := by
  have hdiscC : (s : ℂ) ^ 2 + 4 * (t : ℂ) ≠ 0 := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]; exact hdisc.ne'
  exact fibonomial_eq_fibFactorial_div hdiscC hkn fun j hj ↦
    lucasU_ne_zero_of_real hs hdisc (Finset.mem_Icc.mp hj).1

/-- Gaussian $q$-binomial bridge
$\left\{\begin{smallmatrix}n\\k\end{smallmatrix}\right\}_{s,t} =
\varphi_{s,t}^{k(n - k)} \binom{n}{k}_q$ for real $s > 0$, $s^2 + 4 t > 0$, and $k \le n$. -/
theorem fibonomial_eq_qBinom {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) {n k : ℕ}
    (hkn : k ≤ n) :
    fibonomial (s : ℂ) t n k =
      fibConst s t ^ (k * (n - k)) * QAnalogue.qBinom (fibRatio s t) n k := by
  set φ : ℂ := fibConst (s : ℂ) t
  set q : ℂ := fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  have hq : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have hdiscC : (s : ℂ) ^ 2 + 4 * (t : ℂ) ≠ 0 := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]; exact hdisc.ne'
  have hfac_eq : ∀ m : ℕ, fibFactorial (s : ℂ) t m =
      φ ^ (∑ j ∈ Finset.range m, j) * QAnalogue.qFactorial q m := by
    intro m
    rw [fibFactorial_def, QAnalogue.qFactorial_def]
    have hprod : ∏ i ∈ Finset.Icc 1 m, lucasU (s : ℂ) (-t) i =
        ∏ j ∈ Finset.range m, (φ ^ j * QAnalogue.qInt q (j + 1)) := by
      refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ (fun i hi ↦ ?_)
      · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩, Nat.succ_sub_one j⟩
      · rw [Finset.mem_Icc] at hi
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi.1
        rw [hj, Nat.add_sub_cancel]
        exact lucasU_succ_eq_pow_mul_qInt hφ hdiscC j
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [fibonomial_eq_fibFactorial_div_of_real hs hdisc hkn, hfac_eq n, hfac_eq k, hfac_eq (n - k)]
  have hsum_split : ∑ j ∈ Finset.range n, j =
      ∑ j ∈ Finset.range k, j + ∑ j ∈ Finset.range (n - k), j + k * (n - k) := by
    have hn_split : ∑ j ∈ Finset.range n, j =
        ∑ j ∈ Finset.range (n - k), j + ∑ j ∈ Finset.range k, (n - j - 1) := by
      have hpart := Finset.sum_range_add (fun i ↦ i) (n - k) k
      rw [Nat.sub_add_cancel hkn] at hpart
      rw [hpart]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ k - 1 - j) ?_ ?_ ?_ (fun j hj ↦ ?_)
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega),
          by omega⟩
      · rw [Finset.mem_range] at hj; omega
    rw [hn_split, sum_range_sub_sub_sum_range n k hkn]
    ring
  have hfk_ne : QAnalogue.qFactorial q k ≠ 0 := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq k
  have hfnk_ne : QAnalogue.qFactorial q (n - k) ≠ 0 :=
    QCalculus.qFactorial_ne_zero_of_norm_lt_one hq (n - k)
  have hqB : QAnalogue.qBinom q n k =
      QAnalogue.qFactorial q n / (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k)) :=
    eq_div_of_mul_eq (mul_ne_zero hfk_ne hfnk_ne) (QAnalogue.qBinom_mul_qFactorial q hkn)
  change (φ ^ (∑ j ∈ Finset.range n, j) * QAnalogue.qFactorial q n) /
      ((φ ^ (∑ j ∈ Finset.range k, j) * QAnalogue.qFactorial q k) *
        (φ ^ (∑ j ∈ Finset.range (n - k), j) * QAnalogue.qFactorial q (n - k))) =
    φ ^ (k * (n - k)) * QAnalogue.qBinom q n k
  rw [hqB, hsum_split, pow_add, pow_add]
  field_simp [hfk_ne, hfnk_ne, hφ]

/-- Central Fibonomial Gaussian $q$-binomial identity
$\left\{\begin{smallmatrix}2 n\\n\end{smallmatrix}\right\}_{s,t} =
\varphi_{s,t}^{n^2} \binom{2 n}{n}_q$ for real $s > 0$ and $s^2 + 4 t > 0$. -/
theorem fibonomial_two_mul_self_eq_qBinom {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) :
    fibonomial (s : ℂ) t (2 * n) n =
      fibConst s t ^ (n ^ 2) * QAnalogue.qBinom (fibRatio s t) (2 * n) n := by
  have h := fibonomial_eq_qBinom hs hdisc (n := 2 * n) (k := n) (by omega)
  rwa [show 2 * n - n = n by omega, ← sq] at h

/-- Duplication $q$-Pochhammer factorization of the central Gaussian $q$-binomial coefficient:
$\binom{2 n}{n}_q = \frac{(q^{1/2}; q)_n (-q^{1/2}; q)_n (-q; q)_n}{(q; q)_n}$ for any
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$. -/
theorem qBinom_two_mul_self_eq_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    QAnalogue.qBinom q (2 * n) n =
      TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
        TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q n := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (n := 2 * n) (k := n) (by omega),
    show 2 * n - n = n by omega, QCalculus.qPochhammer_self_two_mul q n]
  have hqn : TauCeti.qPochhammer q q n ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  field_simp [hqn]

private lemma cpow_sub_natCast {z : ℂ} (hz : z ≠ 0) (α : ℂ) (j : ℕ) :
    z ^ (α - (j : ℂ)) = z ^ α * (z ^ j)⁻¹ := by
  rw [sub_eq_add_neg, Complex.cpow_add α (-(j : ℂ)) hz, Complex.cpow_neg, Complex.cpow_natCast]

private lemma norm_cpow_ofReal_exp {q : ℂ} (hq0 : q ≠ 0) (r : ℝ) :
    ‖q ^ (r : ℂ)‖ = ‖q‖ ^ r := by
  rw [Complex.norm_cpow_of_ne_zero hq0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]

private lemma qPochhammer_neg_sqrt_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  by_cases hq0 : q = 0
  · subst hq0; norm_num at h
  · have hlt : ‖-(q ^ (1 / 2 : ℂ)) * q ^ j‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_ofReal_exp hq0 (1 / 2 : ℝ)]
      have hhalf : ‖q‖ ^ (1 / 2 : ℝ) < 1 :=
        Real.rpow_lt_one (norm_nonneg q) hq (by norm_num : (0 : ℝ) < 1 / 2)
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg q) _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hhalf
    rw [h, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma qPochhammer_neg_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-q) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  have hlt : ‖(-q) * q ^ j‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ']
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma prefactor_cpow_simplify {φ q : ℂ} (hφ : φ ≠ 0) (hq0 : q ≠ 0) (a b : ℂ) (k : ℕ) :
    (-(φ ^ a * q ^ b)) ^ k * (φ ^ 2 * q) ^ (-(k.choose 2 : ℤ)) =
      (-1 : ℂ) ^ k * φ ^ (a * (k : ℂ) - 2 * (k.choose 2 : ℂ)) *
        q ^ (b * (k : ℂ) - (k.choose 2 : ℂ)) := by
  have hφ_pow : (φ ^ a) ^ k = φ ^ (a * (k : ℂ)) := by
    rw [← Complex.cpow_nat_mul, mul_comm]
  have hq_pow : (q ^ b) ^ k = q ^ (b * (k : ℂ)) := by
    rw [← Complex.cpow_nat_mul, mul_comm]
  have hneg : (-(φ ^ a * q ^ b)) ^ k = (-1 : ℂ) ^ k * φ ^ (a * (k : ℂ)) * q ^ (b * (k : ℂ)) := by
    rw [← neg_one_mul (φ ^ a * q ^ b), mul_pow, mul_pow, hφ_pow, hq_pow, ← mul_assoc]
  have hφ_zpow : (φ ^ 2) ^ (-(k.choose 2 : ℤ)) = φ ^ (-2 * (k.choose 2 : ℂ)) := by
    rw [← zpow_natCast φ 2, ← zpow_mul, ← Complex.cpow_intCast]
    congr 1; push_cast; ring
  have hq_zpow : q ^ (-(k.choose 2 : ℤ)) = q ^ (-(k.choose 2 : ℂ)) := by
    rw [← Complex.cpow_intCast q (-(k.choose 2 : ℤ))]; push_cast; rfl
  calc
    (-(φ ^ a * q ^ b)) ^ k * (φ ^ 2 * q) ^ (-(k.choose 2 : ℤ))
      = (-1 : ℂ) ^ k * (φ ^ (a * (k : ℂ)) * φ ^ (-2 * (k.choose 2 : ℂ))) *
          (q ^ (b * (k : ℂ)) * q ^ (-(k.choose 2 : ℂ))) := by
          rw [hneg, mul_zpow, hφ_zpow, hq_zpow]; ring
    _ = (-1 : ℂ) ^ k * φ ^ (a * (k : ℂ) - 2 * (k.choose 2 : ℂ)) *
          q ^ (b * (k : ℂ) - (k.choose 2 : ℂ)) := by
          rw [← Complex.cpow_add _ _ hφ, ← Complex.cpow_add _ _ hq0]
          simp only [sub_eq_add_neg, neg_mul]

/-- General $q$-Pochhammer representation of the generalized Fibonomial coefficient:
for $s, t \in \mathbb{R}$ with $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$,
$\left\{\begin{smallmatrix}\alpha\\k\end{smallmatrix}\right\}_{s,t} =
\frac{(q^{-\alpha}; q)_k}{(q; q)_k} \left(-\varphi_{s,t}^{\alpha - 1} q^\alpha\right)^k
\left(\varphi_{s,t}^2 q\right)^{-\binom{k}{2}}$. -/
theorem genFibonomial_eq_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) (k : ℕ) :
    genFibonomial (s : ℂ) t α k =
      (TauCeti.qPochhammer (fibRatio s t ^ (-α)) (fibRatio s t) k /
          TauCeti.qPochhammer (fibRatio s t) (fibRatio s t) k) *
        (-(fibConst s t ^ (α - 1) * fibRatio s t ^ α)) ^ k *
        (fibConst s t ^ 2 * fibRatio s t) ^ (-(k.choose 2 : ℤ)) := by
  set φ : ℂ := fibConst (s : ℂ) t
  set q : ℂ := fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  have hq0 : q ≠ 0 := fibRatio_ne_zero_of_real hs ht hdisc.le
  have hq_lt : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (fibRatio_ne_one_of_real hs hdisc).symm
  have hdiscC : (s : ℂ) ^ 2 + 4 * (t : ℂ) ≠ 0 := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]; exact hdisc.ne'
  have hnum_term : ∀ j : ℕ,
      genFib (s : ℂ) t (α - j) =
        (-(φ ^ (α - 1) * q ^ α)) * ((φ * q) ^ j)⁻¹ * (1 - q ^ (-α) * q ^ j) / (1 - q) := by
    intro j
    have hpow := genFib_eq_sub_qPow_of_real hs hdisc (α - j)
    change genFib (s : ℂ) t (α - j) = φ ^ (α - j - 1) * (1 - q ^ (α - j)) / (1 - q) at hpow
    rw [hpow]
    have hφ_sub : φ ^ (α - (j : ℂ) - 1) = φ ^ (α - 1) * (φ ^ j)⁻¹ := by
      rw [show α - (j : ℂ) - 1 = (α - 1) - (j : ℂ) by ring]
      exact cpow_sub_natCast hφ (α - 1) j
    have hq_sub : q ^ (α - (j : ℂ)) = q ^ α * (q ^ j)⁻¹ := cpow_sub_natCast hq0 α j
    have hq_neg : q ^ (-α) = (q ^ α)⁻¹ := Complex.cpow_neg q α
    have hqα_ne : q ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq0
    have hφj_ne : φ ^ j ≠ 0 := pow_ne_zero j hφ
    rw [hφ_sub, hq_sub, hq_neg, mul_pow]
    field_simp [h1q, hqα_ne, hqj_ne, hφj_ne]
    ring
  have hden_term : ∀ j : ℕ,
      genFib (s : ℂ) t ((j : ℂ) + 1) = φ ^ j * (1 - q * q ^ j) / (1 - q) := by
    intro j
    rw [← Nat.cast_succ, genFib_natCast hdiscC, lucasU_succ_eq_pow_mul_qInt hφ hdiscC j,
      QCalculus.qInt_eq_one_sub_pow_div (fibRatio_ne_one_of_real hs hdisc)]
    change φ ^ j * ((1 - q ^ (j + 1)) / (1 - q)) = φ ^ j * (1 - q * q ^ j) / (1 - q)
    rw [pow_succ']
    ring
  have hnum_prod : ∏ j ∈ Finset.range k, genFib (s : ℂ) t (α - j) =
      ((-(φ ^ (α - 1) * q ^ α)) ^ k * ((φ * q) ^ (k.choose 2))⁻¹ *
        TauCeti.qPochhammer (q ^ (-α)) q k) / (1 - q) ^ k := by
    have hcongr := Finset.prod_congr (s₁ := Finset.range k) rfl fun j _ ↦ hnum_term j
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, Finset.prod_const, Finset.card_range,
      ← TauCeti.qPochhammer_def, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_range_id, ← Nat.choose_two_right]
  have hden_prod : ∏ j ∈ Finset.range k, genFib (s : ℂ) t ((j : ℂ) + 1) =
      (φ ^ (k.choose 2) * TauCeti.qPochhammer q q k) / (1 - q) ^ k := by
    have hcongr := Finset.prod_congr (s₁ := Finset.range k) rfl fun j _ ↦ hden_term j
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_range_id, ← Nat.choose_two_right, ← TauCeti.qPochhammer_def, Finset.prod_const,
      Finset.card_range]
  have hqq_ne : TauCeti.qPochhammer q q k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_lt k
  have hφ_ch : φ ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hφ
  have hφq_ch : (φ * q) ^ (k.choose 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero hφ hq0)
  have h1q_k : (1 - q) ^ k ≠ 0 := pow_ne_zero k h1q
  change (∏ j ∈ Finset.range k, genFib (s : ℂ) t (α - j)) /
      (∏ j ∈ Finset.range k, genFib (s : ℂ) t ((j : ℂ) + 1)) =
    (TauCeti.qPochhammer (q ^ (-α)) q k / TauCeti.qPochhammer q q k) *
      (-(φ ^ (α - 1) * q ^ α)) ^ k * (φ ^ 2 * q) ^ (-(k.choose 2 : ℤ))
  rw [hnum_prod, hden_prod, zpow_neg, zpow_natCast, mul_pow]
  field_simp [hqq_ne, hφ_ch, hφq_ch, h1q_k]
  rw [mul_pow, ← pow_mul, mul_comm 2 (k.choose 2), pow_mul]
  ring

/-- Simplified $q$-Pochhammer representation at $\alpha = 1/2$:
$\left\{\begin{smallmatrix}1/2\\k\end{smallmatrix}\right\}_{s,t} =
\frac{(q^{-1/2}; q)_k}{(q; q)_k} (-1)^k \varphi_{s,t}^{k / 2 - k^2} q^{k (2 - k) / 2}$ for
real $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem genFibonomial_half_eq_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (k : ℕ) :
    genFibonomial (s : ℂ) t (1 / 2 : ℂ) k =
      (TauCeti.qPochhammer (fibRatio s t ^ (-(1 / 2 : ℂ))) (fibRatio s t) k /
          TauCeti.qPochhammer (fibRatio s t) (fibRatio s t) k) *
        (-1 : ℂ) ^ k * fibConst s t ^ ((k : ℂ) / 2 - (k : ℂ) ^ 2) *
        fibRatio s t ^ ((k : ℂ) * (2 - (k : ℂ)) / 2) := by
  have h := genFibonomial_eq_qPochhammer hs ht hdisc (1 / 2 : ℂ) k
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num] at h
  rw [h, mul_assoc (_ / _), prefactor_cpow_simplify (fibConst_ne_zero_of_real hs hdisc.le)
    (fibRatio_ne_zero_of_real hs ht hdisc.le) (-(1 / 2 : ℂ)) (1 / 2 : ℂ) k]
  have hch : 2 * ((k.choose 2 : ℕ) : ℂ) + (k : ℂ) = (k : ℂ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add k
  have hexp1 : -(1 / 2 : ℂ) * (k : ℂ) - 2 * (k.choose 2 : ℂ) = (k : ℂ) / 2 - (k : ℂ) ^ 2 := by
    linear_combination -hch
  have hexp2 : (1 / 2 : ℂ) * (k : ℂ) - (k.choose 2 : ℂ) = (k : ℂ) * (2 - (k : ℂ)) / 2 := by
    linear_combination -hch / 2
  rw [hexp1, hexp2]
  ring

/-- Central $q$-binomial factorization at $\alpha = 1/2$:
$\left\{\begin{smallmatrix}1/2\\k\end{smallmatrix}\right\}_{s,t} =
\frac{1 - q^{-1/2}}{1 - q^{k - 1/2}}
\frac{\binom{2 k}{k}_q}{(-q^{1/2}; q)_k (-q; q)_k}
(-1)^k \varphi_{s,t}^{k / 2 - k^2} q^{k (2 - k) / 2}$. -/
theorem genFibonomial_half_eq_qBinom_div_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (k : ℕ) :
    genFibonomial (s : ℂ) t (1 / 2 : ℂ) k =
      ((1 - fibRatio s t ^ (-(1 / 2 : ℂ))) / (1 - fibRatio s t ^ ((k : ℂ) - 1 / 2))) *
        (QAnalogue.qBinom (fibRatio s t) (2 * k) k /
          (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
            TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
        (-1 : ℂ) ^ k * fibConst s t ^ ((k : ℂ) / 2 - (k : ℂ) ^ 2) *
        fibRatio s t ^ ((k : ℂ) * (2 - (k : ℂ)) / 2) := by
  set q : ℂ := fibRatio (s : ℂ) t
  have hq0 : q ≠ 0 := fibRatio_ne_zero_of_real hs ht hdisc.le
  have hq_lt : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have hshift : TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q k *
      (1 - q ^ ((k : ℂ) - 1 / 2)) =
      (1 - q ^ (-(1 / 2 : ℂ))) * TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k := by
    cases k with
    | zero => simp
    | succ m =>
      have hmulq : q ^ (-(1 / 2 : ℂ)) * q = q ^ (1 / 2 : ℂ) := by
        calc
          q ^ (-(1 / 2 : ℂ)) * q = q ^ (-(1 / 2 : ℂ)) * q ^ (1 : ℂ) := by rw [Complex.cpow_one]
          _ = q ^ (-(1 / 2 : ℂ) + 1) := (Complex.cpow_add _ _ hq0).symm
          _ = q ^ (1 / 2 : ℂ) := by ring_nf
      have hpow_m : q ^ (1 / 2 : ℂ) * q ^ m = q ^ (((m + 1 : ℕ) : ℂ) - 1 / 2) := by
        calc
          q ^ (1 / 2 : ℂ) * q ^ m = q ^ (1 / 2 : ℂ) * q ^ (m : ℂ) := by rw [Complex.cpow_natCast]
          _ = q ^ ((1 / 2 : ℂ) + (m : ℂ)) := (Complex.cpow_add _ _ hq0).symm
          _ = q ^ (((m + 1 : ℕ) : ℂ) - 1 / 2) := by push_cast; ring_nf
      rw [TauCeti.qPochhammer_succ', hmulq, TauCeti.qPochhammer_succ, hpow_m]
      ring
  have hden_ne : 1 - q ^ ((k : ℂ) - 1 / 2) ≠ 0 := by
    intro h
    have h1 : q ^ ((k : ℂ) - 1 / 2) = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖q ^ ((k : ℂ) - 1 / 2)‖ = 1 := by rw [h1, norm_one]
    rw [show ((k : ℂ) - 1 / 2 : ℂ) = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_ofReal_exp hq0 ((k : ℝ) - 1 / 2)] at hnorm
    cases k with
    | zero =>
      have hgt : 1 < ‖q‖ ^ ((0 : ℝ) - 1 / 2) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg (norm_pos_iff.mpr hq0) hq_lt (by norm_num)
      linarith
    | succ m =>
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have hlt : ‖q‖ ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) < 1 :=
        Real.rpow_lt_one (norm_nonneg q) hq_lt hpos
      linarith
  have hneg_half_ne : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k ≠ 0 :=
    qPochhammer_neg_sqrt_ne_zero hq_lt k
  have hneg_q_ne : TauCeti.qPochhammer (-q) q k ≠ 0 := qPochhammer_neg_self_ne_zero hq_lt k
  have hqq_ne : TauCeti.qPochhammer q q k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_lt k
  change genFibonomial (s : ℂ) t (1 / 2 : ℂ) k =
    ((1 - q ^ (-(1 / 2 : ℂ))) / (1 - q ^ ((k : ℂ) - 1 / 2))) *
      (QAnalogue.qBinom q (2 * k) k /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k)) *
      (-1 : ℂ) ^ k * fibConst (s : ℂ) t ^ ((k : ℂ) / 2 - (k : ℂ) ^ 2) *
      q ^ ((k : ℂ) * (2 - (k : ℂ)) / 2)
  rw [genFibonomial_half_eq_qPochhammer hs ht hdisc k, qBinom_two_mul_self_eq_qPochhammer hq_lt k]
  change (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q k / TauCeti.qPochhammer q q k) *
      (-1 : ℂ) ^ k * fibConst (s : ℂ) t ^ ((k : ℂ) / 2 - (k : ℂ) ^ 2) *
      q ^ ((k : ℂ) * (2 - (k : ℂ)) / 2) = _
  have hfrac : TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q k / TauCeti.qPochhammer q q k =
      ((1 - q ^ (-(1 / 2 : ℂ))) / (1 - q ^ ((k : ℂ) - 1 / 2))) *
        ((TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k *
            TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k *
            TauCeti.qPochhammer (-q) q k / TauCeti.qPochhammer q q k) /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k)) := by
    calc
      TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q k / TauCeti.qPochhammer q q k
        = (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q k * (1 - q ^ ((k : ℂ) - 1 / 2))) /
            (TauCeti.qPochhammer q q k * (1 - q ^ ((k : ℂ) - 1 / 2))) :=
          (mul_div_mul_right _ _ hden_ne).symm
      _ = ((1 - q ^ (-(1 / 2 : ℂ))) * TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k) /
            ((1 - q ^ ((k : ℂ) - 1 / 2)) * TauCeti.qPochhammer q q k) := by
          rw [hshift, mul_comm (TauCeti.qPochhammer q q k)]
      _ = ((1 - q ^ (-(1 / 2 : ℂ))) / (1 - q ^ ((k : ℂ) - 1 / 2))) *
            (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k / TauCeti.qPochhammer q q k) := by
          rw [div_mul_div_comm]
      _ = ((1 - q ^ (-(1 / 2 : ℂ))) / (1 - q ^ ((k : ℂ) - 1 / 2))) *
            ((TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k *
                TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k *
                TauCeti.qPochhammer (-q) q k / TauCeti.qPochhammer q q k) /
              (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k)) := by
          have hne_prod : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k *
              TauCeti.qPochhammer (-q) q k ≠ 0 := mul_ne_zero hneg_half_ne hneg_q_ne
          have hcancel : (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k *
              TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k /
              TauCeti.qPochhammer q q k) /
              (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k) =
            TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k / TauCeti.qPochhammer q q k := by
            rw [div_div, mul_comm (TauCeti.qPochhammer q q k), ← div_div, mul_assoc,
              mul_div_cancel_right₀ _ hne_prod]
          rw [hcancel]
  rw [hfrac]

/-- Central Fibonomial factorization at $\alpha = 1/2$:
$\left\{\begin{smallmatrix}1/2\\k\end{smallmatrix}\right\}_{s,t} =
\frac{1 - q^{-1/2}}{1 - q^{k - 1/2}}
\frac{\left\{\begin{smallmatrix}2 k\\k\end{smallmatrix}\right\}_{s,t}}
{(-q^{1/2}; q)_k (-q; q)_k}
(-1)^k \varphi_{s,t}^{k / 2 - 2 k^2} q^{k (2 - k) / 2}$. -/
theorem genFibonomial_half_eq_fibonomial_div_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (k : ℕ) :
    genFibonomial (s : ℂ) t (1 / 2 : ℂ) k =
      ((1 - fibRatio s t ^ (-(1 / 2 : ℂ))) / (1 - fibRatio s t ^ ((k : ℂ) - 1 / 2))) *
        (fibonomial (s : ℂ) t (2 * k) k /
          (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
            TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
        (-1 : ℂ) ^ k * fibConst s t ^ ((k : ℂ) / 2 - 2 * (k : ℂ) ^ 2) *
        fibRatio s t ^ ((k : ℂ) * (2 - (k : ℂ)) / 2) := by
  set φ : ℂ := fibConst (s : ℂ) t
  have hφ : φ ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  rw [genFibonomial_half_eq_qBinom_div_qPochhammer hs ht hdisc k,
    fibonomial_two_mul_self_eq_qBinom hs hdisc k]
  change ((1 - fibRatio s t ^ (-(1 / 2 : ℂ))) / (1 - fibRatio s t ^ ((k : ℂ) - 1 / 2))) *
      (QAnalogue.qBinom (fibRatio s t) (2 * k) k /
        (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
          TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
      (-1 : ℂ) ^ k * φ ^ ((k : ℂ) / 2 - (k : ℂ) ^ 2) *
      fibRatio s t ^ ((k : ℂ) * (2 - (k : ℂ)) / 2) =
    ((1 - fibRatio s t ^ (-(1 / 2 : ℂ))) / (1 - fibRatio s t ^ ((k : ℂ) - 1 / 2))) *
      (φ ^ (k ^ 2) * QAnalogue.qBinom (fibRatio s t) (2 * k) k /
        (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
          TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
      (-1 : ℂ) ^ k * φ ^ ((k : ℂ) / 2 - 2 * (k : ℂ) ^ 2) *
      fibRatio s t ^ ((k : ℂ) * (2 - (k : ℂ)) / 2)
  have hsplit : φ ^ ((k : ℂ) / 2 - 2 * (k : ℂ) ^ 2) * φ ^ (k ^ 2) =
      φ ^ ((k : ℂ) / 2 - (k : ℂ) ^ 2) := by
    rw [← Complex.cpow_natCast φ (k ^ 2), ← Complex.cpow_add _ _ hφ]
    congr 1; push_cast; ring
  have hφk : φ ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hφ
  rw [← hsplit]
  field_simp [hφk]

/-- Simplified $q$-Pochhammer representation at $\alpha = -1/2$:
$\left\{\begin{smallmatrix}-1/2\\k\end{smallmatrix}\right\}_{s,t} =
\frac{(q^{1/2}; q)_k}{(q; q)_k} (-1)^k \varphi_{s,t}^{-k^2 - k / 2} q^{-k^2 / 2}$ for real
$s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem genFibonomial_neg_half_eq_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (k : ℕ) :
    genFibonomial (s : ℂ) t (-(1 / 2 : ℂ)) k =
      (TauCeti.qPochhammer (fibRatio s t ^ (1 / 2 : ℂ)) (fibRatio s t) k /
          TauCeti.qPochhammer (fibRatio s t) (fibRatio s t) k) *
        (-1 : ℂ) ^ k * fibConst s t ^ (-(k : ℂ) ^ 2 - (k : ℂ) / 2) *
        fibRatio s t ^ (-((k : ℂ) ^ 2 / 2)) := by
  have h := genFibonomial_eq_qPochhammer hs ht hdisc (-(1 / 2 : ℂ)) k
  rw [neg_neg, show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num] at h
  rw [h, mul_assoc (_ / _), prefactor_cpow_simplify (fibConst_ne_zero_of_real hs hdisc.le)
    (fibRatio_ne_zero_of_real hs ht hdisc.le) (-(3 / 2 : ℂ)) (-(1 / 2 : ℂ)) k]
  have hch : 2 * ((k.choose 2 : ℕ) : ℂ) + (k : ℂ) = (k : ℂ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add k
  have hexp1 : -(3 / 2 : ℂ) * (k : ℂ) - 2 * (k.choose 2 : ℂ) = -(k : ℂ) ^ 2 - (k : ℂ) / 2 := by
    linear_combination -hch
  have hexp2 : -(1 / 2 : ℂ) * (k : ℂ) - (k.choose 2 : ℂ) = -((k : ℂ) ^ 2 / 2) := by
    linear_combination -hch / 2
  rw [hexp1, hexp2]
  ring

/-- Central $q$-binomial factorization at $\alpha = -1/2$:
$\left\{\begin{smallmatrix}-1/2\\k\end{smallmatrix}\right\}_{s,t} =
\frac{\binom{2 k}{k}_q}{(-q^{1/2}; q)_k (-q; q)_k}
(-1)^k \varphi_{s,t}^{-k^2 - k / 2} q^{-k^2 / 2}$. -/
theorem genFibonomial_neg_half_eq_qBinom_div_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (k : ℕ) :
    genFibonomial (s : ℂ) t (-(1 / 2 : ℂ)) k =
      (QAnalogue.qBinom (fibRatio s t) (2 * k) k /
          (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
            TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
        (-1 : ℂ) ^ k * fibConst s t ^ (-(k : ℂ) ^ 2 - (k : ℂ) / 2) *
        fibRatio s t ^ (-((k : ℂ) ^ 2 / 2)) := by
  set q : ℂ := fibRatio (s : ℂ) t
  have hq_lt : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have hneg_half_ne : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k ≠ 0 :=
    qPochhammer_neg_sqrt_ne_zero hq_lt k
  have hneg_q_ne : TauCeti.qPochhammer (-q) q k ≠ 0 := qPochhammer_neg_self_ne_zero hq_lt k
  have hqq_ne : TauCeti.qPochhammer q q k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_lt k
  change genFibonomial (s : ℂ) t (-(1 / 2 : ℂ)) k =
    (QAnalogue.qBinom q (2 * k) k /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k)) *
      (-1 : ℂ) ^ k * fibConst (s : ℂ) t ^ (-(k : ℂ) ^ 2 - (k : ℂ) / 2) *
      q ^ (-((k : ℂ) ^ 2 / 2))
  rw [genFibonomial_neg_half_eq_qPochhammer hs ht hdisc k,
    qBinom_two_mul_self_eq_qPochhammer hq_lt k]
  change (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k / TauCeti.qPochhammer q q k) *
      (-1 : ℂ) ^ k * fibConst (s : ℂ) t ^ (-(k : ℂ) ^ 2 - (k : ℂ) / 2) *
      q ^ (-((k : ℂ) ^ 2 / 2)) = _
  have hfrac : TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k / TauCeti.qPochhammer q q k =
      (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k *
          TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k *
          TauCeti.qPochhammer (-q) q k / TauCeti.qPochhammer q q k) /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (-q) q k) := by
    field_simp [hneg_half_ne, hneg_q_ne, hqq_ne]
  rw [hfrac]

/-- Central Fibonomial factorization at $\alpha = -1/2$:
$\left\{\begin{smallmatrix}-1/2\\k\end{smallmatrix}\right\}_{s,t} =
\frac{\left\{\begin{smallmatrix}2 k\\k\end{smallmatrix}\right\}_{s,t}}
{(-q^{1/2}; q)_k (-q; q)_k}
(-1)^k \varphi_{s,t}^{-2 k^2 - k / 2} q^{-k^2 / 2}$. -/
theorem genFibonomial_neg_half_eq_fibonomial_div_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (k : ℕ) :
    genFibonomial (s : ℂ) t (-(1 / 2 : ℂ)) k =
      (fibonomial (s : ℂ) t (2 * k) k /
          (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
            TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
        (-1 : ℂ) ^ k * fibConst s t ^ (-2 * (k : ℂ) ^ 2 - (k : ℂ) / 2) *
        fibRatio s t ^ (-((k : ℂ) ^ 2 / 2)) := by
  set φ : ℂ := fibConst (s : ℂ) t
  have hφ : φ ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  rw [genFibonomial_neg_half_eq_qBinom_div_qPochhammer hs ht hdisc k,
    fibonomial_two_mul_self_eq_qBinom hs hdisc k]
  change (QAnalogue.qBinom (fibRatio s t) (2 * k) k /
        (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
          TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
      (-1 : ℂ) ^ k * φ ^ (-(k : ℂ) ^ 2 - (k : ℂ) / 2) *
      fibRatio s t ^ (-((k : ℂ) ^ 2 / 2)) =
    (φ ^ (k ^ 2) * QAnalogue.qBinom (fibRatio s t) (2 * k) k /
        (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) k *
          TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) k)) *
      (-1 : ℂ) ^ k * φ ^ (-2 * (k : ℂ) ^ 2 - (k : ℂ) / 2) *
      fibRatio s t ^ (-((k : ℂ) ^ 2 / 2))
  have hsplit : φ ^ (-2 * (k : ℂ) ^ 2 - (k : ℂ) / 2) * φ ^ (k ^ 2) =
      φ ^ (-(k : ℂ) ^ 2 - (k : ℂ) / 2) := by
    rw [← Complex.cpow_natCast φ (k ^ 2), ← Complex.cpow_add _ _ hφ]
    congr 1; push_cast; ring
  have hφk : φ ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hφ
  rw [← hsplit]
  field_simp [hφk]

/-- Gaussian $q$-binomial formula for $(s, t)$-Catalan numbers:
$C_{\{n\}} = \binom{2 n}{n}_q \varphi_{s,t}^{2 \binom{n}{2}} \frac{1 - q}{1 - q^{n + 1}}$ for real
$s > 0$ and $s^2 + 4 t > 0$. -/
theorem stCatalan_eq_qBinom {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    stCatalan (s : ℂ) t n =
      QAnalogue.qBinom (fibRatio s t) (2 * n) n * fibConst s t ^ (2 * n.choose 2) *
        (1 - fibRatio s t) / (1 - fibRatio s t ^ (n + 1)) := by
  set φ : ℂ := fibConst (s : ℂ) t
  set q : ℂ := fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  have hq1 : q ≠ 1 := fibRatio_ne_one_of_real hs hdisc
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hq_lt : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
    intro h
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_lt (Nat.succ_ne_zero n)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hdiscC : (s : ℂ) ^ 2 + 4 * (t : ℂ) ≠ 0 := by
    have hcast : ((s : ℂ) ^ 2 + 4 * (t : ℂ)) = ((s ^ 2 + 4 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]; exact hdisc.ne'
  change fibonomial (s : ℂ) t (2 * n) n / lucasU (s : ℂ) (-t) (n + 1) =
    QAnalogue.qBinom q (2 * n) n * φ ^ (2 * n.choose 2) * (1 - q) / (1 - q ^ (n + 1))
  rw [fibonomial_two_mul_self_eq_qBinom hs hdisc n,
    lucasU_succ_eq_pow_mul_qInt hφ hdiscC n, QCalculus.qInt_eq_one_sub_pow_div hq1]
  change (φ ^ (n ^ 2) * QAnalogue.qBinom q (2 * n) n) /
      (φ ^ n * ((1 - q ^ (n + 1)) / (1 - q))) =
    QAnalogue.qBinom q (2 * n) n * φ ^ (2 * n.choose 2) * (1 - q) / (1 - q ^ (n + 1))
  rw [← two_mul_choose_two_add n, pow_add]
  field_simp [hφ, h1q, h1qn]

/-- $q$-Pochhammer factorization of the $(s, t)$-Catalan number:
$C_{\{n\}} = \varphi_{s,t}^{2 \binom{n}{2}} (1 - q)
\frac{(q^{1/2}; q)_n (-q^{1/2}; q)_n (-q; q)_n}{(q; q)_{n + 1}}$ for real $s > 0$ and
$s^2 + 4 t > 0$. -/
theorem stCatalan_eq_qPochhammer {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    stCatalan (s : ℂ) t n =
      fibConst s t ^ (2 * n.choose 2) * (1 - fibRatio s t) *
        TauCeti.qPochhammer (fibRatio s t ^ (1 / 2 : ℂ)) (fibRatio s t) n *
        TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) n *
        TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) n /
        TauCeti.qPochhammer (fibRatio s t) (fibRatio s t) (n + 1) := by
  set q : ℂ := fibRatio (s : ℂ) t
  have hq_lt : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_lt n
  have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
    intro h
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_lt (Nat.succ_ne_zero n)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  change stCatalan (s : ℂ) t n =
    fibConst s t ^ (2 * n.choose 2) * (1 - q) *
      TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n *
      TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
      TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q (n + 1)
  rw [stCatalan_eq_qBinom hs hdisc n]
  change QAnalogue.qBinom q (2 * n) n * fibConst s t ^ (2 * n.choose 2) * (1 - q) /
      (1 - q ^ (n + 1)) = _
  rw [qBinom_two_mul_self_eq_qPochhammer hq_lt n, TauCeti.qPochhammer_succ q q n, ← pow_succ']
  field_simp [hqq_ne, h1qn]

/-- Shifted Catalan factorization at $\alpha = 1/2$:
$\left\{\begin{smallmatrix}1/2\\n + 1\end{smallmatrix}\right\}_{s,t} =
(-1)^n \{1/2\}_{s,t} \varphi_{s,t}^{-2 n^2 - n / 2} q^{-n^2 / 2}
\frac{C_{\{n\}}}{(-q^{1/2}; q)_n (-q; q)_n}$ for real $s > 0$, $t \ne 0$, and
$s^2 + 4 t > 0$. -/
theorem genFibonomial_half_succ_eq_stCatalan_div_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    genFibonomial (s : ℂ) t (1 / 2 : ℂ) (n + 1) =
      (-1 : ℂ) ^ n * genFib (s : ℂ) t (1 / 2 : ℂ) *
        fibConst s t ^ (-2 * (n : ℂ) ^ 2 - (n : ℂ) / 2) *
        fibRatio s t ^ (-((n : ℂ) ^ 2 / 2)) *
        (stCatalan (s : ℂ) t n /
          (TauCeti.qPochhammer (-(fibRatio s t ^ (1 / 2 : ℂ))) (fibRatio s t) n *
            TauCeti.qPochhammer (-fibRatio s t) (fibRatio s t) n)) := by
  set φ : ℂ := fibConst (s : ℂ) t
  set q : ℂ := fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := fibConst_ne_zero_of_real hs hdisc.le
  have hq0 : q ≠ 0 := fibRatio_ne_zero_of_real hs ht hdisc.le
  have hq_lt : ‖q‖ < 1 := norm_fibRatio_lt_one_of_real hs hdisc
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (fibRatio_ne_one_of_real hs hdisc).symm
  have hqq_ne : TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_lt (n + 1)
  have hneg_half_ne : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 :=
    qPochhammer_neg_sqrt_ne_zero hq_lt n
  have hneg_q_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero hq_lt n
  have hmulq : q ^ (-(1 / 2 : ℂ)) * q = q ^ (1 / 2 : ℂ) := by
    calc
      q ^ (-(1 / 2 : ℂ)) * q = q ^ (-(1 / 2 : ℂ)) * q ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = q ^ (-(1 / 2 : ℂ) + 1) := (Complex.cpow_add _ _ hq0).symm
      _ = q ^ (1 / 2 : ℂ) := by ring_nf
  have h1_half : 1 - q ^ (-(1 / 2 : ℂ)) = -(q ^ (-(1 / 2 : ℂ))) * (1 - q ^ (1 / 2 : ℂ)) := by
    have hmul : q ^ (-(1 / 2 : ℂ)) * q ^ (1 / 2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hq0]; simp
    linear_combination -hmul
  have hq_exp : q ^ (((n + 1 : ℕ) : ℂ) * (2 - ((n + 1 : ℕ) : ℂ)) / 2) * q ^ (-(1 / 2 : ℂ)) =
      q ^ (-((n : ℂ) ^ 2 / 2)) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1; push_cast; ring
  have hφ_split : φ ^ (((n + 1 : ℕ) : ℂ) / 2 - ((n + 1 : ℕ) : ℂ) ^ 2) =
      φ ^ (1 / 2 - 1 : ℂ) * φ ^ (-2 * (n : ℂ) ^ 2 - (n : ℂ) / 2) *
        φ ^ (2 * n.choose 2) := by
    have hch : 2 * ((n.choose 2 : ℕ) : ℂ) + (n : ℂ) = (n : ℂ) ^ 2 := by
      exact_mod_cast two_mul_choose_two_add n
    rw [← Complex.cpow_natCast φ (2 * n.choose 2), ← Complex.cpow_add _ _ hφ,
      ← Complex.cpow_add _ _ hφ]
    congr 1
    push_cast
    linear_combination -hch
  rw [genFibonomial_half_eq_qPochhammer hs ht hdisc (n + 1), stCatalan_eq_qPochhammer hs hdisc n,
    genFib_eq_sub_qPow_of_real hs hdisc (1 / 2 : ℂ)]
  change (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q (n + 1) / TauCeti.qPochhammer q q (n + 1)) *
      (-1 : ℂ) ^ (n + 1) * φ ^ (((n + 1 : ℕ) : ℂ) / 2 - ((n + 1 : ℕ) : ℂ) ^ 2) *
      q ^ (((n + 1 : ℕ) : ℂ) * (2 - ((n + 1 : ℕ) : ℂ)) / 2) =
    (-1 : ℂ) ^ n * (φ ^ (1 / 2 - 1 : ℂ) * (1 - q ^ (1 / 2 : ℂ)) / (1 - q)) *
      φ ^ (-2 * (n : ℂ) ^ 2 - (n : ℂ) / 2) * q ^ (-((n : ℂ) ^ 2 / 2)) *
      ((φ ^ (2 * n.choose 2) * (1 - q) *
          TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n *
          TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
          TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q (n + 1)) /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n))
  rw [hφ_split, pow_succ (-1 : ℂ) n, TauCeti.qPochhammer_succ', hmulq, h1_half]
  calc
    (-(q ^ (-(1 / 2 : ℂ))) * (1 - q ^ (1 / 2 : ℂ)) * TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n /
        TauCeti.qPochhammer q q (n + 1)) * ((-1 : ℂ) ^ n * -1) *
        (φ ^ (1 / 2 - 1 : ℂ) * φ ^ (-2 * (n : ℂ) ^ 2 - (n : ℂ) / 2) * φ ^ (2 * n.choose 2)) *
        q ^ (((n + 1 : ℕ) : ℂ) * (2 - ((n + 1 : ℕ) : ℂ)) / 2)
      = (-1 : ℂ) ^ n * (φ ^ (1 / 2 - 1 : ℂ) * (1 - q ^ (1 / 2 : ℂ)) / (1 - q)) *
          φ ^ (-2 * (n : ℂ) ^ 2 - (n : ℂ) / 2) *
          (q ^ (((n + 1 : ℕ) : ℂ) * (2 - ((n + 1 : ℕ) : ℂ)) / 2) * q ^ (-(1 / 2 : ℂ))) *
          ((φ ^ (2 * n.choose 2) * (1 - q) *
              TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n *
              TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
              TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q (n + 1)) /
            (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n)) := by
          field_simp [h1q, hqq_ne, hneg_half_ne, hneg_q_ne]
    _ = _ := by rw [hq_exp]

/-! ### Concrete evaluations and sharpness witnesses -/

/-- Non-vacuity witness for Fibonacci (`s = 1, t = 1`):
$\left\{\begin{smallmatrix}4\\2\end{smallmatrix}\right\}_{1,1} = 6$. -/
theorem fibonomial_one_one_four_two : fibonomial 1 1 4 2 = 6 := by
  have h := fibonomial_eq_fibFactorial_div_of_real (s := 1) (t := 1) (by norm_num) (by norm_num)
    (n := 4) (k := 2) (by decide)
  norm_num at h
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  rw [h, fibFactorial_def, fibFactorial_def]
  simp only [lucasU_one_neg_one_eq_fib]
  norm_num [Finset.prod_Icc_succ_top, hf2, hf3, hf4]

/-- Non-vacuity witness for Fibonacci (`s = 1, t = 1`): $C_{\{2\}} = 3$. -/
theorem stCatalan_one_one_two : stCatalan 1 1 2 = 3 := by
  have hf3 : Nat.fib 3 = 2 := by decide
  rw [stCatalan_def, fibonomial_one_one_four_two, lucasU_one_neg_one_eq_fib, hf3]
  norm_num

/-- Non-vacuity witness for `(s, t) = (3, -2)` (Mersenne sequence $U_n(3, 2) = 2^n - 1$):
$\left\{\begin{smallmatrix}4\\2\end{smallmatrix}\right\}_{3,-2} = 35$. -/
theorem fibonomial_three_neg_two_four_two : fibonomial 3 (-2) 4 2 = 35 := by
  have h := fibonomial_eq_fibFactorial_div_of_real (s := 3) (t := -2) (by norm_num) (by norm_num)
    (n := 4) (k := 2) (by decide)
  norm_num at h
  rw [h, fibFactorial_def, fibFactorial_def]
  have h2 : lucasU (3 : ℂ) 2 2 = 3 := by rw [lucasU_add_two]; norm_num
  have h3 : lucasU (3 : ℂ) 2 3 = 7 := by rw [lucasU_add_two, h2]; norm_num
  have h4 : lucasU (3 : ℂ) 2 4 = 15 := by rw [lucasU_add_two, h3, h2]; norm_num
  norm_num [Finset.prod_Icc_succ_top, h2, h3, h4]

/-- Non-vacuity witness for `(s, t) = (3, -2)`: $C_{\{2\}} = 5$. -/
theorem stCatalan_three_neg_two_two : stCatalan 3 (-2) 2 = 5 := by
  rw [stCatalan_def, fibonomial_three_neg_two_four_two]
  have h2 : lucasU (3 : ℂ) 2 2 = 3 := by rw [lucasU_add_two]; norm_num
  have h3 : lucasU (3 : ℂ) 2 3 = 7 := by rw [lucasU_add_two, h2]; norm_num
  rw [neg_neg, h3]
  norm_num

/-- Sharpness witness for $s^2 + 4 t \ne 0$ in `LucasSequence.genFib_natCast`: at
$(s, t) = (2, -1)$, $s^2 + 4 t = 0$ and $\{1\}_{2,-1} = 0 \ne 1 = U_1(2, 1)$. -/
theorem genFib_two_neg_one_one_ne_lucasU :
    genFib 2 (-1) 1 ≠ lucasU 2 (-(-1)) 1 := by
  have h0 : (2 : ℂ) ^ 2 + 4 * (-1) = 0 := by norm_num
  rw [genFib_def, fibConst_def, fibConstConj_def, h0]
  norm_num

/-- Sharpness witness for $s^2 + 4 t > 0$ in `LucasSequence.norm_fibRatio_lt_one_of_real`: at
$(s, t) = (2, -1)$, $s > 0$ and $s^2 + 4 t = 0$, giving $\lVert q \rVert = 1$. -/
theorem norm_fibRatio_two_neg_one : ‖fibRatio 2 (-1)‖ = 1 := by
  have h0 : (2 : ℂ) ^ 2 + 4 * (-1) = 0 := by norm_num
  rw [fibRatio_def, fibConst_def, fibConstConj_def, h0]
  norm_num

/-- Sharpness witness for $t \ne 0$ in `LucasSequence.genFibonomial_eq_qPochhammer`: at
$(s, t) = (1, 0)$, $\left\{\begin{smallmatrix}1\\1\end{smallmatrix}\right\}_{1,0} = 1$ whereas the
$q$-Pochhammer prefactor with $(-( \varphi^0 q^1 ))^1$ vanishes. -/
theorem genFibonomial_one_zero_one_one_ne :
    genFibonomial 1 0 1 1 ≠
      (TauCeti.qPochhammer (fibRatio 1 0 ^ (-1 : ℂ)) (fibRatio 1 0) 1 /
          TauCeti.qPochhammer (fibRatio 1 0) (fibRatio 1 0) 1) *
        (-(fibConst 1 0 ^ ((1 : ℂ) - 1) * fibRatio 1 0 ^ (1 : ℂ))) ^ 1 *
        (fibConst 1 0 ^ 2 * fibRatio 1 0) ^ (-(1 : ℕ).choose 2 : ℤ) := by
  have hdisc : (1 : ℂ) ^ 2 + 4 * 0 ≠ 0 := by norm_num
  rw [genFibonomial_one_of_ne hdisc, genFib_one_of_ne hdisc,
    fibRatio_def, fibConstConj_def, fibConst_def]
  norm_num

end LucasSequence
