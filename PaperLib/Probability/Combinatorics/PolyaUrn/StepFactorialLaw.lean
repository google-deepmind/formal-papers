module

public import PaperLib.Probability.ConvexOrder.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Real-Parameter Pólya–Eggenberger Urn Laws and Step Rising Factorials

This module formalizes step rising factorials, step rising factorial polynomials, real-parameter
Pólya–Eggenberger urn probability distributions and Borel laws (covering positive contagion, zero
Bernoulli/Bernstein step, and admissible negative depletion steps), and Koźniewska's partial
centered first-moment identity:

1. Step rising factorials `PaperLib.Polynomial.ascStepFactorial` over commutative semirings, left
   and right step recurrences, Pochhammer specializations ($h = 0, 1, -1$), and the
   Nörlund–Chu–Vandermonde binomial theorem `PaperLib.Polynomial.add_ascStepFactorial`.
2. Step rising factorial polynomials `PaperLib.Polynomial.ascStepPoly`, evaluation, degree bound
   $\le m - 1$, and top coefficient $a (m - 1)!$ (`PaperLib.Polynomial.coeff_pred_ascStepPoly`),
   together with real endpoint nonnegativity/positivity and step-parameter differentiation
   `PaperLib.Polynomial.hasDerivAt_ascStepFactorial_step`.
3. Admissible real-parameter Pólya–Eggenberger parameters
   `PaperLib.ProbabilityTheory.IsPolyaStepAdmissible`, unit-sum characterization on $[0, 1]$,
   point-mass weights `PaperLib.ProbabilityTheory.polyaStepProb`, Bernstein and boundary
   specializations, finite distributions and PMFs `PaperLib.ProbabilityTheory.polyaStepPMF`, and
   atomic Borel probability laws `PaperLib.ProbabilityTheory.polyaStepLaw`.
4. Cleared-denominator and normalized Koźniewska partial centered first-moment identities
   (`PaperLib.Polynomial.sum_centered_choose_ascStepFactorial`,
   `PaperLib.ProbabilityTheory.kozniewska_polyaStepProb`,
   `PaperLib.ProbabilityTheory.kozniewska_polyaStepProb_unit`), invariance of the expectation
   $\frac{n a}{a + b}$ across all admissible steps $c$, and explicit $n = 2$ convex-order and
   negative-mass sharpness witnesses.

## Main declarations

- `PaperLib.Polynomial.ascStepFactorial`, `PaperLib.Polynomial.add_ascStepFactorial`: step rising
  factorial $x^{[n, h]} = \prod_{j=0}^{n-1} (x + j h)$ and its Nörlund–Chu–Vandermonde binomial
  theorem.
- `PaperLib.Polynomial.ascStepPoly`, `PaperLib.Polynomial.natDegree_ascStepPoly_le`,
  `PaperLib.Polynomial.coeff_pred_ascStepPoly`: polynomial
  $Q_{a, m}(X) = \prod_{j=0}^{m-1} (a + j X)$ in the step parameter, its degree bound $\le m - 1$,
  and its degree-$(m - 1)$ coefficient $a (m - 1)!$.
- `PaperLib.Polynomial.ascStepFactorial_nonneg`, `PaperLib.Polynomial.ascStepFactorial_pos`,
  `PaperLib.Polynomial.hasDerivAt_ascStepFactorial_step`: real positivity criteria and
  step-parameter derivative formula.
- `PaperLib.ProbabilityTheory.IsPolyaStepAdmissible`, `PaperLib.ProbabilityTheory.polyaStepProb`,
  `PaperLib.ProbabilityTheory.polyaStepPMF`, `PaperLib.ProbabilityTheory.polyaStepLaw`:
  admissibility domain, Pólya–Eggenberger step weights, finite PMF, and atomic Borel probability
  measure on $\mathbb{R}$.
- `PaperLib.Polynomial.sum_centered_choose_ascStepFactorial`,
  `PaperLib.ProbabilityTheory.kozniewska_polyaStepProb`,
  `PaperLib.ProbabilityTheory.kozniewska_polyaStepProb_unit`,
  `PaperLib.ProbabilityTheory.sum_mul_polyaStepProb`,
  `PaperLib.ProbabilityTheory.integral_id_polyaStepLaw`: Koźniewska's partial centered
  first-moment identity and exact mean $\frac{n a}{a + b}$.

## References

* Diana Meleşteu, Mihai N. Pascu, Nicolae R. Pascu, *Convex ordering of P\'{o}lya random
  variables and monotonicity of the error estimate of Bernstein-Stancu operators*,
  arXiv:2201.05870 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal Polynomial

namespace PaperLib.Polynomial

/-! ### Step rising factorials and the Nörlund–Chu–Vandermonde identity -/

section StepFactorialSemiring

variable {R : Type*} [CommSemiring R]

/-- The step rising factorial $x^{[n, h]} = \prod_{j=0}^{n-1} (x + j h)$ of length $n$ with base
$x \in R$ and step $h \in R$ in a commutative semiring $R$. -/
def ascStepFactorial (x h : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (x + (j : R) * h)

/-- Definitional unfolding of `PaperLib.Polynomial.ascStepFactorial`. -/
theorem ascStepFactorial_def (x h : R) (n : ℕ) :
    ascStepFactorial x h n = ∏ j ∈ Finset.range n, (x + (j : R) * h) := by rfl

/-- At length $0$, the step rising factorial equals $1$. -/
@[simp, grind =]
theorem ascStepFactorial_zero (x h : R) : ascStepFactorial x h 0 = 1 := by
  simp [ascStepFactorial_def]

/-- At length $1$, the step rising factorial equals $x$. -/
@[simp, grind =]
theorem ascStepFactorial_one (x h : R) : ascStepFactorial x h 1 = x := by
  simp [ascStepFactorial_def]

/-- Right-factor recurrence $x^{[n + 1, h]} = x^{[n, h]} (x + n h)$. -/
theorem ascStepFactorial_succ (x h : R) (n : ℕ) :
    ascStepFactorial x h (n + 1) = ascStepFactorial x h n * (x + (n : R) * h) := by
  rw [ascStepFactorial_def, ascStepFactorial_def, Finset.prod_range_succ]

/-- Left-factor recurrence $x^{[n + 1, h]} = x (x + h)^{[n, h]}$. -/
theorem ascStepFactorial_succ_left (x h : R) (n : ℕ) :
    ascStepFactorial x h (n + 1) = x * ascStepFactorial (x + h) h n := by
  rw [ascStepFactorial_def, ascStepFactorial_def, Finset.prod_range_succ', Nat.cast_zero,
    zero_mul, add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast; ring

/-- Addition law $x^{[m + n, h]} = x^{[m, h]} (x + m h)^{[n, h]}$ for step rising factorials. -/
theorem ascStepFactorial_add (x h : R) (m n : ℕ) :
    ascStepFactorial x h (m + n) =
      ascStepFactorial x h m * ascStepFactorial (x + (m : R) * h) h n := by
  rw [ascStepFactorial_def, ascStepFactorial_def, ascStepFactorial_def, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast; ring

/-- With zero step $h = 0$, the step rising factorial reduces to the ordinary power $x^n$. -/
@[simp, grind =]
theorem ascStepFactorial_zero_right (x : R) (n : ℕ) : ascStepFactorial x 0 n = x ^ n := by
  simp [ascStepFactorial_def]

/-- With unit step $h = 1$, `PaperLib.Polynomial.ascStepFactorial` evaluates the rising Pochhammer
polynomial `ascPochhammer R n` at $x$. -/
theorem ascStepFactorial_one_right (x : R) (n : ℕ) :
    ascStepFactorial x 1 n = (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascStepFactorial_succ, ih, ascPochhammer_succ_eval, mul_one]

/-- At base $x = 0$, the step rising factorial equals $1$ if $n = 0$ and $0$ otherwise. -/
theorem ascStepFactorial_zero_left (h : R) (n : ℕ) :
    ascStepFactorial (0 : R) h n = if n = 0 then 1 else 0 := by
  rcases n with _ | n <;> simp [ascStepFactorial_succ_left]

/-- Any ring homomorphism $f : R \to+* S$ between commutative semirings preserves
`PaperLib.Polynomial.ascStepFactorial`. -/
theorem map_ascStepFactorial {S : Type*} [CommSemiring S] (f : R →+* S) (x h : R) (n : ℕ) :
    f (ascStepFactorial x h n) = ascStepFactorial (f x) (f h) n := by
  simp [ascStepFactorial_def]

/-- **Nörlund–Chu–Vandermonde binomial theorem** for step rising factorials over any commutative
semiring:
$(a + b)^{[n, h]} = \sum_{k = 0}^{n} \binom{n}{k} a^{[k, h]} b^{[n - k, h]}$. -/
theorem add_ascStepFactorial (a b h : R) (n : ℕ) :
    ascStepFactorial (a + b) h n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * ascStepFactorial a h k * ascStepFactorial b h (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F : ℕ → R := fun j ↦ ascStepFactorial a h j * ascStepFactorial b h (n + 1 - j)
    have hsplit : ascStepFactorial (a + b) h (n + 1) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * F (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * F k := by
      rw [ascStepFactorial_succ, ih, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : (n : R) = (k : R) + ((n - k : ℕ) : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
      have hlin : a + b + (n : R) * h = (a + (k : R) * h) + (b + ((n - k : ℕ) : R) * h) := by
        rw [hcast]; ring
      dsimp only [F]
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub hkn, ascStepFactorial_succ a h k,
        ascStepFactorial_succ b h (n - k), hlin]
      ring
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * F (k + 1) =
        (∑ k ∈ Finset.range n, (n.choose k : R) * F (k + 1)) + F (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * F k =
        F 0 + ∑ k ∈ Finset.range n, (n.choose (k + 1) : R) * F (k + 1) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]
    have hrhs : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * F k =
        F 0 + (∑ k ∈ Finset.range n,
          ((n.choose k : R) + (n.choose (k + 1) : R)) * F (k + 1)) + F (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
        add_comm (∑ k ∈ Finset.range n, _) (F 0)]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]
    have hsum_add : (∑ k ∈ Finset.range n, (n.choose k : R) * F (k + 1)) +
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : R) * F (k + 1)) =
        ∑ k ∈ Finset.range n, ((n.choose k : R) + (n.choose (k + 1) : R)) * F (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (add_mul _ _ _).symm
    have hgoal : (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * F (k + 1)) +
        (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * F k) =
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * F k := by
      rw [h1, h2, hrhs, ← hsum_add]; ring
    simpa only [F, mul_assoc] using hgoal

end StepFactorialSemiring

section StepFactorialRing

/-- Over a commutative ring $R$, the step rising factorial at $h = -1$ evaluates the falling
Pochhammer polynomial `descPochhammer R n` at $x$. -/
theorem ascStepFactorial_neg_one_right {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ascStepFactorial x (-1) n = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascStepFactorial_succ, ih, descPochhammer_succ_eval, mul_neg_one, sub_eq_add_neg]

/-- **Cleared-denominator Koźniewska polynomial identity**: over any commutative ring $R$, for all
$0 \le s \le n$ and $a, b, c \in R$,
$\sum_{k=0}^{s-1} (n a - k (a + b)) \binom{n}{k} a^{[k, c]} b^{[n - k, c]}
  = s \binom{n}{s} a^{[s, c]} b^{[n - s, c]} (b + (n - s) c)$. -/
theorem sum_centered_choose_ascStepFactorial {R : Type*} [CommRing R]
    {n s : ℕ} (hs : s ≤ n) (a b c : R) :
    ∑ k ∈ Finset.range s,
        ((n : R) * a - (k : R) * (a + b)) *
          ((n.choose k : R) * ascStepFactorial a c k * ascStepFactorial b c (n - k)) =
      (s : R) * ((n.choose s : R) * ascStepFactorial a c s * ascStepFactorial b c (n - s)) *
        (b + ((n - s : ℕ) : R) * c) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hs)]
    have hsn : ((n - s : ℕ) : R) + (s : R) = (n : R) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_succ_le hs)]
    have hchoose_nat : (s + 1) * n.choose (s + 1) = (n - s) * n.choose s := by
      rw [mul_comm, Nat.choose_succ_right_eq n s, mul_comm]
    have hchoose : ((s + 1 : ℕ) : R) * (n.choose (s + 1) : R) =
        ((n - s : ℕ) : R) * (n.choose s : R) := by
      rw [← Nat.cast_mul, hchoose_nat, Nat.cast_mul]
    have hsub_succ : n - s = n - (s + 1) + 1 := by omega
    calc (s : R) * ((n.choose s : R) * ascStepFactorial a c s * ascStepFactorial b c (n - s)) *
            (b + ((n - s : ℕ) : R) * c) +
          ((n : R) * a - (s : R) * (a + b)) *
            ((n.choose s : R) * ascStepFactorial a c s * ascStepFactorial b c (n - s))
        = (n.choose s : R) * ascStepFactorial a c s * ascStepFactorial b c (n - s) *
            ((s : R) * (b + ((n - s : ℕ) : R) * c) + (((n - s : ℕ) : R) + (s : R)) * a -
              (s : R) * (a + b)) := by
          rw [hsn]
          ring
      _ = (((n - s : ℕ) : R) * (n.choose s : R)) *
            (ascStepFactorial a c s * (a + (s : R) * c)) * ascStepFactorial b c (n - s) := by
          ring
      _ = (((s + 1 : ℕ) : R) * (n.choose (s + 1) : R)) * ascStepFactorial a c (s + 1) *
            (ascStepFactorial b c (n - (s + 1)) * (b + ((n - (s + 1) : ℕ) : R) * c)) := by
          rw [hchoose, ← ascStepFactorial_succ a c s, hsub_succ,
            ascStepFactorial_succ b c (n - (s + 1))]
      _ = ((s + 1 : ℕ) : R) *
            ((n.choose (s + 1) : R) * ascStepFactorial a c (s + 1) *
              ascStepFactorial b c (n - (s + 1))) *
            (b + ((n - (s + 1) : ℕ) : R) * c) := by
          ring

end StepFactorialRing

/-! ### Step rising factorial polynomials in the step parameter -/

section StepPolynomial

variable {R : Type*} [CommSemiring R]

/-- The step rising factorial polynomial $Q_{a, m}(X) = \prod_{j=0}^{m-1} (a + j X) \in R[X]$
regarded as a polynomial in the step parameter $X$. -/
noncomputable def ascStepPoly (a : R) (m : ℕ) : R[X] :=
  ∏ j ∈ Finset.range m, (C a + C (j : R) * X)

/-- Definitional unfolding of `PaperLib.Polynomial.ascStepPoly`. -/
theorem ascStepPoly_def (a : R) (m : ℕ) :
    ascStepPoly a m =
      ∏ j ∈ Finset.range m, (C a + C (j : R) * X) := by rfl

/-- At length $0$, `PaperLib.Polynomial.ascStepPoly` is $1$. -/
@[simp, grind =]
theorem ascStepPoly_zero (a : R) : ascStepPoly a 0 = 1 := by simp [ascStepPoly_def]

/-- At length $1$, `PaperLib.Polynomial.ascStepPoly` is the constant polynomial `C a`. -/
@[simp, grind =]
theorem ascStepPoly_one (a : R) : ascStepPoly a 1 = C a := by simp [ascStepPoly_def]

/-- Step recurrence $Q_{a, m + 1}(X) = Q_{a, m}(X) (a + m X)$ for
`PaperLib.Polynomial.ascStepPoly`. -/
theorem ascStepPoly_succ (a : R) (m : ℕ) :
    ascStepPoly a (m + 1) =
      ascStepPoly a m * (C a + C (m : R) * X) := by
  rw [ascStepPoly_def, ascStepPoly_def, Finset.prod_range_succ]

/-- Evaluating `PaperLib.Polynomial.ascStepPoly a m` at $c \in R$ recovers
`ascStepFactorial a c m`. -/
@[simp, grind =]
theorem eval_ascStepPoly (a c : R) (m : ℕ) :
    (ascStepPoly a m).eval c = ascStepFactorial a c m := by
  induction m with
  | zero => simp
  | succ m ih => simp [ascStepPoly_succ, ascStepFactorial_succ, ih]

/-- The constant coefficient of `PaperLib.Polynomial.ascStepPoly a m` is $a^m$. -/
@[simp]
theorem coeff_zero_ascStepPoly (a : R) (m : ℕ) : (ascStepPoly a m).coeff 0 = a ^ m := by
  rw [coeff_zero_eq_eval_zero, eval_ascStepPoly, ascStepFactorial_zero_right]

/-- The formal degree `natDegree` of `PaperLib.Polynomial.ascStepPoly a m` is at most $m - 1$
(since for $m \ge 1$ the $j = 0$ factor is constant `C a` and the remaining $m - 1$ factors are
affine). -/
theorem natDegree_ascStepPoly_le (a : R) (m : ℕ) :
    (ascStepPoly a m).natDegree ≤ m - 1 := by
  rcases m with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascStepPoly_succ]
      refine (natDegree_mul_le (p := ascStepPoly a (k + 1))
        (q := C a + C ((k + 1 : ℕ) : R) * X)).trans ?_
      have hlin : (C a + C ((k + 1 : ℕ) : R) * X).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ X).trans natDegree_X_le
      exact Nat.add_le_add ih hlin

/-- For $m \ge 1$ and $d > m - 1$, the degree-$d$ coefficient of
`PaperLib.Polynomial.ascStepPoly a m` vanishes. -/
theorem coeff_ascStepPoly_of_gt (a : R) {m d : ℕ} (hm : 1 ≤ m) (hd : m - 1 < d) :
    (ascStepPoly a m).coeff d = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_ascStepPoly_le a (k + 1)).trans_lt hd)

/-- For $m \ge 1$, the degree-$(m - 1)$ coefficient of `PaperLib.Polynomial.ascStepPoly a m` is
$a (m - 1)!$. -/
theorem coeff_pred_ascStepPoly (a : R) {m : ℕ} (hm : 1 ≤ m) :
    (ascStepPoly a m).coeff (m - 1) = a * ((m - 1).factorial : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : ascStepPoly a (k + 2) =
        ascStepPoly a (k + 1) * C a +
          (ascStepPoly a (k + 1) * C ((k + 1 : ℕ) : R)) * X := by
      rw [ascStepPoly_succ]
      ring
    rw [hexp, coeff_add, coeff_mul_C,
      coeff_ascStepPoly_of_gt a (Nat.le_add_left 1 k) (Nat.lt_succ_self k),
      zero_mul, zero_add, coeff_mul_X, coeff_mul_C, ih, Nat.factorial_succ]
    push_cast
    ring

end StepPolynomial

/-! ### Order and step-parameter derivative calculus on `ℝ` -/

section StepFactorialReal

/-- On $\mathbb{R}$, if the initial factor $x \ge 0$ and the final factor
$x + (n \ominus 1) c \ge 0$ are both nonnegative, then $x^{[n, c]} \ge 0$. -/
theorem ascStepFactorial_nonneg {x c : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hxn : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c) : 0 ≤ ascStepFactorial x c n := by
  rw [ascStepFactorial_def]
  refine Finset.prod_nonneg fun j hj ↦ ?_
  rcases le_or_gt 0 c with hc | hc
  · linarith [mul_nonneg (Nat.cast_nonneg j) hc]
  · have hjle : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    linarith [mul_le_mul_of_nonpos_right hjle hc.le]

/-- On $\mathbb{R}$, if the initial factor $x > 0$ and the final factor
$x + (n \ominus 1) c > 0$ are both strictly positive, then $x^{[n, c]} > 0$. -/
theorem ascStepFactorial_pos {x c : ℝ} {n : ℕ}
    (hx : 0 < x) (hxn : 0 < x + ((n - 1 : ℕ) : ℝ) * c) : 0 < ascStepFactorial x c n := by
  rw [ascStepFactorial_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  rcases le_or_gt 0 c with hc | hc
  · linarith [mul_nonneg (Nat.cast_nonneg j) hc]
  · have hjle : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    linarith [mul_le_mul_of_nonpos_right hjle hc.le]

/-- Continuity of the step rising factorial $c \mapsto x^{[n, c]}$ on $\mathbb{R}$. -/
theorem continuous_ascStepFactorial_step (x : ℝ) (n : ℕ) :
    Continuous fun c : ℝ ↦ ascStepFactorial x c n := by
  simpa only [eval_ascStepPoly] using (ascStepPoly x n).continuous

/-- Step-parameter derivative of `PaperLib.Polynomial.ascStepFactorial` on $\mathbb{R}$ when all
factors $x + j c$ ($0 \le j < n$) are nonzero:
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t = c} x^{[n, t]}
  = x^{[n, c]} \sum_{j = 0}^{n - 1} \frac{j}{x + j c}$. -/
theorem hasDerivAt_ascStepFactorial_step {x c : ℝ} {n : ℕ}
    (h : ∀ j < n, x + (j : ℝ) * c ≠ 0) :
    HasDerivAt (fun t ↦ ascStepFactorial x t n)
      (ascStepFactorial x c n * ∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c)) c := by
  induction n with
  | zero => simpa using hasDerivAt_const c (1 : ℝ)
  | succ n ih =>
    have hprev : ∀ j < n, x + (j : ℝ) * c ≠ 0 := fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hlin : HasDerivAt (fun t ↦ x + (n : ℝ) * t) (n : ℝ) c := by
      simpa using (HasDerivAt.const_mul (n : ℝ) (hasDerivAt_id c)).const_add x
    have hmul : HasDerivAt (fun t ↦ ascStepFactorial x t n * (x + (n : ℝ) * t))
        ((ascStepFactorial x c n * ∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c)) *
            (x + (n : ℝ) * c) + ascStepFactorial x c n * (n : ℝ)) c := (ih hprev).mul hlin
    have hfun : (fun t ↦ ascStepFactorial x t n * (x + (n : ℝ) * t)) =
        fun t ↦ ascStepFactorial x t (n + 1) :=
      _root_.funext fun t ↦ (ascStepFactorial_succ x t n).symm
    have hne : x + (n : ℝ) * c ≠ 0 := h n (Nat.lt_succ_self n)
    have hval : (ascStepFactorial x c n *
          ∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c)) * (x + (n : ℝ) * c) +
        ascStepFactorial x c n * (n : ℝ) =
        ascStepFactorial x c (n + 1) *
          ∑ j ∈ Finset.range (n + 1), (j : ℝ) / (x + (j : ℝ) * c) := by
      rw [ascStepFactorial_succ, Finset.sum_range_succ]
      have hcancel : (x + (n : ℝ) * c) * ((n : ℝ) / (x + (n : ℝ) * c)) = (n : ℝ) :=
        mul_div_cancel₀ (n : ℝ) hne
      calc (ascStepFactorial x c n *
              ∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c)) * (x + (n : ℝ) * c) +
            ascStepFactorial x c n * (n : ℝ)
          = ascStepFactorial x c n *
              ((x + (n : ℝ) * c) * ∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c) +
                (x + (n : ℝ) * c) * ((n : ℝ) / (x + (n : ℝ) * c))) := by
            rw [hcancel]
            ring
        _ = ascStepFactorial x c n * (x + (n : ℝ) * c) *
              ((∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c)) +
                (n : ℝ) / (x + (n : ℝ) * c)) := by
            ring
    rwa [hfun, hval] at hmul

/-- Evaluation of `deriv (fun t ↦ ascStepFactorial x t n) c` when every factor $x + j c$
($0 \le j < n$) is nonzero. -/
theorem deriv_ascStepFactorial_step {x c : ℝ} {n : ℕ}
    (h : ∀ j < n, x + (j : ℝ) * c ≠ 0) :
    deriv (fun t ↦ ascStepFactorial x t n) c =
      ascStepFactorial x c n * ∑ j ∈ Finset.range n, (j : ℝ) / (x + (j : ℝ) * c) :=
  (hasDerivAt_ascStepFactorial_step h).deriv

end StepFactorialReal

end PaperLib.Polynomial

namespace PaperLib.ProbabilityTheory

/-! ### Admissible real-parameter Pólya–Eggenberger urn laws -/

section AdmissibilityAndProb

/-- A real parameter quadruple $(n, a, b, c) \in \mathbb{N} \times \mathbb{R}^3$ is
**Pólya-step admissible** if $a \ge 0$, $b \ge 0$, $a + b > 0$, $a + (n \ominus 1) c \ge 0$, and
$b + (n \ominus 1) c \ge 0$, ensuring nonnegative urn counts across $n$ draws. -/
def IsPolyaStepAdmissible (n : ℕ) (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
    0 ≤ a + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ b + ((n - 1 : ℕ) : ℝ) * c

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPolyaStepAdmissible`. -/
lemma isPolyaStepAdmissible_def (n : ℕ) (a b c : ℝ) :
    IsPolyaStepAdmissible n a b c =
      (0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
        0 ≤ a + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ b + ((n - 1 : ℕ) : ℝ) * c) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPolyaStepAdmissible` via endpoint
nonnegativity and strictly positive initial total weight. -/
@[grind =]
lemma isPolyaStepAdmissible_iff {n : ℕ} {a b c : ℝ} :
    IsPolyaStepAdmissible n a b c ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
        0 ≤ a + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ b + ((n - 1 : ℕ) : ℝ) * c := Iff.rfl

/-- Nonnegativity $0 \le a$ of the first initial parameter under `IsPolyaStepAdmissible`. -/
lemma IsPolyaStepAdmissible.left_nonneg {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : 0 ≤ a := h.1

/-- Nonnegativity $0 \le b$ of the second initial parameter under `IsPolyaStepAdmissible`. -/
lemma IsPolyaStepAdmissible.right_nonneg {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : 0 ≤ b := h.2.1

/-- Strict positivity $0 < a + b$ of the total initial weight under `IsPolyaStepAdmissible`. -/
lemma IsPolyaStepAdmissible.add_pos {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : 0 < a + b := h.2.2.1

/-- Nonnegativity $0 \le a + (n \ominus 1) c$ of the final first-color weight under
`IsPolyaStepAdmissible`. -/
lemma IsPolyaStepAdmissible.left_end_nonneg {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : 0 ≤ a + ((n - 1 : ℕ) : ℝ) * c := h.2.2.2.1

/-- Nonnegativity $0 \le b + (n \ominus 1) c$ of the final second-color weight under
`IsPolyaStepAdmissible`. -/
lemma IsPolyaStepAdmissible.right_end_nonneg {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : 0 ≤ b + ((n - 1 : ℕ) : ℝ) * c := h.2.2.2.2

/-- Symmetry of `PaperLib.ProbabilityTheory.IsPolyaStepAdmissible` under exchanging $a$ and $b$. -/
lemma IsPolyaStepAdmissible.symm {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : IsPolyaStepAdmissible n b a c :=
  ⟨h.right_nonneg, h.left_nonneg, by linarith [h.add_pos],
    h.right_end_nonneg, h.left_end_nonneg⟩

/-- For $x \in [0, 1]$, $(n, x, 1 - x, c)$ is Pólya-step admissible if and only if both endpoint
weights $x + (n \ominus 1) c$ and $1 - x + (n \ominus 1) c$ are nonnegative. -/
theorem isPolyaStepAdmissible_unit_iff {n : ℕ} {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsPolyaStepAdmissible n x (1 - x) c ↔
      0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c := by
  rw [isPolyaStepAdmissible_iff]
  refine ⟨fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact ⟨hx.1, sub_nonneg.mpr hx.2, by linarith, h1, h2⟩

/-- For $n \ge 2$ and $x \in [0, 1]$, $(n, x, 1 - x, c)$ is Pólya-step admissible if and only if
$c \ge -\min(x, 1 - x) / (n - 1)$. -/
theorem isPolyaStepAdmissible_unit_iff_ge_neg_min_div {n : ℕ} (hn : 2 ≤ n) {x c : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsPolyaStepAdmissible n x (1 - x) c ↔ -min x (1 - x) / ((n : ℝ) - 1) ≤ c := by
  rw [isPolyaStepAdmissible_unit_iff hx]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  rw [hcast, div_le_iff₀ hpos]
  constructor
  · rintro ⟨h1, h2⟩
    have hm : -(((n : ℝ) - 1) * c) ≤ min x (1 - x) :=
      le_min (by linarith) (by linarith)
    linarith
  · intro h
    exact ⟨by linarith [min_le_left x (1 - x)], by linarith [min_le_right x (1 - x)]⟩

/-- Under `IsPolyaStepAdmissible n a b c`, the normalizing denominator $(a + b)^{[n, c]}$ is
strictly positive. -/
theorem ascStepFactorial_add_pos_of_admissible {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    0 < Polynomial.ascStepFactorial (a + b) c n :=
  Polynomial.ascStepFactorial_pos h.add_pos
    (by linarith [h.add_pos, h.left_end_nonneg, h.right_end_nonneg])

private lemma ascStepFactorial_nonneg_of_le {m n : ℕ} (hmn : m ≤ n) {u c : ℝ}
    (hu : 0 ≤ u) (hun : 0 ≤ u + ((n - 1 : ℕ) : ℝ) * c) :
    0 ≤ Polynomial.ascStepFactorial u c m := by
  refine Polynomial.ascStepFactorial_nonneg hu ?_
  rcases le_or_gt 0 c with hc | hc
  · linarith [mul_nonneg (Nat.cast_nonneg (m - 1)) hc]
  · have hmle : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right hmn 1)
    linarith [mul_le_mul_of_nonpos_right hmle hc.le]

/-- The Pólya–Eggenberger step probability weight
$p_{n, a, b, c}(k) = \frac{\binom{n}{k} a^{[k, c]} b^{[n - k, c]}}{(a + b)^{[n, c]}}$ of observing
$k$ draws of the first color in $n$ draws with initial weights $(a, b)$ and step $c$. -/
noncomputable def polyaStepProb (n : ℕ) (a b c : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * Polynomial.ascStepFactorial a c k *
    Polynomial.ascStepFactorial b c (n - k) /
    Polynomial.ascStepFactorial (a + b) c n

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.polyaStepProb`. -/
lemma polyaStepProb_def (n : ℕ) (a b c : ℝ) (k : ℕ) :
    polyaStepProb n a b c k =
      (n.choose k : ℝ) * Polynomial.ascStepFactorial a c k *
        Polynomial.ascStepFactorial b c (n - k) /
        Polynomial.ascStepFactorial (a + b) c n := by rfl

/-- For $k > n$, `PaperLib.ProbabilityTheory.polyaStepProb n a b c k` vanishes. -/
theorem polyaStepProb_of_gt {n : ℕ} {a b c : ℝ} {k : ℕ} (hk : n < k) :
    polyaStepProb n a b c k = 0 := by
  rw [polyaStepProb_def, Nat.choose_eq_zero_of_lt hk]; simp

/-- Algebraic normalization: whenever $(a + b)^{[n, c]} \ne 0$, the Pólya–Eggenberger weights
`polyaStepProb n a b c k` over $0 \le k \le n$ sum to $1$. -/
theorem sum_polyaStepProb_of_ne_zero {n : ℕ} {a b c : ℝ}
    (hden : Polynomial.ascStepFactorial (a + b) c n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), polyaStepProb n a b c k = 1 := by
  simp_rw [polyaStepProb_def]
  rw [← Finset.sum_div, ← Polynomial.add_ascStepFactorial a b c n, div_self hden]

/-- Under `IsPolyaStepAdmissible n a b c`, every weight `polyaStepProb n a b c k` is nonnegative. -/
theorem polyaStepProb_nonneg {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) (k : ℕ) :
    0 ≤ polyaStepProb n a b c k := by
  rcases le_or_gt k n with hkn | hkn
  · rw [polyaStepProb_def]
    refine div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) ?_)
      (ascStepFactorial_add_pos_of_admissible h).le
    · exact ascStepFactorial_nonneg_of_le hkn h.left_nonneg h.left_end_nonneg
    · exact ascStepFactorial_nonneg_of_le (Nat.sub_le n k) h.right_nonneg h.right_end_nonneg
  · rw [polyaStepProb_of_gt hkn]

/-- Under `IsPolyaStepAdmissible n a b c`, the weights `polyaStepProb n a b c k` over
$0 \le k \le n$ sum to $1$. -/
theorem sum_polyaStepProb {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    ∑ k ∈ Finset.range (n + 1), polyaStepProb n a b c k = 1 :=
  sum_polyaStepProb_of_ne_zero (ascStepFactorial_add_pos_of_admissible h).ne'

/-- Under `IsPolyaStepAdmissible n a b c`, every weight `polyaStepProb n a b c k` is at most $1$. -/
theorem polyaStepProb_le_one {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) (k : ℕ) :
    polyaStepProb n a b c k ≤ 1 := by
  rcases le_or_gt k n with hkn | hkn
  · rw [← sum_polyaStepProb h]
    exact Finset.single_le_sum (fun j _ ↦ polyaStepProb_nonneg h j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  · rw [polyaStepProb_of_gt hkn]; exact zero_le_one

/-- At zero step $c = 0$ and unit-sum parameters $(x, 1 - x)$, `polyaStepProb n x (1 - x) 0 k`
evaluates the Bernstein basis polynomial `bernsteinPolynomial ℝ n k` at $x$. -/
theorem polyaStepProb_zero_step_unit (n : ℕ) (x : ℝ) (k : ℕ) :
    polyaStepProb n x (1 - x) 0 k = (bernsteinPolynomial ℝ n k).eval x := by
  simp [polyaStepProb_def, bernsteinPolynomial]

/-- Left boundary specialization: when $a = 0$, $b > 0$, and $b + (n \ominus 1) c > 0$, all mass
concentrates at $k = 0$. -/
theorem polyaStepProb_zero_left_of_pos {n : ℕ} {b c : ℝ}
    (hb : 0 < b) (hbn : 0 < b + ((n - 1 : ℕ) : ℝ) * c) (k : ℕ) :
    polyaStepProb n 0 b c k = if k = 0 then 1 else 0 := by
  have hden : Polynomial.ascStepFactorial b c n ≠ 0 :=
    (Polynomial.ascStepFactorial_pos hb hbn).ne'
  rcases eq_or_ne k 0 with rfl | hk
  · simp [polyaStepProb_def, hden]
  · simp [polyaStepProb_def, Polynomial.ascStepFactorial_zero_left, hk]

/-- Right boundary specialization: when $a > 0$, $a + (n \ominus 1) c > 0$, and $b = 0$, all mass
concentrates at $k = n$. -/
theorem polyaStepProb_zero_right_of_pos {n : ℕ} {a c : ℝ}
    (ha : 0 < a) (han : 0 < a + ((n - 1 : ℕ) : ℝ) * c) (k : ℕ) :
    polyaStepProb n a 0 c k = if k = n then 1 else 0 := by
  have hden : Polynomial.ascStepFactorial a c n ≠ 0 :=
    (Polynomial.ascStepFactorial_pos ha han).ne'
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hsub : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [polyaStepProb_def, Polynomial.ascStepFactorial_zero_left, hsub, hlt.ne]
  · simp [polyaStepProb_def, hden]
  · simp [polyaStepProb_of_gt hgt, hgt.ne']

/-- Under `IsPolyaStepAdmissible n a b c`, the restriction of `polyaStepProb n a b c` to
`Fin (n + 1)` satisfies `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_polyaStepProb {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    IsProbDist (fun k : Fin (n + 1) ↦ polyaStepProb n a b c k) := by
  rw [isProbDist_iff, Fin.sum_univ_eq_sum_range]
  exact ⟨fun k ↦ polyaStepProb_nonneg h k, sum_polyaStepProb h⟩

/-- The probability mass function on `Fin (n + 1)` associated to an admissible Pólya–Eggenberger
step parameter quadruple $(n, a, b, c)$. -/
noncomputable def polyaStepPMF {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) : PMF (Fin (n + 1)) :=
  (isProbDist_polyaStepProb h).toPMF

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.polyaStepPMF`. -/
lemma polyaStepPMF_def {n : ℕ} {a b c : ℝ} (h : IsPolyaStepAdmissible n a b c) :
    polyaStepPMF h = (isProbDist_polyaStepProb h).toPMF := by rfl

/-- Evaluating `PaperLib.ProbabilityTheory.polyaStepPMF h` at `k : Fin (n + 1)` yields
`ENNReal.ofReal (polyaStepProb n a b c k)`. -/
@[simp, grind =]
lemma polyaStepPMF_apply {n : ℕ} {a b c : ℝ} (h : IsPolyaStepAdmissible n a b c)
    (k : Fin (n + 1)) : polyaStepPMF h k = ENNReal.ofReal (polyaStepProb n a b c k) := by
  rw [polyaStepPMF_def, IsProbDist.toPMF_apply]

/-- Taking `ENNReal.toReal` of `polyaStepPMF h k` recovers `polyaStepProb n a b c k`. -/
@[grind =]
lemma toReal_polyaStepPMF_apply {n : ℕ} {a b c : ℝ} (h : IsPolyaStepAdmissible n a b c)
    (k : Fin (n + 1)) : (polyaStepPMF h k).toReal = polyaStepProb n a b c k :=
  (isProbDist_polyaStepProb h).toReal_toPMF_apply k

end AdmissibilityAndProb

/-! ### Atomic Borel law `polyaStepLaw` on `ℝ` -/

section PolyaStepLaw

/-- The atomic Borel measure $\mu_{n, a, b, c} = \sum_{k=0}^{n} \mathrm{ofReal}(p_{n,a,b,c}(k))
\delta_k$ on $\mathbb{R}$ associated to the Pólya–Eggenberger step parameters $(n, a, b, c)$. -/
noncomputable def polyaStepLaw (n : ℕ) (a b c : ℝ) : Measure ℝ :=
  ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (polyaStepProb n a b c k) • Measure.dirac (k : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.polyaStepLaw`. -/
lemma polyaStepLaw_def (n : ℕ) (a b c : ℝ) :
    polyaStepLaw n a b c =
      ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal (polyaStepProb n a b c k) • Measure.dirac (k : ℝ) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.polyaStepLaw` on a measurable set
$s \subseteq \mathbb{R}$. -/
@[simp, grind =]
lemma polyaStepLaw_apply (n : ℕ) (a b c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    polyaStepLaw n a b c s =
      ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal (polyaStepProb n a b c k) * s.indicator 1 (k : ℝ) := by
  simp [polyaStepLaw_def, Measure.dirac_apply' _ hs]

/-- Under `IsPolyaStepAdmissible n a b c`, `polyaStepLaw n a b c` is a Borel probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_polyaStepLaw {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    IsProbabilityMeasure (polyaStepLaw n a b c) := by
  refine ⟨?_⟩
  rw [polyaStepLaw_apply n a b c MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ polyaStepProb_nonneg h k,
    sum_polyaStepProb h, ENNReal.ofReal_one]

private lemma integrable_finset_range_dirac {E : Type*} [NormedAddCommGroup E]
    (m : ℕ) (w : ℕ → ℝ) (f : ℝ → E) :
    Integrable f (∑ k ∈ Finset.range m, ENNReal.ofReal (w k) • Measure.dirac (k : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact ih.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_finset_range_dirac (m : ℕ) {w : ℕ → ℝ} (hw : ∀ k < m, 0 ≤ w k)
    (f : ℝ → ℝ) :
    ∫ y, f y ∂(∑ k ∈ Finset.range m, ENNReal.ofReal (w k) • Measure.dirac (k : ℝ)) =
      ∑ k ∈ Finset.range m, w k * f (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      integral_add_measure (integrable_finset_range_dirac m w f)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      ih (fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)),
      integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hw m (Nat.lt_succ_self m))]

/-- Every function $f : \mathbb{R} \to E$ into a normed additive group $E$ is Bochner integrable
under `polyaStepLaw n a b c`. -/
theorem integrable_polyaStepLaw {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (a b c : ℝ) (f : ℝ → E) :
    Integrable f (polyaStepLaw n a b c) :=
  integrable_finset_range_dirac (n + 1) (polyaStepProb n a b c) f

/-- Under `IsPolyaStepAdmissible n a b c`, `polyaStepLaw n a b c` has a finite first moment. -/
theorem hasFiniteFirstMoment_polyaStepLaw {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    HasFiniteFirstMoment (polyaStepLaw n a b c) :=
  hasFiniteFirstMoment_iff.mpr
    ⟨isProbabilityMeasure_polyaStepLaw h, integrable_polyaStepLaw n a b c id⟩

/-- Under `IsPolyaStepAdmissible n a b c`, the Bochner integral of any $f : \mathbb{R} \to
\mathbb{R}$ against `polyaStepLaw n a b c` equals
$\sum_{k=0}^{n} p_{n, a, b, c}(k)\, f(k)$. -/
theorem integral_polyaStepLaw {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) (f : ℝ → ℝ) :
    ∫ y, f y ∂(polyaStepLaw n a b c) =
      ∑ k ∈ Finset.range (n + 1), polyaStepProb n a b c k * f (k : ℝ) :=
  integral_finset_range_dirac (n + 1) (fun k _ ↦ polyaStepProb_nonneg h k) f

end PolyaStepLaw

/-! ### Koźniewska's partial centered first-moment identity and exact mean -/

section KozniewskaAndMoments

/-- **Koźniewska's partial centered first-moment identity**: for $0 \le s \le n$ and real
parameters $(a, b, c)$ with $a + b \ne 0$ and $(a + b)^{[n, c]} \ne 0$,
$\sum_{k=0}^{s-1} \left(\frac{n a}{a + b} - k\right) p_{n,a,b,c}(k)
  = \frac{s\, p_{n,a,b,c}(s)\, (b + (n - s) c)}{a + b}$. -/
theorem kozniewska_polyaStepProb {n s : ℕ} (hs : s ≤ n) {a b c : ℝ}
    (hab : a + b ≠ 0) (hden : Polynomial.ascStepFactorial (a + b) c n ≠ 0) :
    ∑ k ∈ Finset.range s, ((n : ℝ) * a / (a + b) - (k : ℝ)) * polyaStepProb n a b c k =
      (s : ℝ) * polyaStepProb n a b c s * (b + ((n - s : ℕ) : ℝ) * c) / (a + b) := by
  refine mul_right_cancel₀ (mul_ne_zero hab hden) ?_
  have hlhs : (∑ k ∈ Finset.range s,
        ((n : ℝ) * a / (a + b) - (k : ℝ)) * polyaStepProb n a b c k) *
        ((a + b) * Polynomial.ascStepFactorial (a + b) c n) =
      ∑ k ∈ Finset.range s,
        ((n : ℝ) * a - (k : ℝ) * (a + b)) *
          ((n.choose k : ℝ) * Polynomial.ascStepFactorial a c k *
            Polynomial.ascStepFactorial b c (n - k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_den : polyaStepProb n a b c k * Polynomial.ascStepFactorial (a + b) c n =
        (n.choose k : ℝ) * Polynomial.ascStepFactorial a c k *
          Polynomial.ascStepFactorial b c (n - k) := by
      rw [polyaStepProb_def, div_mul_cancel₀ _ hden]
    have hk_ab : ((n : ℝ) * a / (a + b) - (k : ℝ)) * (a + b) =
        (n : ℝ) * a - (k : ℝ) * (a + b) := by rw [sub_mul, div_mul_cancel₀ _ hab]
    calc ((n : ℝ) * a / (a + b) - (k : ℝ)) * polyaStepProb n a b c k *
            ((a + b) * Polynomial.ascStepFactorial (a + b) c n)
        = (((n : ℝ) * a / (a + b) - (k : ℝ)) * (a + b)) *
            (polyaStepProb n a b c k * Polynomial.ascStepFactorial (a + b) c n) := by ring
      _ = ((n : ℝ) * a - (k : ℝ) * (a + b)) *
            ((n.choose k : ℝ) * Polynomial.ascStepFactorial a c k *
              Polynomial.ascStepFactorial b c (n - k)) := by rw [hk_ab, hk_den]
  have hs_den : polyaStepProb n a b c s * Polynomial.ascStepFactorial (a + b) c n =
      (n.choose s : ℝ) * Polynomial.ascStepFactorial a c s *
        Polynomial.ascStepFactorial b c (n - s) := by
    rw [polyaStepProb_def, div_mul_cancel₀ _ hden]
  have hrhs : (s : ℝ) * polyaStepProb n a b c s * (b + ((n - s : ℕ) : ℝ) * c) / (a + b) *
        ((a + b) * Polynomial.ascStepFactorial (a + b) c n) =
      (s : ℝ) * ((n.choose s : ℝ) * Polynomial.ascStepFactorial a c s *
        Polynomial.ascStepFactorial b c (n - s)) * (b + ((n - s : ℕ) : ℝ) * c) := by
    have h1 : (s : ℝ) * polyaStepProb n a b c s * (b + ((n - s : ℕ) : ℝ) * c) / (a + b) *
        (a + b) = (s : ℝ) * polyaStepProb n a b c s * (b + ((n - s : ℕ) : ℝ) * c) :=
      div_mul_cancel₀ _ hab
    calc (s : ℝ) * polyaStepProb n a b c s * (b + ((n - s : ℕ) : ℝ) * c) / (a + b) *
            ((a + b) * Polynomial.ascStepFactorial (a + b) c n)
        = ((s : ℝ) * polyaStepProb n a b c s * (b + ((n - s : ℕ) : ℝ) * c) / (a + b) * (a + b)) *
            Polynomial.ascStepFactorial (a + b) c n := by ring
      _ = (s : ℝ) * (polyaStepProb n a b c s * Polynomial.ascStepFactorial (a + b) c n) *
            (b + ((n - s : ℕ) : ℝ) * c) := by rw [h1]; ring
      _ = (s : ℝ) * ((n.choose s : ℝ) * Polynomial.ascStepFactorial a c s *
            Polynomial.ascStepFactorial b c (n - s)) * (b + ((n - s : ℕ) : ℝ) * c) := by
          rw [hs_den]
  rw [hlhs, hrhs]
  exact Polynomial.sum_centered_choose_ascStepFactorial hs a b c

/-- Unit-sum specialization of **Koźniewska's partial centered first-moment identity**: for
$0 \le s \le n$ and $x, c \in \mathbb{R}$ with $1^{[n, c]} \ne 0$,
$\sum_{k=0}^{s-1} (n x - k)\, p_{n, x, 1 - x, c}(k)
  = s\, p_{n, x, 1 - x, c}(s)\, (1 - x + (n - s) c)$. -/
theorem kozniewska_polyaStepProb_unit {n s : ℕ} (hs : s ≤ n) {x c : ℝ}
    (hden : Polynomial.ascStepFactorial 1 c n ≠ 0) :
    ∑ k ∈ Finset.range s, ((n : ℝ) * x - (k : ℝ)) * polyaStepProb n x (1 - x) c k =
      (s : ℝ) * polyaStepProb n x (1 - x) c s * (1 - x + ((n - s : ℕ) : ℝ) * c) := by
  have hab : x + (1 - x) ≠ 0 := by norm_num
  have hden' : Polynomial.ascStepFactorial (x + (1 - x)) c n ≠ 0 := by rwa [add_sub_cancel]
  simpa only [add_sub_cancel, div_one] using kozniewska_polyaStepProb hs hab hden'

/-- Whenever $a + b \ne 0$ and $(a + b)^{[n, c]} \ne 0$, the full centered first-moment sum of
`polyaStepProb n a b c` over $0 \le k \le n$ equals $0$. -/
theorem sum_centered_polyaStepProb_eq_zero {n : ℕ} {a b c : ℝ}
    (hab : a + b ≠ 0) (hden : Polynomial.ascStepFactorial (a + b) c n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      ((n : ℝ) * a / (a + b) - (k : ℝ)) * polyaStepProb n a b c k = 0 := by
  rw [Finset.sum_range_succ, kozniewska_polyaStepProb le_rfl hab hden]
  simp only [tsub_self, Nat.cast_zero, zero_mul, add_zero]
  have hterm : (n : ℝ) * a / (a + b) - (n : ℝ) = -((n : ℝ) * b) / (a + b) := by
    rw [div_sub' hab]; congr 1; ring
  rw [hterm]; ring

/-- Under `IsPolyaStepAdmissible n a b c`, the first moment
$\sum_{k=0}^{n} k\, p_{n, a, b, c}(k)$ equals $\frac{n a}{a + b}$, independently of the step $c$. -/
theorem sum_mul_polyaStepProb {n : ℕ} {a b c : ℝ} (h : IsPolyaStepAdmissible n a b c) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * polyaStepProb n a b c k = (n : ℝ) * a / (a + b) := by
  have hzero := sum_centered_polyaStepProb_eq_zero h.add_pos.ne'
    (ascStepFactorial_add_pos_of_admissible h).ne'
  have hexp : ∑ k ∈ Finset.range (n + 1),
      ((n : ℝ) * a / (a + b) - (k : ℝ)) * polyaStepProb n a b c k =
      ((n : ℝ) * a / (a + b)) * (∑ k ∈ Finset.range (n + 1), polyaStepProb n a b c k) -
        ∑ k ∈ Finset.range (n + 1), (k : ℝ) * polyaStepProb n a b c k := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, sum_polyaStepProb h, mul_one, sub_eq_zero] at hzero
  exact hzero.symm

/-- Under `IsPolyaStepAdmissible n a b c`, the expectation (Bochner barycenter) of
`polyaStepLaw n a b c` equals $\frac{n a}{a + b}$. -/
theorem integral_id_polyaStepLaw {n : ℕ} {a b c : ℝ}
    (h : IsPolyaStepAdmissible n a b c) :
    ∫ y, y ∂(polyaStepLaw n a b c) = (n : ℝ) * a / (a + b) := by
  rw [integral_polyaStepLaw h (fun y ↦ y)]
  simpa only [mul_comm] using sum_mul_polyaStepProb h

end KozniewskaAndMoments

/-! ### Non-vacuity, convex-order separation, and negative-step sharpness witnesses -/

section Witnesses

/-- Admissible negative-step witness at the extreme threshold
$(n, a, b, c) = (2, \frac{1}{2}, \frac{1}{2}, -\frac{1}{2})$. -/
theorem isPolyaStepAdmissible_two_half_neg_half :
    IsPolyaStepAdmissible 2 (1 / 2) (1 / 2) (-1 / 2) := by
  rw [isPolyaStepAdmissible_iff]; norm_num

/-- Admissible positive-contagion witness at
$(n, a, b, c) = (2, \frac{1}{2}, \frac{1}{2}, 1)$. -/
theorem isPolyaStepAdmissible_two_half_one :
    IsPolyaStepAdmissible 2 (1 / 2) (1 / 2) 1 := by
  rw [isPolyaStepAdmissible_iff]; norm_num

/-- At the negative-step boundary $(2, \frac{1}{2}, \frac{1}{2}, -\frac{1}{2})$,
`polyaStepLaw` collapses to the deterministic Dirac measure at $1$. -/
theorem polyaStepLaw_two_half_neg_half :
    polyaStepLaw 2 (1 / 2) (1 / 2) (-1 / 2) = Measure.dirac 1 := by
  rw [polyaStepLaw_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp0 : polyaStepProb 2 (1 / 2) (1 / 2) (-1 / 2) 0 = 0 := by
    norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]
  have hp1 : polyaStepProb 2 (1 / 2) (1 / 2) (-1 / 2) 1 = 1 := by
    norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]
  have hp2 : polyaStepProb 2 (1 / 2) (1 / 2) (-1 / 2) 2 = 0 := by
    norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]
  rw [hp0, hp1, hp2]; simp

/-- Convex-order comparison at $n = 2$: the extreme negative-step law
`polyaStepLaw 2 (1 / 2) (1 / 2) (-1 / 2)` precedes the positive-contagion law
`polyaStepLaw 2 (1 / 2) (1 / 2) 1` in `ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_polyaStepLaw_two_half_neg_half_one :
    ConvexOrder
      (polyaStepLaw 2 (1 / 2) (1 / 2) (-1 / 2))
      (polyaStepLaw 2 (1 / 2) (1 / 2) 1) := by
  rw [polyaStepLaw_two_half_neg_half]
  refine convexOrder_dirac_of_integral_id_eq
    (hasFiniteFirstMoment_polyaStepLaw isPolyaStepAdmissible_two_half_one) ?_
  rw [integral_id_polyaStepLaw isPolyaStepAdmissible_two_half_one]; norm_num

/-- Strictness of convex-order dispersion at $n = 2$: the positive-contagion law
`polyaStepLaw 2 (1 / 2) (1 / 2) 1` does not precede
`polyaStepLaw 2 (1 / 2) (1 / 2) (-1 / 2)` in `ProbabilityTheory.ConvexOrder`. -/
theorem not_convexOrder_polyaStepLaw_two_half_one_neg_half :
    ¬ ConvexOrder
      (polyaStepLaw 2 (1 / 2) (1 / 2) 1)
      (polyaStepLaw 2 (1 / 2) (1 / 2) (-1 / 2)) := by
  intro hcx
  have hconv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
  have hle := hcx.integral_le hconv (continuous_pow 2)
    (integrable_polyaStepLaw 2 (1 / 2) (1 / 2) 1 _)
    (integrable_polyaStepLaw 2 (1 / 2) (1 / 2) (-1 / 2) _)
  rw [integral_polyaStepLaw isPolyaStepAdmissible_two_half_one,
    integral_polyaStepLaw isPolyaStepAdmissible_two_half_neg_half] at hle
  norm_num [Finset.sum_range_succ, polyaStepProb_def, Polynomial.ascStepFactorial_def,
    Finset.prod_range_succ] at hle

/-- Beyond the negative-step threshold at $(n, a, b, c) = (2, \frac{1}{2}, \frac{1}{2}, -1)$,
`IsPolyaStepAdmissible` fails. -/
theorem not_isPolyaStepAdmissible_two_half_neg_one :
    ¬ IsPolyaStepAdmissible 2 (1 / 2) (1 / 2) (-1) := by
  rw [isPolyaStepAdmissible_iff]; norm_num

/-- At $(n, a, b, c) = (2, \frac{1}{2}, \frac{1}{2}, -1)$, the normalizing denominator
$(a + b)^{[2, -1]} = 0$ vanishes and `polyaStepProb` fails to be a probability distribution on
`Fin 3`. -/
theorem not_isProbDist_polyaStepProb_two_half_neg_one :
    ¬ IsProbDist (fun k : Fin 3 ↦ polyaStepProb 2 (1 / 2) (1 / 2) (-1) k) := by
  rw [isProbDist_iff, Fin.sum_univ_three]
  norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]

/-- Signed quasi-probability witness: at
$(n, a, b, c) = (2, \frac{1}{2}, \frac{1}{2}, -\frac{3}{4})$ the normalizing denominator is
nonzero, yet `polyaStepProb 2 (1 / 2) (1 / 2) (-3 / 4) 0 = -1 / 2` is strictly negative. -/
theorem polyaStepProb_two_half_neg_three_quarters_zero_lt_zero :
    polyaStepProb 2 (1 / 2) (1 / 2) (-3 / 4) 0 < 0 := by
  norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]

/-- Negative-mass witness at step $c = -1$: for $(n, a, b, c) = (2, \frac{1}{2}, 2, -1)$,
`polyaStepProb 2 (1 / 2) 2 (-1) 2 = -1 / 15` is strictly negative because
$a + c = -\frac{1}{2} < 0$. -/
theorem polyaStepProb_two_half_two_neg_one_two_lt_zero :
    polyaStepProb 2 (1 / 2) 2 (-1) 2 < 0 := by
  norm_num [polyaStepProb_def, Polynomial.ascStepFactorial_def, Finset.prod_range_succ]

end Witnesses

end PaperLib.ProbabilityTheory
