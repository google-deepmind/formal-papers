module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Algebra.Polynomial.Taylor

/-!
# Polynomial Iterates, Taylor Congruences, and Quadratic Perturbation Iteration

This module formalizes polynomial composition iterates $P^{[k]}$, first- and second-order Taylor
expansions of polynomials over semirings and commutative rings via Hasse derivatives, chain rules
for first and second formal derivatives of polynomial compositions and iterates, affine step
iteration and geometric-sum congruences modulo $\pi$ and $\pi^2$, the Desjardins–Zieve quadratic
perturbation iteration formula modulo $\pi^3$, and the sum-of-squares identity and prime
divisibility criteria needed for $p$-adic polynomial dynamics.

## Main declarations
- `Polynomial.polyIterate`: the $k$-th polynomial composition iterate
  $P^{[k]} = (Q \mapsto P \circ Q)^{[k]}(X)$, with evaluation bridges `Polynomial.eval_polyIterate`,
  `Polynomial.aeval_polyIterate`, and degree formula `Polynomial.natDegree_polyIterate`.
- `Polynomial.exists_eval_add_eq_taylor_one`, `Polynomial.exists_eval_add_eq_taylor_two`,
  `Polynomial.eval_add_mul_sub_mem_span_sq`,
  `Polynomial.eval_add_mul_sub_hasseDeriv_two_mem_span_cube`,
  `Polynomial.two_mul_eval_add_mul_sub_mem_span_cube`: first- and second-order polynomial Taylor
  expansions via `Polynomial.hasseDeriv` and congruences modulo $(\pi^2)$ and $(\pi^3)$.
- `Polynomial.eval_derivative_polyIterate`, `Polynomial.derivative_derivative_comp`,
  `Polynomial.eval_derivative_derivative_comp`: chain rules for first and second derivatives of
  polynomial compositions and iterates.
- `Polynomial.affineStep`, `Polynomial.quadPerturbSum`, `Polynomial.HasQuadraticPerturbation`:
  affine step iteration, the Desjardins–Zieve quadratic perturbation sum $Q_i(\alpha)$, and the
  quadratic perturbation congruence modulo $(\pi^3)$.
- `Polynomial.HasQuadraticPerturbation.iterate_zero_sub_quadPerturbSum_mem_span_cube`,
  `Polynomial.HasQuadraticPerturbation.iterate_prime_zero_sub_mem_span_cube_of_ge_five`,
  `Polynomial.HasQuadraticPerturbation.iterate_three_zero_sub_three_sq_mul_sub_mem_span_cube`:
  Desjardins–Zieve iteration formulas modulo $(\pi^3)$ and prime-order reductions for $p \ge 5$ and
  $p = 3$.

## Source correspondence
- Section: `Polynomial.polyIterate`,
  `Polynomial.affineStep`, `Polynomial.quadPerturbSum`, `Polynomial.HasQuadraticPerturbation`
- Definition: `Polynomial.polyIterate`,
  `Polynomial.polyIterate_def`
- Lemma: `Polynomial.polyIterate_zero`,
  `Polynomial.polyIterate_one`, `Polynomial.polyIterate_succ`, `Polynomial.polyIterate_two`,
  `Polynomial.polyIterate_three`, `Polynomial.polyIterate_eq_iterate_comp`,
  `Polynomial.natDegree_polyIterate`, `Polynomial.comp_polyIterate`,
  `Polynomial.polyIterate_succ_right`, `Polynomial.polyIterate_add`, `Polynomial.polyIterate_mul`,
  `Polynomial.eval_polyIterate`, `Polynomial.aeval_polyIterate`
- Proposition: `Polynomial.exists_eval_add_eq_taylor_one`,
  `Polynomial.eval_add_mul_sub_mem_span_sq`, `Polynomial.two_mul_hasseDeriv_two`,
  `Polynomial.two_mul_eval_hasseDeriv_two`, `Polynomial.two_dvd_eval_derivative_derivative`,
  `Polynomial.exists_eval_add_eq_taylor_two`,
  `Polynomial.eval_add_mul_sub_hasseDeriv_two_mem_span_cube`,
  `Polynomial.eval_add_mul_sub_mem_span_cube_of_eq_hasseDeriv_two`,
  `Polynomial.eval_add_mul_sub_mem_span_cube_of_mul_two_eq`,
  `Polynomial.two_mul_eval_add_mul_sub_mem_span_cube`
- Proposition: `Polynomial.eval_derivative_polyIterate`,
  `Polynomial.derivative_derivative_comp`, `Polynomial.eval_derivative_derivative_comp`,
  `Polynomial.eval_derivative_derivative_polyIterate_two`,
  `Polynomial.eval_derivative_derivative_polyIterate_three`
- Lemma: `Polynomial.affineStep`, `Polynomial.affineStep_def`,
  `Polynomial.affineStep_apply`, `Polynomial.affineStep_iterate`,
  `Polynomial.affineStep_iterate_zero`, `Ideal.pow_sub_one_mem_span`,
  `Ideal.sum_pow_sub_natCast_mem_span`, `Ideal.one_add_mul_pow_sub_mem_span_sq`,
  `Ideal.sum_pow_sub_natCast_add_choose_two_mem_span_sq`,
  `Ideal.sum_pow_sub_natCast_mem_span_sq_of_odd`, `Ideal.sum_pow_two_sub_two_mem_span_sq`
- Theorem: `Polynomial.quadPerturbSum`,
  `Polynomial.quadPerturbSum_def`, `Polynomial.quadPerturbSum_zero`,
  `Polynomial.quadPerturbSum_one`, `Polynomial.quadPerturbSum_succ`,
  `Polynomial.HasQuadraticPerturbation`, `Polynomial.hasQuadraticPerturbation_def`,
  `Polynomial.hasQuadraticPerturbation_iff`,
  `Polynomial.HasQuadraticPerturbation.of_poly_hasseDeriv_two`,
  `Polynomial.hasQuadraticPerturbation_cubic_int`, `Polynomial.exists_hasQuadraticPerturbation`,
  `Polynomial.not_hasQuadraticPerturbation_const_one`,
  `Polynomial.exists_not_hasQuadraticPerturbation`,
  `Polynomial.HasQuadraticPerturbation.iterate_zero_sub_quadPerturbSum_mem_span_cube`,
  `Polynomial.HasQuadraticPerturbation.iterate_zero_sub_mem_span_cube`,
  `Polynomial.HasQuadraticPerturbation.iterate_zero_sub_mem_span_sq`,
  `Polynomial.HasQuadraticPerturbation.dvd_iterate_zero`
- Proposition: `Nat.six_mul_sum_range_add_one_sq_nat`,
  `Nat.six_mul_sum_range_add_one_sq`, `Nat.six_mul_sum_range_sub_one_add_one_sq`,
  `Polynomial.quadPerturbSum_sub_sum_sq_mem_span`, `Nat.six_dvd_pred_mul_mul_two_mul_sub_one`,
  `Nat.prime_dvd_sum_range_sub_one_sq_nat`, `Nat.natCast_dvd_sum_range_sub_one_sq_int`,
  `Nat.natCast_dvd_pred_mul_mul_two_mul_sub_one_div_six`,
  `Ideal.sum_range_sub_one_sq_mem_span_natCast`, `Ideal.sum_range_sub_one_sq_mem_span_padicInt`,
  `Nat.sum_range_two_add_one_sq`,
  `Polynomial.HasQuadraticPerturbation.iterate_prime_zero_sub_mem_span_cube_of_ge_five`,
  `Polynomial.HasQuadraticPerturbation.iterate_three_zero_sub_mem_span_cube`,
  `Polynomial.HasQuadraticPerturbation.iterate_three_zero_sub_three_sq_mul_sub_mem_span_cube`
-/

@[expose] public section

section PolynomialIterateSemiring

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Let $R$ be a semiring and let $P \in R[X]$. The $k$-th polynomial composition iterate
$P^{[k]} \in R[X]$ is defined by $P^{[k]} := (Q \mapsto P \circ Q)^{[k]}(X)$. -/
noncomputable def polyIterate (P : R[X]) (k : ℕ) : R[X] :=
  (fun Q ↦ P.comp Q)^[k] X

/-- Definitional unfolding of `Polynomial.polyIterate`. -/
lemma polyIterate_def (P : R[X]) (k : ℕ) :
    P.polyIterate k = (fun Q ↦ P.comp Q)^[k] X :=
  rfl

/-- The $0$-th polynomial iterate of $P \in R[X]$ is the indeterminate $X$. -/
@[simp, grind =]
lemma polyIterate_zero (P : R[X]) : P.polyIterate 0 = X :=
  rfl

/-- The $1$-st polynomial iterate of $P \in R[X]$ is $P$ itself. -/
@[simp]
lemma polyIterate_one (P : R[X]) : P.polyIterate 1 = P := by
  rw [polyIterate_def, Function.iterate_one, comp_X]

/-- The $(k + 1)$-st polynomial iterate satisfies $P^{[k+1]} = P \circ P^{[k]}$. -/
lemma polyIterate_succ (P : R[X]) (k : ℕ) :
    P.polyIterate (k + 1) = P.comp (P.polyIterate k) :=
  Function.iterate_succ_apply' (fun Q ↦ P.comp Q) k X

/-- The $2$-nd polynomial iterate of $P \in R[X]$ satisfies $P^{[2]} = P \circ P$. -/
lemma polyIterate_two (P : R[X]) : P.polyIterate 2 = P.comp P := by
  rw [polyIterate_succ, polyIterate_one]

/-- The $3$-rd polynomial iterate of $P \in R[X]$ satisfies $P^{[3]} = P \circ P^{[2]}$. -/
lemma polyIterate_three (P : R[X]) : P.polyIterate 3 = P.comp (P.polyIterate 2) :=
  polyIterate_succ P 2

/-- Over any semiring $R$, the $k$-th polynomial iterate $P^{[k]}$ coincides with
`P.comp^[k] X`. -/
lemma polyIterate_eq_iterate_comp (P : R[X]) (k : ℕ) :
    P.polyIterate k = P.comp^[k] X :=
  rfl

/-- Over any nontrivial semiring $R$ without zero divisors, the natural degree of the $k$-th
polynomial iterate satisfies $\mathrm{natDegree}(P^{[k]}) = (\mathrm{natDegree}\,P)^k$
(including at $P = 0$, where $\mathrm{natDegree}\,0 = 0$). -/
@[simp]
lemma natDegree_polyIterate [NoZeroDivisors R] [Nontrivial R] (P : R[X]) (k : ℕ) :
    (P.polyIterate k).natDegree = P.natDegree ^ k := by
  rw [polyIterate_eq_iterate_comp, natDegree_iterate_comp, natDegree_X, mul_one]

/-- Over any semiring $R$, twice the second Hasse derivative of $P \in R[X]$ equals the second
formal derivative $P''$. -/
lemma two_mul_hasseDeriv_two (P : R[X]) :
    2 * hasseDeriv 2 P = P.derivative.derivative := by
  have h := congr_fun (factorial_smul_hasseDeriv (R := R) 2) P
  rw [LinearMap.smul_apply, Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat,
    Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply] at h
  exact h

/-- Over any semiring $R$, evaluating $2 \cdot \mathrm{hasseDeriv}\,2\,P$ at $x \in R$ gives
$P''(x)$. -/
lemma two_mul_eval_hasseDeriv_two (P : R[X]) (x : R) :
    2 * (hasseDeriv 2 P).eval x = P.derivative.derivative.eval x := by
  have h := congr_arg (eval x) (two_mul_hasseDeriv_two P)
  simpa only [two_mul, eval_add] using h

/-- Over any semiring $R$, for any polynomial $P \in R[X]$ and $x \in R$, $2 \mid P''(x)$ in $R$. -/
lemma two_dvd_eval_derivative_derivative (P : R[X]) (x : R) :
    2 ∣ P.derivative.derivative.eval x :=
  ⟨(hasseDeriv 2 P).eval x, (two_mul_eval_hasseDeriv_two P x).symm⟩

/-- The affine step map $\Phi_{\alpha, \beta} : R \to R$ over a semiring $R$, given by
$\Phi_{\alpha, \beta}(z) := \alpha z + \beta$. -/
def affineStep (α β : R) (z : R) : R :=
  α * z + β

/-- Function-level definitional unfolding of `Polynomial.affineStep`. -/
lemma affineStep_def (α β : R) : affineStep α β = fun z ↦ α * z + β :=
  rfl

/-- Pointwise evaluation of the affine step map $\Phi_{\alpha, \beta}(z) = \alpha z + \beta$. -/
@[simp, grind =]
lemma affineStep_apply (α β z : R) : affineStep α β z = α * z + β :=
  rfl

/-- The Desjardins–Zieve quadratic perturbation sum over a semiring $R$:
$Q_i(\alpha) := \sum_{j=0}^{i-2} \alpha^{i - 2 - j} \left(\sum_{r=0}^{j} \alpha^r\right)^2$. -/
def quadPerturbSum (α : R) (i : ℕ) : R :=
  ∑ j ∈ Finset.range (i - 1), α ^ (i - 2 - j) * (∑ r ∈ Finset.range (j + 1), α ^ r) ^ 2

/-- Explicit finite-sum unfolding of `Polynomial.quadPerturbSum`. -/
lemma quadPerturbSum_def (α : R) (i : ℕ) :
    quadPerturbSum α i =
      ∑ j ∈ Finset.range (i - 1), α ^ (i - 2 - j) * (∑ r ∈ Finset.range (j + 1), α ^ r) ^ 2 :=
  rfl

/-- The $0$-th Desjardins–Zieve quadratic perturbation sum vanishes: $Q_0(\alpha) = 0$. -/
@[simp, grind =]
lemma quadPerturbSum_zero (α : R) : quadPerturbSum α 0 = 0 := by
  simp only [quadPerturbSum_def, Nat.zero_sub, Finset.range_zero, Finset.sum_empty]

/-- The $1$-st Desjardins–Zieve quadratic perturbation sum vanishes: $Q_1(\alpha) = 0$. -/
@[simp, grind =]
lemma quadPerturbSum_one (α : R) : quadPerturbSum α 1 = 0 := by
  simp only [quadPerturbSum_def, tsub_self, Finset.range_zero, Finset.sum_empty]

/-- Recurrence relation for `Polynomial.quadPerturbSum` over a semiring $R$:
$Q_{i+1}(\alpha) = \alpha Q_i(\alpha) + \left(\sum_{j=0}^{i-1} \alpha^j\right)^2$. -/
lemma quadPerturbSum_succ (α : R) (i : ℕ) :
    quadPerturbSum α (i + 1) = α * quadPerturbSum α i + (∑ j ∈ Finset.range i, α ^ j) ^ 2 := by
  rcases i with _ | m
  · simp only [Nat.zero_add, quadPerturbSum_one, quadPerturbSum_zero, mul_zero,
      Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
  · simp only [quadPerturbSum_def, Nat.add_sub_cancel]
    have hm0 : m + 1 + 1 - 2 - m = 0 := by omega
    rw [Finset.sum_range_succ, hm0, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : m + 1 + 1 - 2 - j = (m + 1 - 2 - j) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]

end Polynomial

end PolynomialIterateSemiring

section SumOfSquaresSemiring

namespace Nat

/-- Sum of the first $n$ positive squares in $\mathbb{N}$:
$6 \sum_{j=0}^{n-1} (j + 1)^2 = n (n + 1) (2 n + 1)$. -/
lemma six_mul_sum_range_add_one_sq_nat (n : ℕ) :
    6 * (∑ j ∈ Finset.range n, (j + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

section SemiringCast

variable {R : Type*} [Semiring R]

/-- Sum of the first $n$ positive squares in any semiring $R$:
$6 \sum_{j=0}^{n-1} (j + 1)^2 = n (n + 1) (2 n + 1)$. -/
lemma six_mul_sum_range_add_one_sq (n : ℕ) :
    6 * (∑ j ∈ Finset.range n, (↑j + 1 : R) ^ 2) =
      (n : R) * (↑n + 1) * (2 * ↑n + 1) := by
  have h := congr_arg (Nat.cast : ℕ → R) (six_mul_sum_range_add_one_sq_nat n)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one] using h

/-- In any semiring $R$, $\sum_{j=0}^{1} (j + 1)^2 = 1^2 + 2^2 = 5$. -/
lemma sum_range_two_add_one_sq :
    (∑ j ∈ Finset.range 2, (↑j + 1 : R) ^ 2) = 5 := by
  norm_num [Finset.sum_range_succ]

end SemiringCast

end Nat

end SumOfSquaresSemiring

section PolynomialIterateCommSemiring

namespace Polynomial

variable {R : Type*} [CommSemiring R]

/-- Precomposing $P^{[k]}$ with a polynomial $Q \in R[X]$ over a commutative semiring $R$ equals
the $k$-th iterate of $S \mapsto P \circ S$ applied to $Q$. -/
lemma comp_polyIterate (P Q : R[X]) (k : ℕ) :
    (P.polyIterate k).comp Q = (fun S ↦ P.comp S)^[k] Q := by
  induction k with
  | zero => simp only [polyIterate_zero, X_comp, Function.iterate_zero, id_eq]
  | succ k ih =>
    rw [polyIterate_succ, comp_assoc, ih, Function.iterate_succ_apply']

/-- Right composition law for polynomial iterates over a commutative semiring $R$:
$P^{[k+1]} = P^{[k]} \circ P$. -/
lemma polyIterate_succ_right (P : R[X]) (k : ℕ) :
    P.polyIterate (k + 1) = (P.polyIterate k).comp P := by
  rw [polyIterate_def, Function.iterate_succ_apply, comp_X, ← comp_polyIterate]

/-- Addition law for polynomial iterates over a commutative semiring $R$:
$P^{[k + m]} = P^{[k]} \circ P^{[m]}$. -/
lemma polyIterate_add (P : R[X]) (k m : ℕ) :
    P.polyIterate (k + m) = (P.polyIterate k).comp (P.polyIterate m) := by
  rw [comp_polyIterate]
  exact Function.iterate_add_apply (fun Q ↦ P.comp Q) k m X

/-- Multiplication law for polynomial iterates over a commutative semiring $R$:
$P^{[k \cdot m]} = (P^{[k]})^{[m]}$. -/
lemma polyIterate_mul (P : R[X]) (k m : ℕ) :
    P.polyIterate (k * m) = (P.polyIterate k).polyIterate m := by
  induction m with
  | zero => simp only [mul_zero, polyIterate_zero]
  | succ m ih =>
    rw [Nat.mul_succ, add_comm, polyIterate_add, ih, polyIterate_succ]

/-- Evaluating the $k$-th polynomial iterate $P^{[k]}$ at $x \in R$ over a commutative semiring $R$
coincides with the $k$-th functional iterate of $y \mapsto P(y)$ applied to $x$. -/
@[simp, grind =]
lemma eval_polyIterate (P : R[X]) (k : ℕ) (x : R) :
    (P.polyIterate k).eval x = (fun y ↦ P.eval y)^[k] x := by
  rw [polyIterate_eq_iterate_comp, iterate_comp_eval, eval_X]

/-- Evaluating the $k$-th polynomial iterate $P^{[k]}$ via `Polynomial.aeval` at $x \in A$ in any
$R$-algebra $A$ over a commutative semiring $R$ coincides with the $k$-th functional iterate of
$y \mapsto \mathrm{aeval}\,y\,P$ applied to $x$. -/
@[simp]
lemma aeval_polyIterate {A : Type*} [Semiring A] [Algebra R A] (P : R[X]) (k : ℕ) (x : A) :
    aeval x (P.polyIterate k) = (fun y ↦ aeval y P)^[k] x := by
  induction k with
  | zero => simp only [polyIterate_zero, aeval_X, Function.iterate_zero, id_eq]
  | succ k ih =>
    rw [polyIterate_succ, aeval_comp, ih, Function.iterate_succ_apply']

/-- First-order Taylor expansion of a polynomial $P \in R[X]$ over a commutative semiring $R$: for
all $x, y \in R$, there exists $r \in R$ such that
$P(x + y) = P(x) + P'(x) y + r y^2$. -/
lemma exists_eval_add_eq_taylor_one (P : R[X]) (x y : R) :
    ∃ r : R, P.eval (x + y) = P.eval x + P.derivative.eval x * y + r * y ^ 2 := by
  rcases P.exists_mul_sq_add_linear_part_eq_eval_add x y with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [← hr]
  ring

/-- Second-order Taylor expansion of a polynomial $P \in R[X]$ over a commutative semiring $R$
using the second Hasse derivative: for all $x, y \in R$, there exists $r \in R$ such that
$P(x + y) = P(x) + P'(x) y + (\mathrm{hasseDeriv}\,2\,P)(x) y^2 + r y^3$. -/
lemma exists_eval_add_eq_taylor_two (P : R[X]) (x y : R) :
    ∃ r : R, P.eval (x + y) =
      P.eval x + P.derivative.eval x * y + (hasseDeriv 2 P).eval x * y ^ 2 + r * y ^ 3 := by
  have hsum : (taylor x P).eval y =
      ∑ i ∈ Finset.range ((taylor x P).natDegree + 3), (taylor x P).coeff i * y ^ i :=
    (taylor x P).eval_eq_sum_range' (n := (taylor x P).natDegree + 3) (by omega) y
  rw [add_comm x y, ← P.taylor_eval x y, hsum, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range (taylor x P).natDegree, (taylor x P).coeff (i + 3) * y ^ i, ?_⟩
  rw [taylor_coeff_zero, taylor_coeff_one, taylor_coeff x P 2]
  have hmul :
      (∑ i ∈ Finset.range (taylor x P).natDegree, (taylor x P).coeff (i + 3) * y ^ i) * y ^ 3 =
        ∑ i ∈ Finset.range (taylor x P).natDegree, (taylor x P).coeff (i + 3) * y ^ (i + 3) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, mul_assoc]
  rw [hmul]
  ring

/-- Chain rule for the first derivative of the $k$-th polynomial iterate $P^{[k]}$ over a
commutative semiring $R$:
$(P^{[k]})'(x) = \prod_{i=0}^{k-1} P'((y \mapsto P(y))^{[i]}(x))$. -/
lemma eval_derivative_polyIterate (P : R[X]) (k : ℕ) (x : R) :
    (P.polyIterate k).derivative.eval x =
      ∏ i ∈ Finset.range k, P.derivative.eval ((fun y ↦ P.eval y)^[i] x) := by
  induction k with
  | zero => simp only [polyIterate_zero, derivative_X, eval_one, Finset.range_zero,
      Finset.prod_empty]
  | succ k ih =>
    rw [polyIterate_succ, derivative_comp, eval_mul, eval_comp, eval_polyIterate, ih,
      Finset.prod_range_succ, mul_comm]

/-- Polynomial identity for the second formal derivative of a composition $P \circ Q$ over a
commutative semiring $R$:
$(P \circ Q)'' = (P'' \circ Q) \cdot (Q')^2 + (P' \circ Q) \cdot Q''$. -/
lemma derivative_derivative_comp (P Q : R[X]) :
    (P.comp Q).derivative.derivative =
      P.derivative.derivative.comp Q * Q.derivative ^ 2 +
        P.derivative.comp Q * Q.derivative.derivative := by
  rw [derivative_comp, derivative_mul, derivative_comp]
  ring

/-- Chain rule for evaluating the second derivative of a polynomial composition $P \circ Q$ over a
commutative semiring $R$:
$(P \circ Q)''(x) = P''(Q(x)) (Q'(x))^2 + P'(Q(x)) Q''(x)$. -/
lemma eval_derivative_derivative_comp (P Q : R[X]) (x : R) :
    (P.comp Q).derivative.derivative.eval x =
      P.derivative.derivative.eval (Q.eval x) * (Q.derivative.eval x) ^ 2 +
        P.derivative.eval (Q.eval x) * Q.derivative.derivative.eval x := by
  rw [derivative_derivative_comp]
  simp only [eval_add, eval_mul, eval_comp, eval_pow]

/-- Explicit formula for the second derivative of the $2$-fold polynomial iterate $P^{[2]}$ over a
commutative semiring $R$:
$(P^{[2]})''(x) = P''(P(x)) (P'(x))^2 + P'(P(x)) P''(x)$. -/
lemma eval_derivative_derivative_polyIterate_two (P : R[X]) (x : R) :
    (P.polyIterate 2).derivative.derivative.eval x =
      P.derivative.derivative.eval (P.eval x) * (P.derivative.eval x) ^ 2 +
        P.derivative.eval (P.eval x) * P.derivative.derivative.eval x := by
  rw [polyIterate_two, eval_derivative_derivative_comp]

/-- Explicit formula for the second derivative of the $3$-fold polynomial iterate $P^{[3]}$ over a
commutative semiring $R$:
$(P^{[3]})''(x) = P'(P(P(x))) P'(P(x)) P''(x) + P'(P(P(x))) P''(P(x)) (P'(x))^2 +
P''(P(P(x))) (P'(P(x)))^2 (P'(x))^2$. -/
lemma eval_derivative_derivative_polyIterate_three (P : R[X]) (x : R) :
    (P.polyIterate 3).derivative.derivative.eval x =
      P.derivative.eval (P.eval (P.eval x)) * P.derivative.eval (P.eval x) *
          P.derivative.derivative.eval x +
        P.derivative.eval (P.eval (P.eval x)) * P.derivative.derivative.eval (P.eval x) *
          (P.derivative.eval x) ^ 2 +
        P.derivative.derivative.eval (P.eval (P.eval x)) *
          (P.derivative.eval (P.eval x)) ^ 2 * (P.derivative.eval x) ^ 2 := by
  rw [polyIterate_three, eval_derivative_derivative_comp,
    eval_derivative_derivative_polyIterate_two]
  simp only [polyIterate_two, derivative_comp, eval_mul, eval_comp]
  ring

/-- Closed-form formula for the $i$-th iterate of the affine step map $\Phi_{\alpha, \beta}$ over a
commutative semiring $R$:
$\Phi_{\alpha, \beta}^{[i]}(z) = \alpha^i z + \beta \sum_{j=0}^{i-1} \alpha^j$. -/
lemma affineStep_iterate (α β : R) (i : ℕ) (z : R) :
    (affineStep α β)^[i] z = α ^ i * z + β * ∑ j ∈ Finset.range i, α ^ j := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, affineStep_apply, geom_sum_succ, pow_succ']
    ring

/-- Evaluation of the $i$-th iterate of $\Phi_{\alpha, \beta}$ at $z = 0$ over a commutative
semiring $R$: $\Phi_{\alpha, \beta}^{[i]}(0) = \beta \sum_{j=0}^{i-1} \alpha^j$. -/
@[simp]
lemma affineStep_iterate_zero (α β : R) (i : ℕ) :
    (affineStep α β)^[i] 0 = β * ∑ j ∈ Finset.range i, α ^ j := by
  rw [affineStep_iterate, mul_zero, zero_add]

end Polynomial

end PolynomialIterateCommSemiring

section PolynomialTaylorCommRing

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- First-order Taylor congruence modulo $(\pi^2)$ over a commutative ring $R$: for any
$P \in R[X]$ and $x, \pi, z \in R$,
$P(x + \pi z) - (P(x) + P'(x)(\pi z)) \in (\pi^2)$. -/
lemma eval_add_mul_sub_mem_span_sq (P : R[X]) (x π z : R) :
    P.eval (x + π * z) - (P.eval x + P.derivative.eval x * (π * z)) ∈ Ideal.span {π ^ 2} := by
  rcases exists_eval_add_eq_taylor_one P x (π * z) with ⟨r, hr⟩
  exact Ideal.mem_span_singleton.mpr ⟨r * z ^ 2, by rw [hr]; ring⟩

/-- Second-order Taylor congruence modulo $(\pi^3)$ over a commutative ring $R$ with the second
Hasse derivative:
$P(x + \pi z) - (P(x) + P'(x)(\pi z) + (\mathrm{hasseDeriv}\,2\,P)(x)(\pi^2 z^2)) \in (\pi^3)$. -/
lemma eval_add_mul_sub_hasseDeriv_two_mem_span_cube (P : R[X]) (x π z : R) :
    P.eval (x + π * z) -
      (P.eval x + P.derivative.eval x * (π * z) +
        (hasseDeriv 2 P).eval x * (π ^ 2 * z ^ 2)) ∈ Ideal.span {π ^ 3} := by
  rcases exists_eval_add_eq_taylor_two P x (π * z) with ⟨r, hr⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨r * z ^ 3, ?_⟩
  rw [hr]
  ring

/-- Divided second-order Taylor congruence modulo $(\pi^3)$ over a commutative ring $R$ when
$\gamma = (\mathrm{hasseDeriv}\,2\,P)(x)$. -/
lemma eval_add_mul_sub_mem_span_cube_of_eq_hasseDeriv_two (P : R[X]) (x π z γ : R)
    (hγ : γ = (hasseDeriv 2 P).eval x) :
    P.eval (x + π * z) -
      (P.eval x + P.derivative.eval x * (π * z) + γ * (π ^ 2 * z ^ 2)) ∈ Ideal.span {π ^ 3} := by
  rw [hγ]
  exact eval_add_mul_sub_hasseDeriv_two_mem_span_cube P x π z

/-- Divided second-order Taylor congruence modulo $(\pi^3)$ over a commutative ring $R$ when
$\gamma \cdot 2 = P''(x)$ and $2$ is right-regular in $R$. -/
lemma eval_add_mul_sub_mem_span_cube_of_mul_two_eq (P : R[X]) (x π z γ : R)
    (hreg : IsRightRegular (2 : R)) (hγ : γ * 2 = P.derivative.derivative.eval x) :
    P.eval (x + π * z) -
      (P.eval x + P.derivative.eval x * (π * z) + γ * (π ^ 2 * z ^ 2)) ∈ Ideal.span {π ^ 3} := by
  apply eval_add_mul_sub_mem_span_cube_of_eq_hasseDeriv_two
  apply hreg
  calc γ * 2 = P.derivative.derivative.eval x := hγ
    _ = 2 * (hasseDeriv 2 P).eval x := (two_mul_eval_hasseDeriv_two P x).symm
    _ = (hasseDeriv 2 P).eval x * 2 := by ring

/-- Doubled second-order Taylor congruence modulo $(\pi^3)$ valid over any commutative ring $R$:
$2 P(x + \pi z) - (2 P(x) + 2 P'(x)(\pi z) + P''(x)(\pi^2 z^2)) \in (\pi^3)$. -/
lemma two_mul_eval_add_mul_sub_mem_span_cube (P : R[X]) (x π z : R) :
    2 * P.eval (x + π * z) -
      (2 * P.eval x + 2 * P.derivative.eval x * (π * z) +
        P.derivative.derivative.eval x * (π ^ 2 * z ^ 2)) ∈ Ideal.span {π ^ 3} := by
  convert Ideal.mul_mem_left (Ideal.span {π ^ 3}) 2
    (eval_add_mul_sub_hasseDeriv_two_mem_span_cube P x π z) using 1
  rw [← two_mul_eval_hasseDeriv_two]
  ring

end Polynomial

end PolynomialTaylorCommRing

section IdealGeomSumCongruences

namespace Ideal

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, if $\alpha - 1 \in (\pi)$, then $\alpha^j - 1 \in (\pi)$ for every
$j \in \mathbb{N}$. -/
lemma pow_sub_one_mem_span {α π : R} (hα : α - 1 ∈ Ideal.span {π}) (j : ℕ) :
    α ^ j - 1 ∈ Ideal.span {π} := by
  induction j with
  | zero => simp only [pow_zero, sub_self, Submodule.zero_mem]
  | succ j ih =>
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ α ih) hα using 1
    ring

/-- Over a commutative ring $R$, if $\alpha - 1 \in (\pi)$, then
$\sum_{j=0}^{p-1} \alpha^j - p \in (\pi)$ for every $p \in \mathbb{N}$. -/
lemma sum_pow_sub_natCast_mem_span {α π : R} (hα : α - 1 ∈ Ideal.span {π}) (p : ℕ) :
    (∑ j ∈ Finset.range p, α ^ j) - (p : R) ∈ Ideal.span {π} := by
  have h1 : (∑ j ∈ Finset.range p, α ^ j) - (p : R) =
      ∑ j ∈ Finset.range p, (α ^ j - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
  rw [h1]
  exact Submodule.sum_mem _ fun j _ ↦ pow_sub_one_mem_span hα j

/-- First-order binomial congruence modulo $(\pi^2)$ over a commutative ring $R$: for any
$\pi, u \in R$ and $p \in \mathbb{N}$,
$(1 + \pi u)^p - (1 + p \pi u) \in (\pi^2)$. -/
lemma one_add_mul_pow_sub_mem_span_sq (π u : R) (p : ℕ) :
    (1 + π * u) ^ p - (1 + (p : R) * (π * u)) ∈ Ideal.span {π ^ 2} := by
  induction p with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, sub_self, Submodule.zero_mem]
  | succ p ih =>
    rw [Nat.cast_add, Nat.cast_one]
    have hstep : (1 + π * u) ^ (p + 1) - (1 + ((p : R) + 1) * (π * u)) =
        (1 + π * u) * ((1 + π * u) ^ p - (1 + (p : R) * (π * u))) +
        π ^ 2 * ((p : R) * u ^ 2) := by ring
    rw [hstep]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) ?_
    rw [Ideal.mem_span_singleton]
    exact ⟨(p : R) * u ^ 2, rfl⟩

/-- Second-order geometric-sum congruence modulo $(\pi^2)$ over a commutative ring $R$: for any
$\pi, u \in R$ and $p \in \mathbb{N}$,
$\sum_{j=0}^{p-1} (1 + \pi u)^j - (p + \binom{p}{2} \pi u) \in (\pi^2)$. -/
lemma sum_pow_sub_natCast_add_choose_two_mem_span_sq (π u : R) (p : ℕ) :
    (∑ j ∈ Finset.range p, (1 + π * u) ^ j) -
      ((p : R) + (p.choose 2 : R) * (π * u)) ∈ Ideal.span {π ^ 2} := by
  induction p with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Nat.choose_zero_succ, zero_mul,
      add_zero, sub_zero, Submodule.zero_mem]
  | succ p ih =>
    convert Ideal.add_mem _ ih (one_add_mul_pow_sub_mem_span_sq π u p) using 1
    rw [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

/-- Over a commutative ring $R$, when $p \in \mathbb{N}$ is odd,
$\sum_{j=0}^{p-1} (1 + p u)^j - p \in (p^2)$. -/
lemma sum_pow_sub_natCast_mem_span_sq_of_odd {p : ℕ} (hodd : Odd p) (u : R) :
    (∑ j ∈ Finset.range p, (1 + (p : R) * u) ^ j) - (p : R) ∈ Ideal.span {(p : R) ^ 2} := by
  have h1 := sum_pow_sub_natCast_add_choose_two_mem_span_sq (p : R) u p
  rcases hodd with ⟨k, rfl⟩
  have hchoose : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
    rw [Nat.choose_two_right]
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hmul : (2 * k + 1) * (2 * k) = (2 * k + 1) * k * 2 := by ring
    rw [hsub, hmul, Nat.mul_div_cancel _ (by decide)]
  have hdvd : ((2 * k + 1 : ℕ).choose 2 : R) * ((2 * k + 1 : ℕ) * u) ∈
      Ideal.span {((2 * k + 1 : ℕ) : R) ^ 2} := by
    rw [hchoose, Nat.cast_mul, Ideal.mem_span_singleton]
    refine ⟨(k : R) * u, ?_⟩
    ring
  have hlin : (∑ j ∈ Finset.range (2 * k + 1), (1 + ((2 * k + 1 : ℕ) : R) * u) ^ j) -
      ((2 * k + 1 : ℕ) : R) =
      ((∑ j ∈ Finset.range (2 * k + 1), (1 + ((2 * k + 1 : ℕ) : R) * u) ^ j) -
        (((2 * k + 1 : ℕ) : R) +
          ((2 * k + 1 : ℕ).choose 2 : R) * (((2 * k + 1 : ℕ) : R) * u))) +
      ((2 * k + 1 : ℕ).choose 2 : R) * (((2 * k + 1 : ℕ) : R) * u) := by ring
  rw [hlin]
  exact Ideal.add_mem _ h1 hdvd

/-- Over a commutative ring $R$, if $\alpha - 1 \in (\pi^2)$, then
$\sum_{j=0}^{1} \alpha^j - 2 \in (\pi^2)$. -/
lemma sum_pow_two_sub_two_mem_span_sq {α π : R} (hα : α - 1 ∈ Ideal.span {π ^ 2}) :
    (∑ j ∈ Finset.range 2, α ^ j) - 2 ∈ Ideal.span {π ^ 2} := by
  have hsum : (∑ j ∈ Finset.range 2, α ^ j) - 2 = α - 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    ring
  rw [hsum]
  exact hα

end Ideal

end IdealGeomSumCongruences

section QuadraticPerturbationIteration

namespace Polynomial

section DefAndGeneral

variable {R : Type*} [CommRing R]

/-- Let $R$ be a commutative ring, let $G : R \to R$ be a self-map, and let
$\pi, \alpha, \beta, \gamma \in R$. The map $G$ satisfies the quadratic perturbation congruence
with respect to $(\pi, \alpha, \beta, \gamma)$ if for all $z \in R$,
$G(\pi z) - (\pi(\beta + \alpha z) + \pi^2 \gamma z^2) \in (\pi^3)$. -/
def HasQuadraticPerturbation (G : R → R) (π α β γ : R) : Prop :=
  ∀ z : R, G (π * z) - (π * (β + α * z) + π ^ 2 * γ * z ^ 2) ∈ Ideal.span {π ^ 3}

/-- Definitional unfolding of `Polynomial.HasQuadraticPerturbation`. -/
lemma hasQuadraticPerturbation_def (G : R → R) (π α β γ : R) :
    HasQuadraticPerturbation G π α β γ =
      ∀ z : R, G (π * z) - (π * (β + α * z) + π ^ 2 * γ * z ^ 2) ∈ Ideal.span {π ^ 3} :=
  rfl

/-- Explicit characterization of `Polynomial.HasQuadraticPerturbation`. -/
@[simp, grind =]
lemma hasQuadraticPerturbation_iff {G : R → R} {π α β γ : R} :
    HasQuadraticPerturbation G π α β γ ↔
      ∀ z : R, G (π * z) - (π * (β + α * z) + π ^ 2 * γ * z ^ 2) ∈ Ideal.span {π ^ 3} :=
  Iff.rfl

/-- Over a commutative ring $R$, any polynomial $P \in R[X]$ with $P(0) = \pi \beta$,
$P'(0) = \alpha$, and $(\mathrm{hasseDeriv}\,2\,P)(0) = \gamma$ satisfies
`Polynomial.HasQuadraticPerturbation` for $x \mapsto P(x)$. -/
lemma HasQuadraticPerturbation.of_poly_hasseDeriv_two (P : R[X]) (π α β γ : R)
    (h0 : P.eval 0 = π * β) (h1 : P.derivative.eval 0 = α)
    (h2 : (hasseDeriv 2 P).eval 0 = γ) :
    HasQuadraticPerturbation (fun x ↦ P.eval x) π α β γ := by
  intro z
  have ht := eval_add_mul_sub_mem_span_cube_of_eq_hasseDeriv_two P 0 π z γ h2.symm
  rw [zero_add, h0, h1] at ht
  have hlin : P.eval (π * z) - (π * (β + α * z) + π ^ 2 * γ * z ^ 2) =
      P.eval (π * z) - (π * β + α * (π * z) + γ * (π ^ 2 * z ^ 2)) := by ring
  rw [hlin]
  exact ht

end DefAndGeneral

section IntWitnesses

/-- The nonlinear cubic map $x \mapsto x^3 + x^2 + x + 2$ on $\mathbb{Z}$ satisfies
`Polynomial.HasQuadraticPerturbation` with $\pi = 2$ and $\alpha = \beta = \gamma = 1$. -/
lemma hasQuadraticPerturbation_cubic_int :
    HasQuadraticPerturbation (fun x : ℤ ↦ x ^ 3 + x ^ 2 + x + 2) 2 1 1 1 := by
  intro z
  rw [Ideal.mem_span_singleton]
  exact ⟨z ^ 3, by ring⟩

/-- Concrete satisfiability witness for `Polynomial.HasQuadraticPerturbation` on $\mathbb{Z}$ with
$\gamma \ne 0$. -/
lemma exists_hasQuadraticPerturbation :
    ∃ (G : ℤ → ℤ) (π α β γ : ℤ), γ ≠ 0 ∧ HasQuadraticPerturbation G π α β γ :=
  ⟨fun x ↦ x ^ 3 + x ^ 2 + x + 2, 2, 1, 1, 1, one_ne_zero, hasQuadraticPerturbation_cubic_int⟩

/-- The constant map $x \mapsto 1$ on $\mathbb{Z}$ does not satisfy
`Polynomial.HasQuadraticPerturbation` for $\pi = 2$ and $\alpha = \beta = \gamma = 0$. -/
lemma not_hasQuadraticPerturbation_const_one :
    ¬ HasQuadraticPerturbation (fun _ : ℤ ↦ (1 : ℤ)) 2 0 0 0 := by
  intro h
  have h0 := h 0
  rw [Ideal.mem_span_singleton] at h0
  rcases h0 with ⟨k, hk⟩
  have hk' : (1 : ℤ) = 8 * k := by
    calc (1 : ℤ) = (1 : ℤ) - (2 * (0 + 0 * 0) + 2 ^ 2 * 0 * 0 ^ 2) := by ring
      _ = 2 ^ 3 * k := hk
      _ = 8 * k := by ring
  omega

/-- Concrete non-tautology witness for `Polynomial.HasQuadraticPerturbation` on $\mathbb{Z}$. -/
lemma exists_not_hasQuadraticPerturbation :
    ∃ (G : ℤ → ℤ) (π α β γ : ℤ), ¬ HasQuadraticPerturbation G π α β γ :=
  ⟨fun _ ↦ 1, 2, 0, 0, 0, not_hasQuadraticPerturbation_const_one⟩

end IntWitnesses

namespace HasQuadraticPerturbation

variable {R : Type*} [CommRing R]

/-- Desjardins–Zieve quadratic perturbation iteration formula modulo $(\pi^3)$ over a commutative
ring $R$ in terms of `Polynomial.quadPerturbSum`: if $(G, \pi, \alpha, \beta, \gamma)$ satisfies
`Polynomial.HasQuadraticPerturbation`, then for every $i \in \mathbb{N}$,
$G^{[i]}(0) - \left(\pi \beta \sum_{j=0}^{i-1} \alpha^j +
\pi^2 \gamma \beta^2 Q_i(\alpha)\right) \in (\pi^3)$. -/
theorem iterate_zero_sub_quadPerturbSum_mem_span_cube {G : R → R} {π α β γ : R}
    (hG : HasQuadraticPerturbation G π α β γ) (i : ℕ) :
    G^[i] 0 - (π * β * (∑ j ∈ Finset.range i, α ^ j) + π ^ 2 * γ * β ^ 2 * quadPerturbSum α i) ∈
      Ideal.span {π ^ 3} := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.sum_empty, mul_zero,
      quadPerturbSum_zero, add_zero, sub_self, Submodule.zero_mem]
  | succ k ih =>
    rw [Ideal.mem_span_singleton] at ih
    rcases ih with ⟨w, hw⟩
    let S : R := ∑ j ∈ Finset.range k, α ^ j
    let z : R := β * S + π * γ * β ^ 2 * quadPerturbSum α k + π ^ 2 * w
    have hGk : G^[k] 0 = π * z := by
      simp only [z, S]
      calc G^[k] 0
        _ = (G^[k] 0 - (π * β * (∑ j ∈ Finset.range k, α ^ j) +
              π ^ 2 * γ * β ^ 2 * quadPerturbSum α k)) +
            (π * β * (∑ j ∈ Finset.range k, α ^ j) +
              π ^ 2 * γ * β ^ 2 * quadPerturbSum α k) := by ring
        _ = π ^ 3 * w + (π * β * (∑ j ∈ Finset.range k, α ^ j) +
              π ^ 2 * γ * β ^ 2 * quadPerturbSum α k) := by rw [hw]
        _ = π * (β * (∑ j ∈ Finset.range k, α ^ j) +
              π * γ * β ^ 2 * quadPerturbSum α k + π ^ 2 * w) := by ring
    rw [Function.iterate_succ_apply', hGk, geom_sum_succ, quadPerturbSum_succ]
    have hstep := hG z
    rw [Ideal.mem_span_singleton] at hstep ⊢
    rcases hstep with ⟨u, hu⟩
    refine ⟨u + α * w +
      γ * (2 * β * S + π * (γ * β ^ 2 * quadPerturbSum α k + π * w)) *
        (γ * β ^ 2 * quadPerturbSum α k + π * w), ?_⟩
    calc G (π * z) - (π * β * (α * S + 1) +
          π ^ 2 * γ * β ^ 2 * (α * quadPerturbSum α k + S ^ 2))
      _ = (G (π * z) - (π * (β + α * z) + π ^ 2 * γ * z ^ 2)) +
          ((π * (β + α * z) + π ^ 2 * γ * z ^ 2) -
            (π * β * (α * S + 1) +
              π ^ 2 * γ * β ^ 2 * (α * quadPerturbSum α k + S ^ 2))) := by ring
      _ = π ^ 3 * u + ((π * (β + α * z) + π ^ 2 * γ * z ^ 2) -
            (π * β * (α * S + 1) +
              π ^ 2 * γ * β ^ 2 * (α * quadPerturbSum α k + S ^ 2))) := by rw [hu]
      _ = _ := by simp only [z]; ring

/-- Desjardins–Zieve quadratic perturbation iteration formula modulo $(\pi^3)$ over a commutative
ring $R$: if $(G, \pi, \alpha, \beta, \gamma)$ satisfies `Polynomial.HasQuadraticPerturbation`,
then for every $i \in \mathbb{N}$,
$G^{[i]}(0) - \left(\pi \beta \sum_{j=0}^{i-1} \alpha^j +
\pi^2 \gamma \beta^2 \sum_{j=0}^{i-2} \alpha^{i - 2 - j}
\left(\sum_{r=0}^{j} \alpha^r\right)^2\right) \in (\pi^3)$. -/
theorem iterate_zero_sub_mem_span_cube {G : R → R} {π α β γ : R}
    (hG : HasQuadraticPerturbation G π α β γ) (i : ℕ) :
    G^[i] 0 - (π * β * (∑ j ∈ Finset.range i, α ^ j) +
      π ^ 2 * γ * β ^ 2 *
        ∑ j ∈ Finset.range (i - 1),
          α ^ (i - 2 - j) * (∑ r ∈ Finset.range (j + 1), α ^ r) ^ 2) ∈
      Ideal.span {π ^ 3} := by
  rw [← quadPerturbSum_def]
  exact hG.iterate_zero_sub_quadPerturbSum_mem_span_cube i

/-- First-order reduction of the quadratic perturbation iteration modulo $(\pi^2)$ over a
commutative ring $R$:
$G^{[i]}(0) - \pi \beta \sum_{j=0}^{i-1} \alpha^j \in (\pi^2)$. -/
theorem iterate_zero_sub_mem_span_sq {G : R → R} {π α β γ : R}
    (hG : HasQuadraticPerturbation G π α β γ) (i : ℕ) :
    G^[i] 0 - π * β * (∑ j ∈ Finset.range i, α ^ j) ∈ Ideal.span {π ^ 2} := by
  have h3 := hG.iterate_zero_sub_quadPerturbSum_mem_span_cube i
  rw [Ideal.mem_span_singleton] at h3 ⊢
  rcases h3 with ⟨u, hu⟩
  refine ⟨π * u + γ * β ^ 2 * quadPerturbSum α i, ?_⟩
  calc G^[i] 0 - π * β * ∑ j ∈ Finset.range i, α ^ j
    _ = (G^[i] 0 - (π * β * (∑ j ∈ Finset.range i, α ^ j) +
          π ^ 2 * γ * β ^ 2 * quadPerturbSum α i)) +
        π ^ 2 * γ * β ^ 2 * quadPerturbSum α i := by ring
    _ = π ^ 3 * u + π ^ 2 * γ * β ^ 2 * quadPerturbSum α i := by rw [hu]
    _ = _ := by ring

/-- Over a commutative ring $R$, if $(G, \pi, \alpha, \beta, \gamma)$ satisfies
`Polynomial.HasQuadraticPerturbation`, then $\pi \mid G^{[i]}(0)$ for every $i \in \mathbb{N}$. -/
theorem dvd_iterate_zero {G : R → R} {π α β γ : R}
    (hG : HasQuadraticPerturbation G π α β γ) (i : ℕ) :
    π ∣ G^[i] 0 := by
  have h2 := hG.iterate_zero_sub_mem_span_sq i
  rw [Ideal.mem_span_singleton] at h2
  rcases h2 with ⟨v, hv⟩
  refine ⟨β * (∑ j ∈ Finset.range i, α ^ j) + π * v, ?_⟩
  calc G^[i] 0
    _ = (G^[i] 0 - π * β * ∑ j ∈ Finset.range i, α ^ j) +
        π * β * ∑ j ∈ Finset.range i, α ^ j := by ring
    _ = π ^ 2 * v + π * β * ∑ j ∈ Finset.range i, α ^ j := by rw [hv]
    _ = π * (β * (∑ j ∈ Finset.range i, α ^ j) + π * v) := by ring

end HasQuadraticPerturbation

end Polynomial

end QuadraticPerturbationIteration

section SumOfSquaresAndPrimeDivisibility

namespace Nat

section CommRingCast

variable {R : Type*} [CommRing R]

/-- For $p \ge 1$, in any commutative ring $R$,
$6 \sum_{j=0}^{p-2} (j + 1)^2 = (p - 1) p (2 p - 1)$. -/
lemma six_mul_sum_range_sub_one_add_one_sq {p : ℕ} (hp : 1 ≤ p) :
    6 * (∑ j ∈ Finset.range (p - 1), (↑j + 1 : R) ^ 2) =
      (↑p - 1 : R) * ↑p * (2 * ↑p - 1) := by
  rcases Nat.exists_eq_add_of_le' hp with ⟨n, rfl⟩
  rw [Nat.add_sub_cancel, six_mul_sum_range_add_one_sq, Nat.cast_add, Nat.cast_one]
  ring

end CommRingCast

/-- For every $p \in \mathbb{N}$, $6 \mid (p - 1) p (2 p - 1)$ in $\mathbb{Z}$. -/
lemma six_dvd_pred_mul_mul_two_mul_sub_one (p : ℕ) :
    (6 : ℤ) ∣ ((p : ℤ) - 1) * (p : ℤ) * (2 * (p : ℤ) - 1) := by
  rcases p with _ | n
  · simp only [Nat.cast_zero, zero_sub, mul_zero, zero_mul, dvd_zero]
  · refine ⟨∑ j ∈ Finset.range n, (↑j + 1 : ℤ) ^ 2, ?_⟩
    rw [six_mul_sum_range_add_one_sq, Nat.cast_add, Nat.cast_one]
    ring

/-- For every prime $p \ge 5$, $p \mid \sum_{j=0}^{p-2} (j + 1)^2$ in $\mathbb{N}$. -/
lemma prime_dvd_sum_range_sub_one_sq_nat {p : ℕ} (hprime : Nat.Prime p) (hp5 : 5 ≤ p) :
    p ∣ ∑ j ∈ Finset.range (p - 1), (j + 1) ^ 2 := by
  have hndvd6 : ¬ p ∣ 6 := by
    intro hdvd
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hp56 : p = 5 ∨ p = 6 := by omega
    rcases hp56 with rfl | rfl
    · exact absurd hdvd (by decide)
    · exact absurd hprime (by decide)
  have hp1 : 1 ≤ p := by omega
  rcases Nat.exists_eq_add_of_le' hp1 with ⟨n, rfl⟩
  have h6 : 6 * (∑ j ∈ Finset.range n, (j + 1) ^ 2) = (n + 1) * (n * (2 * n + 1)) := by
    rw [six_mul_sum_range_add_one_sq_nat]
    ring
  have hdvd : n + 1 ∣ 6 * ∑ j ∈ Finset.range n, (j + 1) ^ 2 := ⟨n * (2 * n + 1), h6⟩
  have hcop : Nat.Coprime (n + 1) 6 :=
    (Nat.Prime.coprime_iff_not_dvd hprime).mpr hndvd6
  rw [Nat.add_sub_cancel]
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- For every prime $p \ge 5$, $(p : \mathbb{Z}) \mid \sum_{j=0}^{p-2} (j + 1)^2$ in
$\mathbb{Z}$. -/
lemma natCast_dvd_sum_range_sub_one_sq_int {p : ℕ} (hprime : Nat.Prime p) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ ∑ j ∈ Finset.range (p - 1), (↑j + 1 : ℤ) ^ 2 := by
  rcases prime_dvd_sum_range_sub_one_sq_nat hprime hp5 with ⟨k, hk⟩
  refine ⟨(k : ℤ), ?_⟩
  exact_mod_cast hk

/-- For every prime $p \ge 5$, $(p : \mathbb{Z}) \mid \frac{(p - 1) p (2 p - 1)}{6}$ in
$\mathbb{Z}$, where $6$ divides $(p - 1) p (2 p - 1)$ exactly. -/
lemma natCast_dvd_pred_mul_mul_two_mul_sub_one_div_six {p : ℕ} (hprime : Nat.Prime p)
    (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ (((p : ℤ) - 1) * (p : ℤ) * (2 * (p : ℤ) - 1)) / 6 := by
  have hp1 : 1 ≤ p := by omega
  have h6 : ((p : ℤ) - 1) * (p : ℤ) * (2 * (p : ℤ) - 1) =
      6 * ∑ j ∈ Finset.range (p - 1), (↑j + 1 : ℤ) ^ 2 :=
    (six_mul_sum_range_sub_one_add_one_sq (R := ℤ) hp1).symm
  rw [h6, Int.mul_ediv_cancel_left _ (by decide)]
  exact natCast_dvd_sum_range_sub_one_sq_int hprime hp5

end Nat

namespace Ideal

section CommRingSpan

variable {R : Type*} [CommRing R]

/-- For every prime $p \ge 5$, in any commutative ring $R$,
$\sum_{j=0}^{p-2} (j + 1)^2 \in (p)$. -/
lemma sum_range_sub_one_sq_mem_span_natCast {p : ℕ} (hprime : Nat.Prime p) (hp5 : 5 ≤ p) :
    (∑ j ∈ Finset.range (p - 1), (↑j + 1 : R) ^ 2) ∈ Ideal.span {(p : R)} := by
  rcases Nat.prime_dvd_sum_range_sub_one_sq_nat hprime hp5 with ⟨k, hk⟩
  refine Ideal.mem_span_singleton.mpr ⟨k, ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    congr_arg (Nat.cast : ℕ → R) hk

end CommRingSpan

/-- Specialization to the $p$-adic integers $\mathbb{Z}_p$: for every prime $p \ge 5$,
$\sum_{j=0}^{p-2} (j + 1)^2 \in p \mathbb{Z}_p$. -/
lemma sum_range_sub_one_sq_mem_span_padicInt {p : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    (∑ j ∈ Finset.range (p - 1), (↑j + 1 : ℤ_[p]) ^ 2) ∈ Ideal.span {(↑p : ℤ_[p])} :=
  sum_range_sub_one_sq_mem_span_natCast Fact.out hp5

end Ideal

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, when $\alpha - 1 \in (\pi)$, the quadratic perturbation sum is
congruent modulo $(\pi)$ to the sum of squares $\sum_{j=0}^{i-2} (j + 1)^2$. -/
lemma quadPerturbSum_sub_sum_sq_mem_span {α π : R} (hα : α - 1 ∈ Ideal.span {π}) (i : ℕ) :
    (∑ j ∈ Finset.range (i - 1),
        α ^ (i - 2 - j) * (∑ r ∈ Finset.range (j + 1), α ^ r) ^ 2) -
      (∑ j ∈ Finset.range (i - 1), (↑j + 1 : R) ^ 2) ∈ Ideal.span {π} := by
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hpow : α ^ (i - 2 - j) - 1 ∈ Ideal.span {π} := Ideal.pow_sub_one_mem_span hα (i - 2 - j)
  have hsum : (∑ r ∈ Finset.range (j + 1), α ^ r) - (↑j + 1 : R) ∈ Ideal.span {π} := by
    simpa only [Nat.cast_add, Nat.cast_one] using Ideal.sum_pow_sub_natCast_mem_span hα (j + 1)
  have hid :
      α ^ (i - 2 - j) * (∑ r ∈ Finset.range (j + 1), α ^ r) ^ 2 - (↑j + 1 : R) ^ 2 =
        (α ^ (i - 2 - j) - 1) * (∑ r ∈ Finset.range (j + 1), α ^ r) ^ 2 +
          ((∑ r ∈ Finset.range (j + 1), α ^ r) + (↑j + 1 : R)) *
            ((∑ r ∈ Finset.range (j + 1), α ^ r) - (↑j + 1 : R)) := by ring
  rw [hid]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hpow) (Ideal.mul_mem_left _ _ hsum)

namespace HasQuadraticPerturbation

private lemma iterate_odd_zero_sub_mem_span_cube
    {p : ℕ} (hodd : Odd p) {G : R → R} {u β γ c : R}
    (hG : HasQuadraticPerturbation G (p : R) (1 + (p : R) * u) β γ)
    (hc : (∑ j ∈ Finset.range (p - 1), (↑j + 1 : R) ^ 2) - c ∈ Ideal.span {(p : R)}) :
    G^[p] 0 - ((p : R) ^ 2 * β + (p : R) ^ 2 * γ * β ^ 2 * c) ∈ Ideal.span {(p : R) ^ 3} := by
  have hgeom := Ideal.sum_pow_sub_natCast_mem_span_sq_of_odd hodd u
  have hα : (1 + (p : R) * u) - 1 ∈ Ideal.span {(p : R)} :=
    Ideal.mem_span_singleton.mpr ⟨u, by ring⟩
  have hq : quadPerturbSum (1 + (p : R) * u) p - c ∈ Ideal.span {(p : R)} := by
    rw [quadPerturbSum_def]
    convert Ideal.add_mem _ (quadPerturbSum_sub_sum_sq_mem_span hα p) hc using 1
    ring
  have hmain := hG.iterate_zero_sub_quadPerturbSum_mem_span_cube p
  rw [Ideal.mem_span_singleton] at hgeom hq hmain ⊢
  rcases hgeom with ⟨v, hv⟩
  rcases hq with ⟨w, hw⟩
  rcases hmain with ⟨t, ht⟩
  refine ⟨t + β * v + γ * β ^ 2 * w, ?_⟩
  calc G^[p] 0 - ((p : R) ^ 2 * β + (p : R) ^ 2 * γ * β ^ 2 * c)
    _ = (G^[p] 0 - ((p : R) * β * (∑ j ∈ Finset.range p, (1 + (p : R) * u) ^ j) +
          (p : R) ^ 2 * γ * β ^ 2 * quadPerturbSum (1 + (p : R) * u) p)) +
        (p : R) * β * ((∑ j ∈ Finset.range p, (1 + (p : R) * u) ^ j) - (p : R)) +
        (p : R) ^ 2 * γ * β ^ 2 * (quadPerturbSum (1 + (p : R) * u) p - c) := by ring
    _ = (p : R) ^ 3 * t + (p : R) * β * ((p : R) ^ 2 * v) +
        (p : R) ^ 2 * γ * β ^ 2 * ((p : R) * w) := by rw [ht, hv, hw]
    _ = (p : R) ^ 3 * (t + β * v + γ * β ^ 2 * w) := by ring

/-- Over a commutative ring $R$, for a prime $p \ge 5$ and $\alpha = 1 + p u$, if
$(G, p, \alpha, \beta, \gamma)$ satisfies `Polynomial.HasQuadraticPerturbation`, then
$G^{[p]}(0) - p^2 \beta \in (p^3)$. -/
theorem iterate_prime_zero_sub_mem_span_cube_of_ge_five
    {p : ℕ} (hprime : Nat.Prime p) (hp5 : 5 ≤ p) {G : R → R} {u β γ : R}
    (hG : HasQuadraticPerturbation G (p : R) (1 + (p : R) * u) β γ) :
    G^[p] 0 - (p : R) ^ 2 * β ∈ Ideal.span {(p : R) ^ 3} := by
  have hc : (∑ j ∈ Finset.range (p - 1), (↑j + 1 : R) ^ 2) - 0 ∈ Ideal.span {(p : R)} := by
    simpa only [sub_zero] using Ideal.sum_range_sub_one_sq_mem_span_natCast hprime hp5
  simpa only [mul_zero, add_zero] using
    hG.iterate_odd_zero_sub_mem_span_cube (hprime.odd_of_ne_two (by omega)) hc

/-- Over a commutative ring $R$, for $p = 3$ and $\alpha = 1 + 3 u$, if
$(G, 3, \alpha, \beta, \gamma)$ satisfies `Polynomial.HasQuadraticPerturbation`, then
$G^{[3]}(0) - (3^2 \beta + 3^2 \gamma \beta^2 \cdot 5) \in (3^3)$. -/
theorem iterate_three_zero_sub_mem_span_cube
    {G : R → R} {u β γ : R}
    (hG : HasQuadraticPerturbation G (3 : R) (1 + (3 : R) * u) β γ) :
    G^[3] 0 - ((3 : R) ^ 2 * β + (3 : R) ^ 2 * γ * β ^ 2 * 5) ∈ Ideal.span {(3 : R) ^ 3} := by
  have hG' : HasQuadraticPerturbation G ((3 : ℕ) : R) (1 + ((3 : ℕ) : R) * u) β γ := by
    simpa only [Nat.cast_ofNat] using hG
  have hc : (∑ j ∈ Finset.range (3 - 1), (↑j + 1 : R) ^ 2) - 5 ∈ Ideal.span {((3 : ℕ) : R)} := by
    simp only [Nat.reduceSub, Nat.sum_range_two_add_one_sq, sub_self, Submodule.zero_mem]
  simpa only [Nat.cast_ofNat] using hG'.iterate_odd_zero_sub_mem_span_cube (by decide) hc

/-- Over a commutative ring $R$, reduced form for $p = 3$ and $\alpha = 1 + 3 u$: if
$(G, 3, \alpha, \beta, \gamma)$ satisfies `Polynomial.HasQuadraticPerturbation`, then
$G^{[3]}(0) - 3^2(\beta - \gamma \beta^2) \in (3^3)$. -/
theorem iterate_three_zero_sub_three_sq_mul_sub_mem_span_cube
    {G : R → R} {u β γ : R}
    (hG : HasQuadraticPerturbation G (3 : R) (1 + (3 : R) * u) β γ) :
    G^[3] 0 - (3 : R) ^ 2 * (β - γ * β ^ 2) ∈ Ideal.span {(3 : R) ^ 3} := by
  convert Ideal.add_mem _ hG.iterate_three_zero_sub_mem_span_cube
    (Ideal.mem_span_singleton.mpr ⟨2 * γ * β ^ 2, rfl⟩) using 1
  ring

end HasQuadraticPerturbation

end Polynomial

end SumOfSquaresAndPrimeDivisibility

end
