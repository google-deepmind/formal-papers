module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Twisted $q$-Falling Factorials and Algebraic $q$-Derivatives

In $q$-de Rham cohomology and prismatic cohomology over $\mathbb{Z}[q]$, ordinary powers
$(x - y)^d$ deform to characteristic-free twisted $q$-falling factorials
$(x - y)_{q, d} = \prod_{i = 0}^{d - 1} (x - q^i y)$, while the formal derivative deforms to the
algebraic Jackson $q$-derivative $\partial_{q, X}$ intertwined with the $q$-scaling endomorphism
$\sigma_q(X) = q X$. This module develops the algebraic identities of twisted $q$-falling
factorials, polynomial $q$-scaling and Jackson $q$-derivatives, univariate polynomial lifts of
$(x - y)_{q, d}$ in both variables, $q$-Newton basis inversion, Cauchy's twisted $q$-Vandermonde
addition formula, and product linearization.

## Main declarations

- `QAnalogue.qFallingFactorial`: the twisted $q$-falling factorial
  $(x - y)_{q, d} = \prod_{i = 0}^{d - 1} (x - q^i y)$ over a commutative ring.
- `QAnalogue.qFallingFactorial_eq_sum_qBinom`, `QAnalogue.pow_eq_sum_qFallingFactorial`:
  Gauss's $q$-binomial expansion of $(x - y)_{q, n}$ and the inverse $q$-Newton basis expansion
  of $x^m$ around $y$.
- `QAnalogue.polyQScale`, `QAnalogue.polyQDeriv`: the $q$-scaling $A$-algebra endomorphism
  $\sigma_q : A[X] \to_{\mathrm{Alg}} A[X]$ and the algebraic Jackson $q$-derivative
  $\partial_{q, X} : A[X] \to_A A[X]$.
- `QAnalogue.one_sub_mul_X_mul_polyQDeriv`, `QAnalogue.polyQDeriv_mul`,
  `QAnalogue.polyQDeriv_mul'`: the fundamental difference relation
  $(1 - q) X \partial_{q, X}(f) = f - \sigma_q(f)$ and the twisted $q$-Leibniz rules.
- `QAnalogue.polyQFallingFactorialX`, `QAnalogue.polyQFallingFactorialY`,
  `QAnalogue.polyQDeriv_polyQFallingFactorialX_succ`,
  `QAnalogue.polyQDeriv_polyQFallingFactorialY_succ`: univariate polynomial lifts of
  $(x - y)_{q, d}$ in the first and second variables and their Jackson $q$-derivatives.
- `QAnalogue.qBinom_mul_qBinom_add`, `QAnalogue.qFallingFactorial_sub_add`,
  `QAnalogue.qFallingFactorial_pow_mul_self`, `QAnalogue.qFallingFactorial_mul_qFallingFactorial`:
  the three-term Gaussian $q$-binomial identity, Cauchy's twisted $q$-Vandermonde addition
  formula, shifted diagonal evaluation, and product linearization.

## References

* Luis Verde-Star, *A linear algebra approach to monomiality and operational methods*,
  arXiv:2403.06395 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

section TwistedQFallingFactorial

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The twisted $q$-falling factorial $(x - y)_{q, d} = \prod_{i = 0}^{d - 1} (x - q^i y)$ in a
commutative ring `A`. -/
def qFallingFactorial (q x y : A) (d : ℕ) : A := ∏ i ∈ Finset.range d, (x - q ^ i * y)

/-- Explicit product unfolding of `QAnalogue.qFallingFactorial`. -/
lemma qFallingFactorial_def (q x y : A) (d : ℕ) :
    qFallingFactorial q x y d = ∏ i ∈ Finset.range d, (x - q ^ i * y) := rfl

/-- Empty product base case $(x - y)_{q, 0} = 1$ in a commutative ring `A`. -/
@[simp, grind =] lemma qFallingFactorial_zero (q x y : A) :
    qFallingFactorial q x y 0 = 1 := by simp [qFallingFactorial_def]

/-- Degree-one evaluation $(x - y)_{q, 1} = x - y$ in a commutative ring `A`. -/
@[simp, grind =] lemma qFallingFactorial_one (q x y : A) :
    qFallingFactorial q x y 1 = x - y := by simp [qFallingFactorial_def]

/-- Right-step recurrence $(x - y)_{q, d + 1} = (x - y)_{q, d} (x - q^d y)$ in a commutative
ring `A`. -/
@[grind =] lemma qFallingFactorial_succ_right (q x y : A) (d : ℕ) :
    qFallingFactorial q x y (d + 1) = qFallingFactorial q x y d * (x - q ^ d * y) :=
  Finset.prod_range_succ (fun i ↦ x - q ^ i * y) d

/-- Left-shift recurrence $(x - y)_{q, d + 1} = (x - y) (x - q y)_{q, d}$ in a commutative
ring `A`. -/
lemma qFallingFactorial_succ_left (q x y : A) (d : ℕ) :
    qFallingFactorial q x y (d + 1) = (x - y) * qFallingFactorial q x (q * y) d := by
  rw [qFallingFactorial_def, qFallingFactorial_def, Finset.prod_range_succ', pow_zero, one_mul,
    mul_comm _ (x - y)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pow_succ, mul_assoc]

/-- Shift-product identity $(x - y)_{q, m + n} = (x - y)_{q, m} (x - q^m y)_{q, n}$ in a
commutative ring `A`. -/
lemma qFallingFactorial_add (q x y : A) (m n : ℕ) :
    qFallingFactorial q x y (m + n) =
      qFallingFactorial q x y m * qFallingFactorial q x (q ^ m * y) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, qFallingFactorial_succ_right, ih, qFallingFactorial_succ_right, mul_assoc]
    congr 2
    rw [← mul_assoc, ← pow_add, add_comm m n]

/-- Evaluating $(x - y)_{q, d}$ at $y = 0$ recovers $x^d$ in a commutative ring `A`. -/
@[simp, grind =] lemma qFallingFactorial_zero_right (q x : A) (d : ℕ) :
    qFallingFactorial q x 0 d = x ^ d := by simp [qFallingFactorial_def]

/-- Evaluating $(x - y)_{q, d}$ at $x = 0$ gives $(-1)^d q^{\binom{d}{2}} y^d$ in a commutative
ring `A`. -/
lemma qFallingFactorial_zero_left (q y : A) (d : ℕ) :
    qFallingFactorial q 0 y d = (-1 : A) ^ d * q ^ (d.choose 2) * y ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qFallingFactorial_succ_right, ih, zero_sub, choose_two_succ, pow_succ (-1 : A),
      pow_add q, pow_succ y]
    ring

/-- Evaluating $(x - y)_{q, d}$ at $x = 1$ recovers the finite $q$-Pochhammer symbol $(y; q)_d$
in a commutative ring `A`. -/
@[simp, grind =] lemma qFallingFactorial_one_left (q y : A) (d : ℕ) :
    qFallingFactorial q 1 y d = qPochhammer y q d := by
  rw [qFallingFactorial_def, qPochhammer_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- Classical $q = 1$ specialization $(x - y)_{1, d} = (x - y)^d$ in a commutative ring `A`. -/
@[simp, grind =] lemma qFallingFactorial_one_param (x y : A) (d : ℕ) :
    qFallingFactorial 1 x y d = (x - y) ^ d := by simp [qFallingFactorial_def]

/-- Vanishing on the diagonal in positive degree: $(x - x)_{q, d + 1} = 0$ in a commutative
ring `A`. -/
@[simp, grind =] lemma qFallingFactorial_self_succ (q x : A) (d : ℕ) :
    qFallingFactorial q x x (d + 1) = 0 := by
  rw [qFallingFactorial_succ_left, sub_self, zero_mul]

/-- Shifted diagonal evaluation $(x - q x)_{q, d} = x^d (q; q)_d$ in a commutative ring `A`. -/
lemma qFallingFactorial_mul_self (q x : A) (d : ℕ) :
    qFallingFactorial q x (q * x) d = x ^ d * qPochhammer q q d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qFallingFactorial_succ_right, ih, qPochhammer_succ_right, pow_succ]
    ring

/-- Homogeneity under simultaneous scaling: $(c x - c y)_{q, d} = c^d (x - y)_{q, d}$ in a
commutative ring `A`. -/
lemma qFallingFactorial_mul_scale (q c x y : A) (d : ℕ) :
    qFallingFactorial q (c * x) (c * y) d = c ^ d * qFallingFactorial q x y d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qFallingFactorial_succ_right, ih, qFallingFactorial_succ_right, pow_succ]
    ring

/-- Every ring homomorphism between commutative rings preserves `QAnalogue.qFallingFactorial`. -/
lemma map_qFallingFactorial (f : A →+* B) (q x y : A) (d : ℕ) :
    f (qFallingFactorial q x y d) = qFallingFactorial (f q) (f x) (f y) d := by
  simp [qFallingFactorial_def]

/-- Gauss's $q$-binomial expansion for the twisted $q$-falling factorial in a commutative
ring `A`:
$(x - y)_{q, n} = \sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^{n - k} y^k$. -/
theorem qFallingFactorial_eq_sum_qBinom (q x y : A) (n : ℕ) :
    qFallingFactorial q x y n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ (n - k) * y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFallingFactorial_succ_right, ih, Finset.sum_mul]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ (n - k) * y ^ k *
            (x - q ^ n * y) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ (n + 1 - k) * y ^ k +
        ∑ k ∈ Finset.range (n + 1),
          (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
            x ^ (n - k) * y ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      have hqn : q ^ n = q ^ (n - k) * q ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsub, choose_two_succ, hqn, pow_succ x, pow_succ (-1 : A), pow_add q, pow_succ y]
      ring
    rw [hsum]
    rw [Finset.sum_range_succ' (fun k ↦
      (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ (n + 1 - k) * y ^ k) n]
    rw [Finset.sum_range_succ (fun k ↦
      (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
        x ^ (n - k) * y ^ (k + 1)) n]
    rw [Finset.sum_range_succ' (fun k ↦
      (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q (n + 1) k * x ^ (n + 1 - k) * y ^ k) (n + 1)]
    rw [Finset.sum_range_succ (fun k ↦
      (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q (n + 1) (k + 1) *
        x ^ (n + 1 - (k + 1)) * y ^ (k + 1)) n]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp only [hc0, pow_zero, one_mul, qBinom_zero_right, Nat.sub_zero,
      Nat.sub_self, qBinom_self, mul_one, Nat.add_sub_add_right]
    have hmid :
        ∑ k ∈ Finset.range n,
          (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q n (k + 1) *
            x ^ (n - k) * y ^ (k + 1) +
        ∑ k ∈ Finset.range n,
          (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
            x ^ (n - k) * y ^ (k + 1) =
        ∑ k ∈ Finset.range n,
          (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q (n + 1) (k + 1) *
            x ^ (n - k) * y ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qBinom_succ_succ' q n k]
      ring
    calc
      (∑ k ∈ Finset.range n,
          (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q n (k + 1) *
            x ^ (n - k) * y ^ (k + 1) +
          x ^ (n + 1)) +
        ((∑ k ∈ Finset.range n,
          (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
            x ^ (n - k) * y ^ (k + 1)) +
          (-1 : A) ^ (n + 1) * q ^ ((n + 1).choose 2) * y ^ (n + 1))
        = (∑ k ∈ Finset.range n,
            (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q n (k + 1) *
              x ^ (n - k) * y ^ (k + 1) +
          ∑ k ∈ Finset.range n,
            (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * (q ^ (n - k) * qBinom q n k) *
              x ^ (n - k) * y ^ (k + 1)) +
          (-1 : A) ^ (n + 1) * q ^ ((n + 1).choose 2) * y ^ (n + 1) + x ^ (n + 1) := by ring
      _ = (∑ k ∈ Finset.range n,
            (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q (n + 1) (k + 1) *
              x ^ (n - k) * y ^ (k + 1) +
          (-1 : A) ^ (n + 1) * q ^ ((n + 1).choose 2) * y ^ (n + 1)) + x ^ (n + 1) := by
            rw [hmid]

end TwistedQFallingFactorial

section PolyQScale
open scoped Polynomial

variable {A : Type*} [CommSemiring A]

/-- The $q$-scaling $A$-algebra endomorphism $\sigma_q : A[X] \to_{\mathrm{Alg}} A[X]$ over a
commutative semiring `A` sending $X \mapsto q X$. -/
noncomputable def polyQScale (q : A) : A[X] →ₐ[A] A[X] :=
  Polynomial.aeval (Polynomial.C q * Polynomial.X)

/-- Explicit unfolding of `QAnalogue.polyQScale` via `Polynomial.aeval`. -/
lemma polyQScale_def (q : A) (f : A[X]) :
    polyQScale q f = Polynomial.aeval (Polynomial.C q * Polynomial.X) f := rfl

/-- Action of `QAnalogue.polyQScale` on the indeterminate `Polynomial.X`. -/
@[simp, grind =]
lemma polyQScale_X (q : A) : polyQScale q (Polynomial.X : A[X]) = Polynomial.C q * Polynomial.X :=
  Polynomial.aeval_X _

/-- Action of `QAnalogue.polyQScale` on constant polynomials `Polynomial.C a`. -/
@[simp, grind =]
lemma polyQScale_C (q a : A) : polyQScale q (Polynomial.C a) = Polynomial.C a :=
  Polynomial.aeval_C _ a

/-- Action of `QAnalogue.polyQScale` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma polyQScale_monomial (q : A) (n : ℕ) (a : A) :
    polyQScale q (Polynomial.monomial n a) = Polynomial.monomial n (a * q ^ n) := by
  rw [polyQScale_def, Polynomial.aeval_monomial, Polynomial.algebraMap_eq,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluating `QAnalogue.polyQScale q f` at $x$ equals evaluating $f$ at $q x$. -/
@[simp, grind =] lemma eval_polyQScale (q x : A) (f : A[X]) :
    (polyQScale q f).eval x = f.eval (q * x) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => simp [ihg, ihh]
  | monomial n a => simp [mul_pow, mul_assoc]

end PolyQScale

section PolyQDerivSemiring
open scoped Polynomial

variable {A : Type*} [Semiring A]

/-- The algebraic Jackson $q$-derivative $\partial_{q, X} : A[X] \to_A A[X]$ over a semiring `A`,
sending $a X^n \mapsto a [n]_q X^{n - 1}$ for all $n \in \mathbb{N}$ (at $n = 0$, $[0]_q = 0$
annihilates constant terms regardless of truncated natural-number subtraction $0 - 1 = 0$). -/
noncomputable def polyQDeriv (q : A) : A[X] →ₗ[A] A[X] where
  toFun f := f.sum fun n a ↦ Polynomial.monomial (n - 1) (a * qInt q n)
  map_add' f g := by
    rw [Polynomial.sum_add_index] <;>
      simp only [add_mul, forall_const, map_add, zero_mul, map_zero]
  map_smul' r f := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · intro n
      simp

/-- Explicit `Polynomial.sum` unfolding of `QAnalogue.polyQDeriv`. -/
lemma polyQDeriv_def (q : A) (f : A[X]) :
    polyQDeriv q f = f.sum (fun n a ↦ Polynomial.monomial (n - 1) (a * qInt q n)) := rfl

/-- Action of `QAnalogue.polyQDeriv` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma polyQDeriv_monomial (q : A) (n : ℕ) (a : A) :
    polyQDeriv q (Polynomial.monomial n a) = Polynomial.monomial (n - 1) (a * qInt q n) := by
  rw [polyQDeriv_def, Polynomial.sum_monomial_index]
  simp

/-- Constant polynomials have zero Jackson $q$-derivative. -/
@[simp, grind =] lemma polyQDeriv_C (q a : A) : polyQDeriv q (Polynomial.C a) = 0 := by
  rw [← Polynomial.monomial_zero_left, polyQDeriv_monomial, qInt_zero, mul_zero,
    Polynomial.monomial_zero_right]

/-- The Jackson $q$-derivative of `1` vanishes. -/
@[simp, grind =] lemma polyQDeriv_one (q : A) : polyQDeriv q (1 : A[X]) = 0 := by
  simpa using polyQDeriv_C q (1 : A)

/-- The Jackson $q$-derivative of `Polynomial.X` is `1`. -/
@[simp, grind =] lemma polyQDeriv_X (q : A) : polyQDeriv q (Polynomial.X : A[X]) = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, polyQDeriv_monomial, qInt_one_right, mul_one,
    Nat.sub_self, Polynomial.monomial_zero_left, map_one]

/-- The Jackson $q$-derivative of `X ^ n` is `C ([n]_q) * X ^ (n - 1)`. -/
@[simp, grind =] lemma polyQDeriv_X_pow (q : A) (n : ℕ) :
    polyQDeriv q ((Polynomial.X : A[X]) ^ n) =
      Polynomial.C (qInt q n) * Polynomial.X ^ (n - 1) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyQDeriv_monomial, one_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Coefficient formula `(polyQDeriv q f).coeff n = f.coeff (n + 1) * [n + 1]_q`. -/
@[simp, grind =] lemma coeff_polyQDeriv (q : A) (f : A[X]) (n : ℕ) :
    (polyQDeriv q f).coeff n = f.coeff (n + 1) * qInt q (n + 1) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihg, ihh, add_mul]
  | monomial m a =>
    rw [polyQDeriv_monomial, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ.injEq]
      split_ifs with h
      · subst h
        rfl
      · simp

/-- At $q = 1$, `QAnalogue.polyQDeriv` agrees with the classical formal derivative
`Polynomial.derivative`. -/
@[simp, grind =]
lemma polyQDeriv_one_param (f : A[X]) : polyQDeriv (1 : A) f = Polynomial.derivative f := by
  ext n
  rw [coeff_polyQDeriv, Polynomial.coeff_derivative, qInt_one_left, Nat.cast_add, Nat.cast_one]

end PolyQDerivSemiring

section PolyQDerivCommRing
open scoped Polynomial

variable {A : Type*} [CommRing A]

/-- Fundamental difference relation $(1 - q) X \partial_{q, X}(f) = f - \sigma_q(f)$ in $A[X]$
over a commutative ring `A`. -/
theorem one_sub_mul_X_mul_polyQDeriv (q : A) (f : A[X]) :
    Polynomial.C (1 - q) * Polynomial.X * polyQDeriv q f = f - polyQScale q f := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, map_add, mul_add, ihg, ihh]
    ring
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n =>
      rw [polyQDeriv_monomial, polyQScale_monomial, Nat.add_sub_cancel,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      calc
        Polynomial.C (1 - q) * Polynomial.X *
            (Polynomial.C (a * qInt q (n + 1)) * Polynomial.X ^ n)
          = (Polynomial.C (1 - q) * Polynomial.C (a * qInt q (n + 1))) *
              (Polynomial.X ^ n * Polynomial.X) := by ring
        _ = Polynomial.C (a * ((1 - q) * qInt q (n + 1))) * Polynomial.X ^ (n + 1) := by
              rw [← Polynomial.C_mul, ← pow_succ]
              congr 2
              ring
        _ = Polynomial.C (a * (1 - q ^ (n + 1))) * Polynomial.X ^ (n + 1) := by
              rw [one_sub_mul_qInt]
        _ = Polynomial.C a * Polynomial.X ^ (n + 1) -
              Polynomial.C (a * q ^ (n + 1)) * Polynomial.X ^ (n + 1) := by
              rw [mul_sub, mul_one, map_sub, sub_mul]

end PolyQDerivCommRing

section PolyQDerivCommSemiring
open scoped Polynomial

variable {A : Type*} [CommSemiring A]

/-- Twisted $q$-Leibniz rule over a commutative semiring `A`:
$\partial_{q, X}(f g) = \partial_{q, X}(f)\,g + \sigma_q(f)\,\partial_{q, X}(g)$. -/
theorem polyQDeriv_mul (q : A) (f g : A[X]) :
    polyQDeriv q (f * g) = polyQDeriv q f * g + polyQScale q f * polyQDeriv q g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, map_add, ih₁, ih₂]
    ring
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ jh₁ jh₂ =>
      rw [mul_add, map_add, map_add, jh₁, jh₂]
      ring
    | monomial n b =>
      rw [Polynomial.monomial_mul_monomial, polyQDeriv_monomial, polyQDeriv_monomial,
        polyQScale_monomial, polyQDeriv_monomial, Polynomial.monomial_mul_monomial,
        Polynomial.monomial_mul_monomial]
      cases m with
      | zero => simp [mul_assoc]
      | succ m =>
        cases n with
        | zero => simp [mul_right_comm]
        | succ n =>
          have hsub1 : m + 1 + (n + 1) - 1 = m + (n + 1) := by omega
          have hsub2 : m + 1 + n = m + (n + 1) := by omega
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub1, hsub2,
            ← map_add (Polynomial.monomial (m + (n + 1))), qInt_add q (m + 1) (n + 1)]
          congr 1
          ring

/-- Symmetric twisted $q$-Leibniz rule over a commutative semiring `A`:
$\partial_{q, X}(f g) = f\,\partial_{q, X}(g) + \partial_{q, X}(f)\,\sigma_q(g)$. -/
theorem polyQDeriv_mul' (q : A) (f g : A[X]) :
    polyQDeriv q (f * g) = f * polyQDeriv q g + polyQDeriv q f * polyQScale q g := by
  rw [mul_comm f g, polyQDeriv_mul]
  ring

end PolyQDerivCommSemiring

section PolyQFallingFactorialDerivative
open scoped Polynomial

variable {A : Type*} [CommRing A]

/-- Univariate polynomial lift $(X - y)_{q, d} \in A[X]$ of `QAnalogue.qFallingFactorial` in its
first variable over a commutative ring `A`. -/
noncomputable def polyQFallingFactorialX (q y : A) (d : ℕ) : A[X] :=
  qFallingFactorial (Polynomial.C q) Polynomial.X (Polynomial.C y) d

/-- Explicit unfolding of `QAnalogue.polyQFallingFactorialX`. -/
lemma polyQFallingFactorialX_def (q y : A) (d : ℕ) :
    polyQFallingFactorialX q y d =
      qFallingFactorial (Polynomial.C q) Polynomial.X (Polynomial.C y) d := rfl

/-- Degree-zero value `(X - y)_{q, 0} = 1` of `QAnalogue.polyQFallingFactorialX`. -/
@[simp, grind =]
lemma polyQFallingFactorialX_zero (q y : A) : polyQFallingFactorialX q y 0 = 1 :=
  qFallingFactorial_zero _ _ _

/-- Degree-one value `(X - y)_{q, 1} = X - C y` of `QAnalogue.polyQFallingFactorialX`. -/
@[simp, grind =] lemma polyQFallingFactorialX_one (q y : A) :
    polyQFallingFactorialX q y 1 = Polynomial.X - Polynomial.C y := qFallingFactorial_one _ _ _

/-- Right-step recurrence $(X - y)_{q, d + 1} = (X - y)_{q, d} (X - q^d y)$ in $A[X]$. -/
lemma polyQFallingFactorialX_succ_right (q y : A) (d : ℕ) :
    polyQFallingFactorialX q y (d + 1) =
      polyQFallingFactorialX q y d * (Polynomial.X - Polynomial.C (q ^ d * y)) := by
  rw [polyQFallingFactorialX_def, qFallingFactorial_succ_right, ← polyQFallingFactorialX_def,
    map_mul, map_pow]

/-- Left-shift recurrence $(X - y)_{q, d + 1} = (X - y) (X - q y)_{q, d}$ in $A[X]$. -/
lemma polyQFallingFactorialX_succ_left (q y : A) (d : ℕ) :
    polyQFallingFactorialX q y (d + 1) =
      (Polynomial.X - Polynomial.C y) * polyQFallingFactorialX q (q * y) d := by
  rw [polyQFallingFactorialX_def, qFallingFactorial_succ_left, ← map_mul]
  rfl

/-- Evaluating `QAnalogue.polyQFallingFactorialX q y d` at $x$ recovers
`QAnalogue.qFallingFactorial q x y d`. -/
@[simp, grind =] lemma eval_polyQFallingFactorialX (q x y : A) (d : ℕ) :
    (polyQFallingFactorialX q y d).eval x = qFallingFactorial q x y d := by
  simpa [polyQFallingFactorialX_def] using
    map_qFallingFactorial (Polynomial.evalRingHom x)
      (Polynomial.C q) Polynomial.X (Polynomial.C y) d

/-- Action of the algebraic Jackson $q$-derivative $\partial_{q, X}$ on $(X - y)_{q, d + 1}$:
$\partial_{q, X}((X - y)_{q, d + 1}) = [d + 1]_q (X - y)_{q, d}$ in $A[X]$. -/
@[simp, grind =] theorem polyQDeriv_polyQFallingFactorialX_succ (q y : A) (d : ℕ) :
    polyQDeriv q (polyQFallingFactorialX q y (d + 1)) =
      Polynomial.C (qInt q (d + 1)) * polyQFallingFactorialX q y d := by
  rw [polyQFallingFactorialX_def, polyQFallingFactorialX_def,
    qFallingFactorial_eq_sum_qBinom, qFallingFactorial_eq_sum_qBinom,
    map_sum, Finset.mul_sum, Finset.sum_range_succ]
  have hlast :
      polyQDeriv q ((-1 : A[X]) ^ (d + 1) * Polynomial.C q ^ ((d + 1).choose 2) *
        qBinom (Polynomial.C q) (d + 1) (d + 1) * Polynomial.X ^ (d + 1 - (d + 1)) *
        Polynomial.C y ^ (d + 1)) = 0 := by
    rw [Nat.sub_self, pow_zero, mul_one, qBinom_self, mul_one]
    have hconst : (-1 : A[X]) ^ (d + 1) * Polynomial.C q ^ ((d + 1).choose 2) *
        Polynomial.C y ^ (d + 1) =
        Polynomial.C ((-1 : A) ^ (d + 1) * q ^ ((d + 1).choose 2) * y ^ (d + 1)) := by
      simp
    rw [hconst, polyQDeriv_C]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : d + 1 - k - 1 = d - k := by
    have hlt : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  have hcoeff : (-1 : A[X]) ^ k * Polynomial.C q ^ (k.choose 2) *
      qBinom (Polynomial.C q) (d + 1) k * Polynomial.X ^ (d + 1 - k) * Polynomial.C y ^ k =
      ((-1 : A) ^ k * q ^ (k.choose 2) * qBinom q (d + 1) k * y ^ k) •
        (Polynomial.X : A[X]) ^ (d + 1 - k) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    simp only [map_mul, map_pow, map_neg, map_one, map_qBinom]
    ring
  rw [hcoeff, LinearMap.map_smul, polyQDeriv_X_pow, hsub, Algebra.smul_def,
    Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  have habs : (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q (d + 1) k * y ^ k *
      qInt q (d + 1 - k) =
      qInt q (d + 1) * ((-1 : A) ^ k * q ^ (k.choose 2) * qBinom q d k * y ^ k) := by
    calc
      (-1 : A) ^ k * q ^ (k.choose 2) * qBinom q (d + 1) k * y ^ k * qInt q (d + 1 - k)
        = (-1 : A) ^ k * q ^ (k.choose 2) * y ^ k *
            (qBinom q (d + 1) k * qInt q (d + 1 - k)) := by ring
      _ = (-1 : A) ^ k * q ^ (k.choose 2) * y ^ k *
            (qInt q (d + 1) * qBinom q d k) := by rw [qBinom_mul_qInt_sub]
      _ = qInt q (d + 1) * ((-1 : A) ^ k * q ^ (k.choose 2) * qBinom q d k * y ^ k) := by ring
  rw [habs]
  simp only [map_mul, map_pow, map_neg, map_one, map_qBinom]
  ring

/-- Univariate polynomial lift $(x - X)_{q, d} \in A[X]$ of `QAnalogue.qFallingFactorial` in its
second variable over a commutative ring `A`. -/
noncomputable def polyQFallingFactorialY (q x : A) (d : ℕ) : A[X] :=
  qFallingFactorial (Polynomial.C q) (Polynomial.C x) Polynomial.X d

/-- Explicit unfolding of `QAnalogue.polyQFallingFactorialY`. -/
lemma polyQFallingFactorialY_def (q x : A) (d : ℕ) :
    polyQFallingFactorialY q x d =
      qFallingFactorial (Polynomial.C q) (Polynomial.C x) Polynomial.X d := rfl

/-- Degree-zero value `(x - X)_{q, 0} = 1` of `QAnalogue.polyQFallingFactorialY`. -/
@[simp, grind =]
lemma polyQFallingFactorialY_zero (q x : A) : polyQFallingFactorialY q x 0 = 1 :=
  qFallingFactorial_zero _ _ _

/-- Degree-one value `(x - X)_{q, 1} = C x - X` of `QAnalogue.polyQFallingFactorialY`. -/
@[simp, grind =] lemma polyQFallingFactorialY_one (q x : A) :
    polyQFallingFactorialY q x 1 = Polynomial.C x - Polynomial.X :=
  qFallingFactorial_one _ _ _

/-- Evaluating `QAnalogue.polyQFallingFactorialY q x d` at $y$ recovers
`QAnalogue.qFallingFactorial q x y d`. -/
@[simp, grind =] lemma eval_polyQFallingFactorialY (q x y : A) (d : ℕ) :
    (polyQFallingFactorialY q x d).eval y = qFallingFactorial q x y d := by
  simpa [polyQFallingFactorialY_def] using
    map_qFallingFactorial (Polynomial.evalRingHom y)
      (Polynomial.C q) (Polynomial.C x) Polynomial.X d

/-- Action of the algebraic Jackson $q$-derivative $\partial_{q, Y}$ in the second variable on
$(x - Y)_{q, d + 1}$:
$\partial_{q, Y}((x - Y)_{q, d + 1}) = -[d + 1]_q (x - q Y)_{q, d}$ in $A[Y]$. -/
@[simp, grind =] theorem polyQDeriv_polyQFallingFactorialY_succ (q x : A) (d : ℕ) :
    polyQDeriv q (polyQFallingFactorialY q x (d + 1)) =
      -(Polynomial.C (qInt q (d + 1)) *
        qFallingFactorial (Polynomial.C q) (Polynomial.C x) (Polynomial.C q * Polynomial.X) d) := by
  rw [polyQFallingFactorialY_def, qFallingFactorial_eq_sum_qBinom, qFallingFactorial_eq_sum_qBinom,
    map_sum, Finset.mul_sum, Finset.sum_range_succ', ← Finset.sum_neg_distrib]
  have hzero :
      polyQDeriv q ((-1 : A[X]) ^ 0 * Polynomial.C q ^ (Nat.choose 0 2) *
        qBinom (Polynomial.C q) (d + 1) 0 * Polynomial.C x ^ (d + 1 - 0) *
        Polynomial.X ^ 0) = 0 := by
    have hc0 : Nat.choose 0 2 = 0 := rfl
    rw [hc0, pow_zero, pow_zero, pow_zero, qBinom_zero_right, Nat.sub_zero,
      one_mul, one_mul, one_mul, mul_one, ← map_pow, polyQDeriv_C]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : (-1 : A[X]) ^ (k + 1) * Polynomial.C q ^ ((k + 1).choose 2) *
      qBinom (Polynomial.C q) (d + 1) (k + 1) * Polynomial.C x ^ (d + 1 - (k + 1)) *
      Polynomial.X ^ (k + 1) =
      ((-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q (d + 1) (k + 1) *
        x ^ (d - k)) • (Polynomial.X : A[X]) ^ (k + 1) := by
    rw [Nat.add_sub_add_right, Algebra.smul_def, Polynomial.algebraMap_eq]
    simp only [map_mul, map_pow, map_neg, map_one, map_qBinom]
  rw [hcoeff, LinearMap.map_smul, polyQDeriv_X_pow, Nat.add_sub_cancel,
    Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  have habs : (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q (d + 1) (k + 1) *
      x ^ (d - k) * qInt q (k + 1) =
      -(qInt q (d + 1) * ((-1 : A) ^ k * q ^ (k.choose 2) * qBinom q d k *
        x ^ (d - k) * q ^ k)) := by
    calc
      (-1 : A) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q (d + 1) (k + 1) *
          x ^ (d - k) * qInt q (k + 1)
        = (-1 : A) ^ (k + 1) * q ^ (k + k.choose 2) * x ^ (d - k) *
            (qBinom q (d + 1) (k + 1) * qInt q (k + 1)) := by
            rw [choose_two_succ]
            ring
      _ = (-1 : A) ^ (k + 1) * (q ^ k * q ^ (k.choose 2)) * x ^ (d - k) *
            (qInt q (d + 1) * qBinom q d k) := by
            rw [pow_add q k (k.choose 2), qBinom_succ_mul_qInt]
      _ = -(qInt q (d + 1) * ((-1 : A) ^ k * q ^ (k.choose 2) * qBinom q d k *
            x ^ (d - k) * q ^ k)) := by
            rw [pow_succ (-1 : A)]
            ring
  rw [habs, map_neg, neg_mul]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one, map_qBinom, mul_pow]
  ring

end PolyQFallingFactorialDerivative

section QVandermondeAndLinearization
open scoped Polynomial

variable {A : Type*} [CommRing A]

/-- $q$-Newton basis expansion of $x^m$ around $y$ in a commutative ring `A`:
$x^m = \sum_{k = 0}^m \binom{m}{k}_q y^{m - k} (x - y)_{q, k}$. -/
theorem pow_eq_sum_qFallingFactorial (q x y : A) (m : ℕ) :
    x ^ m = ∑ k ∈ Finset.range (m + 1), qBinom q m k * y ^ (m - k) * qFallingFactorial q x y k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hsum :
        ∑ k ∈ Finset.range (m + 1), qBinom q m k * y ^ (m - k) * qFallingFactorial q x y k * x =
        ∑ k ∈ Finset.range (m + 1),
          qBinom q m k * y ^ (m - k) * qFallingFactorial q x y (k + 1) +
        ∑ k ∈ Finset.range (m + 1),
          (q ^ k * qBinom q m k) * y ^ (m + 1 - k) * qFallingFactorial q x y k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : m + 1 - k = (m - k) + 1 := by
        have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega
      rw [qFallingFactorial_succ_right, hsub, pow_succ y]
      ring
    rw [hsum]
    rw [Finset.sum_range_succ (fun k ↦
      qBinom q m k * y ^ (m - k) * qFallingFactorial q x y (k + 1)) m]
    rw [Finset.sum_range_succ' (fun k ↦
      (q ^ k * qBinom q m k) * y ^ (m + 1 - k) * qFallingFactorial q x y k) m]
    rw [Finset.sum_range_succ' (fun k ↦
      qBinom q (m + 1) k * y ^ (m + 1 - k) * qFallingFactorial q x y k) (m + 1)]
    rw [Finset.sum_range_succ (fun k ↦
      qBinom q (m + 1) (k + 1) * y ^ (m + 1 - (k + 1)) * qFallingFactorial q x y (k + 1)) m]
    simp only [Nat.sub_self, pow_zero, qBinom_self, one_mul, qBinom_zero_right, Nat.sub_zero,
      qFallingFactorial_zero, mul_one, Nat.add_sub_add_right]
    have hmid :
        ∑ k ∈ Finset.range m,
          qBinom q m k * y ^ (m - k) * qFallingFactorial q x y (k + 1) +
        ∑ k ∈ Finset.range m,
          q ^ (k + 1) * qBinom q m (k + 1) * y ^ (m - k) * qFallingFactorial q x y (k + 1) =
        ∑ k ∈ Finset.range m,
          qBinom q (m + 1) (k + 1) * y ^ (m - k) * qFallingFactorial q x y (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qBinom_succ_succ]
      ring
    calc
      (∑ k ∈ Finset.range m, qBinom q m k * y ^ (m - k) * qFallingFactorial q x y (k + 1) +
          qFallingFactorial q x y (m + 1)) +
        (∑ k ∈ Finset.range m,
            q ^ (k + 1) * qBinom q m (k + 1) * y ^ (m - k) * qFallingFactorial q x y (k + 1) +
          y ^ (m + 1))
        = (∑ k ∈ Finset.range m, qBinom q m k * y ^ (m - k) * qFallingFactorial q x y (k + 1) +
          ∑ k ∈ Finset.range m,
            q ^ (k + 1) * qBinom q m (k + 1) * y ^ (m - k) * qFallingFactorial q x y (k + 1)) +
          qFallingFactorial q x y (m + 1) + y ^ (m + 1) := by ring
      _ = (∑ k ∈ Finset.range m,
            qBinom q (m + 1) (k + 1) * y ^ (m - k) * qFallingFactorial q x y (k + 1) +
          qFallingFactorial q x y (m + 1)) + y ^ (m + 1) := by rw [hmid]

/-- Three-term Gaussian $q$-binomial identity in any semiring `S`: for $r + k \le n$,
$\binom{n}{r + k}_q \binom{r + k}{k}_q = \binom{n}{k}_q \binom{n - k}{r}_q$. -/
theorem qBinom_mul_qBinom_add {S : Type*} [Semiring S] (q : S) {n r k : ℕ} (h : r + k ≤ n) :
    qBinom q n (r + k) * qBinom q (r + k) k =
      qBinom q n k * qBinom q (n - k) r := by
  have hpolyZ :
      polyQBinom ℤ n (r + k) * polyQBinom ℤ (r + k) k =
        polyQBinom ℤ n k * polyQBinom ℤ (n - k) r := by
    refine (isRegular_polyQFactorial ℤ k).right ?_
    refine (isRegular_polyQFactorial ℤ r).right ?_
    refine (isRegular_polyQFactorial ℤ (n - (r + k))).right ?_
    have hk : k ≤ r + k := Nat.le_add_left k r
    have hkn : k ≤ n := by omega
    have hr : r ≤ n - k := by omega
    have hsub1 : r + k - k = r := Nat.add_sub_cancel r k
    have hsub2 : n - k - r = n - (r + k) := by omega
    have eqL1 : polyQBinom ℤ (r + k) k * polyQFactorial ℤ k * polyQFactorial ℤ r =
        polyQFactorial ℤ (r + k) := by
      simpa [polyQBinom_def, polyQFactorial_def, hsub1, mul_assoc] using
        qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hk
    have eqL2 : polyQBinom ℤ n (r + k) * polyQFactorial ℤ (r + k) *
        polyQFactorial ℤ (n - (r + k)) = polyQFactorial ℤ n := by
      simpa [polyQBinom_def, polyQFactorial_def, mul_assoc] using
        qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) h
    have eqR1 : polyQBinom ℤ (n - k) r * polyQFactorial ℤ r *
        polyQFactorial ℤ (n - (r + k)) = polyQFactorial ℤ (n - k) := by
      simpa [polyQBinom_def, polyQFactorial_def, hsub2, mul_assoc] using
        qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hr
    have eqR2 : polyQBinom ℤ n k * polyQFactorial ℤ k * polyQFactorial ℤ (n - k) =
        polyQFactorial ℤ n := by
      simpa [polyQBinom_def, polyQFactorial_def, mul_assoc] using
        qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hkn
    calc
      polyQBinom ℤ n (r + k) * polyQBinom ℤ (r + k) k * polyQFactorial ℤ k *
          polyQFactorial ℤ r * polyQFactorial ℤ (n - (r + k))
        = polyQBinom ℤ n (r + k) *
            (polyQBinom ℤ (r + k) k * polyQFactorial ℤ k * polyQFactorial ℤ r) *
            polyQFactorial ℤ (n - (r + k)) := by ring
      _ = polyQBinom ℤ n (r + k) * polyQFactorial ℤ (r + k) *
            polyQFactorial ℤ (n - (r + k)) := by rw [eqL1]
      _ = polyQFactorial ℤ n := eqL2
      _ = polyQBinom ℤ n k * polyQFactorial ℤ k * polyQFactorial ℤ (n - k) := eqR2.symm
      _ = polyQBinom ℤ n k * polyQFactorial ℤ k *
            (polyQBinom ℤ (n - k) r * polyQFactorial ℤ r *
              polyQFactorial ℤ (n - (r + k))) := by rw [eqR1]
      _ = polyQBinom ℤ n k * polyQBinom ℤ (n - k) r * polyQFactorial ℤ k *
            polyQFactorial ℤ r * polyQFactorial ℤ (n - (r + k)) := by ring
  have hpolyN :
      polyQBinom ℕ n (r + k) * polyQBinom ℕ (r + k) k =
        polyQBinom ℕ n k * polyQBinom ℕ (n - k) r := by
    refine Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    simpa [Polynomial.map_mul, map_polyQBinom] using hpolyZ
  let φ : ℕ[X] →+* S := Polynomial.eval₂RingHom' (Nat.castRingHom S) q fun c ↦ Nat.cast_commute c q
  have hX : φ Polynomial.X = q := Polynomial.eval₂_X _ _
  simpa only [φ, map_mul, polyQBinom_def, map_qBinom, hX] using congrArg φ hpolyN

private lemma sum_range_sub_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (T : ℕ → ℕ → M)
    (hvan : ∀ r k, r ≤ n → k ≤ n → n < r + k → T r k = 0) :
    (∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - r + 1), T r k) =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1), T r k := by
  have hL :
      (∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - r + 1), T r k) =
        ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), T r k := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrl : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnk ↦ ?_
    simp only [Finset.mem_range] at hk hnk
    exact hvan r k hrl (by omega) (by omega)
  have hR :
      (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1), T r k) =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), T r k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnr ↦ ?_
    simp only [Finset.mem_range] at hr hnr
    exact hvan r k (by omega) hkl (by omega)
  rw [hL, hR, Finset.sum_comm]

/-- Cauchy's twisted $q$-Vandermonde addition identity in a commutative ring `A`:
$(x - z)_{q, n} = \sum_{k = 0}^n \binom{n}{k}_q (x - y)_{q, k} (y - z)_{q, n - k}$. -/
theorem qFallingFactorial_sub_add (q x y z : A) (n : ℕ) :
    qFallingFactorial q x z n =
      ∑ k ∈ Finset.range (n + 1),
        qBinom q n k * qFallingFactorial q x y k * qFallingFactorial q y z (n - k) := by
  rw [qFallingFactorial_eq_sum_qBinom q x z n]
  calc
    ∑ r ∈ Finset.range (n + 1),
        (-1 : A) ^ r * q ^ (r.choose 2) * qBinom q n r * x ^ (n - r) * z ^ r
      = ∑ r ∈ Finset.range (n + 1),
          (-1 : A) ^ r * q ^ (r.choose 2) * qBinom q n r *
            (∑ k ∈ Finset.range (n - r + 1),
              qBinom q (n - r) k * y ^ (n - r - k) * qFallingFactorial q x y k) * z ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_eq_sum_qFallingFactorial q x y (n - r)]
    _ = ∑ r ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n - r + 1),
            qBinom q n k * qFallingFactorial q x y k *
              ((-1 : A) ^ r * q ^ (r.choose 2) * qBinom q (n - k) r *
                y ^ (n - k - r) * z ^ r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrl : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl : k ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hrk : k + r ≤ n := by omega
          have htri : qBinom q n r * qBinom q (n - r) k =
              qBinom q n k * qBinom q (n - k) r := by
            calc
              qBinom q n r * qBinom q (n - r) k
                = qBinom q n (k + r) * qBinom q (k + r) r := (qBinom_mul_qBinom_add q hrk).symm
              _ = qBinom q n (r + k) * qBinom q (r + k) k := by
                  have hkr : r ≤ r + k := Nat.le_add_right r k
                  rw [add_comm k r, ← qBinom_sub_self q hkr, Nat.add_sub_cancel_left]
              _ = qBinom q n k * qBinom q (n - k) r := qBinom_mul_qBinom_add q (by omega)
          have hsub : n - r - k = n - k - r := by omega
          rw [hsub]
          calc
            (-1 : A) ^ r * q ^ (r.choose 2) * qBinom q n r *
                (qBinom q (n - r) k * y ^ (n - k - r) * qFallingFactorial q x y k) * z ^ r
              = (-1 : A) ^ r * q ^ (r.choose 2) * (qBinom q n r * qBinom q (n - r) k) *
                  qFallingFactorial q x y k * y ^ (n - k - r) * z ^ r := by ring
            _ = qBinom q n k * qFallingFactorial q x y k *
                  ((-1 : A) ^ r * q ^ (r.choose 2) * qBinom q (n - k) r *
                    y ^ (n - k - r) * z ^ r) := by
                  rw [htri]
                  ring
    _ = ∑ k ∈ Finset.range (n + 1),
          ∑ r ∈ Finset.range (n - k + 1),
            qBinom q n k * qFallingFactorial q x y k *
              ((-1 : A) ^ r * q ^ (r.choose 2) * qBinom q (n - k) r *
                y ^ (n - k - r) * z ^ r) := by
          refine sum_range_sub_comm n _ fun r k _ hkl hgt ↦ ?_
          have hlt : n - k < r := by omega
          simp [qBinom_eq_zero_of_lt q hlt]
    _ = ∑ k ∈ Finset.range (n + 1),
          qBinom q n k * qFallingFactorial q x y k * qFallingFactorial q y z (n - k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, ← qFallingFactorial_eq_sum_qBinom q y z (n - k)]

/-- Shifted diagonal evaluation
$(q^m y - y)_{q, d} = q^{\binom{d}{2}} (q - 1)^d y^d \binom{m}{d}_q [d]_q!$ in a commutative
ring `A`. -/
theorem qFallingFactorial_pow_mul_self (q y : A) (m d : ℕ) :
    qFallingFactorial q (q ^ m * y) y d =
      q ^ (d.choose 2) * (q - 1) ^ d * y ^ d * qBinom q m d * qFactorial q d := by
  induction d with
  | zero =>
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp [hc0]
  | succ d ih =>
    by_cases hlt : d < m
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hsub : m' + 1 = (m' + 1 - d) + d := by omega
      have hfactor : q ^ (m' + 1) * y - q ^ d * y =
          q ^ d * (q - 1) * y * qInt q (m' + 1 - d) := by
        calc
          q ^ (m' + 1) * y - q ^ d * y
            = q ^ d * y * (q ^ (m' + 1 - d) - 1) := by
                nth_rw 1 [hsub, pow_add]
                ring
          _ = q ^ d * y * (qInt q (m' + 1 - d) * (q - 1)) := by rw [← qInt_mul_sub_one]
          _ = q ^ d * (q - 1) * y * qInt q (m' + 1 - d) := by ring
      have hbin : qBinom q (m' + 1) d * qInt q (m' + 1 - d) =
          qBinom q (m' + 1) (d + 1) * qInt q (d + 1) := by
        rw [qBinom_mul_qInt_sub q m' d, ← qBinom_succ_mul_qInt q m' d]
      rw [qFallingFactorial_succ_right, ih, hfactor, choose_two_succ, pow_add q d (d.choose 2),
        pow_succ (q - 1), pow_succ y, qFactorial_succ]
      calc
        q ^ (d.choose 2) * (q - 1) ^ d * y ^ d * qBinom q (m' + 1) d * qFactorial q d *
            (q ^ d * (q - 1) * y * qInt q (m' + 1 - d))
          = q ^ d * q ^ (d.choose 2) * ((q - 1) ^ d * (q - 1)) * (y ^ d * y) *
              (qBinom q (m' + 1) d * qInt q (m' + 1 - d)) * qFactorial q d := by ring
        _ = q ^ d * q ^ (d.choose 2) * ((q - 1) ^ d * (q - 1)) * (y ^ d * y) *
              qBinom q (m' + 1) (d + 1) * (qFactorial q d * qInt q (d + 1)) := by
              rw [hbin]
              ring
    · have hgt : m < d + 1 := by omega
      rw [qBinom_eq_zero_of_lt q hgt, mul_zero, zero_mul]
      have hmem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr hgt
      rw [qFallingFactorial_def]
      exact Finset.prod_eq_zero hmem (sub_self _)

/-- Product linearization identity for twisted $q$-falling factorials in a commutative ring `A`:
$(x - y)_{q, m} (x - y)_{q, n} =
\sum_{k = 0}^n \binom{n}{k}_q (x - y)_{q, m + k} (q^m y - y)_{q, n - k}$. -/
theorem qFallingFactorial_mul_qFallingFactorial (q x y : A) (m n : ℕ) :
    qFallingFactorial q x y m * qFallingFactorial q x y n =
      ∑ k ∈ Finset.range (n + 1),
        qBinom q n k * qFallingFactorial q x y (m + k) *
          qFallingFactorial q (q ^ m * y) y (n - k) := by
  rw [qFallingFactorial_sub_add q x (q ^ m * y) y n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    qFallingFactorial q x y m *
        (qBinom q n k * qFallingFactorial q x (q ^ m * y) k *
          qFallingFactorial q (q ^ m * y) y (n - k))
      = qBinom q n k * (qFallingFactorial q x y m * qFallingFactorial q x (q ^ m * y) k) *
          qFallingFactorial q (q ^ m * y) y (n - k) := by ring
    _ = qBinom q n k * qFallingFactorial q x y (m + k) *
          qFallingFactorial q (q ^ m * y) y (n - k) := by rw [← qFallingFactorial_add]

end QVandermondeAndLinearization

end QAnalogue
