module

public import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Krawtchouk Polynomials, Generating Functions, and Recurrences

Foundational theory of general one-variable Krawtchouk polynomials over commutative rings,
two-valued Bernoulli centering and variance quadratics, univariate and homogeneous
generating-function expansions, sample-path product formulas, direct bridges to
`TauCeti.krawtchouk`, Pascal and martingale recurrences, and the division-free square identity.

## Main declarations

- `Krawtchouk.bernoulliGenMean`, `Krawtchouk.bernoulliMean`, `Krawtchouk.bernoulliVar`: mean of a
  general two-valued Bernoulli variable, standard mean $\mu = \lambda p$, and variance
  $\sigma^2 = \lambda^2 p q$, with `_def` and `@[simp, grind =] _eq` APIs.
- `Krawtchouk.mul_sub_eq_centered_sq_sub`, `Krawtchouk.bernoulli_centered_sq_eq`,
  `Krawtchouk.bernoulli_centered_sq_eq_var`: centered Bernoulli quadratic identity
  $(X - \lambda p)^2 = \lambda(q - p)(X - \lambda p) + \lambda^2 p q$.
- `Krawtchouk.coeff`, `Krawtchouk.genFun`, `Krawtchouk.map_coeff`,
  `Krawtchouk.eq_of_sum_X_pow_mul_C_eq`: general Krawtchouk coefficients $k_n(j, N)$ and
  generating function $G_N(v) = (1 + \lambda q v)^{N - j} (1 - \lambda p v)^j$.
- `Krawtchouk.coeff_one_one_sub_one_eq_tauCeti`, `Krawtchouk.tauCeti_cast_eq_coeff`,
  `Krawtchouk.coeff_one_one_one_eq_tauCeti_two`: direct bridges to `TauCeti.krawtchouk`.
- `Krawtchouk.sum_pow_mul_coeff`, `Krawtchouk.genFun_eq_sum`,
  `Krawtchouk.prod_one_add_mul_centered_eq_genFun`,
  `Krawtchouk.prod_one_add_mul_centered_eq_sum_coeff`: homogeneous and univariate
  generating-function expansions and sample-path product representation.
- `Krawtchouk.coeff_succ_N`, `Krawtchouk.coeff_succ_j_succ_N`,
  `Krawtchouk.coeff_martingale_recurrence`, `Krawtchouk.coeff_square_identity`: Pascal recurrences,
  algebraic martingale recurrence, and division-free square identity.

## References

* Quentin Labriet, Lucia Morey, Luc Vinet, *Algebraic interpretation of discrete families of
  matrix valued orthogonal polynomials*, arXiv:2510.25948 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Krawtchouk

open Finset Nat Polynomial

/-! ### Two-Valued Bernoulli Centering and Variance Quadratic -/

section BernoulliSemiring

variable {R : Type*} [CommSemiring R]

/-- Mean $p a + q b$ of a two-valued Bernoulli variable taking values $a, b$ with weights
$p, q$. -/
def bernoulliGenMean (p q a b : R) : R :=
  p * a + q * b

/-- Definitional unfolding of `Krawtchouk.bernoulliGenMean`. -/
theorem bernoulliGenMean_def (p q a b : R) :
    bernoulliGenMean p q a b = p * a + q * b :=
  rfl

/-- Simplification of `Krawtchouk.bernoulliGenMean`. -/
@[simp, grind =]
theorem bernoulliGenMean_eq (p q a b : R) :
    bernoulliGenMean p q a b = p * a + q * b :=
  rfl

/-- Standard Bernoulli mean $\mu = \lambda p$ for a variable taking values $\lambda$ and $0$ with
weights $p$ and $q$. -/
def bernoulliMean (lam p : R) : R :=
  lam * p

/-- Definitional unfolding of `Krawtchouk.bernoulliMean`. -/
theorem bernoulliMean_def (lam p : R) :
    bernoulliMean lam p = lam * p :=
  rfl

/-- Simplification of `Krawtchouk.bernoulliMean`. -/
@[simp, grind =]
theorem bernoulliMean_eq (lam p : R) :
    bernoulliMean lam p = lam * p :=
  rfl

/-- Variance $\sigma^2 = \lambda^2 p q$ of a two-valued Bernoulli variable with step $\lambda$ and
weights $p, q$. -/
def bernoulliVar (lam p q : R) : R :=
  lam ^ 2 * p * q

/-- Definitional unfolding of `Krawtchouk.bernoulliVar`. -/
theorem bernoulliVar_def (lam p q : R) :
    bernoulliVar lam p q = lam ^ 2 * p * q :=
  rfl

/-- Simplification of `Krawtchouk.bernoulliVar`. -/
@[simp, grind =]
theorem bernoulliVar_eq (lam p q : R) :
    bernoulliVar lam p q = lam ^ 2 * p * q :=
  rfl

/-- Sum of $N$ bits taking value $0$ on a subset $S$ of cardinality $j$ and $1$ on $S^c$:
$\sum_{i=1}^N b_i = N - j$. -/
theorem bitsSampleSum_eq {N j : ℕ} (S : Finset (Fin N)) (hS : S.card = j) :
    (∑ i : Fin N, if i ∈ S then (0 : R) else 1) = ((N - j : ℕ) : R) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcompl : (Finset.univ.filter (· ∉ S)).card = N - j := by
    rw [show Finset.univ.filter (· ∉ S) = Finset.univ \ S by ext x; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  rw [hcompl]

end BernoulliSemiring

section BernoulliCentering

variable {R : Type*} [CommRing R]

/-- Sum of $N$ signs taking value $-1$ on a subset $S$ of cardinality $j$ and $1$ on $S^c$:
$\sum_{i=1}^N s_i = N - 2 j$. -/
theorem signsSampleSum_eq {N j : ℕ} (S : Finset (Fin N)) (hS : S.card = j) :
    (∑ i : Fin N, if i ∈ S then (-1 : R) else 1) = (N : R) - 2 * (j : R) := by
  have hj : j ≤ N := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin N)
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hS_f : (Finset.univ.filter (· ∈ S)).card = j := by
    rw [show Finset.univ.filter (· ∈ S) = S by ext x; simp, hS]
  have hSc_f : (Finset.univ.filter (· ∉ S)).card = N - j := by
    rw [show Finset.univ.filter (· ∉ S) = Finset.univ \ S by ext x; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  rw [hS_f, hSc_f, Nat.cast_sub hj]
  ring

/-- Centered upper value of a Bernoulli bit: $1 - \mathrm{bernoulliMean}\, 1\, p = q$ when
$p + q = 1$. -/
theorem centered_bit_one {p q : R} (hpq : p + q = 1) :
    (1 : R) - bernoulliMean 1 p = q := by
  simp only [bernoulliMean_eq, one_mul]
  linear_combination -hpq

/-- Centered lower value of a Bernoulli bit: $0 - \mathrm{bernoulliMean}\, 1\, p = -p$. -/
theorem centered_bit_zero (p : R) :
    (0 : R) - bernoulliMean 1 p = -p := by
  simp [bernoulliMean_eq]

/-- Centered upper value around `bernoulliGenMean`: if $p + q = 1$, then
$a - (p a + q b) = (a - b) q$. -/
theorem bernoulliGenMean_sub_left {p q a b : R} (hpq : p + q = 1) :
    a - bernoulliGenMean p q a b = (a - b) * q := by
  rw [bernoulliGenMean_def]
  linear_combination -a * hpq

/-- Centered lower value around `bernoulliGenMean`: if $p + q = 1$, then
$b - (p a + q b) = -(a - b) p$. -/
theorem bernoulliGenMean_sub_right {p q a b : R} (hpq : p + q = 1) :
    b - bernoulliGenMean p q a b = -((a - b) * p) := by
  rw [bernoulliGenMean_def]
  linear_combination -b * hpq

/-- Centered upper value of a Bernoulli sign: $1 - \mathrm{bernoulliGenMean}\, p\, q\, 1\, (-1) =
2 q$ when $p + q = 1$. -/
theorem centered_sign_one {p q : R} (hpq : p + q = 1) :
    (1 : R) - bernoulliGenMean p q 1 (-1) = 2 * q := by
  rw [bernoulliGenMean_sub_left hpq]
  ring

/-- Centered lower value of a Bernoulli sign: $-1 - \mathrm{bernoulliGenMean}\, p\, q\, 1\, (-1) =
-2 p$ when $p + q = 1$. -/
theorem centered_sign_neg_one {p q : R} (hpq : p + q = 1) :
    (-1 : R) - bernoulliGenMean p q 1 (-1) = -(2 * p) := by
  rw [bernoulliGenMean_sub_right hpq]
  ring

/-- The centered two-valued Bernoulli variable taking $\lambda - \mu$ with weight $p$ and
$0 - \mu$ with weight $q$ has mean $0$ whenever $p + q = 1$. -/
theorem bernoulliMean_centered_expectation (lam : R) {p q : R} (hpq : p + q = 1) :
    bernoulliGenMean p q (lam - bernoulliMean lam p) (0 - bernoulliMean lam p) = 0 := by
  simp only [bernoulliGenMean_eq, bernoulliMean_eq]
  linear_combination -lam * p * hpq

/-- The centered second moment $p (\lambda - \mu)^2 + q (0 - \mu)^2$ equals the variance
$\lambda^2 p q$ whenever $p + q = 1$. -/
theorem bernoulliVar_centered_expectation (lam : R) {p q : R} (hpq : p + q = 1) :
    bernoulliGenMean p q ((lam - bernoulliMean lam p) ^ 2) ((0 - bernoulliMean lam p) ^ 2) =
      bernoulliVar lam p q := by
  simp only [bernoulliGenMean_eq, bernoulliMean_eq, bernoulliVar_eq]
  have h1 : lam - lam * p = lam * q := by linear_combination -lam * hpq
  rw [h1]
  linear_combination lam ^ 2 * p * q * hpq

/-- Taylor expansion of $x(x - \lambda)$ around $\lambda p$: when $p + q = 1$,
$x(x - \lambda) = (x - \lambda p)^2 - \lambda(q - p)(x - \lambda p) - \lambda^2 p q$. -/
theorem mul_sub_eq_centered_sq_sub (lam : R) {p q : R} (x : R) (hpq : p + q = 1) :
    x * (x - lam) =
      (x - lam * p) ^ 2 - lam * (q - p) * (x - lam * p) - lam ^ 2 * p * q := by
  have hq : q = 1 - p := by linear_combination hpq
  subst hq
  ring

/-- Quadratic identity for a two-valued Bernoulli variable: if $X \in \{0, \lambda\}$ and
$p + q = 1$, then $(X - \lambda p)^2 = \lambda(q - p)(X - \lambda p) + \lambda^2 p q$. -/
theorem bernoulli_centered_sq_eq {lam p q X : R} (hX : X = 0 ∨ X = lam) (hpq : p + q = 1) :
    (X - lam * p) ^ 2 = lam * (q - p) * (X - lam * p) + lam ^ 2 * p * q := by
  have hzero : X * (X - lam) = 0 := by
    rcases hX with rfl | rfl <;> ring
  rw [mul_sub_eq_centered_sq_sub lam X hpq] at hzero
  linear_combination hzero

/-- Variance form of the centered Bernoulli quadratic identity: if $X \in \{0, \lambda\}$ and
$p + q = 1$, then $(X - \mu)^2 = \lambda(q - p)(X - \mu) + \sigma^2$. -/
theorem bernoulli_centered_sq_eq_var {lam p q X : R} (hX : X = 0 ∨ X = lam) (hpq : p + q = 1) :
    (X - bernoulliMean lam p) ^ 2 =
      lam * (q - p) * (X - bernoulliMean lam p) + bernoulliVar lam p q := by
  simpa using bernoulli_centered_sq_eq hX hpq

end BernoulliCentering

/-! ### Krawtchouk Polynomials, Generating Functions, and `TauCeti` Bridge -/

section KrawtchoukDefs

variable {R : Type*} [CommRing R]

/-- General one-variable Krawtchouk polynomial $k_n(j, N)$ with step $\lambda$ and parameters
$p, q$:
$$k_n(j, N) = \lambda^n \sum_{i=0}^n \binom{N - j}{n - i} \binom{j}{i} (-1)^i p^i q^{n - i}.$$ -/
def coeff (lam p q : R) (n j N : ℕ) : R :=
  lam ^ n * ∑ i ∈ range (n + 1),
    ((N - j).choose (n - i) : R) * (j.choose i : R) * (-1 : R) ^ i * p ^ i * q ^ (n - i)

/-- Definitional unfolding of `Krawtchouk.coeff`. -/
theorem coeff_def (lam p q : R) (n j N : ℕ) :
    coeff lam p q n j N = lam ^ n * ∑ i ∈ range (n + 1),
      ((N - j).choose (n - i) : R) * (j.choose i : R) * (-1 : R) ^ i * p ^ i * q ^ (n - i) :=
  rfl

/-- The degree-zero Krawtchouk polynomial is identically $1$. -/
@[simp, grind =]
theorem coeff_zero (lam p q : R) (j N : ℕ) : coeff lam p q 0 j N = 1 := by
  simp [coeff_def]

/-- Degree-one Krawtchouk evaluation for $j \le N$:
$k_1(j, N) = \lambda (N q - j (p + q))$. -/
theorem coeff_one (lam p q : R) {j N : ℕ} (hj : j ≤ N) :
    coeff lam p q 1 j N = lam * ((N : R) * q - (j : R) * (p + q)) := by
  rw [coeff_def, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, choose_one_right, choose_zero_right, Nat.cast_one, pow_zero,
    Nat.sub_self, pow_one, Nat.cast_sub hj]
  ring

/-- Degree-one Krawtchouk evaluation when $p + q = 1$: for $j \le N$,
$k_1(j, N) = \lambda (N q - j)$. -/
theorem coeff_one_of_add_eq_one (lam : R) {p q : R} {j N : ℕ} (hj : j ≤ N) (hpq : p + q = 1) :
    coeff lam p q 1 j N = lam * ((N : R) * q - (j : R)) := by
  rw [coeff_one lam p q hj, hpq, mul_one]

/-- Krawtchouk polynomials vanish above the ambient degree: $k_n(j, N) = 0$ whenever
$j \le N < n$. -/
theorem coeff_eq_zero_of_gt (lam p q : R) {n j N : ℕ} (hj : j ≤ N) (hn : N < n) :
    coeff lam p q n j N = 0 := by
  rw [coeff_def]
  suffices hsum : (∑ i ∈ range (n + 1),
      ((N - j).choose (n - i) : R) * (j.choose i : R) * (-1 : R) ^ i * p ^ i * q ^ (n - i)) = 0 by
    rw [hsum, mul_zero]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hji : j < i
  · simp [Nat.choose_eq_zero_of_lt hji]
  · have hnj : N - j < n - i := by omega
    simp [Nat.choose_eq_zero_of_lt hnj]

/-- Generating function of the Krawtchouk polynomials:
$G_N(v) = (1 + \lambda q v)^{N - j} (1 - \lambda p v)^j$. -/
def genFun (lam p q v : R) (j N : ℕ) : R :=
  (1 + lam * q * v) ^ (N - j) * (1 - lam * p * v) ^ j

/-- Definitional unfolding of `Krawtchouk.genFun`. -/
theorem genFun_def (lam p q v : R) (j N : ℕ) :
    genFun lam p q v j N = (1 + lam * q * v) ^ (N - j) * (1 - lam * p * v) ^ j :=
  rfl

/-- At $j = 0, N = 0$, the Krawtchouk generating function evaluates to $1$. -/
@[simp, grind =]
theorem genFun_zero (lam p q v : R) : genFun lam p q v 0 0 = 1 := by
  simp [genFun_def]

/-- Evaluating the Krawtchouk generating function at $v = 0$ yields $1$. -/
@[simp, grind =]
theorem genFun_zero_eval (lam p q : R) (j N : ℕ) : genFun lam p q 0 j N = 1 := by
  simp [genFun_def]

/-- Ring-homomorphism compatibility of `Krawtchouk.coeff`. -/
theorem map_coeff {S : Type*} [CommRing S] (f : R →+* S) (lam p q : R) (n j N : ℕ) :
    f (coeff lam p q n j N) = coeff (f lam) (f p) (f q) n j N := by
  simp only [coeff_def, map_mul, map_pow, map_sum, map_natCast, map_neg, map_one]

end KrawtchoukDefs

section PolynomialExtraction

/-- Coefficient extraction over `Fin (N + 1)` from equality of degree-`≤ N` polynomials in
`Polynomial R`. -/
theorem eq_of_sum_X_pow_mul_C_eq {R : Type*} [Semiring R] {N : ℕ} (a b : Fin (N + 1) → R)
    (h : (∑ k : Fin (N + 1), (X : Polynomial R) ^ (k : ℕ) * C (a k)) =
      ∑ k : Fin (N + 1), (X : Polynomial R) ^ (k : ℕ) * C (b k))
    (k : Fin (N + 1)) : a k = b k := by
  have hc := congrArg (fun P : Polynomial R ↦ P.coeff (k : ℕ)) h
  have hcoef (f : Fin (N + 1) → R) :
      (∑ i : Fin (N + 1), (X : Polynomial R) ^ (i : ℕ) * C (f i)).coeff (k : ℕ) = f k := by
    rw [finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Fin.val_ne_of_ne hik.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hcoef a, hcoef b] at hc
  exact hc

end PolynomialExtraction

section TauCetiBridge

/-- Direct Layer 2 bridge to `TauCeti.krawtchouk` over `ℤ`:
`Krawtchouk.coeff 1 1 (q - 1) n j N = TauCeti.krawtchouk q N n j`. -/
theorem coeff_one_one_sub_one_eq_tauCeti (q n j N : ℕ) :
    coeff (1 : ℤ) 1 ((q : ℤ) - 1) n j N = TauCeti.krawtchouk q N n j := by
  rw [coeff_def, TauCeti.krawtchouk_def, one_pow, one_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one]
  ring

/-- Cast of `TauCeti.krawtchouk q N n j` into any commutative ring `R` equals
`Krawtchouk.coeff 1 1 ((q : R) - 1) n j N`. -/
theorem tauCeti_cast_eq_coeff {R : Type*} [CommRing R] (q n j N : ℕ) :
    (TauCeti.krawtchouk q N n j : R) = coeff (1 : R) 1 ((q : R) - 1) n j N := by
  have h := congrArg (Int.castRingHom R) (coeff_one_one_sub_one_eq_tauCeti q n j N)
  rw [map_coeff] at h
  simpa using h.symm

/-- Binary coding-theory specialization: `Krawtchouk.coeff 1 1 1 n j N` equals the cast of
`TauCeti.krawtchouk 2 N n j`. -/
theorem coeff_one_one_one_eq_tauCeti_two {R : Type*} [CommRing R] (n j N : ℕ) :
    coeff (1 : R) 1 1 n j N = (TauCeti.krawtchouk 2 N n j : R) := by
  rw [tauCeti_cast_eq_coeff (R := R) 2 n j N]
  norm_num

end TauCetiBridge

/-! ### Pascal Recurrences, Generating-Function Expansions, and Square Identity -/

section RecurrencesAndExpansions

variable {R : Type*} [CommRing R]

/-- First generating-function Pascal identity: for $j \le N$,
$G_{N+1}(v; j) = (1 + \lambda q v) G_N(v; j)$. -/
theorem genFun_succ_N (lam p q v : R) {j N : ℕ} (hj : j ≤ N) :
    genFun lam p q v j (N + 1) = (1 + lam * q * v) * genFun lam p q v j N := by
  simp only [genFun_def, Nat.succ_sub hj, pow_succ]
  ring

/-- Second generating-function Pascal identity:
$G_{N+1}(v; j + 1) = (1 - \lambda p v) G_N(v; j)$. -/
theorem genFun_succ_j_succ_N (lam p q v : R) (j N : ℕ) :
    genFun lam p q v (j + 1) (N + 1) = (1 - lam * p * v) * genFun lam p q v j N := by
  simp only [genFun_def, Nat.succ_sub_succ_eq_sub, pow_succ]
  ring

/-- First Pascal recurrence for Krawtchouk polynomials: for $j \le N$,
$k_{n+1}(j, N + 1) = k_{n+1}(j, N) + \lambda q \, k_n(j, N)$. -/
theorem coeff_succ_N (lam p q : R) (n : ℕ) {j N : ℕ} (hj : j ≤ N) :
    coeff lam p q (n + 1) j (N + 1) =
      coeff lam p q (n + 1) j N + lam * q * coeff lam p q n j N := by
  rw [coeff_def, coeff_def, coeff_def, Nat.succ_sub hj]
  have hsplit : (∑ i ∈ range (n + 2),
      (((N - j + 1).choose (n + 1 - i) : R) * (j.choose i : R) *
        (-1 : R) ^ i * p ^ i * q ^ (n + 1 - i))) =
      (∑ i ∈ range (n + 2),
        ((N - j).choose (n + 1 - i) : R) * (j.choose i : R) *
          (-1 : R) ^ i * p ^ i * q ^ (n + 1 - i)) +
      q * ∑ i ∈ range (n + 1),
        ((N - j).choose (n - i) : R) * (j.choose i : R) *
          (-1 : R) ^ i * p ^ i * q ^ (n - i) := by
    rw [sum_range_succ, sum_range_succ _ (n + 1), mul_sum]
    simp only [Nat.sub_self, choose_zero_right, Nat.cast_one, pow_zero]
    rw [add_right_comm (∑ i ∈ range (n + 1),
      ((N - j).choose (n + 1 - i) : R) * (j.choose i : R) *
        (-1 : R) ^ i * p ^ i * q ^ (n + 1 - i))]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ (N - j) (n - i), pow_succ]
    push_cast
    ring
  rw [hsplit, mul_add, pow_succ lam]
  ring

/-- Second Pascal recurrence for Krawtchouk polynomials:
$k_{n+1}(j + 1, N + 1) = k_{n+1}(j, N) - \lambda p \, k_n(j, N)$. -/
theorem coeff_succ_j_succ_N (lam p q : R) (n j N : ℕ) :
    coeff lam p q (n + 1) (j + 1) (N + 1) =
      coeff lam p q (n + 1) j N - lam * p * coeff lam p q n j N := by
  rw [coeff_def, coeff_def, coeff_def, Nat.succ_sub_succ_eq_sub]
  have hsplit : (∑ i ∈ range (n + 2),
      ((N - j).choose (n + 1 - i) : R) * ((j + 1).choose i : R) *
        (-1 : R) ^ i * p ^ i * q ^ (n + 1 - i)) =
      (∑ i ∈ range (n + 2),
        ((N - j).choose (n + 1 - i) : R) * (j.choose i : R) *
          (-1 : R) ^ i * p ^ i * q ^ (n + 1 - i)) -
      p * ∑ i ∈ range (n + 1),
        ((N - j).choose (n - i) : R) * (j.choose i : R) *
          (-1 : R) ^ i * p ^ i * q ^ (n - i) := by
    rw [sum_range_succ', sum_range_succ' _ (n + 1), mul_sum]
    simp only [Nat.sub_zero, choose_zero_right, Nat.cast_one, pow_zero, Nat.succ_sub_succ_eq_sub]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    have hswap : ∀ a b c : R, a + c + b = (a + b) + c := fun a b c ↦ by ring
    rw [hswap, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ j k, pow_succ (-1 : R), pow_succ p]
    push_cast
    ring
  rw [hsplit, mul_sub, pow_succ lam]
  ring

/-- Reindexing step for the homogeneous two-variable Krawtchouk sum: for $j \le N$,
$A^{N+1} + \sum_{n=0}^N A^{N - n} B^{n + 1} k_{n+1}(j, N) =
A \sum_{n=0}^N A^{N - n} B^n k_n(j, N)$. -/
theorem sum_pow_mul_coeff_shift (lam p q A B : R) {j N : ℕ} (hj : j ≤ N) :
    A ^ (N + 1) + ∑ n ∈ range (N + 1), A ^ (N - n) * B ^ (n + 1) * coeff lam p q (n + 1) j N =
      A * ∑ n ∈ range (N + 1), A ^ (N - n) * B ^ n * coeff lam p q n j N := by
  rw [sum_range_succ (fun n ↦ A ^ (N - n) * B ^ (n + 1) * coeff lam p q (n + 1) j N) N,
    coeff_eq_zero_of_gt lam p q hj (Nat.lt_succ_self N), mul_zero, add_zero]
  rw [sum_range_succ' (fun n ↦ A ^ (N - n) * B ^ n * coeff lam p q n j N) N]
  simp only [Nat.sub_zero, pow_zero, mul_one, coeff_zero, mul_add, mul_sum]
  rw [add_comm (A ^ (N + 1))]
  congr 1
  · refine sum_congr rfl fun x hx ↦ ?_
    have hxlt : x < N := mem_range.mp hx
    have hsub : N - x = (N - (x + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  · ring

/-- Homogeneous two-variable Krawtchouk generating identity: for $j \le N$,
$\sum_{n=0}^N A^{N - n} B^n k_n(j, N) = (A + \lambda q B)^{N - j} (A - \lambda p B)^j$. -/
theorem sum_pow_mul_coeff (lam p q A B : R) {j N : ℕ} (hj : j ≤ N) :
    (∑ n ∈ range (N + 1), A ^ (N - n) * B ^ n * coeff lam p q n j N) =
      (A + lam * q * B) ^ (N - j) * (A - lam * p * B) ^ j := by
  induction N generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one, coeff_zero, Nat.succ_sub_succ_eq_sub]
    rw [add_comm _ (A ^ (N + 1))]
    rcases eq_or_lt_of_le hj with rfl | hjlt
    · have hstep : ∀ x ∈ range (N + 1),
          A ^ (N - x) * B ^ (x + 1) * coeff lam p q (x + 1) (N + 1) (N + 1) =
            A ^ (N - x) * B ^ (x + 1) * coeff lam p q (x + 1) N N -
              (lam * p * B) * (A ^ (N - x) * B ^ x * coeff lam p q x N N) := by
        intro x _
        rw [coeff_succ_j_succ_N, pow_succ B]
        ring
      rw [sum_congr rfl hstep, sum_sub_distrib, ← mul_sum, ← add_sub_assoc,
        sum_pow_mul_coeff_shift lam p q A B (le_refl N), ← sub_mul, ih (le_refl N)]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_succ]
      ring
    · have hjN : j ≤ N := by omega
      have hstep : ∀ x ∈ range (N + 1),
          A ^ (N - x) * B ^ (x + 1) * coeff lam p q (x + 1) j (N + 1) =
            A ^ (N - x) * B ^ (x + 1) * coeff lam p q (x + 1) j N +
              (lam * q * B) * (A ^ (N - x) * B ^ x * coeff lam p q x j N) := by
        intro x _
        rw [coeff_succ_N lam p q x hjN, pow_succ B]
        ring
      rw [sum_congr rfl hstep, sum_add_distrib, ← mul_sum, ← add_assoc,
        sum_pow_mul_coeff_shift lam p q A B hjN, ← add_mul, ih hjN,
        Nat.succ_sub hjN, pow_succ]
      ring

/-- Univariate generating-function expansion: for $j \le N$,
$G_N(v) = (1 + \lambda q v)^{N - j} (1 - \lambda p v)^j = \sum_{n=0}^N v^n k_n(j, N)$. -/
theorem genFun_eq_sum (lam p q v : R) {j N : ℕ} (hj : j ≤ N) :
    genFun lam p q v j N = ∑ n ∈ range (N + 1), v ^ n * coeff lam p q n j N := by
  rw [genFun_def, ← sum_pow_mul_coeff lam p q 1 v hj]
  simp only [one_pow, one_mul]

/-- Sample-path product representation of the Krawtchouk generating function: for any subset
$S \subseteq \mathrm{Fin}\, N$ of cardinality $j$ and $p + q = 1$,
$\prod_{i=1}^N (1 + v (X_i - \mu)) = G_N(v)$ where $X_i = 0$ on $S$ and $X_i = \lambda$ on $S^c$. -/
theorem prod_one_add_mul_centered_eq_genFun {lam p q : R} (v : R) {N j : ℕ}
    (S : Finset (Fin N)) (hS : S.card = j) (hpq : p + q = 1) :
    (∏ i : Fin N, (1 + v * ((if i ∈ S then (0 : R) else lam) - bernoulliMean lam p))) =
      genFun lam p q v j N := by
  have hcond : ∀ i : Fin N,
      1 + v * ((if i ∈ S then (0 : R) else lam) - bernoulliMean lam p) =
        if i ∈ S then 1 - lam * p * v else 1 + lam * q * v := by
    intro i
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, bernoulliMean_eq]
    · ring
    · have hq : lam - lam * p = lam * q := by linear_combination -lam * hpq
      linear_combination v * hq
  simp_rw [hcond, Finset.prod_ite, Finset.prod_const]
  have hS_f : (Finset.univ.filter (· ∈ S)).card = j := by
    rw [show Finset.univ.filter (· ∈ S) = S by ext x; simp, hS]
  have hSc_f : (Finset.univ.filter (· ∉ S)).card = N - j := by
    rw [show Finset.univ.filter (· ∉ S) = Finset.univ \ S by ext x; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  rw [hS_f, hSc_f, genFun_def, mul_comm]

/-- Sample-path product expansion into Krawtchouk polynomials: for $S \subseteq \mathrm{Fin}\, N$
with $|S| = j$ and $p + q = 1$,
$\prod_{i=1}^N (1 + v (X_i - \mu)) = \sum_{n=0}^N v^n k_n(j, N)$. -/
theorem prod_one_add_mul_centered_eq_sum_coeff {lam p q : R} (v : R) {N j : ℕ}
    (S : Finset (Fin N)) (hS : S.card = j) (hpq : p + q = 1) :
    (∏ i : Fin N, (1 + v * ((if i ∈ S then (0 : R) else lam) - bernoulliMean lam p))) =
      ∑ n ∈ range (N + 1), v ^ n * coeff lam p q n j N := by
  have hj : j ≤ N := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin N)
  rw [prod_one_add_mul_centered_eq_genFun v S hS hpq, genFun_eq_sum lam p q v hj]

/-- Martingale property of the generating function: for $j \le N$ and $p + q = 1$,
$p \, G_{N+1}(v; j) + q \, G_{N+1}(v; j + 1) = G_N(v; j)$. -/
theorem genFun_martingale (lam : R) {p q : R} (v : R) {j N : ℕ}
    (hj : j ≤ N) (hpq : p + q = 1) :
    p * genFun lam p q v j (N + 1) + q * genFun lam p q v (j + 1) (N + 1) =
      genFun lam p q v j N := by
  rw [genFun_succ_N lam p q v hj, genFun_succ_j_succ_N]
  linear_combination genFun lam p q v j N * hpq

/-- Algebraic martingale recurrence for Krawtchouk polynomials: for $j \le N$ and $p + q = 1$,
$k_n(j, N) = p \, k_n(j, N + 1) + q \, k_n(j + 1, N + 1)$. -/
theorem coeff_martingale_recurrence (lam : R) {p q : R} (n : ℕ) {j N : ℕ}
    (hj : j ≤ N) (hpq : p + q = 1) :
    coeff lam p q n j N =
      p * coeff lam p q n j (N + 1) + q * coeff lam p q n (j + 1) (N + 1) := by
  rcases n with _ | n
  · simp only [coeff_zero, mul_one, hpq]
  · rw [coeff_succ_N lam p q n hj, coeff_succ_j_succ_N]
    linear_combination -coeff lam p q (n + 1) j N * hpq

/-- Division-free square identity on any $2 \times 2$ contiguous submatrix of Krawtchouk values:
for $j + 1 \le N$ and $p + q = 1$ over any commutative ring $R$ (without dividing by $q$),
$k_{n+1}(j, N) = \lambda p \, k_n(j, N) + \lambda q \, k_n(j + 1, N) + k_{n+1}(j + 1, N)$. -/
theorem coeff_square_identity (lam : R) {p q : R} (n : ℕ) {j N : ℕ}
    (hj : j + 1 ≤ N) (hpq : p + q = 1) :
    coeff lam p q (n + 1) j N =
      lam * p * coeff lam p q n j N + lam * q * coeff lam p q n (j + 1) N +
        coeff lam p q (n + 1) (j + 1) N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hjM : j ≤ M := by omega
  have h1 := coeff_succ_N lam p q n hjM
  have h2 := coeff_succ_j_succ_N lam p q n j M
  have h3 := coeff_martingale_recurrence lam n hjM hpq
  linear_combination h1 - h2 + lam * h3 + lam * coeff lam p q n j M * hpq

end RecurrencesAndExpansions

/-! ### Explicit `[Nontrivial]` Concrete Witnesses on `ℤ` and `ℚ` -/

section ConcreteWitnesses

/-- Concrete rational witness on `[Nontrivial]` field `ℚ` ($p = 1/4, q = 3/4, \lambda = 2$,
$X = 2$): verifies the mean, variance, and centered Bernoulli quadratic identity. -/
theorem exists_rational_bernoulli_witness :
    ∃ (lam p q X : ℚ), p + q = 1 ∧ (X = 0 ∨ X = lam) ∧
      bernoulliMean lam p = 1 / 2 ∧ bernoulliVar lam p q = 3 / 4 ∧
      (X - bernoulliMean lam p) ^ 2 =
        lam * (q - p) * (X - bernoulliMean lam p) + bernoulliVar lam p q := by
  refine ⟨2, 1 / 4, 3 / 4, 2, by norm_num, Or.inr rfl, ?_, ?_, ?_⟩
  · norm_num [bernoulliMean_eq]
  · norm_num [bernoulliVar_eq]
  · exact bernoulli_centered_sq_eq_var (Or.inr rfl) (by norm_num)

/-- Concrete integer witnesses for `TauCeti.krawtchouk` compatibility, non-vanishing, and degree
vanishing on `[Nontrivial]` ring `ℤ`. -/
theorem exists_int_krawtchouk_witness :
    (coeff (1 : ℤ) 1 2 2 1 4 = TauCeti.krawtchouk 3 4 2 1 ∧
      coeff (1 : ℤ) 1 2 2 1 4 = 6 ∧ coeff (1 : ℤ) 1 2 2 1 4 ≠ 0) ∧
    (∃ n j N : ℕ, j ≤ N ∧ N < n ∧ coeff (1 : ℤ) 1 2 n j N = 0) := by
  have hval : coeff (1 : ℤ) 1 2 2 1 4 = 6 := by
    simp [coeff_def, Finset.sum_range_succ, Nat.choose]
  refine ⟨⟨coeff_one_one_sub_one_eq_tauCeti 3 2 1 4, hval, by rw [hval]; norm_num⟩,
    ⟨5, 1, 4, by omega, by omega, coeff_eq_zero_of_gt 1 1 2 (by omega) (by omega)⟩⟩

/-- Concrete division-free square-identity witness on `ℤ` at $q = 0$ ($p = 1, q = 0, \lambda = 2$,
$j = 1, N = 3$), demonstrating that `Krawtchouk.coeff_square_identity` holds even when $q = 0$. -/
theorem exists_zero_q_square_witness :
    ∃ (lam p q : ℤ) (n j N : ℕ), q = 0 ∧ p + q = 1 ∧ j + 1 ≤ N ∧
      coeff lam p q (n + 1) j N =
        lam * p * coeff lam p q n j N + lam * q * coeff lam p q n (j + 1) N +
          coeff lam p q (n + 1) (j + 1) N :=
  ⟨2, 1, 0, 1, 1, 3, rfl, by norm_num, by omega,
    coeff_square_identity 2 1 (by omega) (by norm_num)⟩

/-- Sharpness witness for the two-valued hypothesis in `bernoulli_centered_sq_eq_var` and
active sample-path witness for `prod_one_add_mul_centered_eq_sum_coeff` on `ℚ`. -/
theorem exists_samplePath_and_quadratic_sharpness_witness :
    (∃ (lam p q X : ℚ), p + q = 1 ∧ X ≠ 0 ∧ X ≠ lam ∧
      (X - bernoulliMean lam p) ^ 2 ≠
        lam * (q - p) * (X - bernoulliMean lam p) + bernoulliVar lam p q) ∧
    (∏ i : Fin 2,
      (1 + (3 : ℚ) * ((if i ∈ ({0} : Finset (Fin 2)) then (0 : ℚ) else 2) -
        bernoulliMean 2 (1 / 4))) =
      ∑ n ∈ range 3, (3 : ℚ) ^ n * coeff (2 : ℚ) (1 / 4) (3 / 4) n 1 2) := by
  refine ⟨⟨2, 1 / 4, 3 / 4, 1, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
  · norm_num [bernoulliMean_eq, bernoulliVar_eq]
  · exact prod_one_add_mul_centered_eq_sum_coeff (3 : ℚ) ({0} : Finset (Fin 2))
      (Finset.card_singleton 0) (by norm_num)

end ConcreteWitnesses

end Krawtchouk
