module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating

/-!
# Umbral Evaluation Functionals and Apostol–Bernoulli and Apostol–Euler Polynomials

This module develops general $R$-linear umbral evaluation functionals on univariate polynomial
rings, together with the algebraic and formal power-series theory of the classical
Apostol–Bernoulli polynomials $\mathfrak{B}_n(x; \lambda)$ and Apostol–Euler polynomials
$\mathfrak{E}_n(x; \lambda)$ over characteristic-zero fields and over $\mathbb{R}$ and
$\mathbb{C}$:
* `Polynomial.umbralEval`, the $R$-linear functional $R[X] \to R$ sending $X^n \mapsto a_n$ for an
  arbitrary sequence $a : \mathbb{N} \to R$ over a commutative ring $R$, generalizing
  `Polynomial.bernoulliUmbralEval`;
* Apostol–Bernoulli numbers `apostolBernoulliNumber`, polynomials `Polynomial.apostolBernoulli`,
  real evaluations `apostolBernoulliFun`, formal exponential generating power series
  `PowerSeries.apostolBernoulliPoly`, Appell translation, derivative, and difference equations,
  and specialization $\lambda = 1$ to `Polynomial.bernoulli` and `bernoulliFun`;
* Apostol–Euler numbers `apostolEulerNumber`, polynomials `Polynomial.apostolEuler`, real
  evaluations `apostolEulerFun`, formal exponential generating power series
  `PowerSeries.apostolEulerPoly` ($\lambda \ne -1$), Appell translation, derivative, and difference
  equations, and specialization $\lambda = 1$ to `Polynomial.euler` and `eulerFun`.

## Main declarations

- `Polynomial.umbralEval`, `Polynomial.umbralEval_monomial`, `Polynomial.umbralEval_X_pow`,
  `Polynomial.umbralEval_C_add_X_pow`, `Polynomial.umbralEval_bernoulli_eq_bernoulliUmbralEval`:
  general $R$-linear umbral evaluation functional on $R[X]$
- `PowerSeries.apostolBernoulliNumberSeries`, `apostolBernoulliNumber`,
  `Polynomial.apostolBernoulli`, `apostolBernoulliFun`, `PowerSeries.apostolBernoulliPoly`,
  `PowerSeries.mul_apostolBernoulliPoly`, `Polynomial.apostolBernoulli_one`,
  `apostolBernoulliFun_one`, `Polynomial.apostolBernoulli_add`,
  `Polynomial.derivative_apostolBernoulli_add_one`: Apostol–Bernoulli numbers, polynomials,
  generating series, and Appell/derivative identities
- `PowerSeries.apostolEulerNumberSeries`, `apostolEulerNumber`, `Polynomial.apostolEuler`,
  `apostolEulerFun`, `PowerSeries.apostolEulerPoly`, `PowerSeries.mul_apostolEulerPoly`,
  `Polynomial.apostolEuler_one`, `apostolEulerFun_one`, `Polynomial.apostolEuler_add`,
  `Polynomial.derivative_apostolEuler_add_one`: Apostol–Euler numbers, polynomials, generating
  series, and Appell/derivative identities ($\lambda \ne -1$)

## References

* Hacène Belbachir, Yahia Djemmada, Slimane Hadj-Brahim, *Unified Bernoulli-Euler polynomials of
  Apostol type*, arXiv:2102.00137 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

/-! ### General Umbral Evaluation Functional -/

namespace Polynomial

section UmbralEvalGen

variable {R : Type*} [CommRing R]

/-- The $R$-linear umbral evaluation functional $\mathcal{L}_a : R[X] \to R$ determined by a
sequence $a : \mathbb{N} \to R$, sending each monomial $X^n$ to $a_n$. -/
noncomputable def umbralEval (a : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton R R (a n)

/-- Definitional expansion of `Polynomial.umbralEval` via `Polynomial.lsum`. -/
theorem umbralEval_def (a : ℕ → R) :
    umbralEval a = Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton R R (a n) := rfl

/-- Evaluating `Polynomial.umbralEval a` on $c X^n$ yields $c a_n$. -/
@[simp, grind =]
theorem umbralEval_monomial (a : ℕ → R) (n : ℕ) (c : R) :
    umbralEval a (monomial n c) = c * a n := by
  simp [umbralEval, smul_eq_mul]

/-- Evaluating `Polynomial.umbralEval a` on $X^n$ yields $a_n$. -/
@[simp, grind =]
theorem umbralEval_X_pow (a : ℕ → R) (n : ℕ) : umbralEval a (X ^ n : R[X]) = a n := by
  rw [← monomial_one_right_eq_X_pow, umbralEval_monomial, one_mul]

/-- Evaluating `Polynomial.umbralEval a` on a constant polynomial $C(c)$ yields $c a_0$. -/
@[simp, grind =]
theorem umbralEval_C (a : ℕ → R) (c : R) : umbralEval a (C c) = c * a 0 := by
  rw [← monomial_zero_left, umbralEval_monomial]

/-- Evaluating `Polynomial.umbralEval a` on $1 \in R[X]$ yields $a_0$. -/
@[simp, grind =]
theorem umbralEval_one (a : ℕ → R) : umbralEval a (1 : R[X]) = a 0 := by
  simpa using umbralEval_C a 1

/-- Binomial umbral expansion: evaluating `Polynomial.umbralEval a` on $(X + z)^n$ yields
$\sum_{k=0}^n \binom{n}{k} a_k z^{n-k}$. -/
@[simp, grind =]
theorem umbralEval_X_add_C_pow (a : ℕ → R) (z : R) (n : ℕ) :
    umbralEval a ((X + C z) ^ n) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * a k * z ^ (n - k) := by
  rw [add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← C_pow, ← C_eq_natCast, mul_assoc (X ^ k), ← C_mul, mul_comm (X ^ k),
    C_mul_X_pow_eq_monomial, umbralEval_monomial]
  ring

/-- Binomial umbral expansion: evaluating `Polynomial.umbralEval a` on $(z + X)^n$ yields
$\sum_{k=0}^n \binom{n}{k} a_k z^{n-k}$. -/
@[simp, grind =]
theorem umbralEval_C_add_X_pow (a : ℕ → R) (z : R) (n : ℕ) :
    umbralEval a ((C z + X) ^ n) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * a k * z ^ (n - k) := by
  rw [add_comm (C z) X, umbralEval_X_add_C_pow]

/-- Over a commutative $\mathbb{Q}$-algebra $R$, `Polynomial.umbralEval` at the Bernoulli numbers
coincides with `Polynomial.bernoulliUmbralEval`. -/
theorem umbralEval_bernoulli_eq_bernoulliUmbralEval [Algebra ℚ R] :
    umbralEval (fun n : ℕ ↦ algebraMap ℚ R (_root_.bernoulli n)) =
      (bernoulliUmbralEval : R[X] →ₗ[R] R) := by
  rw [umbralEval_def, bernoulliUmbralEval_def]

end UmbralEvalGen

end Polynomial

/-! ### Formal Exponential Generating Series for Apostol–Bernoulli and Apostol–Euler -/

section FormalApostol

section HelperLemmas

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_eq_factorial_div_of_le {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) =
      (n.factorial : K) / ((k.factorial : K) * ((n - k).factorial : K)) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma coeff_egf_mul_rescale_exp (a : ℕ → K) (x : K) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.mk (fun k ↦ (k.factorial : K)⁻¹ * a k) *
          PowerSeries.rescale x (PowerSeries.exp K)) =
      (n.factorial : K)⁻¹ *
        ∑ k ∈ range (n + 1), (n.choose k : K) * a k * x ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    one_div, map_inv₀, map_natCast]
  rw [choose_eq_factorial_div_of_le (K := K) hk]
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hn_ne, hk_ne, hnk_ne]

private lemma C_mul_exp_sub_one_ne_zero (lam : K) :
    PowerSeries.C lam * PowerSeries.exp K - 1 ≠ 0 := by
  intro h
  by_cases hlam : lam = 1
  · subst hlam
    have h1 := congr_arg (PowerSeries.coeff 1) h
    simp only [one_mul, map_one, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
      Nat.factorial_one, Nat.cast_one, div_one, one_ne_zero, ↓reduceIte, sub_zero,
      map_zero] at h1
  · have h0 := congr_arg PowerSeries.constantCoeff h
    simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      mul_one, map_one, map_zero, sub_eq_zero] at h0
    exact hlam h0

private lemma C_mul_exp_add_one_ne_zero {lam : K} (hlam : lam ≠ -1) :
    PowerSeries.C lam * PowerSeries.exp K + 1 ≠ 0 := by
  intro h
  have h0 := congr_arg PowerSeries.constantCoeff h
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
    mul_one, map_one, map_zero] at h0
  exact hlam (eq_neg_of_add_eq_zero_left h0)

end HelperLemmas

namespace PowerSeries

section SeriesDefs

variable {K : Type*} [Field K] [CharZero K]

/-- Formal exponential generating power series of the Apostol–Bernoulli numbers
$\sum_{n=0}^\infty \mathfrak{B}_n(\lambda) \frac{X^n}{n!} = \frac{X}{\lambda \exp(X) - 1}$
over a characteristic-zero field $K$ (coinciding with `bernoulliPowerSeries K` at $\lambda = 1$). -/
noncomputable def apostolBernoulliNumberSeries (lam : K) : PowerSeries K :=
  @ite _ (lam = 1) (Classical.propDecidable _) (bernoulliPowerSeries K)
    (PowerSeries.X * (PowerSeries.C lam * PowerSeries.exp K - 1)⁻¹)

/-- Definitional formula for `PowerSeries.apostolBernoulliNumberSeries`. -/
theorem apostolBernoulliNumberSeries_def (lam : K) :
    apostolBernoulliNumberSeries lam =
      @ite _ (lam = 1) (Classical.propDecidable _) (bernoulliPowerSeries K)
        (PowerSeries.X * (PowerSeries.C lam * PowerSeries.exp K - 1)⁻¹) := rfl

/-- At $\lambda = 1$, `PowerSeries.apostolBernoulliNumberSeries` agrees with
`bernoulliPowerSeries K`. -/
@[simp, grind =]
theorem apostolBernoulliNumberSeries_one :
    apostolBernoulliNumberSeries (1 : K) = bernoulliPowerSeries K := by
  rw [apostolBernoulliNumberSeries_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Away from $\lambda = 1$, `PowerSeries.apostolBernoulliNumberSeries lam` equals
$X (\lambda \exp(X) - 1)^{-1}$. -/
theorem apostolBernoulliNumberSeries_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumberSeries lam =
      PowerSeries.X * (PowerSeries.C lam * PowerSeries.exp K - 1)⁻¹ := by
  rw [apostolBernoulliNumberSeries_def]
  split_ifs with h
  · exact absurd h hlam
  · rfl

/-- Functional equation of `PowerSeries.apostolBernoulliNumberSeries`:
$(\lambda \exp(X) - 1) \cdot \mathcal{B}(\lambda, X) = X$ for every $\lambda \in K$. -/
theorem mul_apostolBernoulliNumberSeries (lam : K) :
    (PowerSeries.C lam * PowerSeries.exp K - 1) * apostolBernoulliNumberSeries lam =
      PowerSeries.X := by
  by_cases hlam : lam = 1
  · subst hlam
    rw [apostolBernoulliNumberSeries_one, map_one, one_mul, mul_comm,
      bernoulliPowerSeries_mul_exp_sub_one]
  · rw [apostolBernoulliNumberSeries_of_ne_one hlam]
    have hc : PowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.exp K - 1) ≠ 0 := by
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
        mul_one, map_one]
      exact sub_ne_zero.mpr hlam
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Constant term of `PowerSeries.apostolBernoulliNumberSeries lam`: $1$ if $\lambda = 1$ and $0$
otherwise. -/
@[simp, grind =]
theorem constantCoeff_apostolBernoulliNumberSeries (lam : K) :
    PowerSeries.constantCoeff (apostolBernoulliNumberSeries lam) =
      @ite _ (lam = 1) (Classical.propDecidable _) 1 0 := by
  by_cases hlam : lam = 1
  · subst hlam
    rw [apostolBernoulliNumberSeries_one]
    split_ifs with h
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries,
        PowerSeries.coeff_mk, _root_.bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        map_one]
    · exact absurd rfl h
  · rw [apostolBernoulliNumberSeries_of_ne_one hlam]
    split_ifs
    · simp

/-- Formal exponential generating power series of the Apostol–Euler numbers
$\sum_{n=0}^\infty \mathfrak{E}_n(\lambda) \frac{X^n}{n!} = \frac{2}{\lambda \exp(X) + 1}$
over a characteristic-zero field $K$ (totalized to $0$ at $\lambda = -1$). -/
noncomputable def apostolEulerNumberSeries (lam : K) : PowerSeries K :=
  (2 : PowerSeries K) * (PowerSeries.C lam * PowerSeries.exp K + 1)⁻¹

/-- Definitional formula for `PowerSeries.apostolEulerNumberSeries`. -/
theorem apostolEulerNumberSeries_def (lam : K) :
    apostolEulerNumberSeries lam =
      (2 : PowerSeries K) * (PowerSeries.C lam * PowerSeries.exp K + 1)⁻¹ := rfl

/-- Functional equation of `PowerSeries.apostolEulerNumberSeries` for $\lambda \ne -1$:
$(\lambda \exp(X) + 1) \cdot \mathcal{E}(\lambda, X) = 2$. -/
theorem mul_apostolEulerNumberSeries {lam : K} (hlam : lam ≠ -1) :
    (PowerSeries.C lam * PowerSeries.exp K + 1) * apostolEulerNumberSeries lam = 2 := by
  rw [apostolEulerNumberSeries_def]
  have hc : PowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.exp K + 1) ≠ 0 := by
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      mul_one, map_one]
    exact fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hc, mul_one]

/-- At $\lambda = 1$, `PowerSeries.apostolEulerNumberSeries` equals the Euler generating series
`PowerSeries.eulerPoly (0 : K)`. -/
@[simp, grind =]
theorem apostolEulerNumberSeries_one :
    apostolEulerNumberSeries (1 : K) = eulerPoly (0 : K) := by
  have hne : (1 : K) ≠ -1 := by norm_num
  have h1 := mul_apostolEulerNumberSeries (K := K) hne
  have h2 := exp_add_one_mul_eulerPoly_zero K
  rw [map_one, one_mul] at h1
  exact mul_left_cancel₀ (by simpa [map_one] using C_mul_exp_add_one_ne_zero (K := K) hne)
    (h1.trans h2.symm)

/-- Constant term of `PowerSeries.apostolEulerNumberSeries lam` for $\lambda \ne -1$:
$2 / (\lambda + 1)$. -/
@[simp, grind =]
theorem constantCoeff_apostolEulerNumberSeries {lam : K} (hlam : lam ≠ -1) :
    PowerSeries.constantCoeff (apostolEulerNumberSeries lam) = 2 / (lam + 1) := by
  have h := congr_arg PowerSeries.constantCoeff (mul_apostolEulerNumberSeries hlam)
  simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
    mul_one, map_one, map_ofNat] at h
  have hadd : lam + 1 ≠ 0 := fun hz ↦ hlam (eq_neg_of_add_eq_zero_left hz)
  exact eq_div_of_mul_eq hadd (by rw [mul_comm]; exact h)

end SeriesDefs

end PowerSeries

/-! ### Apostol–Bernoulli and Apostol–Euler Numbers and Polynomials -/

section NumbersAndPolys

variable {K : Type*} [Field K] [CharZero K]

/-- The $n$-th Apostol–Bernoulli number $\mathfrak{B}_n(\lambda) \in K$ for parameter
$\lambda \in K$ over a characteristic-zero field $K$. -/
noncomputable def apostolBernoulliNumber (lam : K) (n : ℕ) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolBernoulliNumberSeries lam)

/-- Definitional formula for `apostolBernoulliNumber`. -/
theorem apostolBernoulliNumber_def (lam : K) (n : ℕ) :
    apostolBernoulliNumber lam n =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolBernoulliNumberSeries lam) :=
  rfl

/-- At $\lambda = 1$, `apostolBernoulliNumber 1 n` equals the classical Bernoulli number $B_n$. -/
@[simp, grind =]
theorem apostolBernoulliNumber_one (n : ℕ) :
    apostolBernoulliNumber (1 : K) n = algebraMap ℚ K (_root_.bernoulli n) := by
  rw [apostolBernoulliNumber_def, PowerSeries.apostolBernoulliNumberSeries_one,
    bernoulliPowerSeries, PowerSeries.coeff_mk, map_div₀, map_natCast]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel₀ _ hfac

/-- The $0$-th Apostol–Bernoulli number is $1$ if $\lambda = 1$ and $0$ otherwise. -/
@[simp, grind =]
theorem apostolBernoulliNumber_zero (lam : K) :
    apostolBernoulliNumber lam 0 = @ite _ (lam = 1) (Classical.propDecidable _) 1 0 := by
  rw [apostolBernoulliNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_apostolBernoulliNumberSeries]

/-- For $\lambda \ne 1$, the $0$-th Apostol–Bernoulli number vanishes:
$\mathfrak{B}_0(\lambda) = 0$. -/
theorem apostolBernoulliNumber_zero_of_ne_one {lam : K} (hlam : lam ≠ 1) :
    apostolBernoulliNumber lam 0 = 0 := by
  rw [apostolBernoulliNumber_zero]
  split_ifs with h
  · exact absurd h hlam
  · rfl

/-- The $n$-th Apostol–Euler number $\mathfrak{E}_n(\lambda) \in K$ for parameter $\lambda \in K$
($\lambda \ne -1$) over a characteristic-zero field $K$. -/
noncomputable def apostolEulerNumber (lam : K) (n : ℕ) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolEulerNumberSeries lam)

/-- Definitional formula for `apostolEulerNumber`. -/
theorem apostolEulerNumber_def (lam : K) (n : ℕ) :
    apostolEulerNumber lam n =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolEulerNumberSeries lam) := rfl

/-- At $\lambda = 1$, `apostolEulerNumber 1 n` equals $E_n(0) = (\mathrm{euler}\,n)(0)$. -/
@[simp, grind =]
theorem apostolEulerNumber_one (n : ℕ) :
    apostolEulerNumber (1 : K) n = algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
  rw [apostolEulerNumber_def, PowerSeries.apostolEulerNumberSeries_one,
    PowerSeries.coeff_eulerPoly, Algebra.smul_def, ← Polynomial.eval_map_algebraMap,
    Polynomial.eval_zero_map, map_inv₀, map_natCast]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

/-- The $0$-th Apostol–Euler number for $\lambda \ne -1$ is $\frac{2}{\lambda + 1}$. -/
@[simp, grind =]
theorem apostolEulerNumber_zero {lam : K} (hlam : lam ≠ -1) :
    apostolEulerNumber lam 0 = 2 / (lam + 1) := by
  rw [apostolEulerNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_apostolEulerNumberSeries hlam]

namespace Polynomial

/-- The $n$-th Apostol–Bernoulli polynomial $\mathfrak{B}_n(X; \lambda) \in K[X]$ for parameter
$\lambda \in K$ over a characteristic-zero field $K$. -/
noncomputable def apostolBernoulli (lam : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : K) * apostolBernoulliNumber lam k)

/-- Definitional binomial expansion of `Polynomial.apostolBernoulli`. -/
theorem apostolBernoulli_def (lam : K) (n : ℕ) :
    apostolBernoulli lam n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : K) * apostolBernoulliNumber lam k) := rfl

/-- Evaluating `Polynomial.apostolBernoulli lam n` at $x \in K$ as a binomial sum. -/
theorem eval_apostolBernoulli (lam : K) (n : ℕ) (x : K) :
    (apostolBernoulli lam n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * apostolBernoulliNumber lam k * x ^ (n - k) := by
  rw [apostolBernoulli_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_monomial]

/-- Evaluating `Polynomial.apostolBernoulli lam n` at $0$ recovers $\mathfrak{B}_n(\lambda)$. -/
@[simp, grind =]
theorem eval_apostolBernoulli_zero (lam : K) (n : ℕ) :
    (apostolBernoulli lam n).eval 0 = apostolBernoulliNumber lam n := by
  rw [eval_apostolBernoulli, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, one_mul]
  have hz : ∑ k ∈ range n,
      (n.choose k : K) * apostolBernoulliNumber lam k * (0 : K) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- At $\lambda = 1$, `Polynomial.apostolBernoulli 1 n` agrees with `Polynomial.bernoulli n`. -/
@[simp, grind =]
theorem apostolBernoulli_one (n : ℕ) :
    apostolBernoulli (1 : K) n = (Polynomial.bernoulli n).map (algebraMap ℚ K) := by
  ext m
  rw [apostolBernoulli_def, coeff_map, Polynomial.coeff_bernoulli, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases hm : m ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
      Finset.sum_eq_single (n - m)
        (fun k hkm hk ↦ ite_eq_right_iff.mpr fun heq ↦ by
          have hk_le := mem_range_succ_iff.mp hkm
          exact absurd (by omega : k = n - m) hk)
        (fun hmem ↦ absurd (mem_range.mpr (by omega)) hmem),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m = n - (n - m)) h),
      apostolBernoulliNumber_one, Nat.choose_symm hm, map_mul, map_natCast, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), map_zero]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
      have hk_le := mem_range_succ_iff.mp hk
      omega

/-- The $0$-th Apostol–Bernoulli polynomial is constant $1$ if $\lambda = 1$ and $0$ otherwise. -/
@[simp, grind =]
theorem apostolBernoulli_zero (lam : K) :
    apostolBernoulli lam 0 = Polynomial.C (@ite _ (lam = 1) (Classical.propDecidable _) 1 0) := by
  simp [apostolBernoulli_def]

/-- The $n$-th Apostol–Euler polynomial $\mathfrak{E}_n(X; \lambda) \in K[X]$ for parameter
$\lambda \in K$ ($\lambda \ne -1$) over a characteristic-zero field $K$. -/
noncomputable def apostolEuler (lam : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1), Polynomial.monomial (n - k) ((n.choose k : K) * apostolEulerNumber lam k)

/-- Definitional binomial expansion of `Polynomial.apostolEuler`. -/
theorem apostolEuler_def (lam : K) (n : ℕ) :
    apostolEuler lam n =
      ∑ k ∈ range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : K) * apostolEulerNumber lam k) := rfl

/-- Evaluating `Polynomial.apostolEuler lam n` at $x \in K$ as a binomial sum. -/
theorem eval_apostolEuler (lam : K) (n : ℕ) (x : K) :
    (apostolEuler lam n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * apostolEulerNumber lam k * x ^ (n - k) := by
  rw [apostolEuler_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_monomial]

/-- Evaluating `Polynomial.apostolEuler lam n` at $0$ recovers $\mathfrak{E}_n(\lambda)$. -/
@[simp, grind =]
theorem eval_apostolEuler_zero (lam : K) (n : ℕ) :
    (apostolEuler lam n).eval 0 = apostolEulerNumber lam n := by
  rw [eval_apostolEuler, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, one_mul]
  have hz : ∑ k ∈ range n,
      (n.choose k : K) * apostolEulerNumber lam k * (0 : K) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- The $0$-th Apostol–Euler polynomial for $\lambda \ne -1$ is the constant
$\frac{2}{\lambda + 1}$. -/
@[simp, grind =]
theorem apostolEuler_zero {lam : K} (hlam : lam ≠ -1) :
    apostolEuler lam 0 = Polynomial.C (2 / (lam + 1)) := by
  simp [apostolEuler_def, apostolEulerNumber_zero hlam]

end Polynomial

namespace PowerSeries

/-- Formal exponential generating power series
$\sum_{n=0}^\infty \mathfrak{B}_n(x; \lambda) \frac{X^n}{n!} \in K\llbracket X \rrbracket$. -/
noncomputable def apostolBernoulliPoly (lam x : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (Polynomial.apostolBernoulli lam n).eval x

/-- Definitional formula for `PowerSeries.apostolBernoulliPoly`. -/
theorem apostolBernoulliPoly_def (lam x : K) :
    apostolBernoulliPoly lam x =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (Polynomial.apostolBernoulli lam n).eval x :=
  rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.apostolBernoulliPoly lam x`. -/
@[simp, grind =]
theorem coeff_apostolBernoulliPoly (lam x : K) (n : ℕ) :
    PowerSeries.coeff n (apostolBernoulliPoly lam x) =
      (n.factorial : K)⁻¹ * (Polynomial.apostolBernoulli lam n).eval x :=
  PowerSeries.coeff_mk n _

/-- Exponential factorization of `PowerSeries.apostolBernoulliPoly`:
$\mathcal{B}(x; \lambda; X) = \mathcal{B}(\lambda, X) \exp(x X)$. -/
theorem apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp (lam x : K) :
    apostolBernoulliPoly lam x =
      apostolBernoulliNumberSeries lam * PowerSeries.rescale x (PowerSeries.exp K) := by
  have hnum : apostolBernoulliNumberSeries lam =
      PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * apostolBernoulliNumber lam k := by
    ext k
    rw [PowerSeries.coeff_mk, apostolBernoulliNumber_def]
    have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [inv_mul_cancel_left₀ hfac]
  ext n
  rw [coeff_apostolBernoulliPoly, hnum, coeff_egf_mul_rescale_exp,
    Polynomial.eval_apostolBernoulli]

/-- Functional equation of `PowerSeries.apostolBernoulliPoly` for every $\lambda \in K$:
$(\lambda \exp(X) - 1) \cdot \mathcal{B}(x; \lambda; X) = X \exp(x X)$. -/
theorem mul_apostolBernoulliPoly (lam x : K) :
    (PowerSeries.C lam * PowerSeries.exp K - 1) * apostolBernoulliPoly lam x =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
  rw [apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp, ← mul_assoc,
    mul_apostolBernoulliNumberSeries]

/-- Uniqueness characterization of `PowerSeries.apostolBernoulliPoly` from its functional
equation. -/
theorem eq_apostolBernoulliPoly_of_mul_eq {lam x : K} {F : PowerSeries K}
    (hF : (PowerSeries.C lam * PowerSeries.exp K - 1) * F =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K)) :
    F = apostolBernoulliPoly lam x :=
  mul_left_cancel₀ (C_mul_exp_sub_one_ne_zero lam) (hF.trans (mul_apostolBernoulliPoly lam x).symm)

/-- Formal exponential generating power series
$\sum_{n=0}^\infty \mathfrak{E}_n(x; \lambda) \frac{X^n}{n!} \in K\llbracket X \rrbracket$. -/
noncomputable def apostolEulerPoly (lam x : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (Polynomial.apostolEuler lam n).eval x

/-- Definitional formula for `PowerSeries.apostolEulerPoly`. -/
theorem apostolEulerPoly_def (lam x : K) :
    apostolEulerPoly lam x =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * (Polynomial.apostolEuler lam n).eval x := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.apostolEulerPoly lam x`. -/
@[simp, grind =]
theorem coeff_apostolEulerPoly (lam x : K) (n : ℕ) :
    PowerSeries.coeff n (apostolEulerPoly lam x) =
      (n.factorial : K)⁻¹ * (Polynomial.apostolEuler lam n).eval x :=
  PowerSeries.coeff_mk n _

/-- Exponential factorization of `PowerSeries.apostolEulerPoly`:
$\mathcal{E}(x; \lambda; X) = \mathcal{E}(\lambda, X) \exp(x X)$. -/
theorem apostolEulerPoly_eq_numberSeries_mul_rescale_exp (lam x : K) :
    apostolEulerPoly lam x =
      apostolEulerNumberSeries lam * PowerSeries.rescale x (PowerSeries.exp K) := by
  have hnum : apostolEulerNumberSeries lam =
      PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * apostolEulerNumber lam k := by
    ext k
    rw [PowerSeries.coeff_mk, apostolEulerNumber_def]
    have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [inv_mul_cancel_left₀ hfac]
  ext n
  rw [coeff_apostolEulerPoly, hnum, coeff_egf_mul_rescale_exp, Polynomial.eval_apostolEuler]

/-- Functional equation of `PowerSeries.apostolEulerPoly` for every $\lambda \ne -1$:
$(\lambda \exp(X) + 1) \cdot \mathcal{E}(x; \lambda; X) = 2 \exp(x X)$. -/
theorem mul_apostolEulerPoly {lam : K} (hlam : lam ≠ -1) (x : K) :
    (PowerSeries.C lam * PowerSeries.exp K + 1) * apostolEulerPoly lam x =
      (2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K) := by
  rw [apostolEulerPoly_eq_numberSeries_mul_rescale_exp, ← mul_assoc,
    mul_apostolEulerNumberSeries hlam]

/-- Uniqueness characterization of `PowerSeries.apostolEulerPoly` from its functional equation. -/
theorem eq_apostolEulerPoly_of_mul_eq {lam : K} (hlam : lam ≠ -1) {x : K} {F : PowerSeries K}
    (hF : (PowerSeries.C lam * PowerSeries.exp K + 1) * F =
      (2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K)) :
    F = apostolEulerPoly lam x :=
  mul_left_cancel₀ (C_mul_exp_add_one_ne_zero hlam)
    (hF.trans (mul_apostolEulerPoly hlam x).symm)

/-- At $\lambda = 1$, `PowerSeries.apostolEulerPoly 1 x` equals `PowerSeries.eulerPoly x`. -/
@[simp, grind =]
theorem apostolEulerPoly_one (x : K) :
    apostolEulerPoly (1 : K) x = eulerPoly x := by
  have hne : (1 : K) ≠ -1 := by norm_num
  refine (eq_apostolEulerPoly_of_mul_eq hne ?_).symm
  rw [map_one, one_mul]
  exact exp_add_one_mul_eulerPoly x

end PowerSeries

namespace Polynomial

/-- At $\lambda = 1$, `Polynomial.apostolEuler 1 n` agrees with `Polynomial.euler n`. -/
@[simp, grind =]
theorem apostolEuler_one (n : ℕ) :
    apostolEuler (1 : K) n = (Polynomial.euler n).map (algebraMap ℚ K) := by
  have hev : ∀ x : K, (apostolEuler (1 : K) n).eval x =
      ((Polynomial.euler n).map (algebraMap ℚ K)).eval x := fun x ↦ by
    have hcoeff := congr_arg (PowerSeries.coeff n) (PowerSeries.apostolEulerPoly_one x)
    rw [PowerSeries.coeff_apostolEulerPoly, PowerSeries.coeff_eulerPoly, Algebra.smul_def,
      ← eval_map_algebraMap, map_inv₀, map_natCast] at hcoeff
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact mul_left_cancel₀ (inv_ne_zero hfac) hcoeff
  exact Polynomial.funext hev

/-- Appell translation identity for `Polynomial.apostolBernoulli`:
$\mathfrak{B}_n(x + y; \lambda) = \sum_{k=0}^n \binom{n}{k} \mathfrak{B}_k(x; \lambda) y^{n-k}$. -/
theorem apostolBernoulli_add (lam : K) (n : ℕ) (x y : K) :
    (apostolBernoulli lam n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (apostolBernoulli lam k).eval x * y ^ (n - k) := by
  have hser : PowerSeries.apostolBernoulliPoly lam (x + y) =
      PowerSeries.apostolBernoulliPoly lam x * PowerSeries.rescale y (PowerSeries.exp K) := by
    rw [PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp,
      mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
  have hc := congr_arg (PowerSeries.coeff n) hser
  have hrhs : PowerSeries.coeff n
      (PowerSeries.apostolBernoulliPoly lam x * PowerSeries.rescale y (PowerSeries.exp K)) =
      (n.factorial : K)⁻¹ *
        ∑ k ∈ range (n + 1),
          (n.choose k : K) * (apostolBernoulli lam k).eval x * y ^ (n - k) := by
    have hmk : PowerSeries.apostolBernoulliPoly lam x =
        PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * (apostolBernoulli lam k).eval x := rfl
    rw [hmk]
    exact coeff_egf_mul_rescale_exp (fun k ↦ (apostolBernoulli lam k).eval x) y n
  rw [PowerSeries.coeff_apostolBernoulliPoly, hrhs] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hfac) hc

/-- Appell translation identity for `Polynomial.apostolEuler`:
$\mathfrak{E}_n(x + y; \lambda) = \sum_{k=0}^n \binom{n}{k} \mathfrak{E}_k(x; \lambda) y^{n-k}$. -/
theorem apostolEuler_add (lam : K) (n : ℕ) (x y : K) :
    (apostolEuler lam n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (apostolEuler lam k).eval x * y ^ (n - k) := by
  have hser : PowerSeries.apostolEulerPoly lam (x + y) =
      PowerSeries.apostolEulerPoly lam x * PowerSeries.rescale y (PowerSeries.exp K) := by
    rw [PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
      mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
  have hc := congr_arg (PowerSeries.coeff n) hser
  have hrhs : PowerSeries.coeff n
      (PowerSeries.apostolEulerPoly lam x * PowerSeries.rescale y (PowerSeries.exp K)) =
      (n.factorial : K)⁻¹ *
        ∑ k ∈ range (n + 1),
          (n.choose k : K) * (apostolEuler lam k).eval x * y ^ (n - k) := by
    have hmk : PowerSeries.apostolEulerPoly lam x =
        PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * (apostolEuler lam k).eval x := rfl
    rw [hmk]
    exact coeff_egf_mul_rescale_exp (fun k ↦ (apostolEuler lam k).eval x) y n
  rw [PowerSeries.coeff_apostolEulerPoly, hrhs] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hfac) hc

/-- Formal derivative identity for `Polynomial.apostolBernoulli`:
$\frac{\mathrm{d}}{\mathrm{d}X} \mathfrak{B}_{n+1}(X; \lambda) =
(n + 1) \mathfrak{B}_n(X; \lambda)$. -/
theorem derivative_apostolBernoulli_add_one (lam : K) (n : ℕ) :
    Polynomial.derivative (apostolBernoulli lam (n + 1)) =
      ((n + 1 : ℕ) : K[X]) * apostolBernoulli lam n := by
  rw [apostolBernoulli_def, derivative_sum, range_add_one, sum_insert notMem_range_self,
    tsub_self, derivative_monomial, Nat.cast_zero, mul_zero, map_zero, zero_add,
    apostolBernoulli_def, mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [derivative_monomial, hsub, ← C_eq_natCast, C_mul_monomial]
  congr 1
  have hch_nat : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
    rw [← Nat.choose_mul_succ_eq n k, mul_comm]
  have hch : ((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K) =
      ((n + 1 : ℕ) : K) * (n.choose k : K) := by
    exact_mod_cast hch_nat
  calc
    ((n + 1).choose k : K) * apostolBernoulliNumber lam k * ((n + 1 - k : ℕ) : K)
        = (((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K)) * apostolBernoulliNumber lam k := by
          ring
    _ = ((n + 1 : ℕ) : K) * ((n.choose k : K) * apostolBernoulliNumber lam k) := by
          rw [hch]; ring

/-- Formal derivative identity for `Polynomial.apostolEuler`:
$\frac{\mathrm{d}}{\mathrm{d}X} \mathfrak{E}_{n+1}(X; \lambda) =
(n + 1) \mathfrak{E}_n(X; \lambda)$. -/
theorem derivative_apostolEuler_add_one (lam : K) (n : ℕ) :
    Polynomial.derivative (apostolEuler lam (n + 1)) =
      ((n + 1 : ℕ) : K[X]) * apostolEuler lam n := by
  rw [apostolEuler_def, derivative_sum, range_add_one, sum_insert notMem_range_self,
    tsub_self, derivative_monomial, Nat.cast_zero, mul_zero, map_zero, zero_add,
    apostolEuler_def, mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : n + 1 - k - 1 = n - k := by omega
  rw [derivative_monomial, hsub, ← C_eq_natCast, C_mul_monomial]
  congr 1
  have hch_nat : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
    rw [← Nat.choose_mul_succ_eq n k, mul_comm]
  have hch : ((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K) =
      ((n + 1 : ℕ) : K) * (n.choose k : K) := by
    exact_mod_cast hch_nat
  calc
    ((n + 1).choose k : K) * apostolEulerNumber lam k * ((n + 1 - k : ℕ) : K)
        = (((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K)) * apostolEulerNumber lam k := by
          ring
    _ = ((n + 1 : ℕ) : K) * ((n.choose k : K) * apostolEulerNumber lam k) := by
          rw [hch]; ring

/-- Difference equation for `Polynomial.apostolBernoulli`:
$\lambda \mathfrak{B}_n(x + 1; \lambda) - \mathfrak{B}_n(x; \lambda) = n x^{n-1}$. -/
theorem eval_apostolBernoulli_add_one_sub (lam : K) (n : ℕ) (x : K) :
    lam * (apostolBernoulli lam n).eval (x + 1) - (apostolBernoulli lam n).eval x =
      (n : K) * x ^ (n - 1) := by
  have hser : PowerSeries.C lam * PowerSeries.apostolBernoulliPoly lam (x + 1) -
      PowerSeries.apostolBernoulliPoly lam x =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
    have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp K) =
        PowerSeries.exp K * PowerSeries.rescale x (PowerSeries.exp K) := by
      rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply,
        mul_comm]
    calc
      PowerSeries.C lam * PowerSeries.apostolBernoulliPoly lam (x + 1) -
          PowerSeries.apostolBernoulliPoly lam x
          = PowerSeries.C lam * (PowerSeries.apostolBernoulliNumberSeries lam *
              (PowerSeries.exp K * PowerSeries.rescale x (PowerSeries.exp K))) -
            PowerSeries.apostolBernoulliNumberSeries lam *
              PowerSeries.rescale x (PowerSeries.exp K) := by
          rw [PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp,
            PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp, hexp]
      _ = ((PowerSeries.C lam * PowerSeries.exp K - 1) *
            PowerSeries.apostolBernoulliNumberSeries lam) *
            PowerSeries.rescale x (PowerSeries.exp K) := by ring
      _ = PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
          rw [PowerSeries.mul_apostolBernoulliNumberSeries]
  have hc := congr_arg (PowerSeries.coeff n) hser
  cases n with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolBernoulliPoly,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, PowerSeries.coeff_zero_X_mul,
      Nat.cast_zero, zero_mul] at hc ⊢
    exact hc
  | succ m =>
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolBernoulliPoly,
      PowerSeries.coeff_apostolBernoulliPoly, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
      Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div] at hc
    have hfac : ((m + 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsucc : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) := by
      exact_mod_cast Nat.factorial_succ m
    have hlhs : ((m + 1).factorial : K) *
        (lam * (((m + 1).factorial : K)⁻¹ * (apostolBernoulli lam (m + 1)).eval (x + 1)) -
          ((m + 1).factorial : K)⁻¹ * (apostolBernoulli lam (m + 1)).eval x) =
        lam * (apostolBernoulli lam (m + 1)).eval (x + 1) -
          (apostolBernoulli lam (m + 1)).eval x := by
      field_simp [hfac]
    have hrhs : ((m + 1).factorial : K) * (x ^ m * (m.factorial : K)⁻¹) =
        ((m + 1 : ℕ) : K) * x ^ m := by
      rw [hsucc]; field_simp [hfac_m]
    rw [← hlhs, hc, hrhs, Nat.add_sub_cancel]

/-- Difference equation for `Polynomial.apostolEuler` ($\lambda \ne -1$):
$\lambda \mathfrak{E}_n(x + 1; \lambda) + \mathfrak{E}_n(x; \lambda) = 2 x^n$. -/
theorem eval_apostolEuler_add_one_add {lam : K} (hlam : lam ≠ -1) (n : ℕ) (x : K) :
    lam * (apostolEuler lam n).eval (x + 1) + (apostolEuler lam n).eval x = 2 * x ^ n := by
  have hser : PowerSeries.C lam * PowerSeries.apostolEulerPoly lam (x + 1) +
      PowerSeries.apostolEulerPoly lam x =
      (2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K) := by
    have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp K) =
        PowerSeries.exp K * PowerSeries.rescale x (PowerSeries.exp K) := by
      rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply,
        mul_comm]
    calc
      PowerSeries.C lam * PowerSeries.apostolEulerPoly lam (x + 1) +
          PowerSeries.apostolEulerPoly lam x
          = PowerSeries.C lam * (PowerSeries.apostolEulerNumberSeries lam *
              (PowerSeries.exp K * PowerSeries.rescale x (PowerSeries.exp K))) +
            PowerSeries.apostolEulerNumberSeries lam *
              PowerSeries.rescale x (PowerSeries.exp K) := by
          rw [PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
            PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp, hexp]
      _ = ((PowerSeries.C lam * PowerSeries.exp K + 1) *
            PowerSeries.apostolEulerNumberSeries lam) *
            PowerSeries.rescale x (PowerSeries.exp K) := by ring
      _ = (2 : PowerSeries K) * PowerSeries.rescale x (PowerSeries.exp K) := by
          rw [PowerSeries.mul_apostolEulerNumberSeries hlam]
  have hc := congr_arg (PowerSeries.coeff n) hser
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolEulerPoly,
    PowerSeries.coeff_apostolEulerPoly, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast, one_div] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hlhs : (n.factorial : K) *
      (lam * ((n.factorial : K)⁻¹ * (apostolEuler lam n).eval (x + 1)) +
        (n.factorial : K)⁻¹ * (apostolEuler lam n).eval x) =
      lam * (apostolEuler lam n).eval (x + 1) + (apostolEuler lam n).eval x := by
    field_simp [hfac]
  have hrhs : (n.factorial : K) * (2 * (x ^ n * (n.factorial : K)⁻¹)) = 2 * x ^ n := by
    field_simp [hfac]
  rw [← hlhs, hc, hrhs]

end Polynomial

end NumbersAndPolys

end FormalApostol

/-! ### Functoriality Under Field Homomorphisms and Real Specializations -/

section FunctorialAndReal

section Functorial

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

private lemma map_bernoulliPowerSeries (f : K →+* L) :
    PowerSeries.map f (bernoulliPowerSeries K) = bernoulliPowerSeries L := by
  ext n
  simp only [PowerSeries.coeff_map, bernoulliPowerSeries, PowerSeries.coeff_mk,
    RingHom.map_rat_algebraMap]

/-- Field homomorphisms between characteristic-zero fields preserve
`PowerSeries.apostolBernoulliNumberSeries`. -/
@[simp, grind =]
theorem PowerSeries.map_apostolBernoulliNumberSeries (f : K →+* L) (lam : K) :
    PowerSeries.map f (PowerSeries.apostolBernoulliNumberSeries lam) =
      PowerSeries.apostolBernoulliNumberSeries (f lam) := by
  by_cases hlam : lam = 1
  · subst hlam; simp [map_bernoulliPowerSeries]
  · have hflam : f lam ≠ 1 := fun h ↦ hlam (f.injective (h.trans (map_one f).symm))
    have hmul : (PowerSeries.C (f lam) * PowerSeries.exp L - 1) *
        PowerSeries.map f (PowerSeries.apostolBernoulliNumberSeries lam) = PowerSeries.X := by
      have h1 := congr_arg (PowerSeries.map f) (PowerSeries.mul_apostolBernoulliNumberSeries lam)
      simpa only [map_mul, map_sub, map_one, PowerSeries.map_C, PowerSeries.map_exp,
        PowerSeries.map_X] using h1
    have hc : PowerSeries.constantCoeff (PowerSeries.C (f lam) * PowerSeries.exp L - 1) ≠ 0 := by
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
        mul_one, map_one]
      exact sub_ne_zero.mpr hflam
    have hinv : PowerSeries.map f (PowerSeries.apostolBernoulliNumberSeries lam) =
        PowerSeries.X * (PowerSeries.C (f lam) * PowerSeries.exp L - 1)⁻¹ := by
      calc
        PowerSeries.map f (PowerSeries.apostolBernoulliNumberSeries lam)
            = ((PowerSeries.C (f lam) * PowerSeries.exp L - 1) *
                (PowerSeries.C (f lam) * PowerSeries.exp L - 1)⁻¹) *
                PowerSeries.map f (PowerSeries.apostolBernoulliNumberSeries lam) := by
            rw [PowerSeries.mul_inv_cancel _ hc, one_mul]
        _ = ((PowerSeries.C (f lam) * PowerSeries.exp L - 1) *
              PowerSeries.map f (PowerSeries.apostolBernoulliNumberSeries lam)) *
              (PowerSeries.C (f lam) * PowerSeries.exp L - 1)⁻¹ := by ring
        _ = PowerSeries.X * (PowerSeries.C (f lam) * PowerSeries.exp L - 1)⁻¹ := by rw [hmul]
    rw [hinv, PowerSeries.apostolBernoulliNumberSeries_of_ne_one hflam]

/-- Field homomorphisms preserve `apostolBernoulliNumber`. -/
@[simp, grind =]
theorem map_apostolBernoulliNumber (f : K →+* L) (lam : K) (n : ℕ) :
    f (apostolBernoulliNumber lam n) = apostolBernoulliNumber (f lam) n := by
  rw [apostolBernoulliNumber_def, apostolBernoulliNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, PowerSeries.map_apostolBernoulliNumberSeries]

/-- Field homomorphisms preserve `Polynomial.apostolBernoulli`. -/
@[simp, grind =]
theorem Polynomial.map_apostolBernoulli (f : K →+* L) (lam : K) (n : ℕ) :
    (Polynomial.apostolBernoulli lam n).map f = Polynomial.apostolBernoulli (f lam) n := by
  rw [Polynomial.apostolBernoulli_def, Polynomial.apostolBernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_apostolBernoulliNumber]

/-- Field homomorphisms preserve `PowerSeries.apostolEulerNumberSeries` when $\lambda \ne -1$. -/
@[simp, grind =]
theorem PowerSeries.map_apostolEulerNumberSeries (f : K →+* L) {lam : K} (hlam : lam ≠ -1) :
    PowerSeries.map f (PowerSeries.apostolEulerNumberSeries lam) =
      PowerSeries.apostolEulerNumberSeries (f lam) := by
  have hflam : f lam ≠ -1 := fun h ↦ hlam (f.injective (by rw [h, map_neg, map_one]))
  have hmul : (PowerSeries.C (f lam) * PowerSeries.exp L + 1) *
      PowerSeries.map f (PowerSeries.apostolEulerNumberSeries lam) = 2 := by
    have h1 := congr_arg (PowerSeries.map f) (PowerSeries.mul_apostolEulerNumberSeries hlam)
    simpa only [map_mul, map_add, map_one, map_ofNat, PowerSeries.map_C, PowerSeries.map_exp]
      using h1
  have hc : PowerSeries.constantCoeff (PowerSeries.C (f lam) * PowerSeries.exp L + 1) ≠ 0 := by
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      mul_one, map_one]
    exact fun h ↦ hflam (eq_neg_of_add_eq_zero_left h)
  have hinv : PowerSeries.map f (PowerSeries.apostolEulerNumberSeries lam) =
      (2 : PowerSeries L) * (PowerSeries.C (f lam) * PowerSeries.exp L + 1)⁻¹ := by
    calc
      PowerSeries.map f (PowerSeries.apostolEulerNumberSeries lam)
          = ((PowerSeries.C (f lam) * PowerSeries.exp L + 1) *
              (PowerSeries.C (f lam) * PowerSeries.exp L + 1)⁻¹) *
              PowerSeries.map f (PowerSeries.apostolEulerNumberSeries lam) := by
          rw [PowerSeries.mul_inv_cancel _ hc, one_mul]
      _ = ((PowerSeries.C (f lam) * PowerSeries.exp L + 1) *
            PowerSeries.map f (PowerSeries.apostolEulerNumberSeries lam)) *
            (PowerSeries.C (f lam) * PowerSeries.exp L + 1)⁻¹ := by ring
      _ = (2 : PowerSeries L) * (PowerSeries.C (f lam) * PowerSeries.exp L + 1)⁻¹ := by rw [hmul]
  rw [hinv, PowerSeries.apostolEulerNumberSeries_def]

/-- Field homomorphisms preserve `apostolEulerNumber` when $\lambda \ne -1$. -/
@[simp, grind =]
theorem map_apostolEulerNumber (f : K →+* L) {lam : K} (hlam : lam ≠ -1) (n : ℕ) :
    f (apostolEulerNumber lam n) = apostolEulerNumber (f lam) n := by
  rw [apostolEulerNumber_def, apostolEulerNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, PowerSeries.map_apostolEulerNumberSeries f hlam]

/-- Field homomorphisms preserve `Polynomial.apostolEuler` when $\lambda \ne -1$. -/
@[simp, grind =]
theorem Polynomial.map_apostolEuler (f : K →+* L) {lam : K} (hlam : lam ≠ -1) (n : ℕ) :
    (Polynomial.apostolEuler lam n).map f = Polynomial.apostolEuler (f lam) n := by
  rw [Polynomial.apostolEuler_def, Polynomial.apostolEuler_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_apostolEulerNumber f hlam]

end Functorial

/-- Real evaluation of the $n$-th Apostol–Bernoulli polynomial at $x \in \mathbb{R}$ and
parameter $\lambda \in \mathbb{R}$. -/
noncomputable def apostolBernoulliFun (n : ℕ) (x lam : ℝ) : ℝ :=
  (Polynomial.apostolBernoulli lam n).eval x

/-- Definitional formula for `apostolBernoulliFun`. -/
theorem apostolBernoulliFun_def (n : ℕ) (x lam : ℝ) :
    apostolBernoulliFun n x lam = (Polynomial.apostolBernoulli lam n).eval x := rfl

/-- At $\lambda = 1$, `apostolBernoulliFun n x 1` agrees with Mathlib's `bernoulliFun n x`. -/
@[simp, grind =]
theorem apostolBernoulliFun_one (n : ℕ) (x : ℝ) :
    apostolBernoulliFun n x 1 = bernoulliFun n x := by
  rw [apostolBernoulliFun_def, Polynomial.apostolBernoulli_one, Polynomial.eval_map_algebraMap,
    bernoulliFun_eq_aeval]

/-- Complex cast of `apostolBernoulliFun` agrees with complex evaluation of
`Polynomial.apostolBernoulli`. -/
theorem ofReal_apostolBernoulliFun (n : ℕ) (x lam : ℝ) :
    (apostolBernoulliFun n x lam : ℂ) =
      (Polynomial.apostolBernoulli (lam : ℂ) n).eval (x : ℂ) := by
  rw [apostolBernoulliFun_def, Polynomial.eval_apostolBernoulli, Polynomial.eval_apostolBernoulli]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (n.choose k : ℂ) * Complex.ofRealHom (apostolBernoulliNumber lam k) * (x : ℂ) ^ (n - k) = _
  rw [map_apostolBernoulliNumber]; rfl

/-- Appell translation identity for `apostolBernoulliFun` on $\mathbb{R}$. -/
theorem apostolBernoulliFun_add (n : ℕ) (x y lam : ℝ) :
    apostolBernoulliFun n (x + y) lam =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * apostolBernoulliFun k x lam * y ^ (n - k) :=
  Polynomial.apostolBernoulli_add lam n x y

/-- At degree $n = 0$, `apostolBernoulliFun 0 x lam` equals `if lam = 1 then 1 else 0`. -/
@[simp, grind =]
theorem apostolBernoulliFun_zero (x lam : ℝ) :
    apostolBernoulliFun 0 x lam = @ite _ (lam = 1) (Classical.propDecidable _) 1 0 := by
  rw [apostolBernoulliFun_def, Polynomial.apostolBernoulli_zero, Polynomial.eval_C]

/-- Real evaluation of the $n$-th Apostol–Euler polynomial at $x \in \mathbb{R}$ and
parameter $\lambda \in \mathbb{R}$ ($\lambda \ne -1$). -/
noncomputable def apostolEulerFun (n : ℕ) (x lam : ℝ) : ℝ :=
  (Polynomial.apostolEuler lam n).eval x

/-- Definitional formula for `apostolEulerFun`. -/
theorem apostolEulerFun_def (n : ℕ) (x lam : ℝ) :
    apostolEulerFun n x lam = (Polynomial.apostolEuler lam n).eval x := rfl

/-- At $\lambda = 1$, `apostolEulerFun n x 1` agrees with `eulerFun n x`. -/
@[simp, grind =]
theorem apostolEulerFun_one (n : ℕ) (x : ℝ) :
    apostolEulerFun n x 1 = eulerFun n x := by
  rw [apostolEulerFun_def, Polynomial.apostolEuler_one, Polynomial.eval_map_algebraMap,
    eulerFun_def]

/-- Complex cast of `apostolEulerFun` agrees with complex evaluation of
`Polynomial.apostolEuler` when $\lambda \ne -1$. -/
theorem ofReal_apostolEulerFun (n : ℕ) (x : ℝ) {lam : ℝ} (hlam : lam ≠ -1) :
    (apostolEulerFun n x lam : ℂ) =
      (Polynomial.apostolEuler (lam : ℂ) n).eval (x : ℂ) := by
  rw [apostolEulerFun_def, Polynomial.eval_apostolEuler, Polynomial.eval_apostolEuler]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (n.choose k : ℂ) * Complex.ofRealHom (apostolEulerNumber lam k) * (x : ℂ) ^ (n - k) = _
  rw [map_apostolEulerNumber _ hlam]; rfl

/-- Appell translation identity for `apostolEulerFun` on $\mathbb{R}$. -/
theorem apostolEulerFun_add (n : ℕ) (x y lam : ℝ) :
    apostolEulerFun n (x + y) lam =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * apostolEulerFun k x lam * y ^ (n - k) :=
  Polynomial.apostolEuler_add lam n x y

/-- At degree $n = 0$ and $\lambda \ne -1$, `apostolEulerFun 0 x lam = 2 / (lam + 1)`. -/
@[simp, grind =]
theorem apostolEulerFun_zero_eq (x : ℝ) {lam : ℝ} (hlam : lam ≠ -1) :
    apostolEulerFun 0 x lam = 2 / (lam + 1) := by
  simp [apostolEulerFun_def, hlam]

end FunctorialAndReal
