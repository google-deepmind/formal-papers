module

public import PaperLib.Algebra.CharP.Derivation
public import PaperLib.Analysis.Polynomial.BernsteinLax
public import PaperLib.Analysis.Polynomial.Flat

import PaperLib.Analysis.Polynomial.EnestromQuantitative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Kahane Unimodular Polynomials, the Euler Derivation, and Unimodular Entire Limits

This module develops Kahane unimodular polynomials $\mathcal{K}_n$, real unimodular polynomials
$\mathcal{L}_n$, iterated coefficient/degree/$\ell^2$ identities for the algebraic Euler derivation
`Polynomial.eulerDerivation` ($D = X \frac{\mathrm{d}}{\mathrm{d}X}$) together with the discrete
Riemann-sum power limit, and the complex-analytic classification of entire functions
$g \colon \mathbb{C} \to \mathbb{C}$ satisfying $g(0) = 1$, $|g(x)| = 1$ on $\mathbb{R}$,
$|g(z)| \le 1$ for $\mathrm{Im}\,z \ge 0$, and $|g(z)| \le \exp(-\mathrm{Im}\,z)$ for
$\mathrm{Im}\,z \le 0$ as $g(z) = \exp(i c z)$ ($c \in [0, 1]$).

## Main declarations

- `Polynomial.IsKahanePoly`, `Polynomial.isKahanePoly_def`, `Polynomial.kahanePolynomials`,
  `Polynomial.kahanePolynomials_def`, `Polynomial.mem_kahanePolynomials_iff`,
  `Polynomial.isKahanePoly_iff_exists_coeff`.
- `Polynomial.IsRealUnimodularPoly`, `Polynomial.isRealUnimodularPoly_def`,
  `Polynomial.realUnimodularPolynomials`, `Polynomial.realUnimodularPolynomials_def`,
  `Polynomial.mem_realUnimodularPolynomials_iff`, `Polynomial.IsRealUnimodularPoly.isKahanePoly`,
  `Polynomial.realUnimodularPolynomials_subset_kahanePolynomials`,
  `Polynomial.isRealUnimodularPoly_iff_isLittlewoodPoly_X_mul`.
- `Polynomial.IsKahanePoly.ne_zero`, `Polynomial.IsKahanePoly.natDegree_eq`,
  `Polynomial.IsKahanePoly.degree_eq`, `Polynomial.IsKahanePoly.support_eq`,
  `Polynomial.IsKahanePoly.sq_l2Norm_eq`, `Polynomial.IsKahanePoly.l2Norm_eq_sqrt`,
  `Polynomial.IsKahanePoly.circleAverage_norm_eval_sq`,
  `Polynomial.IsKahanePoly.integral_norm_eval_exp_sq`,
  `Polynomial.IsKahanePoly.sqrt_le_circleSupNorm`,
  `Polynomial.IsKahanePoly.sInf_norm_eval_sphere_le_sqrt`, `Polynomial.IsKahanePoly.conjReverse`,
  `Polynomial.IsKahanePoly.not_forall_norm_eval_sphere_eq_sqrt`,
  `Polynomial.isRealUnimodularPoly_sum_X_pow`, `Polynomial.isKahanePoly_sum_X_pow`,
  `Polynomial.not_isKahanePoly_one_X`.
- `Polynomial.coeff_eulerDerivation`, `Polynomial.coeff_iterate_eulerDerivation`,
  `Polynomial.eval_eulerDerivation`, `Polynomial.natDegree_eulerDerivation_le`,
  `Polynomial.natDegree_iterate_eulerDerivation_le`,
  `Polynomial.coeff_iterate_eulerDerivation_eq_zero_of_gt`,
  `Polynomial.sq_l2Norm_iterate_eulerDerivation`,
  `Polynomial.IsKahanePoly.sq_l2Norm_iterate_eulerDerivation`, `Real.tendsto_sum_range_pow_div`.
- `Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type`,
  `Complex.existsUnique_eq_exp_I_mul_of_unimodular_real_of_exp_type`,
  `Complex.unimodular_real_exp_type_of_mem_Icc`, `Complex.not_exists_mem_Icc_exp_neg_I_mul`,
  `Complex.not_exists_mem_Icc_exp_two_mul_I_mul`.

## References

* Tamás Erdélyi, *The sequence of partial sums of a unimodular power series is not ultraflat*,
  arXiv:2504.19336 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial Real Topology

namespace Polynomial

/-! ### Kahane Polynomials and Real Unimodular Polynomials -/

section Unimodular

/-- A polynomial $p \in \mathbb{C}[X]$ is a **Kahane polynomial** (complex unimodular polynomial)
of degree $n$ if $\|p_k\| = 1$ for all $0 \le k \le n$ and $p_k = 0$ for all $k > n$.
Factored onto `Polynomial.IsUnimodularPoly`. -/
@[expose] def IsKahanePoly (n : ℕ) (p : ℂ[X]) : Prop :=
  IsUnimodularPoly n p

/-- Unfolding equation for `Polynomial.IsKahanePoly`. -/
theorem isKahanePoly_def (n : ℕ) (p : ℂ[X]) :
    IsKahanePoly n p ↔ (∀ k ≤ n, ‖p.coeff k‖ = 1) ∧ (∀ k > n, p.coeff k = 0) := Iff.rfl

/-- The set $\mathcal{K}_n$ of Kahane (complex unimodular) polynomials of degree $n$ in
$\mathbb{C}[X]$. -/
@[expose] def kahanePolynomials (n : ℕ) : Set ℂ[X] := {p | IsKahanePoly n p}

/-- Unfolding equation for `Polynomial.kahanePolynomials`. -/
theorem kahanePolynomials_def (n : ℕ) : kahanePolynomials n = {p | IsKahanePoly n p} := rfl

@[simp, grind =]
theorem mem_kahanePolynomials_iff {n : ℕ} {p : ℂ[X]} :
    p ∈ kahanePolynomials n ↔ IsKahanePoly n p := Iff.rfl

/-- Characterization of `Polynomial.IsKahanePoly` by existence of unimodular coefficients
$a_0, \dots, a_n \in \mathbb{C}$ with $p = \sum_{k=0}^n a_k X^k$. -/
theorem isKahanePoly_iff_exists_coeff {n : ℕ} {p : ℂ[X]} :
    IsKahanePoly n p ↔
      ∃ a : ℕ → ℂ, (∀ k ≤ n, ‖a k‖ = 1) ∧ p = ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k :=
  isUnimodularPoly_iff_exists_coeff

/-- A polynomial $p \in \mathbb{C}[X]$ is a **real unimodular polynomial** ($0$-indexed Littlewood
polynomial) of degree $n$ if $p_k \in \{1, -1\}$ for all $0 \le k \le n$ and $p_k = 0$ for all
$k > n$. Factored onto `Polynomial.IsLittlewoodPoly (n + 1) (X * p)`. -/
@[expose] def IsRealUnimodularPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  IsLittlewoodPoly (n + 1) (X * p)

/-- Unfolding equation for `Polynomial.IsRealUnimodularPoly`. -/
theorem isRealUnimodularPoly_def (n : ℕ) (p : ℂ[X]) :
    IsRealUnimodularPoly n p ↔
      (∀ k ≤ n, p.coeff k = 1 ∨ p.coeff k = -1) ∧ (∀ k > n, p.coeff k = 0) := by
  rw [IsRealUnimodularPoly, isLittlewoodPoly_X_mul_iff, natDegree_le_iff_coeff_eq_zero, and_comm]

/-- The set $\mathcal{L}_n$ of real unimodular polynomials of degree $n$ in $\mathbb{C}[X]$. -/
@[expose] def realUnimodularPolynomials (n : ℕ) : Set ℂ[X] := {p | IsRealUnimodularPoly n p}

/-- Unfolding equation for `Polynomial.realUnimodularPolynomials`. -/
theorem realUnimodularPolynomials_def (n : ℕ) :
    realUnimodularPolynomials n = {p | IsRealUnimodularPoly n p} := rfl

@[simp, grind =]
theorem mem_realUnimodularPolynomials_iff {n : ℕ} {p : ℂ[X]} :
    p ∈ realUnimodularPolynomials n ↔ IsRealUnimodularPoly n p := Iff.rfl

/-- Every real unimodular polynomial of degree $n$ is a Kahane polynomial of degree $n$. -/
theorem IsRealUnimodularPoly.isKahanePoly {n : ℕ} {p : ℂ[X]} (hp : IsRealUnimodularPoly n p) :
    IsKahanePoly n p :=
  isUnimodularPoly_of_isLittlewoodPoly_X_mul hp

/-- Inclusion $\mathcal{L}_n \subseteq \mathcal{K}_n$ of real unimodular polynomials into Kahane
polynomials. -/
theorem realUnimodularPolynomials_subset_kahanePolynomials (n : ℕ) :
    realUnimodularPolynomials n ⊆ kahanePolynomials n :=
  fun _ hp ↦ hp.isKahanePoly

/-- Shift correspondence between $0$-indexed real unimodular polynomials of degree $n$ and
$1$-indexed Littlewood polynomials of degree $n + 1$: $p \in \mathcal{L}_n$ if and only if $X p$
satisfies `Polynomial.IsLittlewoodPoly (n + 1)`. -/
theorem isRealUnimodularPoly_iff_isLittlewoodPoly_X_mul {n : ℕ} {p : ℂ[X]} :
    IsRealUnimodularPoly n p ↔ IsLittlewoodPoly (n + 1) (X * p) := Iff.rfl

/-- Every Kahane polynomial of degree $n$ is nonzero. -/
theorem IsKahanePoly.ne_zero {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) : p ≠ 0 :=
  IsUnimodularPoly.ne_zero hp

/-- Every Kahane polynomial $p \in \mathcal{K}_n$ has natural degree $n$. -/
theorem IsKahanePoly.natDegree_eq {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    p.natDegree = n :=
  IsUnimodularPoly.natDegree_eq hp

/-- Every Kahane polynomial $p \in \mathcal{K}_n$ has exact algebraic degree $n$. -/
theorem IsKahanePoly.degree_eq {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    p.degree = n :=
  IsUnimodularPoly.degree_eq hp

/-- The support of any Kahane polynomial $p \in \mathcal{K}_n$ is `{0, 1, ..., n}`. -/
theorem IsKahanePoly.support_eq {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    p.support = Finset.range (n + 1) :=
  IsUnimodularPoly.support_eq hp

/-- Every Kahane polynomial $p \in \mathcal{K}_n$ has squared Euclidean norm $n + 1$. -/
theorem IsKahanePoly.sq_l2Norm_eq {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    p.l2Norm ^ 2 = (n : ℝ) + 1 :=
  IsUnimodularPoly.sq_l2Norm_eq hp

/-- Every Kahane polynomial $p \in \mathcal{K}_n$ has Euclidean norm $\sqrt{n + 1}$. -/
theorem IsKahanePoly.l2Norm_eq_sqrt {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    p.l2Norm = √((n : ℝ) + 1) :=
  IsUnimodularPoly.l2Norm_eq_sqrt hp

/-- Parseval circle-average formula $\frac{1}{2\pi}\int_0^{2\pi} |p(e^{it})|^2\,\mathrm{d}t = n + 1$
for $p \in \mathcal{K}_n$. -/
theorem IsKahanePoly.circleAverage_norm_eval_sq {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 = (n : ℝ) + 1 :=
  IsUnimodularPoly.circleAverage_norm_eval_sq hp

/-- Parseval integral formula $\int_0^{2\pi} |p(e^{it})|^2\,\mathrm{d}t = 2\pi(n + 1)$ for
$p \in \mathcal{K}_n$. -/
theorem IsKahanePoly.integral_norm_eval_exp_sq {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    ∫ t in (0 : ℝ)..(2 * π), ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 =
      2 * π * ((n : ℝ) + 1) :=
  IsUnimodularPoly.integral_norm_eval_exp_sq hp

/-- Lower bound $\sqrt{n + 1} \le \|p\|_{\mathbb{T}}$ on the unit-circle maximum of any Kahane
polynomial $p \in \mathcal{K}_n$. -/
theorem IsKahanePoly.sqrt_le_circleSupNorm {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    √((n : ℝ) + 1) ≤ p.circleSupNorm :=
  IsUnimodularPoly.sqrt_le_circleSupNorm hp

/-- Upper bound $\inf_{|z|=1} |p(z)| \le \sqrt{n + 1}$ on the unit-circle minimum of any Kahane
polynomial $p \in \mathcal{K}_n$. -/
theorem IsKahanePoly.sInf_norm_eval_sphere_le_sqrt {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) ≤ √((n : ℝ) + 1) :=
  IsUnimodularPoly.sInf_norm_eval_sphere_le_sqrt hp

/-- Stability of $\mathcal{K}_n$ under degree-$n$ conjugate-reciprocal reflection
`Polynomial.conjReverse`. -/
theorem IsKahanePoly.conjReverse {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p) :
    IsKahanePoly n (p.conjReverse n) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ coeff_conjReverse_eq_zero_of_gt hk⟩
  rw [coeff_conjReverse, ite_eq_left hk, Complex.norm_conj]
  exact hp.1 (n - k) (Nat.sub_le n k)

/-- No Kahane polynomial of degree $n \ge 1$ can have constant modulus $\sqrt{n + 1}$ everywhere on
the unit circle. -/
theorem IsKahanePoly.not_forall_norm_eval_sphere_eq_sqrt {n : ℕ} {p : ℂ[X]}
    (hp : IsKahanePoly n p) (hn : 1 ≤ n) :
    ¬ ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ = √((n : ℝ) + 1) := by
  intro hall
  set s : ℝ := √((n : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let q : ℂ[X] := C ((s : ℂ)⁻¹) * p
  have hq_unit : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = 1 := fun z hz ↦ by
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_of_nonneg hs_pos.le,
      hall z (mem_sphere_zero_iff_norm.mpr hz), inv_mul_cancel₀ hs_pos.ne']
  obtain ⟨c, d, _, hq_eq⟩ := eq_C_mul_X_pow_of_norm_eval_eq_one hq_unit
  have hq_coeff_ne : ∀ k ≤ n, q.coeff k ≠ 0 := fun k hk h0 ↦ by
    have hnorm : ‖q.coeff k‖ = s⁻¹ := by
      rw [coeff_C_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hs_pos.le, hp.1 k hk, mul_one]
    exact inv_ne_zero hs_pos.ne' (by simpa [h0] using hnorm.symm)
  have hd0 : d = 0 := by
    by_contra hd_ne
    have h0 := hq_coeff_ne 0 (Nat.zero_le n)
    rw [hq_eq, coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hd_ne), mul_zero] at h0
    exact h0 rfl
  refine hq_coeff_ne n le_rfl ?_
  rw [hq_eq, hd0, pow_zero, mul_one, coeff_C, ite_eq_right (by omega : n ≠ 0)]

/-- Positive witness: the Dirichlet geometric polynomial $\sum_{k=0}^n X^k$ is a real unimodular
polynomial of degree $n$. -/
theorem isRealUnimodularPoly_sum_X_pow (n : ℕ) :
    IsRealUnimodularPoly n (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k) := by
  rw [isRealUnimodularPoly_iff_isLittlewoodPoly_X_mul,
    show X * ∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k =
        partialSumPoly (fun _ ↦ (1 : ℂ)) (n + 1) by
      rw [Finset.mul_sum, partialSumPoly_def]
      refine Finset.sum_nbij (· + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun m hm ↦ ⟨m - 1,
          Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hm with ⟨_, _⟩; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
        (fun k _ ↦ by rw [monomial_one_right_eq_X_pow, pow_succ'])]
  exact isLittlewoodPoly_partialSumPoly_one (n + 1)

/-- Positive witness: the Dirichlet geometric polynomial $\sum_{k=0}^n X^k$ is a Kahane polynomial
of degree $n$. -/
theorem isKahanePoly_sum_X_pow (n : ℕ) :
    IsKahanePoly n (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k) :=
  isUnimodularPoly_sum_X_pow n

/-- Negative witness: the monomial $X$ is not a Kahane polynomial of degree $1$ because its
constant term vanishes. -/
theorem not_isKahanePoly_one_X : ¬ IsKahanePoly 1 (X : ℂ[X]) :=
  not_isUnimodularPoly_one_X

end Unimodular

/-! ### Algebraic Euler Derivation API and Discrete Power-Sum Asymptotics -/

section EulerOperator

/-- The $k$-th coefficient of `Polynomial.eulerDerivation R p` is $k \cdot p_k$. -/
theorem coeff_eulerDerivation {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (eulerDerivation R p).coeff k = (k : R) * p.coeff k := by
  rcases k with _ | j
  · simp [eulerDerivation_apply]
  · rw [eulerDerivation_apply, coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

/-- The $k$-th coefficient of the $m$-th iterate of `Polynomial.eulerDerivation R` is
$k^m \cdot p_k$. -/
@[simp, grind =]
theorem coeff_iterate_eulerDerivation {R : Type*} [CommSemiring R] (m : ℕ) (p : R[X]) (k : ℕ) :
    ((eulerDerivation R : R[X] → R[X])^[m] p).coeff k = (k : R) ^ m * p.coeff k := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_eulerDerivation, ih, ← mul_assoc, ← pow_succ']

/-- Evaluating `Polynomial.eulerDerivation R p` at $z \in R$ gives $z \cdot p'(z)$. -/
theorem eval_eulerDerivation {R : Type*} [CommSemiring R] (p : R[X]) (z : R) :
    (eulerDerivation R p).eval z = z * p.derivative.eval z := by
  rw [eulerDerivation_apply, eval_mul, eval_X]

/-- Applying `Polynomial.eulerDerivation R` does not increase `natDegree`. -/
theorem natDegree_eulerDerivation_le {R : Type*} [CommSemiring R] (p : R[X]) :
    (eulerDerivation R p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_eulerDerivation, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-- Iterating `Polynomial.eulerDerivation R` does not increase `natDegree`. -/
theorem natDegree_iterate_eulerDerivation_le {R : Type*} [CommSemiring R] (m : ℕ) (p : R[X]) :
    ((eulerDerivation R : R[X] → R[X])^[m] p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_iterate_eulerDerivation, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-- If all coefficients of `p` strictly above `n` vanish, then the same holds for every iterate of
`Polynomial.eulerDerivation R`. -/
theorem coeff_iterate_eulerDerivation_eq_zero_of_gt {R : Type*} [CommSemiring R] {n : ℕ}
    {p : R[X]} (hdeg : ∀ k > n, p.coeff k = 0) (m : ℕ) {k : ℕ} (hk : k > n) :
    ((eulerDerivation R : R[X] → R[X])^[m] p).coeff k = 0 := by
  rw [coeff_iterate_eulerDerivation, hdeg k hk, mul_zero]

/-- Exact squared $\ell^2$ norm of the $m$-th iterated Euler derivation on $\mathbb{C}[X]$:
$\|D^m p\|_2^2 = \sum_{k \in \mathrm{supp}(p)} k^{2m} |p_k|^2$. -/
theorem sq_l2Norm_iterate_eulerDerivation (m : ℕ) (p : ℂ[X]) :
    ((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] p).l2Norm ^ 2 =
      ∑ k ∈ p.support, (k : ℝ) ^ (2 * m) * ‖p.coeff k‖ ^ 2 := by
  have hsub : ((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] p).support ⊆ p.support := fun k hk ↦ by
    rw [mem_support_iff, coeff_iterate_eulerDerivation] at hk
    exact mem_support_iff.mpr (right_ne_zero_of_mul hk)
  rw [sq_l2Norm_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_iterate_eulerDerivation, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul,
    mul_comm m 2]

/-- For any Kahane polynomial $p \in \mathcal{K}_n$ and $m \in \mathbb{N}$,
$\|D^m p\|_2^2 = \sum_{k=0}^n k^{2m}$. -/
theorem IsKahanePoly.sq_l2Norm_iterate_eulerDerivation {n : ℕ} {p : ℂ[X]} (hp : IsKahanePoly n p)
    (m : ℕ) :
    ((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] p).l2Norm ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ (2 * m) := by
  rw [Polynomial.sq_l2Norm_iterate_eulerDerivation, hp.support_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hp.1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), one_pow, mul_one]

end EulerOperator

end Polynomial

namespace Real

section DiscretePowerSum

private lemma mul_pow_le_succ_pow_sub (r k : ℕ) :
    ((r : ℝ) + 1) * (k : ℝ) ^ r ≤ ((k : ℝ) + 1) ^ (r + 1) - (k : ℝ) ^ (r + 1) := by
  have htel := geom_sum₂_mul ((k : ℝ) + 1) (k : ℝ) (r + 1)
  rw [add_sub_cancel_left, mul_one] at htel
  rw [← htel]
  calc
    ((r : ℝ) + 1) * (k : ℝ) ^ r
      = ∑ _j ∈ Finset.range (r + 1), (k : ℝ) ^ r := by simp
    _ ≤ ∑ j ∈ Finset.range (r + 1), ((k : ℝ) + 1) ^ j * (k : ℝ) ^ (r - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          (k : ℝ) ^ r = (k : ℝ) ^ j * (k : ℝ) ^ (r - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hjr]
          _ ≤ ((k : ℝ) + 1) ^ j * (k : ℝ) ^ (r - j) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) j)
              (pow_nonneg (Nat.cast_nonneg k) _)

private lemma succ_pow_sub_le_mul_succ_pow (r k : ℕ) :
    ((k : ℝ) + 1) ^ (r + 1) - (k : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) * ((k : ℝ) + 1) ^ r := by
  have htel := geom_sum₂_mul ((k : ℝ) + 1) (k : ℝ) (r + 1)
  rw [add_sub_cancel_left, mul_one] at htel
  rw [← htel]
  calc
    ∑ j ∈ Finset.range (r + 1), ((k : ℝ) + 1) ^ j * (k : ℝ) ^ (r - j)
      ≤ ∑ _j ∈ Finset.range (r + 1), ((k : ℝ) + 1) ^ r := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          ((k : ℝ) + 1) ^ j * (k : ℝ) ^ (r - j)
            ≤ ((k : ℝ) + 1) ^ j * ((k : ℝ) + 1) ^ (r - j) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) _)
                (pow_nonneg (by positivity) j)
          _ = ((k : ℝ) + 1) ^ r := by rw [← pow_add, Nat.add_sub_cancel' hjr]
    _ = ((r : ℝ) + 1) * ((k : ℝ) + 1) ^ r := by simp

private lemma pow_succ_eq_sum_range_sub (r n : ℕ) :
    (n : ℝ) ^ (r + 1) = ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ (r + 1) - (k : ℝ) ^ (r + 1)) := by
  have h := Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (r + 1)) n
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero r),
    sub_zero] using h.symm

private lemma pow_succ_le_mul_sum_range_succ_pow (r n : ℕ) :
    (n : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r := by
  calc
    (n : ℝ) ^ (r + 1)
      ≤ ∑ k ∈ Finset.range n, ((r : ℝ) + 1) * ((k : ℝ) + 1) ^ r := by
        rw [pow_succ_eq_sum_range_sub r n]
        exact Finset.sum_le_sum fun k _ ↦ succ_pow_sub_le_mul_succ_pow r k
    _ = ((r : ℝ) + 1) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ r := by
        rw [← Finset.mul_sum]; push_cast; rfl
    _ ≤ ((r : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r := by
        rw [Finset.sum_range_succ' (fun k : ℕ ↦ (k : ℝ) ^ r)]
        gcongr
        exact le_add_of_nonneg_right (by positivity)

private lemma mul_sum_range_pow_le_pow_succ (r n : ℕ) :
    ((r : ℝ) + 1) * ∑ k ∈ Finset.range n, (k : ℝ) ^ r ≤ (n : ℝ) ^ (r + 1) := by
  rw [pow_succ_eq_sum_range_sub r n, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_pow_le_succ_pow_sub r k

/-- Discrete Riemann-sum limit $\frac{1}{n^r(n+1)} \sum_{k=0}^n k^r \to \frac{1}{r+1}$ as
$n \to \infty$ for every $r \in \mathbb{N}$. -/
theorem tendsto_sum_range_pow_div (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r) / ((n : ℝ) ^ r * ((n : ℝ) + 1)))
      Filter.atTop (nhds (1 / ((r : ℝ) + 1))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrat_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv_tendsto
    refine hsub.congr fun n ↦ ?_
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * (1 / ((r : ℝ) + 1)))
      Filter.atTop (nhds (1 / ((r : ℝ) + 1))) := by
    simpa using hrat_tendsto.mul_const (1 / ((r : ℝ) + 1))
  have hupp : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * (1 / ((r : ℝ) + 1)) + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds (1 / ((r : ℝ) + 1))) := by
    simpa using hlow.add hinv_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := pow_succ_le_mul_sum_range_succ_pow r n
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hn1_pos hr_pos)
      (mul_pos hn_pow_pos hn1_pos)]
    calc
      (n : ℝ) * ((n : ℝ) ^ r * ((n : ℝ) + 1))
        = (n : ℝ) ^ (r + 1) * ((n : ℝ) + 1) := by rw [pow_succ']; ring
      _ ≤ (((r : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 hn1_pos.le
      _ = (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r) * (((n : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsum_le : ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r ≤
        (n : ℝ) ^ (r + 1) / ((r : ℝ) + 1) + (n : ℝ) ^ r := by
      rw [Finset.sum_range_succ]
      have hdiv : ∑ k ∈ Finset.range n, (k : ℝ) ^ r ≤ (n : ℝ) ^ (r + 1) / ((r : ℝ) + 1) :=
        (le_div_iff₀' hr_pos).mpr (mul_sum_range_pow_le_pow_succ r n)
      linarith
    calc
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r) / ((n : ℝ) ^ r * ((n : ℝ) + 1))
        ≤ ((n : ℝ) ^ (r + 1) / ((r : ℝ) + 1) + (n : ℝ) ^ r) /
            ((n : ℝ) ^ r * ((n : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hsum_le (mul_pos hn_pow_pos hn1_pos).le
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * (1 / ((r : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by
          rw [pow_succ']
          field_simp [hn_pow_pos.ne', hn1_pos.ne', hr_pos.ne']

end DiscretePowerSum

end Real

/-! ### Classification of Unimodular Entire Functions of Exponential Type -/

namespace Complex

section UnimodularEntire

private lemma mul_conj_reflect_eq_one {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ x : ℝ, ‖g x‖ = 1) (z : ℂ) :
    g z * starRingEnd ℂ (g (starRingEnd ℂ z)) = 1 := by
  have hrefl : Differentiable ℂ (fun w : ℂ ↦ starRingEnd ℂ (g (starRingEnd ℂ w))) := fun w ↦
    differentiableAt_conj_conj_iff.mpr (hg (starRingEnd ℂ w))
  have hprod : Differentiable ℂ (fun w : ℂ ↦ g w * starRingEnd ℂ (g (starRingEnd ℂ w))) :=
    hg.mul hrefl
  have heq : (fun w : ℂ ↦ g w * starRingEnd ℂ (g (starRingEnd ℂ w))) = fun _ ↦ (1 : ℂ) := by
    refine hprod.eq_of_ofReal_eq (differentiable_const 1) fun x ↦ ?_
    rw [conj_ofReal, mul_conj, normSq_eq_norm_sq, hreal x, one_pow, ofReal_one]
  exact congrFun heq z

private lemma norm_le_exp_norm_of_halfplane_bounds {g : ℂ → ℂ}
    (hupper : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 1)
    (hlower : ∀ z : ℂ, z.im ≤ 0 → ‖g z‖ ≤ Real.exp (-z.im)) (z : ℂ) :
    ‖g z‖ ≤ Real.exp ‖z‖ := by
  rcases le_total 0 z.im with hz | hz
  · exact (hupper z hz).trans (Real.one_le_exp (norm_nonneg z))
  · refine (hlower z hz).trans (Real.exp_le_exp.mpr ?_)
    calc
      -z.im ≤ |z.im| := neg_le_abs z.im
      _ ≤ ‖z‖ := abs_im_le_norm z

private lemma exists_entire_log_of_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g 0 = 1)
    (hne : ∀ z : ℂ, g z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 = 0 ∧ ∀ z : ℂ, g z = exp (h z) := by
  have hquot : Differentiable ℂ (fun z : ℂ ↦ deriv g z / g z) :=
    (hg.deriv).div hg hne
  obtain ⟨h, hh0, hh_deriv⟩ := hquot.isExactOn_univ.with_val_at 0 0
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh_deriv z (Set.mem_univ z)).differentiableAt
  refine ⟨h, hh_diff, hh0, fun z ↦ ?_⟩
  let Φ : ℂ → ℂ := fun w ↦ g w * exp (-h w)
  have hΦ_deriv : ∀ w : ℂ, HasDerivAt Φ 0 w := fun w ↦ by
    have hhw : HasDerivAt h (deriv g w / g w) w := hh_deriv w (Set.mem_univ w)
    have hexp : HasDerivAt (fun ζ ↦ exp (-h ζ)) (exp (-h w) * -(deriv g w / g w)) w :=
      hhw.neg.cexp
    have hmul := (hg w).hasDerivAt.mul hexp
    convert hmul using 1
    field_simp [hne w]
    ring
  have hΦ_diff : Differentiable ℂ Φ := fun w ↦ (hΦ_deriv w).differentiableAt
  have hΦ_const : Φ z = Φ 0 :=
    is_const_of_deriv_eq_zero hΦ_diff (fun w ↦ (hΦ_deriv w).deriv) z 0
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hg0, hh0]
  rw [hΦ0] at hΦ_const
  calc
    g z = g z * exp (-h z) * exp (h z) := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
      mul_one]
    _ = exp (h z) := by change Φ z * exp (h z) = exp (h z); rw [hΦ_const, one_mul]

private lemma norm_le_four_mul_norm_of_re_le_norm {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hre : ∀ w : ℂ, (h w).re ≤ ‖w‖) (z : ℂ) :
    ‖h z‖ ≤ 4 * ‖z‖ := by
  by_cases hz0 : z = 0; · simp [hz0, hh0]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let R : ℝ := 2 * ‖z‖
  have hR_pos : 0 < R := by positivity
  have hz_mem : z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  have hmaps : Set.MapsTo h (Metric.ball 0 R) {w : ℂ | w.re ≤ R} := fun w hw ↦ by
    rw [Set.mem_ofPred_eq]; rw [Metric.mem_ball, dist_zero_right] at hw; exact (hre w).trans hw.le
  refine (borelCaratheodory_zero hR_pos hh.differentiableOn hmaps hR_pos hz_mem hh0).trans_eq ?_
  dsimp only [R]
  rw [show 2 * ‖z‖ - ‖z‖ = ‖z‖ by ring]
  field_simp [hz_pos.ne']; ring

private lemma norm_deriv_le_four_of_linear_growth {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hlin : ∀ w : ℂ, ‖h w‖ ≤ 4 * ‖w‖) (z₀ : ℂ) :
    ‖deriv h z₀‖ ≤ 4 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ρ : ℝ := 4 * ‖z₀‖ / ε + 1
  have hρ_pos : 0 < ρ := by positivity
  have hcauchy : ‖deriv h z₀‖ ≤ (4 * (‖z₀‖ + ρ)) / ρ := by
    refine TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le
      hh.differentiableOn hρ_pos (Set.subset_univ _) fun w hw ↦ ?_
    have hw_norm : ‖w‖ ≤ ‖z₀‖ + ρ := by
      have hdist : ‖w - z₀‖ ≤ ρ := by simpa [dist_eq_norm] using hw
      have htri := norm_add_le z₀ (w - z₀)
      rw [add_sub_cancel] at htri
      linarith
    exact (hlin w).trans (by linarith)
  have hbound : (4 * (‖z₀‖ + ρ)) / ρ ≤ 4 + ε := by
    rw [div_le_iff₀ hρ_pos]
    have h1 : ε * ρ = 4 * ‖z₀‖ + ε := by dsimp only [ρ]; field_simp [hε.ne']
    nlinarith [norm_nonneg z₀]
  exact hcauchy.trans hbound

/-- **Classification of unimodular entire functions of exponential type**: every entire function
$g \colon \mathbb{C} \to \mathbb{C}$ satisfying $g(0) = 1$, $\|g(x)\| = 1$ on $\mathbb{R}$,
$\|g(z)\| \le 1$ for $\mathrm{Im}\,z \ge 0$, and $\|g(z)\| \le \exp(-\mathrm{Im}\,z)$ for
$\mathrm{Im}\,z \le 0$ has the form $g(z) = \exp(i c z)$ for some $c \in [0, 1]$. -/
theorem eq_exp_I_mul_of_unimodular_real_of_exp_type {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 1)
    (hreal : ∀ x : ℝ, ‖g x‖ = 1)
    (hupper : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 1)
    (hlower : ∀ z : ℂ, z.im ≤ 0 → ‖g z‖ ≤ Real.exp (-z.im)) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, g z = exp (I * (c : ℂ) * z) := by
  have hne : ∀ z : ℂ, g z ≠ 0 := fun z hz0 ↦ by
    have h1 := mul_conj_reflect_eq_one hg hreal z; rw [hz0, zero_mul] at h1; exact zero_ne_one h1
  obtain ⟨h, hh, hh0, hg_exp⟩ := exists_entire_log_of_ne_zero hg hg0 hne
  have hre : ∀ w : ℂ, (h w).re ≤ ‖w‖ := fun w ↦ by
    have hnorm := norm_le_exp_norm_of_halfplane_bounds hupper hlower w
    rw [hg_exp w, norm_exp] at hnorm; exact Real.exp_le_exp.mp hnorm
  have hlin : ∀ w : ℂ, ‖h w‖ ≤ 4 * ‖w‖ := norm_le_four_mul_norm_of_re_le_norm hh hh0 hre
  have hderiv_bdd : Bornology.IsBounded (Set.range (deriv h)) :=
    isBounded_iff_forall_norm_le.mpr ⟨4, fun _ ⟨z, hz⟩ ↦
      hz ▸ norm_deriv_le_four_of_linear_growth hh hlin z⟩
  let α : ℂ := deriv h 0
  have hderiv_const : ∀ z : ℂ, deriv h z = α := fun z ↦
    hh.deriv.apply_eq_apply_of_bounded hderiv_bdd z 0
  have hh_eq : ∀ z : ℂ, h z = α * z := fun z ↦ by
    have hlin_d : Differentiable ℂ (fun ζ : ℂ ↦ α * ζ) := differentiable_id.const_mul α
    have hψ_eq := is_const_of_deriv_eq_zero (hh.sub hlin_d) (fun w ↦ by
      rw [deriv_sub (hh w) (hlin_d w), hderiv_const w,
        show (fun ζ : ℂ ↦ α * ζ) = fun ζ ↦ α * id ζ from rfl,
        deriv_const_mul α differentiableAt_id, deriv_id, mul_one, sub_self]) z 0
    exact sub_eq_zero.mp (hψ_eq.trans (by simp [hh0]))
  have hα_re : α.re = 0 := by
    have h1 := hreal 1; rw [ofReal_one, hg_exp 1, hh_eq 1, mul_one, norm_exp] at h1
    exact Real.exp_injective (h1.trans Real.exp_zero.symm)
  let c : ℝ := α.im
  have hα_eq : α = I * (c : ℂ) := ext (by simp [hα_re]) (by simp [c])
  have hg_form : ∀ z : ℂ, g z = exp (I * (c : ℂ) * z) := fun z ↦ by rw [hg_exp z, hh_eq z, hα_eq]
  have hc_nonneg : 0 ≤ c := by
    have hi := hupper I (by simp)
    rw [hg_form I, show I * (c : ℂ) * I = -(c : ℂ) by rw [mul_right_comm, I_mul_I]; ring,
      norm_exp, neg_re, ofReal_re] at hi
    linarith [Real.exp_le_exp.mp (hi.trans_eq Real.exp_zero.symm)]
  have hc_le_one : c ≤ 1 := by
    have hni := hlower (-I) (by simp)
    rw [hg_form (-I), show I * (c : ℂ) * (-I) = (c : ℂ) by
      rw [mul_neg, mul_right_comm, I_mul_I]; ring, norm_exp, ofReal_re] at hni
    simp only [neg_im, I_im, neg_neg] at hni; exact Real.exp_le_exp.mp hni
  exact ⟨c, ⟨hc_nonneg, hc_le_one⟩, hg_form⟩

/-- **Unique frequency form** of `Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type`: the
frequency $c \in [0, 1]$ such that $g(z) = \exp(i c z)$ for all $z \in \mathbb{C}$ is unique. -/
theorem existsUnique_eq_exp_I_mul_of_unimodular_real_of_exp_type {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 1)
    (hreal : ∀ x : ℝ, ‖g x‖ = 1)
    (hupper : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 1)
    (hlower : ∀ z : ℂ, z.im ≤ 0 → ‖g z‖ ≤ Real.exp (-z.im)) :
    ∃! c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ z : ℂ, g z = exp (I * (c : ℂ) * z) := by
  obtain ⟨c, hc, hg_eq⟩ :=
    eq_exp_I_mul_of_unimodular_real_of_exp_type hg hg0 hreal hupper hlower
  refine ⟨c, ⟨hc, hg_eq⟩, fun c' ⟨_, hg_eq'⟩ ↦ ?_⟩
  have heq : ‖exp (I * (c' : ℂ) * (-I))‖ = ‖exp (I * (c : ℂ) * (-I))‖ := by
    rw [← hg_eq' (-I), ← hg_eq (-I)]
  have hsimp : ∀ r : ℝ, I * (r : ℂ) * (-I) = (r : ℂ) := fun r ↦ by
    rw [mul_neg, mul_right_comm, I_mul_I]; ring
  rw [hsimp c', hsimp c, norm_exp, norm_exp, ofReal_re, ofReal_re] at heq
  exact Real.exp_injective heq

/-- Converse and joint non-vacuity witness for
`Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type`: for every $c \in [0, 1]$, the function
$z \mapsto \exp(i c z)$ is entire, maps $0 \mapsto 1$, has unit norm on $\mathbb{R}$, is bounded by
$1$ on $\{\mathrm{Im}\,z \ge 0\}$, and is bounded by $\exp(-\mathrm{Im}\,z)$ on
$\{\mathrm{Im}\,z \le 0\}$. -/
theorem unimodular_real_exp_type_of_mem_Icc {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    let g : ℂ → ℂ := fun z ↦ exp (I * (c : ℂ) * z)
    Differentiable ℂ g ∧ g 0 = 1 ∧ (∀ x : ℝ, ‖g x‖ = 1) ∧
      (∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 1) ∧
      (∀ z : ℂ, z.im ≤ 0 → ‖g z‖ ≤ Real.exp (-z.im)) := by
  intro g
  have hre : ∀ z : ℂ, (I * (c : ℂ) * z).re = -c * z.im := fun z ↦ by simp [mul_assoc]
  refine ⟨by fun_prop, by simp [g], fun x ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_exp, hre x]; simp
  · rw [norm_exp, hre z, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [hc.1])
  · rw [norm_exp, hre z]
    exact Real.exp_le_exp.mpr (by nlinarith [hc.2])

/-- Sharpness of the upper half-plane bound in
`Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type`: $g(z) = \exp(-i z)$ is entire with
$g(0) = 1$, $\|g(x)\| = 1$ on $\mathbb{R}$, and $\|g(z)\| \le \exp(-\mathrm{Im}\,z)$ on
$\{\mathrm{Im}\,z \le 0\}$, yet does not equal $\exp(i c z)$ for any $c \in [0, 1]$. -/
theorem not_exists_mem_Icc_exp_neg_I_mul :
    let g : ℂ → ℂ := fun z ↦ exp (-I * z)
    Differentiable ℂ g ∧ g 0 = 1 ∧ (∀ x : ℝ, ‖g x‖ = 1) ∧
      (∀ z : ℂ, z.im ≤ 0 → ‖g z‖ ≤ Real.exp (-z.im)) ∧
      ¬ ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, g z = exp (I * (c : ℂ) * z) := by
  intro g
  refine ⟨by fun_prop, by simp [g], fun x ↦ by simp [g, norm_exp], fun z hz ↦ ?_, ?_⟩
  · simp only [g, norm_exp, neg_mul, neg_re, I_mul_re, neg_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rintro ⟨c, hc, hge⟩
    have hval := congrArg norm (hge I)
    have h1 : (-I * I : ℂ) = 1 := by rw [neg_mul, I_mul_I, neg_neg]
    have h2 : I * (c : ℂ) * I = -(c : ℂ) := by rw [mul_right_comm, I_mul_I]; ring
    rw [show g I = exp (-I * I) from rfl, h1, h2, norm_exp, norm_exp, one_re, neg_re,
      ofReal_re] at hval
    have heq := Real.exp_injective hval; linarith [hc.1]

/-- Sharpness of the lower half-plane bound in
`Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type`: $g(z) = \exp(2 i z)$ is entire with
$g(0) = 1$, $\|g(x)\| = 1$ on $\mathbb{R}$, and $\|g(z)\| \le 1$ on $\{\mathrm{Im}\,z \ge 0\}$, yet
does not equal $\exp(i c z)$ for any $c \in [0, 1]$. -/
theorem not_exists_mem_Icc_exp_two_mul_I_mul :
    let g : ℂ → ℂ := fun z ↦ exp (2 * I * z)
    Differentiable ℂ g ∧ g 0 = 1 ∧ (∀ x : ℝ, ‖g x‖ = 1) ∧
      (∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 1) ∧
      ¬ ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, g z = exp (I * (c : ℂ) * z) := by
  intro g
  have hre : ∀ z : ℂ, (2 * I * z).re = -2 * z.im := fun z ↦ by
    simp only [mul_re, mul_im, I_re, I_im, re_ofNat, im_ofNat]; ring
  refine ⟨by fun_prop, by simp [g], fun x ↦ by rw [norm_exp, hre x]; simp, fun z hz ↦ ?_, ?_⟩
  · rw [norm_exp, hre z, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  · rintro ⟨c, hc, hge⟩
    have hval := congrArg norm (hge (-I))
    have h1 : (2 * I * (-I)).re = 2 := by simp [hre]
    have h2 : (I * (c : ℂ) * (-I)).re = c := by rw [mul_neg, mul_right_comm, I_mul_I]; simp
    rw [show g (-I) = exp (2 * I * (-I)) from rfl, norm_exp, norm_exp, h1, h2] at hval
    linarith [Real.exp_injective hval, hc.2]

end UnimodularEntire

end Complex
