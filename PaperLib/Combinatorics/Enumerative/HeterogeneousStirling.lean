module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.PowerSeries.Binomial

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Degenerate Rising Factorials, Heterogeneous Stirling Numbers, and Heterogeneous Bell Polynomials

Algebraic, formal power-series, and real-analytic infrastructure for degenerate rising factorials
$\langle x \rangle_{n, \lambda}$ and Pochhammer polynomials $\langle X \rangle_{n, \lambda}$,
unsigned degenerate Stirling numbers of the first kind $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda$,
heterogeneous Stirling numbers of the second kind $H_\lambda(n, k)$, and heterogeneous Bell
polynomials $H_{n, \lambda}(X)$ and numbers $H_{n, \lambda}$.

## Main declarations

- `Combinatorics.degenerateAscFactorial`,
  `Combinatorics.degenerateAscFactorial_eq_degenerateDescFactorial_neg`,
  `Combinatorics.degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial`,
  `Combinatorics.pow_mul_degenerateAscFactorial`, `RingHom.map_degenerateAscFactorial`,
  `Combinatorics.degenerateAscFactorial_add`, `Combinatorics.mul_degenerateAscFactorial_add_lam`,
  `Combinatorics.degenerateAscPochhammer`, `Combinatorics.eval_degenerateAscPochhammer`,
  `Combinatorics.map_degenerateAscPochhammer`,
  `Combinatorics.degenerateAscFactorial_eq_sum_stirlingFirst`: degenerate rising factorials and
  Pochhammer polynomials, falling bridges, Chu--Vandermonde addition, step absorption, and
  monomial expansion.
- `Combinatorics.degUnsignedStirlingFirst`, `Combinatorics.degUnsignedStirlingFirst_eq_zero_of_lt`,
  `Combinatorics.degUnsignedStirlingFirst_self`, `Combinatorics.degUnsignedStirlingFirst_zero_left`,
  `Combinatorics.degUnsignedStirlingFirst_one_left`, `RingHom.map_degUnsignedStirlingFirst`,
  `Combinatorics.ascPochhammer_eval_eq_sum_degUnsignedStirlingFirst`, `PowerSeries.negDegLogSub`,
  `PowerSeries.C_mul_negDegLogSub`, `PowerSeries.factorial_mul_coeff_negDegLogSub_pow`: unsigned
  degenerate Stirling numbers of the first kind, basis transition, and formal EGF.
- `Combinatorics.hetStirlingSecond`, `Combinatorics.hetStirlingSecond_eq_zero_of_lt`,
  `Combinatorics.hetStirlingSecond_self`, `Combinatorics.hetStirlingSecond_zero_left`,
  `Combinatorics.hetStirlingSecond_one_left`, `RingHom.map_hetStirlingSecond`,
  `Combinatorics.degenerateAscFactorial_eq_sum_hetStirlingSecond_descPochhammer`,
  `Combinatorics.hetStirlingSecond_eq_sum_stirlingFirst_stirlingSecond`,
  `Combinatorics.lahNumber_eq_sum_hetStirlingSecond_degUnsignedStirlingFirst`,
  `Combinatorics.factorial_mul_hetStirlingSecond_eq_alternating_sum`,
  `Combinatorics.hetStirlingSecond_eq_inv_factorial_mul_alternating_sum`,
  `Combinatorics.sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond`,
  `PowerSeries.coeff_rescale_neg_one_degExp_neg`,
  `PowerSeries.factorial_mul_coeff_degExp_sub_one_pow`, `Real.tendsto_hetStirlingSecond_zero`,
  `Real.tendsto_hetStirlingSecond_one`: heterogeneous Stirling numbers of the second kind, basis
  expansion, matrix factorizations, alternating and power sums, formal EGF, and real limits.
- `Combinatorics.hetBellPoly`, `Combinatorics.hetBellNumber`, `Combinatorics.eval_hetBellPoly`,
  `Combinatorics.eval_one_hetBellPoly_eq_hetBellNumber`, `Combinatorics.coeff_hetBellPoly`,
  `Combinatorics.map_hetBellPoly`,
  `PowerSeries.factorial_mul_coeff_subst_exp_degExp_sub_one`, `Real.hasSum_hetBellPoly_dobinski`,
  `Real.eval_hetBellPoly_eq_exp_neg_mul_tsum`, `Real.tendsto_eval_hetBellPoly_zero`,
  `Real.tendsto_eval_hetBellPoly_one`, `Combinatorics.exists_heterogeneousStirling_witness`:
  heterogeneous Bell polynomials and numbers, formal EGF, real Dobiński-type series, limits, and
  concrete witnesses.

## References

* Taekyun Kim, Dae San Kim, *Probabilistic heterogeneous Stirling numbers and Bell polynomials*,
  arXiv:2601.09964 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Topology PowerSeries

private lemma sum_range_shift_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M)
    (h0 : g 0 = 0) (htop : g (n + 1) = 0) :
    ∑ l ∈ Finset.range (n + 1), g l = ∑ l ∈ Finset.range (n + 1), g (l + 1) := by
  rw [← add_zero (∑ l ∈ Finset.range (n + 1), g l), ← htop, ← Finset.sum_range_succ _ (n + 1),
    Finset.sum_range_succ', h0, add_zero]

/-! ### Degenerate rising factorials and Pochhammer polynomials -/

namespace Combinatorics

section DegenerateAscFactorial
variable {A : Type*} [CommRing A]

/-- The degenerate rising factorial $\langle x \rangle_{n, \lambda} =
\prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $A$. -/
def degenerateAscFactorial (lam x : A) (n : ℕ) : A := ∏ k ∈ Finset.range n, (x + (k : A) * lam)

/-- Unfolding identity for `degenerateAscFactorial`. -/
theorem degenerateAscFactorial_def (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : A) * lam) := rfl

@[simp, grind =] theorem degenerateAscFactorial_zero (lam x : A) :
    degenerateAscFactorial lam x 0 = 1 := by simp [degenerateAscFactorial_def]

/-- Successor recurrence $\langle x \rangle_{n + 1, \lambda} =
\langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem degenerateAscFactorial_succ (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x (n + 1) =
      degenerateAscFactorial lam x n * (x + (n : A) * lam) := by
  simp [degenerateAscFactorial_def, Finset.prod_range_succ]

@[simp, grind =] theorem degenerateAscFactorial_one (lam x : A) :
    degenerateAscFactorial lam x 1 = x := by simp [degenerateAscFactorial_succ]

/-- Degree-2 evaluation $\langle x \rangle_{2, \lambda} = x(x + \lambda)$. -/
theorem degenerateAscFactorial_two (lam x : A) :
    degenerateAscFactorial lam x 2 = x * (x + lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateAscFactorial_succ]; simp

@[simp, grind =] theorem degenerateAscFactorial_zero_arg_succ (lam : A) (n : ℕ) :
    degenerateAscFactorial lam 0 (n + 1) = 0 := by
  rw [degenerateAscFactorial_def, Finset.prod_range_succ']; simp

@[simp, grind =] theorem degenerateAscFactorial_zero_left (x : A) (n : ℕ) :
    degenerateAscFactorial (0 : A) x n = x ^ n := by simp [degenerateAscFactorial_def]

@[simp, grind =] theorem degenerateAscFactorial_one_left (x : A) (n : ℕ) :
    degenerateAscFactorial (1 : A) x n = (ascPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscFactorial_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]

/-- Sign-parameter bridge $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$. -/
theorem degenerateAscFactorial_eq_degenerateDescFactorial_neg (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degenerateAscFactorial_succ, degenerateDescFactorial_succ, ih]; ring

/-- Argument-reflection bridge $\langle x \rangle_{n, \lambda} = (-1)^n (-x)_{n, \lambda}$. -/
theorem degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n = (-1 : A) ^ n * degenerateDescFactorial lam (-x) n := by
  rw [pow_mul_degenerateDescFactorial, neg_one_mul, neg_one_mul, neg_neg,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg]

/-- Homogeneity scaling $c^n \langle x \rangle_{n, \lambda} = \langle cx \rangle_{n, c\lambda}$. -/
theorem pow_mul_degenerateAscFactorial (c lam x : A) (n : ℕ) :
    c ^ n * degenerateAscFactorial lam x n = degenerateAscFactorial (c * lam) (c * x) n := by
  rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg, pow_mul_degenerateDescFactorial, mul_neg]

/-- Ring homomorphisms preserve degenerate rising factorials. -/
theorem _root_.RingHom.map_degenerateAscFactorial {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degenerateAscFactorial lam x n) = degenerateAscFactorial (f lam) (f x) n := by
  simp [degenerateAscFactorial_def, map_prod]

/-- Chu--Vandermonde binomial addition identity $\langle x + y \rangle_{n, \lambda} =
\sum_{k=0}^{n} \binom{n}{k} \langle x \rangle_{k, \lambda} \langle y \rangle_{n - k, \lambda}$. -/
theorem degenerateAscFactorial_add (lam x y : A) (n : ℕ) :
    degenerateAscFactorial lam (x + y) n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : A) * degenerateAscFactorial lam x k * degenerateAscFactorial lam y (n - k) := by
  simp_rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateDescFactorial_add (-lam) x y n

/-- Step-absorption identity $x\, \langle x + \lambda \rangle_{n, \lambda} =
\langle x \rangle_{n + 1, \lambda}$. -/
theorem mul_degenerateAscFactorial_add_lam (lam x : A) (n : ℕ) :
    x * degenerateAscFactorial lam (x + lam) n = degenerateAscFactorial lam x (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscFactorial_succ lam (x + lam) n, ← mul_assoc, ih,
      degenerateAscFactorial_succ lam x (n + 1)]; push_cast; ring
end DegenerateAscFactorial

section DegenerateAscPochhammer
variable (A : Type*) [CommRing A]

/-- The degenerate rising Pochhammer polynomial $\langle X \rangle_{n, \lambda} =
\prod_{k=0}^{n-1} (X + k\lambda) \in A[X]$. -/
noncomputable def degenerateAscPochhammer (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.range n, (X + C ((k : A) * lam))

/-- Unfolding identity for `degenerateAscPochhammer`. -/
theorem degenerateAscPochhammer_def (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n = ∏ k ∈ Finset.range n, (X + C ((k : A) * lam)) := rfl

@[simp, grind =] theorem degenerateAscPochhammer_zero_left (n : ℕ) :
    degenerateAscPochhammer A 0 n = X ^ n := by simp [degenerateAscPochhammer_def]

@[simp, grind =] theorem degenerateAscPochhammer_one_left (n : ℕ) :
    degenerateAscPochhammer A 1 n = ascPochhammer A n := by
  induction n with
  | zero => simp [degenerateAscPochhammer_def]
  | succ n ih =>
    rw [degenerateAscPochhammer_def, Finset.prod_range_succ, ← degenerateAscPochhammer_def, ih,
      ascPochhammer_succ_right, mul_one, map_natCast]

variable {A}

@[simp, grind =] theorem degenerateAscPochhammer_zero (lam : A) :
    degenerateAscPochhammer A lam 0 = 1 := by simp [degenerateAscPochhammer_def]

/-- Successor recurrence $\langle X \rangle_{n + 1, \lambda} =
\langle X \rangle_{n, \lambda} (X + n\lambda)$ in $A[X]$. -/
theorem degenerateAscPochhammer_succ (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam (n + 1) =
      degenerateAscPochhammer A lam n * (X + C ((n : A) * lam)) := by
  simp [degenerateAscPochhammer_def, Finset.prod_range_succ]

@[simp, grind =] theorem degenerateAscPochhammer_one (lam : A) :
    degenerateAscPochhammer A lam 1 = X := by simp [degenerateAscPochhammer_succ]

/-- Degree-2 evaluation $\langle X \rangle_{2, \lambda} = X (X + \lambda)$ in $A[X]$. -/
theorem degenerateAscPochhammer_two (lam : A) :
    degenerateAscPochhammer A lam 2 = X * (X + C lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateAscPochhammer_succ]; simp

/-- Sign-parameter bridge $\langle X \rangle_{n, \lambda} = (X)_{n, -\lambda}$ in $A[X]$. -/
theorem degenerateAscPochhammer_eq_degenerateDescPochhammer_neg (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n = degenerateDescPochhammer A (-lam) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscPochhammer_succ, degenerateDescPochhammer_succ, ih, mul_neg, map_neg,
      sub_neg_eq_add]

@[simp, grind =] theorem eval_degenerateAscPochhammer (lam x : A) (n : ℕ) :
    (degenerateAscPochhammer A lam n).eval x = degenerateAscFactorial lam x n := by
  simp [degenerateAscPochhammer_def, degenerateAscFactorial_def, Polynomial.eval_prod]

@[simp] theorem aeval_degenerateAscPochhammer {B : Type*} [CommRing B] [Algebra A B]
    (lam : A) (x : B) (n : ℕ) :
    aeval x (degenerateAscPochhammer A lam n) =
      degenerateAscFactorial (algebraMap A B lam) x n := by
  simp [degenerateAscPochhammer_def, degenerateAscFactorial_def, map_prod]

@[simp] theorem map_degenerateAscPochhammer {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n : ℕ) :
    (degenerateAscPochhammer A lam n).map f = degenerateAscPochhammer B (f lam) n := by
  simp [degenerateAscPochhammer_def, Polynomial.map_prod]

/-- Every degenerate rising Pochhammer polynomial $\langle X \rangle_{n, \lambda}$ is monic. -/
theorem monic_degenerateAscPochhammer (lam : A) (n : ℕ) :
    (degenerateAscPochhammer A lam n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

@[simp] theorem natDegree_degenerateAscPochhammer [Nontrivial A] (lam : A) (n : ℕ) :
    (degenerateAscPochhammer A lam n).natDegree = n := by
  rw [degenerateAscPochhammer_eq_degenerateDescPochhammer_neg, natDegree_degenerateDescPochhammer]

/-- Monomial expansion $\langle X \rangle_{n, \lambda} = \sum_{l=0}^{n}
\genfrac{[}{]}{0pt}{}{n}{l} \lambda^{n - l} X^l$ in $A[X]$. -/
theorem degenerateAscPochhammer_eq_sum_stirlingFirst (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n = ∑ l ∈ Finset.range (n + 1),
      C ((Nat.stirlingFirst n l : A) * lam ^ (n - l)) * (X : A[X]) ^ l := by
  rw [degenerateAscPochhammer_eq_degenerateDescPochhammer_neg,
    degenerateDescPochhammer_eq_sum_degenerateStirlingFirst]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 2
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, neg_eq_neg_one_mul lam, mul_pow]
  calc ((-1 : A) ^ (n - l) * (Nat.stirlingFirst n l : A)) * ((-1 : A) ^ (n - l) * lam ^ (n - l))
      = ((-1 : A) * (-1 : A)) ^ (n - l) * ((Nat.stirlingFirst n l : A) * lam ^ (n - l)) := by
        rw [mul_pow]; ring
    _ = (Nat.stirlingFirst n l : A) * lam ^ (n - l) := by simp

@[simp, grind =] theorem coeff_degenerateAscPochhammer (lam : A) (n k : ℕ) :
    (degenerateAscPochhammer A lam n).coeff k = (Nat.stirlingFirst n k : A) * lam ^ (n - k) := by
  rw [degenerateAscPochhammer_eq_sum_stirlingFirst, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : n < k)]

/-- Monomial expansion $\langle x \rangle_{n, \lambda} = \sum_{l=0}^{n}
\genfrac{[}{]}{0pt}{}{n}{l} \lambda^{n - l} x^l$ over any commutative ring $A$. -/
theorem degenerateAscFactorial_eq_sum_stirlingFirst (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n =
      ∑ l ∈ Finset.range (n + 1), (Nat.stirlingFirst n l : A) * lam ^ (n - l) * x ^ l := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (degenerateAscPochhammer_eq_sum_stirlingFirst lam n)
end DegenerateAscPochhammer

/-! ### Unsigned degenerate Stirling numbers of the first kind -/

section DegUnsignedStirlingFirst
variable {A : Type*} [CommRing A]

/-- The unsigned degenerate Stirling number of the first kind
$\genfrac{[}{]}{0pt}{}{n}{k}_\lambda \in A$, defined recursively by
$\genfrac{[}{]}{0pt}{}{0}{0}_\lambda = 1$,
$\genfrac{[}{]}{0pt}{}{0}{k + 1}_\lambda = \genfrac{[}{]}{0pt}{}{n + 1}{0}_\lambda = 0$, and
$\genfrac{[}{]}{0pt}{}{n + 1}{k + 1}_\lambda = \genfrac{[}{]}{0pt}{}{n}{k}_\lambda +
(n - (k + 1)\lambda)\genfrac{[}{]}{0pt}{}{n}{k + 1}_\lambda$. -/
def degUnsignedStirlingFirst (lam : A) : ℕ → ℕ → A
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => degUnsignedStirlingFirst lam n k +
      ((n : A) - ((k + 1 : ℕ) : A) * lam) * degUnsignedStirlingFirst lam n (k + 1)

/-- Pattern-matching characterization of `degUnsignedStirlingFirst`. -/
theorem degUnsignedStirlingFirst_def (lam : A) (n k : ℕ) :
    degUnsignedStirlingFirst lam n k = match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 => degUnsignedStirlingFirst lam n k +
          ((n : A) - ((k + 1 : ℕ) : A) * lam) * degUnsignedStirlingFirst lam n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $\genfrac{[}{]}{0pt}{}{0}{0}_\lambda = 1$. -/
theorem degUnsignedStirlingFirst_zero_zero (lam : A) : degUnsignedStirlingFirst lam 0 0 = 1 := rfl

@[simp, grind =] theorem degUnsignedStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    degUnsignedStirlingFirst lam 0 (k + 1) = 0 := rfl

@[simp, grind =] theorem degUnsignedStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    degUnsignedStirlingFirst lam (n + 1) 0 = 0 := rfl

/-- Triangular recurrence $\genfrac{[}{]}{0pt}{}{n + 1}{k + 1}_\lambda =
\genfrac{[}{]}{0pt}{}{n}{k}_\lambda + (n - (k + 1)\lambda)
\genfrac{[}{]}{0pt}{}{n}{k + 1}_\lambda$. -/
theorem degUnsignedStirlingFirst_succ_succ (lam : A) (n k : ℕ) :
    degUnsignedStirlingFirst lam (n + 1) (k + 1) = degUnsignedStirlingFirst lam n k +
      ((n : A) - ((k + 1 : ℕ) : A) * lam) * degUnsignedStirlingFirst lam n (k + 1) := rfl

/-- Unsigned degenerate Stirling numbers of the first kind vanish above the diagonal ($n < k$). -/
theorem degUnsignedStirlingFirst_eq_zero_of_lt {lam : A} {n k : ℕ} (h : n < k) :
    degUnsignedStirlingFirst lam n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [degUnsignedStirlingFirst_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h)]; simp

@[simp, grind =] theorem degUnsignedStirlingFirst_self (lam : A) (n : ℕ) :
    degUnsignedStirlingFirst lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degUnsignedStirlingFirst_succ_succ, ih,
      degUnsignedStirlingFirst_eq_zero_of_lt n.lt_succ_self, mul_zero, add_zero]

@[simp, grind =] theorem degUnsignedStirlingFirst_zero_left (n k : ℕ) :
    degUnsignedStirlingFirst (0 : A) n k = (Nat.stirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degUnsignedStirlingFirst_succ_succ, ih, ih, mul_zero, sub_zero,
        Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_comm]

/-- Specialization $\genfrac{[}{]}{0pt}{}{n}{k}_1 = \delta_{n, k}$ at $\lambda = 1$. -/
@[simp, grind =] theorem degUnsignedStirlingFirst_one_left (n k : ℕ) :
    degUnsignedStirlingFirst (1 : A) n k = if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degUnsignedStirlingFirst_succ_succ, ih, ih, mul_one]
      rcases eq_or_ne n k with rfl | hnk
      · simp
      · rcases eq_or_ne n (k + 1) with rfl | hnk1
        · simp
        · simp [hnk, hnk1]

/-- Ring homomorphisms preserve `degUnsignedStirlingFirst`. -/
theorem _root_.RingHom.map_degUnsignedStirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degUnsignedStirlingFirst lam n k) = degUnsignedStirlingFirst (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degUnsignedStirlingFirst_succ_succ, degUnsignedStirlingFirst_succ_succ]; simp [ih]

/-- Polynomial basis transition $X^{\overline{n}} = \sum_{l=0}^{n}
\genfrac{[}{]}{0pt}{}{n}{l}_\lambda \langle X \rangle_{l, \lambda}$ in $A[X]$. -/
theorem ascPochhammer_eq_sum_degUnsignedStirlingFirst (lam : A) (n : ℕ) :
    ascPochhammer A n = ∑ l ∈ Finset.range (n + 1),
      C (degUnsignedStirlingFirst lam n l) * degenerateAscPochhammer A lam l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (l : ℕ) : degenerateAscPochhammer A lam l * (X + (n : A[X])) =
        degenerateAscPochhammer A lam (l + 1) +
          C ((n : A) - (l : A) * lam) * degenerateAscPochhammer A lam l := by
      rw [degenerateAscPochhammer_succ, ← C_eq_natCast, map_sub]; ring
    have hshift : ∑ l ∈ Finset.range (n + 1),
          C (degUnsignedStirlingFirst lam n l * ((n : A) - (l : A) * lam)) *
            degenerateAscPochhammer A lam l = ∑ l ∈ Finset.range (n + 1),
          C (((n : A) - ((l + 1 : ℕ) : A) * lam) * degUnsignedStirlingFirst lam n (l + 1)) *
            degenerateAscPochhammer A lam (l + 1) := by
      rw [sum_range_shift_zero n _ (by cases n <;> simp)
        (by simp [degUnsignedStirlingFirst_eq_zero_of_lt n.lt_succ_self])]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (degUnsignedStirlingFirst lam n (l + 1))]
    rw [ascPochhammer_succ_right, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← C_mul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [degUnsignedStirlingFirst_succ_zero, map_zero, zero_mul, add_zero,
      degUnsignedStirlingFirst_succ_succ, map_add, add_mul, Finset.sum_add_distrib]

/-- Scalar basis transition $x^{\overline{n}} = \sum_{l=0}^{n}
\genfrac{[}{]}{0pt}{}{n}{l}_\lambda \langle x \rangle_{l, \lambda}$. -/
theorem ascPochhammer_eval_eq_sum_degUnsignedStirlingFirst (lam x : A) (n : ℕ) :
    (ascPochhammer A n).eval x = ∑ l ∈ Finset.range (n + 1),
      degUnsignedStirlingFirst lam n l * degenerateAscFactorial lam x l := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (ascPochhammer_eq_sum_degUnsignedStirlingFirst lam n)
end DegUnsignedStirlingFirst

end Combinatorics

namespace PowerSeries
open Combinatorics
section NegDegLogSub
variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_succ_factorial_mul_succ (m : ℕ) :
    algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : R) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, Nat.factorial_succ, Nat.cast_mul]; congr 1
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hne]

/-- The formal power series
$G_\lambda(X) = \sum_{m=0}^{\infty} \frac{\langle 1 - \lambda \rangle_{m, 1}}{(m + 1)!} X^{m + 1}
\in R\llbracket X \rrbracket$, representing
$-\log_\lambda(1 - X) = \frac{1}{\lambda}(1 - (1 - X)^\lambda)$ without requiring $\lambda$ to be
invertible. -/
def negDegLogSub (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ match n with
    | 0 => 0
    | m + 1 => algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * degenerateAscFactorial 1 (1 - lam) m

/-- Unfolding identity for `PowerSeries.negDegLogSub`. -/
theorem negDegLogSub_def (lam : R) :
    negDegLogSub lam = PowerSeries.mk fun n ↦ match n with
      | 0 => 0
      | m + 1 =>
        algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * degenerateAscFactorial 1 (1 - lam) m := rfl

@[simp, grind =] theorem coeff_negDegLogSub_zero (lam : R) : coeff 0 (negDegLogSub lam) = 0 :=
  coeff_mk 0 _

@[simp, grind =] theorem coeff_negDegLogSub_succ (lam : R) (m : ℕ) :
    coeff (m + 1) (negDegLogSub lam) =
      algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * degenerateAscFactorial 1 (1 - lam) m :=
  coeff_mk (m + 1) _

@[simp] theorem constantCoeff_negDegLogSub (lam : R) : constantCoeff (negDegLogSub lam) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_negDegLogSub_zero]

@[simp] theorem map_negDegLogSub {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    map f (negDegLogSub lam) = negDegLogSub (f lam) := by
  ext (_ | m)
  · simp
  · simp only [coeff_map, coeff_negDegLogSub_succ, map_mul, RingHom.map_rat_algebraMap,
      RingHom.map_degenerateAscFactorial, map_one, map_sub]

/-- Binomial-series relation $\lambda \cdot G_\lambda(X) = 1 - (1 - X)^\lambda$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem C_mul_negDegLogSub [BinomialRing R] (lam : R) :
    C lam * negDegLogSub lam = 1 - rescale (-1) (binomialSeries R lam) := by
  ext (_ | m)
  · rw [coeff_C_mul, coeff_negDegLogSub_zero, mul_zero, map_sub, coeff_one, coeff_rescale]; simp
  · rw [coeff_C_mul, coeff_negDegLogSub_succ, map_sub, coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), zero_sub, coeff_rescale,
      coeff_binomialSeries_eq_descPochhammer, ← degenerateDescFactorial_one_left]
    have habs := mul_degenerateAscFactorial_add_lam (1 : R) (-lam) m
    rw [show -lam + 1 = 1 - lam by ring,
      degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial 1 (-lam) (m + 1),
      neg_neg] at habs
    rw [one_div]; linear_combination -algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * habs

private lemma one_sub_X_mul_derivative_negDegLogSub (lam : R) :
    (1 - X) * d⁄dX (negDegLogSub lam) = 1 - C lam * negDegLogSub lam := by
  have hd (m : ℕ) : coeff m (d⁄dX (negDegLogSub lam)) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ * degenerateAscFactorial 1 (1 - lam) m := by
    rw [coeff_derivative, coeff_negDegLogSub_succ, mul_right_comm, ← Nat.cast_add_one,
      inv_succ_factorial_mul_succ]
  ext (_ | r)
  · rw [sub_mul, one_mul, map_sub, map_sub]; simp [hd 0]
  · rw [sub_mul, one_mul, map_sub, map_sub, coeff_succ_X_mul, hd (r + 1), hd r, coeff_one,
      ite_eq_right (Nat.succ_ne_zero r), zero_sub, coeff_C_mul, coeff_negDegLogSub_succ,
      degenerateAscFactorial_succ, mul_one, ← inv_succ_factorial_mul_succ (R := R) r,
      Nat.cast_add_one]; ring

/-- Exponential generating series power identity
$n!\, [X^n]\!\left(\frac{1}{k!} G_\lambda(X)^k\right) = \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem factorial_mul_coeff_negDegLogSub_pow (lam : R) (n k : ℕ) :
    (n.factorial : R) *
        coeff n (algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (negDegLogSub lam) ^ k) =
      degUnsignedStirlingFirst lam n k := by
  let F : ℕ → R⟦X⟧ := fun j ↦ algebraMap ℚ R (j.factorial : ℚ)⁻¹ • (negDegLogSub lam) ^ j
  have hode (j : ℕ) :
      (1 - X) * d⁄dX (F (j + 1)) = F j - C (((j + 1 : ℕ) : R) * lam) * F (j + 1) := by
    have hdf : d⁄dX (F (j + 1)) = F j * d⁄dX (negDegLogSub lam) := by
      dsimp only [F]
      rw [Derivation.map_smul, derivative_pow, Nat.add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul,
        ← map_natCast (C (R := R)), ← inv_succ_factorial_mul_succ (R := R) j, map_mul]; ring
    have hlam : F j * (C lam * negDegLogSub lam) =
        C (((j + 1 : ℕ) : R) * lam) * F (j + 1) := by
      dsimp only [F]
      rw [smul_eq_C_mul, smul_eq_C_mul, pow_succ, ← inv_succ_factorial_mul_succ (R := R) j,
        map_mul, map_mul]; ring
    rw [hdf, mul_left_comm (1 - X), one_sub_X_mul_derivative_negDegLogSub, mul_sub, mul_one, hlam]
  change (n.factorial : R) * coeff n (F k) = degUnsignedStirlingFirst lam n k
  induction n generalizing k with
  | zero => cases k <;> simp [F, coeff_zero_eq_constantCoeff]
  | succ n ih =>
    cases k with
    | zero => simp [F]
    | succ k =>
      have hc := congrArg (coeff n) (hode k)
      have hxd : coeff n (X * d⁄dX (F (k + 1))) = (n : R) * coeff n (F (k + 1)) := by
        cases n with
        | zero => simp
        | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
      rw [sub_mul, one_mul, map_sub, hxd, coeff_derivative, map_sub, coeff_C_mul] at hc
      have hstep : coeff (n + 1) (F (k + 1)) * ((n : R) + 1) =
          coeff n (F k) + ((n : R) - ((k + 1 : ℕ) : R) * lam) * coeff n (F (k + 1)) := by
        linear_combination hc
      calc ((n + 1).factorial : R) * coeff (n + 1) (F (k + 1))
          = (n.factorial : R) * (coeff (n + 1) (F (k + 1)) * ((n : R) + 1)) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ = degUnsignedStirlingFirst lam (n + 1) (k + 1) := by
            rw [hstep, mul_add, mul_left_comm, ih k, ih (k + 1), degUnsignedStirlingFirst_succ_succ]
end NegDegLogSub
end PowerSeries

/-! ### Heterogeneous Stirling numbers of the second kind -/

namespace Combinatorics

section HetStirlingSecond
variable {A : Type*} [CommRing A]

/-- The heterogeneous Stirling number of the second kind $H_\lambda(n, k) \in A$, defined
recursively by $H_\lambda(0, 0) = 1$, $H_\lambda(0, k + 1) = H_\lambda(n + 1, 0) = 0$, and
$H_\lambda(n + 1, k + 1) = H_\lambda(n, k) + (k + 1 + n\lambda) H_\lambda(n, k + 1)$. -/
def hetStirlingSecond (lam : A) : ℕ → ℕ → A
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => hetStirlingSecond lam n k +
      (((k + 1 : ℕ) : A) + (n : A) * lam) * hetStirlingSecond lam n (k + 1)

/-- Pattern-matching characterization of `hetStirlingSecond`. -/
theorem hetStirlingSecond_def (lam : A) (n k : ℕ) :
    hetStirlingSecond lam n k = match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 => hetStirlingSecond lam n k +
          (((k + 1 : ℕ) : A) + (n : A) * lam) * hetStirlingSecond lam n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $H_\lambda(0, 0) = 1$. -/
theorem hetStirlingSecond_zero_zero (lam : A) : hetStirlingSecond lam 0 0 = 1 := rfl

@[simp, grind =] theorem hetStirlingSecond_zero_succ (lam : A) (k : ℕ) :
    hetStirlingSecond lam 0 (k + 1) = 0 := rfl

@[simp, grind =] theorem hetStirlingSecond_succ_zero (lam : A) (n : ℕ) :
    hetStirlingSecond lam (n + 1) 0 = 0 := rfl

/-- Triangular recurrence
$H_\lambda(n + 1, k + 1) = H_\lambda(n, k) + (k + 1 + n\lambda) H_\lambda(n, k + 1)$. -/
theorem hetStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    hetStirlingSecond lam (n + 1) (k + 1) = hetStirlingSecond lam n k +
      (((k + 1 : ℕ) : A) + (n : A) * lam) * hetStirlingSecond lam n (k + 1) := rfl

/-- Heterogeneous Stirling numbers of the second kind vanish above the diagonal ($n < k$). -/
theorem hetStirlingSecond_eq_zero_of_lt {lam : A} {n k : ℕ} (h : n < k) :
    hetStirlingSecond lam n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [hetStirlingSecond_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h)]; simp

@[simp, grind =] theorem hetStirlingSecond_self (lam : A) (n : ℕ) :
    hetStirlingSecond lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hetStirlingSecond_succ_succ, ih, hetStirlingSecond_eq_zero_of_lt n.lt_succ_self,
      mul_zero, add_zero]

@[simp, grind =] theorem hetStirlingSecond_zero_left (n k : ℕ) :
    hetStirlingSecond (0 : A) n k = (Nat.stirlingSecond n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [hetStirlingSecond_succ_succ, ih, ih, mul_zero, add_zero, Nat.stirlingSecond_succ_succ]
      push_cast; ring

@[simp, grind =] theorem hetStirlingSecond_one_left (n k : ℕ) :
    hetStirlingSecond (1 : A) n k = (Nat.lahNumber n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [hetStirlingSecond_succ_succ, ih, ih, mul_one, Nat.lahNumber_succ_succ]; push_cast; ring

/-- Ring homomorphisms preserve `hetStirlingSecond`. -/
theorem _root_.RingHom.map_hetStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (hetStirlingSecond lam n k) = hetStirlingSecond (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [hetStirlingSecond_succ_succ, hetStirlingSecond_succ_succ]; simp [ih]

/-- Falling-Pochhammer basis expansion
$\langle X \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda(n, k)\, X^{\underline{k}}$ in $A[X]$. -/
theorem degenerateAscPochhammer_eq_sum_hetStirlingSecond_descPochhammer (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), C (hetStirlingSecond lam n k) * descPochhammer A k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (k : ℕ) : descPochhammer A k * (X + C ((n : A) * lam)) =
        descPochhammer A (k + 1) + C ((k : A) + (n : A) * lam) * descPochhammer A k := by
      rw [descPochhammer_succ_right, ← C_eq_natCast, map_add]; ring
    have hshift : ∑ k ∈ Finset.range (n + 1),
          C (hetStirlingSecond lam n k * ((k : A) + (n : A) * lam)) * descPochhammer A k =
        ∑ k ∈ Finset.range (n + 1),
          C ((((k + 1 : ℕ) : A) + (n : A) * lam) * hetStirlingSecond lam n (k + 1)) *
            descPochhammer A (k + 1) := by
      rw [sum_range_shift_zero n _ (by cases n <;> simp)
        (by simp [hetStirlingSecond_eq_zero_of_lt n.lt_succ_self])]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (hetStirlingSecond lam n (k + 1))]
    rw [degenerateAscPochhammer_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← C_mul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [hetStirlingSecond_succ_zero, map_zero, zero_mul, add_zero,
      hetStirlingSecond_succ_succ, map_add, add_mul, Finset.sum_add_distrib]

/-- Scalar falling-Pochhammer basis expansion
$\langle x \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda(n, k)\, x^{\underline{k}}$. -/
theorem degenerateAscFactorial_eq_sum_hetStirlingSecond_descPochhammer (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), hetStirlingSecond lam n k * (descPochhammer A k).eval x := by
  simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval x)
    (degenerateAscPochhammer_eq_sum_hetStirlingSecond_descPochhammer lam n)

private lemma eq_of_sum_C_mul_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → A),
      ∑ j ∈ Finset.range N, C (a j) * descPochhammer A j =
        ∑ j ∈ Finset.range N, C (b j) * descPochhammer A j → ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_one, mul_one] at hcoeff
    have hlow (c : ℕ → A) : ∑ j ∈ Finset.range N, c j * (Nat.signedStirlingFirst j N : A) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_descPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hcoeff

private lemma descPochhammer_matrix_factor {p : A[X]} {q : ℕ → A[X]} {c u : ℕ → A}
    {v : ℕ → ℕ → A} {n k : ℕ} (hck : n < k → c k = 0) (hv : ∀ {l r}, l < r → v l r = 0)
    (hp : p = ∑ r ∈ Finset.range (n + 1), C (c r) * descPochhammer A r)
    (hpq : p = ∑ l ∈ Finset.range (n + 1), C (u l) * q l)
    (hq : ∀ l, q l = ∑ r ∈ Finset.range (l + 1), C (v l r) * descPochhammer A r) :
    c k = ∑ l ∈ Finset.Icc k n, v l k * u l := by
  by_cases hkn : k ≤ n
  · have hexp : ∑ r ∈ Finset.range (n + 1), C (c r) * descPochhammer A r =
        ∑ r ∈ Finset.range (n + 1),
          C (∑ l ∈ Finset.range (n + 1), v l r * u l) * descPochhammer A r := by
      rw [← hp, hpq]
      have h1 : ∑ l ∈ Finset.range (n + 1), C (u l) * q l =
          ∑ l ∈ Finset.range (n + 1), C (u l) *
            ∑ r ∈ Finset.range (n + 1), C (v l r) * descPochhammer A r :=
        Finset.sum_congr rfl fun l hl ↦ congrArg _ <| by
          rw [hq l]
          refine Finset.sum_subset
            (Finset.range_mono (by have := Finset.mem_range.mp hl; omega)) fun r _ hr ↦ ?_
          rw [hv (by simp only [Finset.mem_range, not_lt] at hr; omega), map_zero, zero_mul]
      rw [h1]
      simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (u _)]
    rw [eq_of_sum_C_mul_descPochhammer_eq (n + 1) _ _ hexp k (Nat.lt_succ_of_le hkn)]; symm
    refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hl).2; omega)) fun l hl hnot ↦ ?_
    rw [hv (by simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hl hnot; omega), zero_mul]
  · rw [hck (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Matrix factorization $H_\lambda(n, k) = \sum_{l=k}^{n} \genfrac{\{}{\}}{0pt}{}{l}{k}
\genfrac{[}{]}{0pt}{}{n}{l} \lambda^{n - l}$ over any commutative ring $A$. -/
theorem hetStirlingSecond_eq_sum_stirlingFirst_stirlingSecond (lam : A) (n k : ℕ) :
    hetStirlingSecond lam n k = ∑ l ∈ Finset.Icc k n,
      (Nat.stirlingSecond l k : A) * (Nat.stirlingFirst n l : A) * lam ^ (n - l) :=
  (descPochhammer_matrix_factor (p := degenerateAscPochhammer A lam n)
    (q := fun l ↦ (X : A[X]) ^ l) (c := hetStirlingSecond lam n)
    (u := fun l ↦ (Nat.stirlingFirst n l : A) * lam ^ (n - l))
    (v := fun l r ↦ (Nat.stirlingSecond l r : A)) hetStirlingSecond_eq_zero_of_lt
    (fun hlr ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt hlr])
    (degenerateAscPochhammer_eq_sum_hetStirlingSecond_descPochhammer lam n)
    (degenerateAscPochhammer_eq_sum_stirlingFirst lam n)
    (fun l ↦ by simpa [smul_eq_C_mul] using X_pow_eq_sum_stirlingSecond_descPochhammer A l)).trans
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Lah matrix factorization $L(n, k) = \sum_{l=k}^{n} H_\lambda(l, k)
\genfrac{[}{]}{0pt}{}{n}{l}_\lambda$ over any commutative ring $A$. -/
theorem lahNumber_eq_sum_hetStirlingSecond_degUnsignedStirlingFirst (lam : A) (n k : ℕ) :
    (Nat.lahNumber n k : A) =
      ∑ l ∈ Finset.Icc k n, hetStirlingSecond lam l k * degUnsignedStirlingFirst lam n l :=
  descPochhammer_matrix_factor (p := ascPochhammer A n) (q := degenerateAscPochhammer A lam)
    (c := fun r ↦ (Nat.lahNumber n r : A)) (u := degUnsignedStirlingFirst lam n)
    (v := hetStirlingSecond lam) (fun hnk ↦ by simp [Nat.lahNumber_eq_zero_of_lt hnk])
    hetStirlingSecond_eq_zero_of_lt
    (by simpa [smul_eq_C_mul] using ascPochhammer_eq_sum_lahNumber_descPochhammer A n)
    (ascPochhammer_eq_sum_degUnsignedStirlingFirst lam n)
    (degenerateAscPochhammer_eq_sum_hetStirlingSecond_descPochhammer lam)

private lemma eval_natCast_descPochhammer (j r : ℕ) :
    (descPochhammer A r).eval (j : A) = (r.factorial : A) * (j.choose r : A) := by
  have heval : (descPochhammer A r).eval (j : A) = (j.descFactorial r : A) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
      by_cases hrj : r ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hrj]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < r), mul_zero, Nat.cast_zero,
          zero_mul]
  rw [heval, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma alternating_sum_choose_mul_choose_ring {k r : ℕ} (hrk : r ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : A) * (-1 : A) ^ (k - j) * (j.choose r : A) =
      if r = k then 1 else 0 := by
  rw [(by omega : k + 1 = r + (k - r + 1)), Finset.sum_range_add,
    Finset.sum_eq_zero (fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]), zero_add]
  have hrewrite : ∑ i ∈ Finset.range (k - r + 1),
        (k.choose (r + i) : A) * (-1 : A) ^ (k - (r + i)) * ((r + i).choose r : A) =
      (k.choose r : A) * ∑ i ∈ Finset.range (k - r + 1),
        (1 : A) ^ i * (-1 : A) ^ (k - r - i) * ((k - r).choose i : A) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcm : k.choose (r + i) * (r + i).choose r = k.choose r * (k - r).choose i := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right r i) (n := k)
    rw [(by omega : k - (r + i) = k - r - i), mul_right_comm _ ((-1 : A) ^ _),
      ← Nat.cast_mul, hcm, Nat.cast_mul, one_pow, one_mul]; ring
  rw [hrewrite, ← add_pow (1 : A) (-1 : A) (k - r)]
  rcases eq_or_ne r k with rfl | hrne
  · simp
  · simp [hrne, zero_pow (by omega : k - r ≠ 0)]

/-- Alternating binomial sum formula $k!\, H_\lambda(n, k) =
\sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \langle j \rangle_{n, \lambda}$ over any commutative ring
$A$. -/
theorem factorial_mul_hetStirlingSecond_eq_alternating_sum (lam : A) (n k : ℕ) :
    (k.factorial : A) * hetStirlingSecond lam n k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateAscFactorial lam (j : A) n := by
  have hj_exp : ∀ j ∈ Finset.range (k + 1), degenerateAscFactorial lam (j : A) n =
      ∑ r ∈ Finset.range (k + 1),
        ((r.factorial : A) * hetStirlingSecond lam n r) * (j.choose r : A) := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [degenerateAscFactorial_eq_sum_hetStirlingSecond_descPochhammer]
    have h1 : ∑ r ∈ Finset.range (n + 1), hetStirlingSecond lam n r * (descPochhammer A r).eval ↑j =
        ∑ r ∈ Finset.range (n + 1),
          ((r.factorial : A) * hetStirlingSecond lam n r) * (j.choose r : A) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [eval_natCast_descPochhammer]; ring
    rw [h1]
    rcases le_total n k with hnk | hkn
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hrn ↦ ?_
      have hnr : n < r := by simp only [Finset.mem_range, not_lt] at hrn; omega
      simp [hetStirlingSecond_eq_zero_of_lt hnr]
    · symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hrk ↦ ?_
      have hjr : j < r := by simp only [Finset.mem_range, not_lt] at hrk; omega
      simp [Nat.choose_eq_zero_of_lt hjr]
  symm
  calc ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateAscFactorial lam (j : A) n
      = ∑ r ∈ Finset.range (k + 1), ((r.factorial : A) * hetStirlingSecond lam n r) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : A) * (-1 : A) ^ (k - j) * (j.choose r : A) := by
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hj_exp j hj]]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ r ∈ Finset.range (k + 1),
          ((r.factorial : A) * hetStirlingSecond lam n r) * (if r = k then 1 else 0) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [alternating_sum_choose_mul_choose_ring (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    _ = (k.factorial : A) * hetStirlingSecond lam n k := by simp [Finset.sum_ite_eq']

/-- Divided alternating binomial sum formula $H_\lambda(n, k) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \langle j \rangle_{n, \lambda}$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem hetStirlingSecond_eq_inv_factorial_mul_alternating_sum {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam : R) (n k : ℕ) :
    hetStirlingSecond lam n k = algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateAscFactorial lam (j : R) n := by
  rw [← factorial_mul_hetStirlingSecond_eq_alternating_sum, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

/-- Telescoping rising-factorial power sum $\sum_{j=1}^{k} \langle j \rangle_{n, \lambda} =
\sum_{l=1}^{n} H_\lambda(n, l)\, l!\, \binom{k + 1}{l + 1}$ for $n \ge 1$. -/
theorem sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond (lam : A) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, degenerateAscFactorial lam (j : A) n =
      ∑ l ∈ Finset.Icc 1 n,
        hetStirlingSecond lam n l * (l.factorial : A) * ((k + 1).choose (l + 1) : A) := by
  have hhockey : ∀ {l : ℕ}, 1 ≤ l →
      ∑ j ∈ Finset.Icc 1 k, (j.choose l : A) = ((k + 1).choose (l + 1) : A) := fun {l} hl ↦ by
    induction k with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < l + 1)]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, ← Nat.cast_add, add_comm,
        ← Nat.choose_succ_succ]
  have hterm (j : ℕ) : degenerateAscFactorial lam (j : A) n =
      ∑ l ∈ Finset.Icc 1 n, hetStirlingSecond lam n l * (l.factorial : A) * (j.choose l : A) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [degenerateAscFactorial_eq_sum_hetStirlingSecond_descPochhammer]; symm
    refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hl).2; omega)) fun l hl hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun l _ ↦ by rw [eval_natCast_descPochhammer, mul_assoc])
    have hl0 : l = 0 := by simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hl hnot; omega
    subst hl0; simp
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [← Finset.mul_sum, hhockey (Finset.mem_Icc.mp hl).1]
end HetStirlingSecond

end Combinatorics

namespace PowerSeries
open Combinatorics
section HetStirlingEGF
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Coefficient formula $[X^n] e_\lambda^{-y}(-X) = \frac{1}{n!} \langle y \rangle_{n, \lambda}$
for the rescaled formal degenerate exponential over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem coeff_rescale_neg_one_degExp_neg (lam y : R) (n : ℕ) :
    coeff n (rescale (-1) (degExp lam (-y))) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateAscFactorial lam y n := by
  rw [coeff_rescale, coeff_degExp, Algebra.smul_def, mul_left_comm,
    ← degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial]

private lemma rescale_neg_one_degExp_neg_one_pow (lam : R) (j : ℕ) :
    rescale (-1) (degExp lam (-1)) ^ j = rescale (-1) (degExp lam (-(j : R))) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← map_mul (rescale (-1)), ← degExp_add]; push_cast; ring_nf

/-- Exponential generating series power identity
$n!\, [X^n]\!\left(\frac{1}{k!} (e_\lambda^{-1}(-X) - 1)^k\right) = H_\lambda(n, k)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem factorial_mul_coeff_degExp_sub_one_pow (lam : R) (n k : ℕ) :
    (n.factorial : R) *
        coeff n (algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (rescale (-1) (degExp lam (-1)) - 1) ^ k) =
      hetStirlingSecond lam n k := by
  have hpow : (rescale (-1) (degExp lam (-1)) - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
      C ((k.choose j : R) * (-1 : R) ^ (k - j)) * rescale (-1) (degExp lam (-(j : R))) := by
    rw [sub_eq_add_neg, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rescale_neg_one_degExp_neg_one_pow, neg_one_pow_eq_pow_mod_two]
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, ← neg_one_pow_eq_pow_mod_two]; ring
  rw [coeff_smul, hpow, map_sum, Algebra.smul_def]
  simp_rw [coeff_C_mul, coeff_rescale_neg_one_degExp_neg]
  have hsum : ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (-1 : R) ^ (k - j) *
          (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateAscFactorial lam (j : R) n) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ((k.factorial : R) * hetStirlingSecond lam n k) := by
    rw [factorial_mul_hetStirlingSecond_eq_alternating_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  have hfac (m : ℕ) : (m.factorial : R) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  calc (n.factorial : R) * (algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
          (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ((k.factorial : R) * hetStirlingSecond lam n k)))
      = ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
          ((k.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹) *
          hetStirlingSecond lam n k := by ring
    _ = hetStirlingSecond lam n k := by rw [hfac n, hfac k, one_mul, one_mul]
end HetStirlingEGF
end PowerSeries

namespace Real
open Combinatorics
private lemma continuous_hetStirlingSecond (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ hetStirlingSecond lam n k) := by
  simp_rw [hetStirlingSecond_eq_sum_stirlingFirst_stirlingSecond]; fun_prop

/-- Classical limit $\lim_{\lambda \to 0} H_\lambda(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem tendsto_hetStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ hetStirlingSecond lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingSecond n k : ℝ)) := by
  simpa [hetStirlingSecond_zero_left] using (continuous_hetStirlingSecond n k).tendsto 0

/-- Classical limit $\lim_{\lambda \to 1} H_\lambda(n, k) = L(n, k)$. -/
theorem tendsto_hetStirlingSecond_one (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ hetStirlingSecond lam n k) (𝓝 1)
      (𝓝 (Nat.lahNumber n k : ℝ)) := by
  simpa [hetStirlingSecond_one_left] using (continuous_hetStirlingSecond n k).tendsto 1
end Real

/-! ### Heterogeneous Bell polynomials and numbers -/

namespace Combinatorics

section HetBell
variable {A : Type*} [CommRing A]

/-- The $n$-th heterogeneous Bell polynomial
$H_{n, \lambda}(X) = \sum_{k=0}^{n} H_\lambda(n, k) X^k \in A[X]$. -/
noncomputable def hetBellPoly (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (hetStirlingSecond lam n k) * Polynomial.X ^ k

/-- The $n$-th heterogeneous Bell number $H_{n, \lambda} = \sum_{k=0}^{n} H_\lambda(n, k) \in A$. -/
def hetBellNumber (lam : A) (n : ℕ) : A := ∑ k ∈ Finset.range (n + 1), hetStirlingSecond lam n k

/-- Unfolding identity for `hetBellPoly`. -/
theorem hetBellPoly_def (lam : A) (n : ℕ) : hetBellPoly lam n =
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (hetStirlingSecond lam n k) * Polynomial.X ^ k := rfl

/-- Unfolding identity for `hetBellNumber`. -/
theorem hetBellNumber_def (lam : A) (n : ℕ) :
    hetBellNumber lam n = ∑ k ∈ Finset.range (n + 1), hetStirlingSecond lam n k := rfl

@[simp, grind =] theorem hetBellPoly_zero (lam : A) : hetBellPoly lam 0 = 1 := by
  simp [hetBellPoly_def]

@[simp, grind =] theorem hetBellNumber_zero (lam : A) : hetBellNumber lam 0 = 1 := by
  simp [hetBellNumber_def]

@[simp, grind =] theorem eval_hetBellPoly (lam x : A) (n : ℕ) :
    (hetBellPoly lam n).eval x = ∑ k ∈ Finset.range (n + 1), hetStirlingSecond lam n k * x ^ k := by
  simp [hetBellPoly_def, Polynomial.eval_finsetSum]

/-- Evaluating the $n$-th heterogeneous Bell polynomial at $1$ recovers `hetBellNumber`. -/
theorem eval_one_hetBellPoly_eq_hetBellNumber (lam : A) (n : ℕ) :
    (hetBellPoly lam n).eval 1 = hetBellNumber lam n := by simp [hetBellNumber_def]

@[simp, grind =] theorem coeff_hetBellPoly (lam : A) (n k : ℕ) :
    (hetBellPoly lam n).coeff k = hetStirlingSecond lam n k := by
  rw [hetBellPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (hetStirlingSecond_eq_zero_of_lt (by omega : n < k)).symm

@[simp] theorem map_hetBellPoly {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    (hetBellPoly lam n).map f = hetBellPoly (f lam) n := by
  rw [hetBellPoly_def, hetBellPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      RingHom.map_hetStirlingSecond]

/-- Ring homomorphisms preserve `hetBellNumber`. -/
theorem _root_.RingHom.map_hetBellNumber {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    f (hetBellNumber lam n) = hetBellNumber (f lam) n := by
  simp [hetBellNumber_def, map_sum, RingHom.map_hetStirlingSecond]

@[simp, grind =] theorem hetBellNumber_zero_left (n : ℕ) :
    hetBellNumber (0 : A) n = (n.bell : A) := by
  rw [hetBellNumber_def, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ hetStirlingSecond_zero_left _ _
end HetBell

end Combinatorics

namespace PowerSeries
open Combinatorics
private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) {n k : ℕ} (h : n < k) : coeff n (u ^ k) = 0 := by
  induction k generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    cases n with
    | zero => simp [hu]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [coeff_zero_eq_constantCoeff, hu, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [ih (by have := Finset.mem_range.mp hj; omega), mul_zero]

/-- Formal exponential generating series identity
$n!\, [X^n]\exp\bigl(x\,(e_\lambda^{-1}(-X) - 1)\bigr) = H_{n, \lambda}(x)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem factorial_mul_coeff_subst_exp_degExp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    (n.factorial : R) *
        coeff n ((exp R).subst (C x * (rescale (-1) (degExp lam (-1)) - 1))) =
      (hetBellPoly lam n).eval x := by
  set u : R⟦X⟧ := rescale (-1) (degExp lam (-1)) - 1
  have hu0 : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_rescale, coeff_degExp, coeff_one]; simp
  have hb : HasSubst (C x * u) := HasSubst.of_constantCoeff_zero' (by simp [hu0])
  rw [coeff_subst' hb (exp R) n]
  have hsupp : Function.support (fun k : ℕ ↦ coeff k (exp R) • coeff n ((C x * u) ^ k)) ⊆
      ↑(Finset.range (n + 1)) := fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hnk
    exact Function.mem_support.mp hk <| by
      rw [mul_pow, ← map_pow, coeff_C_mul,
        coeff_pow_eq_zero_of_constantCoeff_zero hu0 (by omega : n < k), mul_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum, eval_hetBellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_pow, ← map_pow, coeff_C_mul, coeff_exp, one_div]
  calc (n.factorial : R) * (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (x ^ k * coeff n (u ^ k)))
      = ((n.factorial : R) * coeff n (algebraMap ℚ R (k.factorial : ℚ)⁻¹ • u ^ k)) * x ^ k := by
        rw [coeff_smul, smul_eq_mul]; ring
    _ = hetStirlingSecond lam n k * x ^ k := by rw [factorial_mul_coeff_degExp_sub_one_pow]
end PowerSeries

namespace Real
open Combinatorics
private lemma hasSum_descPochhammer_div_factorial_mul_pow (x : ℝ) (l : ℕ) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k)
      (Real.exp x * x ^ l) := by
  let f : ℕ → ℝ := fun k ↦ (descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k
  have hinit : ∑ k ∈ Finset.range l, f k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    dsimp only [f]
    rw [eval_natCast_descPochhammer, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]; simp
  have hexp : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hshift :
      HasSum (fun m : ℕ ↦ f (m + l)) (Real.exp x * x ^ l - ∑ k ∈ Finset.range l, f k) := by
    rw [hinit, sub_zero]; refine (hexp.mul_right (x ^ l)).congr_fun fun m ↦ ?_; dsimp only [f]
    have hfac : ((m + l).factorial : ℝ) =
        (l.factorial : ℝ) * ((m + l).choose l : ℝ) * (m.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l m)
      rw [Nat.add_sub_cancel] at h
      have hq : (((m + l).choose l * l.factorial * m.factorial : ℕ) : ℝ) =
          ((m + l).factorial : ℝ) := by exact_mod_cast h
      push_cast at hq; linarith
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hch0 : ((m + l).choose l : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left l m)).ne'
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [eval_natCast_descPochhammer, hfac, pow_add]; field_simp [hl0, hch0, hm0]
  exact (hasSum_nat_add_iff' l).mp hshift

/-- Convergent real Dobiński-type series
$\sum_{k=0}^{\infty} \frac{\langle k \rangle_{n, \lambda}}{k!} x^k = e^x H_{n, \lambda}(x)$. -/
theorem hasSum_hetBellPoly_dobinski (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ degenerateAscFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k)
      (Real.exp x * (hetBellPoly lam n).eval x) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.range (n + 1), hetStirlingSecond lam n l *
        ((descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k))
      (∑ l ∈ Finset.range (n + 1), hetStirlingSecond lam n l * (Real.exp x * x ^ l)) :=
    hasSum_sum fun l _ ↦
      (hasSum_descPochhammer_div_factorial_mul_pow x l).mul_left (hetStirlingSecond lam n l)
  have hrhs : ∑ l ∈ Finset.range (n + 1), hetStirlingSecond lam n l * (Real.exp x * x ^ l) =
      Real.exp x * (hetBellPoly lam n).eval x := by
    rw [eval_hetBellPoly, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs] at hsum; refine hsum.congr_fun fun k ↦ ?_
  rw [degenerateAscFactorial_eq_sum_hetStirlingSecond_descPochhammer, Finset.sum_div,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real Dobiński-type `tsum` formula
$H_{n, \lambda}(x) = e^{-x} \sum_{k=0}^{\infty} \frac{\langle k \rangle_{n, \lambda}}{k!} x^k$. -/
theorem eval_hetBellPoly_eq_exp_neg_mul_tsum (lam x : ℝ) (n : ℕ) :
    (hetBellPoly lam n).eval x =
      Real.exp (-x) * ∑' k : ℕ, degenerateAscFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k :=
  by
  rw [(hasSum_hetBellPoly_dobinski lam x n).tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

private lemma continuous_eval_hetBellPoly (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ (hetBellPoly lam n).eval x) := by
  have := continuous_hetStirlingSecond; simp_rw [eval_hetBellPoly]; fun_prop

/-- Classical Bell-polynomial limit
$\lim_{\lambda \to 0} H_{n, \lambda}(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
theorem tendsto_eval_hetBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ (hetBellPoly lam n).eval x) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k)) := by
  simpa [eval_hetBellPoly] using (continuous_eval_hetBellPoly x n).tendsto 0

/-- Classical Lah--Bell-polynomial limit
$\lim_{\lambda \to 1} H_{n, \lambda}(x) = \sum_{k=0}^{n} L(n, k) x^k$. -/
theorem tendsto_eval_hetBellPoly_one (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ (hetBellPoly lam n).eval x) (𝓝 1)
      (𝓝 (∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : ℝ) * x ^ k)) := by
  simpa [eval_hetBellPoly] using (continuous_eval_hetBellPoly x n).tendsto 1
end Real

/-! ### Non-vacuity and concrete separation witnesses -/

namespace Combinatorics

/-- Concrete non-vacuity and separation witness on $\mathbb{Q}$ and $\mathbb{R}$: exhibits exact
evaluations of `Combinatorics.degenerateAscFactorial`, `Combinatorics.degUnsignedStirlingFirst`,
`Combinatorics.hetStirlingSecond`, `Combinatorics.hetBellNumber`, and
`Real.eval_hetBellPoly_eq_exp_neg_mul_tsum` at $\lambda = 2$, strictly separating $\lambda = 2$
from $\lambda = 0$ and $\lambda = 1$. -/
theorem exists_heterogeneousStirling_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degenerateAscFactorial (2 : ℚ) 3 3 = 105 ∧ degUnsignedStirlingFirst (2 : ℚ) 3 2 = -3 ∧
      hetStirlingSecond (2 : ℚ) 3 2 = 9 ∧ hetStirlingSecond (0 : ℚ) 3 2 = 3 ∧
      hetStirlingSecond (1 : ℚ) 3 2 = 6 ∧ hetBellNumber (2 : ℚ) 3 = 25 ∧
      hetBellNumber (0 : ℚ) 3 = 5 ∧ hetBellNumber (1 : ℚ) 3 = 13 ∧
      Real.exp (-1) *
          (∑' k : ℕ, degenerateAscFactorial (2 : ℝ) (k : ℝ) 3 / (k.factorial : ℝ) * (1 : ℝ) ^ k) =
        25 := by
  have hasc : degenerateAscFactorial (2 : ℚ) 3 3 = 105 := by
    norm_num [degenerateAscFactorial_def, Finset.prod_range_succ]
  have hust : degUnsignedStirlingFirst (2 : ℚ) 3 2 = -3 := by
    norm_num [degUnsignedStirlingFirst_succ_succ]
  have hh2 : hetStirlingSecond (2 : ℚ) 3 2 = 9 := by norm_num [hetStirlingSecond_succ_succ]
  have hh0 : hetStirlingSecond (0 : ℚ) 3 2 = 3 := by simp [Nat.stirlingSecond]
  have hh1 : hetStirlingSecond (1 : ℚ) 3 2 = 6 := by simp [Nat.lahNumber_succ_succ]
  have hb2 : hetBellNumber (2 : ℚ) 3 = 25 := by
    norm_num [hetBellNumber_def, Finset.sum_range_succ, hetStirlingSecond_succ_succ]
  have hb0 : hetBellNumber (0 : ℚ) 3 = 5 := by
    norm_num [hetBellNumber_def, Finset.sum_range_succ, Nat.stirlingSecond]
  have hb1 : hetBellNumber (1 : ℚ) 3 = 13 := by
    norm_num [hetBellNumber_def, Finset.sum_range_succ, Nat.lahNumber_succ_succ]
  refine ⟨inferInstance, inferInstance, hasc, hust, hh2, hh0, hh1, hb2, hb0, hb1, ?_⟩
  rw [← Real.eval_hetBellPoly_eq_exp_neg_mul_tsum, eval_one_hetBellPoly_eq_hetBellNumber]
  have hcast := RingHom.map_hetBellNumber (algebraMap ℚ ℝ) 2 3
  rw [hb2] at hcast; simpa using hcast.symm

end Combinatorics
