module

public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Continuous $q$-Hermite Polynomials and Finite Cauchy $q$-Exponential Vanishing

Reusable theory of the continuous $q$-Hermite polynomials $H_n(x \mid q)$, their signed
counterparts $H_n^{(-)}(x \mid q)$ satisfying the positive-sign three-term recurrence, and the
finite Cauchy $q$-exponential vanishing identity:

1. **Continuous $q$-Hermite polynomials**: `continuousQHermitePoly` in $R[X]$ and evaluation
   `continuousQHermite` over any commutative ring `R`, defined by
   $H_0(x \mid q) = 1$, $H_1(x \mid q) = 2x$, and
   $H_{n+2}(x \mid q) = 2x\,H_{n+1}(x \mid q) - (1 - q^{n+1}) H_n(x \mid q)$, with degree bounds,
   leading coefficient $2^n$, parity, Chebyshev specialization $H_n(x \mid 0) = U_n(x)$, and
   monomial specialization $H_n(x \mid 1) = (2x)^n$.
2. **Rogers--Szegő Laurent identity**: over any field `K`, for $u \ne 0$ and $2 x = u + u^{-1}$,
   $H_n(x \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{n - 2k}$.
3. **Signed continuous $q$-Hermite polynomials and imaginary rotation**:
   `signedContinuousQHermitePoly` and `signedContinuousQHermite` defined by
   $H_0^{(-)}(x \mid q) = 1$, $H_1^{(-)}(x \mid q) = 2x$, and
   $H_{n+2}^{(-)}(x \mid q) = 2x\,H_{n+1}^{(-)}(x \mid q) + (1 - q^{n+1}) H_n^{(-)}(x \mid q)$,
   together with the rotation identity $H_n^{(-)}(z \mid q) = i^n H_n(-i z \mid q)$ whenever
   $i^2 = -1$ (specialized to `Complex.I` on $\mathbb{C}$), and a separation witness showing
   `continuousQHermite` does not satisfy the signed recurrence for $q \ne 1$.
4. **Finite Cauchy $q$-exponential vanishing**: over any commutative ring `R`,
   $\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = \delta_{n, 0}$, its $q$-factorial quotient
   form over a field `K` when $[n]_q! \ne 0$, and a sharpness witness at $q = 2$, $n = 2$ showing
   that ordinary factorials in the denominator do not produce vanishing when $q \ne 1$.

## Main declarations

* `QCalculus.continuousQHermitePoly`, `QCalculus.continuousQHermitePoly_zero`,
  `QCalculus.continuousQHermitePoly_one`, `QCalculus.continuousQHermitePoly_two`,
  `QCalculus.continuousQHermitePoly_succ_succ`, `QCalculus.natDegree_continuousQHermitePoly_le`,
  `QCalculus.coeff_continuousQHermitePoly_self`, `QCalculus.natDegree_continuousQHermitePoly`,
  `QCalculus.continuousQHermitePoly_comp_neg_X`, `QCalculus.continuousQHermitePoly_zero_param`,
  `QCalculus.continuousQHermitePoly_one_param`.
* `QCalculus.continuousQHermite`, `QCalculus.continuousQHermite_def`,
  `QCalculus.continuousQHermite_zero`, `QCalculus.continuousQHermite_one`,
  `QCalculus.continuousQHermite_two`, `QCalculus.continuousQHermite_succ_succ`,
  `QCalculus.continuousQHermite_neg`, `QCalculus.continuousQHermite_eq_sum_qBinom`.
* `QCalculus.signedContinuousQHermitePoly`, `QCalculus.signedContinuousQHermite`,
  `QCalculus.signedContinuousQHermite_eq_pow_mul_continuousQHermite`,
  `QCalculus.signedContinuousQHermite_complex_eq`,
  `QCalculus.not_continuousQHermite_signed_recurrence_at_one`.
* `QCalculus.sum_neg_one_pow_qPow_choose_two_mul_qBinom`,
  `QCalculus.sum_neg_one_pow_qPow_choose_two_div_qFactorial`,
  `QCalculus.sum_neg_one_pow_div_factorial_mul_qFactorial_witness`.

## References

* M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, S. Arjika,
  *${\theta}(\hat{x},\hat{p})-$deformation of the harmonic oscillator in a $2D-$phase space*,
  arXiv:1211.0308 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace QCalculus

open Polynomial

/-! ### Continuous $q$-Hermite polynomials over a commutative ring -/

section ContinuousQHermitePoly

variable {R : Type*} [CommRing R]

/-- The $n$-th continuous $q$-Hermite polynomial $H_n(X \mid q) \in R[X]$ over a commutative ring
`R`, defined by $H_0 = 1$, $H_1 = 2 X$, and
$H_{n + 2} = 2 X H_{n + 1} - (1 - q^{n + 1}) H_n$. -/
noncomputable def continuousQHermitePoly (q : R) : ℕ → R[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * continuousQHermitePoly q (n + 1) -
      C (1 - q ^ (n + 1)) * continuousQHermitePoly q n

/-- Base case $H_0(X \mid q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem continuousQHermitePoly_zero (q : R) :
    continuousQHermitePoly q 0 = 1 := rfl

/-- Linear polynomial $H_1(X \mid q) = 2 X$ in $R[X]$. -/
@[simp, grind =] theorem continuousQHermitePoly_one (q : R) :
    continuousQHermitePoly q 1 = 2 * X := rfl

/-- Step recurrence $H_{n + 2}(X \mid q) = 2 X H_{n + 1}(X \mid q) - (1 - q^{n + 1}) H_n(X \mid q)$
in $R[X]$. -/
@[grind =] theorem continuousQHermitePoly_succ_succ (q : R) (n : ℕ) :
    continuousQHermitePoly q (n + 2) =
      2 * X * continuousQHermitePoly q (n + 1) -
        C (1 - q ^ (n + 1)) * continuousQHermitePoly q n := rfl

/-- Quadratic polynomial $H_2(X \mid q) = 4 X^2 - (1 - q)$ in $R[X]$. -/
theorem continuousQHermitePoly_two (q : R) :
    continuousQHermitePoly q 2 = 4 * X ^ 2 - C (1 - q) := by
  rw [continuousQHermitePoly_succ_succ, continuousQHermitePoly_one, continuousQHermitePoly_zero,
    pow_one, mul_one]
  ring

/-- Degree upper bound $\deg(H_n(X \mid q)) \le n$ in any commutative ring `R`. -/
theorem natDegree_continuousQHermitePoly_le (q : R) (n : ℕ) :
    (continuousQHermitePoly q n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [continuousQHermitePoly_one, ← C_ofNat]
    exact (natDegree_C_mul_le 2 X).trans natDegree_X_le
  | more n ih0 ih1 =>
    rw [continuousQHermitePoly_succ_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : ((2 * X : R[X]) * continuousQHermitePoly q (n + 1)).natDegree ≤
          (2 * X : R[X]).natDegree + (continuousQHermitePoly q (n + 1)).natDegree :=
        natDegree_mul_le
      have h2x : (2 * X : R[X]).natDegree ≤ 1 := by
        rw [← C_ofNat]; exact (natDegree_C_mul_le 2 X).trans natDegree_X_le
      omega
    · exact (natDegree_C_mul_le _ _).trans (by omega)

/-- Leading-slot coefficient: the $X^n$-coefficient of $H_n(X \mid q)$ is $2^n$ in any
commutative ring `R`. -/
@[simp, grind =] theorem coeff_continuousQHermitePoly_self (q : R) (n : ℕ) :
    (continuousQHermitePoly q n).coeff n = 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [continuousQHermitePoly_one, ← C_ofNat, coeff_C_mul, coeff_X_one, mul_one, pow_one]
  | more n _ ih1 =>
    rw [continuousQHermitePoly_succ_succ, coeff_sub, mul_assoc, ← C_ofNat, coeff_C_mul,
      coeff_X_mul, ih1, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt
        ((natDegree_continuousQHermitePoly_le q n).trans_lt (by omega)),
      mul_zero, sub_zero, ← pow_succ']

/-- Exact degree $\deg(H_n(X \mid q)) = n$ whenever $2^n \ne 0$ in `R`. -/
theorem natDegree_continuousQHermitePoly_of_pow_ne_zero (q : R) {n : ℕ} (h2 : (2 : R) ^ n ≠ 0) :
    (continuousQHermitePoly q n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_continuousQHermitePoly_le q n)
    (by simpa [coeff_continuousQHermitePoly_self] using h2)

/-- Exact degree $\deg(H_n(X \mid q)) = n$ over an integral domain `R` of characteristic zero. -/
theorem natDegree_continuousQHermitePoly [CharZero R] [IsDomain R] (q : R) (n : ℕ) :
    (continuousQHermitePoly q n).natDegree = n :=
  natDegree_continuousQHermitePoly_of_pow_ne_zero q (pow_ne_zero n two_ne_zero)

/-- Parity symmetry $H_n(-X \mid q) = (-1)^n \cdot H_n(X \mid q)$ in $R[X]$. -/
theorem continuousQHermitePoly_comp_neg_X (q : R) (n : ℕ) :
    (continuousQHermitePoly q n).comp (-X) = (-1 : R) ^ n • continuousQHermitePoly q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [continuousQHermitePoly_one, mul_comp_neg_X, ofNat_comp, X_comp, pow_one, smul_eq_C_mul,
      map_neg, map_one]
    ring
  | more n ih0 ih1 =>
    rw [continuousQHermitePoly_succ_succ, sub_comp, mul_comp_neg_X, mul_comp_neg_X,
      mul_comp_neg_X, ofNat_comp, X_comp, C_comp, ih0, ih1]
    simp only [smul_eq_C_mul, C_pow, C_neg, C_1]
    have hneg2 : (-1 : R[X]) ^ (n + 2) = (-1 : R[X]) ^ n := by
      rw [pow_add, neg_one_sq, mul_one]
    have hneg1 : (-1 : R[X]) ^ (n + 1) = -(-1 : R[X]) ^ n := by
      rw [pow_succ, mul_neg_one]
    rw [hneg2, hneg1]
    ring

/-- Specialization at $q = 0$: $H_n(X \mid 0) = U_n(X)$, the Chebyshev polynomial of the second
kind. -/
@[simp, grind =] theorem continuousQHermitePoly_zero_param (n : ℕ) :
    continuousQHermitePoly (0 : R) n = Chebyshev.U R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [continuousQHermitePoly_succ_succ, zero_pow (Nat.succ_ne_zero n), sub_zero, C_1, one_mul,
      ih0, ih1, Nat.cast_add, Nat.cast_one]
    exact (Chebyshev.U_add_two R n).symm

/-- Specialization at $q = 1$: $H_n(X \mid 1) = (2 X)^n$ in $R[X]$. -/
@[simp, grind =] theorem continuousQHermitePoly_one_param (n : ℕ) :
    continuousQHermitePoly (1 : R) n = (2 * X) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih1 =>
    rw [continuousQHermitePoly_succ_succ, one_pow, sub_self, C_0, zero_mul, sub_zero, ih1,
      ← pow_succ']

/-- The continuous $q$-Hermite polynomial $H_n(x \mid q)$ evaluated at $x \in R$. -/
noncomputable def continuousQHermite (n : ℕ) (q x : R) : R :=
  (continuousQHermitePoly q n).eval x

/-- Defining polynomial evaluation formula for `QCalculus.continuousQHermite`. -/
theorem continuousQHermite_def (n : ℕ) (q x : R) :
    continuousQHermite n q x = (continuousQHermitePoly q n).eval x := rfl

/-- Base case $H_0(x \mid q) = 1$. -/
@[simp, grind =] theorem continuousQHermite_zero (q x : R) :
    continuousQHermite 0 q x = 1 := by
  simp [continuousQHermite_def]

/-- Linear polynomial $H_1(x \mid q) = 2 x$. -/
@[simp, grind =] theorem continuousQHermite_one (q x : R) :
    continuousQHermite 1 q x = 2 * x := by
  simp [continuousQHermite_def]

/-- Quadratic polynomial $H_2(x \mid q) = 4 x^2 - (1 - q)$. -/
theorem continuousQHermite_two (q x : R) :
    continuousQHermite 2 q x = 4 * x ^ 2 - (1 - q) := by
  simp [continuousQHermite_def, continuousQHermitePoly_two]

/-- Three-term recurrence
$H_{n + 2}(x \mid q) = 2 x H_{n + 1}(x \mid q) - (1 - q^{n + 1}) H_n(x \mid q)$. -/
@[grind =] theorem continuousQHermite_succ_succ (n : ℕ) (q x : R) :
    continuousQHermite (n + 2) q x =
      2 * x * continuousQHermite (n + 1) q x - (1 - q ^ (n + 1)) * continuousQHermite n q x := by
  simp [continuousQHermite_def, continuousQHermitePoly_succ_succ]

/-- Parity identity $H_n(-x \mid q) = (-1)^n H_n(x \mid q)$. -/
@[simp, grind =] theorem continuousQHermite_neg (n : ℕ) (q x : R) :
    continuousQHermite n q (-x) = (-1 : R) ^ n * continuousQHermite n q x := by
  rw [continuousQHermite_def, continuousQHermite_def,
    show (-x : R) = (-X : R[X]).eval x by simp, ← eval_comp,
    continuousQHermitePoly_comp_neg_X, eval_smul, smul_eq_mul]

end ContinuousQHermitePoly

/-! ### Rogers--Szegő Laurent identity over a field -/

section RogersSzego

private lemma zpow_sub_two_mul_add {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (n k : ℕ) :
    u ^ ((n : ℤ) - 2 * (k : ℤ)) * u + u ^ ((n : ℤ) - 2 * (k : ℤ)) * u⁻¹ =
      u ^ (((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) +
        u ^ (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
  have he1 : ((n : ℤ) - 2 * (k : ℤ)) + 1 = ((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ) := by omega
  have he2 : ((n : ℤ) - 2 * (k : ℤ)) - 1 = ((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by omega
  rw [← zpow_add_one₀ hu, ← zpow_sub_one₀ hu, he1, he2]

private lemma qBinom_step_rogersSzego {R : Type*} [CommRing R] (q : R) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k -
        (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k =
      QAnalogue.qBinom q (n + 2) (k + 1) := by
  have h1 := QAnalogue.qBinom_succ_succ q (n + 1) k
  have h2 := QAnalogue.qBinom_succ_succ' q n k
  have h3 := QAnalogue.qBinom_succ_succ q n k
  have hpow : q ^ (n + 1) = q ^ (k + 1) * q ^ (n - k) := by
    rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
  calc
    QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k -
        (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k
        = (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) + QAnalogue.qBinom q n k) +
            QAnalogue.qBinom q (n + 1) k - (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
          rw [h3]
    _ = q ^ (k + 1) * (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) +
          QAnalogue.qBinom q (n + 1) k := by
          rw [hpow]; ring
    _ = q ^ (k + 1) * QAnalogue.qBinom q (n + 1) (k + 1) + QAnalogue.qBinom q (n + 1) k := by
          rw [← h2]
    _ = QAnalogue.qBinom q (n + 2) (k + 1) := by rw [← h1]

/-- Rogers--Szegő Laurent identity: over any field `K`, if `u ≠ 0` and `2 * x = u + u⁻¹`, then
$H_n(x \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{n - 2 k}$. -/
theorem continuousQHermite_eq_sum_qBinom {K : Type*} [Field K] (n : ℕ) (q : K) {x u : K}
    (hu : u ≠ 0) (hx : 2 * x = u + u⁻¹) :
    continuousQHermite n q x =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * u ^ ((n : ℤ) - 2 * k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp only [continuousQHermite_one, hx, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.cast_zero, mul_zero, sub_zero, QAnalogue.qBinom_zero_right, Nat.cast_one,
        zpow_one, one_mul, QAnalogue.qBinom_self, mul_one]
      rw [show (1 : ℤ) - 2 = -1 by decide, zpow_neg_one]
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      rw [continuousQHermite_succ_succ, ih1, ih0, Finset.mul_sum, Finset.mul_sum]
      have hmul :
          (∑ k ∈ Finset.range (n + 1 + 1),
              2 * x * (QAnalogue.qBinom q (n + 1) k * u ^ (((n + 1 : ℕ) : ℤ) - 2 * k))) =
            (∑ k ∈ Finset.range (n + 1 + 1),
              QAnalogue.qBinom q (n + 1) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * k)) +
            (∑ k ∈ Finset.range (n + 1 + 1),
              QAnalogue.qBinom q (n + 1) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm : 2 * x * (QAnalogue.qBinom q (n + 1) k * u ^ (((n + 1 : ℕ) : ℤ) - 2 * k)) =
            QAnalogue.qBinom q (n + 1) k *
              (u ^ (((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) * u +
                u ^ (((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) * u⁻¹) := by
          rw [hx]; ring
        rw [hterm, zpow_sub_two_mul_add hu (n + 1) k, mul_add]
      have hshift_first :
          (∑ k ∈ Finset.range (n + 1 + 1),
              QAnalogue.qBinom q (n + 1) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * k)) =
            u ^ ((n + 2 : ℕ) : ℤ) +
              ∑ k ∈ Finset.range (n + 1),
                QAnalogue.qBinom q (n + 1) (k + 1) *
                  u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ)) := by
        rw [Finset.sum_range_succ' _ (n + 1)]
        simp only [Nat.cast_zero, mul_zero, sub_zero, QAnalogue.qBinom_zero_right, one_mul]
        rw [add_comm]
      have hshift_second :
          (∑ k ∈ Finset.range (n + 1 + 1),
              QAnalogue.qBinom q (n + 1) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) =
            (∑ k ∈ Finset.range (n + 1),
                QAnalogue.qBinom q (n + 1) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) +
              u ^ (((n + 2 : ℕ) : ℤ) - 2 * (n + 2 : ℕ)) := by
        rw [Finset.sum_range_succ _ (n + 1), QAnalogue.qBinom_self, one_mul]
      have hsub_term :
          (∑ k ∈ Finset.range (n + 1),
              (1 - q ^ (n + 1)) * (QAnalogue.qBinom q n k * u ^ ((n : ℤ) - 2 * k))) =
            ∑ k ∈ Finset.range (n + 1),
              (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k *
                u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : ((n : ℤ) - 2 * (k : ℤ)) = ((n + 2 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
          omega
        rw [hexp]
        ring
      have hrhs :
          (∑ k ∈ Finset.range (n + 2 + 1),
              QAnalogue.qBinom q (n + 2) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * k)) =
            u ^ ((n + 2 : ℕ) : ℤ) +
              (∑ k ∈ Finset.range (n + 1),
                QAnalogue.qBinom q (n + 2) (k + 1) * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) +
              u ^ (((n + 2 : ℕ) : ℤ) - 2 * (n + 2 : ℕ)) := by
        rw [Finset.sum_range_succ _ (n + 2), QAnalogue.qBinom_self, one_mul,
          Finset.sum_range_succ' _ (n + 1)]
        simp only [Nat.cast_zero, mul_zero, sub_zero, QAnalogue.qBinom_zero_right, one_mul]
        rw [add_comm _ (u ^ ((n + 2 : ℕ) : ℤ))]
      rw [hmul, hshift_first, hshift_second, hsub_term, hrhs]
      have hmid :
          (∑ k ∈ Finset.range (n + 1),
              QAnalogue.qBinom q (n + 1) (k + 1) * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) +
            (∑ k ∈ Finset.range (n + 1),
              QAnalogue.qBinom q (n + 1) k * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) -
            (∑ k ∈ Finset.range (n + 1),
              (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k *
                u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ))) =
            ∑ k ∈ Finset.range (n + 1),
              QAnalogue.qBinom q (n + 2) (k + 1) * u ^ (((n + 2 : ℕ) : ℤ) - 2 * (k + 1 : ℕ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        linear_combination
          u ^ (((n + 2 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) * qBinom_step_rogersSzego q hkn
      linear_combination hmid

end RogersSzego

/-! ### Signed continuous $q$-Hermite polynomials and imaginary rotation -/

section SignedContinuousQHermite

variable {R : Type*} [CommRing R]

/-- The $n$-th signed continuous $q$-Hermite polynomial $H_n^{(-)}(X \mid q) \in R[X]$ over a
commutative ring `R`, defined by $H_0^{(-)} = 1$, $H_1^{(-)} = 2 X$, and
$H_{n + 2}^{(-)} = 2 X H_{n + 1}^{(-)} + (1 - q^{n + 1}) H_n^{(-)}$. -/
noncomputable def signedContinuousQHermitePoly (q : R) : ℕ → R[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * signedContinuousQHermitePoly q (n + 1) +
      C (1 - q ^ (n + 1)) * signedContinuousQHermitePoly q n

/-- Base case $H_0^{(-)}(X \mid q) = 1$ in $R[X]$. -/
@[simp, grind =] theorem signedContinuousQHermitePoly_zero (q : R) :
    signedContinuousQHermitePoly q 0 = 1 := rfl

/-- Linear polynomial $H_1^{(-)}(X \mid q) = 2 X$ in $R[X]$. -/
@[simp, grind =] theorem signedContinuousQHermitePoly_one (q : R) :
    signedContinuousQHermitePoly q 1 = 2 * X := rfl

/-- Step recurrence
$H_{n + 2}^{(-)}(X \mid q) = 2 X H_{n + 1}^{(-)}(X \mid q) + (1 - q^{n + 1}) H_n^{(-)}(X \mid q)$
in $R[X]$. -/
@[grind =] theorem signedContinuousQHermitePoly_succ_succ (q : R) (n : ℕ) :
    signedContinuousQHermitePoly q (n + 2) =
      2 * X * signedContinuousQHermitePoly q (n + 1) +
        C (1 - q ^ (n + 1)) * signedContinuousQHermitePoly q n := rfl

/-- Quadratic polynomial $H_2^{(-)}(X \mid q) = 4 X^2 + (1 - q)$ in $R[X]$. -/
theorem signedContinuousQHermitePoly_two (q : R) :
    signedContinuousQHermitePoly q 2 = 4 * X ^ 2 + C (1 - q) := by
  rw [signedContinuousQHermitePoly_succ_succ, signedContinuousQHermitePoly_one,
    signedContinuousQHermitePoly_zero, pow_one, mul_one]
  ring

/-- The signed continuous $q$-Hermite polynomial $H_n^{(-)}(x \mid q)$ evaluated at $x \in R$. -/
noncomputable def signedContinuousQHermite (n : ℕ) (q x : R) : R :=
  (signedContinuousQHermitePoly q n).eval x

/-- Defining polynomial evaluation formula for `QCalculus.signedContinuousQHermite`. -/
theorem signedContinuousQHermite_def (n : ℕ) (q x : R) :
    signedContinuousQHermite n q x = (signedContinuousQHermitePoly q n).eval x := rfl

/-- Base case $H_0^{(-)}(x \mid q) = 1$. -/
@[simp, grind =] theorem signedContinuousQHermite_zero (q x : R) :
    signedContinuousQHermite 0 q x = 1 := by
  simp [signedContinuousQHermite_def]

/-- Linear polynomial $H_1^{(-)}(x \mid q) = 2 x$. -/
@[simp, grind =] theorem signedContinuousQHermite_one (q x : R) :
    signedContinuousQHermite 1 q x = 2 * x := by
  simp [signedContinuousQHermite_def]

/-- Quadratic polynomial $H_2^{(-)}(x \mid q) = 4 x^2 + (1 - q)$. -/
theorem signedContinuousQHermite_two (q x : R) :
    signedContinuousQHermite 2 q x = 4 * x ^ 2 + (1 - q) := by
  simp [signedContinuousQHermite_def, signedContinuousQHermitePoly_two]

/-- Three-term recurrence
$H_{n + 2}^{(-)}(x \mid q) = 2 x H_{n + 1}^{(-)}(x \mid q) +
(1 - q^{n + 1}) H_n^{(-)}(x \mid q)$. -/
@[grind =] theorem signedContinuousQHermite_succ_succ (n : ℕ) (q x : R) :
    signedContinuousQHermite (n + 2) q x =
      2 * x * signedContinuousQHermite (n + 1) q x +
        (1 - q ^ (n + 1)) * signedContinuousQHermite n q x := by
  simp [signedContinuousQHermite_def, signedContinuousQHermitePoly_succ_succ]

/-- Imaginary-rotation identity over any commutative ring `R`: if $i^2 = -1$ in `R`, then
$H_n^{(-)}(z \mid q) = i^n H_n(-i z \mid q)$. -/
theorem signedContinuousQHermite_eq_pow_mul_continuousQHermite {i : R} (hi : i ^ 2 = -1)
    (n : ℕ) (q z : R) :
    signedContinuousQHermite n q z = i ^ n * continuousQHermite n q (-i * z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [signedContinuousQHermite_one, continuousQHermite_one, pow_one]
    have h1 : i * (2 * (-i * z)) = -(2 * z) * i ^ 2 := by ring
    rw [h1, hi]
    ring
  | more n ih0 ih1 =>
    rw [signedContinuousQHermite_succ_succ, ih1, ih0, continuousQHermite_succ_succ]
    have hi2 : i ^ (n + 2) = -i ^ n := by
      rw [pow_add, hi]; ring
    have hi_mid : 2 * z * (i ^ (n + 1) * continuousQHermite (n + 1) q (-i * z)) =
        i ^ (n + 2) * (2 * (-i * z) * continuousQHermite (n + 1) q (-i * z)) := by
      have hmul : i ^ (n + 2) * (2 * (-i * z) * continuousQHermite (n + 1) q (-i * z)) =
          -(2 * z * i ^ (n + 1) * continuousQHermite (n + 1) q (-i * z)) * i ^ 2 := by
        rw [pow_succ i (n + 1)]; ring
      rw [hmul, hi]
      ring
    linear_combination
      hi_mid + (1 - q ^ (n + 1)) * continuousQHermite n q (-i * z) * hi2

/-- Complex specialization of the imaginary-rotation identity:
$H_n^{(-)}(z \mid q) = i^n H_n(-i z \mid q)$ over $\mathbb{C}$. -/
theorem signedContinuousQHermite_complex_eq (n : ℕ) (q z : ℂ) :
    signedContinuousQHermite n q z =
      Complex.I ^ n * continuousQHermite n q (-Complex.I * z) :=
  signedContinuousQHermite_eq_pow_mul_continuousQHermite Complex.I_sq n q z

/-- Separation witness: whenever `2` is regular in `R` (in particular, over any integral domain
of characteristic $\ne 2$) and $q \ne 1$, the standard continuous $q$-Hermite polynomials do not
satisfy the signed recurrence at $n = 1$, $x = 1$. -/
theorem not_continuousQHermite_signed_recurrence_at_one {R' : Type*} [CommRing R']
    (h2 : IsRegular (2 : R')) {q : R'} (hq : q ≠ 1) :
    continuousQHermite 2 q 1 ≠
      2 * (1 : R') * continuousQHermite 1 q 1 + (1 - q ^ 1) * continuousQHermite 0 q 1 := by
  rw [continuousQHermite_two, continuousQHermite_one, continuousQHermite_zero]
  intro heq
  have hzero : (2 : R') * (1 - q) = (2 : R') * 0 := by linear_combination -heq
  exact hq (sub_eq_zero.mp (h2.left hzero)).symm

/-- Real-number specialization of the separation witness: for any real $q \ne 1$,
$H_2(1 \mid q) \ne 2 H_1(1 \mid q) + (1 - q) H_0(1 \mid q)$. -/
theorem not_continuousQHermite_signed_recurrence_at_one_real {q : ℝ} (hq : q ≠ 1) :
    continuousQHermite 2 q 1 ≠
      2 * (1 : ℝ) * continuousQHermite 1 q 1 + (1 - q ^ 1) * continuousQHermite 0 q 1 :=
  not_continuousQHermite_signed_recurrence_at_one (isRegular_iff_ne_zero.mpr two_ne_zero) hq

end SignedContinuousQHermite

/-! ### Finite Cauchy $q$-exponential vanishing identity -/

section QExpVanishing

/-- Finite Cauchy $q$-exponential vanishing identity over any commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = \delta_{n, 0}$. -/
theorem sum_neg_one_pow_qPow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k) =
      if n = 0 then 1 else 0 := by
  have h := qPochhammer_eq_sum_qBinom (1 : R) q n
  simp only [one_pow, mul_one] at h
  cases n with
  | zero =>
    simp only [↓reduceIte, TauCeti.qPochhammer_zero] at h ⊢
    exact h.symm
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      TauCeti.qPochhammer_one_left] at h ⊢
    exact h.symm

/-- $q$-factorial quotient form of finite Cauchy $q$-exponential vanishing over a field `K`:
for $[n]_q! \ne 0$, the alternating sum
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} ([k]_q!)^{-1} ([n]_q! / [n - k]_q!)$ equals
$\delta_{n, 0}$. -/
theorem sum_neg_one_pow_qPow_choose_two_div_qFactorial {K : Type*} [Field K] {q : K} {n : ℕ}
    (hqn : QAnalogue.qFactorial q n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ (k.choose 2) / QAnalogue.qFactorial q k *
          (QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - k))) =
      if n = 0 then 1 else 0 := by
  rw [← sum_neg_one_pow_qPow_choose_two_mul_qBinom q n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac := QAnalogue.qBinom_mul_qFactorial q hkn
  have hk_ne : QAnalogue.qFactorial q k ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul, mul_zero] at hfac
    exact hqn hfac.symm
  have hnk_ne : QAnalogue.qFactorial q (n - k) ≠ 0 := by
    intro hnk0
    rw [hnk0, mul_zero, mul_zero] at hfac
    exact hqn hfac.symm
  rw [← hfac]
  field_simp [hk_ne, hnk_ne]

/-- Negative sharpness witness: at $q = 2 \ne 1$ and $n = 2$, replacing the $q$-exponential
factor $q^{\binom{k}{2}} / [k]_q!$ by the ordinary factorial $1 / k!$ yields $-1 / 2 \ne 0$. -/
theorem sum_neg_one_pow_div_factorial_mul_qFactorial_witness :
    (∑ k ∈ Finset.range 3,
        (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          (QAnalogue.qFactorial (2 : ℝ) 2 / QAnalogue.qFactorial (2 : ℝ) (2 - k))) = -1 / 2 ∧
      (∑ k ∈ Finset.range 3,
        (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          (QAnalogue.qFactorial (2 : ℝ) 2 / QAnalogue.qFactorial (2 : ℝ) (2 - k))) ≠ 0 := by
  have hsum :
      (∑ k ∈ Finset.range 3,
          (-1 : ℝ) ^ k / (k.factorial : ℝ) *
            (QAnalogue.qFactorial (2 : ℝ) 2 / QAnalogue.qFactorial (2 : ℝ) (2 - k))) = -1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      QAnalogue.qFactorial_zero, QAnalogue.qFactorial_succ, QAnalogue.qInt_succ,
      QAnalogue.qInt_zero]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

end QExpVanishing

end QCalculus
