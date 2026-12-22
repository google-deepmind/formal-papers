module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import PaperLib.NumberTheory.UnitEquation.EvertsePade
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Off-Diagonal Half-Integer Hypergeometric Padé Approximants

Explicit off-diagonal `[n₁ / n₂]` integer hypergeometric Padé approximants `(padeP n₁ n₂,
padeQ n₁ n₂)` in `ℤ[X]` to `(1 - 4 X)^{1/2}`, following F. Beukers (*Acta Arith.* 38 (1981),
389–410) and L. Szalay (*Indag. Math. (N.S.)* 13(1) (2002), 131–142), with `2`-adic congruences,
order-`(n₁ + n₂ + 1)` remainder divisibility, tail-recursive evaluators, general `2`-adic square
elimination for `z^2 = 2^a + δ 2^b + 1`, dyadic `2`-valuation invariance, and uniform archimedean
bounds for `[3m / m]` approximants at `|y| = 2^{b - 2}` (`b ≥ 8`).

## Main declarations

- `HalfIntegerPade.halfPoch`, `HalfIntegerPade.padePCoeff`, `HalfIntegerPade.padeQCoeff`,
  `HalfIntegerPade.padeP`, `HalfIntegerPade.padeQ`: Pochhammer numbers and Padé polynomials.
- `HalfIntegerPade.two_pow_sub_one_dvd_padeQ_sub_choose`, `HalfIntegerPade.pade_X_pow_dvd`,
  `HalfIntegerPade.pow_dvd_eval_pade_rem`: `2`-adic congruence and remainder divisibility.
- `HalfIntegerPade.evalPFast`, `HalfIntegerPade.evalPFast_eq`, `HalfIntegerPade.evalQFast`,
  `HalfIntegerPade.evalQFast_eq`, `HalfIntegerPade.absSumPFast`, `HalfIntegerPade.absSumPFast_eq`,
  `HalfIntegerPade.absSumQFast`, `HalfIntegerPade.absSumQFast_eq`,
  `HalfIntegerPade.natAbs_eval_padeP_mul_le`, `HalfIntegerPade.natAbs_eval_padeQ_mul_le`:
  computable evaluators and scaled coefficient-sum bounds.
- `HalfIntegerPade.trinomial_sq_elim_of_pade_bounds`,
  `HalfIntegerPade.factorization_two_choose_two_pow_mul`, `HalfIntegerPade.abs_evalQ_le`,
  `HalfIntegerPade.nine_mul_sq_eval_padeQ_three_mul_lt`,
  `HalfIntegerPade.natAbs_eval_padeP_three_mul_lt`: `2`-adic elimination, dyadic valuation
  invariance, and uniform archimedean `[3m / m]` bounds.

## References

* Xuda Ye, *Classification of the Orbits of Three Quadratic Collatz-type Maps*, arXiv:2610.10660
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HalfIntegerPade

open Finset TauCeti.EvertsePade

private lemma finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R)
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### Part 1: Scaled Half-Integer Pochhammer Numbers and Parity -/

/-- Scaled half-integer falling factorial computing `4^k * C(z / 2, k)` for odd integers `z`. -/
def halfPoch (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (halfPoch z k * 2 * (z - 2 * k)) / (k + 1)

/-- Base evaluation `halfPoch z 0 = 1`. -/
@[simp] lemma halfPoch_zero (z : ℤ) : halfPoch z 0 = 1 := by rfl

/-- Recursive step for `halfPoch z (k + 1)`. -/
@[simp] lemma halfPoch_succ (z : ℤ) (k : ℕ) :
    halfPoch z (k + 1) = (halfPoch z k * 2 * (z - 2 * k)) / (k + 1) := by rfl

private lemma four_pow_ratChoose_neg_half :
    ∀ j : ℕ, (-4 : ℚ) ^ j * ratChoose (-1 / 2 : ℚ) j = (Nat.choose (2 * j) j : ℚ)
  | 0 => by simp
  | j + 1 => by
      have hj1 : (j + 1 : ℚ) ≠ 0 := by positivity
      have hch : Nat.choose (2 * (j + 1)) (j + 1) * (j + 1) =
          2 * (2 * j + 1) * Nat.choose (2 * j) j := by
        have h1 := Nat.add_one_mul_choose_eq (2 * j + 1) j
        have h2 := Nat.add_one_mul_choose_eq (2 * j) j
        have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
          rw [← Nat.choose_symm (by omega : j + 1 ≤ 2 * j + 1),
            show 2 * j + 1 - (j + 1) = j by omega]
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, ← h1]; nlinarith [hsym, h2]
      have hchQ : (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) * (j + 1 : ℚ) =
          2 * (2 * (j : ℚ) + 1) * (Nat.choose (2 * j) j : ℚ) := by exact_mod_cast hch
      rw [pow_succ, ratChoose_succ]
      calc (-4 : ℚ) ^ j * (-4 : ℚ) * (ratChoose (-1 / 2 : ℚ) j * (-1 / 2 - (j : ℚ)) / (j + 1 : ℚ))
          = ((Nat.choose (2 * j) j : ℚ) * (2 * (2 * (j : ℚ) + 1))) / (j + 1 : ℚ) := by
            rw [show (-4 : ℚ) ^ j * (-4 : ℚ) *
                (ratChoose (-1 / 2 : ℚ) j * (-1 / 2 - (j : ℚ)) / (j + 1 : ℚ)) =
              ((-4 : ℚ) ^ j * ratChoose (-1 / 2 : ℚ) j) *
                (2 * (2 * (j : ℚ) + 1) / (j + 1 : ℚ)) by field_simp [hj1]; ring,
              four_pow_ratChoose_neg_half j]; ring
        _ = (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) := by rw [div_eq_iff hj1]; linarith

private lemma exists_int_four_pow_ratChoose_nat_add_half (a k : ℕ) :
    ∃ m : ℤ, (m : ℚ) = (4 : ℚ) ^ k * ratChoose ((a : ℚ) + 1 / 2) k ∧ (1 ≤ k → (2 : ℤ) ∣ m) := by
  let m : ℤ := ∑ j ∈ range (k + 1), (4 : ℤ) ^ j * (Nat.choose (a + 1) j : ℤ) *
    (-1 : ℤ) ^ (k - j) * (Nat.choose (2 * (k - j)) (k - j) : ℤ)
  have hsum : (4 : ℚ) ^ k * ratChoose ((a : ℚ) + 1 / 2) k = (m : ℚ) := by
    rw [show (a : ℚ) + 1 / 2 = ((a + 1 : ℕ) : ℚ) + (-1 / 2 : ℚ) by push_cast; ring,
      ← ratChoose_add, Finset.mul_sum]
    simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (4 : ℚ) ^ k = (4 : ℚ) ^ j * ((-1 : ℚ) ^ (k - j) * (-4 : ℚ) ^ (k - j)) := by
      rw [← mul_pow, show (-1 : ℚ) * (-4 : ℚ) = 4 by norm_num, ← pow_add, Nat.add_sub_cancel' hjk]
    rw [ratChoose_natCast, hpow,
      show (4 : ℚ) ^ j * ((-1 : ℚ) ^ (k - j) * (-4 : ℚ) ^ (k - j)) *
          ((Nat.choose (a + 1) j : ℚ) * ratChoose (-1 / 2 : ℚ) (k - j)) =
        (4 : ℚ) ^ j * (Nat.choose (a + 1) j : ℚ) * (-1 : ℚ) ^ (k - j) *
          ((-4 : ℚ) ^ (k - j) * ratChoose (-1 / 2 : ℚ) (k - j)) by ring,
      four_pow_ratChoose_neg_half]
  refine ⟨m, hsum.symm, fun hk ↦ Finset.dvd_sum fun j _ ↦ ?_⟩
  rcases j with _ | j
  · simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have h1 := Nat.choose_succ_succ (2 * k - 1) (k - 1)
    have hsym : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k - 1), show 2 * k - 1 - k = k - 1 by omega]
    rw [show (2 * k - 1).succ = 2 * k by omega, show (k - 1).succ = k by omega, ← hsym] at h1
    rcases (⟨(2 * k - 1).choose (k - 1), by omega⟩ : 2 ∣ Nat.choose (2 * k) k) with ⟨c, hc⟩
    exact ⟨(-1 : ℤ) ^ k * (c : ℤ), by rw [hc]; push_cast; ring⟩
  · have h4 := dvd_trans (by decide : (2 : ℤ) ∣ 4) (dvd_pow_self 4 (by omega : j + 1 ≠ 0))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _) _

private lemma halfPoch_eq_ratChoose (a : ℕ) :
    ∀ k : ℕ, (halfPoch (2 * (a : ℤ) + 1) k : ℚ) = (4 : ℚ) ^ k * ratChoose ((a : ℚ) + 1 / 2) k
  | 0 => by simp
  | k + 1 => by
      obtain ⟨m, hm, _⟩ := exists_int_four_pow_ratChoose_nat_add_half a (k + 1)
      have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
      have hrecQ : (m : ℚ) * ((k : ℚ) + 1) =
          (halfPoch (2 * (a : ℤ) + 1) k : ℚ) * 2 * (2 * (a : ℚ) + 1 - 2 * (k : ℚ)) := by
        rw [hm, pow_succ, ratChoose_succ, halfPoch_eq_ratChoose a k]; field_simp [hk1]; ring
      have hrecZ : m * ((k : ℤ) + 1) =
          halfPoch (2 * (a : ℤ) + 1) k * 2 * (2 * (a : ℤ) + 1 - 2 * (k : ℤ)) := by
        exact_mod_cast hrecQ
      rw [halfPoch_succ, ← hrecZ, Int.mul_ediv_cancel m (by omega), hm]

private lemma two_dvd_halfPoch {a k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ∣ halfPoch (2 * (a : ℤ) + 1) k := by
  obtain ⟨m, hm, hd⟩ := exists_int_four_pow_ratChoose_nat_add_half a k
  exact (by exact_mod_cast (halfPoch_eq_ratChoose a k).trans hm.symm :
    halfPoch (2 * (a : ℤ) + 1) k = m) ▸ hd hk

/-! ### Part 2: Off-Diagonal Padé Polynomials and Order-`(n₁ + n₂ + 1)` Remainder -/

/-- Degree-`k` integer coefficient of the `[n₁ / n₂]` Padé numerator `padeP n₁ n₂`. -/
def padePCoeff (n1 n2 k : ℕ) : ℤ :=
  (-1) ^ k * halfPoch (2 * (n2 : ℤ) + 1) k * (Nat.choose (n1 + n2 - k) (n1 - k) : ℤ)

/-- Unfolding equation for `padePCoeff`. -/
lemma padePCoeff_def (n1 n2 k : ℕ) : padePCoeff n1 n2 k =
    (-1) ^ k * halfPoch (2 * (n2 : ℤ) + 1) k * (Nat.choose (n1 + n2 - k) (n1 - k) : ℤ) := by rfl

/-- Degree-`k` integer coefficient of the `[n₁ / n₂]` Padé denominator `padeQ n₁ n₂`. -/
def padeQCoeff (n1 n2 k : ℕ) : ℤ :=
  (-1) ^ k * halfPoch (2 * (n1 : ℤ) - 1) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℤ)

/-- Unfolding equation for `padeQCoeff`. -/
lemma padeQCoeff_def (n1 n2 k : ℕ) : padeQCoeff n1 n2 k =
    (-1) ^ k * halfPoch (2 * (n1 : ℤ) - 1) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℤ) := by rfl

/-- Numerator polynomial `P_{n₁, n₂}(X) ∈ ℤ[X]` of the `[n₁ / n₂]` Padé approximant. -/
noncomputable def padeP (n1 n2 : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n1 + 1), Polynomial.C (padePCoeff n1 n2 k) * Polynomial.X ^ k

/-- Unfolding equation for `padeP`. -/
lemma padeP_def (n1 n2 : ℕ) : padeP n1 n2 =
    ∑ k ∈ range (n1 + 1), Polynomial.C (padePCoeff n1 n2 k) * Polynomial.X ^ k := by rfl

/-- Denominator polynomial `Q_{n₁, n₂}(X) ∈ ℤ[X]` of the `[n₁ / n₂]` Padé approximant. -/
noncomputable def padeQ (n1 n2 : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n2 + 1), Polynomial.C (padeQCoeff n1 n2 k) * Polynomial.X ^ k

/-- Unfolding equation for `padeQ`. -/
lemma padeQ_def (n1 n2 : ℕ) : padeQ n1 n2 =
    ∑ k ∈ range (n2 + 1), Polynomial.C (padeQCoeff n1 n2 k) * Polynomial.X ^ k := by rfl

/-- Whenever `1 ≤ n₁` and `2^k ∣ y`, `Q_{n₁, n₂}(y) ≡ C(n₁ + n₂, n₂) (mod 2^{k + 1})`. -/
theorem two_pow_sub_one_dvd_padeQ_sub_choose {n1 n2 k : ℕ} (hn1 : 1 ≤ n1) {y : ℤ}
    (hy : (2 : ℤ) ^ k ∣ y) :
    (2 : ℤ) ^ (k + 1) ∣ (padeQ n1 n2).eval y - (Nat.choose (n1 + n2) n2 : ℤ) := by
  rw [padeQ, eval_finset_sum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_range_succ', show padeQCoeff n1 n2 0 * y ^ 0 = (Nat.choose (n1 + n2) n2 : ℤ) by
    simp [padeQCoeff], add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hp_dvd : (2 : ℤ) ∣ halfPoch (2 * (n1 : ℤ) - 1) (j + 1) := by
    rw [show 2 * (n1 : ℤ) - 1 = 2 * ((n1 - 1 : ℕ) : ℤ) + 1 by omega]
    exact two_dvd_halfPoch (by omega)
  rcases (show (2 : ℤ) ^ (k + 1) ∣ y ^ (j + 1) * halfPoch (2 * (n1 : ℤ) - 1) (j + 1) by
    rw [pow_succ]; exact mul_dvd_mul (dvd_trans hy (dvd_pow_self y (Nat.succ_ne_zero j))) hp_dvd)
    with ⟨c, hc⟩
  refine ⟨(-1 : ℤ) ^ (j + 1) * (Nat.choose (n1 + n2 - (j + 1)) (n2 - (j + 1)) : ℤ) * c, ?_⟩
  rw [padeQCoeff]
  linear_combination (-1 : ℤ) ^ (j + 1) * (Nat.choose (n1 + n2 - (j + 1)) (n2 - (j + 1)) : ℤ) * hc

private lemma coeff_one_add_X_pow {R : Type*} [CommSemiring R] (r m : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ m).coeff r = (Nat.choose m r : R) := by
  rw [add_comm, add_pow, finset_sum_coeff]
  simp_rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ _),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (m + 1)) r]; by_cases hrm : r ≤ m
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)]
  · simp [show r ∉ range (m + 1) from fun hc ↦ hrm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
      Nat.choose_eq_zero_of_lt (by omega : m < r)]

private lemma sum_range_eq_min {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : ℕ → M)
    (h : ∀ k, min a b < k → k ≤ a → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (min a b + 1), f k :=
  (Finset.sum_subset_zero_on_sdiff
    (fun _ hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
    (fun k hk ↦ h k (by have := Finset.mem_sdiff.mp hk; simp only [mem_range] at this; omega)
      (by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1; omega))
    (fun _ _ ↦ rfl)).symm

private lemma sum_range_eq_of_zero {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : ℕ → M)
    (ha : ∀ k, b < k → k ≤ a → f k = 0) (hb : ∀ k, a < k → k ≤ b → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (b + 1), f k := by
  rw [sum_range_eq_min (a := a) (b := b) f fun k h1 h2 ↦ ha k (by omega) h2,
    sum_range_eq_min (a := b) (b := a) f fun k h1 h2 ↦ hb k (by omega) h2, min_comm]

private lemma pade_two_way_poly_offdiag (n1 n2 a b : ℕ) (hab : a + b = n1 + n2) :
    (1 + Polynomial.X) ^ a * ∑ k ∈ range (n2 + 1),
        Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ)) *
          Polynomial.X ^ k =
    (1 + Polynomial.X) ^ n2 * ∑ m ∈ range (n1 + 1),
        Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ)) *
          Polynomial.X ^ m := by
  let Z : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let F : Polynomial (Polynomial ℚ) :=
    (1 + Polynomial.X) ^ a * (1 + Z) ^ a * (1 + Polynomial.X + Z) ^ b
  have hway1 : F.coeff n1 = (1 + Polynomial.X) ^ a * ∑ k ∈ range (n2 + 1),
      Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ)) *
        Polynomial.X ^ k := by
    have hF1 : F = (1 + Z) ^ a * ∑ k ∈ range (b + 1),
        Polynomial.C (Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k) *
          (1 + Polynomial.X) ^ (n1 + n2 - k) := by
      have h1 : (1 + Polynomial.X + Z) ^ b = ∑ k ∈ range (b + 1), Z ^ k *
          (1 + Polynomial.X) ^ (b - k) * (Nat.choose b k : Polynomial (Polynomial ℚ)) := by
        simpa [add_comm] using add_pow Z (1 + Polynomial.X) b
      rw [show F = (1 + Z) ^ a * ((1 + Polynomial.X) ^ a * (1 + Polynomial.X + Z) ^ b) by
        simp only [F]; ring, h1, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show Z ^ k = Polynomial.C (Polynomial.X ^ k) by simp [Z],
        show (Nat.choose b k : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (Nat.choose b k : ℚ)) by simp,
        ← show a + (b - k) = n1 + n2 - k by omega, pow_add, Polynomial.C_mul]; ring
    rw [hF1, show (1 + Z) ^ a = Polynomial.C ((1 + Polynomial.X) ^ a) by simp [Z],
      Polynomial.coeff_C_mul, finset_sum_coeff]
    congr 1; simp_rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow]
    have hteq (k : ℕ) : Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k *
        (Nat.choose (n1 + n2 - k) n1 : Polynomial ℚ) =
        Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (n1 + n2 - k) n1 : ℚ)) *
          Polynomial.X ^ k := by rw [← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
    simp_rw [hteq]
    rw [sum_range_eq_of_zero (a := b) (b := n2) _
      (fun k hk _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : n1 + n2 - k < n1)])
      (fun k hk _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : b < k)])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Nat.choose_symm (by omega : n1 ≤ n1 + n2 - k), show n1 + n2 - k - n1 = n2 - k by omega]
  have hway2 : F.coeff n1 = (1 + Polynomial.X) ^ n2 * ∑ m ∈ range (n1 + 1),
      Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ)) *
        Polynomial.X ^ m := by
    have hF2 : F = ∑ m ∈ range (a + 1),
        Polynomial.C (Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m) *
          (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (n1 + n2 - m)) := by
      rw [show F = (Polynomial.X * Z + (1 + Polynomial.X + Z)) ^ a * (1 + Polynomial.X + Z) ^ b by
        simp only [F]; rw [← mul_pow]; congr 2; ring, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show (Polynomial.X * Z) ^ m = Polynomial.C (Polynomial.X ^ m) * Polynomial.X ^ m by
          rw [mul_pow]; simp [Z, mul_comm],
        show (Nat.choose a m : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (Nat.choose a m : ℚ)) by simp,
        show 1 + Polynomial.X + Z = Polynomial.X + (1 + Z) by ring,
        ← show a - m + b = n1 + n2 - m by omega, pow_add, Polynomial.C_mul]; ring
    have hshift (m : ℕ) (hm : m ≤ n1) :
        ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ m *
          (Polynomial.X + (1 + Z)) ^ (n1 + n2 - m)).coeff n1 =
          Polynomial.C (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ) * (1 + Polynomial.X) ^ n2 := by
      rw [Polynomial.coeff_X_pow_mul']; simp only [hm, ↓reduceIte]; rw [add_pow, finset_sum_coeff]
      have hterm (k : ℕ) : ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ k *
          (1 + Z) ^ (n1 + n2 - m - k) *
          (Nat.choose (n1 + n2 - m) k : Polynomial (Polynomial ℚ))).coeff (n1 - m) =
            if n1 - m = k then (1 + Polynomial.X) ^ (n1 + n2 - m - k) *
              Polynomial.C (Nat.choose (n1 + n2 - m) k : ℚ) else 0 := by
        rw [show (1 + Z) ^ (n1 + n2 - m - k) =
            Polynomial.C ((1 + Polynomial.X) ^ (n1 + n2 - m - k)) by simp [Z],
          show (Nat.choose (n1 + n2 - m) k : Polynomial (Polynomial ℚ)) =
            Polynomial.C (Polynomial.C (Nat.choose (n1 + n2 - m) k : ℚ)) by simp,
          mul_assoc, ← Polynomial.C_mul, mul_comm, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm]; rw [Finset.sum_ite_eq (range (n1 + n2 - m + 1)) (n1 - m)]
      simp only [Finset.mem_range.mpr (by omega : n1 - m < n1 + n2 - m + 1), ↓reduceIte,
        show n1 + n2 - m - (n1 - m) = n2 by omega]; ring
    rw [hF2, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul]; rw [Finset.mul_sum,
      sum_range_eq_min (a := a) (b := n1) _ fun m hm _ ↦ by
        rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ m ≤ n1 by omega],
      sum_range_eq_min (a := n1) (b := a) _ fun m hm _ ↦ by
        simp [Nat.choose_eq_zero_of_lt (by omega : a < m)], min_comm n1 a]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hshift m (by have := Finset.mem_range.mp hm; omega), Polynomial.C_mul]; ring
  exact hway1.symm.trans hway2

private noncomputable def binomSeries (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ratChoose α n

private lemma binomSeries_mul (α β : ℚ) :
    binomSeries α * binomSeries β = binomSeries (α + β) := by
  ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries α) * PowerSeries.coeff j (binomSeries β))]
  simpa [binomSeries] using ratChoose_add α β n

private lemma pade_binom_identity_offdiag_nat (n1 n2 n a : ℕ) (ha : a ≤ n1 + n2) :
    ∑ k ∈ range (n2 + 1), (if k ≤ n then
        ratChoose ((a : ℚ) - (n2 : ℚ)) (n - k) * ratChoose ((n1 + n2 - a : ℕ) : ℚ) k *
          (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0) =
    if n ≤ n1 then ratChoose (a : ℚ) n * (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0 := by
  set b : ℕ := n1 + n2 - a
  let P (c len : ℕ) (flag : Bool) : Polynomial ℚ := ∑ j ∈ range (len + 1),
    Polynomial.C ((Nat.choose c j : ℚ) * (if flag then (Nat.choose (n1 + n2 - j) (n1 - j) : ℚ)
      else (Nat.choose (n1 + n2 - j) (n2 - j) : ℚ))) * Polynomial.X ^ j
  have hpow (m : ℕ) : (((1 + Polynomial.X : Polynomial ℚ) ^ m : Polynomial ℚ) : PowerSeries ℚ) =
      binomSeries (m : ℚ) := by
    ext k; rw [Polynomial.coeff_coe, coeff_one_add_X_pow, binomSeries, PowerSeries.coeff_mk,
      ratChoose_natCast]
  have heq_ps : binomSeries ((a : ℚ) - n2) * (P b n2 false : PowerSeries ℚ) =
      (P a n1 true : PowerSeries ℚ) := by
    have hlift := congrArg (fun p : Polynomial ℚ ↦ binomSeries (-(n2 : ℚ)) * (p : PowerSeries ℚ))
      (pade_two_way_poly_offdiag n1 n2 a b (Nat.add_sub_cancel' ha))
    simp only [Polynomial.coe_mul, ← mul_assoc] at hlift
    rw [hpow a, hpow n2, binomSeries_mul, binomSeries_mul,
      show -(n2 : ℚ) + (a : ℚ) = (a : ℚ) - (n2 : ℚ) by ring,
      show -(n2 : ℚ) + (n2 : ℚ) = 0 by ring,
      show binomSeries 0 = 1 by simpa using (hpow 0).symm, one_mul] at hlift
    simpa [P] using hlift
  have hsc (c len : ℕ) (flag : Bool) (m : ℕ) :
      PowerSeries.coeff m (P c len flag : PowerSeries ℚ) = if m ≤ len then
        ratChoose (c : ℚ) m * (if flag then (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ)
          else (Nat.choose (n1 + n2 - m) (n2 - m) : ℚ)) else 0 := by
    rw [Polynomial.coeff_coe, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (len + 1)) m]
    by_cases hm : m ≤ len
    · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm, ratChoose_natCast]
    · simp [hm, show m ∉ range (len + 1) from
        fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  have hcoeff := congrArg (PowerSeries.coeff n) heq_ps
  rw [PowerSeries.coeff_mul, hsc a n1 true n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries ((a : ℚ) - (n2 : ℚ))) *
      PowerSeries.coeff j (P b n2 false : PowerSeries ℚ)), ← Finset.sum_range_reflect] at hcoeff
  simp only [↓reduceIte] at hcoeff; rw [← hcoeff]
  have hrefl : ∑ j ∈ range (n + 1),
      PowerSeries.coeff (n + 1 - 1 - j) (binomSeries ((a : ℚ) - (n2 : ℚ))) *
        PowerSeries.coeff (n - (n + 1 - 1 - j)) (P b n2 false : PowerSeries ℚ) =
      ∑ k ∈ range (n + 1), ratChoose ((a : ℚ) - (n2 : ℚ)) (n - k) *
        (if k ≤ n2 then ratChoose (b : ℚ) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn, binomSeries,
        PowerSeries.coeff_mk, hsc b n2 false j]; simp
  rw [hrefl, sum_range_eq_min (a := n2) (b := n) _ fun k hk _ ↦ by simp [show ¬ k ≤ n by omega],
    sum_range_eq_min (a := n) (b := n2) _ fun k hk _ ↦ by simp [show ¬ k ≤ n2 by omega],
    min_comm n n2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : k ≤ n2 := by have := Finset.mem_range.mp hk; omega
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  simp only [hk2, hkn, ↓reduceIte]; ring

private noncomputable def polyChoose : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => Polynomial.C ((n + 1 : ℚ)⁻¹) * (polyChoose n * (Polynomial.X - Polynomial.C (n : ℚ)))

private lemma polyChoose_eval (α : ℚ) : ∀ n : ℕ, (polyChoose n).eval α = ratChoose α n
  | 0 => by simp [polyChoose]
  | n + 1 => by simp only [polyChoose, ratChoose_succ, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, polyChoose_eval α n]; ring

private lemma natDegree_polyChoose_le : ∀ n : ℕ, (polyChoose n).natDegree ≤ n
  | 0 => by simp [polyChoose]
  | n + 1 => (Polynomial.natDegree_C_mul_le _ _).trans <| Polynomial.natDegree_mul_le.trans <|
      Nat.add_le_add (natDegree_polyChoose_le n)
        ((Polynomial.natDegree_sub_le _ _).trans (by simp))

private lemma pade_binom_identity_offdiag (α : ℚ) (n1 n2 n : ℕ) (hn : n ≤ n1 + n2) :
    ∑ k ∈ range (n2 + 1), (if k ≤ n then
        ratChoose (α - (n2 : ℚ)) (n - k) * ratChoose (((n1 + n2 : ℕ) : ℚ) - α) k *
          (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0) =
    if n ≤ n1 then ratChoose α n * (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0 := by
  let lhsP : Polynomial ℚ := ∑ k ∈ range (n2 + 1), if k ≤ n then
    (polyChoose (n - k)).comp (Polynomial.X - Polynomial.C (n2 : ℚ)) *
    (polyChoose k).comp (Polynomial.C ((n1 + n2 : ℕ) : ℚ) - Polynomial.X) *
    Polynomial.C (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0
  let rhsP : Polynomial ℚ :=
    if n ≤ n1 then polyChoose n * Polynomial.C (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0
  let D : Polynomial ℚ := lhsP - rhsP
  have heval (x : ℚ) : D.eval x =
      (∑ k ∈ range (n2 + 1), (if k ≤ n then ratChoose (x - (n2 : ℚ)) (n - k) *
        ratChoose (((n1 + n2 : ℕ) : ℚ) - x) k * (Nat.choose (n1 + n2 - k) (n2 - k) : ℚ) else 0)) -
      (if n ≤ n1 then ratChoose x n * (Nat.choose (n1 + n2 - n) (n1 - n) : ℚ) else 0) := by
    simp only [D, lhsP, rhsP, Polynomial.eval_sub, eval_finset_sum]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by by_cases hkn : k ≤ n <;> simp [hkn, polyChoose_eval]
    · by_cases hnn : n ≤ n1 <;> simp [hnn, polyChoose_eval]
  have hdeg_comp (m : ℕ) (q : Polynomial ℚ) (hq : q.natDegree ≤ 1) :
      ((polyChoose m).comp q).natDegree ≤ m := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul (natDegree_polyChoose_le m) hq).trans_eq (mul_one m)
  have hdeg_D : D.natDegree ≤ n1 + n2 := by
    refine ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)).trans hn
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
      dsimp only [Function.comp_apply]; split_ifs with hkn
      · have h1 := hdeg_comp (n - k) (Polynomial.X - Polynomial.C (n2 : ℚ))
          ((Polynomial.natDegree_sub_le _ _).trans (by simp))
        have h2 := hdeg_comp k (Polynomial.C ((n1 + n2 : ℕ) : ℚ) - Polynomial.X)
          ((Polynomial.natDegree_sub_le _ _).trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; decide))
        exact (Polynomial.natDegree_mul_C_le _ _).trans
          (Polynomial.natDegree_mul_le.trans (by omega))
      · simp
    · dsimp only [rhsP]; split_ifs
      · exact (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_polyChoose_le n)
      · simp
  have hD_zero : D = 0 := by
    by_contra hne
    let pts : Finset ℚ := (range (n1 + n2 + 1)).image (fun a : ℕ ↦ (a : ℚ))
    have hcard : pts.card = n1 + n2 + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by exact_mod_cast hab)]
      exact Finset.card_range _
    have hsub : pts.val ⊆ D.roots := fun x hx ↦ by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      have ha' : a ≤ n1 + n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [heval, show ((n1 + n2 : ℕ) : ℚ) - (a : ℚ) = ((n1 + n2 - a : ℕ) : ℚ) by
        rw [Nat.cast_sub ha']]
      exact sub_eq_zero.mpr (pade_binom_identity_offdiag_nat n1 n2 n a ha')
    have hle : pts.card ≤ D.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hbound := Polynomial.card_roots' D; omega
  have h0 := congrArg (Polynomial.eval α) hD_zero
  rw [heval, Polynomial.eval_zero, sub_eq_zero] at h0; exact h0

/-- Exact order-`(n₁ + n₂ + 1)` algebraic Padé remainder divisibility in `ℤ[X]`. -/
theorem pade_X_pow_dvd (n1 n2 : ℕ) (hn1 : 1 ≤ n1) :
    (Polynomial.X ^ (n1 + n2 + 1) : Polynomial ℤ) ∣
      padeP n1 n2 ^ 2 - (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2 := by
  rw [Polynomial.X_pow_dvd_iff]; intro n hn
  let Pq : Polynomial ℚ := (padeP n1 n2).map (Int.castRingHom ℚ)
  let Qq : Polynomial ℚ := (padeQ n1 n2).map (Int.castRingHom ℚ)
  let Sq : Polynomial ℚ := ∑ j ∈ range (n1 + n2 + 1),
    Polynomial.C ((-4 : ℚ) ^ j * ratChoose (1 / 2 : ℚ) j) * Polynomial.X ^ j
  have hm4 (m : ℕ) : (-4 : ℚ) ^ m = (-1 : ℚ) ^ m * (4 : ℚ) ^ m := by rw [← mul_pow]; norm_num
  have hPq_coeff (m : ℕ) : Pq.coeff m = if m ≤ n1 then (-4 : ℚ) ^ m *
      ratChoose ((n2 : ℚ) + 1 / 2) m * (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ) else 0 := by
    rw [Polynomial.coeff_map, padeP, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (n1 + 1)) m]; by_cases hm : m ≤ n1
    · simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm, ↓reduceIte, padePCoeff,
        eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        halfPoch_eq_ratChoose, hm4]; ring
    · simp [hm, show m ∉ range (n1 + 1) from
        fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  have hQq_coeff (m : ℕ) : Qq.coeff m = if m ≤ n2 then (-4 : ℚ) ^ m *
      ratChoose ((n1 : ℚ) - 1 / 2) m * (Nat.choose (n1 + n2 - m) (n2 - m) : ℚ) else 0 := by
    rw [Polynomial.coeff_map, padeQ, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (n2 + 1)) m]; by_cases hm : m ≤ n2
    · have hp := halfPoch_eq_ratChoose (n1 - 1) m
      rw [show 2 * ((n1 - 1 : ℕ) : ℤ) + 1 = 2 * (n1 : ℤ) - 1 by omega,
        show ((n1 - 1 : ℕ) : ℚ) + 1 / 2 = (n1 : ℚ) - 1 / 2 by
          rw [Nat.cast_sub hn1]; push_cast; ring] at hp
      simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm, ↓reduceIte, padeQCoeff,
        eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        hp, hm4]; ring
    · simp [hm, show m ∉ range (n2 + 1) from
        fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  have hSq_coeff (m : ℕ) (hm : m ≤ n1 + n2) :
      Sq.coeff m = (-4 : ℚ) ^ m * ratChoose (1 / 2 : ℚ) m := by
    rw [finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (n1 + n2 + 1)) m]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm)]
  have hP_sub_SQ (m : ℕ) (hm : m ≤ n1 + n2) : (Pq - Sq * Qq).coeff m = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Sq.coeff i * Qq.coeff j), ← Finset.sum_range_reflect]
    have hid' := congrArg ((-4 : ℚ) ^ m * ·)
      (pade_binom_identity_offdiag ((n2 : ℚ) + 1 / 2) n1 n2 m hm)
    rw [Finset.mul_sum] at hid'
    have hlhs : ∑ j ∈ range (m + 1), Sq.coeff (m + 1 - 1 - j) * Qq.coeff (m - (m + 1 - 1 - j)) =
        ∑ i ∈ range (n2 + 1), (-4 : ℚ) ^ m * (if i ≤ m then
          ratChoose ((n2 : ℚ) + 1 / 2 - (n2 : ℚ)) (m - i) *
            ratChoose (((n1 + n2 : ℕ) : ℚ) - ((n2 : ℚ) + 1 / 2)) i *
            (Nat.choose (n1 + n2 - i) (n2 - i) : ℚ) else 0) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm],
        sum_range_eq_min (a := m) (b := n2) _ fun k hk _ ↦ by
          simp [hQq_coeff k, show ¬ k ≤ n2 by omega],
        sum_range_eq_min (a := n2) (b := m) _ fun k hk _ ↦ by simp [show ¬ k ≤ m by omega],
        min_comm m n2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hkn2 : k ≤ n2 := by have := Finset.mem_range.mp hk; omega
      rw [hSq_coeff (m - k) (by omega), hQq_coeff k]; simp only [hkn2, hkm, ↓reduceIte]
      rw [show (n2 : ℚ) + 1 / 2 - (n2 : ℚ) = 1 / 2 by ring,
        show ((n1 + n2 : ℕ) : ℚ) - ((n2 : ℚ) + 1 / 2) = (n1 : ℚ) - 1 / 2 by push_cast; ring,
        show (-4 : ℚ) ^ m = (-4 : ℚ) ^ (m - k) * (-4 : ℚ) ^ k by
          rw [← pow_add, Nat.sub_add_cancel hkm]]; ring
    have hrhs : Pq.coeff m = (-4 : ℚ) ^ m * (if m ≤ n1 then ratChoose ((n2 : ℚ) + 1 / 2) m *
        (Nat.choose (n1 + n2 - m) (n1 - m) : ℚ) else 0) := by rw [hPq_coeff m]; split_ifs <;> ring
    change Pq.coeff m -
      ∑ j ∈ range (m + 1), Sq.coeff (m + 1 - 1 - j) * Qq.coeff (m - (m + 1 - 1 - j)) = 0
    rw [hlhs, hid', ← hrhs, sub_self]
  have hSq_sq (m : ℕ) (hm : m ≤ n1 + n2) :
      (Sq ^ 2 - (1 - 4 * Polynomial.X : Polynomial ℚ)).coeff m = 0 := by
    rw [sq, Polynomial.coeff_sub, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Sq.coeff i * Sq.coeff j)]
    have hsum : ∑ i ∈ range (m + 1), Sq.coeff i * Sq.coeff (m - i) =
        (-4 : ℚ) ^ m * ratChoose 1 m := by
      rw [show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, ← ratChoose_add (1 / 2 : ℚ) (1 / 2 : ℚ) m,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hSq_coeff i (by omega), hSq_coeff (m - i) (by omega),
        show (-4 : ℚ) ^ m = (-4 : ℚ) ^ i * (-4 : ℚ) ^ (m - i) by
          rw [← pow_add, Nat.add_sub_cancel' him]]; ring
    rw [hsum, show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, ratChoose_natCast,
      show (1 - 4 * Polynomial.X : Polynomial ℚ) =
        Polynomial.C 1 - Polynomial.C 4 * Polynomial.X by simp [Polynomial.C_ofNat]]
    rcases m with _ | _ | m <;>
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    · norm_num
    · norm_num
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
  have hQ_coeff_zero : (Pq ^ 2 - (1 - 4 * Polynomial.X) * Qq ^ 2).coeff n = 0 := by
    rw [show Pq ^ 2 - (1 - 4 * Polynomial.X) * Qq ^ 2 =
        (Pq - Sq * Qq) * (Pq + Sq * Qq) + (Sq ^ 2 - (1 - 4 * Polynomial.X)) * Qq ^ 2 by ring,
      Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hP_sub_SQ x.1 (by have := Finset.mem_antidiagonal.mp hx; omega), zero_mul],
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hSq_sq x.1 (by have := Finset.mem_antidiagonal.mp hx; omega), zero_mul], zero_add]
  have hcast : (((padeP n1 n2 ^ 2 -
      (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2).coeff n : ℤ) : ℚ) = 0 := by
    rw [← hQ_coeff_zero, show Pq ^ 2 - (1 - 4 * Polynomial.X) * Qq ^ 2 =
      (padeP n1 n2 ^ 2 - (1 - 4 * Polynomial.X) * padeQ n1 n2 ^ 2).map (Int.castRingHom ℚ) by
      simp [Pq, Qq], Polynomial.coeff_map, eq_intCast]
  exact_mod_cast hcast

/-- Integer evaluation corollary of `pade_X_pow_dvd` for `1 ≤ n₁` and `y : ℤ`. -/
theorem pow_dvd_eval_pade_rem {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (y : ℤ) :
    y ^ (n1 + n2 + 1) ∣
      ((padeP n1 n2).eval y) ^ 2 - (1 - 4 * y) * ((padeQ n1 n2).eval y) ^ 2 := by
  rcases pade_X_pow_dvd n1 n2 hn1 with ⟨R, hR⟩
  have hev := congrArg (Polynomial.eval y) hR
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_X] at hev; exact ⟨R.eval y, hev⟩

/-! ### Part 3: Fast Computable Evaluators and Scaled Coefficient-Sum Bounds -/

private lemma neg_one_pow_eq_ite (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [show (m + m) % 2 = 0 by omega, Even.neg_one_pow ⟨m, rfl⟩]
  · simp [show (2 * m + 1) % 2 = 1 by omega, Odd.neg_one_pow ⟨m, rfl⟩]

private lemma choose_step_div {nA nB k : ℕ} (hk : k < nA) :
    (Nat.choose (nA + nB - k) (nA - k) * (nA - k)) / (nA + nB - k) =
      Nat.choose (nA + nB - (k + 1)) (nA - (k + 1)) := by
  have h1 := Nat.add_one_mul_choose_eq (nA + nB - k - 1) (nA - k - 1)
  rw [show nA + nB - k - 1 + 1 = nA + nB - k by omega, show nA - k - 1 + 1 = nA - k by omega,
    show nA + nB - k - 1 = nA + nB - (k + 1) by omega,
    show nA - k - 1 = nA - (k + 1) by omega] at h1
  rw [show Nat.choose (nA + nB - k) (nA - k) * (nA - k) =
    Nat.choose (nA + nB - (k + 1)) (nA - (k + 1)) * (nA + nB - k) by linarith]
  exact Nat.mul_div_cancel _ (by omega)

/-- Tail-recursive computable evaluator for `(padeP n1 n2).eval y`. -/
@[expose] def evalPFast (n1 n2 : ℕ) (y : ℤ) : ℤ :=
  let rec /-- Tail-recursive binomial coefficient accumulator `acc * C(n, k + i) / C(n, k)`. -/
    chooseGo : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, _, _, acc => acc
    | i + 1, n, k, acc => chooseGo i n (k + 1) (acc * (n - k) / (k + 1))
  let rec /-- Tail-recursive signed or unsigned hypergeometric Padé polynomial accumulator. -/
    go (signed : Bool) (z : ℤ) (nA nB : ℕ) (x : ℤ) : ℕ → ℤ → ℤ → ℕ → ℤ → ℤ
    | 0, acc, _, _, _ => acc
    | rem + 1, acc, hp, ch, yp =>
        let k := nA - rem
        let c : ℤ := if signed then (if k % 2 = 0 then 1 else -1) * hp else hp.natAbs
        go signed z nA nB x rem (acc + c * (ch : ℤ) * yp)
          ((hp * 2 * (z - 2 * k)) / (k + 1)) ((ch * (nA - k)) / (nA + nB - k)) (yp * x)
  go true (2 * (n2 : ℤ) + 1) n1 n2 y (n1 + 1) 0 1 (chooseGo n2 (n1 + n2) 0 1) 1

/-- Tail-recursive computable evaluator for `(padeQ n1 n2).eval y`. -/
@[expose] def evalQFast (n1 n2 : ℕ) (y : ℤ) : ℤ :=
  evalPFast.go true (2 * (n1 : ℤ) - 1) n2 n1 y (n2 + 1) 0 1
    (evalPFast.chooseGo n2 (n1 + n2) 0 1) 1

/-- Tail-recursive computable coefficient-modulus sum of `padeP n1 n2` at `y0`. -/
@[expose] def absSumPFast (n1 n2 y0 : ℕ) : ℕ :=
  (evalPFast.go false (2 * (n2 : ℤ) + 1) n1 n2 y0 (n1 + 1) 0 1
    (evalPFast.chooseGo n2 (n1 + n2) 0 1) 1).toNat

/-- Tail-recursive computable coefficient-modulus sum of `padeQ n1 n2` at `y0`. -/
@[expose] def absSumQFast (n1 n2 y0 : ℕ) : ℕ :=
  (evalPFast.go false (2 * (n1 : ℤ) - 1) n2 n1 y0 (n2 + 1) 0 1
    (evalPFast.chooseGo n2 (n1 + n2) 0 1) 1).toNat

private lemma evalPFast_chooseGo_eq :
    ∀ (rem n k acc : ℕ), k + rem ≤ n → acc = Nat.choose n k →
      evalPFast.chooseGo rem n k acc = Nat.choose n (k + rem)
  | 0, _, _, acc, _, hacc => by simpa [evalPFast.chooseGo] using hacc
  | rem + 1, n, k, acc, _, hacc => by
      have hnext : acc * (n - k) / (k + 1) = Nat.choose n (k + 1) := by
        rw [hacc, show Nat.choose n k * (n - k) = Nat.choose n (k + 1) * (k + 1) by
          linarith [Nat.choose_succ_right_eq n k]]
        exact Nat.mul_div_cancel _ (Nat.succ_pos k)
      rw [evalPFast.chooseGo, evalPFast_chooseGo_eq rem n (k + 1) _ (by omega) hnext,
        show k + 1 + rem = k + (rem + 1) by omega]

private lemma chooseGo_init (n1 n2 : ℕ) :
    evalPFast.chooseGo n2 (n1 + n2) 0 1 = Nat.choose (n1 + n2) n2 := by
  simpa using evalPFast_chooseGo_eq n2 (n1 + n2) 0 1 (by omega) (by simp)

private lemma chooseGo_init_P (n1 n2 : ℕ) : evalPFast.chooseGo n2 (n1 + n2) 0 1 =
    Nat.choose (n1 + n2 - (n1 + 1 - (n1 + 1))) (n1 - (n1 + 1 - (n1 + 1))) := by
  rw [Nat.sub_self, Nat.sub_zero, Nat.sub_zero, chooseGo_init,
    ← Nat.choose_symm (by omega : n1 ≤ n1 + n2), show n1 + n2 - n1 = n2 by omega]

private lemma chooseGo_init_Q (n1 n2 : ℕ) : evalPFast.chooseGo n2 (n1 + n2) 0 1 =
    Nat.choose (n2 + n1 - (n2 + 1 - (n2 + 1))) (n2 - (n2 + 1 - (n2 + 1))) := by
  rw [Nat.sub_self, Nat.sub_zero, Nat.sub_zero, add_comm n2 n1, chooseGo_init]

private lemma evalPFast_go_eq (signed : Bool) (z : ℤ) (nA nB : ℕ) (y : ℤ) (rem : ℕ) :
    ∀ (acc hp : ℤ) (ch : ℕ) (yp : ℤ), rem ≤ nA + 1 →
      hp = halfPoch z (nA + 1 - rem) →
      ch = Nat.choose (nA + nB - (nA + 1 - rem)) (nA - (nA + 1 - rem)) →
      yp = y ^ (nA + 1 - rem) →
      evalPFast.go signed z nA nB y rem acc hp ch yp = acc + ∑ i ∈ range rem,
        ((if signed then (-1 : ℤ) ^ (nA + 1 - rem + i) * halfPoch z (nA + 1 - rem + i)
          else ((halfPoch z (nA + 1 - rem + i)).natAbs : ℤ)) *
          (Nat.choose (nA + nB - (nA + 1 - rem + i)) (nA - (nA + 1 - rem + i)) : ℤ)) *
          y ^ (nA + 1 - rem + i) := by
  induction rem with
  | zero => intro acc _ _ _ _ _ _ _; simp [evalPFast.go]
  | succ rem ih =>
      intro acc hp ch yp hle hhp hch hyp
      set k := nA - rem; have hk_eq : nA + 1 - (rem + 1) = k := by omega
      rw [hk_eq] at hhp hch hyp
      have hterm : (if signed then (if k % 2 = 0 then (1 : ℤ) else -1) * hp else hp.natAbs) *
          (ch : ℤ) * yp =
          ((if signed then (-1 : ℤ) ^ k * halfPoch z k else ((halfPoch z k).natAbs : ℤ)) *
            (Nat.choose (nA + nB - k) (nA - k) : ℤ)) * y ^ k := by
        rw [← neg_one_pow_eq_ite k, hhp, hch, hyp]
      rw [evalPFast.go]
      rcases rem with _ | rem'
      · rw [evalPFast.go, hterm, Finset.sum_range_one, hk_eq, add_zero]
      · have hstep : (ch * (nA - k)) / (nA + nB - k) =
            Nat.choose (nA + nB - (nA + 1 - (rem' + 1))) (nA - (nA + 1 - (rem' + 1))) := by
          rw [show nA + 1 - (rem' + 1) = k + 1 by omega, hch]; exact choose_step_div (by omega)
        rw [ih _ _ _ _ (by omega) (by rw [show nA + 1 - (rem' + 1) = k + 1 by omega, hhp]; rfl)
          hstep (by rw [hyp, show nA + 1 - (rem' + 1) = k + 1 by omega, pow_succ]),
          hterm, Finset.sum_range_succ' _ (rem' + 1)]
        simp only [hk_eq, add_zero]
        rw [Finset.sum_congr rfl fun i _ ↦ by
          rw [show nA + 1 - (rem' + 1) + i = k + (i + 1) by omega]]; ring

/-- Equivalence between `evalPFast n1 n2 y` and `(padeP n1 n2).eval y`. -/
@[simp, grind =]
theorem evalPFast_eq (n1 n2 : ℕ) (y : ℤ) : evalPFast n1 n2 y = (padeP n1 n2).eval y := by
  rw [evalPFast, evalPFast_go_eq true _ n1 n2 y (n1 + 1) 0 1 _ 1 le_rfl (by simp)
    (chooseGo_init_P n1 n2) (by simp), padeP, eval_finset_sum]; simp [padePCoeff]

/-- Equivalence between `evalQFast n1 n2 y` and `(padeQ n1 n2).eval y`. -/
@[simp, grind =]
theorem evalQFast_eq (n1 n2 : ℕ) (y : ℤ) : evalQFast n1 n2 y = (padeQ n1 n2).eval y := by
  rw [evalQFast, evalPFast_go_eq true _ n2 n1 y (n2 + 1) 0 1 _ 1 le_rfl (by simp)
    (chooseGo_init_Q n1 n2) (by simp), padeQ, eval_finset_sum]; simp [padeQCoeff, add_comm n2 n1]

private lemma natAbs_padePCoeff (n1 n2 k : ℕ) : (padePCoeff n1 n2 k).natAbs =
    (halfPoch (2 * (n2 : ℤ) + 1) k).natAbs * Nat.choose (n1 + n2 - k) (n1 - k) := by
  rw [padePCoeff, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]

private lemma natAbs_padeQCoeff (n1 n2 k : ℕ) : (padeQCoeff n1 n2 k).natAbs =
    (halfPoch (2 * (n1 : ℤ) - 1) k).natAbs * Nat.choose (n1 + n2 - k) (n2 - k) := by
  rw [padeQCoeff, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]

/-- Equivalence between `absSumPFast n1 n2 y0` and the coefficient-modulus polynomial sum. -/
theorem absSumPFast_eq (n1 n2 y0 : ℕ) :
    absSumPFast n1 n2 y0 = ∑ k ∈ range (n1 + 1), (padePCoeff n1 n2 k).natAbs * y0 ^ k := by
  rw [absSumPFast, (evalPFast_go_eq false _ n1 n2 (y0 : ℤ) (n1 + 1) 0 1 _ 1 le_rfl (by simp)
    (chooseGo_init_P n1 n2) (by simp)).trans (show _ =
      ((∑ k ∈ range (n1 + 1), (padePCoeff n1 n2 k).natAbs * y0 ^ k : ℕ) : ℤ) by
    simp [natAbs_padePCoeff, mul_assoc]), Int.toNat_natCast]

/-- Equivalence between `absSumQFast n1 n2 y0` and the coefficient-modulus polynomial sum. -/
theorem absSumQFast_eq (n1 n2 y0 : ℕ) :
    absSumQFast n1 n2 y0 = ∑ k ∈ range (n2 + 1), (padeQCoeff n1 n2 k).natAbs * y0 ^ k := by
  rw [absSumQFast, (evalPFast_go_eq false _ n2 n1 (y0 : ℤ) (n2 + 1) 0 1 _ 1 le_rfl (by simp)
    (chooseGo_init_Q n1 n2) (by simp)).trans (show _ =
      ((∑ k ∈ range (n2 + 1), (padeQCoeff n1 n2 k).natAbs * y0 ^ k : ℕ) : ℤ) by
    simp [natAbs_padeQCoeff, add_comm n2 n1, mul_assoc]), Int.toNat_natCast]

private lemma natAbs_eval_sum_mul_le {N y0 s : ℕ} (c : ℕ → ℤ) (hs : 1 ≤ s) {y : ℤ}
    (hy : y.natAbs = y0 * s) :
    ((∑ k ∈ range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k).eval y).natAbs ≤
      (∑ k ∈ range (N + 1), (c k).natAbs * y0 ^ k) * s ^ N := by
  have htri : ∀ t : Finset ℕ, (∑ i ∈ t, (Polynomial.C (c i) * Polynomial.X ^ i).eval y).natAbs ≤
      ∑ i ∈ t, ((Polynomial.C (c i) * Polynomial.X ^ i).eval y).natAbs := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  rw [eval_finset_sum, Finset.sum_mul]; refine (htri _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Int.natAbs_mul, Int.natAbs_pow, hy, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))

/-- Scaled archimedean bound on `|(padeP n1 n2).eval y|` when `|y| = y0 * s` (`1 ≤ s`). -/
theorem natAbs_eval_padeP_mul_le {n1 n2 y0 s : ℕ} (hs : 1 ≤ s) {y : ℤ} (hy : y.natAbs = y0 * s) :
    ((padeP n1 n2).eval y).natAbs ≤ absSumPFast n1 n2 y0 * s ^ n1 := by
  rw [padeP, absSumPFast_eq]; exact natAbs_eval_sum_mul_le _ hs hy

/-- Scaled archimedean bound on `|(padeQ n1 n2).eval y|` when `|y| = y0 * s` (`1 ≤ s`). -/
theorem natAbs_eval_padeQ_mul_le {n1 n2 y0 s : ℕ} (hs : 1 ≤ s) {y : ℤ} (hy : y.natAbs = y0 * s) :
    ((padeQ n1 n2).eval y).natAbs ≤ absSumQFast n1 n2 y0 * s ^ n2 := by
  rw [padeQ, absSumQFast_eq]; exact natAbs_eval_sum_mul_le _ hs hy

/-! ### Part 4: General `2`-Adic Trinomial Square Elimination & Dyadic Binomial Valuations -/

private lemma odd_z_of_trinomial_sq {a b z : ℕ} {δ : ℤ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hδ : δ = 1 ∨ δ = -1) (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) : Odd z := by
  rcases dvd_pow_self (2 : ℤ) (by omega : a ≠ 0) with ⟨qa, hqa⟩
  rcases dvd_pow_self (2 : ℤ) (by omega : b ≠ 0) with ⟨qb, hqb⟩
  have hz2 : ¬ (2 : ℤ) ∣ (z : ℤ) ^ 2 := by rcases hδ with rfl | rfl <;> omega
  have hz : ¬ (2 : ℤ) ∣ (z : ℤ) := fun hd ↦ hz2 (sq (z : ℤ) ▸ dvd_mul_of_dvd_left hd _)
  rw [Nat.odd_iff]; omega

private lemma int_dvd_of_pow_two_dvd_sq {k : ℕ} {x : ℤ} (hx : (2 : ℤ) ^ (2 * k) ∣ x ^ 2) :
    (2 : ℤ) ^ k ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0; exact dvd_zero _
  · have hnat : 2 ^ (2 * k) ∣ x.natAbs ^ 2 :=
      Int.natCast_dvd_natCast.mp (by push_cast; rwa [sq_abs])
    have hp := (Nat.prime_two.pow_dvd_iff_le_factorization
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hx0))).mp hnat
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hp
    exact Int.natCast_dvd.mpr
      ((Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx0)).mpr (by omega))

private lemma pow_sub_one_dvd_of_not_four_dvd {X Y : ℤ} {a : ℕ} (ha : 1 ≤ a)
    (hdvd : (2 : ℤ) ^ a ∣ X * Y) (hn4 : ¬ (4 : ℤ) ∣ Y) : (2 : ℤ) ^ (a - 1) ∣ X := by
  by_cases hY2 : (2 : ℤ) ∣ Y
  · rcases hY2 with ⟨q, hq⟩
    have hq_odd : Odd q := Int.not_even_iff_odd.mp fun ⟨r, hr⟩ ↦ hn4 ⟨r, by rw [hq, hr]; ring⟩
    have ha1 : (2 : ℤ) ^ (a - 1) ∣ X * q := by
      rcases hdvd with ⟨c, hc⟩
      rw [show (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) by
        conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add]; norm_num, hq] at hc
      exact ⟨c, by linarith⟩
    exact (Int.isCoprime_two_left.mpr hq_odd).pow_left.dvd_of_dvd_mul_right ha1
  · have hY_odd : Odd Y := Int.not_even_iff_odd.mp fun ⟨r, hr⟩ ↦ hY2 ⟨r, by omega⟩
    exact (Int.isCoprime_two_left.mpr hY_odd).pow_left.dvd_of_dvd_mul_right
      (dvd_trans (pow_dvd_pow 2 (by omega : a - 1 ≤ a)) hdvd)

/-- General `2`-adic and archimedean Padé elimination theorem for `z^2 = 2^a + δ 2^b + 1`
(`b ≥ 7`, `a ≥ 4 b + 1`, `δ ∈ {1, -1}`). -/
theorem trinomial_sq_elim_of_pade_bounds {a b z v0 : ℕ} {δ P0 Q0 : ℤ}
    (hb : 7 ≤ b) (ha : 4 * b + 1 ≤ a) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hQ_dvd : (2 : ℤ) ^ v0 ∣ Q0) (hQ_ndvd : ¬ (2 : ℤ) ^ (v0 + 1) ∣ Q0)
    (hR_dvd : (2 : ℤ) ^ (a + 2 * v0 + 1) ∣ P0 ^ 2 - (1 - 4 * (-δ * (2 : ℤ) ^ (b - 2))) * Q0 ^ 2)
    (hP_lt : P0.natAbs < 2 ^ (a + v0 - 2))
    (hQ_lt : 9 * Q0.natAbs ^ 2 < 2 ^ (a + 2 * v0 - 1)) : False := by
  have hz_odd : Odd z := odd_z_of_trinomial_sq (by omega) (by omega) hδ heq
  have h4y : 1 - 4 * (-δ * (2 : ℤ) ^ (b - 2)) = 1 + δ * (2 : ℤ) ^ b := by
    rw [show (2 : ℤ) ^ b = 4 * (2 : ℤ) ^ (b - 2) by
      rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num]; ring
  rw [h4y] at hR_dvd; set R0 : ℤ := P0 ^ 2 - (1 + δ * (2 : ℤ) ^ b) * Q0 ^ 2
  have hprod : (P0 - (z : ℤ) * Q0) * (P0 + (z : ℤ) * Q0) = R0 - (2 : ℤ) ^ a * Q0 ^ 2 := by
    dsimp only [R0]; linear_combination -Q0 ^ 2 * heq
  have hP0_dvd : (2 : ℤ) ^ v0 ∣ P0 := by
    refine int_dvd_of_pow_two_dvd_sq ?_
    have hR2 := dvd_trans (pow_dvd_pow 2 (by omega : 2 * v0 ≤ a + 2 * v0 + 1)) hR_dvd
    have hQ2 : (2 : ℤ) ^ (2 * v0) ∣ (1 + δ * (2 : ℤ) ^ b) * Q0 ^ 2 := by
      rw [show (2 : ℤ) ^ (2 * v0) = ((2 : ℤ) ^ v0) ^ 2 by rw [← pow_mul, mul_comm v0 2]]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ_dvd 2) _
    simpa [R0] using dvd_add hR2 hQ2
  have hzQ_ndvd : ¬ (2 : ℤ) ^ (v0 + 1) ∣ (z : ℤ) * Q0 := fun hdz ↦ by
    have hz_oddZ : Odd (z : ℤ) := by rcases hz_odd with ⟨kz, rfl⟩; exact ⟨kz, by push_cast; ring⟩
    exact hQ_ndvd ((Int.isCoprime_two_left.mpr hz_oddZ).pow_left.dvd_of_dvd_mul_left hdz)
  obtain ⟨P', hP'⟩ := hP0_dvd; obtain ⟨Q', hQ'⟩ := hQ_dvd
  set A' : ℤ := P' - (z : ℤ) * Q'; set B' : ℤ := P' + (z : ℤ) * Q'
  have hQ'_odd : ¬ (2 : ℤ) ∣ Q' := fun ⟨q, hq⟩ ↦ hQ_ndvd ⟨q, by rw [hQ', hq, pow_succ']; ring⟩
  have hA_eq : P0 - (z : ℤ) * Q0 = (2 : ℤ) ^ v0 * A' := by rw [hP', hQ']; simp only [A']; ring
  have hB_eq : P0 + (z : ℤ) * Q0 = (2 : ℤ) ^ v0 * B' := by rw [hP', hQ']; simp only [B']; ring
  have hprod_AB :
      (2 : ℤ) ^ (2 * v0) * (A' * B') = R0 - (2 : ℤ) ^ a * ((2 : ℤ) ^ (2 * v0) * Q' ^ 2) := by
    have hQ2_eq : Q0 ^ 2 = (2 : ℤ) ^ (2 * v0) * Q' ^ 2 := by
      rw [hQ', mul_pow, ← pow_mul, mul_comm v0 2]
    rw [← hQ2_eq, ← hprod, hA_eq, hB_eq,
      show ((2 : ℤ) ^ v0 * A') * ((2 : ℤ) ^ v0 * B') = ((2 : ℤ) ^ v0) ^ 2 * (A' * B') by ring,
      ← pow_mul, mul_comm v0 2]
  rcases hR_dvd with ⟨cR, hcR⟩
  rw [show a + 2 * v0 + 1 = 2 * v0 + (a + 1) by omega, pow_add] at hcR
  have hAB_eq : A' * B' = 2 * (2 : ℤ) ^ a * cR - (2 : ℤ) ^ a * Q' ^ 2 :=
    mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (2 * v0) ≠ 0)
      (by rw [hprod_AB, hcR, pow_succ]; ring)
  have hAB_dvd : (2 : ℤ) ^ a ∣ A' * B' := ⟨2 * cR - Q' ^ 2, by rw [hAB_eq]; ring⟩
  have hAB_ndvd : ¬ (2 : ℤ) ^ (a + 1) ∣ A' * B' := fun ⟨cAB, hcAB⟩ ↦ by
    have hq : Q' ^ 2 = 2 * (cR - cAB) := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a ≠ 0)
      (by rw [pow_succ' (2 : ℤ) a] at hcAB; linarith [hAB_eq])
    exact hQ'_odd (Prime.dvd_of_dvd_pow Int.prime_two ⟨cR - cAB, hq⟩)
  have hAB_ne : A' * B' ≠ 0 := fun h0 ↦ hAB_ndvd (h0 ▸ dvd_zero _)
  have hdiff_n4 : ¬ (4 : ℤ) ∣ B' - A' := fun ⟨c, hc⟩ ↦ by
    have hBA : B' - A' = 2 * ((z : ℤ) * Q') := by simp [A', B']; ring
    have hq2 : (z : ℤ) * Q' = 2 * c := by linarith
    exact hzQ_ndvd ⟨c, by rw [hQ', pow_succ']; linear_combination (2 : ℤ) ^ v0 * hq2⟩
  have hbig : (2 : ℤ) ^ (a - 1) ∣ A' ∨ (2 : ℤ) ^ (a - 1) ∣ B' := by
    by_cases hA4 : (4 : ℤ) ∣ A'
    · exact Or.inl (pow_sub_one_dvd_of_not_four_dvd (by omega) hAB_dvd
        (fun hB4 ↦ hdiff_n4 (dvd_sub hB4 hA4)))
    · exact Or.inr (pow_sub_one_dvd_of_not_four_dvd (by omega) (mul_comm A' B' ▸ hAB_dvd) hA4)
  have h8z2 : 8 * z ^ 2 ≤ 9 * 2 ^ a := by
    have h2b : (2 : ℤ) ^ (b + 4) ≤ (2 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2b1 : (2 : ℤ) ^ (b + 4) = 16 * (2 : ℤ) ^ b := by
      rw [show b + 4 = 4 + b by omega, pow_add]; ring
    have h2b_ge : (2 : ℤ) ≤ (2 : ℤ) ^ b := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 1 ≤ b)
    exact_mod_cast (by rw [heq]; rcases hδ with rfl | rfl <;> linarith :
      8 * (z : ℤ) ^ 2 ≤ 9 * (2 : ℤ) ^ a)
  have hzQ_lt : z * Q0.natAbs < 2 ^ (a + v0 - 2) := by
    refine lt_of_pow_lt_pow_left 2 (Nat.lt_of_mul_lt_mul_left (a := 8) ?_)
    calc 8 * (z * Q0.natAbs) ^ 2
        ≤ (9 * 2 ^ a) * Q0.natAbs ^ 2 := by
          rw [mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_right _ h8z2
      _ < 2 ^ a * 2 ^ (a + 2 * v0 - 1) := by
          rw [show (9 * 2 ^ a) * Q0.natAbs ^ 2 = 2 ^ a * (9 * Q0.natAbs ^ 2) by ring]
          exact Nat.mul_lt_mul_of_pos_left hQ_lt (by positivity)
      _ = 8 * (2 ^ (a + v0 - 2)) ^ 2 := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hsum : P0.natAbs + ((z : ℤ) * Q0).natAbs < 2 ^ (a + v0 - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, show a + v0 - 1 = (a + v0 - 2) + 1 by omega, pow_succ]
    omega
  have hobs (X W : ℤ) (hX_ne : X ≠ 0) (hX_dvd : (2 : ℤ) ^ (a - 1) ∣ X)
      (hW : W = (2 : ℤ) ^ v0 * X) (hW_lt : W.natAbs < 2 ^ (a + v0 - 1)) : False := by
    have hX_ge : 2 ^ (a - 1) ≤ X.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hX_ne) (Int.natCast_dvd.mp (by simpa using hX_dvd))
    have hW_ge : 2 ^ (a + v0 - 1) ≤ W.natAbs := by
      rw [hW, Int.natAbs_mul, show ((2 : ℤ) ^ v0).natAbs = 2 ^ v0 by simp,
        show a + v0 - 1 = v0 + (a - 1) by omega, pow_add]
      exact Nat.mul_le_mul_left _ hX_ge
    omega
  rcases hbig with hA_dvd | hB_dvd
  · exact hobs A' _ (left_ne_zero_of_mul hAB_ne) hA_dvd hA_eq
      ((Int.natAbs_sub_le _ _).trans_lt hsum)
  · exact hobs B' _ (right_ne_zero_of_mul hAB_ne) hB_dvd hB_eq
      ((Int.natAbs_add_le _ _).trans_lt hsum)

private lemma factorization_two_factorial_two_mul :
    ∀ n : ℕ, (Nat.factorial (2 * n)).factorization 2 = n + (Nat.factorial n).factorization 2
  | 0 => by simp
  | n + 1 => by
      have hfac : Nat.factorial (2 * (n + 1)) =
          2 * (n + 1) * (2 * n + 1) * Nat.factorial (2 * n) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hp1 : (2 * n + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hfac, Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        add_apply, Nat.factorization_mul (by positivity) (by omega), add_apply,
        hp1, add_zero, Nat.factorization_mul (by norm_num) (by omega), add_apply,
        Nat.prime_two.factorization_self, factorization_two_factorial_two_mul n,
        Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n),
        add_apply]; omega

private lemma factorization_two_choose_two_mul {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose (2 * n) (2 * k)).factorization 2 = (Nat.choose n k).factorization 2 := by
  have hp1 := congrArg (fun x ↦ Nat.factorization x 2)
    (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * n))
  have hp2 := congrArg (fun x ↦ Nat.factorization x 2) (Nat.choose_mul_factorial_mul_factorial hk)
  have hne1 : Nat.choose (2 * n) (2 * k) * (2 * k).factorial ≠ 0 :=
    mul_ne_zero (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero _)
  rw [Nat.factorization_mul hne1 (Nat.factorial_ne_zero _), add_apply,
    Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero _),
    add_apply, show 2 * n - 2 * k = 2 * (n - k) by omega,
    factorization_two_factorial_two_mul, factorization_two_factorial_two_mul,
    factorization_two_factorial_two_mul] at hp1
  rw [Nat.factorization_mul (mul_ne_zero (Nat.choose_pos hk).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), add_apply,
    Nat.factorization_mul (Nat.choose_pos hk).ne' (Nat.factorial_ne_zero _),
    add_apply] at hp2; omega

/-- Dyadic `2`-adic valuation invariance of binomial coefficients: multiplying both arguments of
`Nat.choose` by `2^r` preserves the `2`-adic valuation. -/
theorem factorization_two_choose_two_pow_mul (r A B : ℕ) :
    (Nat.choose (2 ^ r * A) (2 ^ r * B)).factorization 2 = (Nat.choose A B).factorization 2 := by
  by_cases hBA : B ≤ A
  · induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', mul_assoc, mul_assoc,
        factorization_two_choose_two_mul (Nat.mul_le_mul_left _ hBA), ih]
  · have hlt : A < B := Nat.lt_of_not_ge hBA
    rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left hlt (by positivity)),
      Nat.choose_eq_zero_of_lt hlt]

/-! ### Part 5: Uniform Archimedean Bounds for `padeQ` and `[3m / m]` Padé Approximants -/

private lemma choose_pred_left_mul {N r : ℕ} (hNr : r + 1 ≤ N) :
    Nat.choose (N - 1) r * N = Nat.choose N r * (N - r) := by
  have h1 := Nat.add_one_mul_choose_eq (N - 1) (N - 1 - r)
  rw [show N - 1 + 1 = N by omega, show N - 1 - r + 1 = N - r by omega,
    Nat.choose_symm (by omega : r ≤ N - 1), Nat.choose_symm (by omega : r ≤ N)] at h1
  linarith

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma ratChoose_sub_half_bounds {n k : ℕ} (hk : k ≤ n) :
    0 ≤ ratChoose ((n : ℚ) - 1 / 2) k ∧
      ratChoose ((n : ℚ) - 1 / 2) k ≤ (Nat.choose n k : ℚ) := by
  rw [← ratChoose_natCast n k]
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨h0, hle⟩ := ih (by omega)
      rw [ratChoose_succ, ratChoose_succ]
      have hf1 : 0 ≤ (n : ℚ) - 1 / 2 - (k : ℚ) := by
        have : (k + 1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk
        linarith
      exact ⟨div_nonneg (mul_nonneg h0 hf1) (by positivity),
        div_le_div_of_nonneg_right (mul_le_mul hle (by linarith) hf1 (by linarith))
          (by positivity)⟩

/-- Uniform archimedean bound on `|(padeQ n1 n2).eval y|` in `ℚ` when `1 ≤ n₂ ≤ n₁`. -/
theorem abs_evalQ_le {n1 n2 : ℕ} (hn2 : 1 ≤ n2) (hn1 : n2 ≤ n1) (y : ℤ) :
    |(((padeQ n1 n2).eval y : ℤ) : ℚ)| ≤ (Nat.choose (n1 + n2) n2 : ℚ) *
      (1 + (4 * (n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) * |(y : ℚ)|) ^ n2 := by
  have hn1_pos : 1 ≤ n1 := hn2.trans hn1
  have h1 : |(((padeQ n1 n2).eval y : ℤ) : ℚ)| ≤
      ∑ k ∈ range (n2 + 1), |(padeQCoeff n1 n2 k : ℚ)| * |(y : ℚ)| ^ k := by
    rw [padeQ, eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Int.cast_sum, Int.cast_mul, Int.cast_pow]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun k _ ↦ by rw [abs_mul, abs_pow]
  have hchoose_id (k : ℕ) (hk : k ≤ n2) :
      Nat.choose n1 k * Nat.choose (n1 + n2 - k) (n2 - k) =
        Nat.choose (n1 + n2 - k) n2 * Nat.choose n2 k := by
    have hL := Nat.choose_mul_factorial_mul_factorial (hk.trans hn1)
    have hM := Nat.choose_mul_factorial_mul_factorial (by omega : n2 - k ≤ n1 + n2 - k)
    have hR1 := Nat.choose_mul_factorial_mul_factorial (by omega : n2 ≤ n1 + n2 - k)
    have hR2 := Nat.choose_mul_factorial_mul_factorial hk
    rw [show n1 + n2 - k - (n2 - k) = n1 by omega] at hM
    rw [show n1 + n2 - k - n2 = n1 - k by omega] at hR1
    refine Nat.mul_right_cancel
      (Nat.mul_pos (Nat.mul_pos k.factorial_pos (n1 - k).factorial_pos) (n2 - k).factorial_pos) ?_
    calc (Nat.choose n1 k * Nat.choose (n1 + n2 - k) (n2 - k)) *
          (k.factorial * (n1 - k).factorial * (n2 - k).factorial)
        = Nat.choose (n1 + n2 - k) (n2 - k) * (n2 - k).factorial *
            (Nat.choose n1 k * k.factorial * (n1 - k).factorial) := by ring
      _ = Nat.choose (n1 + n2 - k) n2 * (Nat.choose n2 k * k.factorial * (n2 - k).factorial) *
            (n1 - k).factorial := by rw [hL, hM, ← hR1, ← hR2]
      _ = (Nat.choose (n1 + n2 - k) n2 * Nat.choose n2 k) *
            (k.factorial * (n1 - k).factorial * (n2 - k).factorial) := by ring
  have hdecay (k : ℕ) (hk : k ≤ n2) :
      (Nat.choose (n1 + n2 - k) n2 : ℚ) ≤
        (Nat.choose (n1 + n2) n2 : ℚ) * ((n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hstepN := choose_pred_left_mul (N := n1 + n2 - k) (r := n2) (by omega)
        rw [show n1 + n2 - k - 1 = n1 + n2 - (k + 1) by omega,
          show n1 + n2 - k - n2 = n1 - k by omega] at hstepN
        have hden1 : 0 < ((n1 + n2 - k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n1 + n2 - k)
        have hfrac : ((n1 - k : ℕ) : ℚ) / ((n1 + n2 - k : ℕ) : ℚ) ≤
            (n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ)) := by
          rw [div_le_div_iff₀ hden1 (by positivity), Nat.cast_sub (by omega : k ≤ n1),
            Nat.cast_sub (by omega : k ≤ n1 + n2), Nat.cast_add]
          nlinarith [show (0 : ℚ) ≤ (k : ℚ) * (n2 : ℚ) by positivity]
        have hdiv : (Nat.choose (n1 + n2 - (k + 1)) n2 : ℚ) = (Nat.choose (n1 + n2 - k) n2 : ℚ) *
            (((n1 - k : ℕ) : ℚ) / ((n1 + n2 - k : ℕ) : ℚ)) := by
          rw [← mul_div_assoc, eq_div_iff hden1.ne']; exact_mod_cast hstepN
        rw [hdiv, pow_succ, ← mul_assoc]
        exact mul_le_mul (ih (by omega)) hfrac (by positivity) (by positivity)
  refine h1.trans ?_
  set r : ℚ := (4 * (n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) * |(y : ℚ)|
  rw [show (Nat.choose (n1 + n2) n2 : ℚ) * (1 + r) ^ n2 =
      ∑ k ∈ range (n2 + 1), (Nat.choose (n1 + n2) n2 : ℚ) * ((Nat.choose n2 k : ℚ) * r ^ k) by
    rw [add_comm 1 r, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [one_pow, mul_one]; ring]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : (halfPoch (2 * (n1 : ℤ) - 1) k : ℚ) =
      (4 : ℚ) ^ k * ratChoose ((n1 : ℚ) - 1 / 2) k := by
    have hp' := halfPoch_eq_ratChoose (n1 - 1) k
    rwa [show 2 * ((n1 - 1 : ℕ) : ℤ) + 1 = 2 * (n1 : ℤ) - 1 by omega,
      show ((n1 - 1 : ℕ) : ℚ) + 1 / 2 = (n1 : ℚ) - 1 / 2 by
        rw [Nat.cast_sub hn1_pos]; push_cast; ring] at hp'
  obtain ⟨h0, hle⟩ := ratChoose_sub_half_bounds (hk_le.trans hn1)
  have hcoeff : |(padeQCoeff n1 n2 k : ℚ)| ≤
      (4 : ℚ) ^ k * ((Nat.choose (n1 + n2 - k) n2 : ℚ) * (Nat.choose n2 k : ℚ)) := by
    rw [padeQCoeff, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, hp, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ k), abs_of_nonneg h0,
      abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, ← Nat.cast_mul, ← hchoose_id k hk_le,
      Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (by positivity)
  calc |(padeQCoeff n1 n2 k : ℚ)| * |(y : ℚ)| ^ k
      ≤ (4 : ℚ) ^ k * (((Nat.choose (n1 + n2) n2 : ℚ) *
          ((n1 : ℚ) / ((n1 : ℚ) + (n2 : ℚ))) ^ k) * (Nat.choose n2 k : ℚ)) * |(y : ℚ)| ^ k :=
        mul_le_mul_of_nonneg_right (hcoeff.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hdecay k hk_le) (by positivity)) (by positivity)))
          (by positivity)
    _ = (Nat.choose (n1 + n2) n2 : ℚ) * ((Nat.choose n2 k : ℚ) * r ^ k) := by
        simp only [r, mul_pow, div_pow]; ring

/-- Uniform archimedean bound `9 * |Q_{3m, m}(y)|^2 < 2^{(2b + 6) m + 4}` for `m ≥ 1`, `b ≥ 8`,
and `|y| = 2^{b - 2}`. -/
theorem nine_mul_sq_eval_padeQ_three_mul_lt {m b : ℕ} (hm : 1 ≤ m) (hb : 8 ≤ b) {y : ℤ}
    (hy : y.natAbs = 2 ^ (b - 2)) :
    9 * ((padeQ (3 * m) m).eval y).natAbs ^ 2 < 2 ^ ((2 * b + 6) * m + 4) := by
  have hQ := abs_evalQ_le hm (by omega : m ≤ 3 * m) y
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  rw [show 3 * m + m = 4 * m by omega,
    show 4 * ((3 * m : ℕ) : ℚ) / (((3 * m : ℕ) : ℚ) + (m : ℚ)) = 3 by push_cast; field_simp; ring,
    show |(y : ℚ)| = (2 : ℚ) ^ (b - 2) by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, hy, Int.cast_natCast, Nat.cast_pow,
        Nat.cast_ofNat]] at hQ
  have hchQ : (Nat.choose (4 * m) m : ℚ) ≤ (256 / 27 : ℚ) ^ m := by
    have hsum : ∑ k ∈ range (4 * m + 1), 1 ^ k * 3 ^ (4 * m - k) * Nat.choose (4 * m) k =
        4 ^ (4 * m) := by simpa using (add_pow (1 : ℕ) 3 (4 * m)).symm
    have hle := Finset.single_le_sum (f := fun k ↦ 1 ^ k * 3 ^ (4 * m - k) * Nat.choose (4 * m) k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : m < 4 * m + 1))
    rw [one_pow, one_mul, show 4 * m - m = 3 * m by omega, pow_mul 3 3 m, hsum,
      pow_mul 4 4 m] at hle
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast hle
  have h64 : (64 : ℚ) ≤ (2 : ℚ) ^ (b - 2) :=
    (show (64 : ℚ) = (2 : ℚ) ^ 6 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have hlin : 1 + 3 * (2 : ℚ) ^ (b - 2) ≤ (193 / 64 : ℚ) * (2 : ℚ) ^ (b - 2) := by linarith
  have hQ_bound : (((padeQ (3 * m) m).eval y).natAbs : ℚ) ≤
      ((772 / 27 : ℚ) * (2 : ℚ) ^ (b - 2)) ^ m := by
    rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
    exact (hQ.trans (mul_le_mul hchQ (pow_le_pow_left₀ (by positivity) hlin m)
      (by positivity) (by positivity))).trans_eq (by rw [← mul_pow]; congr 1; ring)
  have hsq : (((padeQ (3 * m) m).eval y).natAbs : ℚ) ^ 2 ≤ (2 : ℚ) ^ ((2 * b + 6) * m) := by
    refine (pow_le_pow_left₀ (by positivity) hQ_bound 2).trans ?_
    rw [← pow_mul, mul_comm m 2, pow_mul, pow_mul (2 : ℚ) (2 * b + 6) m]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    calc ((772 / 27 : ℚ) * (2 : ℚ) ^ (b - 2)) ^ 2
        ≤ (2 : ℚ) ^ 10 * ((2 : ℚ) ^ (b - 2)) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ (2 * b + 6) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hltQ : (9 : ℚ) * (((padeQ (3 * m) m).eval y).natAbs : ℚ) ^ 2 <
      (2 : ℚ) ^ ((2 * b + 6) * m + 4) := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ ((2 * b + 6) * m) := by positivity
    rw [pow_add, show (2 : ℚ) ^ 4 = 16 by norm_num]; linarith
  exact_mod_cast hltQ

private lemma halfPoch_natAbs_le_of_le {m k : ℕ} (hk : k ≤ m + 1) :
    (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤ 4 ^ k * Nat.choose (m + 1) k := by
  have hp := halfPoch_eq_ratChoose m k
  rw [show (m : ℚ) + 1 / 2 = ((m + 1 : ℕ) : ℚ) - 1 / 2 by push_cast; ring] at hp
  obtain ⟨h0, hle⟩ := ratChoose_sub_half_bounds hk
  have hQ : ((halfPoch (2 * (m : ℤ) + 1) k).natAbs : ℚ) ≤
      (4 : ℚ) ^ k * (Nat.choose (m + 1) k : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs, hp, abs_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact_mod_cast hQ

private lemma halfPoch_natAbs_mul_choose_le {m k : ℕ} (hk : m + 1 ≤ k) :
    (halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose k (m + 1) ≤ 4 ^ k := by
  have hrc : ∀ j, m + 1 ≤ j →
      |ratChoose ((m : ℚ) + 1 / 2) j| * (Nat.choose j (m + 1) : ℚ) ≤ 1 := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero =>
        rw [add_zero, Nat.choose_self, Nat.cast_one, mul_one,
          show (m : ℚ) + 1 / 2 = ((m + 1 : ℕ) : ℚ) - 1 / 2 by push_cast; ring]
        obtain ⟨h0, hle⟩ := ratChoose_sub_half_bounds (le_rfl : m + 1 ≤ m + 1)
        rw [abs_of_nonneg h0]; simpa using hle
    | succ d ih =>
        set n := m + 1 + d
        have hstepN := choose_pred_left_mul (N := n + 1) (r := m + 1) (by omega)
        rw [Nat.add_sub_cancel, show n + 1 - (m + 1) = d + 1 by omega] at hstepN
        have hstepQ : (Nat.choose (n + 1) (m + 1) : ℚ) * ((d + 1 : ℕ) : ℚ) =
            (Nat.choose n (m + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hstepN.symm
        have hdiff : |(m : ℚ) + 1 / 2 - (n : ℚ)| ≤ ((d + 1 : ℕ) : ℚ) := by
          rw [show (n : ℚ) = (m : ℚ) + 1 + (d : ℚ) by simp [n, add_assoc], abs_le]
          push_cast; constructor <;> linarith
        have hn1 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
        rw [show m + 1 + (d + 1) = n + 1 by omega, ratChoose_succ, abs_div, abs_mul,
          abs_of_pos (by positivity : (0 : ℚ) < (n : ℚ) + 1),
          show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; ring, div_mul_eq_mul_div,
          div_le_iff₀ hn1, one_mul]
        calc |ratChoose ((m : ℚ) + 1 / 2) n| * |(m : ℚ) + 1 / 2 - (n : ℚ)| *
              (Nat.choose (n + 1) (m + 1) : ℚ)
            ≤ |ratChoose ((m : ℚ) + 1 / 2) n| * ((d + 1 : ℕ) : ℚ) *
              (Nat.choose (n + 1) (m + 1) : ℚ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (by positivity)
          _ = (|ratChoose ((m : ℚ) + 1 / 2) n| * (Nat.choose n (m + 1) : ℚ)) *
              ((n + 1 : ℕ) : ℚ) := by
              linear_combination |ratChoose ((m : ℚ) + 1 / 2) n| * hstepQ
          _ ≤ ((n + 1 : ℕ) : ℚ) := by
              simpa using mul_le_mul_of_nonneg_right (ih (by omega)) hn1.le
  have hQ : ((halfPoch (2 * (m : ℤ) + 1) k).natAbs : ℚ) * (Nat.choose k (m + 1) : ℚ) ≤
      (4 : ℚ) ^ k := by
    rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs, halfPoch_eq_ratChoose,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ k), mul_assoc]
    simpa using mul_le_mul_of_nonneg_left (hrc k hk) (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ k)
  exact_mod_cast hQ

private lemma twenty_seven_pow_le_choose_three_mul (m : ℕ) :
    27 ^ m ≤ (3 * m + 1) * 4 ^ m * Nat.choose (3 * m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hch : Nat.choose (3 * m + 3) (m + 1) * (2 * (m + 1) * (2 * m + 1)) =
          Nat.choose (3 * m) m * (3 * (3 * m + 2) * (3 * m + 1)) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 3 * m + 3)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 3 * m)
        rw [show 3 * m + 3 - (m + 1) = 2 * m + 2 by omega] at h1
        rw [show 3 * m - m = 2 * m by omega] at h2
        have hf3 : (3 * m + 3).factorial =
            3 * (m + 1) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
        have hf2 : (2 * m + 2).factorial = 2 * (m + 1) * (2 * m + 1) * (2 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        refine Nat.mul_right_cancel
          (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) m.factorial_pos) (2 * m).factorial_pos) ?_
        calc (Nat.choose (3 * m + 3) (m + 1) * (2 * (m + 1) * (2 * m + 1))) *
              ((m + 1) * m.factorial * (2 * m).factorial)
            = Nat.choose (3 * m + 3) (m + 1) * (m + 1).factorial * (2 * m + 2).factorial := by
                rw [Nat.factorial_succ m, hf2]; ring
          _ = (Nat.choose (3 * m) m * (3 * (3 * m + 2) * (3 * m + 1))) *
                ((m + 1) * m.factorial * (2 * m).factorial) := by rw [h1, hf3, ← h2]; ring
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (m + 1) * (2 * m + 1))
      rw [show 3 * (m + 1) = 3 * m + 3 by omega]
      calc 27 ^ (m + 1) * (2 * (m + 1) * (2 * m + 1))
          = (54 * (m + 1) * (2 * m + 1)) * 27 ^ m := by rw [pow_succ]; ring
        _ ≤ (12 * (3 * m + 4) * (3 * m + 2)) * ((3 * m + 1) * 4 ^ m * Nat.choose (3 * m) m) :=
            Nat.mul_le_mul (by nlinarith) ih
        _ = (3 * m + 4) * 4 ^ (m + 1) *
              (Nat.choose (3 * m) m * (3 * (3 * m + 2) * (3 * m + 1))) := by rw [pow_succ]; ring
        _ = ((3 * (m + 1) + 1) * 4 ^ (m + 1) * Nat.choose (3 * m + 3) (m + 1)) *
              (2 * (m + 1) * (2 * m + 1)) := by
            rw [← hch, show 3 * (m + 1) + 1 = 3 * m + 4 by omega]; ring

private lemma choose_three_mul_le_two_pow_mul {m : ℕ} :
    ∀ j, j < m → Nat.choose (3 * m) (m + 1) ≤ 2 ^ j * Nat.choose (3 * m - j) (m + 1)
  | 0, _ => by simp
  | j + 1, hj => by
      have hstep := choose_pred_left_mul (N := 3 * m - j) (r := m + 1) (by omega)
      rw [show 3 * m - j - 1 = 3 * m - (j + 1) by omega] at hstep
      have hle : Nat.choose (3 * m - j) (m + 1) ≤ 2 * Nat.choose (3 * m - (j + 1)) (m + 1) := by
        refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 3 * m - j - (m + 1))
        rw [← hstep, mul_comm 2 _, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      exact (choose_three_mul_le_two_pow_mul j (by omega)).trans
        ((Nat.mul_le_mul_left (2 ^ j) hle).trans_eq (by rw [pow_succ]; ring))

private lemma sq_three_mul_add_one_eleven_pow_lt (m : ℕ) :
    (3 * m + 1) ^ 2 * 11 ^ m < 64 * 16 ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
      rcases n with _ | _ | _ | _ | _ | k <;> try norm_num
      refine Nat.lt_of_mul_lt_mul_right (a := (3 * (k + 5) + 1) ^ 2) ?_
      have hstep : 11 * (3 * (k + 5 + 1) + 1) ^ 2 ≤ 16 * (3 * (k + 5) + 1) ^ 2 := by
        have hid : 11 * (3 * (k + 5 + 1) + 1) ^ 2 + (45 * k ^ 2 + 282 * k + 125) =
            16 * (3 * (k + 5) + 1) ^ 2 := by ring
        omega
      calc ((3 * (k + 5 + 1) + 1) ^ 2 * 11 ^ (k + 5 + 1)) * (3 * (k + 5) + 1) ^ 2
          = (11 * (3 * (k + 5 + 1) + 1) ^ 2) * ((3 * (k + 5) + 1) ^ 2 * 11 ^ (k + 5)) := by
            rw [pow_succ]; ring
        _ ≤ (16 * (3 * (k + 5) + 1) ^ 2) * ((3 * (k + 5) + 1) ^ 2 * 11 ^ (k + 5)) :=
            Nat.mul_le_mul_right _ hstep
        _ < (16 * (3 * (k + 5) + 1) ^ 2) * (64 * 16 ^ (k + 5)) :=
            Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = (64 * 16 ^ (k + 5 + 1)) * (3 * (k + 5) + 1) ^ 2 := by rw [pow_succ]; ring

/-- Uniform archimedean bound `|P_{3m, m}(y)| < 2^{(3b - 2) m + 6}` for `m ≥ 1`, `b ≥ 8`, and
`|y| = 2^{b - 2}`. -/
theorem natAbs_eval_padeP_three_mul_lt {m b : ℕ} (hm : 1 ≤ m) (hb : 8 ≤ b) {y : ℤ}
    (hy : y.natAbs = 2 ^ (b - 2)) :
    ((padeP (3 * m) m).eval y).natAbs < 2 ^ ((3 * b - 2) * m + 6) := by
  have hsum_le : ((padeP (3 * m) m).eval y).natAbs ≤
      ∑ k ∈ range (3 * m + 1), (padePCoeff (3 * m) m k).natAbs * (2 ^ (b - 2)) ^ k := by
    simpa [absSumPFast_eq] using natAbs_eval_padeP_mul_le (y0 := 2 ^ (b - 2)) (s := 1) le_rfl
      (by rw [hy, mul_one])
  have h3m_lt : 3 * m + 1 < 2 ^ (m + 2) := by
    have hm2 : m < 2 ^ m := m.lt_two_pow_self
    rw [pow_add, show 2 ^ 2 = 4 by norm_num]; omega
  have hterm (k : ℕ) (hk : k ∈ range (3 * m + 1)) :
      (3 * m + 1) * ((padePCoeff (3 * m) m k).natAbs * (2 ^ (b - 2)) ^ k) <
        2 ^ ((3 * b - 2) * m + 6) := by
    have hk_le : k ≤ 3 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [natAbs_padePCoeff, show 3 * m + m - k = 4 * m - k by omega,
      ← Nat.choose_symm (by omega : 3 * m - k ≤ 4 * m - k),
      show 4 * m - k - (3 * m - k) = m by omega]
    set Tk := (halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose (4 * m - k) m * (2 ^ (b - 2)) ^ k
    by_cases hkm : k ≤ m
    · have hp : (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤ 2 ^ (3 * m + 1) :=
        (halfPoch_natAbs_le_of_le (by omega)).trans <|
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hkm)
            (choose_le_two_pow (m + 1) k)).trans_eq
            (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega)
      have hch := (choose_le_two_pow (4 * m - k) m).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega : 4 * m - k ≤ 4 * m))
      have hyk := (Nat.pow_le_pow_right (by positivity : 0 < 2 ^ (b - 2)) hkm).trans_eq
        (pow_mul 2 (b - 2) m).symm
      calc (3 * m + 1) * Tk
          < 2 ^ (m + 2) * (2 ^ (3 * m + 1) * 2 ^ (4 * m) * 2 ^ ((b - 2) * m)) :=
            Nat.mul_lt_mul_of_lt_of_le h3m_lt
              (Nat.mul_le_mul (Nat.mul_le_mul hp hch) hyk) (by positivity)
        _ = 2 ^ ((b + 6) * m + 3) := by
            simp only [← pow_add]; congr 1; rw [show b + 6 = (b - 2) + 8 by omega]; ring
        _ ≤ 2 ^ ((3 * b - 2) * m + 6) := Nat.pow_le_pow_right (by norm_num)
            (by have := Nat.mul_le_mul_right m (by omega : b + 6 ≤ 3 * b - 2); omega)
    · by_cases hk2m : k ≤ 2 * m
      · have hp : (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤ 2 ^ (4 * m) :=
          ((Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))).trans
            (halfPoch_natAbs_mul_choose_le (m := m) (k := k) (by omega))).trans
            ((Nat.pow_le_pow_right (by norm_num) hk2m).trans_eq
              (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega))
        have hch := (choose_le_two_pow (4 * m - k) m).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : 4 * m - k ≤ 3 * m))
        have hyk : (2 ^ (b - 2)) ^ k ≤ 2 ^ ((2 * b - 4) * m) :=
          (Nat.pow_le_pow_right (by positivity) hk2m).trans_eq
            (by rw [← pow_mul, show 2 * b - 4 = 2 * (b - 2) by omega]; congr 1; ring)
        calc (3 * m + 1) * Tk
            < 2 ^ (m + 2) * (2 ^ (4 * m) * 2 ^ (3 * m) * 2 ^ ((2 * b - 4) * m)) :=
              Nat.mul_lt_mul_of_lt_of_le h3m_lt
                (Nat.mul_le_mul (Nat.mul_le_mul hp hch) hyk) (by positivity)
          _ = 2 ^ ((2 * b + 4) * m + 2) := by
              simp only [← pow_add]; congr 1; rw [show 2 * b + 4 = (2 * b - 4) + 8 by omega]; ring
          _ ≤ 2 ^ ((3 * b - 2) * m + 6) := Nat.pow_le_pow_right (by norm_num)
              (by have := Nat.mul_le_mul_right m (by omega : 2 * b + 4 ≤ 3 * b - 2); omega)
      · set j := 3 * m - k
        have hch_m1 : Nat.choose (3 * m) m ≤ Nat.choose (3 * m) (m + 1) := by
          have h1 := Nat.choose_succ_right_eq (3 * m) m
          refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
          rw [h1, show 3 * m - m = 2 * m by omega]; exact Nat.mul_le_mul_left _ (by omega)
        have h27 : 27 ^ m * 4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs ≤
            (3 * m + 1) * 256 ^ m * 2 ^ j := by
          have hlow : 27 ^ m ≤ (3 * m + 1) * 4 ^ m * (2 ^ j * Nat.choose k (m + 1)) :=
            (twenty_seven_pow_le_choose_three_mul m).trans <| Nat.mul_le_mul_left _ <|
              hch_m1.trans ((show k = 3 * m - j by omega) ▸
                choose_three_mul_le_two_pow_mul j (by omega))
          have hp := halfPoch_natAbs_mul_choose_le (m := m) (k := k) (by omega)
          have h4jk : 4 ^ j * 4 ^ k = 64 ^ m := by
            rw [← pow_add, show j + k = 3 * m by omega, pow_mul, show 4 ^ 3 = 64 by norm_num]
          calc 27 ^ m * 4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs
              ≤ ((3 * m + 1) * 4 ^ m * (2 ^ j * Nat.choose k (m + 1))) *
                  4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlow)
            _ = (3 * m + 1) * 4 ^ m * 2 ^ j * 4 ^ j *
                  ((halfPoch (2 * (m : ℤ) + 1) k).natAbs * Nat.choose k (m + 1)) := by ring
            _ ≤ (3 * m + 1) * 4 ^ m * 2 ^ j * 4 ^ j * 4 ^ k := Nat.mul_le_mul_left _ hp
            _ = (3 * m + 1) * 256 ^ m * 2 ^ j := by
                rw [show (3 * m + 1) * 4 ^ m * 2 ^ j * 4 ^ j * 4 ^ k =
                  (3 * m + 1) * (4 ^ m * (4 ^ j * 4 ^ k)) * 2 ^ j by ring, h4jk, ← mul_pow,
                  show 4 * 64 = 256 by norm_num]
        have h7 : 7 ^ m * Nat.choose (4 * m - k) m ≤ 8 ^ m * 8 ^ j := by
          rw [show 4 * m - k = m + j by omega]
          have hsum : ∑ i ∈ range (m + j + 1), 7 ^ i * 1 ^ (m + j - i) * Nat.choose (m + j) i =
              8 ^ (m + j) := by simpa using (add_pow (7 : ℕ) 1 (m + j)).symm
          have hle := Finset.single_le_sum
            (f := fun i ↦ 7 ^ i * 1 ^ (m + j - i) * Nat.choose (m + j) i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : m < m + j + 1))
          rwa [one_pow, mul_one, hsum, pow_add] at hle
        have h64 : 64 ^ j * (2 ^ (b - 2)) ^ k ≤ 2 ^ ((3 * b - 6) * m) := by
          have h6 : 64 ≤ 2 ^ (b - 2) :=
            (show (64 : ℕ) = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 64 ^ j * (2 ^ (b - 2)) ^ k
              ≤ (2 ^ (b - 2)) ^ j * (2 ^ (b - 2)) ^ k :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h6 j)
            _ = 2 ^ ((3 * b - 6) * m) := by
                rw [← pow_add, show j + k = 3 * m by omega, ← pow_mul,
                  show 3 * b - 6 = 3 * (b - 2) by omega]; congr 1; ring
        have hcomb : (189 ^ m * 256 ^ j) * ((3 * m + 1) * Tk) ≤
            (189 ^ m * 256 ^ j) * ((3 * m + 1) ^ 2 * 11 ^ m * 2 ^ ((3 * b - 6) * m)) := by
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul h27 h7) h64
          have h2048 : 2048 ^ m * 16 ^ j ≤ (11 * 189) ^ m * 256 ^ j :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m)
              (Nat.pow_le_pow_left (by norm_num) j)
          calc (189 ^ m * 256 ^ j) * ((3 * m + 1) * Tk)
              = (3 * m + 1) * ((27 ^ m * 4 ^ j * (halfPoch (2 * (m : ℤ) + 1) k).natAbs) *
                  (7 ^ m * Nat.choose (4 * m - k) m) * (64 ^ j * (2 ^ (b - 2)) ^ k)) := by
                dsimp only [Tk]
                rw [show (189 : ℕ) ^ m = 27 ^ m * 7 ^ m by rw [← mul_pow]; norm_num,
                  show (256 : ℕ) ^ j = 4 ^ j * 64 ^ j by rw [← mul_pow]; norm_num]; ring
            _ ≤ (3 * m + 1) * (((3 * m + 1) * 256 ^ m * 2 ^ j) *
                  (8 ^ m * 8 ^ j) * 2 ^ ((3 * b - 6) * m)) := Nat.mul_le_mul_left _ hprod
            _ = (3 * m + 1) ^ 2 * (2048 ^ m * 16 ^ j) * 2 ^ ((3 * b - 6) * m) := by
                rw [show (2048 : ℕ) ^ m = 256 ^ m * 8 ^ m by rw [← mul_pow]; norm_num,
                  show (16 : ℕ) ^ j = 2 ^ j * 8 ^ j by rw [← mul_pow]; norm_num]; ring
            _ ≤ (189 ^ m * 256 ^ j) * ((3 * m + 1) ^ 2 * 11 ^ m * 2 ^ ((3 * b - 6) * m)) := by
                refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2048)).trans_eq ?_
                rw [mul_pow]; ring
        refine (Nat.le_of_mul_le_mul_left hcomb (by positivity)).trans_lt ?_
        calc (3 * m + 1) ^ 2 * 11 ^ m * 2 ^ ((3 * b - 6) * m)
            < (64 * 16 ^ m) * 2 ^ ((3 * b - 6) * m) :=
              Nat.mul_lt_mul_of_pos_right (sq_three_mul_add_one_eleven_pow_lt m) (by positivity)
          _ = 2 ^ ((3 * b - 2) * m + 6) := by
              rw [show (64 : ℕ) = 2 ^ 6 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul,
                ← pow_add, ← pow_add, show 3 * b - 2 = (3 * b - 6) + 4 by omega]; congr 1; ring
  refine hsum_le.trans_lt (Nat.lt_of_mul_lt_mul_left (a := 3 * m + 1) ?_)
  rw [Finset.mul_sum]
  exact (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm).trans_eq
    (by simp [Finset.sum_const])

end HalfIntegerPade
