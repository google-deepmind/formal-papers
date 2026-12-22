module

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Chebyshev Multi-Sections, the Lucas Triangle, and Horadam Multi-Sections

This module develops the Lucas--Chebyshev triangle (`Polynomial.lucasTriangle`, OEIS A034807),
Elkins's binomial and factorial closed forms, Jovovic's row-polynomial ordinary generating
function, multi-section and alternative bisection identities for the rescaled Chebyshev polynomials
`Polynomial.Chebyshev.S` and `Polynomial.Chebyshev.C` (including unit sign-twist invariance and
the complex branch-cut sign twist), and the general multi-section, generating-function, and
bisection identities for Horadam sequences `LinearRecurrence.horadam`.

## Main declarations

* `Polynomial.lucasTriangle`, `Polynomial.lucasTriangle_col_zero`,
  `Polynomial.lucasTriangle_eq_zero_of_lt`, `Polynomial.lucasTriangle_eq_choose_add`,
  `Polynomial.lucasTriangle_mul_factorial_eq`, `Polynomial.lucasTriangle_cast_eq_div`:
  the Lucas triangle, column-zero and support bounds, and Elkins's binomial and factorial
  closed forms.
* `Polynomial.lucasTrianglePoly`, `Polynomial.lucasTrianglePoly_add_two`,
  `Polynomial.ogf_lucasTrianglePoly`: row polynomials of the Lucas triangle and Jovovic's
  rational generating function.
* `Polynomial.Chebyshev.C_eq_S_sub_S_sub_two`, `Polynomial.Chebyshev.S_two_mul_sub_one`,
  `Polynomial.Chebyshev.S_two_mul_sub_two`, `Polynomial.Chebyshev.S_two_mul`,
  `Polynomial.Chebyshev.S_two_mul_eq_add_one`: difference relation and alternative bisections for
  rescaled Chebyshev polynomials.
* `Polynomial.Chebyshev.S_mul_add`, `Polynomial.Chebyshev.S_mul`,
  `Polynomial.Chebyshev.S_eval_units_mul`, `Polynomial.Chebyshev.S_mul_add_units`,
  `Polynomial.Chebyshev.S_mul_units`, `Polynomial.Chebyshev.signTwistUnit`,
  `Polynomial.Chebyshev.complexSignTwist`, `Polynomial.Chebyshev.S_mul_add_complex`,
  `Polynomial.Chebyshev.S_mul_complex`: multi-section formulas for `S` and unit sign-twist
  invariance.
* `Polynomial.Chebyshev.one_sub_C_mul_X_pow_add_X_pow_two_mul`,
  `Polynomial.Chebyshev.chebyshevSSeries`,
  `Polynomial.Chebyshev.one_sub_add_X_sq_mul_chebyshevSSeries`,
  `Polynomial.Chebyshev.chebyshevSSeries_multisection_eq`: polynomial factorization and formal
  power series `m`-section identities for `S`.
* `LinearRecurrence.horadamSum`, `LinearRecurrence.horadamSum_eq_pow_mul_eval`,
  `LinearRecurrence.horadamSum_eq_horadam`, `LinearRecurrence.horadamSum_succ_eq_horadam`,
  `LinearRecurrence.horadamSum_eq_lucasUZ`, `LinearRecurrence.pow_mul_chebyshevC_eq_horadamSum`,
  `LinearRecurrence.pow_mul_chebyshevC_div_eq_horadamSum`: the Horadam multi-section trace
  polynomial and its Horadam, two-sided Lucas, and Chebyshev representations.
* `LinearRecurrence.horadam_mul_add`, `LinearRecurrence.horadam_zero_one_mul_add`,
  `LinearRecurrence.horadam_zero_one_mul_add_lucasUZ`, `LinearRecurrence.horadam_zero_one_mul`,
  `LinearRecurrence.ogf_horadam_zero_one`, `LinearRecurrence.ogf_horadam`,
  `LinearRecurrence.ogf_horadam_multisection`, `LinearRecurrence.ogf_horadam_zero_one_multisection`:
  Horadam multi-section recurrences and rational generating functions.
* `LinearRecurrence.horadam_zero_one_two_mul_add_one`,
  `LinearRecurrence.horadam_zero_one_two_mul`, `LinearRecurrence.horadam_two_mul_add_one`,
  `LinearRecurrence.horadam_two_mul`: alternative Horadam bisection identities.

## References

* Gary Detlefs, Wolfdieter Lang, *Improved Formula for the Multi-Section of the Linear
  Three-Term Recurrence Sequence*, arXiv:2304.12937 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

/-! ### Helper for second-order formal power series identities -/

private lemma one_sub_C_mul_X_sub_C_mul_X_sq_mul_mk {R : Type*} [CommRing R] (u : ℕ → R)
    (r s : R) (hrec : ∀ n : ℕ, u (n + 2) = r * u (n + 1) + s * u n) :
    (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) *
        PowerSeries.mk u =
      PowerSeries.C (u 0) - PowerSeries.C (u 0 * r - u 1) * PowerSeries.X := by
  ext n
  rw [sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
  rcases n with _ | _ | n
  · rw [map_sub, map_sub, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    simp
  · rw [map_sub, map_sub, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp
    ring
  · rw [show n + 1 + 1 = n + 2 from rfl, map_sub, map_sub, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp [hrec n]

/-! ### Lucas triangle (OEIS A034807), Elkins closed forms, and Jovovic generating function -/

namespace Polynomial

/-- The Lucas--Chebyshev triangle `T(n, k)` (OEIS A034807), defined by row `0` equal to
`(2, 0, 0, ...)`, row `1` equal to `(1, 0, 0, ...)`, column `0` equal to `1` for `n ≥ 1`, and
`T(n + 2, k + 1) = T(n + 1, k + 1) + T(n, k)`. -/
def lucasTriangle : ℕ → ℕ → ℕ
  | 0, 0 => 2
  | 0, _ + 1 => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | n + 2, 0 => lucasTriangle (n + 1) 0
  | n + 2, k + 1 => lucasTriangle (n + 1) (k + 1) + lucasTriangle n k

/-- Definitional pattern-matching equation for `Polynomial.lucasTriangle`. -/
theorem lucasTriangle_def (n k : ℕ) :
    lucasTriangle n k = match n, k with
      | 0, 0 => 2
      | 0, _ + 1 => 0
      | 1, 0 => 1
      | 1, _ + 1 => 0
      | n + 2, 0 => lucasTriangle (n + 1) 0
      | n + 2, k + 1 => lucasTriangle (n + 1) (k + 1) + lucasTriangle n k := by
  rcases n with _ | _ | n <;> rcases k with _ | k <;> rfl

@[simp, grind =]
theorem lucasTriangle_zero_zero : lucasTriangle 0 0 = 2 :=
  rfl

@[simp, grind =]
theorem lucasTriangle_zero_succ (k : ℕ) : lucasTriangle 0 (k + 1) = 0 :=
  rfl

@[simp, grind =]
theorem lucasTriangle_one_zero : lucasTriangle 1 0 = 1 :=
  rfl

@[simp, grind =]
theorem lucasTriangle_one_succ (k : ℕ) : lucasTriangle 1 (k + 1) = 0 :=
  rfl

@[simp, grind =]
theorem lucasTriangle_add_two_zero (n : ℕ) :
    lucasTriangle (n + 2) 0 = lucasTriangle (n + 1) 0 :=
  rfl

@[simp, grind =]
theorem lucasTriangle_add_two_succ (n k : ℕ) :
    lucasTriangle (n + 2) (k + 1) = lucasTriangle (n + 1) (k + 1) + lucasTriangle n k :=
  rfl

/-- Every positive row `n ≥ 1` of the Lucas triangle begins with `1` in column `0`. -/
@[simp]
theorem lucasTriangle_col_zero {n : ℕ} (hn : 1 ≤ n) : lucasTriangle n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- All entries in row `0` beyond column `0` vanish. -/
theorem lucasTriangle_zero_eq_zero_of_pos {k : ℕ} (hk : 0 < k) : lucasTriangle 0 k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem lucasTriangle_eq_zero_of_half_lt :
    ∀ {n k : ℕ}, n / 2 < k → lucasTriangle n k = 0
  | 0, k, hk => lucasTriangle_zero_eq_zero_of_pos hk
  | 1, k, hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  | n + 2, k, hk => by
    have hk2 : 2 ≤ k := by omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk2
    rw [lucasTriangle_add_two_succ]
    have ih1 : lucasTriangle (n + 1) (k' + 2) = 0 :=
      lucasTriangle_eq_zero_of_half_lt (by omega)
    have ih0 : lucasTriangle n (k' + 1) = 0 :=
      lucasTriangle_eq_zero_of_half_lt (by omega)
    rw [ih1, ih0]

/-- Vanishing of `Polynomial.lucasTriangle n k` whenever `n / 2 < k`. -/
theorem lucasTriangle_eq_zero_of_lt {n k : ℕ} (hk : n / 2 < k) :
    lucasTriangle n k = 0 :=
  lucasTriangle_eq_zero_of_half_lt hk

/-- **Elkins's binomial identity for the Lucas triangle.** For all `n ≥ 2` and `k ≥ 1`,
`lucasTriangle n k = Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)`. -/
theorem lucasTriangle_eq_choose_add {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    lucasTriangle n k = Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => omega
  | one => omega
  | more n ih0 ih1 =>
    rcases n with _ | _ | m
    · rcases k with _ | _ | k
      · omega
      · decide
      · rw [lucasTriangle_add_two_succ, lucasTriangle_one_succ, lucasTriangle_zero_succ]
        have h1 : 2 - (k + 2) = 0 := by omega
        have hk1 : k + 1 + 1 - 1 = k + 1 := by omega
        rw [h1, hk1, Nat.zero_sub, Nat.choose_zero_succ, Nat.choose_zero_succ]
    · rcases k with _ | _ | _ | k
      · omega
      · decide
      · decide
      · rw [lucasTriangle_add_two_succ, lucasTriangle_add_two_succ, lucasTriangle_one_succ,
          lucasTriangle_zero_succ, lucasTriangle_one_succ]
        have h1 : 3 - (k + 3) = 0 := by omega
        have hk1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
        rw [h1, hk1, Nat.zero_sub, Nat.choose_zero_succ, Nat.choose_zero_succ]
    · rcases k with _ | _ | k
      · omega
      · rw [lucasTriangle_add_two_succ, ih1 (by omega) (by omega),
          lucasTriangle_col_zero (by omega)]
        simp only [Nat.add_sub_cancel, zero_add]
        have ha1 : m + 1 + 1 + 2 - 1 = m + 3 := by omega
        have ha2 : m + 1 + 1 = m + 2 := by omega
        rw [ha1, ha2, Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.choose_zero_right]
      · rw [lucasTriangle_add_two_succ, ih1 (by omega) (by omega), ih0 (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        have ha1 : m + 3 - (k + 2) = m + 1 - k := by omega
        have ha2 : m + 1 - k - 1 = m - k := by omega
        have ha3 : m + 2 - (k + 1) = m + 1 - k := by omega
        have ha4 : m + 4 - (k + 2) = m + 2 - k := by omega
        have ha5 : m + 2 - k - 1 = m + 1 - k := by omega
        rw [ha1, ha3, ha4, ha5, ha2]
        by_cases hkm : k ≤ m
        · have hs1 : m + 2 - k = (m + 1 - k) + 1 := by omega
          have hs2 : m + 1 - k = (m - k) + 1 := by omega
          have hc1 := Nat.choose_succ_succ (m + 1 - k) (k + 1)
          have hc2 := Nat.choose_succ_succ (m - k) k
          simp only [Nat.succ_eq_add_one] at hc1 hc2
          rw [← hs1] at hc1
          rw [← hs2] at hc2
          omega
        · have z1 : Nat.choose (m + 1 - k) (k + 2) = 0 := Nat.choose_eq_zero_iff.mpr (by omega)
          have z2 : Nat.choose (m - k) (k + 1) = 0 := Nat.choose_eq_zero_iff.mpr (by omega)
          have z3 : Nat.choose (m + 1 - k) (k + 1) = 0 := Nat.choose_eq_zero_iff.mpr (by omega)
          have z4 : Nat.choose (m - k) k = 0 := Nat.choose_eq_zero_iff.mpr (by omega)
          have z5 : Nat.choose (m + 2 - k) (k + 1 + 1) = 0 :=
            Nat.choose_eq_zero_iff.mpr (by omega)
          rw [z1, z2, z3, z4, z5]

/-- **Elkins's binomial identity in the active range `1 ≤ k ≤ n / 2`.** -/
theorem lucasTriangle_eq_choose_add_of_le {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    lucasTriangle n k = Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1) :=
  lucasTriangle_eq_choose_add (by omega) hk1

/-- **Elkins's factorial identity for the Lucas triangle.** For all `n ≥ 1` and `k ≤ n / 2`,
`lucasTriangle n k * (k ! * (n - 2 * k)!) = n * (n - 1 - k)!`. -/
theorem lucasTriangle_mul_factorial_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) :
    lucasTriangle n k * (k ! * (n - 2 * k)!) = n * (n - 1 - k)! := by
  rcases k with _ | k
  · rw [lucasTriangle_col_zero hn, Nat.factorial_zero, mul_zero, Nat.sub_zero, one_mul, one_mul,
      Nat.sub_zero, Nat.mul_factorial_pred (by omega)]
  · rw [lucasTriangle_eq_choose_add (by omega) (by omega), add_mul]
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n - (k + 1) by omega)
    have hs1 : n - (k + 1) - (k + 1) = n - 2 * (k + 1) := by omega
    rw [hs1, mul_assoc] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - (k + 1) - 1 by omega)
    have hs2 : n - (k + 1) - 1 - k = n - 2 * (k + 1) := by omega
    rw [hs2, mul_assoc] at h2
    have hfac_k : (k + 1)! * (n - 2 * (k + 1))! = (k + 1) * (k ! * (n - 2 * (k + 1))!) := by
      rw [Nat.factorial_succ, mul_assoc]
    have hterm2 :
        Nat.choose (n - (k + 1) - 1) k * ((k + 1)! * (n - 2 * (k + 1))!) =
          (k + 1) * (n - (k + 1) - 1)! := by
      rw [hfac_k, ← mul_assoc, mul_comm _ (k + 1), mul_assoc, h2]
    have hfac_nk : (n - (k + 1))! = (n - (k + 1)) * (n - (k + 1) - 1)! :=
      (Nat.mul_factorial_pred (by omega)).symm
    have hsub_k : k + 1 - 1 = k := by omega
    rw [hsub_k, h1, hterm2, hfac_nk, ← add_mul]
    have hsum : n - (k + 1) + (k + 1) = n := by omega
    have hsub : n - (k + 1) - 1 = n - 1 - (k + 1) := by omega
    rw [hsum, hsub]

/-- **Elkins's closed form over a characteristic-zero field `K`.** For `1 ≤ n` and `k ≤ n / 2`,
`(lucasTriangle n k : K) = ((n * (n - 1 - k)! : ℕ) : K) / ((k ! * (n - 2 * k)! : ℕ) : K)`. -/
theorem lucasTriangle_cast_eq_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n / 2) :
    (lucasTriangle n k : K) =
      ((n * (n - 1 - k)! : ℕ) : K) / ((k ! * (n - 2 * k)! : ℕ) : K) := by
  have hne : ((k ! * (n - 2 * k)! : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero _))
  rw [eq_div_iff hne]
  exact_mod_cast lucasTriangle_mul_factorial_eq hn hk

/-- The `n`-th row polynomial of the Lucas triangle over a semiring `R`,
`P_n(X) = ∑_{k=0}^{⌊n/2⌋} T(n, k) X^k`. -/
noncomputable def lucasTrianglePoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n / 2 + 1), Polynomial.monomial k (lucasTriangle n k : R)

/-- Definitional formula for `Polynomial.lucasTrianglePoly`. -/
theorem lucasTrianglePoly_def (R : Type*) [Semiring R] (n : ℕ) :
    lucasTrianglePoly R n =
      ∑ k ∈ Finset.range (n / 2 + 1), Polynomial.monomial k (lucasTriangle n k : R) :=
  rfl

@[simp]
theorem lucasTrianglePoly_zero (R : Type*) [Semiring R] : lucasTrianglePoly R 0 = 2 := by
  rw [lucasTrianglePoly_def]
  simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
    lucasTriangle_zero_zero, Nat.cast_ofNat, monomial_zero_left]
  exact map_ofNat Polynomial.C 2

@[simp]
theorem lucasTrianglePoly_one (R : Type*) [Semiring R] : lucasTrianglePoly R 1 = 1 := by
  rw [lucasTrianglePoly_def]
  simp

private theorem coeff_lucasTrianglePoly (R : Type*) [Semiring R] (n k : ℕ) :
    (lucasTrianglePoly R n).coeff k = (lucasTriangle n k : R) := by
  rw [lucasTrianglePoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [lucasTriangle_eq_zero_of_half_lt (by omega), Nat.cast_zero]

/-- Two-step polynomial recurrence `P_{n+2}(X) = P_{n+1}(X) + X * P_n(X)` for the row polynomials
of the Lucas triangle over any semiring `R`. -/
theorem lucasTrianglePoly_add_two (R : Type*) [Semiring R] (n : ℕ) :
    lucasTrianglePoly R (n + 2) = lucasTrianglePoly R (n + 1) + X * lucasTrianglePoly R n := by
  ext k
  rcases k with _ | j
  · simp [coeff_lucasTrianglePoly]
  · simp [coeff_lucasTrianglePoly, coeff_X_mul]

/-- **Jovovic's generating function for the Lucas triangle row polynomials.** Over any commutative
ring `R` and for any `y : R`,
`(1 - X - C y * X ^ 2) * ∑_{n ≥ 0} P_n(y) X^n = 2 - X` in `PowerSeries R`. -/
theorem ogf_lucasTrianglePoly (R : Type*) [CommRing R] (y : R) :
    (1 - PowerSeries.X - PowerSeries.C y * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (lucasTrianglePoly R n).eval y) =
      2 - PowerSeries.X := by
  let u : ℕ → R := fun n ↦ (lucasTrianglePoly R n).eval y
  have hu0 : u 0 = 2 := by simp [u]
  have hu1 : u 1 = 1 := by simp [u]
  have hrec : ∀ n : ℕ, u (n + 2) = 1 * u (n + 1) + y * u n := by
    intro n
    simp only [u, lucasTrianglePoly_add_two, eval_add, eval_mul, eval_X, one_mul]
  have h := one_sub_C_mul_X_sub_C_mul_X_sq_mul_mk u 1 y hrec
  have h21 : (2 : R) * 1 - 1 = 1 := by norm_num
  rw [hu0, hu1, h21, map_one, one_mul, map_ofNat] at h
  exact h

end Polynomial

/-! ### Chebyshev `S` and `C` bisection, multi-section, sign-twist, and series identities -/

namespace Polynomial.Chebyshev

section CommRing

variable (R : Type*) [CommRing R]

/-- Difference identity `C R m = S R m - S R (m - 2)` for all `m : ℤ`. -/
theorem C_eq_S_sub_S_sub_two (m : ℤ) : C R m = S R m - S R (m - 2) := by
  have h1 := C_eq_S_sub_X_mul_S R m
  have h2 := S_add_one R (m - 1)
  have idx : m - 1 + 1 = m := by ring
  have idx2 : m - 1 - 1 = m - 2 := by ring
  rw [idx, idx2] at h2
  linear_combination h1 + h2

/-- Alternative Chebyshev bisection identity `S R (2 * m - 1) = S R (m - 1) * C R m`. -/
theorem S_two_mul_sub_one (m : ℤ) : S R (2 * m - 1) = S R (m - 1) * C R m := by
  have h := C_mul_S R m (m - 1)
  have i1 : m - 1 + m = 2 * m - 1 := by ring
  have i2 : m - 1 - m = -1 := by ring
  rw [i1, i2, S_neg_one, add_zero, mul_comm] at h
  exact h.symm

/-- Alternative Chebyshev bisection identity `S R (2 * (m - 1)) = 1 + S R (m - 2) * C R m`. -/
theorem S_two_mul_sub_two (m : ℤ) : S R (2 * (m - 1)) = 1 + S R (m - 2) * C R m := by
  have h := C_mul_S R m (m - 2)
  have i1 : m - 2 + m = 2 * (m - 1) := by ring
  have i2 : m - 2 - m = -2 := by ring
  rw [i1, i2, S_neg_two] at h
  linear_combination -h

/-- Alternative Chebyshev bisection identity `S R (2 * m) = S R m * C R m - 1`. -/
theorem S_two_mul (m : ℤ) : S R (2 * m) = S R m * C R m - 1 := by
  have h := C_mul_S R m m
  have i1 : m + m = 2 * m := by ring
  rw [i1, sub_self, S_zero] at h
  linear_combination -h

/-- Alternative Chebyshev bisection identity `S R (2 * m) = S R (m - 1) * C R (m + 1) + 1`. -/
theorem S_two_mul_eq_add_one (m : ℤ) : S R (2 * m) = S R (m - 1) * C R (m + 1) + 1 := by
  have h := C_mul_S R (m + 1) (m - 1)
  have i1 : m - 1 + (m + 1) = 2 * m := by ring
  have i2 : m - 1 - (m + 1) = -2 := by ring
  rw [i1, i2, S_neg_two] at h
  linear_combination -h

/-- **General Chebyshev `S` multi-section identity.** For all integers `m, n, l : ℤ`,
`S R (m * n + l) = S R (m + l) * (S R (n - 1)).comp (C R m) - S R l * (S R (n - 2)).comp (C R m)`.
-/
theorem S_mul_add (m n l : ℤ) :
    S R (m * n + l) =
      S R (m + l) * (S R (n - 1)).comp (C R m) - S R l * (S R (n - 2)).comp (C R m) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    have hc1 := congr(comp $(S_add_two R (n - 1)) (C R m))
    have hc2 := congr(comp $(S_add_two R (n - 2)) (C R m))
    simp only [sub_comp, mul_comp, X_comp] at hc1 hc2
    have hcs := C_mul_S R m (m * (n + 1) + l)
    ring_nf at hcs hc1 hc2 ih1 ih2 ⊢
    linear_combination -hcs + C R m * ih1 - ih2 - S R (m + l) * hc1 + S R l * hc2
  | neg_add_one n ih1 ih2 =>
    have hc1 := congr(comp $(S_add_two R (-n - 2)) (C R m))
    have hc2 := congr(comp $(S_add_two R (-n - 3)) (C R m))
    simp only [sub_comp, mul_comp, X_comp] at hc1 hc2
    have hcs := C_mul_S R m (m * (-n) + l)
    ring_nf at hcs hc1 hc2 ih1 ih2 ⊢
    linear_combination -hcs + C R m * ih1 - ih2 - S R (m + l) * hc1 + S R l * hc2

/-- **Homogeneous Chebyshev `S` multi-section identity.** For all `m, n : ℤ`,
`S R (m * n) = (S R n).comp (C R m) + S R (m - 2) * (S R (n - 1)).comp (C R m)`. -/
theorem S_mul (m n : ℤ) :
    S R (m * n) = (S R n).comp (C R m) + S R (m - 2) * (S R (n - 1)).comp (C R m) := by
  have h := S_mul_add R m n 0
  rw [add_zero, add_zero, S_zero, one_mul] at h
  have hc := congr(comp $(S_add_two R (n - 2)) (C R m))
  simp only [sub_comp, mul_comp, X_comp] at hc
  have idx1 : n - 2 + 2 = n := by ring
  have idx2 : n - 2 + 1 = n - 1 := by ring
  rw [idx1, idx2] at hc
  have hdiff := C_eq_S_sub_S_sub_two R m
  linear_combination h - hc - hdiff * (S R (n - 1)).comp (C R m)

/-- **Unit sign-twist invariance for Chebyshev `S`.** For any unit `c : Rˣ` with `c ^ 2 = 1`,
integer `k : ℤ`, and `z : R`, `(S R k).eval ((c : R) * z) = ((c ^ k : Rˣ) : R) * (S R k).eval z`.
-/
theorem S_eval_units_mul (c : Rˣ) (hc : c ^ 2 = 1) (k : ℤ) (z : R) :
    (S R k).eval ((c : R) * z) = ((c ^ k : Rˣ) : R) * (S R k).eval z := by
  have hc2 : c ^ (2 : ℤ) = 1 := by simpa using hc
  have hstep : ∀ j : ℤ, c ^ (j + 2) = c ^ j := fun j ↦ by
    rw [zpow_add, hc2, mul_one]
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two k ih1 ih2 =>
    simp only [S_add_two, eval_sub, eval_mul, eval_X, ih1, ih2]
    have h1 : c * c ^ ((k : ℤ) + 1) = c ^ ((k : ℤ) + 2) := by
      rw [← zpow_one_add]
      congr 1
      ring
    have h2 : c ^ (k : ℤ) = c ^ ((k : ℤ) + 2) := (hstep k).symm
    calc
      (c : R) * z * (((c ^ ((k : ℤ) + 1) : Rˣ) : R) * (S R (k + 1)).eval z) -
          ((c ^ (k : ℤ) : Rˣ) : R) * (S R k).eval z
        = ((c * c ^ ((k : ℤ) + 1) : Rˣ) : R) * (z * (S R (k + 1)).eval z) -
            ((c ^ (k : ℤ) : Rˣ) : R) * (S R k).eval z := by
          rw [Units.val_mul]
          ring
      _ = ((c ^ ((k : ℤ) + 2) : Rˣ) : R) * (z * (S R (k + 1)).eval z - (S R k).eval z) := by
          rw [h1, h2]
          ring
  | neg_add_one k ih1 ih2 =>
    rw [S_sub_one R (-k)]
    simp only [eval_sub, eval_mul, eval_X, ih1, ih2]
    have h1 : c * c ^ (-(k : ℤ)) = c ^ (-(k : ℤ) - 1) := by
      rw [← zpow_one_add, ← hstep (-(k : ℤ) - 1)]
      congr 1
      omega
    have h2 : c ^ (-(k : ℤ) + 1) = c ^ (-(k : ℤ) - 1) := by
      rw [← hstep (-(k : ℤ) - 1)]
      congr 1
      omega
    calc
      (c : R) * z * (((c ^ (-(k : ℤ)) : Rˣ) : R) * (S R (-k)).eval z) -
          ((c ^ (-(k : ℤ) + 1) : Rˣ) : R) * (S R (-k + 1)).eval z
        = ((c * c ^ (-(k : ℤ)) : Rˣ) : R) * (z * (S R (-k)).eval z) -
            ((c ^ (-(k : ℤ) + 1) : Rˣ) : R) * (S R (-k + 1)).eval z := by
          rw [Units.val_mul]
          ring
      _ = ((c ^ (-(k : ℤ) - 1) : Rˣ) : R) *
            (z * (S R (-k)).eval z - (S R (-k + 1)).eval z) := by
          rw [h1, h2]
          ring

/-- **Sign-twisted Chebyshev `S` multi-section identity (inhomogeneous form).** For any `c : Rˣ`
with `c ^ 2 = 1` and `(C R m).eval y = (c : R) * w`,
`(S R (m * n + l)).eval y` equals
`((c ^ (n - 1) : Rˣ) : R) * (S R (m + l)).eval y * (S R (n - 1)).eval w` minus
`((c ^ n : Rˣ) : R) * (S R l).eval y * (S R (n - 2)).eval w`. -/
theorem S_mul_add_units (c : Rˣ) (hc : c ^ 2 = 1) (m n l : ℤ) {y w : R}
    (hw : (C R m).eval y = (c : R) * w) :
    (S R (m * n + l)).eval y =
      ((c ^ (n - 1) : Rˣ) : R) * (S R (m + l)).eval y * (S R (n - 1)).eval w -
        ((c ^ n : Rˣ) : R) * (S R l).eval y * (S R (n - 2)).eval w := by
  have hc2 : c ^ (2 : ℤ) = 1 := by simpa using hc
  have hpow : c ^ (n - 2) = c ^ n := by
    calc
      c ^ (n - 2) = c ^ (n - 2) * c ^ (2 : ℤ) := by rw [hc2, mul_one]
      _ = c ^ n := by rw [← zpow_add]; congr 1; omega
  have h := congr_arg (Polynomial.eval y) (S_mul_add R m n l)
  simp only [eval_sub, eval_mul, eval_comp, hw] at h
  rw [S_eval_units_mul R c hc (n - 1) w, S_eval_units_mul R c hc (n - 2) w, hpow] at h
  rw [h]
  ring

/-- **Sign-twisted Chebyshev `S` multi-section identity (homogeneous form).** For any `c : Rˣ` with
`c ^ 2 = 1` and `(C R m).eval y = (c : R) * w`,
`(S R (m * n)).eval y` equals
`((c ^ n : Rˣ) : R) * (S R n).eval w` plus
`((c ^ (n - 1) : Rˣ) : R) * (S R (m - 2)).eval y * (S R (n - 1)).eval w`. -/
theorem S_mul_units (c : Rˣ) (hc : c ^ 2 = 1) (m n : ℤ) {y w : R}
    (hw : (C R m).eval y = (c : R) * w) :
    (S R (m * n)).eval y =
      ((c ^ n : Rˣ) : R) * (S R n).eval w +
        ((c ^ (n - 1) : Rˣ) : R) * (S R (m - 2)).eval y * (S R (n - 1)).eval w := by
  have h := congr_arg (Polynomial.eval y) (S_mul R m n)
  simp only [eval_add, eval_mul, eval_comp, hw] at h
  rw [S_eval_units_mul R c hc n w, S_eval_units_mul R c hc (n - 1) w] at h
  rw [h]
  ring

/-- **Polynomial `m`-section identity for Chebyshev `S`.** For every `m : ℕ` and `y : R`,
`1 - C ((C R m).eval y) * X ^ m + X ^ (2 * m)` factors as `(1 - C y * X + X ^ 2)` times
`∑ l ∈ Finset.range m, X ^ l * (C (S_l(y)) - C (S_l(y) C_m(y) - S_{m + l}(y)) * X ^ m)`. -/
theorem one_sub_C_mul_X_pow_add_X_pow_two_mul (m : ℕ) (y : R) :
    (1 - Polynomial.C ((C R m).eval y) * X ^ m + X ^ (2 * m)) =
      (1 - Polynomial.C y * X + X ^ 2) *
        ∑ l ∈ Finset.range m, X ^ l *
          (Polynomial.C ((S R l).eval y) -
            Polynomial.C ((S R l).eval y * (C R m).eval y - (S R (m + l)).eval y) * X ^ m) := by
  let s : ℤ → R := fun k ↦ (S R k).eval y
  let c : R := (C R m).eval y
  have hml (l : ℕ) : (m : ℤ) + (l : ℤ) = ((m + l : ℕ) : ℤ) := by push_cast; ring
  simp_rw [hml]
  have hsub (l : ℕ) : s l * c - s ((m + l : ℕ) : ℤ) = s ((l : ℤ) - m) := by
    have hcs := congr_arg (Polynomial.eval y) (C_mul_S R m l)
    simp only [eval_mul, eval_add] at hcs
    have idx : (l : ℤ) + (m : ℤ) = ((m + l : ℕ) : ℤ) := by push_cast; ring
    rw [idx] at hcs
    change c * s l = s ((m + l : ℕ) : ℤ) + s ((l : ℤ) - m) at hcs
    linear_combination hcs
  have hsum_eq :
      (∑ l ∈ Finset.range m, X ^ l *
          (Polynomial.C (s l) - Polynomial.C (s l * c - s ((m + l : ℕ) : ℤ)) * X ^ m)) =
        (∑ l ∈ Finset.range m, Polynomial.C (s l) * X ^ l) -
          X ^ m * (∑ l ∈ Finset.range m, Polynomial.C (s ((l : ℤ) - m)) * X ^ l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsub l]
    ring
  let T : ℤ → ℕ → R[X] := fun k₀ l ↦
    Polynomial.C (s (k₀ + l)) * X ^ l - Polynomial.C (s (k₀ + l - 1)) * X ^ (l + 1)
  have htel (k₀ : ℤ) :
      (1 - Polynomial.C y * X + X ^ 2) *
          (∑ l ∈ Finset.range m, Polynomial.C (s (k₀ + l)) * X ^ l) =
        T k₀ 0 - T k₀ m := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub' (T k₀) m]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hs1 := congr_arg (Polynomial.eval y) (S_add_one R (k₀ + l))
    simp only [eval_sub, eval_mul, eval_X] at hs1
    change s (k₀ + l + 1) = y * s (k₀ + l) - s (k₀ + l - 1) at hs1
    have hys : y * s (k₀ + l) = s (k₀ + l + 1) + s (k₀ + l - 1) := by linear_combination -hs1
    have hCy :
        Polynomial.C y * Polynomial.C (s (k₀ + l)) =
          Polynomial.C (s (k₀ + l + 1)) + Polynomial.C (s (k₀ + l - 1)) := by
      rw [← map_mul, hys, map_add]
    have idx1 : k₀ + ((l + 1 : ℕ) : ℤ) = k₀ + l + 1 := by push_cast; ring
    have idx2 : k₀ + ((l + 1 : ℕ) : ℤ) - 1 = k₀ + l := by push_cast; ring
    dsimp only [T]
    rw [idx2, idx1]
    linear_combination -X ^ (l + 1) * hCy
  change 1 - Polynomial.C c * X ^ m + X ^ (2 * m) =
    (1 - Polynomial.C y * X + X ^ 2) *
      ∑ l ∈ Finset.range m, X ^ l *
        (Polynomial.C (s l) - Polynomial.C (s l * c - s ((m + l : ℕ) : ℤ)) * X ^ m)
  rw [hsum_eq, mul_sub, mul_left_comm (1 - Polynomial.C y * X + X ^ 2) (X ^ m) _]
  have h0 := htel 0
  have hm := htel (-(m : ℤ))
  have hml2 (l : ℕ) : -(m : ℤ) + (l : ℤ) = (l : ℤ) - m := by ring
  simp only [zero_add] at h0
  simp_rw [hml2] at hm
  have hT00 : T 0 0 = 1 := by simp [T, s]
  have hTmm : T (-(m : ℤ)) m = X ^ m := by simp [T, s]
  have hT0m :
      T 0 m = Polynomial.C (s m) * X ^ m - Polynomial.C (s ((m : ℤ) - 1)) * X ^ (m + 1) := by
    simp [T, s]
  have hTm0 :
      T (-(m : ℤ)) 0 =
        Polynomial.C (s (-(m : ℤ))) - Polynomial.C (s (-(m : ℤ) - 1)) * X := by
    simp [T, s]
  have hcm : s m + s (-(m : ℤ)) = c := by
    have hcs := congr_arg (Polynomial.eval y) (C_mul_S R m 0)
    rw [eval_mul, eval_add, zero_add (m : ℤ), zero_sub, S_zero, eval_one, mul_one] at hcs
    exact hcs.symm
  have hsm1 : s ((m : ℤ) - 1) + s (-(m : ℤ) - 1) = 0 := by
    have hneg := congr_arg (Polynomial.eval y) (S_neg_sub_one R m)
    simp only [eval_neg] at hneg
    change s (-(m : ℤ) - 1) = -s ((m : ℤ) - 1) at hneg
    linear_combination hneg
  rw [h0, hm, hT00, hTmm, hT0m, hTm0]
  have h2m : (X : R[X]) ^ (2 * m) = X ^ m * X ^ m := by rw [← pow_add, two_mul]
  have hm1 : (X : R[X]) ^ (m + 1) = X ^ m * X := by rw [pow_succ]
  have hc_split : Polynomial.C c * X ^ m =
      Polynomial.C (s m) * X ^ m + Polynomial.C (s (-(m : ℤ))) * X ^ m := by
    rw [← hcm, map_add Polynomial.C, add_mul]
  have hzero_split :
      (0 : R[X]) =
        Polynomial.C (s ((m : ℤ) - 1)) * X ^ (m + 1) +
          Polynomial.C (s (-(m : ℤ) - 1)) * X ^ (m + 1) := by
    rw [← add_mul, ← map_add, hsm1]
    simp
  rw [hc_split, h2m, hm1]
  rw [hm1] at hzero_split
  linear_combination hzero_split

/-- Formal power series `∑_{n ≥ 0} S_n(y) X^n ∈ PowerSeries R` of evaluated Chebyshev `S`
polynomials. -/
noncomputable def chebyshevSSeries (y : R) : PowerSeries R :=
  PowerSeries.mk fun n : ℕ ↦ (S R n).eval y

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevSSeries`. -/
theorem chebyshevSSeries_def (y : R) :
    chebyshevSSeries R y = PowerSeries.mk fun n : ℕ ↦ (S R n).eval y :=
  rfl

@[simp]
theorem coeff_chebyshevSSeries (y : R) (n : ℕ) :
    PowerSeries.coeff n (chebyshevSSeries R y) = (S R n).eval y :=
  PowerSeries.coeff_mk n _

/-- Generating function `(1 - C y * X + X ^ 2) * chebyshevSSeries R y = 1` in `PowerSeries R`. -/
theorem one_sub_add_X_sq_mul_chebyshevSSeries (y : R) :
    (1 - PowerSeries.C y * PowerSeries.X + PowerSeries.X ^ 2) * chebyshevSSeries R y = 1 := by
  let u : ℕ → R := fun n ↦ (S R n).eval y
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = y := by simp [u]
  have hrec : ∀ n : ℕ, u (n + 2) = y * u (n + 1) + (-1) * u n := by
    intro n
    have h := congr_arg (Polynomial.eval y) (S_add_two R n)
    simp only [eval_sub, eval_mul, eval_X] at h
    change u (n + 2) = y * u (n + 1) - u n at h
    linear_combination h
  have h := one_sub_C_mul_X_sub_C_mul_X_sq_mul_mk u y (-1) hrec
  rw [hu0, hu1] at h
  have hlhs :
      (1 - PowerSeries.C y * PowerSeries.X + PowerSeries.X ^ 2) * chebyshevSSeries R y =
        (1 - PowerSeries.C y * PowerSeries.X - PowerSeries.C (-1 : R) * PowerSeries.X ^ 2) *
          PowerSeries.mk u := by
    rw [chebyshevSSeries_def]
    simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
    rfl
  rw [hlhs, h]
  simp

/-- **Power series `m`-section identity for Chebyshev `S`.** For all `m, l : ℕ` and `y : R`,
`(1 - C ((C R m).eval y) * X + X ^ 2) * ∑_{n ≥ 0} S_{mn + l}(y) X^n` equals
`C (S_l(y)) - C (S_l(y) C_m(y) - S_{m + l}(y)) * X` in `PowerSeries R`. -/
theorem chebyshevSSeries_multisection_eq (m l : ℕ) (y : R) :
    (1 - PowerSeries.C ((C R m).eval y) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ (S R (m * n + l)).eval y) =
      PowerSeries.C ((S R l).eval y) -
        PowerSeries.C ((S R l).eval y * (C R m).eval y - (S R (m + l)).eval y) * PowerSeries.X := by
  let u : ℕ → R := fun n ↦ (S R (m * n + l)).eval y
  have hu0 : u 0 = (S R l).eval y := by simp [u]
  have hu1 : u 1 = (S R (m + l)).eval y := by simp [u]
  have hrec : ∀ n : ℕ, u (n + 2) = (C R m).eval y * u (n + 1) + (-1) * u n := by
    intro n
    have h := congr_arg (Polynomial.eval y) (C_mul_S R m (m * (n + 1) + l))
    rw [eval_mul, eval_add] at h
    have i1 : (m : ℤ) * ((n : ℤ) + 1) + (l : ℤ) + (m : ℤ) = ((m * (n + 2) + l : ℕ) : ℤ) := by
      push_cast
      ring
    have i2 : (m : ℤ) * ((n : ℤ) + 1) + (l : ℤ) - (m : ℤ) = ((m * n + l : ℕ) : ℤ) := by
      push_cast
      ring
    rw [i1, i2] at h
    change (C R m).eval y * u (n + 1) = u (n + 2) + u n at h
    linear_combination -h
  have h := one_sub_C_mul_X_sub_C_mul_X_sq_mul_mk u ((C R m).eval y) (-1) hrec
  rw [hu0, hu1] at h
  have hlhs :
      (1 - PowerSeries.C ((C R m).eval y) * PowerSeries.X + PowerSeries.X ^ 2) *
          PowerSeries.mk u =
        (1 - PowerSeries.C ((C R m).eval y) * PowerSeries.X -
            PowerSeries.C (-1 : R) * PowerSeries.X ^ 2) *
          PowerSeries.mk u := by
    simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
  rw [hlhs, h]

end CommRing

section FieldAndComplex

/-- For `s ≠ 0` in a field `K` and `σ, τ : K` satisfying `σ ^ 2 = -s` and `τ ^ 2 = (-s) ^ m`
(`m : ℤ`), the ratio `σ ^ m / τ` as a unit of `Kˣ` whose square is `1`. -/
noncomputable def signTwistUnit {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) : Kˣ :=
  Units.mk0 (σ ^ m / τ) (by
    have hσ0 : σ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hσ
      exact hs (neg_eq_zero.mp hσ.symm)
    have hτ0 : τ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hτ
      exact zpow_ne_zero m (neg_ne_zero.mpr hs) hτ.symm
    exact div_ne_zero (zpow_ne_zero m hσ0) hτ0)

/-- Definitional value of `Polynomial.Chebyshev.signTwistUnit`. -/
theorem signTwistUnit_def {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) :
    ((signTwistUnit hs m hσ hτ : Kˣ) : K) = σ ^ m / τ :=
  rfl

/-- The square of `Polynomial.Chebyshev.signTwistUnit` equals `1` in `Kˣ`. -/
theorem signTwistUnit_sq {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) :
    signTwistUnit hs m hσ hτ ^ 2 = 1 := by
  ext
  simp only [Units.val_pow_eq_pow_val, signTwistUnit_def, Units.val_one]
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hσ
    exact hs (neg_eq_zero.mp hσ.symm)
  rw [div_pow, hτ, ← hσ, sq σ, mul_zpow, ← sq (σ ^ m),
    div_self (pow_ne_zero 2 (zpow_ne_zero m hσ0))]

/-- Over `ℂ`, for `s ≠ 0` and `m : ℤ`, the branch-cut sign twist
`c(s, m) = (Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)` as a unit in `ℂˣ`. -/
noncomputable def complexSignTwist {s : ℂ} (hs : s ≠ 0) (m : ℤ) : ℂˣ :=
  signTwistUnit hs m (Complex.cpow_ofNat_inv_pow (-s) 2)
    (Complex.cpow_ofNat_inv_pow ((-s) ^ m) 2)

/-- Definitional value of `Polynomial.Chebyshev.complexSignTwist`. -/
theorem complexSignTwist_def {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    ((complexSignTwist hs m : ℂˣ) : ℂ) =
      (Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m) :=
  rfl

/-- The square of `Polynomial.Chebyshev.complexSignTwist hs m` equals `1`. -/
theorem complexSignTwist_sq {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    complexSignTwist hs m ^ 2 = 1 :=
  signTwistUnit_sq hs m _ _

/-- **Complex sign-twisted Chebyshev `S` multi-section identity (inhomogeneous form)** for the
canonical branch-cut sign twist `c(s, m) = (Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)`. -/
theorem S_mul_add_complex {s : ℂ} (hs : s ≠ 0) (m n l : ℤ) {y w : ℂ}
    (hw : (C ℂ m).eval y = ((Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)) * w) :
    (S ℂ (m * n + l)).eval y =
      ((Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)) ^ (n - 1) *
          (S ℂ (m + l)).eval y * (S ℂ (n - 1)).eval w -
        ((Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)) ^ n *
          (S ℂ l).eval y * (S ℂ (n - 2)).eval w := by
  have hw' : (C ℂ m).eval y = ((complexSignTwist hs m : ℂˣ) : ℂ) * w := hw
  have h := S_mul_add_units ℂ (complexSignTwist hs m) (complexSignTwist_sq hs m) m n l hw'
  simpa only [Units.val_zpow_eq_zpow_val, complexSignTwist_def] using h

/-- **Complex sign-twisted Chebyshev `S` multi-section identity (homogeneous form)** for the
canonical branch-cut sign twist `c(s, m) = (Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)`. -/
theorem S_mul_complex {s : ℂ} (hs : s ≠ 0) (m n : ℤ) {y w : ℂ}
    (hw : (C ℂ m).eval y = ((Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)) * w) :
    (S ℂ (m * n)).eval y =
      ((Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)) ^ n * (S ℂ n).eval w +
        ((Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)) ^ (n - 1) *
          (S ℂ (m - 2)).eval y * (S ℂ (n - 1)).eval w := by
  have hw' : (C ℂ m).eval y = ((complexSignTwist hs m : ℂˣ) : ℂ) * w := hw
  have h := S_mul_units ℂ (complexSignTwist hs m) (complexSignTwist_sq hs m) m n hw'
  simpa only [Units.val_zpow_eq_zpow_val, complexSignTwist_def] using h

end FieldAndComplex

end Polynomial.Chebyshev

/-! ### Horadam sum polynomial, Horadam multi-section theorem, and bisection identities -/

namespace LinearRecurrence

section Semiring

variable {R : Type*} [Semiring R]

/-- The Horadam multi-section trace sum
`H_m(r, s) = ∑_{k=0}^{⌊m/2⌋} T(m, k) r^{m - 2k} s^k` over any semiring `R`. -/
noncomputable def horadamSum (r s : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    (Polynomial.lucasTriangle m k : R) * r ^ (m - 2 * k) * s ^ k

/-- Definitional formula for `LinearRecurrence.horadamSum`. -/
theorem horadamSum_def (r s : R) (m : ℕ) :
    horadamSum r s m =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (Polynomial.lucasTriangle m k : R) * r ^ (m - 2 * k) * s ^ k :=
  rfl

@[simp]
theorem horadamSum_zero (r s : R) : horadamSum r s 0 = 2 := by
  rw [horadamSum_def]
  simp

@[simp]
theorem horadamSum_one (r s : R) : horadamSum r s 1 = r := by
  rw [horadamSum_def]
  simp

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

private theorem horadamSum_eq_sum_range (r s : R) {m M : ℕ} (hM : m / 2 + 1 ≤ M) :
    horadamSum r s m =
      ∑ k ∈ Finset.range M, (Polynomial.lucasTriangle m k : R) * r ^ (m - 2 * k) * s ^ k := by
  rw [horadamSum_def]
  refine Finset.sum_subset (Finset.range_mono hM) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.lucasTriangle_eq_zero_of_lt (by omega)]
  simp

/-- Two-step recurrence `horadamSum r s (m + 2) = r * horadamSum r s (m + 1) + s * horadamSum r s m`
over any commutative semiring `R`. -/
theorem horadamSum_add_two (r s : R) (m : ℕ) :
    horadamSum r s (m + 2) = r * horadamSum r s (m + 1) + s * horadamSum r s m := by
  have hm2 : (m + 2) / 2 + 1 = m / 2 + 2 := by omega
  have h1 :
      horadamSum r s (m + 1) =
        (∑ k ∈ Finset.range (m / 2 + 1),
            (Polynomial.lucasTriangle (m + 1) (k + 1) : R) *
              r ^ (m + 1 - 2 * (k + 1)) * s ^ (k + 1)) +
          (Polynomial.lucasTriangle (m + 1) 0 : R) * r ^ (m + 1 - 2 * 0) * s ^ 0 := by
    rw [horadamSum_eq_sum_range r s (M := m / 2 + 2) (by omega),
      Finset.sum_range_succ' _ (m / 2 + 1)]
  have h0 : s * horadamSum r s m =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (Polynomial.lucasTriangle m k : R) * r ^ (m + 2 - 2 * (k + 1)) * s ^ (k + 1) := by
    rw [horadamSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
    rw [hsub, pow_succ']
    ring
  have hzero :
      (Polynomial.lucasTriangle (m + 2) 0 : R) * r ^ (m + 2 - 2 * 0) * s ^ 0 =
        r * ((Polynomial.lucasTriangle (m + 1) 0 : R) * r ^ (m + 1 - 2 * 0) * s ^ 0) := by
    simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one, Polynomial.lucasTriangle_add_two_zero]
    rw [pow_succ']
    ring
  have htail :
      (∑ k ∈ Finset.range (m / 2 + 1),
          (Polynomial.lucasTriangle (m + 2) (k + 1) : R) *
            r ^ (m + 2 - 2 * (k + 1)) * s ^ (k + 1)) =
        r * (∑ k ∈ Finset.range (m / 2 + 1),
            (Polynomial.lucasTriangle (m + 1) (k + 1) : R) *
              r ^ (m + 1 - 2 * (k + 1)) * s ^ (k + 1)) +
          ∑ k ∈ Finset.range (m / 2 + 1),
            (Polynomial.lucasTriangle m k : R) * r ^ (m + 2 - 2 * (k + 1)) * s ^ (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.lucasTriangle_add_two_succ, Nat.cast_add, add_mul, add_mul]
    congr 1
    by_cases hle : 2 * (k + 1) ≤ m + 1
    · have hsub : m + 2 - 2 * (k + 1) = (m + 1 - 2 * (k + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    · have hlt : (m + 1) / 2 < k + 1 := by omega
      rw [Polynomial.lucasTriangle_eq_zero_of_lt hlt]
      simp
  rw [horadamSum_def, hm2, Finset.sum_range_succ' _ (m / 2 + 1), hzero, htail, h1, h0]
  ring

/-- Expression of `r ^ m * (Polynomial.lucasTrianglePoly R m).eval y` as `horadamSum r s m`
whenever `y * r ^ 2 = s`. -/
theorem pow_mul_eval_lucasTrianglePoly_eq_horadamSum {r s y : R} (hy : y * r ^ 2 = s) (m : ℕ) :
    r ^ m * (Polynomial.lucasTrianglePoly R m).eval y = horadamSum r s m := by
  rw [Polynomial.lucasTrianglePoly_def]
  change r ^ m * (Polynomial.evalRingHom y) _ = _
  rw [map_sum, Finset.mul_sum, horadamSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  change r ^ m * (Polynomial.monomial k (Polynomial.lucasTriangle m k : R)).eval y = _
  rw [Polynomial.eval_monomial]
  have hm : m = (m - 2 * k) + 2 * k := by omega
  calc
    r ^ m * ((Polynomial.lucasTriangle m k : R) * y ^ k)
      = (Polynomial.lucasTriangle m k : R) * (r ^ ((m - 2 * k) + 2 * k) * y ^ k) := by
          rw [← hm]
          ring
    _ = (Polynomial.lucasTriangle m k : R) * r ^ (m - 2 * k) * (y * r ^ 2) ^ k := by
          rw [pow_add, pow_mul, mul_pow]
          ring
    _ = (Polynomial.lucasTriangle m k : R) * r ^ (m - 2 * k) * s ^ k := by rw [hy]

/-- **Field evaluation form for `horadamSum`.** Over any field `K` with `r ≠ 0`,
`horadamSum r s m = r ^ m * (Polynomial.lucasTrianglePoly K m).eval (s / r ^ 2)`. -/
theorem horadamSum_eq_pow_mul_eval {K : Type*} [Field K] {r : K} (hr : r ≠ 0) (s : K) (m : ℕ) :
    horadamSum r s m = r ^ m * (Polynomial.lucasTrianglePoly K m).eval (s / r ^ 2) :=
  (pow_mul_eval_lucasTrianglePoly_eq_horadamSum (div_mul_cancel₀ s (pow_ne_zero 2 hr)) m).symm

/-- **Horadam representation of `horadamSum` (Part (i)).** For all `r, s : R` and `m : ℕ`,
`horadamSum r s m = horadam 2 r r s m`. -/
theorem horadamSum_eq_horadam (r s : R) (m : ℕ) :
    horadamSum r s m = horadam 2 r r s m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [horadamSum_add_two, horadam_add_two, ih0, ih1]

/-- **Shifted Lucas representation of `horadamSum` (Part (ii)).** For all `r, s : R` and `m : ℕ`,
`horadamSum r s (m + 1) = s * horadam 0 1 r s m + horadam 0 1 r s (m + 2)`. -/
theorem horadamSum_succ_eq_horadam (r s : R) (m : ℕ) :
    horadamSum r s (m + 1) = s * horadam 0 1 r s m + horadam 0 1 r s (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [horadam_add_two]
  | one =>
    rw [horadamSum_add_two, horadamSum_one, horadamSum_zero]
    simp [horadam_add_two]
    ring
  | more m ih0 ih1 =>
    have hidx : m + 1 + 2 = m + 2 + 1 := by ring
    rw [horadamSum_add_two, ih1, ih0, hidx, horadam_add_two 0 1 r s (m + 2)]
    rw [horadam_add_two 0 1 r s m]
    ring

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **Two-sided Lucas representation of `horadamSum` over a field `K`.** When `s ≠ 0`,
`horadamSum r s m = s * lucasUZ r (-s) ((m : ℤ) - 1) + lucasUZ r (-s) ((m : ℤ) + 1)`
for every `m : ℕ` (including `m = 0`). -/
theorem horadamSum_eq_lucasUZ {K : Type*} [Field K] (r : K) {s : K} (hs : s ≠ 0) (m : ℕ) :
    horadamSum r s m = s * lucasUZ r (-s) ((m : ℤ) - 1) + lucasUZ r (-s) ((m : ℤ) + 1) := by
  have hneg : (-s : K) ≠ 0 := neg_ne_zero.mpr hs
  rw [horadamSum_eq_horadam, horadam_two_eq_lucasV, ← lucasVZ_natCast, lucasVZ_eq_sub hneg m]
  ring

/-- **Two-sided companion Lucas representation of `horadamSum` over a field `K`.**
`horadamSum r s m = lucasVZ r (-s) m` for every `m : ℕ`. -/
theorem horadamSum_eq_lucasVZ {K : Type*} [Field K] (r s : K) (m : ℕ) :
    horadamSum r s m = lucasVZ r (-s) m := by
  rw [horadamSum_eq_horadam, horadam_two_eq_lucasV, lucasVZ_natCast]

/-- **Chebyshev `C` representation of `horadamSum` (Part (iii)).** Whenever `σ ^ 2 = -s` and
`σ * y = r` in a commutative ring `R`,
`σ ^ m * (Polynomial.Chebyshev.C R m).eval y = horadamSum r s m` for all `m : ℕ`. -/
theorem pow_mul_chebyshevC_eq_horadamSum {r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r)
    (m : ℕ) :
    σ ^ m * (Polynomial.Chebyshev.C R m).eval y = horadamSum r s m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hy]
  | more m ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
    have h1 :
        σ ^ (m + 2) * (y * (Polynomial.Chebyshev.C R (m + 1)).eval y -
            (Polynomial.Chebyshev.C R m).eval y) =
          (σ * y) * (σ ^ (m + 1) * (Polynomial.Chebyshev.C R (m + 1)).eval y) -
            σ ^ 2 * (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) := by
      ring
    rw [h1, hy, hσ, ih1, ih0, horadamSum_add_two]
    ring

/-- **Field division form of the Chebyshev `C` representation of `horadamSum`.** Over a field `K`,
if `σ ^ 2 = -s` and `σ ≠ 0`, then
`σ ^ m * (Polynomial.Chebyshev.C K m).eval (r / σ) = horadamSum r s m`. -/
theorem pow_mul_chebyshevC_div_eq_horadamSum {K : Type*} [Field K] {r s σ : K} (hσ : σ ^ 2 = -s)
    (hσ0 : σ ≠ 0) (m : ℕ) :
    σ ^ m * (Polynomial.Chebyshev.C K m).eval (r / σ) = horadamSum r s m :=
  pow_mul_chebyshevC_eq_horadamSum hσ (mul_div_cancel₀ r hσ0) m

/-- **Chebyshev `S` representation of shifted Lucas sequences.** Whenever `σ ^ 2 = -s` and
`σ * y = r` in a commutative ring `R`,
`σ ^ k * (Polynomial.Chebyshev.S R k).eval y = horadam 0 1 r s (k + 1)` for all `k : ℕ`. -/
theorem pow_mul_chebyshevS_eq_horadam {r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r) (k : ℕ) :
    σ ^ k * (Polynomial.Chebyshev.S R k).eval y = horadam 0 1 r s (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hy]
  | more k ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
    have h1 :
        σ ^ (k + 2) * (y * (Polynomial.Chebyshev.S R (k + 1)).eval y -
            (Polynomial.Chebyshev.S R k).eval y) =
          (σ * y) * (σ ^ (k + 1) * (Polynomial.Chebyshev.S R (k + 1)).eval y) -
            σ ^ 2 * (σ ^ k * (Polynomial.Chebyshev.S R k).eval y) := by
      ring
    have hidx : k + 2 + 1 = (k + 1) + 2 := by ring
    rw [h1, hy, hσ, ih1, ih0, hidx, horadam_add_two 0 1 r s (k + 1)]
    rw [horadam_add_two 0 1 r s k]
    ring

private theorem horadam_add_two_mul {p q r s : R} (m k : ℕ) :
    horadam p q r s (k + 2 * m) =
      horadamSum r s m * horadam p q r s (k + m) - (-s) ^ m * horadam p q r s k := by
  induction m using Nat.twoStepInduction generalizing k with
  | zero =>
    simp
    ring
  | one =>
    simp only [mul_one, horadamSum_one, pow_one]
    rw [horadam_add_two]
    ring
  | more m ih0 ih1 =>
    have hstep :
        horadam p q r s (k + 2 * (m + 2)) =
          r * horadam p q r s ((k + 1) + 2 * (m + 1)) +
            s * horadam p q r s ((k + 2) + 2 * m) := by
      have i1 : k + 2 * (m + 2) = k + 2 * m + 2 + 2 := by ring
      have i2 : (k + 1) + 2 * (m + 1) = k + 2 * m + 2 + 1 := by ring
      have i3 : (k + 2) + 2 * m = k + 2 * m + 2 := by ring
      rw [i1, i2, i3, horadam_add_two]
    rw [hstep, ih1 (k + 1), ih0 (k + 2)]
    have idx1 : k + 1 + (m + 1) = k + (m + 2) := by ring
    have idx2 : k + 2 + m = k + (m + 2) := by ring
    rw [idx1, idx2, horadam_add_two p q r s k, horadamSum_add_two r s m]
    have hpow1 : (-s) ^ (m + 1) = (-s) ^ m * (-s) := by rw [pow_succ]
    have hpow2 : (-s) ^ (m + 2) = (-s) ^ m * s ^ 2 := by
      rw [pow_add]
      ring
    rw [hpow1, hpow2]
    ring

/-- **Horadam Multi-Section Theorem.** For all `p, q, r, s : R` and `m, l, n : ℕ`, the arithmetic
subsequence `n ↦ horadam p q r s (m * n + l)` is the Horadam sequence
`horadam (horadam p q r s l) (horadam p q r s (m + l)) (horadamSum r s m) (-((-s) ^ m)) n`. -/
theorem horadam_mul_add (p q r s : R) (m l n : ℕ) :
    horadam p q r s (m * n + l) =
      horadam (horadam p q r s l) (horadam p q r s (m + l)) (horadamSum r s m) (-((-s) ^ m)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hstep := horadam_add_two_mul (p := p) (q := q) (r := r) (s := s) m (m * n + l)
    have i1 : m * n + l + 2 * m = m * (n + 2) + l := by ring
    have i2 : m * n + l + m = m * (n + 1) + l := by ring
    rw [i1, i2] at hstep
    rw [hstep, ih1, ih0, horadam_add_two]
    ring

/-- **Lucas Multi-Section Theorem (inhomogeneous form).** Whenever `1 ≤ n` or `l = 0`,
`horadam 0 1 r s (m * n + l)` expands in terms of `horadam 0 1 (horadamSum r s m) (-((-s) ^ m))`
at indices `n` and `n - 1`. -/
theorem horadam_zero_one_mul_add (r s : R) (m l n : ℕ) (h : 1 ≤ n ∨ l = 0) :
    horadam 0 1 r s (m * n + l) =
      horadam 0 1 r s (m + l) * horadam 0 1 (horadamSum r s m) (-((-s) ^ m)) n +
        horadam 0 1 r s l * (-((-s) ^ m)) *
          horadam 0 1 (horadamSum r s m) (-((-s) ^ m)) (n - 1) := by
  rw [horadam_mul_add]
  rcases n with _ | k
  · rcases h with hn | rfl
    · omega
    · simp
  · rw [horadam_succ_eq_lucasU, ← horadam_zero_one_eq_lucasU, ← horadam_zero_one_eq_lucasU,
      Nat.add_sub_cancel]
    ring

/-- **Two-sided Lucas Multi-Section Theorem over a field `K`.** When `s ≠ 0`,
`horadam 0 1 r s (m * n + l)` expands via `lucasUZ` for all `m, l, n : ℕ` (including `n = 0`). -/
theorem horadam_zero_one_mul_add_lucasUZ {K : Type*} [Field K] (r : K) {s : K} (hs : s ≠ 0)
    (m l n : ℕ) :
    horadam 0 1 r s (m * n + l) =
      horadam 0 1 r s (m + l) * lucasUZ (horadamSum r s m) ((-s) ^ m) n +
        horadam 0 1 r s l * (-((-s) ^ m)) *
          lucasUZ (horadamSum r s m) ((-s) ^ m) ((n : ℤ) - 1) := by
  rcases n with _ | k
  · have hsm : (-s) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr hs)
    have hm1 : (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
    rw [mul_zero, zero_add, Nat.cast_zero, lucasUZ_zero, mul_zero, zero_add, hm1,
      lucasUZ_neg_natCast, lucasU_one, pow_one]
    field_simp
  · have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    have h1 := horadam_zero_one_eq_lucasU (horadamSum r s m) (-((-s) ^ m)) (k + 1)
    have h2 := horadam_zero_one_eq_lucasU (horadamSum r s m) (-((-s) ^ m)) k
    rw [neg_neg] at h1 h2
    rw [hk, lucasUZ_natCast, lucasUZ_natCast, ← h1, ← h2]
    simpa only [Nat.add_sub_cancel] using
      horadam_zero_one_mul_add r s m l (k + 1) (Or.inl (by omega))

/-- **Homogeneous Lucas Multi-Section Theorem.** For all `r, s : R` and `m, n : ℕ`,
`horadam 0 1 r s (m * n) = horadam 0 1 r s m * horadam 0 1 (horadamSum r s m) (-((-s) ^ m)) n`. -/
theorem horadam_zero_one_mul (r s : R) (m n : ℕ) :
    horadam 0 1 r s (m * n) =
      horadam 0 1 r s m * horadam 0 1 (horadamSum r s m) (-((-s) ^ m)) n := by
  have h := horadam_zero_one_mul_add r s m 0 n (Or.inr rfl)
  simpa only [add_zero, horadam_zero, zero_mul, add_zero] using h

/-- **Ordinary generating function for `horadam 0 1 r s`.** Over any commutative ring `R`,
`(1 - C r * X - C s * X ^ 2) * ∑_{n ≥ 0} horadam 0 1 r s n * X^n = X` in `PowerSeries R`. -/
theorem ogf_horadam_zero_one (r s : R) :
    (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) *
        PowerSeries.mk (horadam 0 1 r s) =
      PowerSeries.X := by
  have h := one_sub_C_mul_X_sub_C_mul_X_sq_mul_mk (horadam 0 1 r s) r s
    (horadam_add_two 0 1 r s)
  simpa using h

/-- **Ordinary generating function for general Horadam sequences.** Over any commutative ring `R`,
`(1 - C r * X - C s * X ^ 2) * ∑_{n ≥ 0} horadam p q r s n * X^n = C p - C (p * r - q) * X`. -/
theorem ogf_horadam (p q r s : R) :
    (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) *
        PowerSeries.mk (horadam p q r s) =
      PowerSeries.C p - PowerSeries.C (p * r - q) * PowerSeries.X :=
  one_sub_C_mul_X_sub_C_mul_X_sq_mul_mk (horadam p q r s) r s (horadam_add_two p q r s)

/-- **Multi-section ordinary generating function for Horadam sequences.** For all `p, q, r, s : R`
and `m, l : ℕ`,
`(1 - C (horadamSum r s m) * X + C ((-s) ^ m) * X ^ 2)` times
`∑_{n ≥ 0} horadam p q r s (m * n + l) * X^n` equals
`C (horadam p q r s l) - C (horadam p q r s l * horadamSum r s m - horadam p q r s (m + l)) * X`.
-/
theorem ogf_horadam_multisection (p q r s : R) (m l : ℕ) :
    (1 - PowerSeries.C (horadamSum r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ horadam p q r s (m * n + l)) =
      PowerSeries.C (horadam p q r s l) -
        PowerSeries.C (horadam p q r s l * horadamSum r s m - horadam p q r s (m + l)) *
          PowerSeries.X := by
  have hsub :
      (fun n ↦ horadam p q r s (m * n + l)) =
        horadam (horadam p q r s l) (horadam p q r s (m + l)) (horadamSum r s m) (-((-s) ^ m)) :=
    funext (horadam_mul_add p q r s m l)
  rw [hsub]
  have hogf := ogf_horadam (horadam p q r s l) (horadam p q r s (m + l))
    (horadamSum r s m) (-((-s) ^ m))
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using hogf

/-- **Multi-section ordinary generating function for `horadam 0 1 r s`.** -/
theorem ogf_horadam_zero_one_multisection (r s : R) (m l : ℕ) :
    (1 - PowerSeries.C (horadamSum r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ horadam 0 1 r s (m * n + l)) =
      PowerSeries.C (horadam 0 1 r s l) -
        PowerSeries.C (horadam 0 1 r s l * horadamSum r s m - horadam 0 1 r s (m + l)) *
          PowerSeries.X :=
  ogf_horadam_multisection 0 1 r s m l

/-- **Chebyshev `C` form of the Horadam multi-section generating function** whenever `σ ^ 2 = -s`
and `σ * y = r`. -/
theorem ogf_horadam_multisection_chebyshevC {p q r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r)
    (m l : ℕ) :
    (1 - PowerSeries.C (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ horadam p q r s (m * n + l)) =
      PowerSeries.C (horadam p q r s l) -
        PowerSeries.C
            (horadam p q r s l * (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) -
              horadam p q r s (m + l)) *
          PowerSeries.X := by
  rw [pow_mul_chebyshevC_eq_horadamSum hσ hy m]
  exact ogf_horadam_multisection p q r s m l

/-- **Alternative odd-index Horadam bisection (`horadamSum` form).** Over any commutative ring `R`,
`horadam p q r s (2 * m + 1) = horadam p q r s (m + 1) * horadamSum r s m - q * (-s) ^ m`. -/
theorem horadam_two_mul_add_one_eq (p q r s : R) (m : ℕ) :
    horadam p q r s (2 * m + 1) =
      horadam p q r s (m + 1) * horadamSum r s m - q * (-s) ^ m := by
  have h := horadam_mul_add p q r s m 1 2
  have i1 : m * 2 + 1 = 2 * m + 1 := by ring
  rw [i1] at h
  rw [h, horadam_add_two _ _ _ _ 0, horadam_one, horadam_zero]
  rw [horadam_one]
  ring

/-- **Alternative even-index Horadam bisection (`horadamSum` form).** Over any commutative ring `R`,
`horadam p q r s (2 * m) = horadam p q r s m * horadamSum r s m - p * (-s) ^ m`. -/
theorem horadam_two_mul_eq (p q r s : R) (m : ℕ) :
    horadam p q r s (2 * m) =
      horadam p q r s m * horadamSum r s m - p * (-s) ^ m := by
  have h := horadam_mul_add p q r s m 0 2
  have i1 : m * 2 + 0 = 2 * m := by ring
  rw [i1] at h
  rw [h, horadam_add_two _ _ _ _ 0, horadam_one, horadam_zero, add_zero]
  rw [horadam_zero]
  ring

/-- **Alternative odd-index Lucas bisection (`horadamSum` form).** Over any commutative ring `R`,
`horadam 0 1 r s (2 * m + 1) = horadam 0 1 r s (m + 1) * horadamSum r s m - (-s) ^ m`. -/
theorem horadam_zero_one_two_mul_add_one_eq (r s : R) (m : ℕ) :
    horadam 0 1 r s (2 * m + 1) =
      horadam 0 1 r s (m + 1) * horadamSum r s m - (-s) ^ m := by
  simpa using horadam_two_mul_add_one_eq (0 : R) 1 r s m

/-- **Even-index Lucas bisection (`horadamSum` form).** Over any commutative ring `R`,
`horadam 0 1 r s (2 * m) = horadam 0 1 r s m * horadamSum r s m`. -/
theorem horadam_zero_one_two_mul_eq (r s : R) (m : ℕ) :
    horadam 0 1 r s (2 * m) = horadam 0 1 r s m * horadamSum r s m := by
  simpa using horadam_two_mul_eq (0 : R) 1 r s m

/-- **Alternative odd-index Lucas bisection (Chebyshev `C` form).** Whenever `σ ^ 2 = -s` and
`σ * y = r`,
`horadam 0 1 r s (2 * m + 1) = horadam 0 1 r s (m + 1) * (σ ^ m * (C R m).eval y) - (-s) ^ m`. -/
theorem horadam_zero_one_two_mul_add_one {r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r)
    (m : ℕ) :
    horadam 0 1 r s (2 * m + 1) =
      horadam 0 1 r s (m + 1) * (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) - (-s) ^ m := by
  rw [pow_mul_chebyshevC_eq_horadamSum hσ hy m]
  exact horadam_zero_one_two_mul_add_one_eq r s m

/-- **Alternative odd-index Lucas bisection (shifted Chebyshev `C` form).** Whenever `σ ^ 2 = -s`
and `σ * y = r`, `horadam 0 1 r s (2 * m + 1)` equals
`horadam 0 1 r s m * (σ ^ (m + 1) * (C R (m + 1)).eval y) + (-s) ^ m`. -/
theorem horadam_zero_one_two_mul_add_one_alt {r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r)
    (m : ℕ) :
    horadam 0 1 r s (2 * m + 1) =
      horadam 0 1 r s m * (σ ^ (m + 1) * (Polynomial.Chebyshev.C R (m + 1)).eval y) + (-s) ^ m := by
  rcases m with _ | k
  · simp
  · rw [← pow_mul_chebyshevS_eq_horadam hσ hy (2 * (k + 1)),
      ← pow_mul_chebyshevS_eq_horadam hσ hy k]
    have hS := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_two_mul_eq_add_one R (k + 1))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hS
    have i1 : (2 : ℤ) * ((k : ℤ) + 1) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    have i2 : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
    have i3 : ((k : ℤ) + 1) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [i1, i2, i3] at hS
    rw [hS]
    have hpow2 : σ ^ (2 * (k + 1)) = (-s) ^ (k + 1) := by rw [pow_mul, hσ]
    have hpow_split : σ ^ (2 * (k + 1)) = σ ^ k * σ ^ (k + 2) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      σ ^ (2 * (k + 1)) *
          ((Polynomial.Chebyshev.S R k).eval y * (Polynomial.Chebyshev.C R (k + 2)).eval y + 1)
        = (σ ^ k * (Polynomial.Chebyshev.S R k).eval y) *
            (σ ^ (k + 2) * (Polynomial.Chebyshev.C R (k + 2)).eval y) + σ ^ (2 * (k + 1)) := by
            nth_rw 1 [hpow_split]
            ring
      _ = (σ ^ k * (Polynomial.Chebyshev.S R k).eval y) *
            (σ ^ (k + 2) * (Polynomial.Chebyshev.C R (k + 2)).eval y) + (-s) ^ (k + 1) := by
            rw [hpow2]

/-- **Even-index Lucas bisection (Chebyshev `C` form).** Whenever `σ ^ 2 = -s` and `σ * y = r`,
`horadam 0 1 r s (2 * m) = horadam 0 1 r s m * (σ ^ m * (C R m).eval y)`. -/
theorem horadam_zero_one_two_mul {r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m : ℕ) :
    horadam 0 1 r s (2 * m) =
      horadam 0 1 r s m * (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) := by
  rw [pow_mul_chebyshevC_eq_horadamSum hσ hy m]
  exact horadam_zero_one_two_mul_eq r s m

/-- **Alternative odd-index Horadam bisection (Chebyshev `C` form).** Whenever `σ ^ 2 = -s` and
`σ * y = r`,
`horadam p q r s (2 * m + 1) = horadam p q r s (m + 1) * (σ ^ m * (C R m).eval y) - q * (-s) ^ m`.
-/
theorem horadam_two_mul_add_one {p q r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m : ℕ) :
    horadam p q r s (2 * m + 1) =
      horadam p q r s (m + 1) * (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) - q * (-s) ^ m := by
  rw [pow_mul_chebyshevC_eq_horadamSum hσ hy m]
  exact horadam_two_mul_add_one_eq p q r s m

/-- **Alternative even-index Horadam bisection (Chebyshev `C` form).** Whenever `σ ^ 2 = -s` and
`σ * y = r`,
`horadam p q r s (2 * m) = horadam p q r s m * (σ ^ m * (C R m).eval y) - p * (-s) ^ m`. -/
theorem horadam_two_mul {p q r s σ y : R} (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m : ℕ) :
    horadam p q r s (2 * m) =
      horadam p q r s m * (σ ^ m * (Polynomial.Chebyshev.C R m).eval y) - p * (-s) ^ m := by
  rw [pow_mul_chebyshevC_eq_horadamSum hσ hy m]
  exact horadam_two_mul_eq p q r s m

end CommRing

/-! ### Non-vacuity and sharpness witnesses on `ℕ`, `ℤ`, `ℚ`, and `ℂ` -/

private lemma fib_trisection_nat (l n : ℕ) :
    Nat.fib (3 * n + l) = horadam (Nat.fib l) (Nat.fib (3 + l)) 4 1 n := by
  have hz :
      (Nat.fib (3 * n + l) : ℤ) =
        ((horadam (Nat.fib l) (Nat.fib (3 + l)) 4 1 n : ℕ) : ℤ) := by
    have hcast := horadam_map (Nat.castRingHom ℤ) (Nat.fib l) (Nat.fib (3 + l)) 4 1 n
    have hcast' :
        ((horadam (Nat.fib l) (Nat.fib (3 + l)) 4 1 n : ℕ) : ℤ) =
          horadam (Nat.fib l : ℤ) (Nat.fib (3 + l) : ℤ) 4 1 n := hcast
    rw [hcast', ← lucasU_one_neg_one_eq_fib, ← horadam_zero_one_eq_lucasU]
    have h := horadam_mul_add (0 : ℤ) 1 1 1 3 l n
    have hs : horadamSum (1 : ℤ) 1 3 = 4 := by
      rw [horadamSum_eq_horadam]
      decide
    have hneg : -((-1 : ℤ) ^ 3) = 1 := by norm_num
    have h0 : horadam (0 : ℤ) 1 1 1 l = (Nat.fib l : ℤ) := by
      rw [horadam_zero_one_eq_lucasU, lucasU_one_neg_one_eq_fib]
    have h3 : horadam (0 : ℤ) 1 1 1 (3 + l) = (Nat.fib (3 + l) : ℤ) := by
      rw [horadam_zero_one_eq_lucasU, lucasU_one_neg_one_eq_fib]
    rw [h, hs, hneg, h0, h3]
  exact Nat.cast_inj.mp hz

/-- Fibonacci trisection witnesses `F_{3n} = horadam 0 2 4 1 n`,
`F_{3n + 1} = horadam 1 3 4 1 n`, and `F_{3n + 2} = horadam 1 5 4 1 n` on `ℕ`. -/
example (n : ℕ) :
    Nat.fib (3 * n) = horadam 0 2 4 1 n ∧
      Nat.fib (3 * n + 1) = horadam 1 3 4 1 n ∧
      Nat.fib (3 * n + 2) = horadam 1 5 4 1 n := by
  have hf0 : Nat.fib 0 = 0 := by decide
  have hf1 : Nat.fib 1 = 1 := by decide
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa [hf0, hf3] using fib_trisection_nat 0 n
  · simpa [hf1, hf4] using fib_trisection_nat 1 n
  · simpa [hf2, hf5] using fib_trisection_nat 2 n

/-- Elkins closed-form witness at `(5, 2)`: `Polynomial.lucasTriangle 5 2 = 5` on `ℕ` and `ℚ`. -/
example :
    Polynomial.lucasTriangle 5 2 = 5 ∧
      (Polynomial.lucasTriangle 5 2 : ℚ) =
        ((5 * (5 - 1 - 2)! : ℕ) : ℚ) / ((2 ! * (5 - 2 * 2)! : ℕ) : ℚ) := by
  refine ⟨by decide, Polynomial.lucasTriangle_cast_eq_div (K := ℚ) (by decide) (by decide)⟩

/-- **Sharpness witness for the Horadam multi-section trace:** replacing `horadamSum 1 1 3 = 4` by
the naive power `1 ^ 3 = 1` fails for `(r, s) = (1, 1), m = 3, l = 0, n = 2` (`8 ≠ 2`), whereas
`horadamSum 1 1 3 = 4` gives the exact identity. -/
example :
    horadam (0 : ℤ) 1 1 1 (3 * 2 + 0) ≠
        horadam (horadam (0 : ℤ) 1 1 1 0) (horadam (0 : ℤ) 1 1 1 3) ((1 : ℤ) ^ 3)
          (-((-(1 : ℤ)) ^ 3)) 2 ∧
      horadam (0 : ℤ) 1 1 1 (3 * 2 + 0) =
        horadam (horadam (0 : ℤ) 1 1 1 0) (horadam (0 : ℤ) 1 1 1 3) (horadamSum (1 : ℤ) 1 3)
          (-((-(1 : ℤ)) ^ 3)) 2 := by
  refine ⟨by decide, horadam_mul_add 0 1 1 1 3 0 2⟩

/-- Complex branch-cut sign-twist witness on `ℂ`: at `s = 1` and `m = 3`,
`complexSignTwist one_ne_zero 3 = -1` (so `(√(-1))^3 / √((-1)^3) = -1 ≠ 1`), and
`horadamSum (1 : ℂ) 1 3 = Complex.I ^ 3 * (Polynomial.Chebyshev.C ℂ 3).eval (1 / Complex.I)`. -/
example :
    ((Polynomial.Chebyshev.complexSignTwist (s := (1 : ℂ)) one_ne_zero 3 : ℂˣ) : ℂ) = -1 ∧
      horadamSum (1 : ℂ) 1 3 =
        Complex.I ^ 3 * (Polynomial.Chebyshev.C ℂ 3).eval (1 / Complex.I) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Chebyshev.complexSignTwist_def]
    have hpow : (-(1 : ℂ)) ^ (3 : ℤ) = -1 := by norm_num
    rw [hpow, Complex.sqrt_neg_one]
    have hi3 : Complex.I ^ (3 : ℤ) = -Complex.I := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
        show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq, neg_one_mul]
    rw [hi3, neg_div, div_self Complex.I_ne_zero]
  · symm
    exact pow_mul_chebyshevC_div_eq_horadamSum (K := ℂ) Complex.I_sq Complex.I_ne_zero 3

end LinearRecurrence
