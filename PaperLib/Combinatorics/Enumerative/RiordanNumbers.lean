module

public import PaperLib.Combinatorics.Enumerative.Riordan
public import PaperLib.Combinatorics.Enumerative.CentralTrinomial

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Riordan Generating Series, D-Finite Recurrence, Bernhart Composition, and Trinomial Formula

Building on `PaperLib.Combinatorics.Enumerative.Riordan` (`Nat.riordan`, OEIS A005043, and the
Motzkin--Riordan identity $M_n = R_n + R_{n + 1}$), this module establishes complementary
subtraction $R_{n + 1} = M_n - R_n$, exact positivity ($R_n > 0 \iff n \ne 1$), step-two and
one-step monotonicity, generating-series identities for `PowerSeries.riordanSeries` (including its
quadratic functional equation, uniqueness, first-order linear ODE, and Bernhart's noncrossing
composition equation $(1 + X^2 / (1 - X))(X R(X)) = R(X)$), the D-finite three-term recurrence
$(n + 1) R_n = (n - 1)(2 R_{n - 1} + 3 R_{n - 2})$, and the central trinomial difference formula
$R_n = C_n - [X^{n - 1}](1 + X + X^2)^n$ ($n \ge 1$).

## Main declarations

- `Nat.riordan_add_riordan_succ`, `Nat.riordan_succ`, `Nat.riordan_le_motzkin`,
  `Nat.riordan_le_add_two`, `Nat.riordan_lt_add_two`, `Nat.riordan_pos_of_ne_one`,
  `Nat.riordan_eq_zero_iff`.
- `PowerSeries.riordanSeries`, `PowerSeries.one_add_X_mul_riordanSeries`,
  `PowerSeries.one_add_X_mul_riordanSeries_sq`, `PowerSeries.riordanSeries_eq`,
  `PowerSeries.eq_riordanSeries_iff`, `PowerSeries.existsUnique_riordanSeries`,
  `PowerSeries.riordanSeries_ode`.
- `PowerSeries.singletonFreeCumulant`, `PowerSeries.one_sub_X_mul_singletonFreeCumulant`,
  `PowerSeries.subst_singletonFreeCumulant_X_mul_riordanSeries`,
  `PowerSeries.subst_singletonFreeCumulant_eq_iff`.
- `Nat.riordan_add_two_mul`, `Nat.riordan_recurrence`, `Nat.riordan_le_succ`,
  `Nat.riordan_lt_succ`, `Nat.two_mul_riordan_le_motzkin`, `Nat.riordan_eight`,
  `Nat.riordan_ten`, `Nat.riordan_even_values`.
- `Nat.coeff_one_add_X_add_X_sq_pow_symm`, `Nat.coeff_one_add_X_add_X_sq_pow_le_succ`,
  `Nat.coeff_one_add_X_add_X_sq_pow_pred_le_centralTrinomial`,
  `Nat.coeff_one_add_X_add_X_sq_pow_sub_two_add_motzkin`,
  `Nat.riordan_add_coeff_one_add_X_add_X_sq_pow_pred`, `Nat.riordan_eq_centralTrinomial_sub`.

## References

* Ethan Yi-Heng Liu, *On the Structure and Generators of the nth-order Chromatic Algebra*,
  arXiv:2401.06095 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### Motzkin complementarity, step-two monotonicity, and exact positivity -/

namespace Nat

/-- Complementary Motzkin identity: `Nat.riordan n + Nat.riordan (n + 1) = Nat.motzkin n`. -/
theorem riordan_add_riordan_succ (n : ℕ) : riordan n + riordan (n + 1) = motzkin n :=
  (motzkin_eq_riordan_add_riordan_succ n).symm

/-- Successor subtraction formula `Nat.riordan (n + 1) = Nat.motzkin n - Nat.riordan n`. -/
theorem riordan_succ (n : ℕ) : riordan (n + 1) = motzkin n - riordan n := by
  have h := motzkin_eq_riordan_add_riordan_succ n
  omega

/-- Every Riordan number is bounded above by the corresponding Motzkin number:
`Nat.riordan n ≤ Nat.motzkin n`. -/
theorem riordan_le_motzkin (n : ℕ) : riordan n ≤ motzkin n := by
  have h := motzkin_eq_riordan_add_riordan_succ n
  omega

/-- Step-two monotonicity: `Nat.riordan n ≤ Nat.riordan (n + 2)` for every `n : ℕ`. -/
theorem riordan_le_add_two (n : ℕ) : riordan n ≤ riordan (n + 2) := by
  have h1 := riordan_add_riordan_succ n
  have h2 := riordan_add_riordan_succ (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at h2
  have hm := motzkin_le_succ n
  omega

/-- Strict step-two monotonicity for `n ≥ 1`: `Nat.riordan n < Nat.riordan (n + 2)`. -/
theorem riordan_lt_add_two {n : ℕ} (hn : 1 ≤ n) : riordan n < riordan (n + 2) := by
  have h1 := riordan_add_riordan_succ n
  have h2 := riordan_add_riordan_succ (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at h2
  have hm := motzkin_lt_succ hn
  omega

/-- Every Riordan number except `Nat.riordan 1` is strictly positive. -/
theorem riordan_pos_of_ne_one {n : ℕ} (hn : n ≠ 1) : 0 < riordan n := by
  rcases n with _ | _ | m
  · simp
  · exact absurd rfl hn
  · exact riordan_pos_of_two_le (by omega)

/-- `Nat.riordan n = 0` if and only if `n = 1`. -/
theorem riordan_eq_zero_iff {n : ℕ} : riordan n = 0 ↔ n = 1 := by
  constructor
  · intro h; by_contra hne; exact (riordan_pos_of_ne_one hne).ne' h
  · rintro rfl; exact riordan_one

end Nat

/-! ### Riordan generating series, functional equation, ODE, and Bernhart composition -/

namespace PowerSeries

open scoped PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The ordinary generating series $\sum_{n \ge 0} R_n X^n \in R\llbracket X \rrbracket$ of the
Riordan numbers over a semiring `R`. -/
@[expose] def riordanSeries : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.riordan n : R)

/-- Unfolding formula for `PowerSeries.riordanSeries`. -/
theorem riordanSeries_def :
    riordanSeries R = PowerSeries.mk fun n ↦ (Nat.riordan n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PowerSeries.riordanSeries R` is `(Nat.riordan n : R)`. -/
@[simp, grind =]
theorem coeff_riordanSeries (n : ℕ) : coeff n (riordanSeries R) = (Nat.riordan n : R) := by
  rw [riordanSeries_def, coeff_mk]

/-- The constant coefficient of `PowerSeries.riordanSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_riordanSeries : constantCoeff (riordanSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_riordanSeries, Nat.riordan_zero, Nat.cast_one]

/-- Semiring homomorphisms preserve `PowerSeries.riordanSeries`. -/
@[simp]
theorem map_riordanSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (riordanSeries R).map f = riordanSeries S := by
  ext n; simp

variable (R)

/-- Linear Motzkin relation for `PowerSeries.riordanSeries`: over every semiring `R`,
`(1 + X) * riordanSeries R = 1 + X * motzkinSeries R`. -/
theorem one_add_X_mul_riordanSeries :
    (1 + X) * riordanSeries R = 1 + X * motzkinSeries R := by
  ext n
  rw [add_mul, one_mul, map_add, map_add, coeff_riordanSeries]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_riordanSeries, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.add_one_ne_zero n), zero_add, coeff_succ_X_mul,
      coeff_motzkinSeries, add_comm (Nat.riordan (n + 1) : R), ← Nat.cast_add,
      Nat.riordan_add_riordan_succ]

private theorem one_add_X_mul_riordanSeries_sq_int :
    (1 + X) * riordanSeries ℤ ^ 2 = motzkinSeries ℤ := by
  have hlin := one_add_X_mul_riordanSeries ℤ
  have hmot := motzkinSeries_eq ℤ
  have hsq : (1 + X) * ((1 + X) * riordanSeries ℤ ^ 2) = (1 + X) * motzkinSeries ℤ := by
    calc
      (1 + X) * ((1 + X) * riordanSeries ℤ ^ 2)
          = ((1 + X) * riordanSeries ℤ) ^ 2 := by ring
      _ = (1 + X * motzkinSeries ℤ) ^ 2 := by rw [hlin]
      _ = (X ^ 2 * motzkinSeries ℤ ^ 2 + X * motzkinSeries ℤ + 1) +
            X * motzkinSeries ℤ := by ring
      _ = motzkinSeries ℤ + X * motzkinSeries ℤ := by rw [hmot]
      _ = (1 + X) * motzkinSeries ℤ := by ring
  have hunit : IsUnit (1 + X : ℤ⟦X⟧) := by rw [isUnit_iff_constantCoeff]; simp
  exact hunit.mul_left_cancel hsq

private theorem one_add_X_mul_riordanSeries_sq_nat :
    (1 + X) * riordanSeries ℕ ^ 2 = motzkinSeries ℕ := by
  ext n
  apply Nat.cast_injective (R := ℤ)
  have h := congrArg (fun φ : ℤ⟦X⟧ ↦ coeff n φ) one_add_X_mul_riordanSeries_sq_int
  have hmap : (PowerSeries.map (Nat.castRingHom ℤ)) ((1 + X) * riordanSeries ℕ ^ 2) =
      (1 + X) * riordanSeries ℤ ^ 2 := by simp
  rw [← hmap, coeff_map] at h
  simpa using h

/-- Motzkin square identity for `PowerSeries.riordanSeries`: over every semiring `R`,
`(1 + X) * riordanSeries R ^ 2 = motzkinSeries R`. -/
theorem one_add_X_mul_riordanSeries_sq :
    (1 + X) * riordanSeries R ^ 2 = motzkinSeries R := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R)) one_add_X_mul_riordanSeries_sq_nat
  simpa using h

/-- **Riordan quadratic functional equation.** Over every semiring `R`,
`X * (1 + X) * riordanSeries R ^ 2 + 1 = (1 + X) * riordanSeries R`. -/
theorem riordanSeries_eq :
    X * (1 + X) * riordanSeries R ^ 2 + 1 = (1 + X) * riordanSeries R := by
  rw [mul_assoc, one_add_X_mul_riordanSeries_sq R, add_comm, one_add_X_mul_riordanSeries R]

/-- Generating series $1 + X^2 / (1 - X) = 1 + X^2 \sum_{n \ge 0} X^n$ whose coefficients are
$1$ at degree $0$, $0$ at degree $1$, and $1$ at every degree $n \ge 2$ (the free cumulant series
for noncrossing partitions without singleton blocks). -/
@[expose] noncomputable def singletonFreeCumulant : PowerSeries R :=
  1 + X ^ 2 * mk 1

/-- Unfolding formula for `PowerSeries.singletonFreeCumulant`. -/
theorem singletonFreeCumulant_def : singletonFreeCumulant R = 1 + X ^ 2 * mk 1 := rfl

variable {R}

/-- The degree-`0` coefficient of `PowerSeries.singletonFreeCumulant R` is `1`. -/
@[simp, grind =]
theorem coeff_singletonFreeCumulant_zero : coeff 0 (singletonFreeCumulant R) = 1 := by
  rw [singletonFreeCumulant_def, map_add, coeff_one, coeff_X_pow_mul']; simp

/-- The degree-`1` coefficient of `PowerSeries.singletonFreeCumulant R` is `0`. -/
@[simp, grind =]
theorem coeff_singletonFreeCumulant_one : coeff 1 (singletonFreeCumulant R) = 0 := by
  rw [singletonFreeCumulant_def, map_add, coeff_one, coeff_X_pow_mul']; simp

/-- Every coefficient of `PowerSeries.singletonFreeCumulant R` in degree `n + 2` is `1`. -/
@[simp, grind =]
theorem coeff_singletonFreeCumulant_add_two (n : ℕ) :
    coeff (n + 2) (singletonFreeCumulant R) = 1 := by
  rw [singletonFreeCumulant_def, map_add, coeff_one, coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.add_one_ne_zero (n + 1)), zero_add]
  split_ifs with h
  · simp
  · omega

/-- Explicit coefficient formula for `PowerSeries.singletonFreeCumulant R`. -/
theorem coeff_singletonFreeCumulant (n : ℕ) :
    coeff n (singletonFreeCumulant R) = if n = 1 then 0 else 1 := by
  rcases n with _ | _ | n <;> simp

/-- The constant coefficient of `PowerSeries.singletonFreeCumulant R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_singletonFreeCumulant : constantCoeff (singletonFreeCumulant R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_singletonFreeCumulant_zero]

/-- Semiring homomorphisms preserve `PowerSeries.singletonFreeCumulant`. -/
@[simp]
theorem map_singletonFreeCumulant {S : Type*} [Semiring S] (f : R →+* S) :
    (singletonFreeCumulant R).map f = singletonFreeCumulant S := by
  ext n; rw [coeff_map, coeff_singletonFreeCumulant, coeff_singletonFreeCumulant]
  split_ifs <;> simp

end Semiring

section Ring

variable {R : Type*} [Ring R]

private lemma coeff_succ_one_add_X_mul_eq (F : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 + X) * F) = coeff (n + 1) F + coeff n F := by
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul]

private lemma coeff_succ_X_mul_one_add_X_mul_sq (F : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X * (1 + X) * F ^ 2 + 1) =
      coeff n (F ^ 2) + if n = 0 then 0 else coeff (n - 1) (F ^ 2) := by
  rw [map_add, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.add_one_ne_zero n),
    add_zero, mul_assoc, coeff_succ_X_mul, add_mul, one_mul, map_add]
  cases n with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul]; simp

/-- Over any ring `R`, a formal power series `F` equals `PowerSeries.riordanSeries R` if and
only if it solves `X * (1 + X) * F ^ 2 + 1 = (1 + X) * F`. -/
theorem eq_riordanSeries_iff {F : R⟦X⟧} :
    F = riordanSeries R ↔ X * (1 + X) * F ^ 2 + 1 = (1 + X) * F := by
  constructor
  · rintro rfl; exact riordanSeries_eq R
  · intro hF
    have hcoeff : ∀ n : ℕ, coeff n F = coeff n (riordanSeries R) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero => simpa using (congrArg (coeff 0) hF).symm
        | succ m =>
          have h1 := congrArg (coeff (m + 1)) hF
          have h2 := congrArg (coeff (m + 1)) (riordanSeries_eq R)
          rw [coeff_succ_one_add_X_mul_eq, coeff_succ_X_mul_one_add_X_mul_sq] at h1 h2
          have hsq : coeff m (F ^ 2) = coeff m (riordanSeries R ^ 2) := by
            rw [sq, sq, coeff_mul, coeff_mul]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp' := Finset.mem_antidiagonal.mp hp
            rw [ih p.1 (by omega), ih p.2 (by omega)]
          have hsq_prev : (if m = 0 then (0 : R) else coeff (m - 1) (F ^ 2)) =
              (if m = 0 then (0 : R) else coeff (m - 1) (riordanSeries R ^ 2)) := by
            split_ifs with hm
            · rfl
            · rw [sq, sq, coeff_mul, coeff_mul]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp' := Finset.mem_antidiagonal.mp hp
              rw [ih p.1 (by omega), ih p.2 (by omega)]
          have hm : coeff m F = coeff m (riordanSeries R) := ih m (Nat.lt_succ_self m)
          have hsum : coeff (m + 1) F + coeff m F =
              coeff (m + 1) (riordanSeries R) + coeff m (riordanSeries R) := by
            rw [← h1, hsq, hsq_prev, h2]
          rw [hm] at hsum
          exact add_right_cancel hsum
    ext n; exact hcoeff n

variable (R) in
/-- Existence and uniqueness of the solution to `X * (1 + X) * F ^ 2 + 1 = (1 + X) * F` in
`R⟦X⟧` over any ring `R`. -/
theorem existsUnique_riordanSeries :
    ∃! F : R⟦X⟧, X * (1 + X) * F ^ 2 + 1 = (1 + X) * F :=
  ⟨riordanSeries R, riordanSeries_eq R, fun _ hF ↦ eq_riordanSeries_iff.mpr hF⟩

private lemma one_sub_X_mul_mk_one : (1 - X) * (mk 1 : R⟦X⟧) = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub]
  cases n with | zero => simp | succ m => simp [coeff_succ_X_mul]

variable (R) in
/-- Clearing the geometric denominator on `PowerSeries.singletonFreeCumulant`:
`(1 - X) * singletonFreeCumulant R = 1 - X + X ^ 2`. -/
theorem one_sub_X_mul_singletonFreeCumulant :
    (1 - X) * singletonFreeCumulant R = 1 - X + X ^ 2 := by
  have hcomm : (1 - X : R⟦X⟧) * X ^ 2 = X ^ 2 * (1 - X) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_succ, ← pow_succ']
  rw [singletonFreeCumulant_def, mul_add, mul_one, ← mul_assoc, hcomm, mul_assoc,
    one_sub_X_mul_mk_one, mul_one]

end Ring

section CommRing

variable (R : Type*) [CommRing R]

private theorem riordanSeries_ode_int :
    (1 - 2 * X - 3 * X ^ 2) * (riordanSeries ℤ + X * d⁄dX (riordanSeries ℤ)) +
      2 * X * riordanSeries ℤ = 1 := by
  let Rz : ℤ⟦X⟧ := riordanSeries ℤ
  let V : ℤ⟦X⟧ := 2 * X * Rz - 1
  have hV2 : (1 + X) * V ^ 2 = 1 - 3 * X := by
    dsimp [V]; linear_combination 4 * X * (riordanSeries_eq ℤ)
  have hd_left : d⁄dX ((1 + X) * V ^ 2) = V ^ 2 + 2 * (1 + X) * V * d⁄dX V := by
    rw [Derivation.leibniz, map_add, derivative_one, derivative_X, zero_add, smul_eq_mul,
      smul_eq_mul, mul_one, derivative_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hd_right : d⁄dX (1 - 3 * X : ℤ⟦X⟧) = -3 := by
    rw [map_sub, derivative_one, zero_sub, show (3 : ℤ⟦X⟧) * X = C 3 * X from rfl,
      Derivation.leibniz, derivative_C, derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      mul_zero, add_zero]; rfl
  have hd1 : V ^ 2 + 2 * (1 + X) * V * d⁄dX V = -3 := by rw [← hd_left, hV2, hd_right]
  have hd2 : 2 * ((1 + X) ^ 2 * V * d⁄dX V) = 2 * (-2) := by
    linear_combination (1 + X) * hd1 - hV2
  have hd2' : (1 + X) ^ 2 * V * d⁄dX V = -2 := by
    ext n; have hn := congrArg (coeff n) hd2
    rw [show (2 : ℤ⟦X⟧) * ((1 + X) ^ 2 * V * d⁄dX V) =
      C 2 * ((1 + X) ^ 2 * V * d⁄dX V) from rfl,
      show (2 : ℤ⟦X⟧) * (-2) = C 2 * (-2) from rfl, coeff_C_mul, coeff_C_mul] at hn
    omega
  have hd3 : (1 + X) * (1 - 3 * X) * d⁄dX V = -2 * V := by
    calc (1 + X) * (1 - 3 * X) * d⁄dX V
        = (1 + X) * ((1 + X) * V ^ 2) * d⁄dX V := by rw [hV2]
      _ = V * ((1 + X) ^ 2 * V * d⁄dX V) := by ring
      _ = -2 * V := by rw [hd2']; ring
  have hdV : d⁄dX V = 2 * (Rz + X * d⁄dX Rz) := by
    dsimp [V]
    rw [map_sub, derivative_one, sub_zero, mul_assoc,
      show (2 : ℤ⟦X⟧) * (X * Rz) = C 2 * (X * Rz) from rfl, Derivation.leibniz,
      derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Derivation.leibniz,
      derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      show C (2 : ℤ) = (2 : ℤ⟦X⟧) from rfl]
    ring
  have hmain2 : 2 * ((1 - 2 * X - 3 * X ^ 2) * (Rz + X * d⁄dX Rz) + 2 * X * Rz - 1) = 0 := by
    have h13 : (1 + X) * (1 - 3 * X : ℤ⟦X⟧) = 1 - 2 * X - 3 * X ^ 2 := by ring
    rw [hdV, h13] at hd3; dsimp [V] at hd3; linear_combination hd3
  have hmain : (1 - 2 * X - 3 * X ^ 2) * (Rz + X * d⁄dX Rz) + 2 * X * Rz - 1 = 0 := by
    ext n; have hn := congrArg (coeff n) hmain2
    rw [show (2 : ℤ⟦X⟧) * ((1 - 2 * X - 3 * X ^ 2) * (Rz + X * d⁄dX Rz) + 2 * X * Rz - 1) =
      C 2 * ((1 - 2 * X - 3 * X ^ 2) * (Rz + X * d⁄dX Rz) + 2 * X * Rz - 1) from rfl,
      coeff_C_mul, map_zero] at hn
    rw [map_zero]; omega
  exact sub_eq_zero.mp hmain

private lemma map_derivative {S : Type*} [CommRing S] (f : R →+* S) (φ : R⟦X⟧) :
    (d⁄dX φ).map f = d⁄dX (φ.map f) := by
  ext n; simp [coeff_derivative]

/-- **First-order differential equation for `PowerSeries.riordanSeries`.** Over every commutative
ring `R`, $(1 - 2X - 3X^2)(R(X) + X R'(X)) + 2 X R(X) = 1$. -/
theorem riordanSeries_ode :
    (1 - 2 * X - 3 * X ^ 2) * (riordanSeries R + X * d⁄dX (riordanSeries R)) +
      2 * X * riordanSeries R = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) (riordanSeries_ode_int)
  simpa [map_ofNat, map_derivative] using h

/-- **Bernhart noncrossing composition equation.** Over every commutative ring `R`,
`(singletonFreeCumulant R).subst (X * riordanSeries R) = riordanSeries R`. -/
theorem subst_singletonFreeCumulant_X_mul_riordanSeries :
    (singletonFreeCumulant R).subst (X * riordanSeries R) = riordanSeries R := by
  let u : R⟦X⟧ := X * riordanSeries R
  have hu : HasSubst u := .of_constantCoeff_zero' (by simp [u])
  have h1 : (1 - u) * (singletonFreeCumulant R).subst u = 1 - u + u ^ 2 := by
    have h := congrArg (substAlgHom hu) (one_sub_X_mul_singletonFreeCumulant R)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, coe_substAlgHom, subst_X hu] at h
    simpa [u] using h
  have h2 : (1 - u) * riordanSeries R = 1 - u + u ^ 2 := by
    have hquad := riordanSeries_eq R; dsimp [u]; linear_combination -hquad
  have hunit : IsUnit (1 - u) := by rw [isUnit_iff_constantCoeff]; simp [u]
  exact hunit.mul_left_cancel (h1.trans h2.symm)

variable {R}

/-- Uniqueness characterization via Bernhart's composition equation: over any commutative ring `R`,
a formal power series `F` satisfies `(singletonFreeCumulant R).subst (X * F) = F` if and only if
`F = riordanSeries R`. -/
theorem subst_singletonFreeCumulant_eq_iff {F : R⟦X⟧} :
    (singletonFreeCumulant R).subst (X * F) = F ↔ F = riordanSeries R := by
  constructor
  · intro hF
    let u : R⟦X⟧ := X * F
    have hu : HasSubst u := .of_constantCoeff_zero' (by simp [u])
    have hsub : (1 - u) * (singletonFreeCumulant R).subst u = 1 - u + u ^ 2 := by
      have h := congrArg (substAlgHom hu) (one_sub_X_mul_singletonFreeCumulant R)
      simp only [map_add, map_sub, map_mul, map_pow, map_one, coe_substAlgHom, subst_X hu] at h
      simpa [u] using h
    change (singletonFreeCumulant R).subst u = F at hF
    rw [hF] at hsub
    refine eq_riordanSeries_iff.mpr ?_
    dsimp [u] at hsub; linear_combination -hsub
  · rintro rfl; exact subst_singletonFreeCumulant_X_mul_riordanSeries R

end CommRing

end PowerSeries

/-! ### D-finite three-term recurrence, monotonicity, and exact evaluations -/

namespace Nat

open scoped PowerSeries

private lemma coeff_riordan_add_X_mul_deriv (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.riordanSeries ℤ +
      PowerSeries.X * d⁄dX (PowerSeries.riordanSeries ℤ)) =
      ((k + 1 : ℕ) : ℤ) * (riordan k : ℤ) := by
  rw [map_add, PowerSeries.coeff_riordanSeries]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_riordanSeries]
    push_cast; ring

/-- **Shifted D-finite three-term recurrence for Riordan numbers** (Riordan 1975):
`(n + 3) * riordan (n + 2) = (n + 1) * (2 * riordan (n + 1) + 3 * riordan n)` for every `n : ℕ`.
-/
theorem riordan_add_two_mul (n : ℕ) :
    (n + 3) * riordan (n + 2) = (n + 1) * (2 * riordan (n + 1) + 3 * riordan n) := by
  let Rz : ℤ⟦X⟧ := PowerSeries.riordanSeries ℤ
  let W : ℤ⟦X⟧ := Rz + PowerSeries.X * d⁄dX Rz
  have hcoeff := congrArg (PowerSeries.coeff (n + 2)) (PowerSeries.riordanSeries_ode ℤ)
  have hmulW : PowerSeries.coeff (n + 2)
      ((1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2) * W) =
      ((n + 3 : ℕ) : ℤ) * (riordan (n + 2) : ℤ) -
        2 * ((n + 2 : ℕ) : ℤ) * (riordan (n + 1) : ℤ) -
        3 * ((n + 1 : ℕ) : ℤ) * (riordan n : ℤ) := by
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub,
      show (2 * PowerSeries.X : ℤ⟦X⟧) * W = PowerSeries.C 2 * (PowerSeries.X * W) by
        rw [mul_assoc]; rfl,
      show (3 * PowerSeries.X ^ 2 : ℤ⟦X⟧) * W = PowerSeries.C 3 * (PowerSeries.X ^ 2 * W) by
        rw [mul_assoc]; rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul']
    have hle : 2 ≤ n + 2 := by omega
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_riordan_add_X_mul_deriv, coeff_riordan_add_X_mul_deriv,
      coeff_riordan_add_X_mul_deriv]
    ring
  have hmulR : PowerSeries.coeff (n + 2) (2 * PowerSeries.X * Rz) =
      2 * (riordan (n + 1) : ℤ) := by
    rw [show (2 * PowerSeries.X : ℤ⟦X⟧) * Rz = PowerSeries.C 2 * (PowerSeries.X * Rz) by
        rw [mul_assoc]; rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_riordanSeries]
  have h1 : PowerSeries.coeff (n + 2) (1 : ℤ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.add_one_ne_zero (n + 1))]
  rw [map_add, hmulW, hmulR, h1] at hcoeff
  have hz : ((n + 3 : ℕ) : ℤ) * (riordan (n + 2) : ℤ) =
      ((n + 1 : ℕ) : ℤ) * (2 * (riordan (n + 1) : ℤ) + 3 * (riordan n : ℤ)) := by
    push_cast at hcoeff ⊢; linarith
  exact_mod_cast hz

/-- **D-finite three-term recurrence for Riordan numbers** (Riordan 1975, p. 219):
for every `n ≥ 2`,
`(n + 1) * riordan n = (n - 1) * (2 * riordan (n - 1) + 3 * riordan (n - 2))`. -/
theorem riordan_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) * riordan n = (n - 1) * (2 * riordan (n - 1) + 3 * riordan (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using riordan_add_two_mul m

/-- Strict one-step monotonicity for `n ≥ 3`: `Nat.riordan n < Nat.riordan (n + 1)`. -/
theorem riordan_lt_succ {n : ℕ} (hn : 3 ≤ n) : riordan n < riordan (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec := riordan_add_two_mul (m + 2)
  have hmpos : 0 < (m + 1) * riordan (m + 3) + 3 * (m + 3) * riordan (m + 2) :=
    Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (riordan_pos_of_ne_one (by omega)))
  have hmul : (m + 5) * riordan (m + 3) < (m + 5) * riordan (m + 4) := by
    calc (m + 5) * riordan (m + 3)
        < (m + 5) * riordan (m + 3) +
            ((m + 1) * riordan (m + 3) + 3 * (m + 3) * riordan (m + 2)) :=
          Nat.lt_add_of_pos_right hmpos
      _ = (m + 3) * (2 * riordan (m + 3) + 3 * riordan (m + 2)) := by ring
      _ = (m + 5) * riordan (m + 4) := hrec.symm
  exact Nat.lt_of_mul_lt_mul_left hmul

private def riordanPairAux : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let p := riordanPairAux n; (p.2, (n + 1) * (2 * p.2 + 3 * p.1) / (n + 3))

private lemma riordanPairAux_eq (n : ℕ) : riordanPairAux n = (riordan n, riordan (n + 1)) := by
  induction n with
  | zero => simp [riordanPairAux]
  | succ n ih =>
    rw [riordanPairAux, ih]; dsimp only; congr 1
    rw [← riordan_add_two_mul n, Nat.mul_div_cancel_left _ (by omega)]

private lemma riordan_eq_riordanPairAux_fst (n : ℕ) : riordan n = (riordanPairAux n).1 := by
  rw [riordanPairAux_eq]

/-- Weak one-step monotonicity for `n ≥ 1`: `Nat.riordan n ≤ Nat.riordan (n + 1)`. -/
theorem riordan_le_succ {n : ℕ} (hn : 1 ≤ n) : riordan n ≤ riordan (n + 1) := by
  rcases n with _ | _ | _ | m
  · omega
  · simp [riordan_two]
  · simp [riordan_two, riordan_three]
  · exact (riordan_lt_succ (by omega)).le

/-- For `n ≥ 1`, `2 * Nat.riordan n ≤ Nat.motzkin n`. -/
theorem two_mul_riordan_le_motzkin {n : ℕ} (hn : 1 ≤ n) : 2 * riordan n ≤ motzkin n := by
  have h1 := riordan_le_succ hn; have h2 := riordan_add_riordan_succ n; omega

/-- Small evaluation `Nat.riordan 8 = 91`. -/
theorem riordan_eight : riordan 8 = 91 := by rw [riordan_eq_riordanPairAux_fst]; decide

/-- Small evaluation `Nat.riordan 10 = 603`. -/
theorem riordan_ten : riordan 10 = 603 := by rw [riordan_eq_riordanPairAux_fst]; decide

/-- Exact values of even-indexed Riordan numbers `Nat.riordan (2 * k)` for `1 ≤ k ≤ 11`. -/
theorem riordan_even_values :
    riordan 2 = 1 ∧ riordan 4 = 3 ∧ riordan 6 = 15 ∧ riordan 8 = 91 ∧
      riordan 10 = 603 ∧ riordan 12 = 4213 ∧ riordan 14 = 30537 ∧
      riordan 16 = 227475 ∧ riordan 18 = 1730787 ∧ riordan 20 = 13393689 ∧
      riordan 22 = 105089229 := by
  simp only [riordan_eq_riordanPairAux_fst]; decide

/-! ### Central trinomial coefficient difference formula -/

private lemma sum_two_sub_add_eq {n : ℕ} (w : Fin n → Fin 3) :
    ∑ i : Fin n, (2 - (w i : ℕ)) + ∑ i : Fin n, (w i : ℕ) = 2 * n := by
  rw [← Finset.sum_add_distrib]
  calc ∑ i : Fin n, ((2 - (w i : ℕ)) + (w i : ℕ)) = ∑ _i : Fin n, 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hi : (w i : ℕ) ≤ 2 := Nat.le_of_lt_succ (w i).isLt; omega
    _ = 2 * n := by simp [mul_comm]

/-- Palindromic symmetry of `(1 + X + X ^ 2) ^ n`: for `k ≤ 2 * n`,
`((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff (2 * n - k) = ((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff k`. -/
theorem coeff_one_add_X_add_X_sq_pow_symm {n k : ℕ} (hk : k ≤ 2 * n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (2 * n - k) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k := by
  rw [coeff_one_add_X_add_X_sq_pow, coeff_one_add_X_add_X_sq_pow]
  refine Finset.card_bij (fun w _ i ↦ ⟨2 - (w i : ℕ), by omega⟩) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hs := sum_two_sub_add_eq w; omega
  · intro w₁ _ w₂ _ h; ext i
    have hi := congrArg Fin.val (congrFun h i); dsimp only at hi
    have h1 : (w₁ i : ℕ) ≤ 2 := Nat.le_of_lt_succ (w₁ i).isLt
    have h2 : (w₂ i : ℕ) ≤ 2 := Nat.le_of_lt_succ (w₂ i).isLt; omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨fun i ↦ ⟨2 - (v i : ℕ), by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs := sum_two_sub_add_eq v; omega
    · ext i; have hi : (v i : ℕ) ≤ 2 := Nat.le_of_lt_succ (v i).isLt
      change 2 - (2 - (v i : ℕ)) = (v i : ℕ); omega

private lemma coeff_mul_one_add_X_add_X_sq (p : Polynomial ℕ) (k : ℕ) :
    (p * (1 + Polynomial.X + Polynomial.X ^ 2)).coeff k =
      p.coeff k + (if 1 ≤ k then p.coeff (k - 1) else 0) +
        (if 2 ≤ k then p.coeff (k - 2) else 0) := by
  have h : p * (1 + Polynomial.X + Polynomial.X ^ 2) =
      p + p * Polynomial.X + p * Polynomial.X ^ 2 := by ring
  rw [h, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
    show p * Polynomial.X = p * Polynomial.X ^ 1 by rw [pow_one], Polynomial.coeff_mul_X_pow']

/-- Unimodality on the left half of `(1 + X + X ^ 2) ^ n`: for `1 ≤ k ≤ n`,
`((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff (k - 1) ≤ ((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff k`. -/
theorem coeff_one_add_X_add_X_sq_pow_le_succ {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (k - 1) ≤
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, coeff_mul_one_add_X_add_X_sq, coeff_mul_one_add_X_add_X_sq]
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · cases n with
      | zero => simp
      | succ m =>
        have hsymm :
            ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (m + 1)).coeff (m + 2) =
              ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (m + 1)).coeff m := by
          have h := coeff_one_add_X_add_X_sq_pow_symm (n := m + 1) (k := m) (by omega)
          rwa [show 2 * (m + 1) - m = m + 2 by omega] at h
        by_cases hm : 1 ≤ m
        · have hih := ih (k := m) hm (by omega)
          rw [show m + 1 + 1 = m + 2 from rfl, show m + 2 - 1 = m + 1 by omega,
            show m + 2 - 2 = m by omega, show m + 1 - 1 = m by omega,
            show m + 1 - 2 = m - 1 by omega, hsymm]
          split_ifs <;> omega
        · have hm0 : m = 0 := by omega
          subst hm0; simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceSubDiff]
          omega
    · rcases eq_or_ne k 1 with rfl | hkne1
      · simp
      · rcases eq_or_ne k 2 with rfl | hkne2
        · simp
        · have h1 := ih (k := k) (by omega) (by omega)
          have h2 := ih (k := k - 1) (by omega) (by omega)
          have h3 := ih (k := k - 2) (by omega) (by omega)
          rw [show k - 1 - 1 = k - 2 by omega] at h2
          rw [show k - 2 - 1 = k - 3 by omega] at h3
          rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega]
          split_ifs <;> omega

/-- For every `n ≥ 1`, `((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff (n - 1) ≤ centralTrinomial n`. -/
theorem coeff_one_add_X_add_X_sq_pow_pred_le_centralTrinomial {n : ℕ} (hn : 1 ≤ n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 1) ≤
      centralTrinomial n := by
  rw [centralTrinomial_def]; exact coeff_one_add_X_add_X_sq_pow_le_succ hn le_rfl

private lemma catalan_add_choose_pred {k : ℕ} (hk : 1 ≤ k) :
    catalan k + (2 * k).choose (k - 1) = (2 * k).choose k := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom k
  have hch : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
    simpa [two_mul] using Nat.choose_succ_right_eq (2 * k) k
  have hsymm : (2 * k).choose (k - 1) = (2 * k).choose (k + 1) := by
    have hs := Nat.choose_symm (n := 2 * k) (k := k - 1) (by omega)
    rw [show 2 * k - (k - 1) = k + 1 by omega] at hs; exact hs.symm
  have hmul : (k + 1) * (catalan k + (2 * k).choose (k - 1)) = (k + 1) * (2 * k).choose k := by
    rw [hsymm]; nlinarith [hcat, hch]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

/-- For every `n ≥ 2`, adding `Nat.motzkin n` to the `(n - 2)`-nd coefficient of
`(1 + X + X ^ 2) ^ n` gives `Nat.centralTrinomial n`. -/
theorem coeff_one_add_X_add_X_sq_pow_sub_two_add_motzkin {n : ℕ} (hn : 2 ≤ n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 2) + motzkin n =
      centralTrinomial n := by
  have hpoly : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((1 + Polynomial.X ^ 2 : Polynomial ℕ) ^ j * Polynomial.X ^ (n - j)) *
          Polynomial.C (n.choose j) := by
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
      (1 + Polynomial.X ^ 2) + Polynomial.X by ring, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (((1 + Polynomial.X ^ 2 : Polynomial ℕ) ^ j * Polynomial.X ^ (n - j)) *
        Polynomial.C (n.choose j)).coeff (n - 2) =
        if Even j ∧ 2 ≤ j then n.choose j * j.choose (j / 2 - 1) else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    by_cases hj2 : 2 ≤ j
    · simp only [show n - j ≤ n - 2 by omega, ↓reduceIte]
      have hexp : (1 + Polynomial.X ^ 2 : Polynomial ℕ) ^ j =
          ∑ r ∈ Finset.range (j + 1),
            Polynomial.C (j.choose r) * Polynomial.X ^ (2 * r) := by
        rw [add_comm (1 : Polynomial ℕ), add_pow]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, ← pow_mul, mul_comm]; simp
      rw [hexp, Polynomial.finsetSum_coeff, show n - 2 - (n - j) = j - 2 by omega]
      have hinner : ∑ r ∈ Finset.range (j + 1),
          (Polynomial.C (j.choose r) * Polynomial.X ^ (2 * r)).coeff (j - 2) =
          if Even j then j.choose (j / 2 - 1) else 0 := by
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hev
        · obtain ⟨k, rfl⟩ := hev; have hk1 : 1 ≤ k := by omega
          rw [Finset.sum_eq_single (k - 1)]
          · simp [show k + k - 2 = 2 * (k - 1) by omega, show (k + k) / 2 - 1 = k - 1 by omega]
          · intro r _ hr; simp [show ¬ k + k - 2 = 2 * r by omega]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · exact Finset.sum_eq_zero fun r _ ↦ by
            simp [show ¬ j - 2 = 2 * r by rintro hr; exact hev ⟨r + 1, by omega⟩]
      rw [hinner]; by_cases hev : Even j <;> simp [hev, hj2, mul_comm]
    · simp [show ¬ n - j ≤ n - 2 by omega, hj2]
  have hsub2 : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 2) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        if k = 0 then 0 else n.choose (2 * k) * (2 * k).choose (k - 1) := by
    rw [hpoly, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    have hif : ∀ k : ℕ,
        (if k = 0 then 0 else n.choose (2 * k) * (2 * k).choose (k - 1)) =
          if k ≠ 0 then n.choose (2 * k) * (2 * k).choose (k - 1) else 0 := fun k ↦ by
      split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun k _ ↦ hif k), ← Finset.sum_filter (p := fun k ↦ k ≠ 0)]
    refine Finset.sum_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
                     exact ⟨by omega, ⟨k, by omega⟩, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj
                     obtain ⟨k, hk⟩ := hj.2.1
                     exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
                       by omega⟩)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk
                     rw [show 2 * k / 2 - 1 = k - 1 by omega])
  rw [hsub2, motzkin_eq_sum_choose_mul_catalan, centralTrinomial_eq_sum_choose,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [← mul_add, add_comm ((2 * (m + 1)).choose (m + 1 - 1)),
      catalan_add_choose_pred (Nat.succ_pos m)]

/-- Additive trinomial formula for Riordan numbers: for `n ≥ 1`,
`Nat.riordan n + ((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff (n - 1) = Nat.centralTrinomial n`. -/
theorem riordan_add_coeff_one_add_X_add_X_sq_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    riordan n + ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 1) =
      centralTrinomial n := by
  let d : ℕ → ℕ
    | 0 => 1
    | m + 1 => centralTrinomial (m + 1) -
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (m + 1)).coeff m
  have hd_add : ∀ m : ℕ, d m + d (m + 1) = motzkin m := by
    intro m
    cases m with
    | zero => simp [d]
    | succ k =>
      cases k with
      | zero =>
        simp [d, centralTrinomial_two,
          show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2 =
            1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
              Polynomial.X ^ 4 by ring, Polynomial.coeff_one, Polynomial.coeff_X]
      | succ j =>
        have hle2 : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff
            (j + 1) ≤ centralTrinomial (j + 2) := by
          simpa [Nat.add_sub_cancel] using
            coeff_one_add_X_add_X_sq_pow_pred_le_centralTrinomial (n := j + 2) (by omega)
        have hle3 : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 3)).coeff
            (j + 2) ≤ centralTrinomial (j + 3) := by
          simpa [Nat.add_sub_cancel] using
            coeff_one_add_X_add_X_sq_pow_pred_le_centralTrinomial (n := j + 3) (by omega)
        have hC3 : centralTrinomial (j + 3) = centralTrinomial (j + 2) +
            2 * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff
              (j + 1) := by
          rw [centralTrinomial_def, pow_succ, coeff_mul_one_add_X_add_X_sq]
          have hsymm :
              ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff (j + 3) =
                ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff
                  (j + 1) := by
            have h := coeff_one_add_X_add_X_sq_pow_symm (n := j + 2) (k := j + 1) (by omega)
            rwa [show 2 * (j + 2) - (j + 1) = j + 3 by omega] at h
          simp only [show 1 ≤ j + 3 by omega, ↓reduceIte, show 2 ≤ j + 3 by omega]
          rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
            ← centralTrinomial_def, hsymm]; omega
        have hsub2 := coeff_one_add_X_add_X_sq_pow_sub_two_add_motzkin (n := j + 2) (by omega)
        rw [show j + 2 - 2 = j by omega] at hsub2
        have hc3 : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 3)).coeff
            (j + 2) = centralTrinomial (j + 2) +
              ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff (j + 1) +
              ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff j := by
          rw [pow_succ, coeff_mul_one_add_X_add_X_sq]
          simp only [show 1 ≤ j + 2 by omega, ↓reduceIte, show 2 ≤ j + 2 by omega]
          rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
            ← centralTrinomial_def]
        have hd1 : d (j + 2) = centralTrinomial (j + 2) -
            ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 2)).coeff (j + 1) := rfl
        have hd2 : d (j + 3) = centralTrinomial (j + 3) -
            ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (j + 3)).coeff (j + 2) := rfl
        rw [show j + 1 + 1 = j + 2 from rfl, show j + 2 + 1 = j + 3 from rfl, hd1, hd2]; omega
  have hd_eq : ∀ m : ℕ, d m = riordan m := fun m ↦ by
    induction m with
    | zero => exact riordan_zero.symm
    | succ m ih => have h1 := hd_add m; have h2 := riordan_add_riordan_succ m; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← hd_eq (m + 1)]; dsimp only [d]
  exact Nat.sub_add_cancel (coeff_one_add_X_add_X_sq_pow_pred_le_centralTrinomial (by omega))

/-- **Central trinomial difference formula for Riordan numbers** (OEIS A005043):
for every `n ≥ 1`,
`Nat.riordan n = Nat.centralTrinomial n - ((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff (n - 1)`. -/
theorem riordan_eq_centralTrinomial_sub {n : ℕ} (hn : 1 ≤ n) :
    riordan n =
      centralTrinomial n -
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 1) := by
  have h := riordan_add_coeff_one_add_X_add_X_sq_pow_pred hn; omega

end Nat
