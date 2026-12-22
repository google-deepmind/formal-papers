module

public import PaperLib.Algebra.Polynomial.DysonConstantTerm
public import PaperLib.Combinatorics.SymmetricFunction.AlternantExpansion
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Data.Fin.Rev

/-!
# Odd-Power Vandermonde Maximally Bunched Coefficients and Cubic Laughlin Specialization

This module derives the exact closed-form formula for the maximally bunched coefficient of odd
powers of the Vandermonde polynomial `Δ_n(X)^(2k - 1)` from Dyson's constant term theorem
(`PaperLib.Algebra.Polynomial.DysonConstantTerm`) and the alternant parity framework
(`PaperLib.Combinatorics.SymmetricFunction.AlternantExpansion`), together with its cubic
Laughlin `ν = 1/3` specialization (`Δ_n(X)^3`) producing the signed odd double factorial
`(-1)^binom(n, 2) * (2n - 1)‼`:

1. **Equal-parameter Dyson factorization**: relating `AlternantExpansion.vandermondePoly` to
   `DysonConstantTerm.vandermondeProd` up to the inversion sign `(-1)^binom(n, 2)`, showing
   `dysonPoly (fun _ ↦ k) = (-1)^(k * n.choose 2) * vandermondePoly n R ^ (2 * k)`, and
   deducing the central balanced coefficient of `vandermondePoly n R ^ (2 * k)` via
   `coeff_dysonExp_dysonPoly`.
2. **Maximally bunched odd-power coefficients**: introducing `MvPolynomial.bunchedExp k n`
   (`i ↦ (k - 1) * (n - 1) + i`), factoring `Δ_n(X)^(2k) = Δ_n(X)^(2k - 1) * Δ_n(X)` over `ℤ`
   via the signed equivariance of antisymmetric polynomials under `Fin.revPerm`, establishing the
   wreath-product divisibility `(k!)^n * n! ∣ (k * n)!` for `1 ≤ k`, and proving the exact
   coefficient formula over every commutative ring `R`.
3. **Cubic specialization (`k = 2`) and witnesses**: proving `(2n)! / (2^n * n!) = (2n - 1)‼`,
   specializing to `[X^(bunchedExp 2 n)] Δ_n(X)^3 = (-1)^binom(n, 2) * (2n - 1)‼`, and recording
   concrete `[Nontrivial]` witnesses for `n = 2` and `n = 3`.

## Main declarations

- `MvPolynomial.vandermondePoly_eq_neg_one_pow_mul_vandermondeProd`,
  `MvPolynomial.vandermondePoly_sq_eq_vandermondeProd_sq`,
  `MvPolynomial.dysonPoly_const_eq_vandermondePoly_pow`,
  `MvPolynomial.coeff_vandermondePoly_pow_two_mul_balanced`.
- `MvPolynomial.bunchedExp`, `MvPolynomial.bunchedExp_def`,
  `MvPolynomial.bunchedExp_apply`, `MvPolynomial.bunchedExp_one`,
  `MvPolynomial.strictMono_bunchedExp`,
  `MvPolynomial.factorial_mul_coeff_vandermondePoly_pow_odd_bunched_int`,
  `Nat.pow_factorial_mul_factorial_dvd_factorial_mul`,
  `MvPolynomial.coeff_vandermondePoly_pow_odd_bunched_int`,
  `MvPolynomial.coeff_vandermondePoly_pow_odd_bunched`.
- `Nat.factorial_two_mul_div_pow_mul_factorial`,
  `MvPolynomial.coeff_vandermondePoly_cube_bunched_int`,
  `MvPolynomial.coeff_vandermondePoly_cube_bunched`,
  `MvPolynomial.natAbs_coeff_vandermondePoly_cube_bunched_int`,
  `MvPolynomial.coeff_vandermondePoly_cube_fin_two_witness`,
  `MvPolynomial.coeff_vandermondePoly_cube_fin_three_witness`.

## References

* Gabriel Matos, Bruno Mera, José M. Mourão, Paulo D. Mourão, João P. Nunes, *Laughlin States
  Change Under Large Geometry Deformations and Imaginary Time Hamiltonian Dynamics*,
  arXiv:2107.11360 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Equiv
open scoped Nat

namespace MvPolynomial

/-! ### 1. Equal-parameter Dyson specialization and balanced even-power coefficients -/

private lemma sum_card_Ioi_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, #(Ioi i) = n.choose 2 := by
  have hsymm : ∑ i : Fin n, #(Ioi i) = ∑ i : Fin n, #(Iio i) := by
    simp_rw [card_eq_sum_ones]
    exact sum_comm' fun _ _ ↦ by simp
  rw [hsymm]
  simp_rw [Fin.card_Iio, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ m) n]
  simpa [Nat.choose_two_right] using sum_range_id n

/-- Sign relation between `vandermondePoly n R` (`∏_{i < j} (X j - X i)`) and
`vandermondeProd n` (`∏_{i < j} (X i - X j)`):
`vandermondePoly n R = (-1) ^ n.choose 2 * vandermondeProd n`. -/
theorem vandermondePoly_eq_neg_one_pow_mul_vandermondeProd (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R =
      (-1 : MvPolynomial (Fin n) R) ^ n.choose 2 * vandermondeProd n := by
  rw [vandermondePoly_def, vandermondeProd_def]
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R)) =
        (-1) ^ #(Ioi i) * ∏ j ∈ Ioi i, (X i - X j) := fun i ↦ by
    have hneg : ∀ j : Fin n, (X j - X i : MvPolynomial (Fin n) R) = (-1) * (X i - X j) :=
      fun _ ↦ by ring
    simp_rw [hneg, prod_mul_distrib, prod_const]
  simp_rw [hinner, prod_mul_distrib, prod_pow_eq_pow_sum, sum_card_Ioi_eq_choose_two]

/-- The squares of `vandermondePoly n R` and `vandermondeProd n` coincide identically. -/
theorem vandermondePoly_sq_eq_vandermondeProd_sq (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R ^ 2 = vandermondeProd n ^ 2 := by
  rw [vandermondePoly_eq_neg_one_pow_mul_vandermondeProd, mul_pow, ← pow_mul, mul_comm _ 2,
    pow_mul]
  simp

/-- **Equal-parameter Dyson factorization**: when `a = fun _ : Fin n ↦ k`, `dysonPoly a` equals
`(-1) ^ (k * n.choose 2) * vandermondePoly n R ^ (2 * k)`. -/
theorem dysonPoly_const_eq_vandermondePoly_pow {n : ℕ} (R : Type*) [CommRing R] (k : ℕ) :
    dysonPoly (R := R) (fun _ : Fin n ↦ k) =
      (-1 : MvPolynomial (Fin n) R) ^ (k * n.choose 2) * vandermondePoly n R ^ (2 * k) := by
  have hk : dysonPoly (R := R) (fun _ : Fin n ↦ k) =
      dysonPoly (R := R) (fun _ : Fin n ↦ 1) ^ k := by
    simp only [dysonPoly_def, pow_one, prod_pow]
  rw [hk, dysonPoly_const_one_eq, ← vandermondePoly_sq_eq_vandermondeProd_sq, mul_pow,
    ← pow_mul, ← pow_mul, Nat.choose_two_right, mul_comm _ k, mul_comm 2 k]

/-- **Central balanced coefficient of even Vandermonde powers**: the coefficient of the constant
exponent `(k * (n - 1), …, k * (n - 1))` in `vandermondePoly n R ^ (2 * k)` equals
`(-1) ^ (k * n.choose 2) * ((k * n)! / (k!) ^ n)`. -/
theorem coeff_vandermondePoly_pow_two_mul_balanced {n : ℕ} (R : Type*) [CommRing R] (k : ℕ) :
    (vandermondePoly n R ^ (2 * k)).coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ k * (n - 1))) =
      (-1 : R) ^ (k * n.choose 2) * (((k * n)! / (k !) ^ n : ℕ) : R) := by
  have hdyson := coeff_dysonExp_dysonPoly (R := R) (fun _ : Fin n ↦ k)
  have htarget : dysonExp (fun _ : Fin n ↦ k) =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ k * (n - 1)) := by
    ext j
    simp [dysonExp_apply, mul_comm]
  have hmult : Nat.multinomial univ (fun _ : Fin n ↦ k) = (k * n)! / (k !) ^ n := by
    simp [Nat.multinomial, mul_comm]
  rw [dysonPoly_const_eq_vandermondePoly_pow, htarget, hmult] at hdyson
  have hneg : (-1 : MvPolynomial (Fin n) R) ^ (k * n.choose 2) =
      C ((-1 : R) ^ (k * n.choose 2)) := by
    rw [← C_1, ← C_neg, ← map_pow]
  rw [hneg, coeff_C_mul] at hdyson
  have hsq1 : (-1 : R) ^ (k * n.choose 2) * (-1 : R) ^ (k * n.choose 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (vandermondePoly n R ^ (2 * k)).coeff
        (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ k * (n - 1)))
        = (-1 : R) ^ (k * n.choose 2) *
            ((-1 : R) ^ (k * n.choose 2) *
              (vandermondePoly n R ^ (2 * k)).coeff
                (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ k * (n - 1)))) := by
          rw [← mul_assoc, hsq1, one_mul]
    _ = (-1 : R) ^ (k * n.choose 2) * (((k * n)! / (k !) ^ n : ℕ) : R) := by
          rw [hdyson]

/-! ### 2. Maximally bunched coefficients of odd Vandermonde powers -/

/-- The maximally bunched exponent vector `i ↦ (k - 1) * (n - 1) + i` for the odd Vandermonde
power `vandermondePoly n R ^ (2 * k - 1)` (`1 ≤ k`). -/
@[expose] def bunchedExp (k n : ℕ) (i : Fin n) : ℕ :=
  (k - 1) * (n - 1) + (i : ℕ)

/-- Unfolding identity for `MvPolynomial.bunchedExp`. -/
theorem bunchedExp_def (k n : ℕ) (i : Fin n) :
    bunchedExp k n i = (k - 1) * (n - 1) + (i : ℕ) :=
  rfl

@[simp, grind =]
theorem bunchedExp_apply (k n : ℕ) (i : Fin n) :
    bunchedExp k n i = (k - 1) * (n - 1) + (i : ℕ) :=
  rfl

@[simp]
theorem bunchedExp_one (n : ℕ) :
    bunchedExp 1 n = fun i : Fin n ↦ (i : ℕ) := by
  ext i
  simp [bunchedExp_apply]

/-- `bunchedExp k n` is strictly increasing on `Fin n`. -/
theorem strictMono_bunchedExp (k n : ℕ) : StrictMono (bunchedExp k n) :=
  fun _ _ hij ↦ Nat.add_lt_add_left hij _

private lemma vandermondePoly_mul_coeff_balanced_eq_sign_revPerm (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (vandermondePoly n ℤ ^ (2 * k)).coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ k * (n - 1))) =
      (n ! : ℤ) * (Perm.sign (@Fin.revPerm n) : ℤ) *
        (vandermondePoly n ℤ ^ (2 * k - 1)).coeff
          (Finsupp.equivFunOnFinite.symm (bunchedExp k n)) := by
  let P : MvPolynomial (Fin n) ℤ := vandermondePoly n ℤ ^ (2 * k - 1)
  have hP_anti : P.IsAntisymmetric := by
    have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [show P = vandermondePoly n ℤ ^ (2 * k - 1) from rfl, hodd]
    exact isAntisymmetric_vandermondePoly_pow_two_mul_add_one n ℤ (k - 1)
  have hpow : vandermondePoly n ℤ ^ (2 * k) = P * vandermondePoly n ℤ := by
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    rw [h2k, pow_succ]
  let B : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ k * (n - 1))
  have hvdm_sum : vandermondePoly n ℤ =
      ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) •
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (τ j : ℕ))) 1 := by
    rw [vandermondePoly_eq_alternant, TauCeti.alternant_eq_sum]
    refine Equiv.sum_comp (Equiv.inv (Perm (Fin n)))
      (fun τ : Perm (Fin n) ↦
        Perm.sign τ • ∏ i : Fin n, (X (τ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ))
      |>.symm.trans ?_
    refine sum_congr rfl fun τ _ ↦ ?_
    have hprod : (∏ i : Fin n, (X (τ⁻¹ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ)) =
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (τ j : ℕ))) 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine (prod_congr rfl fun i _ ↦ ?_).trans
        (Equiv.prod_comp τ⁻¹ (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ (τ j : ℕ)))
      simp
    change Perm.sign τ⁻¹ • (∏ i : Fin n, (X (τ⁻¹ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ)) = _
    rw [Perm.sign_inv, hprod, Units.smul_def]
  have hprod_sum : vandermondePoly n ℤ ^ (2 * k) =
      ∑ τ : Perm (Fin n), P * ((Perm.sign τ : ℤ) •
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (τ j : ℕ))) 1) := by
    rw [hpow, hvdm_sum, mul_sum]
  rw [hprod_sum, coeff_sum]
  have hterm : ∀ τ : Perm (Fin n),
      (P * ((Perm.sign τ : ℤ) •
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (τ j : ℕ))) 1)).coeff B =
        (Perm.sign (@Fin.revPerm n) : ℤ) *
          P.coeff (Finsupp.equivFunOnFinite.symm (bunchedExp k n)) := by
    intro τ
    let v : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (τ j : ℕ))
    let w : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (bunchedExp k n ∘ τ.trans Fin.revPerm)
    have hvw : w + v = B := by
      ext j
      have hwj : w j = bunchedExp k n (Fin.rev (τ j)) := by simp [w]
      have hvj : v j = (τ j : ℕ) := by simp [v]
      have hBj : B j = k * (n - 1) := by simp [B]
      rw [add_apply, hwj, hvj, hBj, bunchedExp_apply, Fin.val_rev]
      have hj : (τ j : ℕ) < n := (τ j).isLt
      have hk1 : k * (n - 1) = (k - 1) * (n - 1) + (n - 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [add_mul]
      omega
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_comm P _, ← hvw,
      add_comm w v, coeff_monomial_mul, one_mul]
    have hcoeff_w : P.coeff w =
        (Perm.sign (τ.trans Fin.revPerm) : ℤ) *
          P.coeff (Finsupp.equivFunOnFinite.symm (bunchedExp k n)) := by
      simpa [w, Units.smul_def] using hP_anti.coeff_comp_perm (bunchedExp k n) (τ.trans Fin.revPerm)
    have hsign_trans :
        Perm.sign (τ.trans Fin.revPerm) = Perm.sign τ * Perm.sign (@Fin.revPerm n) := by
      rw [← Perm.mul_def, map_mul, mul_comm]
    have hss : (Perm.sign τ : ℤ) * ((Perm.sign τ * Perm.sign (@Fin.revPerm n) : ℤˣ) : ℤ) =
        (Perm.sign (@Fin.revPerm n) : ℤ) := by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    rw [hcoeff_w, hsign_trans, ← mul_assoc, hss]
  rw [sum_congr rfl fun τ _ ↦ hterm τ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]

private lemma sign_revPerm_eq_neg_one_pow_choose_two (n : ℕ) :
    (Perm.sign (@Fin.revPerm n) : ℤ) = (-1 : ℤ) ^ n.choose 2 := by
  have hk1 := vandermondePoly_mul_coeff_balanced_eq_sign_revPerm n (le_refl 1)
  have hbal := coeff_vandermondePoly_pow_two_mul_balanced ℤ 1 (n := n)
  have hdiv : (1 * n)! / (1!) ^ n = n ! := by simp
  rw [hdiv] at hbal
  simp only [one_mul] at hk1 hbal
  have hcoeff1 : (vandermondePoly n ℤ ^ (2 - 1)).coeff
      (Finsupp.equivFunOnFinite.symm (bunchedExp 1 n)) = 1 := by
    simpa [bunchedExp_one] using coeff_vandermondePoly_pow_uniform n 1 ℤ
  rw [hbal, hcoeff1, mul_one, mul_comm (n ! : ℤ) _] at hk1
  have hfac_ne : (n ! : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_right_cancel₀ hfac_ne hk1.symm

/-- **Factorial-cleared maximally bunched coefficient of odd Vandermonde powers**: for `1 ≤ k`,
`(n! : ℤ)` times the `bunchedExp k n` coefficient of `vandermondePoly n ℤ ^ (2 * k - 1)` equals
`(-1) ^ ((k - 1) * n.choose 2) * ((k * n)! / (k!) ^ n)`. -/
theorem factorial_mul_coeff_vandermondePoly_pow_odd_bunched_int (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n ! : ℤ) * (vandermondePoly n ℤ ^ (2 * k - 1)).coeff
        (Finsupp.equivFunOnFinite.symm (bunchedExp k n)) =
      (-1 : ℤ) ^ ((k - 1) * n.choose 2) * (((k * n)! / (k !) ^ n : ℕ) : ℤ) := by
  have hrel := vandermondePoly_mul_coeff_balanced_eq_sign_revPerm n hk
  rw [coeff_vandermondePoly_pow_two_mul_balanced ℤ k, sign_revPerm_eq_neg_one_pow_choose_two n]
    at hrel
  have hpow_split : (-1 : ℤ) ^ (k * n.choose 2) =
      (-1 : ℤ) ^ ((k - 1) * n.choose 2) * (-1 : ℤ) ^ n.choose 2 := by
    have hk_eq : k * n.choose 2 = (k - 1) * n.choose 2 + n.choose 2 := by
      cases k with
      | zero => omega
      | succ k' => simp [add_mul]
    rw [hk_eq, pow_add]
  have hsq1 : (-1 : ℤ) ^ n.choose 2 * (-1 : ℤ) ^ n.choose 2 = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (n ! : ℤ) * (vandermondePoly n ℤ ^ (2 * k - 1)).coeff
        (Finsupp.equivFunOnFinite.symm (bunchedExp k n))
        = (-1 : ℤ) ^ n.choose 2 *
            ((n ! : ℤ) * (-1 : ℤ) ^ n.choose 2 *
              (vandermondePoly n ℤ ^ (2 * k - 1)).coeff
                (Finsupp.equivFunOnFinite.symm (bunchedExp k n))) := by
          have hcomm : (-1 : ℤ) ^ n.choose 2 * ((n ! : ℤ) * (-1 : ℤ) ^ n.choose 2) =
              ((-1 : ℤ) ^ n.choose 2 * (-1 : ℤ) ^ n.choose 2) * (n ! : ℤ) := by ring
          rw [← mul_assoc, hcomm, hsq1, one_mul]
    _ = (-1 : ℤ) ^ n.choose 2 *
          ((-1 : ℤ) ^ (k * n.choose 2) * (((k * n)! / (k !) ^ n : ℕ) : ℤ)) := by
          rw [← hrel]
    _ = (-1 : ℤ) ^ ((k - 1) * n.choose 2) * (((k * n)! / (k !) ^ n : ℕ) : ℤ) := by
          rw [hpow_split]
          have hcomm : (-1 : ℤ) ^ n.choose 2 *
              ((-1 : ℤ) ^ ((k - 1) * n.choose 2) * (-1 : ℤ) ^ n.choose 2) =
              ((-1 : ℤ) ^ n.choose 2 * (-1 : ℤ) ^ n.choose 2) *
                (-1 : ℤ) ^ ((k - 1) * n.choose 2) := by ring
          rw [← mul_assoc, hcomm, hsq1, one_mul]

end MvPolynomial

namespace Nat

/-- Wreath-product factorial divisibility `(k!) ^ n * n! ∣ (k * n)!` for `1 ≤ k`, proved here
from the integrality of the `bunchedExp k n` coefficient of `vandermondePoly n ℤ ^ (2 * k - 1)`. -/
theorem pow_factorial_mul_factorial_dvd_factorial_mul {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k !) ^ n * n ! ∣ (k * n)! := by
  have hdvd1 : (k !) ^ n ∣ (k * n)! := by
    simpa [mul_comm] using Nat.prod_factorial_dvd_factorial_sum (univ : Finset (Fin n)) (fun _ ↦ k)
  have hrel := congrArg Int.natAbs
    (MvPolynomial.factorial_mul_coeff_vandermondePoly_pow_odd_bunched_int n hk)
  have hneg_abs : ((-1 : ℤ) ^ ((k - 1) * n.choose 2)).natAbs = 1 := by
    rw [Int.natAbs_pow]
    simp
  rw [Int.natAbs_mul, Int.natAbs_mul, hneg_abs, one_mul, Int.natAbs_natCast,
    Int.natAbs_natCast] at hrel
  refine ⟨((MvPolynomial.vandermondePoly n ℤ ^ (2 * k - 1)).coeff
    (Finsupp.equivFunOnFinite.symm (MvPolynomial.bunchedExp k n))).natAbs, ?_⟩
  calc
    (k * n)! = (k !) ^ n * ((k * n)! / (k !) ^ n) := (Nat.mul_div_cancel' hdvd1).symm
    _ = (k !) ^ n * (n ! * ((MvPolynomial.vandermondePoly n ℤ ^ (2 * k - 1)).coeff
          (Finsupp.equivFunOnFinite.symm (MvPolynomial.bunchedExp k n))).natAbs) := by rw [← hrel]
    _ = (k !) ^ n * n ! * ((MvPolynomial.vandermondePoly n ℤ ^ (2 * k - 1)).coeff
          (Finsupp.equivFunOnFinite.symm (MvPolynomial.bunchedExp k n))).natAbs :=
      (mul_assoc _ _ _).symm

end Nat

namespace MvPolynomial

/-- **Maximally bunched coefficient of odd Vandermonde powers over `ℤ`**: for `1 ≤ k` and every
`n : ℕ`, the `bunchedExp k n` coefficient of `vandermondePoly n ℤ ^ (2 * k - 1)` equals
`(-1) ^ ((k - 1) * n.choose 2) * ((k * n)! / ((k!) ^ n * n!))`. -/
theorem coeff_vandermondePoly_pow_odd_bunched_int (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (vandermondePoly n ℤ ^ (2 * k - 1)).coeff
      (Finsupp.equivFunOnFinite.symm (bunchedExp k n)) =
      (-1 : ℤ) ^ ((k - 1) * n.choose 2) * (((k * n)! / ((k !) ^ n * n !) : ℕ) : ℤ) := by
  have hfac_ne : (n ! : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfac_ne
  rw [factorial_mul_coeff_vandermondePoly_pow_odd_bunched_int n hk]
  have hdvd_full := Nat.pow_factorial_mul_factorial_dvd_factorial_mul hk n
  have hdvd1 : (k !) ^ n ∣ (k * n)! := dvd_of_mul_right_dvd hdvd_full
  have hquot : n ! * ((k * n)! / ((k !) ^ n * n !)) = (k * n)! / (k !) ^ n := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.factorial_pos k) n)
    rw [← mul_assoc, Nat.mul_div_cancel' hdvd_full, Nat.mul_div_cancel' hdvd1]
  have hcast : (n ! : ℤ) * (((k * n)! / ((k !) ^ n * n !) : ℕ) : ℤ) =
      (((k * n)! / (k !) ^ n : ℕ) : ℤ) := by
    exact_mod_cast hquot
  rw [mul_left_comm, hcast]

/-- **Maximally bunched coefficient of odd Vandermonde powers over any commutative ring `R`**:
for `1 ≤ k` and every `n : ℕ`, the `bunchedExp k n` coefficient of
`vandermondePoly n R ^ (2 * k - 1)` equals
`(-1) ^ ((k - 1) * n.choose 2) * ((k * n)! / ((k!) ^ n * n!))`. -/
theorem coeff_vandermondePoly_pow_odd_bunched {n : ℕ} (R : Type*) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    (vandermondePoly n R ^ (2 * k - 1)).coeff
      (Finsupp.equivFunOnFinite.symm (bunchedExp k n)) =
      (-1 : R) ^ ((k - 1) * n.choose 2) * (((k * n)! / ((k !) ^ n * n !) : ℕ) : R) := by
  have hmap : map (Int.castRingHom R) (vandermondePoly n ℤ ^ (2 * k - 1)) =
      vandermondePoly n R ^ (2 * k - 1) := by
    rw [map_pow, map_vandermondePoly]
  rw [← hmap, coeff_map, coeff_vandermondePoly_pow_odd_bunched_int n hk, map_mul, map_pow,
    map_neg, map_one, map_natCast]

/-! ### 3. Cubic specialization (`k = 2`, Laughlin `ν = 1/3`) and witnesses -/

end MvPolynomial

namespace Nat

/-- Exact double-factorial identity `(2 * n)! / (2 ^ n * n!) = (2 * n - 1)‼` valid for every
`n : ℕ` (including `n = 0`, where `0‼ = 1`). -/
theorem factorial_two_mul_div_pow_mul_factorial (n : ℕ) :
    (2 * n)! / (2 ^ n * n !) = (2 * n - 1)‼ := by
  cases n with
  | zero => simp
  | succ m =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    have hfac : (2 * (m + 1))! = (2 ^ (m + 1) * (m + 1)!) * (2 * (m + 1) - 1)‼ := by
      calc
        (2 * (m + 1))! = ((2 * m + 1) + 1)! := by rw [h2m]
        _ = (2 * (m + 1))‼ * (2 * m + 1)‼ := by
              rw [← h2m]
              simpa [h2m] using Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
        _ = (2 ^ (m + 1) * (m + 1)!) * (2 * (m + 1) - 1)‼ := by
              rw [Nat.doubleFactorial_two_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [hfac, Nat.mul_div_cancel_left _ (mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _))]

end Nat

namespace MvPolynomial

/-- **Cubic Vandermonde maximally bunched coefficient over `ℤ`**: for all `n : ℕ`, the
`bunchedExp 2 n` (`i ↦ (n - 1) + i`) coefficient of `vandermondePoly n ℤ ^ 3` equals
`(-1) ^ n.choose 2 * ((2 * n - 1)‼ : ℤ)`. -/
theorem coeff_vandermondePoly_cube_bunched_int (n : ℕ) :
    (vandermondePoly n ℤ ^ 3).coeff (Finsupp.equivFunOnFinite.symm (bunchedExp 2 n)) =
      (-1 : ℤ) ^ n.choose 2 * ((2 * n - 1)‼ : ℤ) := by
  have hk2 := coeff_vandermondePoly_pow_odd_bunched_int n (by decide : 1 ≤ 2)
  have hfac2 : (2 !) ^ n = 2 ^ n := by rfl
  simpa [hfac2, Nat.factorial_two_mul_div_pow_mul_factorial] using hk2

/-- **Cubic Vandermonde maximally bunched coefficient over any commutative ring `R`**: for all
`n : ℕ`, the `bunchedExp 2 n` coefficient of `vandermondePoly n R ^ 3` equals
`(-1) ^ n.choose 2 * ((2 * n - 1)‼ : R)`. -/
theorem coeff_vandermondePoly_cube_bunched {n : ℕ} (R : Type*) [CommRing R] :
    (vandermondePoly n R ^ 3).coeff (Finsupp.equivFunOnFinite.symm (bunchedExp 2 n)) =
      (-1 : R) ^ n.choose 2 * ((2 * n - 1)‼ : R) := by
  have hk2 := coeff_vandermondePoly_pow_odd_bunched R (n := n) (by decide : 1 ≤ 2)
  have hfac2 : (2 !) ^ n = 2 ^ n := by rfl
  simpa [hfac2, Nat.factorial_two_mul_div_pow_mul_factorial] using hk2

/-- The absolute value (`Int.natAbs`) of the maximally bunched coefficient of
`vandermondePoly n ℤ ^ 3` equals the odd double factorial `(2 * n - 1)‼` for every `n : ℕ`. -/
theorem natAbs_coeff_vandermondePoly_cube_bunched_int (n : ℕ) :
    ((vandermondePoly n ℤ ^ 3).coeff (Finsupp.equivFunOnFinite.symm (bunchedExp 2 n))).natAbs =
      (2 * n - 1)‼ := by
  have hneg_abs : ((-1 : ℤ) ^ n.choose 2).natAbs = 1 := by
    rw [Int.natAbs_pow]
    simp
  rw [coeff_vandermondePoly_cube_bunched_int, Int.natAbs_mul, hneg_abs, one_mul,
    Int.natAbs_natCast]

/-- Explicit `[Nontrivial]` witness for `vandermondePoly 2 ℤ ^ 3`: the maximally bunched exponent
`![1, 2]` has coefficient `-3` (`-3‼`), while the uniform Laughlin exponent `![0, 3]` has
coefficient `1`. -/
theorem coeff_vandermondePoly_cube_fin_two_witness :
    (vandermondePoly 2 ℤ ^ 3).coeff (Finsupp.equivFunOnFinite.symm ![1, 2]) = -3 ∧
      (vandermondePoly 2 ℤ ^ 3).coeff (Finsupp.equivFunOnFinite.symm ![0, 3]) = 1 := by
  have hb : (![1, 2] : Fin 2 → ℕ) = bunchedExp 2 2 := by
    ext i
    fin_cases i <;> rfl
  have hu : (![0, 3] : Fin 2 → ℕ) = fun i : Fin 2 ↦ 3 * (i : ℕ) := by
    ext i
    fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hb, coeff_vandermondePoly_cube_bunched_int]
    norm_num [Nat.doubleFactorial]
  · rw [hu]
    exact coeff_vandermondePoly_pow_uniform 2 3 ℤ

/-- Explicit `[Nontrivial]` witness for `vandermondePoly 3 ℤ ^ 3`: the maximally bunched exponent
`![2, 3, 4]` has coefficient `-15` (`-5‼`), while the uniform Laughlin exponent `![0, 3, 6]` has
coefficient `1`. -/
theorem coeff_vandermondePoly_cube_fin_three_witness :
    (vandermondePoly 3 ℤ ^ 3).coeff (Finsupp.equivFunOnFinite.symm ![2, 3, 4]) = -15 ∧
      (vandermondePoly 3 ℤ ^ 3).coeff (Finsupp.equivFunOnFinite.symm ![0, 3, 6]) = 1 := by
  have hb : (![2, 3, 4] : Fin 3 → ℕ) = bunchedExp 2 3 := by
    ext i
    fin_cases i <;> rfl
  have hu : (![0, 3, 6] : Fin 3 → ℕ) = fun i : Fin 3 ↦ 3 * (i : ℕ) := by
    ext i
    fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hb, coeff_vandermondePoly_cube_bunched_int]
    norm_num [Nat.doubleFactorial]
  · rw [hu]
    exact coeff_vandermondePoly_pow_uniform 3 3 ℤ

end MvPolynomial
