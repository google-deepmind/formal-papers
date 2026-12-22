/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import PaperLib.RingTheory.PowerSeries.OddQuotient
public import TauCeti.RingTheory.LaurentSeries.ResiduePairing
public import TauCeti.RingTheory.PowerSeries.Subst.Inv

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Formal Lagrange Inversion for Laurent and Power Series

This module establishes the Formal Lagrange Inversion Theorem over an arbitrary field `K` via
invariance of the formal residue pairing `LaurentSeries.residuePairing` under substitution of a
formal coordinate `F ∈ K⟦X⟧` (`constantCoeff F = 0` and `IsUnit (coeff 1 F)`), all unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In every characteristic, substituting `F` into the pairing against `X ^ (-n)` and `(F⁻¹) ^ k`
yields the torsion-free `ℕ`-scalar identity
`n • [X^n] (F⁻¹)^k = k • [X^(-k)] (F^(-n))`,
which over a field of characteristic zero divides by `n > 0` to give
`[X^n] (F⁻¹)^k = (k / n) * [X^(-k)] (F^(-n))`.

From Lagrange inversion and lower-triangularity of power substitution, we derive the mutual
matrix-inversion identities for the lower-triangular power matrices `([X^n] F^k)` and their
rescaled factorial counterparts `PaperLib.LaurentSeries.laurentPowerMat` and
`PaperLib.LaurentSeries.laurentInvPowerMat`, reduction of negative Laurent powers `F^(-n)` for
`F = X * F₁` to nonnegative powers of `F₁⁻¹`, checkerboard parity vanishing for powers and
negative Laurent powers of odd power series, and the Catalan generating-function identity over `ℚ`.

## Main definitions

* `PaperLib.LaurentSeries.laurentPowerMat`: lower-triangular `c`-rescaled falling-factorial
  power matrix entry (`c ^ (n - k) * n.descFactorial (n - k) * [X^n] (F ^ k)` for `k ≤ n`, `0`
  for `n < k`).
* `PaperLib.LaurentSeries.laurentInvPowerMat`: inverse lower-triangular `c`-rescaled
  falling-factorial matrix entry (`δ_{n, 0}` at `k = 0`,
  `c ^ (n - k) * (n - 1).descFactorial (n - k) * [X^(-k)] (F^(-n))` for `1 ≤ k ≤ n`, and `0` for
  `n < k`).

## Main results

* `PaperLib.LaurentSeries.residuePairing_single_left`,
  `PaperLib.LaurentSeries.residuePairing_single_one_left`: evaluation of the residue pairing
  against a left Laurent monomial over any commutative ring.
* `PaperLib.LaurentSeries.nsmul_coeff_substInvOfIsUnit_pow`: torsion-free Formal Lagrange Inversion
  Theorem over any field `K`.
* `PaperLib.LaurentSeries.coeff_substInvOfIsUnit_pow`: Formal Lagrange Inversion Theorem in
  characteristic zero.
* `PaperLib.LaurentSeries.coeff_pow_eq_zero_of_constantCoeff_eq_zero`: lower-triangular vanishing
  `[X^n] (F ^ k) = 0` for `n < k` when `constantCoeff F = 0`.
* `PaperLib.LaurentSeries.sum_coeff_pow_mul_coeff_substInvOfIsUnit_pow`,
  `PaperLib.LaurentSeries.sum_coeff_substInvOfIsUnit_pow_mul_coeff_pow`: lower-triangular matrix
  orthogonality of power-series compositional inversion over any commutative ring.
* `PaperLib.LaurentSeries.laurentPowerMat_eq_factorial_div`,
  `PaperLib.LaurentSeries.laurentInvPowerMat_eq_factorial_div`,
  `PaperLib.LaurentSeries.laurentInvPowerMat_eq_laurentPowerMat_substInvOfIsUnit`,
  `PaperLib.LaurentSeries.sum_laurentPowerMat_mul_laurentInvPowerMat`,
  `PaperLib.LaurentSeries.sum_laurentInvPowerMat_mul_laurentPowerMat`: factorial-quotient
  representations and weighted lower-triangular matrix inversion in characteristic zero.
* `PaperLib.LaurentSeries.coeff_neg_zpow_of_eq_X_mul`: reduction of `[X^(-k)] (F^(-n))` for
  `F = X * F₁` to `[X^(n - k)] (F₁⁻¹)^n`.
* `PaperLib.LaurentSeries.coeff_pow_eq_zero_of_isOdd`,
  `PaperLib.LaurentSeries.coeff_neg_zpow_eq_zero_of_isOdd`: checkerboard parity vanishing for
  positive and negative powers of odd series.
* `PaperLib.LaurentSeries.coeff_substInvOfIsUnit_X_mul_one_sub`: Catalan generating-function
  formula for the compositional inverse of `X * (1 - X)` over `ℚ`.

## References

* I. M. Gessel, *A factorization for formal Laurent series and lattice path enumeration*,
  J. Combin. Theory Ser. A **28** (1980), no. 3, 321–337, doi:10.1016/0097-3165(80)90074-6.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge Studies in Advanced Mathematics
  **62**, Cambridge University Press, 1999, doi:10.1017/cbo9780511609589, ISBN 978-0-521-56069-6.
* N. Bourbaki, *Algebra II: Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin, 1990,
  ISBN 3-540-19375-8.
* Christian Krattenthaler, Thomas W. Müller, *The congruence properties of Romik's sequence of
  Taylor coefficients of Jacobi's theta function $\theta_3$*, arXiv:2304.11471 (2023) (source
  licensed under CC BY 4.0).

## Tags

Lagrange inversion, formal Laurent series, residue pairing, Jabotinsky matrix, Catalan numbers
-/

public section

open scoped _root_.LaurentSeries Nat PowerSeries

namespace PaperLib.LaurentSeries

section ResiduePairing

variable {R : Type*} [CommRing R]

/-- Evaluation of the residue pairing against a left Laurent monomial `a X^m`:
`Res((a X^m) df) = (-m) • (a * f_{-m})`. -/
theorem residuePairing_single_left (m : ℤ) (a : R) (f : R⸨X⸩) :
    _root_.LaurentSeries.residuePairing R (HahnSeries.single m a) f =
      (-m) • (a * f.coeff (-m)) := by
  rw [_root_.LaurentSeries.residuePairing_apply, HahnSeries.coeff_single_mul,
    _root_.LaurentSeries.coeff_derivative, show (-1 : ℤ) - m + 1 = -m by omega, mul_smul_comm]

/-- Evaluation of the residue pairing against `X^m`: `Res(X^m df) = (-m) • f_{-m}`. -/
theorem residuePairing_single_one_left (m : ℤ) (f : R⸨X⸩) :
    _root_.LaurentSeries.residuePairing R (HahnSeries.single m 1) f = (-m) • f.coeff (-m) := by
  rw [residuePairing_single_left, one_mul]

end ResiduePairing

section SemiringVanishing

variable {R : Type*} [Semiring R]

/-- If `constantCoeff F = 0`, then `[X^n] (F ^ k) = 0` whenever `n < k`. -/
theorem coeff_pow_eq_zero_of_constantCoeff_eq_zero {F : R⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) {k n : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (F ^ k) = 0 := by
  induction k generalizing n with
  | zero => exact (Nat.not_lt_zero n hnk).elim
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rcases Nat.eq_zero_or_pos ij.1 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Checkerboard parity vanishing for natural powers of an odd power series:
if `F` is odd and `n % 2 ≠ k % 2`, then `[X^n] (F ^ k) = 0`. -/
theorem coeff_pow_eq_zero_of_isOdd {F : R⟦X⟧} (hF : PowerSeries.IsOdd F)
    {n k : ℕ} (hnk : n % 2 ≠ k % 2) : PowerSeries.coeff n (F ^ k) = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have heven : (F ^ (m + m)).IsEven := by
      rw [← two_mul, pow_mul, sq]
      exact (hF.mul hF).pow m
    exact heven n (Nat.odd_iff.mpr (by omega))
  · have hodd : (F ^ (2 * m + 1)).IsOdd := by
      rw [pow_succ, pow_mul, sq]
      exact ((hF.mul hF).pow m).mul_isOdd hF
    exact hodd n (Nat.even_iff.mpr (by omega))

end SemiringVanishing

section CommRingOrthogonality

variable {R : Type*} [CommRing R]

private lemma sum_coeff_pow_mul_coeff_pow_of_subst {F G : R⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) (hG0 : PowerSeries.constantCoeff G = 0)
    (hFG : F.subst G = PowerSeries.X) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, PowerSeries.coeff j (F ^ k) * PowerSeries.coeff n (G ^ j) =
      if n = k then 1 else 0 := by
  by_cases hkn : k ≤ n
  · have hsub : (F ^ k).subst G = (PowerSeries.X : R⟦X⟧) ^ k := by
      rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hG0),
        map_pow, PowerSeries.coe_substAlgHom, hFG]
    have hcoeff := congrArg (PowerSeries.coeff n) hsub
    rw [PowerSeries.coeff_subst_eq_sum_range (F ^ k) hG0 n, PowerSeries.coeff_X_pow] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj1 hj2 ↦ ?_
    · rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    · rw [Finset.mem_range, Nat.lt_succ_iff] at hj1
      rw [Finset.mem_Icc, not_and] at hj2
      have hjk : j < k := Nat.lt_of_not_ge fun hkj ↦ hj2 hkj hj1
      rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hF0 hjk, zero_mul]
  · have hn_lt : n < k := Nat.lt_of_not_ge hkn
    rw [Finset.Icc_eq_empty_of_lt hn_lt, Finset.sum_empty, ite_eq_right]
    rintro rfl
    exact hn_lt.false

/-- Lower-triangular orthogonality of power-series substitution:
`∑_{j = k}^n ([X^j] F^k) ([X^n] (F⁻¹)^j) = δ_{n, k}`. -/
theorem sum_coeff_pow_mul_coeff_substInvOfIsUnit_pow {F : R⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : IsUnit (PowerSeries.coeff 1 F)) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n,
        PowerSeries.coeff j (F ^ k) * PowerSeries.coeff n (F.substInvOfIsUnit hF1 ^ j) =
      if n = k then 1 else 0 :=
  sum_coeff_pow_mul_coeff_pow_of_subst hF0 (PowerSeries.constantCoeff_substInvOfIsUnit F hF1)
    (PowerSeries.subst_substInvOfIsUnit_right F hF0 hF1) n k

/-- Dual lower-triangular orthogonality of power-series substitution:
`∑_{j = k}^n ([X^j] (F⁻¹)^k) ([X^n] F^j) = δ_{n, k}`. -/
theorem sum_coeff_substInvOfIsUnit_pow_mul_coeff_pow {F : R⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : IsUnit (PowerSeries.coeff 1 F)) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n,
        PowerSeries.coeff j (F.substInvOfIsUnit hF1 ^ k) * PowerSeries.coeff n (F ^ j) =
      if n = k then 1 else 0 :=
  sum_coeff_pow_mul_coeff_pow_of_subst (PowerSeries.constantCoeff_substInvOfIsUnit F hF1) hF0
    (PowerSeries.subst_substInvOfIsUnit_left F hF0 hF1) n k

end CommRingOrthogonality

section FieldInversion

variable {K : Type*} [Field K]

/-- **Formal Lagrange Inversion Theorem** in torsion-free `ℕ`-scalar form, valid over any field
`K` in arbitrary characteristic: for `F ∈ K⟦X⟧` with zero constant coefficient and unit linear
coefficient, `n • [X^n] (F⁻¹)^k = k • [X^(-k)] (F^(-n))` for all `n, k : ℕ`. -/
theorem nsmul_coeff_substInvOfIsUnit_pow {F : K⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : IsUnit (PowerSeries.coeff 1 F)) (n k : ℕ) :
    n • PowerSeries.coeff n (F.substInvOfIsUnit hF1 ^ k) =
      k • ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k) := by
  have hF_ne : F ≠ 0 := fun h ↦ by simp [h] at hF1
  have hF_ord : F.order = 1 := PowerSeries.order_eq_nat.mpr
    ⟨hF1.ne_zero, fun i hi ↦ by simp [Nat.lt_one_iff.mp hi, hF0]⟩
  have hres := _root_.LaurentSeries.residuePairing_substAlgHom hF0 hF_ne
    (HahnSeries.single (-n : ℤ) (1 : K)) ((F.substInvOfIsUnit hF1 ^ k : K⟦X⟧) : K⸨X⸩)
  have hleft : TauCeti.LaurentSeries.substAlgHom hF0 hF_ne
      (HahnSeries.single (-n : ℤ) (1 : K)) = (F : K⸨X⸩) ^ (-n : ℤ) := by
    rw [TauCeti.LaurentSeries.substAlgHom_single, HahnSeries.C_one, one_mul]
  have hright : TauCeti.LaurentSeries.substAlgHom hF0 hF_ne
      ((F.substInvOfIsUnit hF1 ^ k : K⟦X⟧) : K⸨X⸩) = HahnSeries.single (k : ℤ) (1 : K) := by
    rw [TauCeti.LaurentSeries.substAlgHom_coe, ← PowerSeries.coe_substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero' hF0), map_pow,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_substInvOfIsUnit_left F hF0 hF1,
      ← HahnSeries.ofPowerSeries_X_pow]
  rw [hleft, hright, _root_.LaurentSeries.residuePairing_eq_neg_swap,
    residuePairing_single_one_left, residuePairing_single_one_left, hF_ord, ENat.toNat_one,
    one_nsmul, ← neg_zsmul, neg_neg, neg_neg, natCast_zsmul, natCast_zsmul,
    _root_.LaurentSeries.coeff_coe_powerSeries] at hres
  exact hres.symm

/-- **Formal Lagrange Inversion Theorem** in characteristic zero: for `F ∈ K⟦X⟧` with
`constantCoeff F = 0` and unit linear coefficient, `[X^n] (F⁻¹)^k = (k / n) * [X^(-k)] (F^(-n))`
for all `n > 0` and `k : ℕ`. -/
theorem coeff_substInvOfIsUnit_pow [CharZero K] {F : K⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : IsUnit (PowerSeries.coeff 1 F))
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    PowerSeries.coeff n (F.substInvOfIsUnit hF1 ^ k) =
      ((k : K) / (n : K)) * ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k) := by
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm,
    ← nsmul_eq_mul, ← nsmul_eq_mul, nsmul_coeff_substInvOfIsUnit_pow hF0 hF1 n k]

/-- The `(n, k)`-entry of the `c`-rescaled falling-factorial lower-triangular power matrix of `F`,
equal to `c ^ (n - k) * n.descFactorial (n - k) * [X^n] (F ^ k)` for `k ≤ n` and `0` for
`n < k`. In characteristic zero this agrees with `c ^ (n - k) * (n! / k!) * [X^n] (F ^ k)`. -/
noncomputable def laurentPowerMat (c : K) (F : K⟦X⟧) (n k : ℕ) : K :=
  if k ≤ n then c ^ (n - k) * (n.descFactorial (n - k) : K) * PowerSeries.coeff n (F ^ k)
  else 0

/-- Definitional expansion of `PaperLib.LaurentSeries.laurentPowerMat`. -/
theorem laurentPowerMat_def (c : K) (F : K⟦X⟧) (n k : ℕ) :
    laurentPowerMat c F n k =
      if k ≤ n then c ^ (n - k) * (n.descFactorial (n - k) : K) * PowerSeries.coeff n (F ^ k)
      else 0 := by
  rfl

/-- The `(n, k)`-entry of the inverse `c`-rescaled falling-factorial lower-triangular matrix
attached to `F`, equal to `δ_{n, 0}` for `k = 0`,
`c ^ (n - k) * (n - 1).descFactorial (n - k) * [X^(-k)] (F ^ (-n))` for `1 ≤ k ≤ n`, and `0`
for `n < k`. In characteristic zero this agrees with
`c ^ (n - k) * ((n - 1)! / (k - 1)!) * [X^(-k)] (F ^ (-n))` on `1 ≤ k ≤ n`. -/
noncomputable def laurentInvPowerMat (c : K) (F : K⟦X⟧) (n k : ℕ) : K :=
  if k = 0 then (if n = 0 then 1 else 0)
  else if k ≤ n then
    c ^ (n - k) * ((n - 1).descFactorial (n - k) : K) * ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k)
  else 0

/-- Definitional expansion of `PaperLib.LaurentSeries.laurentInvPowerMat`. -/
theorem laurentInvPowerMat_def (c : K) (F : K⟦X⟧) (n k : ℕ) :
    laurentInvPowerMat c F n k =
      if k = 0 then (if n = 0 then 1 else 0)
      else if k ≤ n then
        c ^ (n - k) * ((n - 1).descFactorial (n - k) : K) * ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k)
      else 0 := by
  rfl

/-- Zero-column evaluation of `PaperLib.LaurentSeries.laurentPowerMat`. -/
@[simp]
theorem laurentPowerMat_zero_right (c : K) (F : K⟦X⟧) (n : ℕ) :
    laurentPowerMat c F n 0 = if n = 0 then 1 else 0 := by
  rw [laurentPowerMat_def, ite_eq_left (Nat.zero_le n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne']

/-- Zero-row evaluation of `PaperLib.LaurentSeries.laurentPowerMat`. -/
@[simp]
theorem laurentPowerMat_zero_left (c : K) (F : K⟦X⟧) (k : ℕ) :
    laurentPowerMat c F 0 k = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [laurentPowerMat_def, ite_eq_right (Nat.not_le_of_gt hk), ite_eq_right hk.ne']

/-- Lower-triangular vanishing of `PaperLib.LaurentSeries.laurentPowerMat`. -/
theorem laurentPowerMat_eq_zero_of_lt (c : K) (F : K⟦X⟧) {n k : ℕ}
    (hnk : n < k) : laurentPowerMat c F n k = 0 := by
  rw [laurentPowerMat_def, ite_eq_right (Nat.not_le_of_gt hnk)]

/-- Diagonal evaluation of `PaperLib.LaurentSeries.laurentPowerMat`. -/
theorem laurentPowerMat_diag (c : K) (F : K⟦X⟧) (n : ℕ) :
    laurentPowerMat c F n n = PowerSeries.coeff n (F ^ n) := by
  rw [laurentPowerMat_def, ite_eq_left le_rfl, Nat.sub_self, pow_zero, Nat.descFactorial_zero,
    Nat.cast_one, mul_one, one_mul]

/-- Zero-column evaluation of `PaperLib.LaurentSeries.laurentInvPowerMat`. -/
@[simp]
theorem laurentInvPowerMat_zero_right (c : K) (F : K⟦X⟧) (n : ℕ) :
    laurentInvPowerMat c F n 0 = if n = 0 then 1 else 0 := by
  rw [laurentInvPowerMat_def, ite_eq_left rfl]

/-- Zero-row evaluation of `PaperLib.LaurentSeries.laurentInvPowerMat`. -/
@[simp]
theorem laurentInvPowerMat_zero_left (c : K) (F : K⟦X⟧) (k : ℕ) :
    laurentInvPowerMat c F 0 k = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [laurentInvPowerMat_def, ite_eq_right hk.ne', ite_eq_right (Nat.not_le_of_gt hk),
      ite_eq_right hk.ne']

/-- Lower-triangular vanishing of `PaperLib.LaurentSeries.laurentInvPowerMat`. -/
theorem laurentInvPowerMat_eq_zero_of_lt (c : K) (F : K⟦X⟧) {n k : ℕ}
    (hnk : n < k) : laurentInvPowerMat c F n k = 0 := by
  rw [laurentInvPowerMat_def, ite_eq_right (by omega), ite_eq_right (Nat.not_le_of_gt hnk)]

/-- Successor-column evaluation of `PaperLib.LaurentSeries.laurentInvPowerMat` on `k + 1 ≤ n`. -/
theorem laurentInvPowerMat_succ_right (c : K) (F : K⟦X⟧) {n k : ℕ}
    (hkn : k + 1 ≤ n) :
    laurentInvPowerMat c F n (k + 1) =
      c ^ (n - (k + 1)) * ((n - 1).descFactorial (n - (k + 1)) : K) *
        ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-(k + 1 : ℕ)) := by
  rw [laurentInvPowerMat_def, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hkn]

private lemma descFactorial_mul_factorial_eq {n k : ℕ} (hkn : k ≤ n) :
    n.descFactorial (n - k) * k ! = n ! := by
  have h := Nat.descFactorial_mul_descFactorial (k := n - k) (m := n) (n := n) (Nat.sub_le n k)
  rwa [Nat.sub_sub_self hkn, Nat.descFactorial_self, Nat.descFactorial_self, mul_comm] at h

/-- Factorial-quotient representation of `PaperLib.LaurentSeries.laurentPowerMat` on `k ≤ n` in
characteristic zero. -/
theorem laurentPowerMat_eq_factorial_div [CharZero K] (c : K) (F : K⟦X⟧) {n k : ℕ}
    (hkn : k ≤ n) :
    laurentPowerMat c F n k =
      c ^ (n - k) * (((n)! : K) / ((k)! : K)) * PowerSeries.coeff n (F ^ k) := by
  have hkK : ((k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : (n.descFactorial (n - k) : K) * ((k)! : K) = ((n)! : K) := by
    exact_mod_cast descFactorial_mul_factorial_eq hkn
  rw [laurentPowerMat_def, ite_eq_left hkn, eq_div_iff hkK |>.mpr hmul]

/-- Factorial-quotient representation of `PaperLib.LaurentSeries.laurentInvPowerMat` on `1 ≤ k ≤ n`
in characteristic zero. -/
theorem laurentInvPowerMat_eq_factorial_div [CharZero K] (c : K) (F : K⟦X⟧) {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) :
    laurentInvPowerMat c F n k =
      c ^ (n - k) * (((n - 1)! : K) / ((k - 1)! : K)) *
        ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k) := by
  have hk1K : ((k - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hle : k - 1 ≤ n - 1 := Nat.sub_le_sub_right hkn 1
  have hsub : (n - 1) - (k - 1) = n - k := by omega
  have hmul : ((n - 1).descFactorial (n - k) : K) * ((k - 1)! : K) = ((n - 1)! : K) := by
    rw [← hsub]
    exact_mod_cast descFactorial_mul_factorial_eq hle
  rw [laurentInvPowerMat_def, ite_eq_right hk.ne', ite_eq_left hkn,
    (eq_div_iff hk1K).mpr hmul]

/-- In characteristic zero, `laurentInvPowerMat c F` coincides with `laurentPowerMat c (F⁻¹)`. -/
theorem laurentInvPowerMat_eq_laurentPowerMat_substInvOfIsUnit [CharZero K] (c : K)
    {F : K⟦X⟧} (hF0 : PowerSeries.constantCoeff F = 0)
    (hF1 : IsUnit (PowerSeries.coeff 1 F)) (n k : ℕ) :
    laurentInvPowerMat c F n k = laurentPowerMat c (F.substInvOfIsUnit hF1) n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hkn : k ≤ n
    · have hn : 0 < n := hk.trans_le hkn
      rw [laurentInvPowerMat_eq_factorial_div c F hk hkn,
        laurentPowerMat_eq_factorial_div c (F.substInvOfIsUnit hF1) hkn,
        coeff_substInvOfIsUnit_pow hF0 hF1 hn k, ← Nat.mul_factorial_pred hn.ne',
        ← Nat.mul_factorial_pred hk.ne']
      have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hn1K : ((n - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk1K : ((k - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
    · have hnk : n < k := Nat.lt_of_not_ge hkn
      rw [laurentInvPowerMat_eq_zero_of_lt c F hnk,
        laurentPowerMat_eq_zero_of_lt c (F.substInvOfIsUnit hF1) hnk]

private lemma sum_laurentPowerMat_mul_laurentPowerMat (c : K) {F G : K⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F = 0) (hG0 : PowerSeries.constantCoeff G = 0)
    (hGF : G.subst F = PowerSeries.X) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, laurentPowerMat c F n j * laurentPowerMat c G j k =
      if n = k then 1 else 0 := by
  have hsum :
      ∑ j ∈ Finset.Icc k n, laurentPowerMat c F n j * laurentPowerMat c G j k =
        c ^ (n - k) * (n.descFactorial (n - k) : K) *
          ∑ j ∈ Finset.Icc k n, PowerSeries.coeff j (G ^ k) * PowerSeries.coeff n (F ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [laurentPowerMat_def, laurentPowerMat_def, ite_eq_left hj.2, ite_eq_left hj.1]
    have hpow : c ^ (n - j) * c ^ (j - k) = c ^ (n - k) := by
      rw [← pow_add, show n - j + (j - k) = n - k by omega]
    have hdesc : n.descFactorial (n - j) * j.descFactorial (j - k) = n.descFactorial (n - k) := by
      have h := Nat.descFactorial_mul_descFactorial (k := n - j) (m := n - k) (n := n) (by omega)
      rwa [show n - (n - j) = j by omega, show n - k - (n - j) = j - k by omega, mul_comm] at h
    calc
      (c ^ (n - j) * (n.descFactorial (n - j) : K) * PowerSeries.coeff n (F ^ j)) *
          (c ^ (j - k) * (j.descFactorial (j - k) : K) * PowerSeries.coeff j (G ^ k))
          = (c ^ (n - j) * c ^ (j - k)) *
              ((n.descFactorial (n - j) * j.descFactorial (j - k) : ℕ) : K) *
              (PowerSeries.coeff j (G ^ k) * PowerSeries.coeff n (F ^ j)) := by
            push_cast; ring
      _ = c ^ (n - k) * (n.descFactorial (n - k) : K) *
            (PowerSeries.coeff j (G ^ k) * PowerSeries.coeff n (F ^ j)) := by
          rw [hpow, hdesc]
  rw [hsum, sum_coeff_pow_mul_coeff_pow_of_subst hG0 hF0 hGF n k]
  split_ifs with hnk
  · subst hnk
    simp
  · simp

/-- Weighted factorial-rescaled lower-triangular matrix right-inversion over a field of
characteristic zero:
`∑_{j = k}^n laurentPowerMat c F n j * laurentInvPowerMat c F j k = δ_{n, k}`. -/
theorem sum_laurentPowerMat_mul_laurentInvPowerMat [CharZero K] (c : K)
    {F : K⟦X⟧} (hF0 : PowerSeries.constantCoeff F = 0)
    (hF1 : IsUnit (PowerSeries.coeff 1 F)) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, laurentPowerMat c F n j * laurentInvPowerMat c F j k =
      if n = k then 1 else 0 := by
  simp_rw [laurentInvPowerMat_eq_laurentPowerMat_substInvOfIsUnit c hF0 hF1]
  exact sum_laurentPowerMat_mul_laurentPowerMat c hF0
    (PowerSeries.constantCoeff_substInvOfIsUnit F hF1)
    (PowerSeries.subst_substInvOfIsUnit_left F hF0 hF1) n k

/-- Weighted factorial-rescaled lower-triangular matrix left-inversion over a field of
characteristic zero:
`∑_{j = k}^n laurentInvPowerMat c F n j * laurentPowerMat c F j k = δ_{n, k}`. -/
theorem sum_laurentInvPowerMat_mul_laurentPowerMat [CharZero K] (c : K)
    {F : K⟦X⟧} (hF0 : PowerSeries.constantCoeff F = 0)
    (hF1 : IsUnit (PowerSeries.coeff 1 F)) (n k : ℕ) :
    ∑ j ∈ Finset.Icc k n, laurentInvPowerMat c F n j * laurentPowerMat c F j k =
      if n = k then 1 else 0 := by
  simp_rw [laurentInvPowerMat_eq_laurentPowerMat_substInvOfIsUnit c hF0 hF1]
  exact sum_laurentPowerMat_mul_laurentPowerMat c
    (PowerSeries.constantCoeff_substInvOfIsUnit F hF1) hF0
    (PowerSeries.subst_substInvOfIsUnit_right F hF0 hF1) n k

/-- Reduction of negative Laurent powers of `F = X * F₁` (with `F₁` a unit power series) to
nonnegative power-series coefficients of `F₁⁻¹`:
`[X^(-k)] (F^(-n)) = if k ≤ n then [X^(n - k)] (F₁⁻¹)^n else 0`. -/
theorem coeff_neg_zpow_of_eq_X_mul {F F₁ : K⟦X⟧}
    (hF : F = PowerSeries.X * F₁) (hF₁ : IsUnit (PowerSeries.constantCoeff F₁))
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k) =
      if k ≤ n then PowerSeries.coeff (n - k) ((F₁⁻¹ : K⟦X⟧) ^ n) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have hinv : (F₁ : K⸨X⸩)⁻¹ = ((F₁⁻¹ : K⟦X⟧) : K⸨X⸩) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel F₁ hF₁.ne_zero, PowerSeries.coe_one]
  have hzpow : (F : K⸨X⸩) ^ (-(m + 1 : ℕ) : ℤ) =
      HahnSeries.single (-(m + 1 : ℕ) : ℤ) (1 : K) *
        (((F₁⁻¹ : K⟦X⟧) ^ (m + 1) : K⟦X⟧) : K⸨X⸩) := by
    rw [hF, PowerSeries.coe_mul, PowerSeries.coe_X, mul_zpow, zpow_neg, zpow_natCast,
      HahnSeries.single_pow, nsmul_one, one_pow, HahnSeries.inv_single, inv_one,
      zpow_neg, zpow_natCast, ← inv_pow, hinv, ← PowerSeries.coe_pow]
  rw [hzpow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    show (-((j + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by
      omega,
    PowerSeries.coeff_coe]
  by_cases hjm : j + 1 ≤ m + 1
  · have hnn : ¬ (((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) < 0) := by omega
    rw [ite_eq_right hnn, ite_eq_left hjm, ← Int.ofNat_sub hjm, Int.natAbs_natCast]
  · have hlt : ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) < 0 := by omega
    rw [ite_eq_left hlt, ite_eq_right hjm]

private lemma powerSeries_inv_eq_of_mul_eq_one {F G : K⟦X⟧}
    (hF0 : PowerSeries.constantCoeff F ≠ 0) (hGF : G * F = 1) : F⁻¹ = G := by
  calc
    F⁻¹ = (G * F) * F⁻¹ := by rw [hGF, one_mul]
    _ = G * (F * F⁻¹) := mul_assoc _ _ _
    _ = G := by rw [PowerSeries.mul_inv_cancel F hF0, mul_one]

/-- Checkerboard parity vanishing for negative Laurent powers of an odd power series:
if `F` is odd with unit linear coefficient and `n % 2 ≠ k % 2`, then `[X^(-k)] (F^(-n)) = 0`. -/
theorem coeff_neg_zpow_eq_zero_of_isOdd {F : K⟦X⟧} (hF : PowerSeries.IsOdd F)
    (hF1 : IsUnit (PowerSeries.coeff 1 F)) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hnk : n % 2 ≠ k % 2) : ((F : K⸨X⸩) ^ (-n : ℤ)).coeff (-k) = 0 := by
  set F₁ : K⟦X⟧ := PowerSeries.mk fun m ↦ PowerSeries.coeff (m + 1) F
  have hF_eq : F = PowerSeries.X * F₁ := by
    have h := PowerSeries.eq_X_mul_shift_add_const F
    rwa [hF.constantCoeff_eq_zero, map_zero, add_zero] at h
  have hF₁_unit : IsUnit (PowerSeries.constantCoeff F₁) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
    exact hF1
  have hF₁_even : F₁.IsEven := fun m hm ↦ by
    rw [PowerSeries.coeff_mk]
    exact hF (m + 1) hm.add_one
  have hF₁_inv_even : (F₁⁻¹ : K⟦X⟧).IsEven := by
    have hinv : (F₁⁻¹ : K⟦X⟧) = Ring.inverse F₁ :=
      powerSeries_inv_eq_of_mul_eq_one hF₁_unit.ne_zero
        (Ring.inverse_mul_cancel F₁ (PowerSeries.isUnit_iff_constantCoeff.mpr hF₁_unit))
    exact hinv ▸ hF₁_even.ring_inverse
  rw [coeff_neg_zpow_of_eq_X_mul hF_eq hF₁_unit hn hk]
  split_ifs with hkn
  · exact (hF₁_inv_even.pow n) (n - k) (Nat.odd_iff.mpr (by omega))
  · rfl

end FieldInversion

/-- Catalan generating-function formula over `ℚ`: the compositional inverse of `X * (1 - X) ∈ ℚ⟦X⟧`
has `n`-th coefficient equal to the `(n - 1)`-st Catalan number `catalan (n - 1)` for all
`n > 0`. -/
theorem coeff_substInvOfIsUnit_X_mul_one_sub (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n
        ((PowerSeries.X * (1 - PowerSeries.X : ℚ⟦X⟧)).substInvOfIsUnit (by simp)) =
      (catalan (n - 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  set F : ℚ⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X)
  have hF0 : PowerSeries.constantCoeff F = 0 := by simp [F]
  have hF1 : IsUnit (PowerSeries.coeff 1 F) := by simp [F]
  have hF₁ : IsUnit (PowerSeries.constantCoeff (1 - PowerSeries.X : ℚ⟦X⟧)) := by simp
  have hinv : ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) = PowerSeries.mk 1 :=
    powerSeries_inv_eq_of_mul_eq_one (by simp) (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  rw [← pow_one (F.substInvOfIsUnit hF1), coeff_substInvOfIsUnit_pow hF0 hF1 hn 1,
    coeff_neg_zpow_of_eq_X_mul rfl hF₁ hn Nat.one_pos, ite_eq_left (Nat.le_add_left 1 m),
    Nat.add_sub_cancel, hinv, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
  push_cast
  field_simp

/-! ### Non-vacuity and characteristic-`p` sharpness examples -/

example : PowerSeries.coeff 3
    ((PowerSeries.X * (1 - PowerSeries.X : ℚ⟦X⟧)).substInvOfIsUnit (by simp)) = 2 := by
  rw [coeff_substInvOfIsUnit_X_mul_one_sub 3 (by decide)]
  norm_num [catalan_succ]

example : laurentPowerMat (1 : ℚ) (PowerSeries.X * (1 - PowerSeries.X : ℚ⟦X⟧)) 1 2 = 0 :=
  laurentPowerMat_eq_zero_of_lt 1 _ (by decide)

end PaperLib.LaurentSeries
