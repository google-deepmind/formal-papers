module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Monic Classical Orthogonal Polynomials

Defines the monic normalizations of the classical physicists' Hermite, generalized Laguerre, and
Jacobi orthogonal polynomials over any characteristic-zero field `K` (`Polynomial.monicHermite`,
`Polynomial.monicLaguerre`, and `Polynomial.monicJacobi`), and establishes their degree and
leading-coefficient APIs, differential and ladder operators, parameter-shift and contiguous
relations, Hermite--Laguerre quadratic transformations, symmetric three-term recurrences, and
pole-sharpness counterexamples along the Jacobi degree-reduction locus.

## Main declarations

* Definitions, degrees, functoriality, and Gamma conversion:
  `Polynomial.monicHermite`, `Polynomial.monicHermite_def`, `Polynomial.monicHermite_zero`,
  `Polynomial.monicHermite_one`, `Polynomial.monicHermite_two`, `Polynomial.monicHermite_three`,
  `Polynomial.monic_monicHermite`, `Polynomial.natDegree_monicHermite`,
  `Polynomial.degree_monicHermite`, `Polynomial.monicHermite_ne_zero`,
  `Polynomial.physicistsHermite_map_eq_two_pow_mul_monicHermite`, `Polynomial.map_monicHermite`,
  `Polynomial.monicLaguerre`, `Polynomial.monicLaguerre_def`, `Polynomial.monicLaguerre_zero`,
  `Polynomial.monicLaguerre_one`, `Polynomial.monicLaguerre_two`, `Polynomial.coeff_monicLaguerre`,
  `Polynomial.monic_monicLaguerre`, `Polynomial.natDegree_monicLaguerre`,
  `Polynomial.degree_monicLaguerre`, `Polynomial.monicLaguerre_ne_zero`,
  `Polynomial.genLaguerre_eq_div_factorial_mul_monicLaguerre`, `Polynomial.map_monicLaguerre`,
  `Polynomial.monicJacobi`, `Polynomial.monicJacobi_def`, `Polynomial.monicJacobi_zero`,
  `Polynomial.monicJacobi_one`, `Polynomial.monicJacobi_symm_one`,
  `Polynomial.ringChoose_jacobi_ne_zero_iff`, `Polynomial.monic_monicJacobi`,
  `Polynomial.natDegree_monicJacobi`, `Polynomial.degree_monicJacobi`,
  `Polynomial.monicJacobi_ne_zero`, `Polynomial.jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi`,
  `Polynomial.monicJacobi_eq_zero_of_choose_eq_zero`, `Polynomial.map_monicJacobi`,
  `Polynomial.ringChoose_jacobi_ne_zero_of_add_ne_neg_nat`,
  `Polynomial.jacobiPoly_eq_gamma_mul_monicJacobi`.
* Monic Hermite and Laguerre calculus, shifts, and recurrences:
  `Polynomial.derivative_monicHermite`, `Polynomial.monicHermite_add_two`,
  `Polynomial.monicHermite_succ`, `Polynomial.derivative_sub_two_X_mul_monicHermite`,
  `Polynomial.monicHermite_comp_neg_X`, `Polynomial.eval_neg_monicHermite`,
  `Polynomial.derivative_monicLaguerre`, `Polynomial.monicLaguerre_sub_one_eq_add`,
  `Polynomial.X_mul_derivative_add_sub_mul_monicLaguerre`,
  `Polynomial.X_mul_monicLaguerre_add_one`, `Polynomial.monicLaguerre_add_two`,
  `Polynomial.monicLaguerre_three_term`, `Polynomial.mul_X_monicLaguerre_sub_mul_eq`.
* Quadratic transformations between monic Hermite and monic Laguerre polynomials:
  `Polynomial.monicHermite_two_mul_eq_monicLaguerre_comp_sq`,
  `Polynomial.monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq`.
* Monic Jacobi reflection, calculus, contiguous shifts, recurrences, and pole sharpness:
  `Polynomial.monicJacobi_comp_neg_X`, `Polynomial.eval_neg_monicJacobi`,
  `Polynomial.derivative_monicJacobi`, `Polynomial.derivative_monicJacobi_pole_sharpness`,
  `Polynomial.one_sub_X_sq_mul_derivative_monicJacobi`,
  `Polynomial.one_sub_X_sq_mul_derivative_monicJacobi_pole_sharpness`,
  `Polynomial.monicJacobi_contiguous_one_sub_X`,
  `Polynomial.monicJacobi_contiguous_one_sub_X_pole_sharpness`,
  `Polynomial.monicJacobi_contiguous_alpha_sub`,
  `Polynomial.monicJacobi_contiguous_alpha_sub_pole_sharpness`,
  `Polynomial.monicJacobi_contiguous_beta_sub_alpha_sub`,
  `Polynomial.monicJacobi_contiguous_beta_sub_alpha_sub_pole_sharpness`,
  `Polynomial.monicJacobi_mixed_param_shift`,
  `Polynomial.monicJacobi_mixed_param_shift_pole_sharpness`,
  `Polynomial.monicJacobi_symm_three_term_cleared`, `Polynomial.monicJacobi_symm_add_two`,
  `Polynomial.monicJacobi_symm_add_two_of_one_le`, `Polynomial.monicJacobi_symm_two`,
  `Polynomial.monicJacobi_symm_two_neg_half`,
  `Polynomial.monicJacobi_symm_three_term_pole_sharpness`.

## References

* Christiane Quesne, *Connecting Exceptional Orthogonal Polynomials of Different Kind*,
  arXiv:2310.16674 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Section 1: Definitions and Core Normalization API -/

section Helpers

variable {K : Type*} [Field K] [CharZero K]

private lemma factorial_mul_choose_eq_ascPochhammer (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma neg_one_pow_mul_self (R : Type*) [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma succ_mul_choose (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma succ_mul_choose_eq_sub (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
  have h := Ring.choose_smul_choose a (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h
  linear_combination h

private lemma sub_mul_choose_eq_mul_choose_sub (a : K) (k : ℕ) :
    (a - k) * Ring.choose a k = a * Ring.choose (a - 1) k :=
  (succ_mul_choose_eq_sub a k).symm.trans (succ_mul_choose a k)

private lemma ringChoose_step_two (r : K) (m : ℕ) :
    ((m : K) + 1) * (r + 1 - m) * Ring.choose (r + 2) (m + 1) =
      (r + 2) * (r + 1) * Ring.choose r m := by
  have h1 := succ_mul_choose (r + 2) m
  have h2 := succ_mul_choose_eq_sub (r + 1) m
  have h3 := succ_mul_choose (r + 1) m
  rw [show r + 2 - 1 = r + 1 by ring] at h1
  rw [add_sub_cancel_right] at h3
  calc ((m : K) + 1) * (r + 1 - m) * Ring.choose (r + 2) (m + 1)
      = (r + 1 - m) * (((m : K) + 1) * Ring.choose (r + 2) (m + 1)) := by ring
    _ = (r + 2) * ((r + 1 - m) * Ring.choose (r + 1) m) := by rw [h1]; ring
    _ = (r + 2) * (((m : K) + 1) * Ring.choose (r + 1) (m + 1)) := by rw [← h2]
    _ = (r + 2) * (r + 1) * Ring.choose r m := by rw [h3]; ring

private lemma C_two_pow_inv_mul_div (a c : K) (n : ℕ) (hc : c ≠ 0) :
    C ((2 : K) ^ n * a * c⁻¹) * C (c / (2 : K) ^ n) = C a := by
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [← map_mul]; congr 1; field_simp [hc, h2n]

end Helpers

section MonicHermiteCore

/-- The `n`-th monic-scaled Hermite polynomial `\widehat{H}_n(X) = 2^{-n} H_n^{\mathrm{phys}}(X)` in
`K[X]` over a field `K` (monic of degree `n` whenever `CharZero K`). -/
noncomputable def monicHermite (K : Type*) [Field K] (n : ℕ) : K[X] :=
  C ((2 : K) ^ n)⁻¹ * (physicistsHermite n).map (Int.castRingHom K)

variable (K : Type*) [Field K]

/-- Definitional expansion of `Polynomial.monicHermite`. -/
theorem monicHermite_def (n : ℕ) :
    monicHermite K n = C ((2 : K) ^ n)⁻¹ * (physicistsHermite n).map (Int.castRingHom K) := by
  rfl

/-- The degree-`0` monic Hermite polynomial is `1`. -/
@[simp, grind =]
theorem monicHermite_zero : monicHermite K 0 = 1 := by simp [monicHermite_def]

variable [CharZero K]

/-- The degree-`1` monic Hermite polynomial is `X`. -/
@[simp, grind =]
theorem monicHermite_one : monicHermite K 1 = X := by
  rw [monicHermite_def, pow_one, physicistsHermite_one, Polynomial.map_mul, Polynomial.map_ofNat,
    Polynomial.map_X, ← mul_assoc, ← C_ofNat, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one,
    one_mul]

/-- Explicit formula for the degree-`2` monic Hermite polynomial: `X ^ 2 - 1 / 2`. -/
theorem monicHermite_two : monicHermite K 2 = X ^ 2 - C (1 / 2 : K) := by
  rw [monicHermite_def, physicistsHermite_two]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    mul_sub, ← mul_assoc]
  rw [show (4 : ℤ[X]) = C 4 from rfl, show (2 : ℤ[X]) = C 2 from rfl, map_C, map_C,
    ← map_mul, ← map_mul]
  norm_num

/-- Explicit formula for the degree-`3` monic Hermite polynomial: `X ^ 3 - (3 / 2) X`. -/
theorem monicHermite_three : monicHermite K 3 = X ^ 3 - C (3 / 2 : K) * X := by
  rw [monicHermite_def, physicistsHermite_three]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    mul_sub, ← mul_assoc]
  rw [show (8 : ℤ[X]) = C 8 from rfl, show (12 : ℤ[X]) = C 12 from rfl, map_C, map_C,
    ← map_mul, ← map_mul]
  norm_num

/-- Every `monicHermite K n` is monic. -/
theorem monic_monicHermite (n : ℕ) : (monicHermite K n).Monic := by
  have h2 : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [Monic, monicHermite_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_map_physicistsHermite h2, inv_mul_cancel₀ h2]

/-- Every `monicHermite K n` is nonzero. -/
theorem monicHermite_ne_zero (n : ℕ) : monicHermite K n ≠ 0 :=
  (monic_monicHermite K n).ne_zero

/-- The natural degree of `monicHermite K n` is `n`. -/
@[simp]
theorem natDegree_monicHermite (n : ℕ) : (monicHermite K n).natDegree = n := by
  have h2 : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [monicHermite_def, natDegree_C_mul (inv_ne_zero h2), natDegree_map_physicistsHermite h2]

/-- The degree of `monicHermite K n` in `WithBot ℕ` is `n`. -/
@[simp]
theorem degree_monicHermite (n : ℕ) : (monicHermite K n).degree = n := by
  rw [degree_eq_natDegree (monicHermite_ne_zero K n), natDegree_monicHermite]

/-- Rescaling bridge expressing `physicistsHermite n` mapped into `K[X]` as `2 ^ n` times
`monicHermite K n`. -/
theorem physicistsHermite_map_eq_two_pow_mul_monicHermite (n : ℕ) :
    (physicistsHermite n).map (Int.castRingHom K) = C ((2 : K) ^ n) * monicHermite K n := by
  rw [monicHermite_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), map_one, one_mul]

end MonicHermiteCore

/-- Functoriality of `monicHermite` under ring homomorphisms between fields. -/
@[simp]
theorem map_monicHermite {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (n : ℕ) :
    (monicHermite K n).map f = monicHermite L n := by
  rw [monicHermite_def, monicHermite_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
    RingHom.ext_int (f.comp (Int.castRingHom K)) (Int.castRingHom L), map_inv₀, map_pow, map_ofNat]

section MonicLaguerreCore

/-- The `n`-th monic generalized Laguerre polynomial
`\widehat{L}_n^{(\alpha)}(X) = (-1)^n n! L_n^{(\alpha)}(X)` in `K[X]`. -/
noncomputable def monicLaguerre (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) : K[X] :=
  C ((-1 : K) ^ n * (n ! : K)) * genLaguerre K α n

variable (K : Type*) [Field K] [CharZero K]

/-- Definitional expansion of `Polynomial.monicLaguerre`. -/
theorem monicLaguerre_def (α : K) (n : ℕ) :
    monicLaguerre K α n = C ((-1 : K) ^ n * (n ! : K)) * genLaguerre K α n := by
  rfl

/-- The degree-`0` monic Laguerre polynomial is `1`. -/
@[simp, grind =]
theorem monicLaguerre_zero (α : K) : monicLaguerre K α 0 = 1 := by
  simp [monicLaguerre_def]

/-- The degree-`1` monic Laguerre polynomial is `X - C (α + 1)`. -/
@[simp, grind =]
theorem monicLaguerre_one (α : K) : monicLaguerre K α 1 = X - C (α + 1) := by
  rw [monicLaguerre_def, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, map_neg, map_one,
    genLaguerre_one]
  ring

/-- Closed-form `k`-th coefficient of `monicLaguerre K α n`. -/
@[simp, grind =]
theorem coeff_monicLaguerre (α : K) (n k : ℕ) :
    (monicLaguerre K α n).coeff k =
      if k ≤ n then (-1 : K) ^ (n - k) * ((n ! : K) / (k ! : K)) * Ring.choose (α + n) (n - k)
      else 0 := by
  rw [monicLaguerre_def, coeff_C_mul, coeff_genLaguerre]
  split_ifs with hkn
  · have hsign : (-1 : K) ^ n * (-1 : K) ^ k = (-1 : K) ^ (n - k) := by
      have h1 : (-1 : K) ^ n = (-1 : K) ^ (n - k) * (-1 : K) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [h1, mul_assoc, neg_one_pow_mul_self, mul_one]
    calc ((-1 : K) ^ n * (n ! : K)) * ((-1 : K) ^ k * Ring.choose (α + n) (n - k) / (k ! : K))
        = ((-1 : K) ^ n * (-1 : K) ^ k) * ((n ! : K) / (k ! : K)) *
            Ring.choose (α + n) (n - k) := by ring
      _ = (-1 : K) ^ (n - k) * ((n ! : K) / (k ! : K)) * Ring.choose (α + n) (n - k) := by
          rw [hsign]
  · simp

/-- Every `monicLaguerre K α n` is monic. -/
theorem monic_monicLaguerre (α : K) (n : ℕ) : (monicLaguerre K α n).Monic := by
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Monic, monicLaguerre_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_genLaguerre]
  field_simp [hfac]
  rw [sq, neg_one_pow_mul_self]

/-- Every `monicLaguerre K α n` is nonzero. -/
theorem monicLaguerre_ne_zero (α : K) (n : ℕ) : monicLaguerre K α n ≠ 0 :=
  (monic_monicLaguerre K α n).ne_zero

/-- The natural degree of `monicLaguerre K α n` is `n`. -/
@[simp]
theorem natDegree_monicLaguerre (α : K) (n : ℕ) : (monicLaguerre K α n).natDegree = n := by
  have hc : (-1 : K) ^ n * (n ! : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [monicLaguerre_def, natDegree_C_mul hc, natDegree_genLaguerre]

/-- The degree of `monicLaguerre K α n` in `WithBot ℕ` is `n`. -/
@[simp]
theorem degree_monicLaguerre (α : K) (n : ℕ) : (monicLaguerre K α n).degree = n := by
  rw [degree_eq_natDegree (monicLaguerre_ne_zero K α n), natDegree_monicLaguerre]

/-- Inverse rescaling bridge: `L_n^{(α)} = ((-1)^n / n!) \widehat{L}_n^{(α)}`. -/
theorem genLaguerre_eq_div_factorial_mul_monicLaguerre (α : K) (n : ℕ) :
    genLaguerre K α n = C ((-1 : K) ^ n / (n ! : K)) * monicLaguerre K α n := by
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [monicLaguerre_def, ← mul_assoc, ← map_mul]
  have hc : (-1 : K) ^ n / (n ! : K) * ((-1 : K) ^ n * (n ! : K)) = 1 := by
    field_simp [hfac]; rw [sq, neg_one_pow_mul_self]
  rw [hc, map_one, one_mul]

/-- Explicit formula for the degree-`2` monic Laguerre polynomial:
`X ^ 2 - (2α + 4) X + (α + 1)(α + 2)`. -/
theorem monicLaguerre_two (α : K) :
    monicLaguerre K α 2 = X ^ 2 - C (2 * α + 4) * X + C ((α + 1) * (α + 2)) := by
  have h := genLaguerre_mul_add_two K α 0
  rw [Nat.cast_zero, zero_add, mul_zero, zero_add, zero_add, genLaguerre_one, genLaguerre_zero,
    mul_one] at h
  have h2 : monicLaguerre K α 2 = C (2 : K) * genLaguerre K α 2 := by
    rw [monicLaguerre_def]; norm_num
  rw [h2, show C (2 : K) = C ((2 : K)) by rfl, h]
  simp only [map_add, map_mul, map_ofNat, map_one]
  ring

end MonicLaguerreCore

/-- Functoriality of `monicLaguerre` under ring homomorphisms between characteristic-zero fields. -/
@[simp]
theorem map_monicLaguerre {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : K) (n : ℕ) :
    (monicLaguerre K α n).map f = monicLaguerre L (f α) n := by
  rw [monicLaguerre_def, monicLaguerre_def, Polynomial.map_mul, Polynomial.map_C, map_genLaguerre,
    map_mul, map_pow, map_neg, map_one, map_natCast]

section MonicJacobiCore

/-- The `n`-th monic Jacobi polynomial
`\widehat{P}_n^{(\alpha,\beta)}(X) = 2^n \binom{\alpha+\beta+2n}{n}^{-1} P_n^{(\alpha,\beta)}(X)`
in `K[X]` over a characteristic-zero field `K`. -/
noncomputable def monicJacobi (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) : K[X] :=
  C ((2 : K) ^ n * (Ring.choose (α + β + 2 * (n : K)) n)⁻¹) * jacobiPoly K α β n

/-- Definitional expansion of `Polynomial.monicJacobi`. -/
theorem monicJacobi_def (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    monicJacobi K α β n =
      C ((2 : K) ^ n * (Ring.choose (α + β + 2 * (n : K)) n)⁻¹) * jacobiPoly K α β n := by
  rfl

/-- The degree-`0` monic Jacobi polynomial is `1` unconditionally for all parameters `α, β`. -/
@[simp, grind =]
theorem monicJacobi_zero (K : Type*) [Field K] [CharZero K] (α β : K) :
    monicJacobi K α β 0 = 1 := by
  simp [monicJacobi_def]

/-- Explicit formula for the degree-`1` monic Jacobi polynomial when `α + β + 2 ≠ 0`:
`\widehat{P}_1^{(α,β)}(X) = X + (α - β) / (α + β + 2)`. -/
theorem monicJacobi_one {K : Type*} [Field K] [CharZero K] {α β : K} (h : α + β + 2 ≠ 0) :
    monicJacobi K α β 1 = X + C ((α - β) / (α + β + 2)) := by
  rw [monicJacobi_def, pow_one, Nat.cast_one, mul_one, Ring.choose_one_right, jacobiPoly_one,
    mul_add, ← mul_assoc, ← map_mul, ← map_mul]
  have h1 : (2 : K) * (α + β + 2)⁻¹ * ((α + β + 2) / 2) = 1 := by field_simp [h]
  have h2 : (2 : K) * (α + β + 2)⁻¹ * ((α - β) / 2) = (α - β) / (α + β + 2) := by
    field_simp [h]
  rw [h1, h2, map_one, one_mul]

/-- Symmetric degree-`1` monic Jacobi polynomial: when `2γ + 2 ≠ 0`,
`\widehat{P}_1^{(γ,γ)}(X) = X`. -/
theorem monicJacobi_symm_one {K : Type*} [Field K] [CharZero K] {γ : K} (h : 2 * γ + 2 ≠ 0) :
    monicJacobi K γ γ 1 = X := by
  rw [monicJacobi_one (by simpa [two_mul] using h), sub_self, zero_div, map_zero, add_zero]

/-- Exact non-degeneracy locus of the Jacobi leading binomial coefficient:
`Ring.choose (α + β + 2n) n ≠ 0` if and only if `α + β + n + 1 + k ≠ 0` for all `k < n`. -/
theorem ringChoose_jacobi_ne_zero_iff {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ) :
    Ring.choose (α + β + 2 * (n : K)) n ≠ 0 ↔ ∀ k < n, α + β + (n : K) + 1 + (k : K) ≠ 0 := by
  have hmul := factorial_mul_choose_eq_ascPochhammer (α + β + (n : K) + 1) n
  rw [show α + β + (n : K) + 1 + (n : K) - 1 = α + β + 2 * (n : K) by ring] at hmul
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  constructor
  · intro hne k hk h0
    apply hne
    have hp0 : (ascPochhammer K n).eval (α + β + (n : K) + 1) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨k, hk, by linear_combination h0⟩
    exact (mul_eq_zero.mp (hmul.trans hp0)).resolve_left hfac
  · intro hreg hz
    rw [hz, mul_zero, eq_comm, ascPochhammer_eval_eq_zero_iff] at hmul
    rcases hmul with ⟨k, hk, h0⟩
    exact hreg k hk (by linear_combination h0)

/-- Whenever `Ring.choose (α + β + 2n) n ≠ 0`, `monicJacobi K α β n` has natural degree `n`. -/
theorem natDegree_monicJacobi {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    (monicJacobi K α β n).natDegree = n := by
  have hc : (2 : K) ^ n * (Ring.choose (α + β + 2 * (n : K)) n)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero n two_ne_zero) (inv_ne_zero h)
  have hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
    have hk' := (ringChoose_jacobi_ne_zero_iff α β n).mp h k hk
    intro h0; exact hk' (by linear_combination h0)
  rw [monicJacobi_def, natDegree_C_mul hc, natDegree_jacobiPoly α β n hreg]

/-- Whenever `Ring.choose (α + β + 2n) n ≠ 0`, `monicJacobi K α β n` is monic. -/
theorem monic_monicJacobi {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    (monicJacobi K α β n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicJacobi h, monicJacobi_def, coeff_C_mul,
    coeff_jacobiPoly_self]
  have h2 : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h, h2]

/-- Whenever `Ring.choose (α + β + 2n) n ≠ 0`, `monicJacobi K α β n` is nonzero. -/
theorem monicJacobi_ne_zero {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    monicJacobi K α β n ≠ 0 :=
  (monic_monicJacobi h).ne_zero

/-- Whenever `Ring.choose (α + β + 2n) n ≠ 0`, `monicJacobi K α β n` has degree `n` in
`WithBot ℕ`. -/
theorem degree_monicJacobi {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    (monicJacobi K α β n).degree = n := by
  rw [degree_eq_natDegree (monicJacobi_ne_zero h), natDegree_monicJacobi h]

/-- Inverse rescaling bridge when `Ring.choose (α + β + 2n) n ≠ 0`:
`P_n^{(α,β)} = (Ring.choose (α + β + 2n) n / 2^n) \widehat{P}_n^{(α,β)}`. -/
theorem jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi {K : Type*} [Field K] [CharZero K]
    {α β : K} {n : ℕ} (h : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    jacobiPoly K α β n =
      C (Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n) * monicJacobi K α β n := by
  have h2 : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [monicJacobi_def, ← mul_assoc, ← map_mul]
  have hc : Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n *
      ((2 : K) ^ n * (Ring.choose (α + β + 2 * (n : K)) n)⁻¹) = 1 := by
    field_simp [h, h2]
  rw [hc, map_one, one_mul]

/-- Along the Jacobi degree-reduction locus `Ring.choose (α + β + 2n) n = 0`, `monicJacobi K α β n`
vanishes under totalized field inversion `0⁻¹ = 0`. -/
theorem monicJacobi_eq_zero_of_choose_eq_zero {K : Type*} [Field K] [CharZero K]
    {α β : K} {n : ℕ} (h : Ring.choose (α + β + 2 * (n : K)) n = 0) :
    monicJacobi K α β n = 0 := by
  rw [monicJacobi_def, h, inv_zero, mul_zero, map_zero, zero_mul]

/-- Functoriality of `monicJacobi` under ring homomorphisms between characteristic-zero fields. -/
@[simp]
theorem map_monicJacobi {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α β : K) (n : ℕ) :
    (monicJacobi K α β n).map f = monicJacobi L (f α) (f β) n := by
  have hf : f ((2 : K) ^ n * (Ring.choose (α + β + 2 * (n : K)) n)⁻¹) =
      (2 : L) ^ n * (Ring.choose (f α + f β + 2 * (n : L)) n)⁻¹ := by
    rw [map_mul, map_pow, map_ofNat, map_inv₀, Ring.map_choose, map_add, map_add, map_mul,
      map_ofNat, map_natCast]
  rw [monicJacobi_def, monicJacobi_def, Polynomial.map_mul, Polynomial.map_C, hf, map_jacobiPoly]

/-- Over `ℝ`, avoiding non-positive integer poles `n + α + β + 1 ≠ -k` implies
`Ring.choose (α + β + 2n) n ≠ 0`. -/
theorem ringChoose_jacobi_ne_zero_of_add_ne_neg_nat {α β : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, (n : ℝ) + α + β + 1 ≠ -(k : ℝ)) :
    Ring.choose (α + β + 2 * (n : ℝ)) n ≠ 0 := by
  rw [ringChoose_jacobi_ne_zero_iff]
  intro k _ h0
  exact h k (by linarith)

/-- Real Gamma conversion between classical and monic Jacobi polynomials when
`n + α + β + 1 ∉ {0, -1, -2, …}`:
`P_n^{(α,β)} = (Γ(2n + α + β + 1) / (2^n n! Γ(n + α + β + 1))) \widehat{P}_n^{(α,β)}`. -/
theorem jacobiPoly_eq_gamma_mul_monicJacobi {α β : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, (n : ℝ) + α + β + 1 ≠ -(k : ℝ)) :
    jacobiPoly ℝ α β n =
      C (Real.Gamma (2 * (n : ℝ) + α + β + 1) /
          (2 ^ n * (n ! : ℝ) * Real.Gamma ((n : ℝ) + α + β + 1))) *
        monicJacobi ℝ α β n := by
  have hch := ringChoose_jacobi_ne_zero_of_add_ne_neg_nat h
  rw [jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi hch]
  congr 2
  have h1 := factorial_mul_choose_eq_ascPochhammer ((n : ℝ) + α + β + 1) n
  have h2 := Real.Gamma_add_nat_div_Gamma_eq ((n : ℝ) + α + β + 1) h (n := n)
  rw [show (n : ℝ) + α + β + 1 + (n : ℝ) - 1 = α + β + 2 * (n : ℝ) by ring] at h1
  rw [← h1, show (n : ℝ) + α + β + 1 + (n : ℝ) = 2 * (n : ℝ) + α + β + 1 by ring] at h2
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hΓ : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 := Real.Gamma_ne_zero h
  field_simp [hfac, h2n, hΓ] at h2 ⊢
  linarith

end MonicJacobiCore

/-! ### Section 2: Monic Hermite and Laguerre Calculus and Recurrences -/

section MonicHermiteLaguerre

variable (K : Type*) [Field K] [CharZero K]

/-- Derivative lowering formula for monic Hermite polynomials:
`(\widehat{H}_n)' = n \widehat{H}_{n-1}` (vanishing at `n = 0`). -/
@[simp]
theorem derivative_monicHermite (n : ℕ) :
    derivative (monicHermite K n) = C (n : K) * monicHermite K (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [monicHermite_def, derivative_C_mul, derivative_map, derivative_physicistsHermite,
      Nat.add_sub_cancel, zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast,
      physicistsHermite_map_eq_two_pow_mul_monicHermite, ← C_eq_intCast]
    have hc : C ((2 : K) ^ (m + 1))⁻¹ * (C ((2 * (m + 1 : ℕ) : ℤ) : K) * C ((2 : K) ^ m)) =
        C ((m + 1 : ℕ) : K) := by
      rw [← map_mul, ← map_mul, pow_succ]; congr 1; push_cast
      field_simp [pow_ne_zero m two_ne_zero]
    rw [← mul_assoc (C ((2 * (m + 1 : ℕ) : ℤ) : K)), ← mul_assoc, hc]

/-- Monic Hermite three-term recurrence:
`\widehat{H}_{n+2} = X \widehat{H}_{n+1} - ((n + 1) / 2) \widehat{H}_n`. -/
theorem monicHermite_add_two (n : ℕ) :
    monicHermite K (n + 2) =
      X * monicHermite K (n + 1) - C (((n : K) + 1) / 2) * monicHermite K n := by
  rw [monicHermite_def K (n + 2), physicistsHermite_add_two, zsmul_eq_mul, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_intCast,
    physicistsHermite_map_eq_two_pow_mul_monicHermite K (n + 1),
    physicistsHermite_map_eq_two_pow_mul_monicHermite K n, ← C_eq_intCast, ← C_ofNat]
  have h2 : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hc1 : C ((2 : K) ^ (n + 2))⁻¹ * C (2 : K) * C ((2 : K) ^ (n + 1)) = 1 := by
    rw [← map_mul, ← map_mul, pow_succ, pow_succ]
    rw [show ((2 : K) ^ n * 2 * 2)⁻¹ * 2 * ((2 : K) ^ n * 2) = 1 by field_simp [h2], map_one]
  have hc2 : C ((2 : K) ^ (n + 2))⁻¹ * C ((2 * ((n : ℤ) + 1) : ℤ) : K) * C ((2 : K) ^ n) =
      C (((n : K) + 1) / 2) := by
    rw [← map_mul, ← map_mul, pow_succ, pow_succ]; congr 1; push_cast; field_simp [h2]
  linear_combination X * monicHermite K (n + 1) * hc1 - monicHermite K n * hc2

/-- Index-shifted monic Hermite three-term recurrence valid for all `n : ℕ` (with `0 / 2 = 0` at
`n = 0`): `\widehat{H}_{n+1} = X \widehat{H}_n - (n / 2) \widehat{H}_{n-1}`. -/
theorem monicHermite_succ (n : ℕ) :
    monicHermite K (n + 1) =
      X * monicHermite K n - C ((n : K) / 2) * monicHermite K (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using monicHermite_add_two K m

/-- Raising operator identity for monic Hermite polynomials:
`(\partial_X - 2X) \widehat{H}_n = -2 \widehat{H}_{n+1}`. -/
theorem derivative_sub_two_X_mul_monicHermite (n : ℕ) :
    derivative (monicHermite K n) - 2 * X * monicHermite K n = -2 * monicHermite K (n + 1) := by
  rw [derivative_monicHermite, monicHermite_succ]
  have hc : (2 : K[X]) * C ((n : K) / 2) = C (n : K) := by
    rw [← C_ofNat, ← map_mul, mul_div_cancel₀ _ two_ne_zero]
  linear_combination monicHermite K (n - 1) * hc.symm

end MonicHermiteLaguerre

section MonicHermiteParity

variable (K : Type*) [Field K]

/-- Reflection parity of monic Hermite polynomials:
`\widehat{H}_n(-X) = (-1)^n \widehat{H}_n(X)`. -/
theorem monicHermite_comp_neg_X (n : ℕ) :
    (monicHermite K n).comp (-X) = (-1) ^ n * monicHermite K n := by
  have hm := congrArg (Polynomial.map (Int.castRingHom K)) (physicistsHermite_comp_neg_X n)
  rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one] at hm
  rw [monicHermite_def, mul_comp, C_comp, hm]; ring

/-- Pointwise parity of monic Hermite polynomials:
`\widehat{H}_n(-x) = (-1)^n \widehat{H}_n(x)`. -/
@[simp]
theorem eval_neg_monicHermite (n : ℕ) (x : K) :
    (monicHermite K n).eval (-x) = (-1 : K) ^ n * (monicHermite K n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (monicHermite_comp_neg_X K n)

end MonicHermiteParity

section MonicLaguerreCalculus

variable (K : Type*) [Field K] [CharZero K]

/-- Derivative parameter-shift identity for monic Laguerre polynomials:
`(\widehat{L}_n^{(α)})' = n \widehat{L}_{n-1}^{(α+1)}` (vanishing at `n = 0`). -/
@[simp]
theorem derivative_monicLaguerre (α : K) (n : ℕ) :
    derivative (monicLaguerre K α n) = C (n : K) * monicLaguerre K (α + 1) (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [monicLaguerre_def, monicLaguerre_def, Nat.add_sub_cancel, derivative_C_mul,
      derivative_genLaguerre_succ, mul_neg, ← neg_mul, ← mul_assoc, ← map_neg, ← map_mul]
    congr 2; rw [pow_succ, Nat.factorial_succ]; push_cast; ring

/-- Parameter-lowering decomposition for monic Laguerre polynomials:
`\widehat{L}_n^{(α-1)} = \widehat{L}_n^{(α)} + n \widehat{L}_{n-1}^{(α)}`. -/
theorem monicLaguerre_sub_one_eq_add (α : K) (n : ℕ) :
    monicLaguerre K (α - 1) n =
      monicLaguerre K α n + C (n : K) * monicLaguerre K α (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have h := genLaguerre_succ_eq_sub K (α - 1) m; rw [sub_add_cancel] at h
    rw [monicLaguerre_def, monicLaguerre_def, monicLaguerre_def, Nat.add_sub_cancel, h, mul_sub,
      ← mul_assoc, ← map_mul, show (-1 : K) ^ (m + 1) * ((m + 1)! : K) =
        -(((m + 1 : ℕ) : K) * ((-1 : K) ^ m * (m ! : K))) by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring, map_neg]
    ring

/-- Differential raising operator for monic Laguerre polynomials:
`(X \partial_X + α - X) \widehat{L}_n^{(α)} = -\widehat{L}_{n+1}^{(α-1)}`. -/
theorem X_mul_derivative_add_sub_mul_monicLaguerre (α : K) (n : ℕ) :
    X * derivative (monicLaguerre K α n) + (C α - X) * monicLaguerre K α n =
      -monicLaguerre K (α - 1) (n + 1) := by
  have h := congrArg (C ((-1 : K) ^ n * (n ! : K)) * ·)
    (X_mul_derivative_genLaguerre_add_mul K (α - 1) n)
  rw [sub_add_cancel] at h
  have hc : C ((-1 : K) ^ n * (n ! : K)) * C ((n : K) + 1) =
      -C ((-1 : K) ^ (n + 1) * ((n + 1)! : K)) := by
    rw [← map_mul, ← map_neg, pow_succ, Nat.factorial_succ]; congr 1; push_cast; ring
  rw [monicLaguerre_def, monicLaguerre_def, derivative_C_mul]
  linear_combination h + genLaguerre K (α - 1) (n + 1) * hc

/-- Contiguous multiplication by `X` raising `α` to `α + 1` on monic Laguerre polynomials:
`X \widehat{L}_n^{(α+1)} = (n + α + 1) \widehat{L}_n^{(α)} + \widehat{L}_{n+1}^{(α)}`. -/
theorem X_mul_monicLaguerre_add_one (α : K) (n : ℕ) :
    X * monicLaguerre K (α + 1) n =
      C ((n : K) + α + 1) * monicLaguerre K α n + monicLaguerre K α (n + 1) := by
  have h := X_mul_derivative_genLaguerre_succ K α n
  rw [derivative_genLaguerre_succ, mul_neg] at h
  have hm := congrArg (-C ((-1 : K) ^ n * (n ! : K)) * ·) h
  have hc : C ((-1 : K) ^ n * (n ! : K)) * C ((n : K) + 1) =
      -C ((-1 : K) ^ (n + 1) * ((n + 1)! : K)) := by
    rw [← map_mul, ← map_neg, pow_succ, Nat.factorial_succ]; congr 1; push_cast; ring
  rw [monicLaguerre_def, monicLaguerre_def, monicLaguerre_def]
  linear_combination hm - genLaguerre K α (n + 1) * hc

/-- Explicit step-two recurrence for monic Laguerre polynomials:
`\widehat{L}_{n+2}^{(α)} = (X - (2n + α + 3)) \widehat{L}_{n+1}^{(α)}
  - (n + 1)(n + 1 + α) \widehat{L}_n^{(α)}`. -/
theorem monicLaguerre_add_two (α : K) (n : ℕ) :
    monicLaguerre K α (n + 2) =
      (X - C (2 * (n : K) + α + 3)) * monicLaguerre K α (n + 1) -
        C (((n : K) + 1) * ((n : K) + 1 + α)) * monicLaguerre K α n := by
  have h := congrArg (C ((-1 : K) ^ (n + 2) * ((n + 1)! : K)) * ·) (genLaguerre_mul_add_two K α n)
  have hc2 : C ((-1 : K) ^ (n + 2) * ((n + 1)! : K)) * C ((n : K) + 2) =
      C ((-1 : K) ^ (n + 2) * ((n + 2)! : K)) := by
    rw [← map_mul, Nat.factorial_succ (n + 1)]; congr 1; push_cast; ring
  have hc1 : C ((-1 : K) ^ (n + 2) * ((n + 1)! : K)) =
      -C ((-1 : K) ^ (n + 1) * ((n + 1)! : K)) := by
    rw [← map_neg, pow_succ (a := (-1 : K)) (n + 1)]; congr 1; ring
  have hc0 : C ((-1 : K) ^ (n + 2) * ((n + 1)! : K)) * C ((n : K) + α + 1) =
      C (((n : K) + 1) * ((n : K) + 1 + α)) * C ((-1 : K) ^ n * (n ! : K)) := by
    rw [← map_mul, ← map_mul, pow_succ, pow_succ, Nat.factorial_succ]; congr 1; push_cast; ring
  rw [monicLaguerre_def, monicLaguerre_def, monicLaguerre_def]
  linear_combination h - genLaguerre K α (n + 2) * hc2 +
    (C (2 * (n : K) + α + 3) - X) * genLaguerre K α (n + 1) * hc1 - genLaguerre K α n * hc0

/-- Monic Laguerre three-term relation valid for all `n : ℕ` (with `0 * _ = 0` at `n = 0`):
`\widehat{L}_{n+1}^{(α)} + (2n + α + 1 - X) \widehat{L}_n^{(α)}
  + n(n + α) \widehat{L}_{n-1}^{(α)} = 0`. -/
theorem monicLaguerre_three_term (α : K) (n : ℕ) :
    monicLaguerre K α (n + 1) + (C (2 * (n : K) + α + 1) - X) * monicLaguerre K α n +
      C ((n : K) * ((n : K) + α)) * monicLaguerre K α (n - 1) = 0 := by
  cases n with
  | zero => simp [monicLaguerre_one]
  | succ m =>
    rw [Nat.add_sub_cancel, monicLaguerre_add_two,
      show C (2 * ((m + 1 : ℕ) : K) + α + 1) = C (2 * (m : K) + α + 3) by congr 1; push_cast; ring,
      show C (((m + 1 : ℕ) : K) * (((m + 1 : ℕ) : K) + α)) =
        C (((m : K) + 1) * ((m : K) + 1 + α)) by congr 1; push_cast; ring]; ring

/-- Mixed parameter-shift identity for monic Laguerre polynomials:
`m X \widehat{L}_{m-1}^{(-α+1)} - α \widehat{L}_m^{(-α)} = (m - α) \widehat{L}_m^{(-α-1)}`. -/
theorem mul_X_monicLaguerre_sub_mul_eq (α : K) (m : ℕ) :
    C (m : K) * X * monicLaguerre K (-α + 1) (m - 1) - C α * monicLaguerre K (-α) m =
      C ((m : K) - α) * monicLaguerre K (-α - 1) m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, mul_assoc, X_mul_monicLaguerre_add_one K (-α) k,
      show -α - 1 = (-α) - 1 by ring, monicLaguerre_sub_one_eq_add K (-α) (k + 1),
      Nat.add_sub_cancel, show C ((k : K) + -α + 1) = C (((k + 1 : ℕ) : K) - α) by
        congr 1; push_cast; ring]
    simp only [map_sub, map_add, Nat.cast_add, Nat.cast_one]; ring

end MonicLaguerreCalculus

/-! ### Section 3: Quadratic Transformations between Monic Hermite and Laguerre Polynomials -/

section QuadraticTransformations

variable (K : Type*) [Field K] [CharZero K]

private lemma monicHermite_quadratic_pair (n : ℕ) :
    monicHermite K (2 * n) = (monicLaguerre K (-(1 / 2 : K)) n).comp (X ^ 2) ∧
      monicHermite K (2 * n + 1) = X * (monicLaguerre K (1 / 2 : K) n).comp (X ^ 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ihe, iho⟩
    have heven : monicHermite K (2 * (m + 1)) =
        (monicLaguerre K (-(1 / 2 : K)) (m + 1)).comp (X ^ 2) := by
      have hstep := congrArg (·.comp (X ^ 2)) (X_mul_monicLaguerre_add_one K (-(1 / 2 : K)) m)
      simp only [show -(1 / 2 : K) + 1 = (1 / 2 : K) by ring, mul_comp, add_comp, X_comp,
        C_comp] at hstep
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, monicHermite_add_two, iho, ihe,
        show C ((((2 * m : ℕ) : K) + 1) / 2) = C ((m : K) + -(1 / 2 : K) + 1) by
          congr 1; push_cast; ring]
      linear_combination hstep
    have hodd : monicHermite K (2 * (m + 1) + 1) =
        X * (monicLaguerre K (1 / 2 : K) (m + 1)).comp (X ^ 2) := by
      have hsub := congrArg (·.comp (X ^ 2)) (monicLaguerre_sub_one_eq_add K (1 / 2 : K) (m + 1))
      simp only [show (1 / 2 : K) - 1 = -(1 / 2 : K) by ring, Nat.add_sub_cancel, add_comp,
        mul_comp, C_comp] at hsub
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, monicHermite_add_two,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, heven, iho,
        show C ((((2 * m + 1 : ℕ) : K) + 1) / 2) = C ((m + 1 : ℕ) : K) by
          congr 1; push_cast; ring]
      linear_combination X * hsub
    exact ⟨heven, hodd⟩

/-- Even-degree quadratic transformation expressing `\widehat{H}_{2n}(X)` as
`\widehat{L}_n^{(-1/2)}(X^2)`. -/
theorem monicHermite_two_mul_eq_monicLaguerre_comp_sq (n : ℕ) :
    monicHermite K (2 * n) = (monicLaguerre K (-(1 / 2 : K)) n).comp (X ^ 2) :=
  (monicHermite_quadratic_pair K n).1

/-- Odd-degree quadratic transformation expressing `\widehat{H}_{2n+1}(X)` as
`X \widehat{L}_n^{(1/2)}(X^2)`. -/
theorem monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq (n : ℕ) :
    monicHermite K (2 * n + 1) = X * (monicLaguerre K (1 / 2 : K) n).comp (X ^ 2) :=
  (monicHermite_quadratic_pair K n).2
end QuadraticTransformations

/-! ### Section 4: Monic Jacobi Identities and Pole Sharpness -/
section MonicJacobiIdentities

/-- Unconditional reflection symmetry of monic Jacobi polynomials:
`\widehat{P}_n^{(α,β)}(-X) = (-1)^n \widehat{P}_n^{(β,α)}(X)`. -/
theorem monicJacobi_comp_neg_X (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (monicJacobi K α β n).comp (-X) = (-1) ^ n * monicJacobi K β α n := by
  rw [monicJacobi_def, monicJacobi_def, mul_comp, C_comp, jacobiPoly_comp_neg_X,
    show α + β = β + α by ring, map_pow, map_neg, map_one]
  ring

/-- Pointwise unconditional reflection symmetry of monic Jacobi polynomials:
`\widehat{P}_n^{(α,β)}(-x) = (-1)^n \widehat{P}_n^{(β,α)}(x)`. -/
@[simp]
theorem eval_neg_monicJacobi (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) (x : K) :
    (monicJacobi K α β n).eval (-x) = (-1 : K) ^ n * (monicJacobi K β α n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (monicJacobi_comp_neg_X K α β n)

/-- Derivative parameter-shift identity for monic Jacobi polynomials when
`Ring.choose (α + β + 2n) n ≠ 0`:
`(\widehat{P}_n^{(α,β)})' = n \widehat{P}_{n-1}^{(α+1,β+1)}`. -/
theorem derivative_monicJacobi {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    derivative (monicJacobi K α β n) = C (n : K) * monicJacobi K (α + 1) (β + 1) (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    set s := α + β + 2 * ((m + 1 : ℕ) : K)
    have hs_eq : α + 1 + (β + 1) + 2 * (m : K) = s := by dsimp [s]; push_cast; ring
    have hch := succ_mul_choose_eq_sub s m
    have hsm : s - (m : K) = (m : K) + α + β + 2 := by dsimp [s]; push_cast; ring
    rw [hsm] at hch
    have hm1 : ((m : K) + 1) * Ring.choose s (m + 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) h
    have hch_m : Ring.choose s m ≠ 0 := right_ne_zero_of_mul (hch ▸ hm1)
    have hs_eq2 : α + β + 2 * ((m + 1 : ℕ) : K) = s := rfl
    rw [monicJacobi_def, monicJacobi_def, Nat.add_sub_cancel, hs_eq, hs_eq2, derivative_C_mul,
      derivative_jacobiPoly_succ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    push_cast
    field_simp [h, hch_m]
    rw [pow_succ]
    linear_combination (2 : K) ^ m * 2 * hch.symm

/-- Sharpness of `Ring.choose (α + β + 2n) n ≠ 0` in `derivative_monicJacobi` at
`n = 1, α = -1, β = -1`, where `\binom{0}{1} = 0` and `0 ≠ 1`. -/
theorem derivative_monicJacobi_pole_sharpness (K : Type*) [Field K] [CharZero K] :
    Ring.choose ((-1 : K) + (-1) + 2 * (1 : ℕ)) 1 = 0 ∧
      derivative (monicJacobi K (-1) (-1) 1) ≠
        C ((1 : ℕ) : K) * monicJacobi K (-1 + 1) (-1 + 1) (1 - 1) := by
  have hz : Ring.choose ((-1 : K) + (-1) + 2 * (1 : ℕ)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  refine ⟨hz, ?_⟩
  rw [monicJacobi_eq_zero_of_choose_eq_zero hz, derivative_zero, Nat.sub_self, monicJacobi_zero]
  simp

private lemma one_sub_X_sq_mul_derivative_jacobiPoly {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    (1 - X ^ 2) * (jacobiPoly K α β n).derivative +
      (C (β - α) - C (α + β) * X) * jacobiPoly K α β n =
      -C (2 * ((n : K) + 1)) * jacobiPoly K (α - 1) (β - 1) (n + 1) := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have h2i : (C (2 : K) * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h4i : (C (4 : K) * C (2 : K)⁻¹ * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, ← map_mul, show (4 : K) * 2⁻¹ * 2⁻¹ = 1 by norm_num, map_one]
  have h1X2 : (1 - X ^ 2 : K[X]) = -C 4 * A * B := by
    have hAB : C 4 * A * B = (C 4 * C (2 : K)⁻¹ * C (2 : K)⁻¹) * (X ^ 2 - 1) := by
      simp only [A, B]; ring
    rw [h4i, one_mul] at hAB
    rw [← neg_sub, ← hAB]; ring
  have hlin : C (β - α) - C (α + β) * X = -C (2 * β) * A - C (2 * α) * B := by
    have hA2 : C 2 * A = X - 1 := by
      rw [show C (2 : K) * A = (C 2 * C (2 : K)⁻¹) * (X - 1) by simp only [A]; ring, h2i, one_mul]
    have hB2 : C 2 * B = X + 1 := by
      rw [show C (2 : K) * B = (C 2 * C (2 : K)⁻¹) * (X + 1) by simp only [B]; ring, h2i, one_mul]
    calc C (β - α) - C (α + β) * X
        = -C β * (X - 1) - C α * (X + 1) := by simp only [map_sub, map_add]; ring
      _ = -C β * (C 2 * A) - C α * (C 2 * B) := by rw [← hA2, ← hB2]
      _ = -C (2 * β) * A - C (2 * α) * B := by simp only [map_mul, C_ofNat]; ring
  have hAd : ∀ m : ℕ, A * (A ^ m).derivative = C ((m : K) * 2⁻¹) * A ^ m := fun m ↦ by
    cases m with
    | zero => simp
    | succ r =>
      rw [derivative_pow, show A.derivative = C (2 : K)⁻¹ by simp [A], Nat.add_sub_cancel, pow_succ]
      simp only [map_mul, C_eq_natCast]; ring
  have hBd : ∀ m : ℕ, B * (B ^ m).derivative = C ((m : K) * 2⁻¹) * B ^ m := fun m ↦ by
    cases m with
    | zero => simp
    | succ r =>
      rw [derivative_pow, show B.derivative = C (2 : K)⁻¹ by simp [B], Nat.add_sub_cancel, pow_succ]
      simp only [map_mul, C_eq_natCast]; ring
  have hmon : ∀ k ≤ n, (1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative +
        (C (β - α) - C (α + β) * X) * (A ^ (n - k) * B ^ k) =
      -C (2 * ((n - k : K) + α)) * (A ^ (n - k) * B ^ (k + 1)) -
        C (2 * ((k : K) + β)) * (A ^ (n - k + 1) * B ^ k) := fun k hk ↦ by
    rw [h1X2, hlin, derivative_mul]
    have h1 : -C 4 * A * B * ((A ^ (n - k)).derivative * B ^ k) =
        -C (2 * ((n - k : ℕ) : K)) * (A ^ (n - k) * B ^ (k + 1)) := by
      calc -C 4 * A * B * ((A ^ (n - k)).derivative * B ^ k)
          = -C 4 * (A * (A ^ (n - k)).derivative) * (B * B ^ k) := by ring
        _ = -(C 4 * C (((n - k : ℕ) : K) * 2⁻¹)) * (A ^ (n - k) * B ^ (k + 1)) := by
            rw [hAd, pow_succ']; ring
        _ = _ := by rw [← map_mul, show (4 : K) * (((n - k : ℕ) : K) * 2⁻¹) = 2 * ((n - k : ℕ) : K)
            by ring]
    have h2 : -C 4 * A * B * (A ^ (n - k) * (B ^ k).derivative) =
        -C (2 * (k : K)) * (A ^ (n - k + 1) * B ^ k) := by
      calc -C 4 * A * B * (A ^ (n - k) * (B ^ k).derivative)
          = -C 4 * (A * A ^ (n - k)) * (B * (B ^ k).derivative) := by ring
        _ = -(C 4 * C ((k : K) * 2⁻¹)) * (A ^ (n - k + 1) * B ^ k) := by rw [pow_succ', hBd]; ring
        _ = _ := by rw [← map_mul, show (4 : K) * ((k : K) * 2⁻¹) = 2 * (k : K) by ring]
    rw [mul_add, h1, h2, Nat.cast_sub hk]
    simp only [pow_succ', map_mul, map_add, map_sub]; ring
  have hP : jacobiPoly K α β n = ∑ k ∈ range (n + 1),
      C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * (A ^ (n - k) * B ^ k) := by
    rw [jacobiPoly_def]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hP, derivative_sum, mul_sum, mul_sum, ← sum_add_distrib]
  have hlhs : ∑ k ∈ range (n + 1),
      ((1 - X ^ 2) * (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          (A ^ (n - k) * B ^ k)).derivative +
        (C (β - α) - C (α + β) * X) *
          (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * (A ^ (n - k) * B ^ k))) =
      (∑ k ∈ range (n + 1), -C (2 * ((n - k : K) + α) * Ring.choose (α + n) k *
          Ring.choose (β + n) (n - k)) * (A ^ (n - k) * B ^ (k + 1))) +
      (∑ k ∈ range (n + 1), -C (2 * ((k : K) + β) * Ring.choose (α + n) k *
          Ring.choose (β + n) (n - k)) * (A ^ (n - k + 1) * B ^ k)) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_
    have hm := congrArg (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * ·)
      (hmon k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    rw [derivative_C_mul]; simp only [map_mul] at hm ⊢; linear_combination hm
  have hs1 : ∑ k ∈ range (n + 1), -C (2 * ((n - k : K) + α) * Ring.choose (α + n) k *
        Ring.choose (β + n) (n - k)) * (A ^ (n - k) * B ^ (k + 1)) =
      ∑ j ∈ range (n + 2), -C (2 * (j : K) * Ring.choose (α + n) j *
        Ring.choose (β + n) (n + 1 - j)) * (A ^ (n + 1 - j) * B ^ j) := by
    rw [sum_range_succ' _ (n + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, neg_zero, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    have hch := succ_mul_choose_eq_sub (α + (n : K)) k
    rw [show α + (n : K) - (k : K) = (n - k : K) + α by ring] at hch
    rw [Nat.succ_sub_succ_eq_sub]; congr 2; congr 1; push_cast
    linear_combination -2 * Ring.choose (β + (n : K)) (n - k) * hch
  have hs2 : ∑ k ∈ range (n + 1), -C (2 * ((k : K) + β) * Ring.choose (α + n) k *
        Ring.choose (β + n) (n - k)) * (A ^ (n - k + 1) * B ^ k) =
      ∑ j ∈ range (n + 2), -C (2 * ((n + 1 - j : ℕ) : K) * Ring.choose (α + n) j *
        Ring.choose (β + n) (n + 1 - j)) * (A ^ (n + 1 - j) * B ^ j) := by
    rw [sum_range_succ _ (n + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, map_zero, neg_zero, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch := succ_mul_choose_eq_sub (β + (n : K)) (n - k)
    rw [Nat.cast_sub hkn, show β + (n : K) - ((n : K) - (k : K)) = (k : K) + β by ring,
      show n - k + 1 = n + 1 - k by omega] at hch
    rw [show n - k + 1 = n + 1 - k by omega]; congr 2; congr 1
    rw [Nat.cast_sub (by omega : k ≤ n + 1)]; push_cast
    linear_combination -2 * Ring.choose (α + (n : K)) k * hch
  rw [hlhs, hs1, hs2, ← sum_add_distrib, jacobiPoly_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have ha : α - 1 + ((n + 1 : ℕ) : K) = α + (n : K) := by push_cast; ring
  have hb : β - 1 + ((n + 1 : ℕ) : K) = β + (n : K) := by push_cast; ring
  rw [ha, hb]
  have hc : -C (2 * (j : K) * Ring.choose (α + (n : K)) j * Ring.choose (β + (n : K)) (n + 1 - j)) *
        (A ^ (n + 1 - j) * B ^ j) +
      -C (2 * ((n + 1 - j : ℕ) : K) * Ring.choose (α + (n : K)) j *
          Ring.choose (β + (n : K)) (n + 1 - j)) * (A ^ (n + 1 - j) * B ^ j) =
    -C (2 * ((n : K) + 1)) * (C (Ring.choose (α + (n : K)) j *
      Ring.choose (β + (n : K)) (n + 1 - j)) * A ^ (n + 1 - j) * B ^ j) := by
    rw [Nat.cast_sub hjn]; push_cast; simp only [map_mul, map_add, map_sub]; ring
  simpa [A, B, mul_assoc] using hc

/-- Differential parameter-lowering / degree-raising identity for monic Jacobi polynomials when
`Ring.choose (α + β + 2n) (n + 1) ≠ 0`:
`(1 - X^2) (\widehat{P}_n^{(α,β)})' + (β - α - (α + β) X) \widehat{P}_n^{(α,β)}
  = -(n + α + β) \widehat{P}_{n+1}^{(α-1,β-1)}`. -/
theorem one_sub_X_sq_mul_derivative_monicJacobi {K : Type*} [Field K] [CharZero K]
    {α β : K} {n : ℕ} (h : Ring.choose (α + β + 2 * (n : K)) (n + 1) ≠ 0) :
    (1 - X ^ 2) * derivative (monicJacobi K α β n) +
      (C (β - α) - C (α + β) * X) * monicJacobi K α β n =
      -C ((n : K) + α + β) * monicJacobi K (α - 1) (β - 1) (n + 1) := by
  set s := α + β + 2 * (n : K)
  have hs_eq : α - 1 + (β - 1) + 2 * ((n + 1 : ℕ) : K) = s := by dsimp [s]; push_cast; ring
  have hch := succ_mul_choose_eq_sub s n
  rw [show s - (n : K) = (n : K) + α + β by dsimp [s]; ring] at hch
  have hch_n : Ring.choose s n ≠ 0 :=
    right_ne_zero_of_mul (hch ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) h)
  have hmul := congrArg (C ((2 : K) ^ n * (Ring.choose s n)⁻¹) * ·)
    (one_sub_X_sq_mul_derivative_jacobiPoly α β n)
  have hc : C ((2 : K) ^ n * (Ring.choose s n)⁻¹) * C (2 * ((n : K) + 1)) =
      C ((n : K) + α + β) * C ((2 : K) ^ (n + 1) * (Ring.choose s (n + 1))⁻¹) := by
    rw [← map_mul, ← map_mul, pow_succ]; congr 1
    have h1 : Ring.choose s (n + 1) ≠ 0 := h
    have h2 : Ring.choose s n ≠ 0 := hch_n
    field_simp [h1, h2]
    calc ((n : K) + 1) * Ring.choose s (n + 1)
        = ((n : K) + α + β) * Ring.choose s n := hch
      _ = Ring.choose s n * ((n : K) + α + β) := by ring
  have hs_def : α + β + 2 * (n : K) = s := rfl
  rw [monicJacobi_def, monicJacobi_def, hs_eq, hs_def, derivative_C_mul]
  have hmul' : (1 - X ^ 2) * (C ((2 : K) ^ n * (Ring.choose s n)⁻¹) *
        (jacobiPoly K α β n).derivative) +
      (C (β - α) - C (α + β) * X) * (C ((2 : K) ^ n * (Ring.choose s n)⁻¹) *
        jacobiPoly K α β n) =
      -(C ((2 : K) ^ n * (Ring.choose s n)⁻¹) * C (2 * ((n : K) + 1))) *
        jacobiPoly K (α - 1) (β - 1) (n + 1) := by linear_combination hmul
  rw [hmul', hc]; ring

/-- Sharpness of `Ring.choose (α + β + 2n) (n + 1) ≠ 0` in
`one_sub_X_sq_mul_derivative_monicJacobi` at `n = 0, α = 1, β = -1`, where `\binom{0}{1} = 0` and
the left-hand side is `-2` while the right-hand side vanishes. -/
theorem one_sub_X_sq_mul_derivative_monicJacobi_pole_sharpness (K : Type*) [Field K]
    [CharZero K] :
    Ring.choose ((1 : K) + (-1) + 2 * (0 : ℕ)) (0 + 1) = 0 ∧
      (1 - X ^ 2) * derivative (monicJacobi K 1 (-1) 0) +
        (C ((-1 : K) - 1) - C ((1 : K) + (-1)) * X) * monicJacobi K 1 (-1) 0 ≠
        -C ((0 : ℕ) + (1 : K) + (-1)) * monicJacobi K (1 - 1) (-1 - 1) (0 + 1) := by
  refine ⟨by rw [zero_add, Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [monicJacobi_zero, derivative_one, mul_zero, zero_add, mul_one]
  intro heq; have hev := congrArg (eval (0 : K)) heq
  simp only [Nat.cast_zero, zero_add, add_neg_cancel, map_zero, neg_zero, zero_mul, eval_sub,
    eval_C, eval_zero] at hev; norm_num at hev

/-- First contiguous relation for monic Jacobi polynomials:
`(2n + α + β + 1)(2n + α + β + 2)[(1 - X)\widehat{P}_n^{(α+1,β)} + \widehat{P}_{n+1}^{(α,β)}]
  = 2(n + α + 1)(n + α + β + 1)\widehat{P}_n^{(α,β)}`. -/
theorem monicJacobi_contiguous_one_sub_X {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h0 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0)
    (h1 : Ring.choose (α + β + 2 * (n : K) + 2) (n + 1) ≠ 0) :
    C ((2 * (n : K) + α + β + 1) * (2 * (n : K) + α + β + 2)) *
        ((1 - X) * monicJacobi K (α + 1) β n + monicJacobi K α β (n + 1)) =
      C (2 * ((n : K) + α + 1) * ((n : K) + α + β + 1)) * monicJacobi K α β n := by
  have href := congrArg (C (2 * (-1 : K) ^ n) * ·.comp (-X))
    (one_add_X_mul_jacobiPoly_cleared K β α n)
  simp only [mul_comp, add_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at href
  have h2i : C (2 * (-1 : K) ^ n) * C (2 : K)⁻¹ * C ((-1 : K) ^ n) = 1 := by
    rw [← map_mul, ← map_mul, show 2 * (-1 : K) ^ n * 2⁻¹ * (-1 : K) ^ n =
      (-1 : K) ^ n * (-1 : K) ^ n by ring, neg_one_pow_mul_self, map_one]
  have hclass : C (2 * (n : K) + α + β + 2) * (1 - X) * jacobiPoly K (α + 1) β n +
      C (2 * ((n : K) + 1)) * jacobiPoly K α β (n + 1) =
      C (2 * ((n : K) + α + 1)) * jacobiPoly K α β n := by
    rw [show 2 * (n : K) + β + α + 2 = 2 * (n : K) + α + β + 2 by ring] at href
    have hsq := neg_one_pow_mul_self K n
    have hc2 : C (2 * ((n : K) + 1)) =
        -(C (2 * (-1 : K) ^ n) * C ((n : K) + 1) * C ((-1 : K) ^ (n + 1))) := by
      rw [← map_mul, ← map_mul, ← map_neg]; congr 1; rw [pow_succ]
      linear_combination (2 * ((n : K) + 1)) * hsq.symm
    have hc3 : C (2 * ((n : K) + α + 1)) =
        C (2 * (-1 : K) ^ n) * C ((n : K) + α + 1) * C ((-1 : K) ^ n) := by
      rw [← map_mul, ← map_mul]; congr 1; linear_combination (2 * ((n : K) + α + 1)) * hsq.symm
    rw [hc2, hc3]
    linear_combination href -
      C (2 * (n : K) + α + β + 2) * (-X + 1) * jacobiPoly K (α + 1) β n * h2i
  set s := α + β + 2 * (n : K)
  have hb1 := succ_mul_choose (s + 2) n
  rw [show s + 2 - 1 = s + 1 by ring] at hb1
  have hch_s1 : Ring.choose (s + 1) n ≠ 0 :=
    right_ne_zero_of_mul (hb1 ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) h1)
  have hb0 := sub_mul_choose_eq_mul_choose_sub (s + 1) n
  rw [add_sub_cancel_right, show s + 1 - (n : K) = (n : K) + α + β + 1 by dsimp [s]; ring] at hb0
  have ha1 : α + 1 + β + 2 * (n : K) = s + 1 := by dsimp [s]; ring
  have ha2 : α + β + 2 * ((n + 1 : ℕ) : K) = s + 2 := by dsimp [s]; push_cast; ring
  have hs0 : α + β + 2 * (n : K) = s := rfl
  rw [jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha1 ▸ hch_s1),
    jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha2 ▸ h1),
    jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi h0, ha1, ha2, hs0] at hclass
  have hmul := congrArg (C ((2 : K) ^ n * ((n : K) + α + β + 1) * (Ring.choose s n)⁻¹) * ·) hclass
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hcA : C ((2 : K) ^ n * ((n : K) + α + β + 1) * (Ring.choose s n)⁻¹) *
      C (2 * (n : K) + α + β + 2) * C (Ring.choose (s + 1) n / (2 : K) ^ n) =
      C ((2 * (n : K) + α + β + 1) * (2 * (n : K) + α + β + 2)) := by
    rw [← map_mul, ← map_mul]; congr 1
    have h0' : Ring.choose s n ≠ 0 := h0
    rw [show 2 * (n : K) + α + β = s by dsimp [s]; ring]
    field_simp [h0', h2n]
    linear_combination (s + 2) * hb0
  have hcB : C ((2 : K) ^ n * ((n : K) + α + β + 1) * (Ring.choose s n)⁻¹) *
      C (2 * ((n : K) + 1)) * C (Ring.choose (s + 2) (n + 1) / (2 : K) ^ (n + 1)) =
      C ((2 * (n : K) + α + β + 1) * (2 * (n : K) + α + β + 2)) := by
    rw [← map_mul, ← map_mul, pow_succ]; congr 1
    have h0' : Ring.choose s n ≠ 0 := h0
    rw [show 2 * (n : K) + α + β = s by dsimp [s]; ring]
    field_simp [h0', h2n]
    linear_combination ((n : K) + α + β + 1) * hb1 + (s + 2) * hb0
  have hcC : C ((2 : K) ^ n * ((n : K) + α + β + 1) * (Ring.choose s n)⁻¹) *
      C (2 * ((n : K) + α + 1)) * C (Ring.choose s n / (2 : K) ^ n) =
      C (2 * ((n : K) + α + 1) * ((n : K) + α + β + 1)) := by
    rw [← map_mul, ← map_mul]; congr 1; field_simp [h0, h2n]
  linear_combination hmul - (1 - X) * monicJacobi K (α + 1) β n * hcA -
    monicJacobi K α β (n + 1) * hcB + monicJacobi K α β n * hcC

/-- Sharpness of `Ring.choose (α + β + 2n + 2) (n + 1) ≠ 0` in
`monicJacobi_contiguous_one_sub_X` at `(n, α, β) = (0, 0, -2)`, where `\binom{-2}{0} = 1 ≠ 0`,
`\binom{0}{1} = 0`, and `0 ≠ -2`. -/
theorem monicJacobi_contiguous_one_sub_X_pole_sharpness (K : Type*) [Field K] [CharZero K] :
    Ring.choose ((0 : K) + (-2) + 2 * (0 : ℕ)) 0 ≠ 0 ∧
      Ring.choose ((0 : K) + (-2) + 2 * (0 : ℕ) + 2) (0 + 1) = 0 ∧
      C ((2 * ((0 : ℕ) : K) + 0 + (-2) + 1) * (2 * ((0 : ℕ) : K) + 0 + (-2) + 2)) *
          ((1 - X) * monicJacobi K (0 + 1) (-2) 0 + monicJacobi K 0 (-2) (0 + 1)) ≠
        C (2 * (((0 : ℕ) : K) + 0 + 1) * (((0 : ℕ) : K) + 0 + (-2) + 1)) *
          monicJacobi K 0 (-2) 0 := by
  refine ⟨by simp, by rw [zero_add, Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [monicJacobi_zero]; intro heq; have hev := congrArg (eval (0 : K)) heq
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, eval_mul, eval_C] at hev; norm_num at hev

/-- Second contiguous relation for monic Jacobi polynomials:
`(2n + α + β - 1)(2n + α + β)(\widehat{P}_n^{(α,β)} - \widehat{P}_n^{(α-1,β)})
  = 2n(n + β)\widehat{P}_{n-1}^{(α,β)}`. -/
theorem monicJacobi_contiguous_alpha_sub {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (h0 : Ring.choose (α + β + 2 * (n : K)) n ≠ 0)
    (h1 : Ring.choose (α + β + 2 * (n : K) - 1) n ≠ 0) :
    C ((2 * (n : K) + α + β - 1) * (2 * (n : K) + α + β)) *
        (monicJacobi K α β n - monicJacobi K (α - 1) β n) =
      C (2 * (n : K) * ((n : K) + β)) * monicJacobi K α β (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    set s := α + β + 2 * ((m + 1 : ℕ) : K)
    have hb1 := succ_mul_choose (s - 1) m
    rw [show s - 1 - 1 = s - 2 by ring] at hb1
    have hch_m : Ring.choose (s - 2) m ≠ 0 :=
      right_ne_zero_of_mul (hb1 ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) h1)
    have hb0 := sub_mul_choose_eq_mul_choose_sub s (m + 1)
    rw [show s - ((m + 1 : ℕ) : K) = (m : K) + 1 + α + β by dsimp [s]; push_cast; ring] at hb0
    have hsh := jacobiPoly_param_shift_alpha_cleared K α β m
    have ha1 : α - 1 + β + 2 * ((m + 1 : ℕ) : K) = s - 1 := by dsimp [s]; ring
    have ha2 : α + β + 2 * (m : K) = s - 2 := by dsimp [s]; push_cast; ring
    have hs0 : α + β + 2 * ((m + 1 : ℕ) : K) = s := rfl
    rw [jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha1 ▸ h1),
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi h0,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha2 ▸ hch_m), ha1, ha2, hs0] at hsh
    have hmul := congrArg (C ((2 : K) ^ (m + 1) * (s - 1) * (Ring.choose (s - 1) (m + 1))⁻¹) * ·)
      hsh
    have h2m : (2 : K) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have hs_eq : 2 * ((m : K) + 1) + α + β = s := by dsimp [s]; push_cast; ring
    have hcL : C ((2 : K) ^ (m + 1) * (s - 1) * (Ring.choose (s - 1) (m + 1))⁻¹) *
        C (2 * ((m : K) + 1) + α + β) * C (Ring.choose (s - 1) (m + 1) / (2 : K) ^ (m + 1)) =
        C ((s - 1) * s) := by
      rw [← map_mul, ← map_mul, hs_eq, pow_succ]; congr 1; field_simp [h1, h2m]
    have hcR1 : C ((2 : K) ^ (m + 1) * (s - 1) * (Ring.choose (s - 1) (m + 1))⁻¹) *
        C ((m : K) + 1 + α + β) * C (Ring.choose s (m + 1) / (2 : K) ^ (m + 1)) =
        C ((s - 1) * s) := by
      rw [← map_mul, ← map_mul, pow_succ]; congr 1; field_simp [h1, h2m]
      calc (s - 1) * ((m : K) + 1 + α + β) * Ring.choose s (m + 1)
          = (s - 1) * (((m : K) + 1 + α + β) * Ring.choose s (m + 1)) := by ring
        _ = (s - 1) * (s * Ring.choose (s - 1) (m + 1)) := by rw [hb0]
        _ = s * (s - 1) * Ring.choose (s - 1) (m + 1) := by ring
    have hcR2 : C ((2 : K) ^ (m + 1) * (s - 1) * (Ring.choose (s - 1) (m + 1))⁻¹) *
        C ((m : K) + 1 + β) * C (Ring.choose (s - 2) m / (2 : K) ^ m) =
        C (2 * ((m + 1 : ℕ) : K) * (((m + 1 : ℕ) : K) + β)) := by
      rw [← map_mul, ← map_mul, pow_succ]; congr 1; push_cast
      field_simp [h1, h2m]
      calc (s - 1) * ((m : K) + 1 + β) * Ring.choose (s - 2) m
          = ((m : K) + 1 + β) * ((s - 1) * Ring.choose (s - 2) m) := by ring
        _ = ((m : K) + 1 + β) * (((m : K) + 1) * Ring.choose (s - 1) (m + 1)) := by rw [hb1]
        _ = Ring.choose (s - 1) (m + 1) * ((m : K) + 1) * ((m : K) + 1 + β) := by ring
    rw [Nat.add_sub_cancel, show 2 * ((m + 1 : ℕ) : K) + α + β = s by dsimp [s]; ring]
    linear_combination -hmul + monicJacobi K (α - 1) β (m + 1) * hcL -
      monicJacobi K α β (m + 1) * hcR1 + monicJacobi K α β m * hcR2

/-- Sharpness of `Ring.choose (α + β + 2n - 1) n ≠ 0` in `monicJacobi_contiguous_alpha_sub` at
`(n, α, β) = (1, -1, 0)`, where `\binom{1}{1} = 1 ≠ 0`, `\binom{0}{1} = 0`, and `0 ≠ 2`. -/
theorem monicJacobi_contiguous_alpha_sub_pole_sharpness (K : Type*) [Field K] [CharZero K] :
    Ring.choose ((-1 : K) + 0 + 2 * (1 : ℕ)) 1 ≠ 0 ∧
      Ring.choose ((-1 : K) + 0 + 2 * (1 : ℕ) - 1) 1 = 0 ∧
      C ((2 * ((1 : ℕ) : K) + (-1) + 0 - 1) * (2 * ((1 : ℕ) : K) + (-1) + 0)) *
          (monicJacobi K (-1) 0 1 - monicJacobi K (-1 - 1) 0 1) ≠
        C (2 * ((1 : ℕ) : K) * (((1 : ℕ) : K) + 0)) * monicJacobi K (-1) 0 (1 - 1) := by
  refine ⟨by rw [Ring.choose_one_right]; norm_num,
    by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [Nat.sub_self, monicJacobi_zero]; intro heq
  have hev := congrArg (eval (0 : K)) heq
  simp only [Nat.cast_one, add_zero, eval_mul, eval_C, eval_one] at hev; norm_num at hev

private lemma jacobiPoly_beta_sub_sub_alpha_sub {K : Type*} [Field K] [CharZero K]
    (α β : K) (m : ℕ) :
    jacobiPoly K α (β - 1) (m + 1) - jacobiPoly K (α - 1) β (m + 1) = jacobiPoly K α β m := by
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  set f : ℕ → K[X] := fun j ↦
    C (Ring.choose (α + ((m + 1 : ℕ) : K)) (m + 1 - j) *
      Ring.choose (((m + 1 : ℕ) : K) + α + (β - 1) + j) j) * (C (2 : K)⁻¹ * (X - 1)) ^ j
  set g : ℕ → K[X] := fun j ↦
    C (Ring.choose (α - 1 + ((m + 1 : ℕ) : K)) (m + 1 - j) *
      Ring.choose (((m + 1 : ℕ) : K) + (α - 1) + β + j) j) * (C (2 : K)⁻¹ * (X - 1)) ^ j
  change ∑ j ∈ range (m + 2), f j - ∑ j ∈ range (m + 2), g j = _
  rw [sum_range_succ _ (m + 1), sum_range_succ _ (m + 1)]
  have htop : f (m + 1) - g (m + 1) = 0 := by
    simp only [f, g, Nat.sub_self, Ring.choose_zero_right, one_mul]
    rw [show ((m + 1 : ℕ) : K) + α + (β - 1) + ((m + 1 : ℕ) : K) =
      ((m + 1 : ℕ) : K) + (α - 1) + β + ((m + 1 : ℕ) : K) by ring, sub_self]
  rw [add_sub_add_comm, htop, add_zero, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  dsimp only [f, g]; rw [← sub_mul, ← map_sub]; congr 2
  have hpas := Ring.choose_succ_succ (α + (m : K)) (m - j)
  rw [show m + 1 - j = m - j + 1 by omega,
    show α + ((m + 1 : ℕ) : K) = α + (m : K) + 1 by push_cast; ring,
    show α - 1 + ((m + 1 : ℕ) : K) = α + (m : K) by push_cast; ring,
    show ((m + 1 : ℕ) : K) + α + (β - 1) + (j : K) = (m : K) + α + β + (j : K) by push_cast; ring,
    show ((m + 1 : ℕ) : K) + (α - 1) + β + (j : K) = (m : K) + α + β + (j : K) by push_cast; ring,
    hpas]; ring

/-- Third contiguous relation for monic Jacobi polynomials:
`(2n + α + β - 1)(\widehat{P}_n^{(α,β-1)} - \widehat{P}_n^{(α-1,β)})
  = 2n \widehat{P}_{n-1}^{(α,β)}`. -/
theorem monicJacobi_contiguous_beta_sub_alpha_sub {K : Type*} [Field K] [CharZero K]
    {α β : K} {n : ℕ} (h : Ring.choose (α + β + 2 * (n : K) - 1) n ≠ 0) :
    C (2 * (n : K) + α + β - 1) * (monicJacobi K α (β - 1) n - monicJacobi K (α - 1) β n) =
      C (2 * (n : K)) * monicJacobi K α β (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    set s := α + β + 2 * ((m + 1 : ℕ) : K)
    have hb1 := succ_mul_choose (s - 1) m
    rw [show s - 1 - 1 = s - 2 by ring] at hb1
    have hch_m : Ring.choose (s - 2) m ≠ 0 :=
      right_ne_zero_of_mul (hb1 ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) h)
    have ha1 : α + (β - 1) + 2 * ((m + 1 : ℕ) : K) = s - 1 := by dsimp [s]; ring
    have ha2 : α - 1 + β + 2 * ((m + 1 : ℕ) : K) = s - 1 := by dsimp [s]; ring
    have ha3 : α + β + 2 * (m : K) = s - 2 := by dsimp [s]; push_cast; ring
    rw [Nat.add_sub_cancel, monicJacobi_def K α (β - 1), monicJacobi_def K (α - 1) β, ha1, ha2,
      ← mul_sub, jacobiPoly_beta_sub_sub_alpha_sub,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha3 ▸ hch_m), ha3, ← mul_assoc,
      ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    have h2m : (2 : K) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    rw [show 2 * ((m + 1 : ℕ) : K) + α + β - 1 = s - 1 by dsimp [s]; ring, pow_succ]
    push_cast; field_simp [h, h2m]; linear_combination hb1.symm

/-- Sharpness of `Ring.choose (α + β + 2n - 1) n ≠ 0` in
`monicJacobi_contiguous_beta_sub_alpha_sub` at `(n, α, β) = (1, 0, -1)`, where
`\binom{0}{1} = 0` and `0 ≠ 2`. -/
theorem monicJacobi_contiguous_beta_sub_alpha_sub_pole_sharpness (K : Type*) [Field K]
    [CharZero K] :
    Ring.choose ((0 : K) + (-1) + 2 * (1 : ℕ) - 1) 1 = 0 ∧
      C (2 * ((1 : ℕ) : K) + 0 + (-1) - 1) *
          (monicJacobi K 0 (-1 - 1) 1 - monicJacobi K (0 - 1) (-1) 1) ≠
        C (2 * ((1 : ℕ) : K)) * monicJacobi K 0 (-1) (1 - 1) := by
  refine ⟨by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [Nat.sub_self, monicJacobi_zero]; intro heq
  have hev := congrArg (eval (0 : K)) heq
  simp only [Nat.cast_one, add_zero, eval_mul, eval_C, eval_one] at hev; norm_num at hev

private lemma jacobiPoly_mixed_param_shift_succ {K : Type*} [Field K] [CharZero K]
    (α β : K) (k : ℕ) :
    C (α + 1) * jacobiPoly K (-α - 1) (β - 1) (k + 1) -
      C ((k : K) - α + β) * (C (2 : K)⁻¹ * (X - 1)) * jacobiPoly K (-α) β k =
      C (α - (k : K)) * jacobiPoly K (-α - 2) β (k + 1) := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  change C (α + 1) * ∑ j ∈ range (k + 2),
        C (Ring.choose (-α - 1 + ((k + 1 : ℕ) : K)) (k + 1 - j) *
          Ring.choose (((k + 1 : ℕ) : K) + (-α - 1) + (β - 1) + j) j) * A ^ j -
      C ((k : K) - α + β) * A * ∑ r ∈ range (k + 1),
        C (Ring.choose (-α + (k : K)) (k - r) * Ring.choose ((k : K) + -α + β + r) r) * A ^ r =
    C (α - (k : K)) * ∑ j ∈ range (k + 2),
      C (Ring.choose (-α - 2 + ((k + 1 : ℕ) : K)) (k + 1 - j) *
        Ring.choose (((k + 1 : ℕ) : K) + (-α - 2) + β + j) j) * A ^ j
  have hmid : C ((k : K) - α + β) * A * ∑ r ∈ range (k + 1),
        C (Ring.choose (-α + (k : K)) (k - r) * Ring.choose ((k : K) + -α + β + r) r) * A ^ r =
      ∑ j ∈ range (k + 2),
        C ((j : K) * Ring.choose ((k : K) - α) (k + 1 - j) *
          Ring.choose ((k : K) - α + β - 1 + j) j) * A ^ j := by
    rw [mul_sum, sum_range_succ' _ (k + 1)]
    simp only [Nat.cast_zero, zero_mul, map_zero, add_zero]
    refine sum_congr rfl fun r _ ↦ ?_
    have hch := succ_mul_choose_eq_sub ((k : K) - α + β - 1 + ((r + 1 : ℕ) : K)) r
    rw [show (k : K) - α + β - 1 + ((r + 1 : ℕ) : K) - (r : K) = (k : K) - α + β by
        push_cast; ring,
      show (k : K) - α + β - 1 + ((r + 1 : ℕ) : K) = (k : K) + -α + β + (r : K) by
        push_cast; ring] at hch
    rw [Nat.succ_sub_succ_eq_sub, show -α + (k : K) = (k : K) - α by ring,
      show (k : K) - α + β - 1 + ((r + 1 : ℕ) : K) = (k : K) + -α + β + (r : K) by push_cast; ring]
    have hcoef : C ((k : K) - α + β) * C (Ring.choose ((k : K) - α) (k - r) *
        Ring.choose ((k : K) + -α + β + (r : K)) r) =
        C (((r + 1 : ℕ) : K) * Ring.choose ((k : K) - α) (k - r) *
          Ring.choose ((k : K) + -α + β + (r : K)) (r + 1)) := by
      rw [← map_mul]; congr 1; push_cast
      linear_combination -Ring.choose ((k : K) - α) (k - r) * hch
    calc C ((k : K) - α + β) * A *
            (C (Ring.choose ((k : K) - α) (k - r) * Ring.choose ((k : K) + -α + β + (r : K)) r) *
              A ^ r)
        = (C ((k : K) - α + β) * C (Ring.choose ((k : K) - α) (k - r) *
            Ring.choose ((k : K) + -α + β + (r : K)) r)) * (A * A ^ r) := by ring
      _ = _ := by rw [hcoef, pow_succ']
  rw [hmid, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hch := sub_mul_choose_eq_mul_choose_sub ((k : K) - α) (k + 1 - j)
  rw [Nat.cast_sub hjk,
    show (k : K) - α - (((k + 1 : ℕ) : K) - (j : K)) = -((α + 1) - (j : K)) by push_cast; ring]
    at hch
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sub_mul, ← map_sub]
  congr 2
  rw [show -α - 1 + ((k + 1 : ℕ) : K) = (k : K) - α by push_cast; ring,
    show -α - 2 + ((k + 1 : ℕ) : K) = (k : K) - α - 1 by push_cast; ring,
    show ((k + 1 : ℕ) : K) + (-α - 1) + (β - 1) + (j : K) = (k : K) - α + β - 1 + (j : K) by
      push_cast; ring,
    show ((k + 1 : ℕ) : K) + (-α - 2) + β + (j : K) = (k : K) - α + β - 1 + (j : K) by
      push_cast; ring]
  linear_combination -Ring.choose ((k : K) - α + β - 1 + (j : K)) j * hch

/-- Mixed parameter-shift identity for monic Jacobi polynomials when
`Ring.choose (2m - α + β - 2) m ≠ 0`:
`(α + 1)\widehat{P}_m^{(-α-1,β-1)} + m(1 - X)\widehat{P}_{m-1}^{(-α,β)}
  = (α + 1 - m)\widehat{P}_m^{(-α-2,β)}`. -/
theorem monicJacobi_mixed_param_shift {K : Type*} [Field K] [CharZero K] {α β : K} {m : ℕ}
    (h : Ring.choose (2 * (m : K) - α + β - 2) m ≠ 0) :
    C (α + 1) * monicJacobi K (-α - 1) (β - 1) m +
      C (m : K) * (1 - X) * monicJacobi K (-α) β (m - 1) =
      C (α + 1 - (m : K)) * monicJacobi K (-α - 2) β m := by
  cases m with
  | zero => simp
  | succ k =>
    set t := 2 * ((k + 1 : ℕ) : K) - α + β - 2
    have hch := succ_mul_choose_eq_sub t k
    rw [show t - (k : K) = (k : K) - α + β by dsimp [t]; push_cast; ring] at hch
    have hch_k : Ring.choose t k ≠ 0 :=
      right_ne_zero_of_mul (hch ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) h)
    have ha1 : -α - 1 + (β - 1) + 2 * ((k + 1 : ℕ) : K) = t := by dsimp [t]; ring
    have ha2 : -α + β + 2 * (k : K) = t := by dsimp [t]; push_cast; ring
    have ha3 : -α - 2 + β + 2 * ((k + 1 : ℕ) : K) = t := by dsimp [t]; ring
    have hcl := jacobiPoly_mixed_param_shift_succ α β k
    rw [jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha1 ▸ h),
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha2 ▸ hch_k),
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha3 ▸ h), ha1, ha2, ha3] at hcl
    have hmul := congrArg (C ((2 : K) ^ (k + 1) * (Ring.choose t (k + 1))⁻¹) * ·) hcl
    have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have hc1 := C_two_pow_inv_mul_div (1 : K) (Ring.choose t (k + 1)) (k + 1) h
    rw [mul_one, map_one] at hc1
    have hc2 : C ((2 : K) ^ (k + 1) * (Ring.choose t (k + 1))⁻¹) * C ((k : K) - α + β) *
        C (2 : K)⁻¹ * C (Ring.choose t k / (2 : K) ^ k) = C ((k + 1 : ℕ) : K) := by
      rw [← map_mul, ← map_mul, ← map_mul, pow_succ]; congr 1; push_cast
      field_simp [h, h2k]; linear_combination -hch
    rw [Nat.add_sub_cancel, show α + 1 - ((k + 1 : ℕ) : K) = α - (k : K) by push_cast; ring]
    linear_combination hmul - C (α + 1) * monicJacobi K (-α - 1) (β - 1) (k + 1) * hc1 +
      (X - 1) * monicJacobi K (-α) β k * hc2 +
      C (α - (k : K)) * monicJacobi K (-α - 2) β (k + 1) * hc1

/-- Sharpness of `Ring.choose (2m - α + β - 2) m ≠ 0` in `monicJacobi_mixed_param_shift` at
`m = 1, α = 0, β = 0`, where `\binom{0}{1} = 0` and `1 - X ≠ 0`. -/
theorem monicJacobi_mixed_param_shift_pole_sharpness (K : Type*) [Field K] [CharZero K] :
    Ring.choose (2 * ((1 : ℕ) : K) - 0 + 0 - 2) 1 = 0 ∧
      C ((0 : K) + 1) * monicJacobi K (-(0 : K) - 1) (0 - 1) 1 +
        C ((1 : ℕ) : K) * (1 - X) * monicJacobi K (-(0 : K)) 0 (1 - 1) ≠
        C ((0 : K) + 1 - (1 : ℕ)) * monicJacobi K (-(0 : K) - 2) 0 1 := by
  have hz : Ring.choose ((-0 - 1 : K) + (0 - 1) + 2 * (1 : ℕ)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  refine ⟨by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [monicJacobi_eq_zero_of_choose_eq_zero hz, mul_zero, zero_add, Nat.sub_self, monicJacobi_zero]
  intro heq; have hev := congrArg (eval (0 : K)) heq
  simp only [Nat.cast_one, zero_add, sub_self, map_zero, zero_mul, map_one, one_mul, mul_one,
    eval_sub, eval_one, eval_X, eval_zero] at hev
  norm_num at hev

private lemma monicJacobi_symm_step_core {K : Type*} [Field K] [CharZero K] {γ : K} {n : ℕ}
    (h0 : Ring.choose (2 * γ + 2 * (n : K)) n ≠ 0)
    (h1 : Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1) ≠ 0)
    (h2 : Ring.choose (2 * γ + 2 * (n : K) + 4) (n + 2) ≠ 0) :
    C (2 * (n : K) + 2 * γ + 3) * C (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1)) *
        (monicJacobi K γ γ (n + 2) - X * monicJacobi K γ γ (n + 1)) =
      -C (2 * (n : K) + 2 * γ + 2) * C (Ring.choose (2 * γ + 2 * (n : K)) n) *
        monicJacobi K γ γ n := by
  set σ := 2 * γ + 2 * (n : K)
  have hσ2 : σ + 2 ≠ 0 := by
    have hk := (ringChoose_jacobi_ne_zero_iff γ γ (n + 1)).mp
      (by convert h1 using 2; dsimp [σ]; push_cast; ring) n (Nat.lt_succ_self n)
    intro hz; exact hk (by dsimp [σ] at hz; push_cast; linear_combination hz)
  have hσ4 : σ + 4 ≠ 0 := by
    have hk := (ringChoose_jacobi_ne_zero_iff γ γ (n + 2)).mp
      (by convert h2 using 2; dsimp [σ]; push_cast; ring) (n + 1) (Nat.lt_succ_self (n + 1))
    intro hz; exact hk (by dsimp [σ] at hz; push_cast; linear_combination hz)
  have hb2 := ringChoose_step_two (σ + 2) (n + 1)
  rw [show σ + 2 + 2 = σ + 4 by ring, show σ + 2 + 1 = σ + 3 by ring,
    show σ + 3 - ((n + 1 : ℕ) : K) = (n : K) + 2 * γ + 2 by dsimp [σ]; push_cast; ring] at hb2
  have hrec := jacobiPoly_three_term_cleared K γ γ n
  have ha1 : γ + γ + 2 * ((n + 1 : ℕ) : K) = σ + 2 := by dsimp [σ]; push_cast; ring
  have ha2 : γ + γ + 2 * ((n + 2 : ℕ) : K) = σ + 4 := by dsimp [σ]; push_cast; ring
  have ha0 : γ + γ + 2 * (n : K) = σ := by dsimp [σ]; ring
  rw [sub_self, map_zero, add_zero,
    jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha2 ▸ h2),
    jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha1 ▸ h1),
    jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi (ha0 ▸ h0), ha2, ha1, ha0] at hrec
  have hmul := congrArg (C ((2 : K) ^ (n + 1) * ((σ + 2) * (σ + 4))⁻¹) * ·) hrec
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hcL : C ((2 : K) ^ (n + 1) * ((σ + 2) * (σ + 4))⁻¹) *
      C (2 * ((n : K) + 2) * ((n : K) + γ + γ + 2) * (2 * (n : K) + γ + γ + 2)) *
      C (Ring.choose (σ + 4) (n + 2) / (2 : K) ^ (n + 2)) =
      C (2 * (n : K) + 2 * γ + 3) * C (Ring.choose (σ + 2) (n + 1)) := by
    rw [← map_mul, ← map_mul, ← map_mul, pow_succ (2 : K) (n + 1), pow_succ (2 : K) n]; congr 1
    rw [show ((n + 1 : ℕ) : K) + 1 = (n : K) + 2 by push_cast; ring] at hb2
    rw [show 2 * (n : K) + γ + γ + 2 = σ + 2 by dsimp [σ]; ring,
      show 2 * (n : K) + 2 * γ + 3 = σ + 3 by dsimp [σ]; ring,
      show (n : K) + γ + γ + 2 = (n : K) + 2 * γ + 2 by ring]
    field_simp [hσ2, hσ4, h2n]; linear_combination hb2
  have hcM : C ((2 : K) ^ (n + 1) * ((σ + 2) * (σ + 4))⁻¹) * C (2 * (n : K) + γ + γ + 3) *
      C ((2 * (n : K) + γ + γ + 2) * (2 * (n : K) + γ + γ + 4)) *
      C (Ring.choose (σ + 2) (n + 1) / (2 : K) ^ (n + 1)) =
      C (2 * (n : K) + 2 * γ + 3) * C (Ring.choose (σ + 2) (n + 1)) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, pow_succ]; congr 1
    rw [show 2 * (n : K) + γ + γ + 2 = σ + 2 by dsimp [σ]; ring,
      show 2 * (n : K) + γ + γ + 4 = σ + 4 by dsimp [σ]; ring,
      show 2 * (n : K) + γ + γ + 3 = 2 * (n : K) + 2 * γ + 3 by ring]
    field_simp [hσ2, hσ4, h2n]
  have hcR : C ((2 : K) ^ (n + 1) * ((σ + 2) * (σ + 4))⁻¹) *
      C (2 * ((n : K) + 1 + γ) * ((n : K) + 1 + γ) * (2 * (n : K) + γ + γ + 4)) *
      C (Ring.choose σ n / (2 : K) ^ n) =
      C (2 * (n : K) + 2 * γ + 2) * C (Ring.choose σ n) := by
    rw [← map_mul, ← map_mul, ← map_mul, pow_succ]; congr 1
    rw [show 2 * (n : K) + γ + γ + 4 = σ + 4 by dsimp [σ]; ring,
      show 2 * (n : K) + 2 * γ + 2 = σ + 2 by dsimp [σ]; ring]
    field_simp [hσ2, hσ4, h2n]
    have hs3 : 4 * ((n : K) + 1 + γ) * ((n : K) + 1 + γ) = (σ + 2) * (σ + 2) := by
      dsimp [σ]; ring
    linear_combination Ring.choose σ n * hs3
  linear_combination hmul - monicJacobi K γ γ (n + 2) * hcL +
    X * monicJacobi K γ γ (n + 1) * hcM - monicJacobi K γ γ n * hcR

/-- Cleared symmetric three-term recurrence for monic ultraspherical Jacobi polynomials:
`(2n + 2γ + 1)(2n + 2γ + 3)(\widehat{P}_{n+2}^{(γ,γ)} - X \widehat{P}_{n+1}^{(γ,γ)})
  = -(n + 1)(n + 1 + 2γ)\widehat{P}_n^{(γ,γ)}`. -/
theorem monicJacobi_symm_three_term_cleared {K : Type*} [Field K] [CharZero K] {γ : K} {n : ℕ}
    (h0 : Ring.choose (2 * γ + 2 * (n : K)) n ≠ 0)
    (h1 : Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1) ≠ 0)
    (h2 : Ring.choose (2 * γ + 2 * (n : K) + 4) (n + 2) ≠ 0) :
    C ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3)) *
        (monicJacobi K γ γ (n + 2) - X * monicJacobi K γ γ (n + 1)) =
      -C (((n : K) + 1) * ((n : K) + 1 + 2 * γ)) * monicJacobi K γ γ n := by
  have hcore := congrArg (C ((2 * (n : K) + 2 * γ + 1) *
    (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1))⁻¹) * ·) (monicJacobi_symm_step_core h0 h1 h2)
  have hb0 := ringChoose_step_two (2 * γ + 2 * (n : K)) n
  rw [show 2 * γ + 2 * (n : K) + 1 - (n : K) = (n : K) + 1 + 2 * γ by ring] at hb0
  have hch_eq : Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1) =
      Ring.choose (2 * (γ + (n : K) + 1)) (n + 1) := by congr 1; ring
  have h1' : Ring.choose (2 * (γ + (n : K) + 1)) (n + 1) ≠ 0 := hch_eq ▸ h1
  have hcL : C ((2 * (n : K) + 2 * γ + 1) * (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1))⁻¹) *
      C (2 * (n : K) + 2 * γ + 3) * C (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1)) =
      C ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3)) := by
    rw [← map_mul, ← map_mul]; congr 1; rw [hch_eq]; field_simp [h1']
  have hcR : C ((2 * (n : K) + 2 * γ + 1) * (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1))⁻¹) *
      C (2 * (n : K) + 2 * γ + 2) * C (Ring.choose (2 * γ + 2 * (n : K)) n) =
      C (((n : K) + 1) * ((n : K) + 1 + 2 * γ)) := by
    rw [← map_mul, ← map_mul]; congr 1
    have hch0_eq : Ring.choose (2 * γ + 2 * (n : K)) n =
        Ring.choose (2 * (γ + (n : K))) n := by congr 1; ring
    rw [hch_eq, hch0_eq, show 2 * (n : K) + 2 * γ + 1 = 2 * γ + 2 * (n : K) + 1 by ring,
      show 2 * (n : K) + 2 * γ + 2 = 2 * γ + 2 * (n : K) + 2 by ring]; field_simp [h1']
    rw [← hch_eq, ← hch0_eq]; linear_combination hb0.symm
  have hcore_eq : C ((2 * (n : K) + 2 * γ + 1) *
        (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1))⁻¹) *
      (C (2 * (n : K) + 2 * γ + 3) * C (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1)) *
        (monicJacobi K γ γ (n + 2) - X * monicJacobi K γ γ (n + 1))) =
      -(C ((2 * (n : K) + 2 * γ + 1) * (Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1))⁻¹) *
        C (2 * (n : K) + 2 * γ + 2) * C (Ring.choose (2 * γ + 2 * (n : K)) n)) *
          monicJacobi K γ γ n := by
    rw [hcore]; ring
  rw [hcR] at hcore_eq
  linear_combination hcore_eq -
    (monicJacobi K γ γ (n + 2) - X * monicJacobi K γ γ (n + 1)) * hcL

/-- Divided symmetric three-term recurrence for monic ultraspherical Jacobi polynomials when
`2n + 2γ + 1 ≠ 0`. -/
theorem monicJacobi_symm_add_two {K : Type*} [Field K] [CharZero K] {γ : K} {n : ℕ}
    (h0 : Ring.choose (2 * γ + 2 * (n : K)) n ≠ 0)
    (h1 : Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1) ≠ 0)
    (h2 : Ring.choose (2 * γ + 2 * (n : K) + 4) (n + 2) ≠ 0)
    (hden : 2 * (n : K) + 2 * γ + 1 ≠ 0) :
    monicJacobi K γ γ (n + 2) =
      X * monicJacobi K γ γ (n + 1) -
        C (((n : K) + 1) * ((n : K) + 1 + 2 * γ) /
            ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3))) *
          monicJacobi K γ γ n := by
  have hσ3 : 2 * (n : K) + 2 * γ + 3 ≠ 0 := by
    have hk := (ringChoose_jacobi_ne_zero_iff γ γ (n + 2)).mp
      (by convert h2 using 2; push_cast; ring) n (by omega)
    intro hz; exact hk (by push_cast; linear_combination hz)
  have hprod : (2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3) ≠ 0 := mul_ne_zero hden hσ3
  have hcl := monicJacobi_symm_three_term_cleared h0 h1 h2
  apply mul_left_cancel₀ (show C ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3)) ≠ 0 by
    rwa [Ne, C_eq_zero])
  have hc : C ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3)) *
      C (((n : K) + 1) * ((n : K) + 1 + 2 * γ) /
        ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3))) =
      C (((n : K) + 1) * ((n : K) + 1 + 2 * γ)) := by
    rw [← map_mul, mul_div_cancel₀ _ hprod]
  linear_combination hcl + monicJacobi K γ γ n * hc

/-- For `1 ≤ n`, `2n + 2γ + 1 ≠ 0` follows automatically from
`Ring.choose (2γ + 2n + 2) (n + 1) ≠ 0`, yielding the divided symmetric three-term recurrence
without an extra denominator hypothesis. -/
theorem monicJacobi_symm_add_two_of_one_le {K : Type*} [Field K] [CharZero K] {γ : K} {n : ℕ}
    (hn : 1 ≤ n) (h0 : Ring.choose (2 * γ + 2 * (n : K)) n ≠ 0)
    (h1 : Ring.choose (2 * γ + 2 * (n : K) + 2) (n + 1) ≠ 0)
    (h2 : Ring.choose (2 * γ + 2 * (n : K) + 4) (n + 2) ≠ 0) :
    monicJacobi K γ γ (n + 2) =
      X * monicJacobi K γ γ (n + 1) -
        C (((n : K) + 1) * ((n : K) + 1 + 2 * γ) /
            ((2 * (n : K) + 2 * γ + 1) * (2 * (n : K) + 2 * γ + 3))) *
          monicJacobi K γ γ n := by
  refine monicJacobi_symm_add_two h0 h1 h2 ?_
  have hk := (ringChoose_jacobi_ne_zero_iff γ γ (n + 1)).mp
    (by convert h1 using 2; push_cast; ring) (n - 1) (by omega)
  rw [Nat.cast_sub hn] at hk; intro hz; exact hk (by push_cast at hk ⊢; linear_combination hz)

/-- Degree-`2` symmetric recurrence `\widehat{P}_2^{(γ,γ)} = X \widehat{P}_1^{(γ,γ)}
  - (2γ + 3)⁻¹ \widehat{P}_0^{(γ,γ)}` valid for all `γ` with `\binom{2γ + 2}{1} ≠ 0` and
`\binom{2γ + 4}{2} ≠ 0` (including the removable `0 / 0` point `γ = -1 / 2`). -/
theorem monicJacobi_symm_two {K : Type*} [Field K] [CharZero K] {γ : K}
    (h1 : Ring.choose (2 * γ + 2) 1 ≠ 0) (h2 : Ring.choose (2 * γ + 4) 2 ≠ 0) :
    monicJacobi K γ γ 2 =
      X * monicJacobi K γ γ 1 - C ((2 * γ + 3)⁻¹) * monicJacobi K γ γ 0 := by
  have h1' : Ring.choose (2 * γ + 2 * ((0 : ℕ) : K) + 2) (0 + 1) ≠ 0 := by simpa using h1
  have h2' : Ring.choose (2 * γ + 2 * ((0 : ℕ) : K) + 4) (0 + 2) ≠ 0 := by simpa using h2
  have hcore := monicJacobi_symm_step_core (γ := γ) (n := 0) (by simp) h1' h2'
  simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, Ring.choose_one_right,
    Ring.choose_zero_right, map_one, mul_one] at hcore
  have h2γ2 : 2 * γ + 2 ≠ 0 := by rwa [Ring.choose_one_right] at h1
  have h2γ3 : 2 * γ + 3 ≠ 0 := by
    have hk := (ringChoose_jacobi_ne_zero_iff γ γ 2).mp
      (by rw [show γ + γ + 2 * ((2 : ℕ) : K) = 2 * γ + 4 by push_cast; ring]; exact h2) 0 (by omega)
    intro hz; exact hk (by push_cast; linear_combination hz)
  apply mul_left_cancel₀ (show C ((2 * γ + 3) * (2 * γ + 2)) ≠ 0 by
    rw [Ne, C_eq_zero]; exact mul_ne_zero h2γ3 h2γ2)
  have hc : C ((2 * γ + 3) * (2 * γ + 2)) * C ((2 * γ + 3)⁻¹) = C (2 * γ + 2) := by
    rw [← map_mul]; congr 1; field_simp [h2γ3]
  rw [map_mul] at hc ⊢; linear_combination hcore + monicJacobi K γ γ 0 * hc

/-- Evaluation of `monicJacobi_symm_two` at the Chebyshev point `γ = -1 / 2`, where `2γ + 1 = 0`
cancels and `\widehat{P}_2^{(-1/2,-1/2)}(X) = X^2 - 1 / 2`. -/
theorem monicJacobi_symm_two_neg_half (K : Type*) [Field K] [CharZero K] :
    monicJacobi K (-(1 / 2 : K)) (-(1 / 2 : K)) 2 = X ^ 2 - C (1 / 2 : K) := by
  have h1 : Ring.choose (2 * (-(1 / 2 : K)) + 2) 1 ≠ 0 := by rw [Ring.choose_one_right]; norm_num
  have h2 : Ring.choose (2 * (-(1 / 2 : K)) + 4) 2 ≠ 0 := by
    rw [show 2 * (-(1 / 2 : K)) + 4 = ((3 : ℕ) : K) by norm_num, Ring.choose_natCast]; norm_num
  rw [monicJacobi_symm_two h1 h2, monicJacobi_symm_one (by norm_num), monicJacobi_zero, mul_one,
    sq, show (2 * (-(1 / 2 : K)) + 3)⁻¹ = (1 / 2 : K) by norm_num]

/-- Sharpness of `Ring.choose (2γ + 4) 2 ≠ 0` in `monicJacobi_symm_three_term_cleared` at
`n = 0, γ = -3 / 2`, where `\binom{1}{2} = 0` and the cleared recurrence fails with `0 ≠ 2`. -/
theorem monicJacobi_symm_three_term_pole_sharpness (K : Type*) [Field K] [CharZero K] :
    Ring.choose (2 * (-(3 / 2 : K)) + 2 * (0 : ℕ)) 0 ≠ 0 ∧
      Ring.choose (2 * (-(3 / 2 : K)) + 2 * (0 : ℕ) + 2) (0 + 1) ≠ 0 ∧
      Ring.choose (2 * (-(3 / 2 : K)) + 2 * (0 : ℕ) + 4) (0 + 2) = 0 ∧
      C ((2 * ((0 : ℕ) : K) + 2 * (-(3 / 2 : K)) + 1) *
          (2 * ((0 : ℕ) : K) + 2 * (-(3 / 2 : K)) + 3)) *
        (monicJacobi K (-(3 / 2 : K)) (-(3 / 2 : K)) (0 + 2) -
          X * monicJacobi K (-(3 / 2 : K)) (-(3 / 2 : K)) (0 + 1)) ≠
        -C ((((0 : ℕ) : K) + 1) * (((0 : ℕ) : K) + 1 + 2 * (-(3 / 2 : K)))) *
          monicJacobi K (-(3 / 2 : K)) (-(3 / 2 : K)) 0 := by
  have hz2 : Ring.choose (2 * (-(3 / 2 : K)) + 2 * (0 : ℕ) + 4) (0 + 2) = 0 := by
    rw [zero_add, Nat.cast_zero, mul_zero, add_zero,
      show 2 * (-(3 / 2 : K)) + 4 = ((1 : ℕ) : K) by norm_num, Ring.choose_natCast]; simp
  refine ⟨by simp, ?_, hz2, ?_⟩
  · rw [zero_add, Nat.cast_zero, mul_zero, add_zero, Ring.choose_one_right]; norm_num
  · rw [monicJacobi_zero]; intro heq; have hev := congrArg (eval (0 : K)) heq
    simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, eval_mul, eval_neg, eval_C] at hev
    norm_num at hev

end MonicJacobiIdentities
end Polynomial

