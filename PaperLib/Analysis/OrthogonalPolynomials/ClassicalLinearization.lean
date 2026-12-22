module

public import PaperLib.Analysis.OrthogonalPolynomials.Linearization
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Unit-Normalized Classical Polynomial Bases, Linearization Positivity, and Sharpness

Specializes univariate degree-graded polynomial linearization and Dougall's Gegenbauer formula to
unit-normalized classical families on `[-1, 1]` under standard Lean axioms:
1. Rising-factorial evaluation `(gegenbauerPoly ℝ lam n).eval 1 = (2 * lam)_n / n!`, degree-graded
   basis structure for `-1 / 2 < lam` (`lam ≠ 0`), and the ODE uniqueness identity
   `Polynomial.gegenbauerPoly_half_eq_legendre` (`C_n^{1/2} = P_n`).
2. Unit-normalized classical families (`unitGegenbauerPoly`, `unitChebyshevU`, `monomialBasis`,
   `chebyshevTBasis`, and `legendre`), nonnegativity of linearization coefficients, exact `ℓ¹`
   normalization `∑ k, |c(m, n, k)| = 1`, uniform `[-1, 1]` bounds `|φ_n(p)| ≤ 1` (for `0 < lam` in
   the Gegenbauer family), and Adams's (1878) rational binomial formula
   `Polynomial.linearizationCoeff_legendre_eq`.
3. `L²([-1, 1])` orthogonality `Polynomial.integral_legendre_mul_legendre_of_ne`, squared-norm
   evaluation `Polynomial.integral_legendre_sq` and strict positivity
   `Polynomial.integral_legendre_sq_pos`, and global `ℓ¹` coefficient uniqueness
   `Polynomial.eq_zero_of_tsum_legendre_eval_eq_zero` for Legendre series on `[-1, 1]`.
4. Negative-parameter Gegenbauer sharpness counterexamples for every `-1 / 2 < lam < 0`: strict
   negativity of `c(2, 2, 2)`, failure of `ℓ¹` normalization (`∑ |c(2, 2, k)| > 1`), and failure of
   the uniform `[-1, 1]` bound at `p = 0` (`|φ_2(0)| = 1 / (2 * lam + 1) > 1`).

## Main declarations

* `Polynomial.gegenbauerPoly_half_eq_legendre`, `Polynomial.degreeGradedBasis_legendre`,
  `Polynomial.unitGegenbauerPoly`, `Polynomial.unitChebyshevU`, `Polynomial.monomialBasis`,
  `Polynomial.chebyshevTBasis`, `Polynomial.unitGegenbauerPoly_half_eq_legendre`,
  `Polynomial.unitGegenbauerPoly_one_eq_unitChebyshevU`.
* `Polynomial.linearizationCoeff_unitGegenbauerPoly_nonneg`,
  `Polynomial.sum_abs_linearizationCoeff_unitGegenbauerPoly`,
  `Polynomial.abs_eval_unitGegenbauerPoly_le_one`, `Polynomial.linearizationCoeff_legendre_eq`.
* `Polynomial.integral_legendre_mul_legendre_of_ne`, `Polynomial.integral_legendre_sq`,
  `Polynomial.integral_legendre_sq_pos`, `Polynomial.summable_mul_legendre_eval`,
  `Polynomial.eq_zero_of_tsum_legendre_eval_eq_zero`.
* `Polynomial.linearizationCoeff_unitGegenbauerPoly_two_two_two_lt_zero`,
  `Polynomial.one_lt_sum_abs_linearizationCoeff_unitGegenbauerPoly_two_two`,
  `Polynomial.one_lt_abs_eval_zero_unitGegenbauerPoly_two`.

## References

* Maxime Breden, *A posteriori validation of generalized polynomial chaos expansions*,
  arXiv:2203.02404 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace Polynomial

/-! ### Section 1: Classical Unit-Normalized Families, Positivity, and Rational Legendre Formula -/

section ClassicalFamilies

private lemma dougallDenom_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (s r a b k : ℕ) :
    ((s : ℝ) + lam) * (r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) *
      realPochhammer lam s * realPochhammer (2 * lam) k ≠ 0 := by
  have hsl : (s : ℝ) + lam ≠ 0 := by
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using hlam0
    · linarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsl
    (Nat.cast_ne_zero.mpr r.factorial_ne_zero)) (Nat.cast_ne_zero.mpr a.factorial_ne_zero))
    (Nat.cast_ne_zero.mpr b.factorial_ne_zero)) (realPochhammer_ne_zero hlam0 (by linarith) s))
    (realPochhammer_ne_zero (mul_ne_zero two_ne_zero hlam0) (by linarith) k)

private lemma choose_add_sub_one_eq_realPochhammer (s : ℝ) (n : ℕ) :
    Ring.choose ((n : ℝ) + s - 1) n = realPochhammer s n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsmul := Ring.choose_smul_choose (((k + 1 : ℕ) : ℝ) + s - 1) (n := k + 1) (k := 1)
      (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
      Nat.add_sub_cancel, Nat.cast_one] at hsmul
    rw [show ((k + 1 : ℕ) : ℝ) + s - 1 - 1 = (k : ℝ) + s - 1 by push_cast; ring] at hsmul
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    apply mul_left_cancel₀ hk1
    rw [hsmul, ih, realPochhammer_succ, Nat.factorial_succ]
    push_cast; field_simp; ring

private lemma realPochhammer_one_left (n : ℕ) : realPochhammer 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [realPochhammer_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- Rising-factorial identity `(gegenbauerPoly ℝ lam n).eval 1 = (2 * lam)_n / n!`. -/
theorem eval_one_gegenbauerPoly_eq_realPochhammer (lam : ℝ) (n : ℕ) :
    (gegenbauerPoly ℝ lam n).eval 1 = realPochhammer (2 * lam) n / (n.factorial : ℝ) := by
  rw [eval_one_gegenbauerPoly, choose_add_sub_one_eq_realPochhammer]

/-- Nonvanishing of `(gegenbauerPoly ℝ lam n).eval 1` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem eval_one_gegenbauerPoly_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (n : ℕ) : (gegenbauerPoly ℝ lam n).eval 1 ≠ 0 := by
  rw [eval_one_gegenbauerPoly_eq_realPochhammer]
  exact div_ne_zero (realPochhammer_ne_zero (mul_ne_zero two_ne_zero hlam0) (by linarith) n)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- Exact degree `(gegenbauerPoly ℝ lam n).natDegree = n` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem natDegree_gegenbauerPoly_of_gt_neg_half {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (n : ℕ) : (gegenbauerPoly ℝ lam n).natDegree = n := by
  refine le_antisymm (natDegree_gegenbauerPoly_le ℝ lam n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_gegenbauerPoly_self, choose_add_sub_one_eq_realPochhammer]
  exact mul_ne_zero (by positivity) (div_ne_zero
    (realPochhammer_ne_zero hlam0 (by linarith) n) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))

/-- Nonvanishing of `gegenbauerPoly ℝ lam n` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem gegenbauerPoly_ne_zero_of_gt_neg_half {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (n : ℕ) : gegenbauerPoly ℝ lam n ≠ 0 := fun h0 ↦ by
  have hc : (gegenbauerPoly ℝ lam n).coeff n ≠ 0 := by
    rw [coeff_gegenbauerPoly_self, choose_add_sub_one_eq_realPochhammer]
    exact mul_ne_zero (by positivity) (div_ne_zero
      (realPochhammer_ne_zero hlam0 (by linarith) n) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  exact hc (by simp [h0])

/-- For `-1 / 2 < lam` and `lam ≠ 0`, `gegenbauerPoly ℝ lam` forms a `DegreeGradedBasis`. -/
theorem degreeGradedBasis_gegenbauerPoly {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) :
    DegreeGradedBasis ℝ (gegenbauerPoly ℝ lam) :=
  ⟨gegenbauerPoly_ne_zero_of_gt_neg_half hlam hlam0,
    natDegree_gegenbauerPoly_of_gt_neg_half hlam hlam0⟩

private lemma legendre_ode_uniqueness {n : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ n)
    (htop : Q.coeff n = 0)
    (hode : (1 - X ^ 2) * Q.derivative.derivative - C 2 * X * Q.derivative +
      C ((n : ℝ) * ((n : ℝ) + 1)) * Q = 0) : Q = 0 := by
  by_contra hQ
  let d := Q.natDegree
  have hdn : d < n := Nat.lt_of_le_of_ne hdeg fun hdn ↦
    (leadingCoeff_ne_zero.mpr hQ) (by simpa [leadingCoeff, d, hdn] using htop)
  have hc2 : (Q.derivative.derivative).coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (show Q.natDegree < d + 1 + 1 by omega)]; ring
  have hcx2 : (X ^ 2 * Q.derivative.derivative).coeff d =
      (d : ℝ) * ((d : ℝ) - 1) * Q.coeff d := by
    rcases d with _ | _ | k
    · simp [pow_two, mul_assoc]
    · simp [pow_two, mul_assoc]
    · rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show k + 2 - 2 = k by omega,
        coeff_derivative, coeff_derivative]; push_cast; ring
  have hcx1 : (C 2 * X * Q.derivative).coeff d = 2 * (d : ℝ) * Q.coeff d := by
    rcases d with _ | k
    · simp [mul_assoc]
    · rw [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_derivative]; push_cast; ring
  have hcd := congrArg (fun P : ℝ[X] ↦ P.coeff d) hode
  rw [sub_mul, one_mul, coeff_add, coeff_sub, coeff_sub, hc2, hcx2, hcx1, coeff_C_mul,
    coeff_zero] at hcd
  have hpos : 0 < ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 1) :=
    mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hdn)) (by positivity)
  have hrel : ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 1) * Q.leadingCoeff = 0 := by
    change ((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 1) * Q.coeff d = 0
    linear_combination hcd
  exact mul_ne_zero hpos.ne' (leadingCoeff_ne_zero.mpr hQ) hrel

/-- Exact identity `gegenbauerPoly ℝ (1 / 2) n = Polynomial.legendre n` via Legendre's ODE. -/
theorem gegenbauerPoly_half_eq_legendre (n : ℕ) :
    gegenbauerPoly ℝ (1 / 2) n = Polynomial.legendre n := by
  let G := gegenbauerPoly ℝ (1 / 2) n; let L := Polynomial.legendre n
  let Q := C (L.coeff n) * G - C (G.coeff n) * L
  have hdegQ : Q.natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_gegenbauerPoly_le ℝ (1 / 2) n))
    ((natDegree_C_mul_le _ _).trans (natDegree_legendre n).le))
  have hodeG : (1 - X ^ 2) * G.derivative.derivative - C 2 * X * G.derivative +
      C ((n : ℝ) * ((n : ℝ) + 1)) * G = 0 := by
    have h := gegenbauerPoly_ode ℝ (1 / 2) n
    rw [show (2 : ℝ) * (1 / 2) + 1 = 2 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
    exact h
  have hodeL : (1 - X ^ 2) * L.derivative.derivative - C 2 * X * L.derivative +
      C ((n : ℝ) * ((n : ℝ) + 1)) * L = 0 := by
    have h := legendre_ode n
    rwa [Function.iterate_succ_apply', Function.iterate_one] at h
  have hQtop : Q.coeff n = 0 := by simp only [Q, coeff_sub, coeff_C_mul]; ring
  have hQode : (1 - X ^ 2) * Q.derivative.derivative - C 2 * X * Q.derivative +
      C ((n : ℝ) * ((n : ℝ) + 1)) * Q = 0 := by
    simp only [Q, derivative_sub, derivative_C_mul]
    linear_combination C (L.coeff n) * hodeG - C (G.coeff n) * hodeL
  have hQ0 : C (L.coeff n) * G = C (G.coeff n) * L :=
    sub_eq_zero.mp (legendre_ode_uniqueness hdegQ hQtop hQode)
  have hG1 : G.eval 1 = 1 := by
    dsimp only [G]
    rw [eval_one_gegenbauerPoly_eq_realPochhammer, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      realPochhammer_one_left, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have heval1 := congrArg (eval 1) hQ0
  simp only [eval_mul, eval_C, hG1, L, legendre_eval_one, mul_one] at heval1
  have hLtop : L.coeff n ≠ 0 := by
    simpa [L, leadingCoeff, natDegree_legendre] using leadingCoeff_ne_zero.mpr (legendre_ne_zero n)
  apply mul_left_cancel₀ (show (C (L.coeff n) : ℝ[X]) ≠ 0 by rwa [Ne, C_eq_zero])
  rwa [← heval1] at hQ0

/-- `Polynomial.legendre` forms a `DegreeGradedBasis` over `ℝ`. -/
theorem degreeGradedBasis_legendre : DegreeGradedBasis ℝ Polynomial.legendre :=
  ⟨legendre_ne_zero, natDegree_legendre⟩

/-- Unit-normalized Gegenbauer polynomials `C_n^λ(1)⁻¹ C_n^λ(X)`. -/
def unitGegenbauerPoly (lam : ℝ) (n : ℕ) : ℝ[X] :=
  C ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * gegenbauerPoly ℝ lam n

theorem unitGegenbauerPoly_def (lam : ℝ) (n : ℕ) :
    unitGegenbauerPoly lam n =
      C ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * gegenbauerPoly ℝ lam n := by rfl

@[simp, grind =] theorem unitGegenbauerPoly_zero (lam : ℝ) : unitGegenbauerPoly lam 0 = 1 := by
  simp [unitGegenbauerPoly_def]

@[simp, grind =]
theorem eval_one_unitGegenbauerPoly {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) (n : ℕ) :
    (unitGegenbauerPoly lam n).eval 1 = 1 := by
  rw [unitGegenbauerPoly_def, eval_mul, eval_C,
    inv_mul_cancel₀ (eval_one_gegenbauerPoly_ne_zero hlam hlam0 n)]

@[simp, grind =]
theorem natDegree_unitGegenbauerPoly {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) (n : ℕ) :
    (unitGegenbauerPoly lam n).natDegree = n := by
  rw [unitGegenbauerPoly_def,
    natDegree_C_mul (inv_ne_zero (eval_one_gegenbauerPoly_ne_zero hlam hlam0 n)),
    natDegree_gegenbauerPoly_of_gt_neg_half hlam hlam0]

/-- Nonvanishing of `unitGegenbauerPoly lam n` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem unitGegenbauerPoly_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) (n : ℕ) :
    unitGegenbauerPoly lam n ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (eval_one_gegenbauerPoly_ne_zero hlam hlam0 n)))
    (gegenbauerPoly_ne_zero_of_gt_neg_half hlam hlam0 n)

/-- `unitGegenbauerPoly lam` forms a `DegreeGradedBasis` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem degreeGradedBasis_unitGegenbauerPoly {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) :
    DegreeGradedBasis ℝ (unitGegenbauerPoly lam) :=
  ⟨unitGegenbauerPoly_ne_zero hlam hlam0, natDegree_unitGegenbauerPoly hlam hlam0⟩

/-- Unit-normalized Chebyshev polynomials of the second kind `(n + 1)⁻¹ U_n(X)`. -/
def unitChebyshevU (n : ℕ) : ℝ[X] := C ((n : ℝ) + 1)⁻¹ * Polynomial.Chebyshev.U ℝ n

theorem unitChebyshevU_def (n : ℕ) :
    unitChebyshevU n = C ((n : ℝ) + 1)⁻¹ * Polynomial.Chebyshev.U ℝ n := by rfl

@[simp, grind =] theorem unitChebyshevU_zero : unitChebyshevU 0 = 1 := by simp [unitChebyshevU_def]

@[simp, grind =] theorem eval_one_unitChebyshevU (n : ℕ) : (unitChebyshevU n).eval 1 = 1 := by
  rw [unitChebyshevU_def, eval_mul, eval_C, show (Polynomial.Chebyshev.U ℝ n).eval 1 = (n : ℝ) + 1
    by simp, inv_mul_cancel₀ (by positivity)]

@[simp, grind =] theorem natDegree_unitChebyshevU (n : ℕ) : (unitChebyshevU n).natDegree = n := by
  rw [unitChebyshevU_def, natDegree_C_mul (inv_ne_zero (by positivity)),
    Polynomial.Chebyshev.natDegree_U_natCast]

/-- `unitChebyshevU` forms a `DegreeGradedBasis` over `ℝ`. -/
theorem degreeGradedBasis_unitChebyshevU : DegreeGradedBasis ℝ unitChebyshevU :=
  ⟨fun n h0 ↦ by have := eval_one_unitChebyshevU n; simp [h0] at this, natDegree_unitChebyshevU⟩

/-- Specialization of `unitGegenbauerPoly` at `lam = 1 / 2` to `Polynomial.legendre`. -/
theorem unitGegenbauerPoly_half_eq_legendre (n : ℕ) :
    unitGegenbauerPoly (1 / 2) n = Polynomial.legendre n := by
  rw [unitGegenbauerPoly_def, gegenbauerPoly_half_eq_legendre, legendre_eval_one, inv_one,
    map_one, one_mul]

/-- Specialization of `unitGegenbauerPoly` at `lam = 1` to `unitChebyshevU`. -/
theorem unitGegenbauerPoly_one_eq_unitChebyshevU (n : ℕ) :
    unitGegenbauerPoly 1 n = unitChebyshevU n := by
  rw [unitGegenbauerPoly_def, unitChebyshevU_def, gegenbauerPoly_one_eq_chebyshevU]; congr 2
  simp

/-- Standard monomial polynomial family `monomialBasis n = X ^ n` in `ℝ[X]`. -/
def monomialBasis (n : ℕ) : ℝ[X] := X ^ n

theorem monomialBasis_def (n : ℕ) : monomialBasis n = X ^ n := by rfl

@[simp, grind =] theorem monomialBasis_zero : monomialBasis 0 = 1 := by simp [monomialBasis_def]

/-- Pointwise evaluation `(monomialBasis n).eval x = x ^ n`. -/
theorem eval_monomialBasis (n : ℕ) (x : ℝ) : (monomialBasis n).eval x = x ^ n := by
  simp [monomialBasis_def]

@[simp, grind =] theorem eval_one_monomialBasis (n : ℕ) : (monomialBasis n).eval 1 = 1 := by
  simp [monomialBasis_def]

@[simp, grind =] theorem natDegree_monomialBasis (n : ℕ) : (monomialBasis n).natDegree = n := by
  simp [monomialBasis_def]

/-- `monomialBasis` forms a `DegreeGradedBasis` over `ℝ`. -/
theorem degreeGradedBasis_monomialBasis : DegreeGradedBasis ℝ monomialBasis :=
  ⟨fun n ↦ by rw [monomialBasis_def]; exact pow_ne_zero n X_ne_zero, natDegree_monomialBasis⟩

/-- Chebyshev polynomials of the first kind `chebyshevTBasis n = T_n(X)` in `ℝ[X]`. -/
def chebyshevTBasis (n : ℕ) : ℝ[X] := Polynomial.Chebyshev.T ℝ n

theorem chebyshevTBasis_def (n : ℕ) : chebyshevTBasis n = Polynomial.Chebyshev.T ℝ n := by rfl

@[simp, grind =] theorem chebyshevTBasis_zero : chebyshevTBasis 0 = 1 := by
  simp [chebyshevTBasis_def]

@[simp, grind =] theorem eval_one_chebyshevTBasis (n : ℕ) : (chebyshevTBasis n).eval 1 = 1 := by
  simp [chebyshevTBasis_def]

@[simp, grind =] theorem natDegree_chebyshevTBasis (n : ℕ) : (chebyshevTBasis n).natDegree = n := by
  simp [chebyshevTBasis_def]

/-- `chebyshevTBasis` forms a `DegreeGradedBasis` over `ℝ`. -/
theorem degreeGradedBasis_chebyshevTBasis : DegreeGradedBasis ℝ chebyshevTBasis :=
  ⟨fun n h0 ↦ by have := eval_one_chebyshevTBasis n; simp [h0] at this, natDegree_chebyshevTBasis⟩

private lemma sum_parity_shift {φ : ℕ → ℝ[X]} (d : ℕ → ℝ) (m n : ℕ) :
    ∑ k ∈ range (m + n + 1),
        C (if k ≤ m + n ∧ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n then
            d ((m + n - k) / 2) else 0) * φ k =
      ∑ r ∈ range (min m n + 1), C (d r) * φ (m + n - 2 * r) := by
  rw [show ∑ k ∈ range (m + n + 1),
        C (if k ≤ m + n ∧ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n then
            d ((m + n - k) / 2) else 0) * φ k =
      ∑ k ∈ (range (m + n + 1)).filter (fun k ↦ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n),
        C (d ((m + n - k) / 2)) * φ k by
    rw [sum_filter]; refine sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ m + n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [hkle, true_and]
    split_ifs <;> simp]
  refine sum_nbij' (fun k ↦ (m + n - k) / 2) (fun r ↦ m + n - 2 * r)
    (fun k hk ↦ by simp only [mem_filter, mem_range] at hk ⊢; omega)
    (fun r hr ↦ by
      simp only [mem_range, mem_filter] at hr ⊢
      exact ⟨by omega, by rw [show m + n - (m + n - 2 * r) = 2 * r by omega]; exact even_two_mul r,
        by omega⟩)
    (fun k hk ↦ by
      simp only [mem_filter, mem_range] at hk; have := Nat.even_iff.mp hk.2.1; omega)
    (fun r hr ↦ by simp only [mem_range] at hr; omega)
    (fun k hk ↦ by
      simp only [mem_filter, mem_range] at hk; have := Nat.even_iff.mp hk.2.1
      rw [show m + n - 2 * ((m + n - k) / 2) = k by omega])

/-- Exact linearization coefficients of `gegenbauerPoly ℝ lam` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem linearizationCoeff_gegenbauerPoly_eq {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (m n k : ℕ) :
    linearizationCoeff (gegenbauerPoly ℝ lam) (degreeGradedBasis_gegenbauerPoly hlam hlam0) m n k =
      if k ≤ m + n ∧ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n then
        gegenbauerDougallCoeff lam m n ((m + n - k) / 2)
      else 0 := by
  by_cases hk : k ≤ m + n
  · refine linearizationCoeff_eq_of_mul_eq_sum (degreeGradedBasis_gegenbauerPoly hlam hlam0)
      (c := fun j ↦ if j ≤ m + n ∧ Even (m + n - j) ∧ (m + n - j) / 2 ≤ min m n then
        gegenbauerDougallCoeff lam m n ((m + n - j) / 2) else 0) ?_ hk
    rw [sum_parity_shift, gegenbauerPoly_mul_eq_sum_dougall hlam hlam0]
  · rw [linearizationCoeff_of_gt _ (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk]

/-- Exact linearization coefficients of `unitGegenbauerPoly lam` for `-1 / 2 < lam`, `lam ≠ 0`. -/
theorem linearizationCoeff_unitGegenbauerPoly_eq {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (m n k : ℕ) :
    linearizationCoeff (unitGegenbauerPoly lam) (degreeGradedBasis_unitGegenbauerPoly hlam hlam0)
        m n k =
      if k ≤ m + n ∧ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n then
        gegenbauerDougallCoeff lam m n ((m + n - k) / 2) * (gegenbauerPoly ℝ lam k).eval 1 /
          ((gegenbauerPoly ℝ lam m).eval 1 * (gegenbauerPoly ℝ lam n).eval 1)
      else 0 := by
  by_cases hk : k ≤ m + n
  · refine linearizationCoeff_eq_of_mul_eq_sum
      (degreeGradedBasis_unitGegenbauerPoly hlam hlam0)
      (c := fun j ↦ if j ≤ m + n ∧ Even (m + n - j) ∧ (m + n - j) / 2 ≤ min m n then
        gegenbauerDougallCoeff lam m n ((m + n - j) / 2) * (gegenbauerPoly ℝ lam j).eval 1 /
          ((gegenbauerPoly ℝ lam m).eval 1 * (gegenbauerPoly ℝ lam n).eval 1) else 0) ?_ hk
    have hmul : unitGegenbauerPoly lam m * unitGegenbauerPoly lam n =
        ∑ r ∈ range (min m n + 1),
          C (gegenbauerDougallCoeff lam m n r * (gegenbauerPoly ℝ lam (m + n - 2 * r)).eval 1 /
              ((gegenbauerPoly ℝ lam m).eval 1 * (gegenbauerPoly ℝ lam n).eval 1)) *
            unitGegenbauerPoly lam (m + n - 2 * r) := by
      rw [unitGegenbauerPoly_def, unitGegenbauerPoly_def,
        show C ((gegenbauerPoly ℝ lam m).eval 1)⁻¹ * gegenbauerPoly ℝ lam m *
            (C ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * gegenbauerPoly ℝ lam n) =
          C (((gegenbauerPoly ℝ lam m).eval 1 * (gegenbauerPoly ℝ lam n).eval 1)⁻¹) *
            (gegenbauerPoly ℝ lam m * gegenbauerPoly ℝ lam n) by rw [mul_inv, map_mul]; ring,
        gegenbauerPoly_mul_eq_sum_dougall hlam hlam0, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have he1 := eval_one_gegenbauerPoly_ne_zero hlam hlam0 (m + n - 2 * r)
      rw [unitGegenbauerPoly_def, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2; field_simp
    rw [hmul, ← sum_parity_shift (fun r ↦
      gegenbauerDougallCoeff lam m n r * (gegenbauerPoly ℝ lam (m + n - 2 * r)).eval 1 /
        ((gegenbauerPoly ℝ lam m).eval 1 * (gegenbauerPoly ℝ lam n).eval 1))]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hp : j ≤ m + n ∧ Even (m + n - j) ∧ (m + n - j) / 2 ≤ min m n
    · have := Nat.even_iff.mp hp.2.1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
        show m + n - 2 * ((m + n - j) / 2) = j by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  · rw [linearizationCoeff_of_gt _ (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk]

/-- Specialization of `linearizationCoeff_unitGegenbauerPoly_eq` at `k = m + n - 2 * r`. -/
theorem linearizationCoeff_unitGegenbauerPoly_sub_two_mul {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam ≠ 0) {m n r : ℕ} (hr : r ≤ min m n) :
    linearizationCoeff (unitGegenbauerPoly lam) (degreeGradedBasis_unitGegenbauerPoly hlam hlam0)
        m n (m + n - 2 * r) =
      gegenbauerDougallCoeff lam m n r * (gegenbauerPoly ℝ lam (m + n - 2 * r)).eval 1 /
        ((gegenbauerPoly ℝ lam m).eval 1 * (gegenbauerPoly ℝ lam n).eval 1) := by
  rw [linearizationCoeff_unitGegenbauerPoly_eq hlam hlam0]
  have hp : m + n - 2 * r ≤ m + n ∧ Even (m + n - (m + n - 2 * r)) ∧
      (m + n - (m + n - 2 * r)) / 2 ≤ min m n :=
    ⟨by omega, by rw [show m + n - (m + n - 2 * r) = 2 * r by omega]; exact even_two_mul r,
      by omega⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, show (m + n - (m + n - 2 * r)) / 2 = r by omega]

/-- Nonnegativity of unit-normalized Gegenbauer linearization coefficients for `0 < lam`. -/
theorem linearizationCoeff_unitGegenbauerPoly_nonneg {lam : ℝ} (hlam : 0 < lam) (m n k : ℕ) :
    0 ≤ linearizationCoeff (unitGegenbauerPoly lam)
      (degreeGradedBasis_unitGegenbauerPoly (by linarith) hlam.ne') m n k := by
  rw [linearizationCoeff_unitGegenbauerPoly_eq (by linarith) hlam.ne']; split_ifs
  · exact div_nonneg (mul_nonneg (gegenbauerDougallCoeff_nonneg hlam _ _ _)
      (eval_one_gegenbauerPoly_pos hlam _).le)
      (mul_nonneg (eval_one_gegenbauerPoly_pos hlam _).le (eval_one_gegenbauerPoly_pos hlam _).le)
  · exact le_rfl

/-- Exact `ℓ¹`-normalization of unit-normalized Gegenbauer linearization coefficients
(`0 < lam`). -/
theorem sum_abs_linearizationCoeff_unitGegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) :
    ∑ k ∈ range (m + n + 1),
      |linearizationCoeff (unitGegenbauerPoly lam)
        (degreeGradedBasis_unitGegenbauerPoly (by linarith) hlam.ne') m n k| = 1 :=
  sum_abs_linearizationCoeff_eq_one _ (eval_one_unitGegenbauerPoly (by linarith) hlam.ne')
    fun k _ ↦ linearizationCoeff_unitGegenbauerPoly_nonneg hlam m n k

/-- Uniform bound `|(unitGegenbauerPoly lam n).eval p| ≤ 1` on `[-1, 1]` for `0 < lam`. -/
theorem abs_eval_unitGegenbauerPoly_le_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) : |(unitGegenbauerPoly lam n).eval p| ≤ 1 := by
  have he1 := eval_one_gegenbauerPoly_pos hlam n
  rw [unitGegenbauerPoly_def, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos he1,
    inv_mul_le_iff₀ he1, mul_one]
  exact abs_gegenbauerPoly_eval_le_eval_one hlam n hp

private lemma linearCoeff_congr {φ ψ : ℕ → ℝ[X]} (hφ : DegreeGradedBasis ℝ φ)
    (hψ : DegreeGradedBasis ℝ ψ) (h : ∀ n : ℕ, φ n = ψ n) (m n k : ℕ) :
    linearizationCoeff φ hφ m n k = linearizationCoeff ψ hψ m n k := by
  obtain rfl : φ = ψ := _root_.funext h
  rfl

/-- Nonnegativity of Legendre linearization coefficients. -/
theorem linearizationCoeff_legendre_nonneg (m n k : ℕ) :
    0 ≤ linearizationCoeff Polynomial.legendre degreeGradedBasis_legendre m n k := by
  rw [← linearCoeff_congr (degreeGradedBasis_unitGegenbauerPoly (lam := 1 / 2)
    (by norm_num) (by norm_num)) degreeGradedBasis_legendre unitGegenbauerPoly_half_eq_legendre]
  exact linearizationCoeff_unitGegenbauerPoly_nonneg (by norm_num) m n k

/-- Exact `ℓ¹`-normalization of Legendre linearization coefficients. -/
theorem sum_abs_linearizationCoeff_legendre (m n : ℕ) :
    ∑ k ∈ range (m + n + 1),
      |linearizationCoeff Polynomial.legendre degreeGradedBasis_legendre m n k| = 1 :=
  sum_abs_linearizationCoeff_eq_one degreeGradedBasis_legendre legendre_eval_one
    fun k _ ↦ linearizationCoeff_legendre_nonneg m n k

/-- Uniform bound `|(Polynomial.legendre n).eval p| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_legendre_le_one (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.legendre n).eval p| ≤ 1 := by
  rw [← unitGegenbauerPoly_half_eq_legendre]
  exact abs_eval_unitGegenbauerPoly_le_one (by norm_num) n hp

/-- Nonnegativity of `unitChebyshevU` linearization coefficients. -/
theorem linearizationCoeff_unitChebyshevU_nonneg (m n k : ℕ) :
    0 ≤ linearizationCoeff unitChebyshevU degreeGradedBasis_unitChebyshevU m n k := by
  rw [← linearCoeff_congr (degreeGradedBasis_unitGegenbauerPoly (lam := 1)
    (by norm_num) (by norm_num)) degreeGradedBasis_unitChebyshevU
    unitGegenbauerPoly_one_eq_unitChebyshevU]
  exact linearizationCoeff_unitGegenbauerPoly_nonneg zero_lt_one m n k

/-- Exact `ℓ¹`-normalization of `unitChebyshevU` linearization coefficients. -/
theorem sum_abs_linearizationCoeff_unitChebyshevU (m n : ℕ) :
    ∑ k ∈ range (m + n + 1),
      |linearizationCoeff unitChebyshevU degreeGradedBasis_unitChebyshevU m n k| = 1 :=
  sum_abs_linearizationCoeff_eq_one degreeGradedBasis_unitChebyshevU eval_one_unitChebyshevU
    fun k _ ↦ linearizationCoeff_unitChebyshevU_nonneg m n k

/-- Uniform bound `|(unitChebyshevU n).eval p| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_unitChebyshevU_le_one (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    |(unitChebyshevU n).eval p| ≤ 1 := by
  rw [← unitGegenbauerPoly_one_eq_unitChebyshevU]
  exact abs_eval_unitGegenbauerPoly_le_one zero_lt_one n hp

/-- Exact linearization coefficients of `monomialBasis`: `1` at `k = m + n` and `0` otherwise. -/
theorem linearizationCoeff_monomialBasis (m n k : ℕ) :
    linearizationCoeff monomialBasis degreeGradedBasis_monomialBasis m n k =
      if m + n = k then 1 else 0 := by
  by_cases hk : k ≤ m + n
  · refine linearizationCoeff_eq_of_mul_eq_sum degreeGradedBasis_monomialBasis
      (c := fun j ↦ if m + n = j then 1 else 0) ?_ hk
    rw [monomialBasis_def, monomialBasis_def, ← pow_add, sum_eq_single (m + n)]
    · simp [monomialBasis_def]
    · intro j _ hj; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]; simp
    · intro hmn; exact absurd (mem_range.mpr (Nat.lt_succ_self (m + n))) hmn
  · rw [linearizationCoeff_of_gt _ (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Nonnegativity of `monomialBasis` linearization coefficients. -/
theorem linearizationCoeff_monomialBasis_nonneg (m n k : ℕ) :
    0 ≤ linearizationCoeff monomialBasis degreeGradedBasis_monomialBasis m n k := by
  rw [linearizationCoeff_monomialBasis]; split_ifs <;> norm_num

/-- Exact `ℓ¹`-normalization of `monomialBasis` linearization coefficients. -/
theorem sum_abs_linearizationCoeff_monomialBasis (m n : ℕ) :
    ∑ k ∈ range (m + n + 1),
      |linearizationCoeff monomialBasis degreeGradedBasis_monomialBasis m n k| = 1 :=
  sum_abs_linearizationCoeff_eq_one degreeGradedBasis_monomialBasis eval_one_monomialBasis
    fun k _ ↦ linearizationCoeff_monomialBasis_nonneg m n k

/-- Uniform bound `|(monomialBasis n).eval p| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_monomialBasis_le_one (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    |(monomialBasis n).eval p| ≤ 1 := by
  rw [eval_monomialBasis, abs_pow]; exact pow_le_one₀ (abs_nonneg p) (abs_le.mpr ⟨hp.1, hp.2⟩)

/-- Exact linearization coefficients of `chebyshevTBasis` from
`T_m * T_n = (1 / 2) (T_{m + n} + T_{|m - n|})`. -/
theorem linearizationCoeff_chebyshevTBasis (m n k : ℕ) :
    linearizationCoeff chebyshevTBasis degreeGradedBasis_chebyshevTBasis m n k =
      (if m + n = k then (1 / 2 : ℝ) else 0) +
        (if Int.natAbs ((m : ℤ) - n) = k then (1 / 2 : ℝ) else 0) := by
  have hsub_le : Int.natAbs ((m : ℤ) - n) ≤ m + n := by omega
  by_cases hk : k ≤ m + n
  · refine linearizationCoeff_eq_of_mul_eq_sum degreeGradedBasis_chebyshevTBasis
      (c := fun j ↦ (if m + n = j then (1 / 2 : ℝ) else 0) +
        (if Int.natAbs ((m : ℤ) - n) = j then (1 / 2 : ℝ) else 0)) ?_ hk
    have hsingle : ∀ a ≤ m + n,
        ∑ j ∈ range (m + n + 1), C (if a = j then (1 / 2 : ℝ) else 0) * chebyshevTBasis j =
          C (1 / 2 : ℝ) * chebyshevTBasis a := fun a ha ↦ by
      rw [sum_eq_single a]
      · simp
      · intro j _ hj; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]; simp
      · intro ha'; exact absurd (mem_range.mpr (Nat.lt_succ_of_le ha)) ha'
    calc chebyshevTBasis m * chebyshevTBasis n
        = C (1 / 2 : ℝ) * chebyshevTBasis (m + n) +
            C (1 / 2 : ℝ) * chebyshevTBasis (Int.natAbs ((m : ℤ) - n)) := by
          simpa [chebyshevTBasis_def, smul_eq_C_mul, mul_add] using
            Polynomial.Chebyshev.T_mul_T_nat_real m n
      _ = _ := by
          rw [← hsingle (m + n) le_rfl, ← hsingle _ hsub_le, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by rw [← add_mul, ← C_add]
  · rw [linearizationCoeff_of_gt _ (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), add_zero]

/-- Nonnegativity of `chebyshevTBasis` linearization coefficients. -/
theorem linearizationCoeff_chebyshevTBasis_nonneg (m n k : ℕ) :
    0 ≤ linearizationCoeff chebyshevTBasis degreeGradedBasis_chebyshevTBasis m n k := by
  rw [linearizationCoeff_chebyshevTBasis]; split_ifs <;> norm_num

/-- Exact `ℓ¹`-normalization of `chebyshevTBasis` linearization coefficients. -/
theorem sum_abs_linearizationCoeff_chebyshevTBasis (m n : ℕ) :
    ∑ k ∈ range (m + n + 1),
      |linearizationCoeff chebyshevTBasis degreeGradedBasis_chebyshevTBasis m n k| = 1 :=
  sum_abs_linearizationCoeff_eq_one degreeGradedBasis_chebyshevTBasis eval_one_chebyshevTBasis
    fun k _ ↦ linearizationCoeff_chebyshevTBasis_nonneg m n k

/-- Uniform bound `|(chebyshevTBasis n).eval p| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_chebyshevTBasis_le_one (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebyshevTBasis n).eval p| ≤ 1 := by
  rw [chebyshevTBasis_def, Polynomial.Chebyshev.eval_T_eq_cos_arccos n hp]
  exact Real.abs_cos_le_one _

private lemma realPochhammer_half_mul_four_pow (j : ℕ) :
    realPochhammer (1 / 2) j * (4 : ℝ) ^ j = ((2 * j).choose j : ℝ) * (j.factorial : ℝ) := by
  have hprod : realPochhammer (1 / 2) j * (4 : ℝ) ^ j * (j.factorial : ℝ) =
      ((2 * j).factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [realPochhammer_succ, pow_succ, Nat.factorial_succ,
        show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      calc realPochhammer (1 / 2) i * (1 / 2 + (i : ℝ)) * ((4 : ℝ) ^ i * 4) *
            (((i : ℝ) + 1) * (i.factorial : ℝ))
          = (realPochhammer (1 / 2) i * (4 : ℝ) ^ i * (i.factorial : ℝ)) *
              ((2 * (i : ℝ) + 1 + 1) * (2 * (i : ℝ) + 1)) := by ring
        _ = _ := by rw [ih]; ring
  have hch : (((2 * j).choose j : ℝ) * (j.factorial : ℝ)) * (j.factorial : ℝ) =
      ((2 * j).factorial : ℝ) := by
    exact_mod_cast (two_mul j ▸ Nat.add_choose_mul_factorial_mul_factorial j j)
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero) (hprod.trans hch.symm)

/-- Adams's (1878) rational binomial formula for the Legendre linearization coefficient at
`k = m + n - 2 * r` for `r ≤ min m n`. -/
theorem linearizationCoeff_legendre_sub_two_mul {m n r : ℕ} (hr : r ≤ min m n) :
    linearizationCoeff Polynomial.legendre degreeGradedBasis_legendre m n (m + n - 2 * r) =
      (((2 * (m + n - 2 * r) + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) *
          ((2 * (m - r)).choose (m - r) : ℝ) * ((2 * (n - r)).choose (n - r) : ℝ)) /
        (((2 * (m + n - r) + 1 : ℕ) : ℝ) * ((2 * (m + n - r)).choose (m + n - r) : ℝ)) := by
  rw [← linearCoeff_congr (degreeGradedBasis_gegenbauerPoly (lam := 1 / 2)
      (by norm_num) (by norm_num)) degreeGradedBasis_legendre gegenbauerPoly_half_eq_legendre,
    linearizationCoeff_gegenbauerPoly_eq (by norm_num) (by norm_num)]
  have hp : m + n - 2 * r ≤ m + n ∧ Even (m + n - (m + n - 2 * r)) ∧
      (m + n - (m + n - 2 * r)) / 2 ≤ min m n :=
    ⟨by omega, by rw [show m + n - (m + n - 2 * r) = 2 * r by omega]; exact even_two_mul r,
      by omega⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, show (m + n - (m + n - 2 * r)) / 2 = r by omega,
    gegenbauerDougallCoeff_of_le (1 / 2) hr, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  obtain ⟨k, hk⟩ : ∃ k, m + n - 2 * r = k := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, m + n - r = s := ⟨_, rfl⟩
  obtain ⟨mr, hmr⟩ : ∃ mr, m - r = mr := ⟨_, rfl⟩
  obtain ⟨nr, hnr⟩ : ∃ nr, n - r = nr := ⟨_, rfl⟩
  rw [hk, hs, hmr, hnr]
  have hd1 := dougallDenom_ne_zero (lam := 1 / 2) (by norm_num) (by norm_num) s r mr nr k
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hd1
  have hd2 : ((2 * s + 1 : ℕ) : ℝ) * ((2 * s).choose s : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [div_eq_div_iff hd1 hd2, realPochhammer_one_left, realPochhammer_one_left]
  apply mul_right_cancel₀ (by positivity : (4 : ℝ) ^ s ≠ 0)
  have h4s : (4 : ℝ) ^ s = (4 : ℝ) ^ r * (4 : ℝ) ^ mr * (4 : ℝ) ^ nr := by
    rw [← pow_add, ← pow_add, show r + mr + nr = s by omega]
  calc (((k : ℝ) + 1 / 2) * realPochhammer (1 / 2) r * realPochhammer (1 / 2) mr *
        realPochhammer (1 / 2) nr * (s.factorial : ℝ) * (k.factorial : ℝ) *
        (((2 * s + 1 : ℕ) : ℝ) * ((2 * s).choose s : ℝ))) * (4 : ℝ) ^ s
      = ((k : ℝ) + 1 / 2) * (realPochhammer (1 / 2) r * (4 : ℝ) ^ r) *
          (realPochhammer (1 / 2) mr * (4 : ℝ) ^ mr) *
          (realPochhammer (1 / 2) nr * (4 : ℝ) ^ nr) * (s.factorial : ℝ) * (k.factorial : ℝ) *
          (((2 * s + 1 : ℕ) : ℝ) * ((2 * s).choose s : ℝ)) := by rw [h4s]; ring
    _ = (((2 * k + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) * ((2 * mr).choose mr : ℝ) *
          ((2 * nr).choose nr : ℝ)) * (((s : ℝ) + 1 / 2) * (r.factorial : ℝ) *
          (mr.factorial : ℝ) * (nr.factorial : ℝ) *
          (realPochhammer (1 / 2) s * (4 : ℝ) ^ s) * (k.factorial : ℝ)) := by
        rw [realPochhammer_half_mul_four_pow r, realPochhammer_half_mul_four_pow mr,
          realPochhammer_half_mul_four_pow nr, realPochhammer_half_mul_four_pow s]; push_cast
        generalize ((2 * r).choose r : ℝ) = br, ((2 * mr).choose mr : ℝ) = bmr,
          ((2 * nr).choose nr : ℝ) = bnr, ((2 * s).choose s : ℝ) = bs,
          (r.factorial : ℝ) = rf, (mr.factorial : ℝ) = mrf, (nr.factorial : ℝ) = nrf,
          (s.factorial : ℝ) = sf, (k.factorial : ℝ) = kf
        ring
    _ = _ := by ring

/-- Adams's explicit rational binomial formula for all Legendre linearization coefficients. -/
theorem linearizationCoeff_legendre_eq (m n k : ℕ) :
    linearizationCoeff Polynomial.legendre degreeGradedBasis_legendre m n k =
      if k ≤ m + n ∧ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n then
        let r := (m + n - k) / 2
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) *
            ((2 * (m - r)).choose (m - r) : ℝ) * ((2 * (n - r)).choose (n - r) : ℝ)) /
          (((2 * (m + n - r) + 1 : ℕ) : ℝ) * ((2 * (m + n - r)).choose (m + n - r) : ℝ))
      else 0 := by
  by_cases hp : k ≤ m + n ∧ Even (m + n - k) ∧ (m + n - k) / 2 ≤ min m n
  · have := Nat.even_iff.mp hp.2.1
    have hk : k = m + n - 2 * ((m + n - k) / 2) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    conv_lhs => rw [hk]
    rw [linearizationCoeff_legendre_sub_two_mul hp.2.2, ← hk]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ← linearCoeff_congr
      (degreeGradedBasis_gegenbauerPoly (lam := 1 / 2) (by norm_num) (by norm_num))
      degreeGradedBasis_legendre gegenbauerPoly_half_eq_legendre,
      linearizationCoeff_gegenbauerPoly_eq (by norm_num) (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h hp]

end ClassicalFamilies

/-! ### Section 2: Legendre `L²([-1, 1])` Orthogonality and `ℓ¹`-Series Uniqueness -/

section LegendreOrthogonality

/-- `L²([-1, 1])` orthogonality of distinct Legendre polynomials. -/
theorem integral_legendre_mul_legendre_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre n).eval x = 0 := by
  have h := integral_gegenbauerPoly_mul_eq_zero (lam := 1 / 2) (by norm_num) hmn
  rw [sub_self] at h
  simp only [Real.rpow_zero, one_mul, gegenbauerPoly_half_eq_legendre] at h
  exact h

/-- Exact `L²([-1, 1])` squared norm `∫_{-1}^1 P_n(x)^2 dx = 2 / (2n + 1)`. -/
theorem integral_legendre_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((legendre n).eval x) ^ 2 = 2 / (2 * (n : ℝ) + 1) := by
  have h := integral_gegenbauerPoly_sq (lam := 1 / 2) (by norm_num) n
  rw [sub_self, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  simp only [Real.rpow_zero, one_mul, gegenbauerPoly_half_eq_legendre,
    Real.Gamma_nat_eq_factorial, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le] at h
  rw [h]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hn2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Strict positivity of the Legendre `L²([-1, 1])` squared norm `∫_{-1}^1 P_n(x)^2 dx > 0`. -/
theorem integral_legendre_sq_pos (n : ℕ) :
    0 < ∫ x in (-1 : ℝ)..1, ((legendre n).eval x) ^ 2 := by
  rw [integral_legendre_sq]; positivity

/-- Absolute convergence of `∑ c_n P_n(p)` at every `p ∈ [-1, 1]` whenever `∑ |c_n| < ∞`. -/
theorem summable_mul_legendre_eval {c : ℕ → ℝ} (hc : Summable fun n ↦ |c n|) {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦ c n * (legendre n).eval p :=
  Summable.of_norm_bounded hc fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_legendre_le_one n hp)

/-- Global `ℓ¹`-uniqueness of Legendre series on `[-1, 1]`: if `∑ |c_n| < ∞` and
`∑' n, c_n P_n(p) = 0` for all `p ∈ [-1, 1]`, then `c n = 0` for every `n : ℕ`. -/
theorem eq_zero_of_tsum_legendre_eval_eq_zero {c : ℕ → ℝ} (hc : Summable fun n ↦ |c n|)
    (hsum : ∀ p ∈ Set.Icc (-1 : ℝ) 1, (∑' n : ℕ, c n * (legendre n).eval p) = 0) (n : ℕ) :
    c n = 0 := by
  have hdom : HasSum
      (fun k : ℕ ↦ ∫ x in (-1 : ℝ)..1, c k * (legendre k).eval x * (legendre n).eval x)
      (∫ x in (-1 : ℝ)..1, (0 : ℝ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ |c k|)
      (fun k ↦ ((continuous_const.mul (legendre k).continuous).mul
        (legendre n).continuous).aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun x hx ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ hc)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        exact ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_eval_legendre_le_one n hxIcc)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (abs_eval_legendre_le_one k hxIcc))
    · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        exact ⟨hx.1.le, hx.2⟩
      have hhas := (summable_mul_legendre_eval hc hxIcc).hasSum
      rw [hsum x hxIcc] at hhas
      simpa [zero_mul] using hhas.mul_right ((legendre n).eval x)
  rw [intervalIntegral.integral_zero] at hdom
  have hterm : ∀ k : ℕ,
      (∫ x in (-1 : ℝ)..1, c k * (legendre k).eval x * (legendre n).eval x) =
        if k = n then c n * ∫ x in (-1 : ℝ)..1, ((legendre n).eval x) ^ 2 else 0 := by
    intro k
    simp_rw [mul_assoc (c k), intervalIntegral.integral_const_mul]
    split_ifs with hkn
    · subst hkn; simp_rw [sq]
    · rw [integral_legendre_mul_legendre_of_ne hkn, mul_zero]
  simp_rw [hterm] at hdom
  have hprod : c n * ∫ x in (-1 : ℝ)..1, ((legendre n).eval x) ^ 2 = 0 :=
    (hasSum_ite_eq n (c n * ∫ x in (-1 : ℝ)..1, ((legendre n).eval x) ^ 2)).unique hdom
  exact (mul_eq_zero.mp hprod).resolve_right (integral_legendre_sq_pos n).ne'

end LegendreOrthogonality

/-! ### Section 3: Negative-Parameter Gegenbauer Counterexamples (`-1 / 2 < lam < 0`) -/

section NegativeParameterSharpness

private lemma eval_one_gegenbauerPoly_two (lam : ℝ) :
    (gegenbauerPoly ℝ lam 2).eval 1 = lam * (2 * lam + 1) := by
  rw [eval_one_gegenbauerPoly_eq_realPochhammer, realPochhammer_succ, realPochhammer_succ,
    realPochhammer_zero]
  norm_num [Nat.factorial]; ring

/-- Explicit quadratic formula for `unitGegenbauerPoly lam 2` (`-1 / 2 < lam`, `lam ≠ 0`). -/
theorem unitGegenbauerPoly_two_eq {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) :
    unitGegenbauerPoly lam 2 =
      C ((2 * (lam + 1)) / (2 * lam + 1)) * X ^ 2 - C (1 / (2 * lam + 1)) := by
  have h21 : 2 * lam + 1 ≠ 0 := by linarith
  have hC2 : gegenbauerPoly ℝ lam 2 = C (2 * lam * (lam + 1)) * X ^ 2 - C lam := by
    rw [gegenbauerPoly_add_two ℝ lam 0, gegenbauerPoly_one, gegenbauerPoly_zero]
    simp only [Nat.cast_zero, zero_add]
    rw [show 2 * (1 + lam) / 2 = 1 + lam by ring, show 2 * lam / 2 = lam by ring]
    simp only [map_add, map_mul, map_one, map_ofNat]; ring
  rw [unitGegenbauerPoly_def, eval_one_gegenbauerPoly_two, hC2, mul_sub, ← mul_assoc, ← C_mul,
    ← C_mul]
  congr 1
  · congr 2
    rw [eq_div_iff h21, inv_mul_eq_div, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hlam0 h21)]
    ring
  · congr 1
    rw [eq_div_iff h21, inv_mul_eq_div, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hlam0 h21)]
    ring

/-- Exact value of `linearizationCoeff (unitGegenbauerPoly lam) ... 2 2 2` (`-1 / 2 < lam`,
`lam ≠ 0`). -/
theorem linearizationCoeff_unitGegenbauerPoly_two_two_two {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam ≠ 0) :
    linearizationCoeff (unitGegenbauerPoly lam) (degreeGradedBasis_unitGegenbauerPoly hlam hlam0)
        2 2 2 = 4 * lam / ((2 * lam + 1) * (lam + 3)) := by
  have h := linearizationCoeff_unitGegenbauerPoly_sub_two_mul hlam hlam0
    (m := 2) (n := 2) (r := 1) (by omega)
  simp only [show 2 + 2 - 2 * 1 = 2 by omega] at h
  rw [h, gegenbauerDougallCoeff_of_le lam (by omega), eval_one_gegenbauerPoly_two,
    div_mul_eq_mul_div, div_div]
  have hd1 := mul_ne_zero (dougallDenom_ne_zero hlam hlam0 3 1 1 1 2)
    (mul_ne_zero (mul_ne_zero hlam0 (by linarith : 2 * lam + 1 ≠ 0))
      (mul_ne_zero hlam0 (by linarith : 2 * lam + 1 ≠ 0)))
  have hd2 : (2 * lam + 1) * (lam + 3) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  simp only [show 2 + 2 - 2 * 1 = 2 by omega, show 2 - 1 = 1 by omega,
    show 2 + 2 - 1 = 3 by omega]
  rw [div_eq_div_iff hd1 hd2]
  simp only [realPochhammer_succ, realPochhammer_zero]; norm_num [Nat.factorial]; ring

/-- Strict negativity of `linearizationCoeff (unitGegenbauerPoly lam) ... 2 2 2` for
`-1 / 2 < lam < 0`. -/
theorem linearizationCoeff_unitGegenbauerPoly_two_two_two_lt_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam_neg : lam < 0) :
    linearizationCoeff (unitGegenbauerPoly lam)
        (degreeGradedBasis_unitGegenbauerPoly hlam hlam_neg.ne) 2 2 2 < 0 := by
  rw [linearizationCoeff_unitGegenbauerPoly_two_two_two hlam hlam_neg.ne]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- Exact `ℓ¹` sum of `linearizationCoeff (unitGegenbauerPoly lam) ... 2 2 k` for
`-1 / 2 < lam < 0`. -/
theorem sum_abs_linearizationCoeff_unitGegenbauerPoly_two_two {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam_neg : lam < 0) :
    ∑ k ∈ range 5,
      |linearizationCoeff (unitGegenbauerPoly lam)
        (degreeGradedBasis_unitGegenbauerPoly hlam hlam_neg.ne) 2 2 k| =
      1 - 8 * lam / ((2 * lam + 1) * (lam + 3)) := by
  let hφ := degreeGradedBasis_unitGegenbauerPoly hlam hlam_neg.ne
  let c := linearizationCoeff (unitGegenbauerPoly lam) hφ 2 2
  have he2ne : lam * (2 * lam + 1) ≠ 0 := mul_ne_zero hlam_neg.ne (by linarith)
  have hc0 : 0 ≤ c 0 := by
    have h := linearizationCoeff_unitGegenbauerPoly_sub_two_mul hlam hlam_neg.ne
      (m := 2) (n := 2) (r := 2) (by omega)
    simp only [show 2 + 2 - 2 * 2 = 0 by omega] at h
    change 0 ≤ linearizationCoeff (unitGegenbauerPoly lam) hφ 2 2 0
    rw [h, gegenbauerDougallCoeff_of_le lam (by omega), eval_one_gegenbauerPoly_two,
      gegenbauerPoly_zero, eval_one, mul_one, div_div]
    simp only [show 2 + 2 - 2 * 2 = 0 by omega, show 2 + 2 - 2 = 2 by omega]
    have hd1 := mul_ne_zero (dougallDenom_ne_zero hlam hlam_neg.ne 2 2 0 0 0)
      (mul_ne_zero he2ne he2ne)
    have hd2 : (2 * lam + 1) * (lam + 2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    rw [show (((0 : ℕ) + lam) * realPochhammer lam 2 * realPochhammer lam 0 * realPochhammer lam 0 *
        realPochhammer (2 * lam) 2 * ((0 : ℕ).factorial : ℝ)) /
        ((((2 : ℕ) + lam) * ((2 : ℕ).factorial : ℝ) * ((0 : ℕ).factorial : ℝ) *
          ((0 : ℕ).factorial : ℝ) * realPochhammer lam 2 * realPochhammer (2 * lam) 0) *
          (lam * (2 * lam + 1) * (lam * (2 * lam + 1)))) =
        1 / ((2 * lam + 1) * (lam + 2)) by
      rw [div_eq_div_iff hd1 hd2]
      simp only [realPochhammer_succ, realPochhammer_zero]; norm_num [Nat.factorial]; ring]
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  have hc4 : 0 ≤ c 4 := by
    have h := linearizationCoeff_unitGegenbauerPoly_sub_two_mul hlam hlam_neg.ne
      (m := 2) (n := 2) (r := 0) (by omega)
    simp only [mul_zero, Nat.sub_zero] at h
    change 0 ≤ linearizationCoeff (unitGegenbauerPoly lam) hφ 2 2 4
    rw [h, gegenbauerDougallCoeff_of_le lam (by omega), eval_one_gegenbauerPoly_two,
      eval_one_gegenbauerPoly_eq_realPochhammer lam 4, div_mul_div_comm, div_div]
    simp only [mul_zero, Nat.sub_zero, show (2 : ℕ) + 2 = 4 by omega]
    have hd1 := mul_ne_zero (mul_ne_zero (dougallDenom_ne_zero hlam hlam_neg.ne 4 0 2 2 4)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4))) (mul_ne_zero he2ne he2ne)
    have hd2 : (2 * lam + 1) * (lam + 2) * (lam + 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
    rw [show (((4 : ℕ) + lam) * realPochhammer lam 0 * realPochhammer lam 2 * realPochhammer lam 2 *
        realPochhammer (2 * lam) 4 * ((4 : ℕ).factorial : ℝ) * realPochhammer (2 * lam) 4) /
        ((((4 : ℕ) + lam) * ((0 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ) *
          ((2 : ℕ).factorial : ℝ) * realPochhammer lam 4 * realPochhammer (2 * lam) 4 *
          ((4 : ℕ).factorial : ℝ)) * (lam * (2 * lam + 1) * (lam * (2 * lam + 1)))) =
        (lam + 1) ^ 2 * (2 * lam + 3) / ((2 * lam + 1) * (lam + 2) * (lam + 3)) by
      rw [div_eq_div_iff hd1 hd2]
      simp only [realPochhammer_succ, realPochhammer_zero]; norm_num [Nat.factorial]; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hc1 : c 1 = 0 := by
    change linearizationCoeff (unitGegenbauerPoly lam) hφ 2 2 1 = 0
    rw [linearizationCoeff_unitGegenbauerPoly_eq hlam hlam_neg.ne,
      ite_eq_right_iff.mpr fun h ↦ by have := Nat.even_iff.mp h.2.1; omega]
  have hc3 : c 3 = 0 := by
    change linearizationCoeff (unitGegenbauerPoly lam) hφ 2 2 3 = 0
    rw [linearizationCoeff_unitGegenbauerPoly_eq hlam hlam_neg.ne,
      ite_eq_right_iff.mpr fun h ↦ by have := Nat.even_iff.mp h.2.1; omega]
  have hc2_eq : c 2 = 4 * lam / ((2 * lam + 1) * (lam + 3)) :=
    linearizationCoeff_unitGegenbauerPoly_two_two_two hlam hlam_neg.ne
  have hc2_neg : c 2 < 0 :=
    linearizationCoeff_unitGegenbauerPoly_two_two_two_lt_zero hlam hlam_neg
  have hsum1 : ∑ k ∈ range 5, c k = 1 :=
    sum_linearizationCoeff_eq_one hφ (eval_one_unitGegenbauerPoly hlam hlam_neg.ne) 2 2
  rw [show range 5 = {0, 1, 2, 3, 4} by decide] at hsum1 ⊢
  simp only [sum_insert, mem_insert, mem_singleton, zero_ne_one,
    Nat.reduceEqDiff, not_false_eq_true, or_self, sum_singleton] at hsum1 ⊢
  change |c 0| + (|c 1| + (|c 2| + (|c 3| + |c 4|))) = _
  rw [abs_of_nonneg hc0, hc1, abs_zero, abs_of_neg hc2_neg, hc3, abs_zero, abs_of_nonneg hc4]
  rw [hc1, hc3] at hsum1
  linear_combination hsum1 - 2 * hc2_eq

/-- Failure of `ℓ¹`-contractivity for negative-parameter unit-normalized Gegenbauer polynomials
(`-1 / 2 < lam < 0`). -/
theorem one_lt_sum_abs_linearizationCoeff_unitGegenbauerPoly_two_two {lam : ℝ}
    (hlam : -1 / 2 < lam) (hlam_neg : lam < 0) :
    1 < ∑ k ∈ range 5,
      |linearizationCoeff (unitGegenbauerPoly lam)
        (degreeGradedBasis_unitGegenbauerPoly hlam hlam_neg.ne) 2 2 k| := by
  rw [sum_abs_linearizationCoeff_unitGegenbauerPoly_two_two hlam hlam_neg]
  linarith [div_neg_of_neg_of_pos (by linarith : 8 * lam < 0)
    (mul_pos (by linarith : 0 < 2 * lam + 1) (by linarith : 0 < lam + 3))]

/-- Evaluation at `0`: `|(unitGegenbauerPoly lam 2).eval 0| = 1 / (2 * lam + 1)` (`-1 / 2 < lam`,
`lam ≠ 0`). -/
theorem abs_eval_zero_unitGegenbauerPoly_two {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) :
    |(unitGegenbauerPoly lam 2).eval 0| = 1 / (2 * lam + 1) := by
  rw [unitGegenbauerPoly_two_eq hlam hlam0]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, zero_pow two_ne_zero, mul_zero, zero_sub,
    abs_neg]
  exact abs_of_pos (div_pos one_pos (by linarith))

/-- Failure of the uniform `[-1, 1]` bound `|φ_n(p)| ≤ 1` at `p = 0 ∈ [-1, 1]` for every
`-1 / 2 < lam < 0`. -/
theorem one_lt_abs_eval_zero_unitGegenbauerPoly_two {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam_neg : lam < 0) : 1 < |(unitGegenbauerPoly lam 2).eval 0| := by
  rw [abs_eval_zero_unitGegenbauerPoly_two hlam hlam_neg.ne, lt_div_iff₀ (by linarith)]; linarith

end NegativeParameterSharpness

end Polynomial
