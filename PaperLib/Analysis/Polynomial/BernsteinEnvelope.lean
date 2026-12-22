module

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import TauCeti.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Bernstein Matrix Conversion, Cargo–Shisha Enclosures, and Legendre-to-Bernstein Transfer

Real Rodrigues' formula for classical Legendre polynomials `Polynomial.legendre`, monomial basis
and derivative vectors, the lower-triangular monomial-to-Bernstein conversion matrix
`Polynomial.monomialToBernsteinMatrix`, the Cargo–Shisha convex hull enclosure and sharp endpoint
attainment characterization on `[0, 1]`, the binomial affine-shift matrix
`Polynomial.affineUnitToSymmMatrix` mapping `[0, 1]` to `[-1, 1]`, the Legendre coefficient matrix
`Polynomial.legendreCoeffMatrix`, and the composite Legendre-to-Bernstein transfer matrix
`Polynomial.legendreToBernsteinMatrix` with its convex safety envelope theorem on `[-1, 1]`.

## Main declarations

- `Polynomial.rodrigues_legendre_real`, `Polynomial.legendre_eq_rodrigues_real`,
  `Polynomial.legendre_eval_eq_iteratedDeriv_rodrigues`, `Polynomial.leadingCoeff_legendre_real`,
  `Polynomial.leadingCoeff_legendre_real_pos`: real Rodrigues' formula and leading coefficient for
  classical Legendre polynomials.
- `Polynomial.monomialVec`, `Polynomial.monomialDerivVec`,
  `Polynomial.hasDerivAt_monomialVec_apply`, `Polynomial.hasDerivAt_dotProduct_monomialVec`,
  `Polynomial.contDiff_dotProduct_monomialVec`: monomial basis and derivative vectors and
  smoothness of monomial expansions.
- `Polynomial.monomialToBernsteinMatrix`, `Polynomial.monomialToBernsteinMatrix_eq_zero_of_lt`,
  `Polynomial.monomialToBernsteinMatrix_diag`, `Polynomial.det_monomialToBernsteinMatrix`,
  `Polynomial.det_monomialToBernsteinMatrix_pos`, `Polynomial.isUnit_monomialToBernsteinMatrix`,
  `Polynomial.dotProduct_monomialVec_eq_sum_bernstein`,
  `Polynomial.monomialToBernsteinMatrix_mulVec_zero`,
  `Polynomial.monomialToBernsteinMatrix_mulVec_last`,
  `Polynomial.monomialToBernsteinMatrix_mulVec_zero_eq_eval`,
  `Polynomial.monomialToBernsteinMatrix_mulVec_last_eq_eval`: monomial-to-Bernstein conversion
  matrix, determinant, invertibility, and endpoint evaluations.
- `Polynomial.sum_bernstein_eval_eq_one`, `Polynomial.inf'_le_dotProduct_monomialVec_of_mem_Icc`,
  `Polynomial.dotProduct_monomialVec_le_sup'_of_mem_Icc`,
  `Polynomial.dotProduct_monomialVec_mem_convexHull_bernstein`,
  `Polynomial.inf'_bernstein_le_sInf_image`, `Polynomial.sSup_image_le_sup'_bernstein`,
  `Polynomial.sInf_image_eq_inf'_bernstein_iff`, `Polynomial.sSup_image_eq_sup'_bernstein_iff`,
  `Polynomial.sInf_image_eq_bernstein_zero_of_inf'_eq`,
  `Polynomial.sSup_image_eq_bernstein_last_of_sup'_eq`: Cargo–Shisha convex hull enclosure and
  sharp endpoint exactness characterization on `[0, 1]`.
- `Polynomial.affineUnitToSymmMatrix`, `Polynomial.affineUnitToSymmMatrix_eq_zero_of_lt`,
  `Polynomial.affineUnitToSymmMatrix_diag`, `Polynomial.det_affineUnitToSymmMatrix`,
  `Polynomial.det_affineUnitToSymmMatrix_pos`, `Polynomial.isUnit_affineUnitToSymmMatrix`,
  `Polynomial.monomialVec_two_mul_sub_one`: binomial affine-shift matrix from `[0, 1]` to `[-1, 1]`.
- `Polynomial.legendreCoeffMatrix`, `Polynomial.legendreCoeffMatrix_eq_zero_of_lt`,
  `Polynomial.legendreCoeffMatrix_diag_pos`, `Polynomial.det_legendreCoeffMatrix_pos`,
  `Polynomial.isUnit_legendreCoeffMatrix`, `Polynomial.sum_mul_legendre_eval_eq_dotProduct`,
  `Polynomial.hasDerivAt_sum_mul_legendre_eval`: Legendre monomial-coefficient matrix and
  derivative representation.
- `Polynomial.legendreToBernsteinMatrix`, `Polynomial.det_legendreToBernsteinMatrix_pos`,
  `Polynomial.isUnit_legendreToBernsteinMatrix`, `Polynomial.sum_mul_legendre_eval_two_mul_sub_one`,
  `Polynomial.sum_mul_legendre_eval_eq_bernstein`,
  `Polynomial.legendreToBernsteinMatrix_mulVec_zero`,
  `Polynomial.legendreToBernsteinMatrix_mulVec_last`,
  `Polynomial.inf'_le_sum_mul_legendre_eval_of_mem_Icc`,
  `Polynomial.sum_mul_legendre_eval_le_sup'_of_mem_Icc`,
  `Polynomial.sum_mul_legendre_eval_mem_convexHull_of_mem_Icc`,
  `Polynomial.box_bounds_of_legendreToBernstein_box`,
  `Polynomial.convex_setOf_legendreToBernstein_box`,
  `Polynomial.sInf_image_legendre_eq_inf'_iff`, `Polynomial.sSup_image_legendre_eq_sup'_iff`:
  Legendre-to-Bernstein basis transfer and convex safety envelope theorem on `[-1, 1]`.
- `Polynomial.legendreToBernsteinMatrix_one_mulVec_witness`,
  `Polynomial.sInf_image_legendre_one_witness`, `Polynomial.sSup_image_legendre_one_witness`,
  `Polynomial.legendreToBernsteinMatrix_two_mulVec_witness`,
  `Polynomial.inf'_bernstein_lt_sInf_image_legendre_two_witness`: concrete exactness and strict
  interior conservatism witnesses.

## References

* Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, Tong Duy Son, *Safety
  Envelope for Orthogonal Collocation Methods in Embedded Optimal Control*, arXiv:2211.14853
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped Nat

namespace Polynomial

section RealRodrigues

private lemma iterate_derivative_comp_linear {R : Type*} [CommRing R] (p : R[X]) (a b : R)
    (k : ℕ) :
    derivative^[k] (p.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' derivative k, ih, derivative_C_mul, derivative_comp,
      derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero,
      Function.iterate_succ_apply' derivative k, pow_succ, C_mul]
    ring

/-- Real Rodrigues' formula in $\mathbb{R}[X]$:
$2^n n!\, P_n(X) = \frac{\mathrm{d}^n}{\mathrm{d}X^n}\bigl((X^2 - 1)^n\bigr)$. -/
theorem rodrigues_legendre_real (n : ℕ) :
    C (2 ^ n * (n ! : ℝ)) * legendre n = derivative^[n] ((X ^ 2 - 1) ^ n) := by
  set q : ℝ[X] := C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ)
  have hq : C (1 / 2 : ℝ) * (1 - X) = q := by
    dsimp only [q]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, C_neg]
    ring
  have hmap := congrArg (Polynomial.map (algebraMap ℤ ℝ)) (factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X] at hmap
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp q) hmap
  simp only [mul_comp, natCast_comp] at hcomp
  have hleg : legendre n = ((shiftedLegendre n).map (algebraMap ℤ ℝ)).comp q := by
    rw [legendre_def, hq]
  have hiter := iterate_derivative_comp_linear (X ^ n * (1 - X) ^ n : ℝ[X]) (-1 / 2 : ℝ)
    (1 / 2 : ℝ) n
  have harg : (X ^ n * (1 - X) ^ n : ℝ[X]).comp q = C ((-1 / 4 : ℝ) ^ n) * (X ^ 2 - 1) ^ n := by
    rw [mul_comp, pow_comp, pow_comp, sub_comp, one_comp, X_comp, ← mul_pow]
    have hquad : q * (1 - q) = C (-1 / 4 : ℝ) * (X ^ 2 - 1) := by
      apply Polynomial.funext; intro t
      simp only [q, eval_mul, eval_sub, eval_add, eval_one, eval_C, eval_X, eval_pow]
      ring
    rw [hquad, mul_pow, ← C_pow]
  rw [harg, iterate_derivative_C_mul] at hiter
  have hcoeff1 : C ((-2 : ℝ) ^ n) * C ((-1 / 2 : ℝ) ^ n) = (1 : ℝ[X]) := by
    rw [← C_mul, ← mul_pow]; norm_num
  have hcoeff2 : C ((-2 : ℝ) ^ n) * C ((-1 / 4 : ℝ) ^ n) = C ((1 / 2 : ℝ) ^ n) := by
    rw [← C_mul, ← mul_pow]; congr 2; norm_num
  have hmul : ((derivative^[n] (X ^ n * (1 - X) ^ n : ℝ[X])).comp q) =
      C ((1 / 2 : ℝ) ^ n) * derivative^[n] ((X ^ 2 - 1) ^ n) := by
    have := congrArg (C ((-2 : ℝ) ^ n) * ·) hiter.symm
    rwa [← mul_assoc, hcoeff1, one_mul, ← mul_assoc, hcoeff2] at this
  have hcoeff3 : C ((2 : ℝ) ^ n) * C ((1 / 2 : ℝ) ^ n) = (1 : ℝ[X]) := by
    rw [← C_mul, ← mul_pow]; norm_num
  calc
    C ((2 : ℝ) ^ n * (n ! : ℝ)) * legendre n
      = C ((2 : ℝ) ^ n) * ((n ! : ℝ[X]) *
          ((shiftedLegendre n).map (algebraMap ℤ ℝ)).comp q) := by
        rw [hleg, C_mul, mul_assoc, map_natCast]
    _ = C ((2 : ℝ) ^ n) * (C ((1 / 2 : ℝ) ^ n) * derivative^[n] ((X ^ 2 - 1) ^ n)) := by
        rw [hcomp, hmul]
    _ = derivative^[n] ((X ^ 2 - 1) ^ n) := by
        rw [← mul_assoc, hcoeff3, one_mul]

/-- Normalized real Rodrigues' formula:
$P_n(X) = (2^n n!)^{-1} \frac{\mathrm{d}^n}{\mathrm{d}X^n}\bigl((X^2 - 1)^n\bigr)$. -/
theorem legendre_eq_rodrigues_real (n : ℕ) :
    legendre n = C ((2 ^ n * (n ! : ℝ))⁻¹) * derivative^[n] ((X ^ 2 - 1) ^ n) := by
  have hne : (2 : ℝ) ^ n * (n ! : ℝ) ≠ 0 := by positivity
  rw [← rodrigues_legendre_real n, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]

/-- Pointwise analytic Rodrigues' formula:
$P_n(\tau) = (2^n n!)^{-1} \frac{\mathrm{d}^n}{\mathrm{d}t^n}((t^2 - 1)^n)\big|_{t=\tau}$. -/
theorem legendre_eval_eq_iteratedDeriv_rodrigues (n : ℕ) (τ : ℝ) :
    (legendre n).eval τ =
      (2 ^ n * (n ! : ℝ))⁻¹ * iteratedDeriv n (fun t : ℝ ↦ (t ^ 2 - 1) ^ n) τ := by
  have hfun : (fun t : ℝ ↦ (t ^ 2 - 1) ^ n) = fun t : ℝ ↦ ((X ^ 2 - 1) ^ n : ℝ[X]).eval t := by
    ext t; simp
  rw [hfun, Polynomial.iteratedDeriv]
  have h := congrArg (eval τ) (legendre_eq_rodrigues_real n)
  simpa [eval_mul, eval_C] using h

/-- Exact leading coefficient of the classical Legendre polynomial:
$\mathrm{lc}(P_n) = \binom{2n}{n} / 2^n$. -/
theorem leadingCoeff_legendre_real (n : ℕ) :
    (legendre n).leadingCoeff = ((2 * n).choose n : ℝ) / 2 ^ n := by
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hfacne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff n) (rodrigues_legendre_real n)
  have hlc : (legendre n).coeff n = (legendre n).leadingCoeff := by
    rw [leadingCoeff, natDegree_legendre]
  rw [coeff_C_mul, hlc, coeff_iterate_derivative] at hcoeff
  have hmonic1 : (X ^ 2 - 1 : ℝ[X]).Monic := monic_X_pow_sub_C 1 (by norm_num : 2 ≠ 0)
  have hmonic : ((X ^ 2 - 1 : ℝ[X]) ^ n).Monic := hmonic1.pow n
  have hdeg : ((X ^ 2 - 1 : ℝ[X]) ^ n).natDegree = 2 * n := by
    rw [hmonic1.natDegree_pow, ← C_1, natDegree_X_pow_sub_C, mul_comm]
  have htop : ((X ^ 2 - 1 : ℝ[X]) ^ n).coeff (n + n) = 1 := by
    rw [show n + n = 2 * n by omega, ← hdeg, coeff_natDegree, hmonic.leadingCoeff]
  rw [htop, nsmul_eq_mul, mul_one, Nat.descFactorial_eq_factorial_mul_choose,
    show n + n = 2 * n by omega] at hcoeff
  push_cast at hcoeff
  have hstep : (2 : ℝ) ^ n * (legendre n).leadingCoeff = ((2 * n).choose n : ℝ) := by
    apply mul_right_cancel₀ hfacne
    linarith
  exact eq_div_of_mul_eq h2ne (by linarith)

/-- Strict positivity of the leading coefficient of `Polynomial.legendre n`. -/
theorem leadingCoeff_legendre_real_pos (n : ℕ) : 0 < (legendre n).leadingCoeff := by
  rw [leadingCoeff_legendre_real]
  have hch : (0 : ℝ) < ((2 * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

end RealRodrigues

section MonomialVectors

/-- Monomial basis column vector $(1, \tau, \dots, \tau^M) \in \mathbb{R}^{M + 1}$. -/
def monomialVec (M : ℕ) (τ : ℝ) : Fin (M + 1) → ℝ :=
  fun k ↦ τ ^ (k : ℕ)

/-- Definitional unfolding of `Polynomial.monomialVec`. -/
lemma monomialVec_def (M : ℕ) (τ : ℝ) :
    monomialVec M τ = fun k : Fin (M + 1) ↦ τ ^ (k : ℕ) := rfl

/-- Coordinate evaluation of `Polynomial.monomialVec`. -/
@[simp, grind =]
lemma monomialVec_apply (M : ℕ) (τ : ℝ) (k : Fin (M + 1)) :
    monomialVec M τ k = τ ^ (k : ℕ) := rfl

/-- Derivative vector $(0, 1, 2\tau, \dots, M \tau^{M - 1}) \in \mathbb{R}^{M + 1}$ of
`Polynomial.monomialVec`. -/
def monomialDerivVec (M : ℕ) (τ : ℝ) : Fin (M + 1) → ℝ :=
  fun k ↦ ((k : ℕ) : ℝ) * τ ^ ((k : ℕ) - 1)

/-- Definitional unfolding of `Polynomial.monomialDerivVec`. -/
lemma monomialDerivVec_def (M : ℕ) (τ : ℝ) :
    monomialDerivVec M τ = fun k : Fin (M + 1) ↦ ((k : ℕ) : ℝ) * τ ^ ((k : ℕ) - 1) := rfl

/-- Coordinate evaluation of `Polynomial.monomialDerivVec`. -/
@[simp, grind =]
lemma monomialDerivVec_apply (M : ℕ) (τ : ℝ) (k : Fin (M + 1)) :
    monomialDerivVec M τ k = ((k : ℕ) : ℝ) * τ ^ ((k : ℕ) - 1) := rfl

/-- Componentwise derivative of `Polynomial.monomialVec`. -/
theorem hasDerivAt_monomialVec_apply (M : ℕ) (k : Fin (M + 1)) (τ : ℝ) :
    HasDerivAt (fun t ↦ monomialVec M t k) (monomialDerivVec M τ k) τ := by
  simpa [monomialVec_apply, monomialDerivVec_apply] using hasDerivAt_pow (k : ℕ) τ

/-- Derivative of a linear combination $t \mapsto c \cdot \Phi_M(t)$ of monomials. -/
theorem hasDerivAt_dotProduct_monomialVec (M : ℕ) (c : Fin (M + 1) → ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ c ⬝ᵥ monomialVec M t) (c ⬝ᵥ monomialDerivVec M τ) τ := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_monomialVec_apply M k τ).const_mul (c k)

/-- Every finite monomial linear combination $t \mapsto c \cdot \Phi_M(t)$ is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_dotProduct_monomialVec (M : ℕ) (c : Fin (M + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ c ⬝ᵥ monomialVec M t) := by
  simp only [dotProduct, monomialVec_apply]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow (k : ℕ))

end MonomialVectors

section BernsteinMatrixAndCargoShisha

/-- Lower-triangular monomial-to-Bernstein conversion matrix $T_M \in \mathbb{R}^{(M+1)\times(M+1)}$
with entries $(T_M)_{j, k} = \binom{j}{k} / \binom{M}{k}$. -/
def monomialToBernsteinMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun j k ↦ ((j : ℕ).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)

/-- Definitional unfolding of `Polynomial.monomialToBernsteinMatrix`. -/
lemma monomialToBernsteinMatrix_def (M : ℕ) :
    monomialToBernsteinMatrix M =
      Matrix.of fun j k : Fin (M + 1) ↦
        ((j : ℕ).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ) := rfl

/-- Entry formula for `Polynomial.monomialToBernsteinMatrix`. -/
@[simp, grind =]
lemma monomialToBernsteinMatrix_apply (M : ℕ) (j k : Fin (M + 1)) :
    monomialToBernsteinMatrix M j k = ((j : ℕ).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ) := rfl

/-- Strictly upper entries of `Polynomial.monomialToBernsteinMatrix M` vanish. -/
theorem monomialToBernsteinMatrix_eq_zero_of_lt {M : ℕ} {j k : Fin (M + 1)} (h : j < k) :
    monomialToBernsteinMatrix M j k = 0 := by
  simp [monomialToBernsteinMatrix_apply, Nat.choose_eq_zero_of_lt h]

/-- Diagonal entries of `Polynomial.monomialToBernsteinMatrix M` equal $\binom{M}{j}^{-1}$. -/
@[grind =]
theorem monomialToBernsteinMatrix_diag (M : ℕ) (j : Fin (M + 1)) :
    monomialToBernsteinMatrix M j j = (M.choose (j : ℕ) : ℝ)⁻¹ := by
  simp [monomialToBernsteinMatrix_apply]

/-- Determinant of `Polynomial.monomialToBernsteinMatrix M`:
$\det(T_M) = \prod_{j = 0}^M \binom{M}{j}^{-1}$. -/
theorem det_monomialToBernsteinMatrix (M : ℕ) :
    (monomialToBernsteinMatrix M).det = ∏ j : Fin (M + 1), (M.choose (j : ℕ) : ℝ)⁻¹ := by
  have hlt : (monomialToBernsteinMatrix M).IsLowerTriangular := fun j k h ↦
    monomialToBernsteinMatrix_eq_zero_of_lt h
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_congr rfl fun j _ ↦ monomialToBernsteinMatrix_diag M j

/-- Positivity of the determinant of `Polynomial.monomialToBernsteinMatrix M`. -/
theorem det_monomialToBernsteinMatrix_pos (M : ℕ) :
    0 < (monomialToBernsteinMatrix M).det := by
  rw [det_monomialToBernsteinMatrix]
  refine Finset.prod_pos fun j _ ↦ inv_pos.mpr ?_
  exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))

/-- Invertibility of `Polynomial.monomialToBernsteinMatrix M`. -/
theorem isUnit_monomialToBernsteinMatrix (M : ℕ) :
    IsUnit (monomialToBernsteinMatrix M) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_monomialToBernsteinMatrix_pos M).ne'.isUnit

private lemma pow_eq_sum_bernstein_eval (M : ℕ) (k : Fin (M + 1)) (t : ℝ) :
    t ^ (k : ℕ) = ∑ j : Fin (M + 1),
      monomialToBernsteinMatrix M j k * (bernsteinPolynomial ℝ M j).eval t := by
  have hkM : (k : ℕ) ≤ M := Nat.lt_succ_iff.mp k.isLt
  have hbin : t ^ (k : ℕ) = t ^ (k : ℕ) * (t + (1 - t)) ^ (M - (k : ℕ)) := by simp
  rw [hbin, add_pow, Finset.mul_sum]
  simp_rw [monomialToBernsteinMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (((j.choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) *
      (bernsteinPolynomial ℝ M j).eval t))]
  have hsplit : ∑ j ∈ Finset.range (M + 1),
      ((j.choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) *
        (bernsteinPolynomial ℝ M j).eval t =
      ∑ r ∈ Finset.range (M - (k : ℕ) + 1),
        (((k + r).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) *
          (bernsteinPolynomial ℝ M (k + r)).eval t := by
    have hsub : ∑ j ∈ Finset.Ico (k : ℕ) (M + 1),
        ((j.choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) *
          (bernsteinPolynomial ℝ M j).eval t =
        ∑ j ∈ Finset.range (M + 1),
          ((j.choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) *
            (bernsteinPolynomial ℝ M j).eval t := by
      refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        fun j hj hnot ↦ ?_
      have hjlt : j < (k : ℕ) := by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hjlt]
    rw [← hsub]
    refine Finset.sum_bij (fun j _ ↦ j - (k : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := Finset.mem_Ico.mp hj₁
        have h2 := Finset.mem_Ico.mp hj₂
        omega)
      (fun r hr ↦ ⟨(k : ℕ) + r, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
        have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel_left _ _⟩)
      fun j hj ↦ by
        have h1 := Finset.mem_Ico.mp hj
        rw [Nat.add_sub_cancel' h1.1]
  rw [hsplit]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r ≤ M - (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hMk_ne : (M.choose (k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkM).ne'
  have hchoose_nat : M.choose ((k : ℕ) + r) * ((k : ℕ) + r).choose (k : ℕ) =
      M.choose (k : ℕ) * (M - (k : ℕ)).choose r := by
    have h1 := Nat.choose_mul (n := M) (k := (k : ℕ) + r) (s := (k : ℕ)) (Nat.le_add_right _ _)
    simpa [Nat.add_sub_cancel_left, Nat.choose_symm_add] using h1
  have hchoose_real : (M.choose ((k : ℕ) + r) : ℝ) * (((k : ℕ) + r).choose (k : ℕ) : ℝ) =
      (M.choose (k : ℕ) : ℝ) * ((M - (k : ℕ)).choose r : ℝ) := by
    exact_mod_cast hchoose_nat
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  have hpow1 : t ^ (k : ℕ) * t ^ r = t ^ ((k : ℕ) + r) := (pow_add t (k : ℕ) r).symm
  have hsub_eq : M - ((k : ℕ) + r) = M - (k : ℕ) - r := by omega
  rw [hsub_eq]
  field_simp [hMk_ne]
  linear_combination
    t ^ (k : ℕ) * t ^ r * (1 - t) ^ (M - (k : ℕ) - r) * hchoose_real.symm +
    ↑(M.choose ((k : ℕ) + r)) * ↑(((k : ℕ) + r).choose (k : ℕ)) *
      (1 - t) ^ (M - (k : ℕ) - r) * hpow1

/-- Exact monomial-to-Bernstein representation:
$a \cdot \Phi_M(t) = \sum_{j = 0}^M (T_M a)_j\, b_{M, j}(t)$. -/
theorem dotProduct_monomialVec_eq_sum_bernstein (M : ℕ) (a : Fin (M + 1) → ℝ) (t : ℝ) :
    a ⬝ᵥ monomialVec M t =
      ∑ j : Fin (M + 1), (monomialToBernsteinMatrix M *ᵥ a) j *
        (bernsteinPolynomial ℝ M j).eval t := by
  calc
    a ⬝ᵥ monomialVec M t
      = ∑ k : Fin (M + 1), a k *
          (∑ j : Fin (M + 1),
            monomialToBernsteinMatrix M j k * (bernsteinPolynomial ℝ M j).eval t) := by
        simp only [dotProduct, monomialVec_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_eq_sum_bernstein_eval M k t]
    _ = ∑ k : Fin (M + 1), ∑ j : Fin (M + 1),
          a k * (monomialToBernsteinMatrix M j k * (bernsteinPolynomial ℝ M j).eval t) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin (M + 1), ∑ k : Fin (M + 1),
          (monomialToBernsteinMatrix M j k * a k) * (bernsteinPolynomial ℝ M j).eval t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin (M + 1), (monomialToBernsteinMatrix M *ᵥ a) j *
          (bernsteinPolynomial ℝ M j).eval t := by
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_mul, Matrix.mulVec, dotProduct]

/-- Partition-of-unity evaluation identity $\sum_{j = 0}^M b_{M, j}(t) = 1$ indexed by
`Fin (M + 1)`. -/
theorem sum_bernstein_eval_eq_one (M : ℕ) (t : ℝ) :
    ∑ j : Fin (M + 1), (bernsteinPolynomial ℝ M j).eval t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (bernsteinPolynomial ℝ M j).eval t),
    ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- First Bernstein coefficient equals the constant monomial coefficient: $(T_M a)_0 = a_0$. -/
@[simp, grind =]
theorem monomialToBernsteinMatrix_mulVec_zero (M : ℕ) (a : Fin (M + 1) → ℝ) :
    (monomialToBernsteinMatrix M *ᵥ a) 0 = a 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (M + 1))]
  · simp [monomialToBernsteinMatrix_apply]
  · intro k _ hk
    have hlt : (0 : Fin (M + 1)) < k := Fin.pos_iff_ne_zero.mpr hk
    rw [monomialToBernsteinMatrix_eq_zero_of_lt hlt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Last Bernstein coefficient equals the sum of monomial coefficients:
$(T_M a)_M = \sum_{k = 0}^M a_k$. -/
@[simp, grind =]
theorem monomialToBernsteinMatrix_mulVec_last (M : ℕ) (a : Fin (M + 1) → ℝ) :
    (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M) = ∑ k : Fin (M + 1), a k := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : (M.choose (k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
  simp [monomialToBernsteinMatrix_apply, div_self hpos]

/-- Left-endpoint interpolation: $(T_M a)_0 = a \cdot \Phi_M(0)$. -/
theorem monomialToBernsteinMatrix_mulVec_zero_eq_eval (M : ℕ) (a : Fin (M + 1) → ℝ) :
    (monomialToBernsteinMatrix M *ᵥ a) 0 = a ⬝ᵥ monomialVec M 0 := by
  rw [dotProduct_monomialVec_eq_sum_bernstein, Finset.sum_eq_single (0 : Fin (M + 1))]
  · simp [bernsteinPolynomial.eval_at_0]
  · intro j _ hj
    simp [bernsteinPolynomial.eval_at_0, Fin.val_eq_zero_iff.not.mpr hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right-endpoint interpolation: $(T_M a)_M = a \cdot \Phi_M(1)$. -/
theorem monomialToBernsteinMatrix_mulVec_last_eq_eval (M : ℕ) (a : Fin (M + 1) → ℝ) :
    (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M) = a ⬝ᵥ monomialVec M 1 := by
  rw [dotProduct_monomialVec_eq_sum_bernstein, Finset.sum_eq_single (Fin.last M)]
  · simp [bernsteinPolynomial.eval_at_1]
  · intro j _ hj
    have hne : (j : ℕ) ≠ M := fun h ↦ hj (Fin.ext h)
    simp [bernsteinPolynomial.eval_at_1, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Cargo–Shisha lower enclosure on $[0, 1]$:
$\min_j (T_M a)_j \le a \cdot \Phi_M(t)$ for all $t \in [0, 1]$. -/
theorem inf'_le_dotProduct_monomialVec_of_mem_Icc (M : ℕ) (a : Fin (M + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) ≤
      a ⬝ᵥ monomialVec M t := by
  rw [dotProduct_monomialVec_eq_sum_bernstein]
  set m := Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a)
  calc
    m = m * ∑ j : Fin (M + 1), (bernsteinPolynomial ℝ M j).eval t := by
      rw [sum_bernstein_eval_eq_one, mul_one]
    _ = ∑ j : Fin (M + 1), m * (bernsteinPolynomial ℝ M j).eval t := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin (M + 1), (monomialToBernsteinMatrix M *ᵥ a) j *
          (bernsteinPolynomial ℝ M j).eval t :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le (monomialToBernsteinMatrix M *ᵥ a) (Finset.mem_univ j))
        (bernsteinPolynomial_eval_nonneg ht.1 ht.2)

/-- Cargo–Shisha upper enclosure on $[0, 1]$:
$a \cdot \Phi_M(t) \le \max_j (T_M a)_j$ for all $t \in [0, 1]$. -/
theorem dotProduct_monomialVec_le_sup'_of_mem_Icc (M : ℕ) (a : Fin (M + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a ⬝ᵥ monomialVec M t ≤
      Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) := by
  rw [dotProduct_monomialVec_eq_sum_bernstein]
  set u := Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a)
  calc
    ∑ j : Fin (M + 1), (monomialToBernsteinMatrix M *ᵥ a) j *
        (bernsteinPolynomial ℝ M j).eval t
      ≤ ∑ j : Fin (M + 1), u * (bernsteinPolynomial ℝ M j).eval t :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' (monomialToBernsteinMatrix M *ᵥ a) (Finset.mem_univ j))
        (bernsteinPolynomial_eval_nonneg ht.1 ht.2)
    _ = u * ∑ j : Fin (M + 1), (bernsteinPolynomial ℝ M j).eval t := (Finset.mul_sum _ _ _).symm
    _ = u := by rw [sum_bernstein_eval_eq_one, mul_one]

/-- Cargo–Shisha convex-hull property on $[0, 1]$:
$a \cdot \Phi_M(t) \in \mathrm{conv}\{(T_M a)_j : 0 \le j \le M\}$ for all $t \in [0, 1]$. -/
theorem dotProduct_monomialVec_mem_convexHull_bernstein (M : ℕ) (a : Fin (M + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a ⬝ᵥ monomialVec M t ∈ convexHull ℝ (Set.range (monomialToBernsteinMatrix M *ᵥ a)) := by
  refine mem_convexHull_of_exists_fintype
    (fun j : Fin (M + 1) ↦ (bernsteinPolynomial ℝ M j).eval t)
    (monomialToBernsteinMatrix M *ᵥ a)
    (fun j ↦ bernsteinPolynomial_eval_nonneg ht.1 ht.2)
    (sum_bernstein_eval_eq_one M t)
    (fun j ↦ Set.mem_range_self j) ?_
  rw [dotProduct_monomialVec_eq_sum_bernstein]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Cargo–Shisha lower extremum bound on $[0, 1]$:
$\min_j (T_M a)_j \le \inf_{t \in [0, 1]} a \cdot \Phi_M(t)$. -/
theorem inf'_bernstein_le_sInf_image (M : ℕ) (a : Fin (M + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) ≤
      sInf ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) := by
  refine le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact inf'_le_dotProduct_monomialVec_of_mem_Icc M a ht

/-- Cargo–Shisha upper extremum bound on $[0, 1]$:
$\sup_{t \in [0, 1]} a \cdot \Phi_M(t) \le \max_j (T_M a)_j$. -/
theorem sSup_image_le_sup'_bernstein (M : ℕ) (a : Fin (M + 1) → ℝ) :
    sSup ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) ≤
      Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) := by
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact dotProduct_monomialVec_le_sup'_of_mem_Icc M a ht

private lemma inf'_eq_endpoint_of_dotProduct_eq_inf' {M : ℕ} {a : Fin (M + 1) → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hft₀ : a ⬝ᵥ monomialVec M t₀ =
      Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a)) :
    Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
        (monomialToBernsteinMatrix M *ᵥ a) 0 ∨
      Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
        (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M) := by
  set b := monomialToBernsteinMatrix M *ᵥ a
  set m := Finset.univ.inf' Finset.univ_nonempty b
  rcases eq_or_lt_of_le ht₀.1 with h0 | h0pos
  · left; dsimp only [b]; rw [← hft₀, ← h0, monomialToBernsteinMatrix_mulVec_zero_eq_eval]
  · rcases eq_or_lt_of_le ht₀.2 with h1 | h1lt
    · right; dsimp only [b]; rw [← hft₀, h1, monomialToBernsteinMatrix_mulVec_last_eq_eval]
    · left
      have hsum0 : ∑ j : Fin (M + 1), (b j - m) * (bernsteinPolynomial ℝ M j).eval t₀ = 0 := by
        have h1 : ∑ j : Fin (M + 1), b j * (bernsteinPolynomial ℝ M j).eval t₀ = m := by
          rw [← dotProduct_monomialVec_eq_sum_bernstein, hft₀]
        have h2 : ∑ j : Fin (M + 1), m * (bernsteinPolynomial ℝ M j).eval t₀ = m := by
          rw [← Finset.mul_sum, sum_bernstein_eval_eq_one, mul_one]
        simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
          0 ≤ (b j - m) * (bernsteinPolynomial ℝ M j).eval t₀ := fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (Finset.inf'_le b (Finset.mem_univ j)))
          (bernsteinPolynomial_eval_nonneg ht₀.1 ht₀.2)
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 0 (Finset.mem_univ 0)
      have hpos := bernsteinPolynomial_eval_pos (Nat.zero_le M) h0pos h1lt
      have hb0 : b 0 - m = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
      linarith

/-- Sharp Cargo–Shisha lower-bound exactness criterion on $[0, 1]$:
$\inf_{t \in [0, 1]} a \cdot \Phi_M(t) = \min_j (T_M a)_j$ if and only if the minimum Bernstein
coefficient is attained at index $0$ or index $M$. -/
theorem sInf_image_eq_inf'_bernstein_iff (M : ℕ) (a : Fin (M + 1) → ℝ) :
    sInf ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) =
        Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) ↔
      Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
          (monomialToBernsteinMatrix M *ᵥ a) 0 ∨
        Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
          (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M) := by
  have hbdd : BddBelow ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact inf'_le_dotProduct_monomialVec_of_mem_Icc M a ht
  constructor
  · intro heq
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
      (contDiff_dotProduct_monomialVec M a).continuous.continuousOn
    have hft₀ : a ⬝ᵥ monomialVec M t₀ =
        Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) := by
      refine le_antisymm ?_ (inf'_le_dotProduct_monomialVec_of_mem_Icc M a ht₀)
      rw [← heq]
      refine le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmin ht
    exact inf'_eq_endpoint_of_dotProduct_eq_inf' ht₀ hft₀
  · rintro (h0 | hM)
    · refine le_antisymm ?_ (inf'_bernstein_le_sInf_image M a)
      rw [h0, monomialToBernsteinMatrix_mulVec_zero_eq_eval]
      exact csInf_le hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · refine le_antisymm ?_ (inf'_bernstein_le_sInf_image M a)
      rw [hM, monomialToBernsteinMatrix_mulVec_last_eq_eval]
      exact csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

open scoped Pointwise in
/-- Sharp Cargo–Shisha upper-bound exactness criterion on $[0, 1]$:
$\sup_{t \in [0, 1]} a \cdot \Phi_M(t) = \max_j (T_M a)_j$ if and only if the maximum Bernstein
coefficient is attained at index $0$ or index $M$. -/
theorem sSup_image_eq_sup'_bernstein_iff (M : ℕ) (a : Fin (M + 1) → ℝ) :
    sSup ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) =
        Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) ↔
      Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
          (monomialToBernsteinMatrix M *ᵥ a) 0 ∨
        Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
          (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M) := by
  have hneg_vec : monomialToBernsteinMatrix M *ᵥ (-a) = -(monomialToBernsteinMatrix M *ᵥ a) :=
    Matrix.mulVec_neg _ _
  have hneg_inf : Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ (-a)) =
      -(Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a)) := by
    rw [hneg_vec]
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, hsup⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a)
      rw [hsup]
      exact Finset.inf'_le (-(monomialToBernsteinMatrix M *ᵥ a)) hj
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j hj ↦ neg_le_neg ?_
      exact Finset.le_sup' (monomialToBernsteinMatrix M *ᵥ a) hj
  have hneg_img : ((fun t ↦ (-a) ⬝ᵥ monomialVec M t) '' Set.Icc (0 : ℝ) 1) =
      -((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, neg_dotProduct]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (neg_neg _).symm⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by linarith⟩
  have hneg_sInf : sInf ((fun t ↦ (-a) ⬝ᵥ monomialVec M t) '' Set.Icc (0 : ℝ) 1) =
      -sSup ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc (0 : ℝ) 1) := by
    rw [hneg_img, Real.sInf_neg]
  have hiff := sInf_image_eq_inf'_bernstein_iff M (-a)
  rw [hneg_sInf, hneg_inf, hneg_vec] at hiff
  simpa [Pi.neg_apply, neg_inj] using hiff

/-- Left-endpoint minimum corollary: if the minimum Bernstein coefficient is $(T_M a)_0$, then
$\inf_{t \in [0, 1]} a \cdot \Phi_M(t) = (T_M a)_0$. -/
theorem sInf_image_eq_bernstein_zero_of_inf'_eq {M : ℕ} {a : Fin (M + 1) → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
      (monomialToBernsteinMatrix M *ᵥ a) 0) :
    sInf ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) =
      (monomialToBernsteinMatrix M *ᵥ a) 0 := by
  rw [← h]
  exact (sInf_image_eq_inf'_bernstein_iff M a).mpr (Or.inl h)

/-- Right-endpoint maximum corollary: if the maximum Bernstein coefficient is $(T_M a)_M$, then
$\sup_{t \in [0, 1]} a \cdot \Phi_M(t) = (T_M a)_M$. -/
theorem sSup_image_eq_bernstein_last_of_sup'_eq {M : ℕ} {a : Fin (M + 1) → ℝ}
    (h : Finset.univ.sup' Finset.univ_nonempty (monomialToBernsteinMatrix M *ᵥ a) =
      (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M)) :
    sSup ((fun t ↦ a ⬝ᵥ monomialVec M t) '' Set.Icc 0 1) =
      (monomialToBernsteinMatrix M *ᵥ a) (Fin.last M) := by
  rw [← h]
  exact (sSup_image_eq_sup'_bernstein_iff M a).mpr (Or.inr h)

end BernsteinMatrixAndCargoShisha

section AffineShiftMatrix

/-- Lower-triangular binomial affine-shift matrix $A_M \in \mathbb{R}^{(M+1)\times(M+1)}$
representing $\Phi_M(2\tau_* - 1) = A_M \Phi_M(\tau_*)$, with entries
$(A_M)_{m, r} = \binom{m}{r} (-1)^{m - r} 2^r$. -/
def affineUnitToSymmMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun m r ↦
    ((m : ℕ).choose (r : ℕ) : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - (r : ℕ)) * (2 : ℝ) ^ (r : ℕ)

/-- Definitional unfolding of `Polynomial.affineUnitToSymmMatrix`. -/
lemma affineUnitToSymmMatrix_def (M : ℕ) :
    affineUnitToSymmMatrix M = Matrix.of fun m r : Fin (M + 1) ↦
      ((m : ℕ).choose (r : ℕ) : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - (r : ℕ)) * (2 : ℝ) ^ (r : ℕ) := rfl

/-- Entry formula for `Polynomial.affineUnitToSymmMatrix`. -/
@[simp, grind =]
lemma affineUnitToSymmMatrix_apply (M : ℕ) (m r : Fin (M + 1)) :
    affineUnitToSymmMatrix M m r =
      ((m : ℕ).choose (r : ℕ) : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - (r : ℕ)) * (2 : ℝ) ^ (r : ℕ) := rfl

/-- Strictly upper entries of `Polynomial.affineUnitToSymmMatrix M` vanish. -/
theorem affineUnitToSymmMatrix_eq_zero_of_lt {M : ℕ} {m r : Fin (M + 1)} (h : m < r) :
    affineUnitToSymmMatrix M m r = 0 := by
  simp [affineUnitToSymmMatrix_apply, Nat.choose_eq_zero_of_lt h]

/-- Diagonal entries of `Polynomial.affineUnitToSymmMatrix M` equal $2^m$. -/
@[grind =]
theorem affineUnitToSymmMatrix_diag (M : ℕ) (m : Fin (M + 1)) :
    affineUnitToSymmMatrix M m m = (2 : ℝ) ^ (m : ℕ) := by
  simp [affineUnitToSymmMatrix_apply]

/-- Determinant of `Polynomial.affineUnitToSymmMatrix M`:
$\det(A_M) = \prod_{m = 0}^M 2^m$. -/
theorem det_affineUnitToSymmMatrix (M : ℕ) :
    (affineUnitToSymmMatrix M).det = ∏ m : Fin (M + 1), (2 : ℝ) ^ (m : ℕ) := by
  have hlt : (affineUnitToSymmMatrix M).IsLowerTriangular := fun m r h ↦
    affineUnitToSymmMatrix_eq_zero_of_lt h
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_congr rfl fun m _ ↦ affineUnitToSymmMatrix_diag M m

/-- Positivity of the determinant of `Polynomial.affineUnitToSymmMatrix M`. -/
theorem det_affineUnitToSymmMatrix_pos (M : ℕ) :
    0 < (affineUnitToSymmMatrix M).det := by
  rw [det_affineUnitToSymmMatrix]
  exact Finset.prod_pos fun m _ ↦ by positivity

/-- Invertibility of `Polynomial.affineUnitToSymmMatrix M`. -/
theorem isUnit_affineUnitToSymmMatrix (M : ℕ) :
    IsUnit (affineUnitToSymmMatrix M) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_affineUnitToSymmMatrix_pos M).ne'.isUnit

/-- Monomial basis transformation under $\tau = 2\tau_* - 1$:
$\Phi_M(2\tau_* - 1) = A_M \Phi_M(\tau_*)$. -/
theorem monomialVec_two_mul_sub_one (M : ℕ) (τ_star : ℝ) :
    monomialVec M (2 * τ_star - 1) = affineUnitToSymmMatrix M *ᵥ monomialVec M τ_star := by
  ext m
  simp only [monomialVec_apply, Matrix.mulVec, dotProduct, affineUnitToSymmMatrix_apply]
  rw [show 2 * τ_star - 1 = 2 * τ_star + (-1 : ℝ) by ring, add_pow]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
    ((m : ℕ).choose r : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - r) * (2 : ℝ) ^ r * τ_star ^ r)]
  have hsub : ∑ r ∈ Finset.range ((m : ℕ) + 1),
      ((m : ℕ).choose r : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - r) * (2 : ℝ) ^ r * τ_star ^ r =
      ∑ r ∈ Finset.range (M + 1),
        ((m : ℕ).choose r : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - r) * (2 : ℝ) ^ r * τ_star ^ r := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)))
      fun r _ hnot ↦ ?_
    have hgt : (m : ℕ) < r := by
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [← hsub]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow]; ring

end AffineShiftMatrix

section LegendreToBernstein

/-- Lower-triangular Legendre monomial-coefficient matrix $L_M \in \mathbb{R}^{(M+1)\times(M+1)}$
with entries $(L_M)_{j, k} = [X^k] P_j(X)$. -/
def legendreCoeffMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun j k ↦ (legendre (j : ℕ)).coeff (k : ℕ)

/-- Definitional unfolding of `Polynomial.legendreCoeffMatrix`. -/
lemma legendreCoeffMatrix_def (M : ℕ) :
    legendreCoeffMatrix M =
      Matrix.of fun j k : Fin (M + 1) ↦ (legendre (j : ℕ)).coeff (k : ℕ) := rfl

/-- Entry formula for `Polynomial.legendreCoeffMatrix`. -/
@[simp, grind =]
lemma legendreCoeffMatrix_apply (M : ℕ) (j k : Fin (M + 1)) :
    legendreCoeffMatrix M j k = (legendre (j : ℕ)).coeff (k : ℕ) := rfl

/-- Strictly upper entries of `Polynomial.legendreCoeffMatrix M` vanish. -/
theorem legendreCoeffMatrix_eq_zero_of_lt {M : ℕ} {j k : Fin (M + 1)} (h : j < k) :
    legendreCoeffMatrix M j k = 0 := by
  rw [legendreCoeffMatrix_apply]
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_legendre]; exact h)

/-- Strict positivity of every diagonal entry of `Polynomial.legendreCoeffMatrix M`. -/
theorem legendreCoeffMatrix_diag_pos (M : ℕ) (j : Fin (M + 1)) :
    0 < legendreCoeffMatrix M j j := by
  have hlc : legendreCoeffMatrix M j j = (legendre (j : ℕ)).leadingCoeff := by
    rw [legendreCoeffMatrix_apply, leadingCoeff, natDegree_legendre]
  rw [hlc]
  exact leadingCoeff_legendre_real_pos (j : ℕ)

/-- Positivity of the determinant of `Polynomial.legendreCoeffMatrix M`. -/
theorem det_legendreCoeffMatrix_pos (M : ℕ) :
    0 < (legendreCoeffMatrix M).det := by
  have hlt : (legendreCoeffMatrix M).IsLowerTriangular := fun j k h ↦
    legendreCoeffMatrix_eq_zero_of_lt h
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  exact Finset.prod_pos fun j _ ↦ legendreCoeffMatrix_diag_pos M j

/-- Invertibility of `Polynomial.legendreCoeffMatrix M`. -/
theorem isUnit_legendreCoeffMatrix (M : ℕ) :
    IsUnit (legendreCoeffMatrix M) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_legendreCoeffMatrix_pos M).ne'.isUnit

/-- Matrix representation of a Legendre expansion:
$\sum_{j = 0}^M \alpha_j P_j(\tau) = \alpha \cdot (L_M \Phi_M(\tau))$. -/
theorem sum_mul_legendre_eval_eq_dotProduct (M : ℕ) (α : Fin (M + 1) → ℝ) (τ : ℝ) :
    ∑ j : Fin (M + 1), α j * (legendre j).eval τ =
      α ⬝ᵥ (legendreCoeffMatrix M *ᵥ monomialVec M τ) := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [eval_eq_sum_range' (by rw [natDegree_legendre]; exact j.isLt),
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (legendre (j : ℕ)).coeff k * τ ^ k)]
  rfl

/-- Derivative of a Legendre expansion in matrix-vector form:
$\frac{\mathrm{d}}{\mathrm{d}\tau} \sum_{j = 0}^M \alpha_j P_j(\tau)
= \alpha \cdot (L_M \Phi_M'(\tau))$. -/
theorem hasDerivAt_sum_mul_legendre_eval (M : ℕ) (α : Fin (M + 1) → ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ ∑ j : Fin (M + 1), α j * (legendre j).eval t)
      (α ⬝ᵥ (legendreCoeffMatrix M *ᵥ monomialDerivVec M τ)) τ := by
  have hfun : (fun t ↦ ∑ j : Fin (M + 1), α j * (legendre j).eval t) =
      fun t ↦ ((legendreCoeffMatrix M)ᵀ *ᵥ α) ⬝ᵥ monomialVec M t := by
    ext t
    rw [sum_mul_legendre_eval_eq_dotProduct, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hfun, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hasDerivAt_dotProduct_monomialVec M ((legendreCoeffMatrix M)ᵀ *ᵥ α) τ

/-- Composite Legendre-to-Bernstein basis transfer matrix
$C_M = T_M A_M^\top L_M^\top \in \mathbb{R}^{(M+1)\times(M+1)}$. -/
def legendreToBernsteinMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  monomialToBernsteinMatrix M * (affineUnitToSymmMatrix M)ᵀ * (legendreCoeffMatrix M)ᵀ

/-- Definitional unfolding of `Polynomial.legendreToBernsteinMatrix`. -/
lemma legendreToBernsteinMatrix_def (M : ℕ) :
    legendreToBernsteinMatrix M =
      monomialToBernsteinMatrix M * (affineUnitToSymmMatrix M)ᵀ * (legendreCoeffMatrix M)ᵀ := rfl

/-- Positivity of the determinant of `Polynomial.legendreToBernsteinMatrix M`. -/
theorem det_legendreToBernsteinMatrix_pos (M : ℕ) :
    0 < (legendreToBernsteinMatrix M).det := by
  rw [legendreToBernsteinMatrix_def, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_transpose]
  exact mul_pos (mul_pos (det_monomialToBernsteinMatrix_pos M)
    (det_affineUnitToSymmMatrix_pos M)) (det_legendreCoeffMatrix_pos M)

/-- Invertibility of `Polynomial.legendreToBernsteinMatrix M`. -/
theorem isUnit_legendreToBernsteinMatrix (M : ℕ) :
    IsUnit (legendreToBernsteinMatrix M) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_legendreToBernsteinMatrix_pos M).ne'.isUnit

/-- Exact Legendre-to-Bernstein transfer identity on $[0, 1]$:
$\sum_{j = 0}^M \alpha_j P_j(2\tau_* - 1) = \sum_{j = 0}^M (C_M \alpha)_j\, b_{M, j}(\tau_*)$. -/
theorem sum_mul_legendre_eval_two_mul_sub_one (M : ℕ) (α : Fin (M + 1) → ℝ) (τ_star : ℝ) :
    ∑ j : Fin (M + 1), α j * (legendre j).eval (2 * τ_star - 1) =
      ∑ j : Fin (M + 1), (legendreToBernsteinMatrix M *ᵥ α) j *
        (bernsteinPolynomial ℝ M j).eval τ_star := by
  rw [sum_mul_legendre_eval_eq_dotProduct, monomialVec_two_mul_sub_one,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_monomialVec_eq_sum_bernstein, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← legendreToBernsteinMatrix_def]

/-- Exact Legendre-to-Bernstein transfer identity on $[-1, 1]$:
$\sum_{j = 0}^M \alpha_j P_j(\tau) = \sum_{j = 0}^M (C_M \alpha)_j b_{M, j}((\tau + 1)/2)$. -/
theorem sum_mul_legendre_eval_eq_bernstein (M : ℕ) (α : Fin (M + 1) → ℝ) (τ : ℝ) :
    ∑ j : Fin (M + 1), α j * (legendre j).eval τ =
      ∑ j : Fin (M + 1), (legendreToBernsteinMatrix M *ᵥ α) j *
        (bernsteinPolynomial ℝ M j).eval ((τ + 1) / 2) := by
  have h := sum_mul_legendre_eval_two_mul_sub_one M α ((τ + 1) / 2)
  simpa [show 2 * ((τ + 1) / 2) - 1 = τ by ring] using h

/-- Left-endpoint Bernstein coefficient of a Legendre expansion:
$(C_M \alpha)_0 = \sum_{j = 0}^M (-1)^j \alpha_j$. -/
theorem legendreToBernsteinMatrix_mulVec_zero (M : ℕ) (α : Fin (M + 1) → ℝ) :
    (legendreToBernsteinMatrix M *ᵥ α) 0 = ∑ j : Fin (M + 1), (-1 : ℝ) ^ (j : ℕ) * α j := by
  have h := (sum_mul_legendre_eval_two_mul_sub_one M α 0).symm
  rw [show (2 : ℝ) * 0 - 1 = -1 by ring] at h
  have hsum : ∑ j : Fin (M + 1), (legendreToBernsteinMatrix M *ᵥ α) j *
      (bernsteinPolynomial ℝ M j).eval 0 = (legendreToBernsteinMatrix M *ᵥ α) 0 := by
    rw [Finset.sum_eq_single (0 : Fin (M + 1))]
    · simp [bernsteinPolynomial.eval_at_0]
    · intro j _ hj
      simp [bernsteinPolynomial.eval_at_0, Fin.val_eq_zero_iff.not.mpr hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [← hsum, h]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [legendre_eval_neg_one, mul_comm]

/-- Right-endpoint Bernstein coefficient of a Legendre expansion:
$(C_M \alpha)_M = \sum_{j = 0}^M \alpha_j$. -/
theorem legendreToBernsteinMatrix_mulVec_last (M : ℕ) (α : Fin (M + 1) → ℝ) :
    (legendreToBernsteinMatrix M *ᵥ α) (Fin.last M) = ∑ j : Fin (M + 1), α j := by
  have h := (sum_mul_legendre_eval_two_mul_sub_one M α 1).symm
  rw [show (2 : ℝ) * 1 - 1 = 1 by ring] at h
  have hsum : ∑ j : Fin (M + 1), (legendreToBernsteinMatrix M *ᵥ α) j *
      (bernsteinPolynomial ℝ M j).eval 1 = (legendreToBernsteinMatrix M *ᵥ α) (Fin.last M) := by
    rw [Finset.sum_eq_single (Fin.last M)]
    · simp [bernsteinPolynomial.eval_at_1]
    · intro j _ hj
      have hne : (j : ℕ) ≠ M := fun heq ↦ hj (Fin.ext heq)
      simp [bernsteinPolynomial.eval_at_1, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [← hsum, h]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [legendre_eval_one, mul_one]

private lemma monomialToBernsteinMatrix_mulVec_legendreShift (M : ℕ) (α : Fin (M + 1) → ℝ) :
    monomialToBernsteinMatrix M *ᵥ
        (((affineUnitToSymmMatrix M)ᵀ * (legendreCoeffMatrix M)ᵀ) *ᵥ α) =
      legendreToBernsteinMatrix M *ᵥ α := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← legendreToBernsteinMatrix_def]

private lemma sum_mul_legendre_eval_eq_shifted_monomial (M : ℕ) (α : Fin (M + 1) → ℝ) (τ : ℝ) :
    ∑ j : Fin (M + 1), α j * (legendre j).eval τ =
      (((affineUnitToSymmMatrix M)ᵀ * (legendreCoeffMatrix M)ᵀ) *ᵥ α) ⬝ᵥ
        monomialVec M ((τ + 1) / 2) := by
  rw [dotProduct_monomialVec_eq_sum_bernstein, monomialToBernsteinMatrix_mulVec_legendreShift,
    ← sum_mul_legendre_eval_eq_bernstein]

private lemma image_legendre_Icc_eq_image_monomial (M : ℕ) (α : Fin (M + 1) → ℝ) :
    (fun τ ↦ ∑ j : Fin (M + 1), α j * (legendre j).eval τ) '' Set.Icc (-1 : ℝ) 1 =
      (fun t ↦ (((affineUnitToSymmMatrix M)ᵀ * (legendreCoeffMatrix M)ᵀ) *ᵥ α) ⬝ᵥ
        monomialVec M t) '' Set.Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨(τ + 1) / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      (sum_mul_legendre_eval_eq_shifted_monomial M α τ).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa [show (2 * t - 1 + 1) / 2 = t by ring] using
      sum_mul_legendre_eval_eq_shifted_monomial M α (2 * t - 1)

/-- Legendre–Bernstein lower safety envelope on $[-1, 1]$:
$\min_j (C_M \alpha)_j \le \sum_{j = 0}^M \alpha_j P_j(\tau)$ for all $\tau \in [-1, 1]$. -/
theorem inf'_le_sum_mul_legendre_eval_of_mem_Icc (M : ℕ) (α : Fin (M + 1) → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    Finset.univ.inf' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) ≤
      ∑ j : Fin (M + 1), α j * (legendre j).eval τ := by
  rw [sum_mul_legendre_eval_eq_shifted_monomial, ← monomialToBernsteinMatrix_mulVec_legendreShift]
  exact inf'_le_dotProduct_monomialVec_of_mem_Icc M _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Legendre–Bernstein upper safety envelope on $[-1, 1]$:
$\sum_{j = 0}^M \alpha_j P_j(\tau) \le \max_j (C_M \alpha)_j$ for all $\tau \in [-1, 1]$. -/
theorem sum_mul_legendre_eval_le_sup'_of_mem_Icc (M : ℕ) (α : Fin (M + 1) → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin (M + 1), α j * (legendre j).eval τ ≤
      Finset.univ.sup' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) := by
  rw [sum_mul_legendre_eval_eq_shifted_monomial, ← monomialToBernsteinMatrix_mulVec_legendreShift]
  exact dotProduct_monomialVec_le_sup'_of_mem_Icc M _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Legendre–Bernstein convex-hull property on $[-1, 1]$:
$\sum_{j = 0}^M \alpha_j P_j(\tau) \in \mathrm{conv}\{(C_M \alpha)_j : 0 \le j \le M\}$ for all
$\tau \in [-1, 1]$. -/
theorem sum_mul_legendre_eval_mem_convexHull_of_mem_Icc (M : ℕ) (α : Fin (M + 1) → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin (M + 1), α j * (legendre j).eval τ ∈
      convexHull ℝ (Set.range (legendreToBernsteinMatrix M *ᵥ α)) := by
  rw [sum_mul_legendre_eval_eq_shifted_monomial, ← monomialToBernsteinMatrix_mulVec_legendreShift]
  exact dotProduct_monomialVec_mem_convexHull_bernstein M _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Sufficient linear-inequality safety certificate on $[-1, 1]$: if every transformed Bernstein
coefficient $(C_M \alpha)_j$ lies in $[\mathrm{lo}, \mathrm{hi}]$, then the Legendre polynomial
expansion stays in $[\mathrm{lo}, \mathrm{hi}]$ on all of $[-1, 1]$. -/
theorem box_bounds_of_legendreToBernstein_box {M : ℕ} {α : Fin (M + 1) → ℝ} {lo hi : ℝ}
    (hbox : ∀ j : Fin (M + 1),
      lo ≤ (legendreToBernsteinMatrix M *ᵥ α) j ∧
        (legendreToBernsteinMatrix M *ᵥ α) j ≤ hi) :
    ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      lo ≤ ∑ j : Fin (M + 1), α j * (legendre j).eval τ ∧
        ∑ j : Fin (M + 1), α j * (legendre j).eval τ ≤ hi := fun _ hτ ↦
  ⟨(Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ (hbox j).1).trans
      (inf'_le_sum_mul_legendre_eval_of_mem_Icc M α hτ),
    (sum_mul_legendre_eval_le_sup'_of_mem_Icc M α hτ).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (hbox j).2)⟩

/-- Convexity of the Bernstein box-constrained Legendre coefficient set
$\{\alpha \in \mathbb{R}^{M + 1} : \forall j, \mathrm{lo} \le (C_M \alpha)_j \le \mathrm{hi}\}$. -/
theorem convex_setOf_legendreToBernstein_box (M : ℕ) (lo hi : ℝ) :
    Convex ℝ {α : Fin (M + 1) → ℝ | ∀ j : Fin (M + 1),
      lo ≤ (legendreToBernsteinMatrix M *ᵥ α) j ∧
        (legendreToBernsteinMatrix M *ᵥ α) j ≤ hi} := by
  intro α hα β hβ u v hu hv huv j
  have hlin : (legendreToBernsteinMatrix M *ᵥ (u • α + v • β)) j =
      u * (legendreToBernsteinMatrix M *ᵥ α) j + v * (legendreToBernsteinMatrix M *ᵥ β) j := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  refine ⟨?_, ?_⟩
  · have hlo : lo = u * lo + v * lo := by linear_combination -lo * huv
    rw [hlo]
    exact add_le_add (mul_le_mul_of_nonneg_left (hα j).1 hu) (mul_le_mul_of_nonneg_left (hβ j).1 hv)
  · have hhi : hi = u * hi + v * hi := by linear_combination -hi * huv
    rw [hhi]
    exact add_le_add (mul_le_mul_of_nonneg_left (hα j).2 hu) (mul_le_mul_of_nonneg_left (hβ j).2 hv)

/-- Sharp lower-bound exactness criterion for Legendre expansions on $[-1, 1]$:
$\inf_{\tau \in [-1, 1]} \sum_j \alpha_j P_j(\tau) = \min_j (C_M \alpha)_j$ if and only if
the minimum is attained at index $0$ or index $M$. -/
theorem sInf_image_legendre_eq_inf'_iff (M : ℕ) (α : Fin (M + 1) → ℝ) :
    sInf ((fun τ ↦ ∑ j : Fin (M + 1), α j * (legendre j).eval τ) '' Set.Icc (-1 : ℝ) 1) =
        Finset.univ.inf' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) ↔
      Finset.univ.inf' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) =
          (legendreToBernsteinMatrix M *ᵥ α) 0 ∨
        Finset.univ.inf' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) =
          (legendreToBernsteinMatrix M *ᵥ α) (Fin.last M) := by
  rw [image_legendre_Icc_eq_image_monomial, ← monomialToBernsteinMatrix_mulVec_legendreShift]
  exact sInf_image_eq_inf'_bernstein_iff M _

/-- Sharp upper-bound exactness criterion for Legendre expansions on $[-1, 1]$:
$\sup_{\tau \in [-1, 1]} \sum_j \alpha_j P_j(\tau) = \max_j (C_M \alpha)_j$ if and only if
the maximum is attained at index $0$ or index $M$. -/
theorem sSup_image_legendre_eq_sup'_iff (M : ℕ) (α : Fin (M + 1) → ℝ) :
    sSup ((fun τ ↦ ∑ j : Fin (M + 1), α j * (legendre j).eval τ) '' Set.Icc (-1 : ℝ) 1) =
        Finset.univ.sup' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) ↔
      Finset.univ.sup' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) =
          (legendreToBernsteinMatrix M *ᵥ α) 0 ∨
        Finset.univ.sup' Finset.univ_nonempty (legendreToBernsteinMatrix M *ᵥ α) =
          (legendreToBernsteinMatrix M *ᵥ α) (Fin.last M) := by
  rw [image_legendre_Icc_eq_image_monomial, ← monomialToBernsteinMatrix_mulVec_legendreShift]
  exact sSup_image_eq_sup'_bernstein_iff M _

end LegendreToBernstein

section Witnesses

/-- Degree-$1$ Legendre-to-Bernstein witness: for $\alpha = (1, 2)$ representing $1 + 2\tau$,
$C_1 \alpha = (-1, 3)$. -/
theorem legendreToBernsteinMatrix_one_mulVec_witness :
    legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ) = ![-1, 3] := by
  ext j
  fin_cases j
  · have h0 := legendreToBernsteinMatrix_mulVec_zero 1 (![1, 2] : Fin 2 → ℝ)
    rw [Fin.sum_univ_two] at h0
    change (legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ)) 0 =
      (-1 : ℝ) ^ (0 : ℕ) * 1 + (-1 : ℝ) ^ (1 : ℕ) * 2 at h0
    change (legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ)) 0 = -1
    linarith
  · have h1 := legendreToBernsteinMatrix_mulVec_last 1 (![1, 2] : Fin 2 → ℝ)
    rw [Fin.sum_univ_two] at h1
    change (legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ)) (Fin.last 1) =
      (1 : ℝ) + 2 at h1
    change (legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ)) (Fin.last 1) = 3
    linarith

/-- Exact infimum attainment witness at $M = 1$: $\inf_{\tau \in [-1, 1]} (1 + 2\tau) = -1$. -/
theorem sInf_image_legendre_one_witness :
    sInf ((fun τ ↦ ∑ j : Fin 2, (![1, 2] : Fin 2 → ℝ) j * (legendre j).eval τ) ''
      Set.Icc (-1 : ℝ) 1) = -1 := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ)) = -1 := by
    rw [legendreToBernsteinMatrix_one_mulVec_witness]
    refine le_antisymm (Finset.inf'_le (![-1, 3] : Fin 2 → ℝ) (Finset.mem_univ 0))
      (Finset.le_inf' Finset.univ_nonempty (![-1, 3] : Fin 2 → ℝ) fun j _ ↦ ?_)
    fin_cases j <;> norm_num
  have hiff := (sInf_image_legendre_eq_inf'_iff 1 (![1, 2] : Fin 2 → ℝ)).mpr
  rw [hinf] at hiff
  exact hiff (Or.inl (by rw [legendreToBernsteinMatrix_one_mulVec_witness]; rfl))

/-- Exact supremum attainment witness at $M = 1$: $\sup_{\tau \in [-1, 1]} (1 + 2\tau) = 3$. -/
theorem sSup_image_legendre_one_witness :
    sSup ((fun τ ↦ ∑ j : Fin 2, (![1, 2] : Fin 2 → ℝ) j * (legendre j).eval τ) ''
      Set.Icc (-1 : ℝ) 1) = 3 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (legendreToBernsteinMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ)) = 3 := by
    rw [legendreToBernsteinMatrix_one_mulVec_witness]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty (![-1, 3] : Fin 2 → ℝ) fun j _ ↦ ?_)
      (Finset.le_sup' (![-1, 3] : Fin 2 → ℝ) (Finset.mem_univ (Fin.last 1)))
    fin_cases j <;> norm_num
  have hiff := (sSup_image_legendre_eq_sup'_iff 1 (![1, 2] : Fin 2 → ℝ)).mpr
  rw [hsup] at hiff
  exact hiff (Or.inr (by rw [legendreToBernsteinMatrix_one_mulVec_witness]; rfl))

/-- Degree-$2$ Legendre-to-Bernstein witness: for $\alpha = (1/3, 0, 2/3)$ representing $\tau^2$,
$C_2 \alpha = (1, -1, 1)$. -/
theorem legendreToBernsteinMatrix_two_mulVec_witness :
    legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) = ![1, -1, 1] := by
  have h0 : (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 0 = 1 := by
    rw [legendreToBernsteinMatrix_mulVec_zero, Fin.sum_univ_three]
    change (-1 : ℝ) ^ (0 : ℕ) * (1 / 3 : ℝ) + (-1 : ℝ) ^ (1 : ℕ) * 0 +
      (-1 : ℝ) ^ (2 : ℕ) * (2 / 3 : ℝ) = 1
    norm_num
  have h2 : (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 2 = 1 := by
    have hlast := legendreToBernsteinMatrix_mulVec_last 2 (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)
    change (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 2 =
      ∑ j : Fin 3, (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) j at hlast
    rw [hlast, Fin.sum_univ_three]
    change (1 / 3 : ℝ) + 0 + (2 / 3 : ℝ) = 1
    norm_num
  have hmid := sum_mul_legendre_eval_two_mul_sub_one 2 (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) (1 / 2)
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Fin.sum_univ_three, Fin.sum_univ_three] at hmid
  change (1 / 3 : ℝ) * (legendre 0).eval 0 + 0 * (legendre 1).eval 0 +
      (2 / 3 : ℝ) * (legendre 2).eval 0 =
      (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 0 *
        (bernsteinPolynomial ℝ 2 0).eval (1 / 2) +
      (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 1 *
        (bernsteinPolynomial ℝ 2 1).eval (1 / 2) +
      (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 2 *
        (bernsteinPolynomial ℝ 2 2).eval (1 / 2) at hmid
  have hleg0 : (legendre 0).eval 0 = 1 := by rw [legendre_zero, eval_one]
  have hleg2 : (legendre 2).eval 0 = -1 / 2 := by
    rw [legendre_two]; simp; norm_num
  have hb0 : (bernsteinPolynomial ℝ 2 0).eval (1 / 2 : ℝ) = 1 / 4 := by
    simp [bernsteinPolynomial]; norm_num
  have hb1 : (bernsteinPolynomial ℝ 2 1).eval (1 / 2 : ℝ) = 1 / 2 := by
    simp [bernsteinPolynomial]; norm_num
  have hb2 : (bernsteinPolynomial ℝ 2 2).eval (1 / 2 : ℝ) = 1 / 4 := by
    simp [bernsteinPolynomial]; norm_num
  rw [hleg0, hleg2, h0, h2, hb0, hb1, hb2] at hmid
  have h1 : (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) 1 = -1 := by
    linarith
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- Strict interior conservatism witness at $M = 2$: for $\alpha = (1/3, 0, 2/3)$ representing
$\tau^2$ on $[-1, 1]$, $\min_j (C_2 \alpha)_j = -1 < 0 = \inf_{\tau \in [-1, 1]} \tau^2$. -/
theorem inf'_bernstein_lt_sInf_image_legendre_two_witness :
    Finset.univ.inf' Finset.univ_nonempty
        (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) <
      sInf ((fun τ ↦ ∑ j : Fin 3, (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) j * (legendre j).eval τ) ''
        Set.Icc (-1 : ℝ) 1) := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (legendreToBernsteinMatrix 2 *ᵥ (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ)) = -1 := by
    rw [legendreToBernsteinMatrix_two_mulVec_witness]
    refine le_antisymm (Finset.inf'_le (![1, -1, 1] : Fin 3 → ℝ) (Finset.mem_univ 1))
      (Finset.le_inf' Finset.univ_nonempty (![1, -1, 1] : Fin 3 → ℝ) fun j _ ↦ ?_)
    fin_cases j <;> norm_num
  have hval : ∀ τ : ℝ,
      ∑ j : Fin 3, (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) j * (legendre j).eval τ = τ ^ 2 := fun τ ↦ by
    rw [Fin.sum_univ_three]
    change (1 / 3 : ℝ) * (legendre 0).eval τ + 0 * (legendre 1).eval τ +
      (2 / 3 : ℝ) * (legendre 2).eval τ = τ ^ 2
    rw [legendre_zero, legendre_two]
    simp only [eval_one, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hsInf_nonneg : (0 : ℝ) ≤
      sInf ((fun τ ↦ ∑ j : Fin 3, (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) j * (legendre j).eval τ) ''
        Set.Icc (-1 : ℝ) 1) := by
    refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).image _) ?_
    rintro _ ⟨τ, _, rfl⟩
    dsimp only
    rw [hval τ]
    positivity
  linarith

end Witnesses

end Polynomial
