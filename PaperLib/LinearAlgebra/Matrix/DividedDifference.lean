module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator
import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Semisimplicity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Polynomial Matrix Divided Differences, Kronecker Spectral Formulas, and Field Descent

This module develops the block upper-triangular functional calculus and Fréchet-type differential
rules of `Matrix.sylvesterDivDiff`, its scalar counterpart `Matrix.bivariateDivDiff` and Kronecker
matrix `Matrix.sylvesterDivDiffMatrix`, split characteristic-polynomial, determinant, and
invertibility formulas over integral domains and fields, field-extension descent for linear vector
and two-sided matrix systems, and concrete `Fin 2` witnesses over `ℤ` and `ℚ`.

## Main declarations

* `Matrix.sylvesterDivDiff_X_pow`, `Matrix.sylvesterDivDiff_X_sq`,
  `Matrix.aeval_fromBlocks_zero₂₁`: monomial index reversal and block upper-triangular evaluation.
* `Matrix.sylvesterDivDiff_add`, `Matrix.sylvesterDivDiff_smul`, `Matrix.sylvesterDivDiff_neg`,
  `Matrix.sylvesterDivDiff_sub`, `Matrix.sylvesterDivDiffLinearMap`,
  `Matrix.sylvesterDivDiff_mul`, `Matrix.sylvesterDivDiff_comp`,
  `Matrix.sylvesterDivDiff_self_one`, `Matrix.aeval_sub_aeval_eq_sylvesterDivDiff`,
  `Matrix.isUnit_aeval_fromBlocks_zero₂₁`, `Matrix.inv_aeval_fromBlocks_zero₂₁`: linearity,
  product and chain rules, self-derivative, divided-difference identity, and block inverse formula.
* `Matrix.bivariateDivDiff`, `Matrix.bivariateDivDiff_self`, `Matrix.mul_bivariateDivDiff`,
  `Matrix.map_bivariateDivDiff`, `Matrix.sylvesterDivDiffMatrix`, `Matrix.vec_sylvesterDivDiff`,
  `Matrix.conj_vecLinearEquiv_sylvesterDivDiff`, `Matrix.sylvesterDivDiffMatrix_X_sq`,
  `Matrix.sylvesterDivDiffMatrix_map`: scalar divided differences and Kronecker representation.
* `Matrix.charpoly_sylvesterDivDiffMatrix_of_splits`, `Matrix.charpoly_sylvesterDivDiff_of_splits`,
  `Matrix.det_sylvesterDivDiffMatrix_of_splits`, `Matrix.det_sylvesterDivDiff_of_splits`,
  `Matrix.det_sylvesterDivDiffMatrix_ne_zero_iff_of_splits`,
  `Matrix.bijective_sylvesterDivDiff_iff_of_splits`,
  `Matrix.bijective_sylvesterDivDiff_iff_of_isAlgClosed`,
  `Matrix.bijective_add_mul_iff_isCoprime_charpoly`, `Matrix.bijective_add_mul_iff_of_splits`:
  split root-product formulas and Sylvester-sum invertibility criteria.
* `Matrix.exists_mulVec_eq_map_iff`, `Matrix.exists_mulVec_eq_of_injective_map`,
  `Matrix.exists_sum_mul_eq_map_iff`: field-extension descent for linear vector and matrix systems.
* `Matrix.aeval_fromBlocks_zero₂₁_fin_two_int_witness`,
  `Matrix.sylvesterDivDiff_comp_fin_two_int_witness`,
  `Matrix.bijective_add_mul_fin_two_rat_witnesses`: concrete `Fin 2` witnesses over `ℤ` and `ℚ`.

## References

* Gilbert Groenewald, Dawie Janse van Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron,
  *Solutions of the matrix equation $p(X)=A$, with polynomial function $p(\lambda)$ over field
  extensions of $\mathbb{Q}$*, arXiv:2205.15682 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Polynomial
open scoped Kronecker

/-! ### 1. Algebraic calculus of `Matrix.sylvesterDivDiff` and block upper-triangular evaluation -/

section DivDiffLinearSemiring
variable {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Additivity of `Matrix.sylvesterDivDiff` in the polynomial argument. -/
@[simp, grind =]
theorem sylvesterDivDiff_add (p q : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiff (p + q) W Y = sylvesterDivDiff p W Y + sylvesterDivDiff q W Y := by
  classical
  let term : ℕ → Matrix m n R →ₗ[R] Matrix m n R := fun k ↦
    ∑ j ∈ Finset.range k,
      (mulLeftLinearMap n R W ^ j) ∘ₗ (mulRightLinearMap m R Y ^ (k - 1 - j))
  have h1 : sylvesterDivDiff (p + q) W Y =
      ∑ k ∈ p.support ∪ q.support, (p + q).coeff k • term k := by
    rw [sylvesterDivDiff_def]
    exact Finset.sum_subset Polynomial.support_add fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_smul]
  have hp : sylvesterDivDiff p W Y = ∑ k ∈ p.support ∪ q.support, p.coeff k • term k := by
    rw [sylvesterDivDiff_def]
    exact Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_smul]
  have hq : sylvesterDivDiff q W Y = ∑ k ∈ p.support ∪ q.support, q.coeff k • term k := by
    rw [sylvesterDivDiff_def]
    exact Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_smul]
  rw [h1, hp, hq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_smul]

/-- Scalar homogeneity of `Matrix.sylvesterDivDiff` in the polynomial argument. -/
@[simp, grind =]
theorem sylvesterDivDiff_smul (r : R) (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiff (r • p) W Y = r • sylvesterDivDiff p W Y := by
  classical
  let term : ℕ → Matrix m n R →ₗ[R] Matrix m n R := fun k ↦
    ∑ j ∈ Finset.range k,
      (mulLeftLinearMap n R W ^ j) ∘ₗ (mulRightLinearMap m R Y ^ (k - 1 - j))
  have h1 : sylvesterDivDiff (r • p) W Y = ∑ k ∈ p.support, (r • p).coeff k • term k := by
    rw [sylvesterDivDiff_def]
    exact Finset.sum_subset (Polynomial.support_smul r p) fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_smul]
  rw [h1, sylvesterDivDiff_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]

/-- `Matrix.sylvesterDivDiff` bundled as an `R`-linear map in the polynomial variable `p : R[X]`. -/
noncomputable def sylvesterDivDiffLinearMap (W : Matrix m m R) (Y : Matrix n n R) :
    R[X] →ₗ[R] (Matrix m n R →ₗ[R] Matrix m n R) where
  toFun p := sylvesterDivDiff p W Y
  map_add' p q := sylvesterDivDiff_add p q W Y
  map_smul' r p := sylvesterDivDiff_smul r p W Y

/-- Definitional expansion of `Matrix.sylvesterDivDiffLinearMap`. -/
theorem sylvesterDivDiffLinearMap_def (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiffLinearMap W Y =
      { toFun := fun p ↦ sylvesterDivDiff p W Y,
        map_add' := fun p q ↦ sylvesterDivDiff_add p q W Y,
        map_smul' := fun r p ↦ sylvesterDivDiff_smul r p W Y } := by rfl

@[simp, grind =]
theorem sylvesterDivDiffLinearMap_apply (W : Matrix m m R) (Y : Matrix n n R) (p : R[X]) :
    sylvesterDivDiffLinearMap W Y p = sylvesterDivDiff p W Y := by rfl

/-- Explicit evaluation of `sylvesterDivDiff (X ^ 2) W Y Z = W * Z + Z * Y`. -/
@[simp, grind =]
theorem sylvesterDivDiff_X_sq (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    sylvesterDivDiff (X ^ 2) W Y Z = W * Z + Z * Y := by
  rw [← monomial_one_right_eq_X_pow, sylvesterDivDiff_monomial, one_smul, Finset.sum_range_succ,
    Finset.sum_range_one]
  change (mulLeftLinearMap n R W ^ 0) ((mulRightLinearMap m R Y ^ 1) Z) +
    (mulLeftLinearMap n R W ^ 1) ((mulRightLinearMap m R Y ^ 0) Z) = W * Z + Z * Y
  rw [pow_zero, pow_zero, pow_one, pow_one, one_apply_eq_self, one_apply_eq_self,
    mulLeftLinearMap_apply, mulRightLinearMap_apply, add_comm]

end DivDiffLinearSemiring

section DivDiffLinearRing
variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- Negation in the polynomial slot of `Matrix.sylvesterDivDiff`. -/
@[simp, grind =]
theorem sylvesterDivDiff_neg (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiff (-p) W Y = -sylvesterDivDiff p W Y :=
  (sylvesterDivDiffLinearMap W Y).map_neg p

/-- Subtraction in the polynomial slot of `Matrix.sylvesterDivDiff`. -/
@[simp, grind =]
theorem sylvesterDivDiff_sub (p q : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiff (p - q) W Y = sylvesterDivDiff p W Y - sylvesterDivDiff q W Y :=
  (sylvesterDivDiffLinearMap W Y).map_sub p q

end DivDiffLinearRing

section BlockEvalSemiring
variable {m n R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Monomial divided-difference evaluation with reversed summation index:
`sylvesterDivDiff (X ^ k) W Y Z = ∑ j ∈ Finset.range k, W ^ (k - 1 - j) * Z * Y ^ j`. -/
theorem sylvesterDivDiff_X_pow (k : ℕ) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    sylvesterDivDiff (X ^ k) W Y Z = ∑ j ∈ Finset.range k, W ^ (k - 1 - j) * Z * Y ^ j := by
  rw [← monomial_one_right_eq_X_pow, sylvesterDivDiff_monomial, one_smul]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, pow_mulLeftLinearMap,
    pow_mulRightLinearMap, mulLeftLinearMap_apply, mulRightLinearMap_apply, Matrix.mul_assoc]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  rw [Nat.sub_sub_self hj']

private lemma fromBlocks_zero₂₁_pow (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R)
    (k : ℕ) :
    (fromBlocks W Z 0 Y) ^ k = fromBlocks (W ^ k) (sylvesterDivDiff (X ^ k) W Y Z) 0 (Y ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, pow_zero, ← C_1, sylvesterDivDiff_C, LinearMap.zero_apply,
      fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ]
    refine congrArg (fun M ↦ fromBlocks (W ^ (k + 1)) M 0 (Y ^ (k + 1))) ?_
    rw [sylvesterDivDiff_X_pow, sylvesterDivDiff_X_pow, Finset.sum_range_succ',
      Nat.add_sub_cancel, pow_zero, Matrix.mul_one, Matrix.sum_mul, add_comm]
    refine congrArg (· + W ^ k * Z) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hsub : k - (j + 1) = k - 1 - j := by omega
    rw [hsub, pow_succ, Matrix.mul_assoc]

/-- **Block upper-triangular polynomial evaluation.** Evaluating a polynomial `p : R[X]` at the
block upper-triangular matrix `fromBlocks W Z 0 Y` puts `aeval W p` and `aeval Y p` on the block
diagonal and `sylvesterDivDiff p W Y Z` in the `(1, 2)` block. -/
theorem aeval_fromBlocks_zero₂₁ (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R)
    (p : R[X]) :
    aeval (fromBlocks W Z 0 Y) p =
      fromBlocks (aeval W p) (sylvesterDivDiff p W Y Z) 0 (aeval Y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, fromBlocks_add, add_zero, map_add, map_add, sylvesterDivDiff_add,
      LinearMap.add_apply]
  | monomial k r =>
    have hmon : monomial k r = r • X ^ k := by rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    rw [hmon, AlgHom.map_smul_of_tower, map_pow, aeval_X, fromBlocks_zero₂₁_pow, fromBlocks_smul,
      smul_zero, AlgHom.map_smul_of_tower, map_pow, aeval_X, AlgHom.map_smul_of_tower, map_pow,
      aeval_X, sylvesterDivDiff_smul, LinearMap.smul_apply]

/-- **Leibniz product rule for `Matrix.sylvesterDivDiff`.** -/
theorem sylvesterDivDiff_mul (p q : R[X]) (W : Matrix m m R) (Y : Matrix n n R)
    (Z : Matrix m n R) :
    sylvesterDivDiff (p * q) W Y Z =
      aeval W p * sylvesterDivDiff q W Y Z + sylvesterDivDiff p W Y Z * aeval Y q := by
  have h := aeval_fromBlocks_zero₂₁ W Y Z (p * q)
  rw [map_mul, aeval_fromBlocks_zero₂₁, aeval_fromBlocks_zero₂₁, fromBlocks_multiply] at h
  exact (fromBlocks_inj.mp h).2.1.symm

/-- **Chain rule for `Matrix.sylvesterDivDiff`.** -/
theorem sylvesterDivDiff_comp (p q : R[X]) (W : Matrix m m R) (Y : Matrix n n R)
    (Z : Matrix m n R) :
    sylvesterDivDiff (p.comp q) W Y Z =
      sylvesterDivDiff p (aeval W q) (aeval Y q) (sylvesterDivDiff q W Y Z) := by
  have h := aeval_fromBlocks_zero₂₁ W Y Z (p.comp q)
  rw [aeval_comp, aeval_fromBlocks_zero₂₁, aeval_fromBlocks_zero₂₁] at h
  exact (fromBlocks_inj.mp h).2.1.symm

/-- **Self-derivative identity for `Matrix.sylvesterDivDiff`.** Evaluating `sylvesterDivDiff p W W`
at the identity matrix `1` yields `aeval W p.derivative`. -/
theorem sylvesterDivDiff_self_one (p : R[X]) (W : Matrix m m R) :
    sylvesterDivDiff p W W 1 = aeval W p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [sylvesterDivDiff_add, LinearMap.add_apply, hp, hq, derivative_add, map_add]
  | monomial k r =>
    have hmon : monomial k r = r • X ^ k := by rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    cases k with
    | zero =>
      rw [monomial_zero_left, sylvesterDivDiff_C, LinearMap.zero_apply, derivative_C, map_zero]
    | succ k =>
      rw [hmon, sylvesterDivDiff_smul, LinearMap.smul_apply, sylvesterDivDiff_X_pow,
        derivative_smul, derivative_X_pow, AlgHom.map_smul_of_tower]
      refine congrArg (r • ·) ?_
      have hterm : ∀ j ∈ Finset.range (k + 1), W ^ (k + 1 - 1 - j) * 1 * W ^ j = W ^ k := by
        intro j hj
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Matrix.mul_one, ← pow_add, Nat.add_sub_cancel, Nat.sub_add_cancel hj']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, map_mul,
        map_natCast, map_natCast, map_pow, aeval_X, Nat.add_sub_cancel, nsmul_eq_mul]

end BlockEvalSemiring

section DivDiffCalculusRing
variable {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Matrix divided-difference identity**: `p(X₁) - p(X₂) = sylvesterDivDiff p X₁ X₂ (X₁ - X₂)`.
-/
theorem aeval_sub_aeval_eq_sylvesterDivDiff (p : R[X]) (X₁ X₂ : Matrix m m R) :
    aeval X₁ p - aeval X₂ p = sylvesterDivDiff p X₁ X₂ (X₁ - X₂) := by
  have h := sylvesterDivDiff_sylvesterMap_apply p X₁ X₂ (1 : Matrix m m R)
  simpa [sylvesterMap_apply] using h.symm

/-- Invertibility of `aeval (fromBlocks W Z 0 Y) p` from invertibility of `aeval W p` and
`aeval Y p`. -/
theorem isUnit_aeval_fromBlocks_zero₂₁ {W : Matrix m m R} {Y : Matrix n n R} (Z : Matrix m n R)
    {p : R[X]} (hW : IsUnit (aeval W p)) (hY : IsUnit (aeval Y p)) :
    IsUnit (aeval (fromBlocks W Z 0 Y) p) := by
  rw [aeval_fromBlocks_zero₂₁, isUnit_fromBlocks_zero₂₁]
  exact ⟨hW, hY⟩

/-- **Explicit inverse of `aeval (fromBlocks W Z 0 Y) p`** when `aeval W p` and `aeval Y p` are
units. -/
theorem inv_aeval_fromBlocks_zero₂₁ {W : Matrix m m R} {Y : Matrix n n R} (Z : Matrix m n R)
    {p : R[X]} (hW : IsUnit (aeval W p)) (hY : IsUnit (aeval Y p)) :
    (aeval (fromBlocks W Z 0 Y) p)⁻¹ =
      fromBlocks (aeval W p)⁻¹ (-(aeval W p)⁻¹ * sylvesterDivDiff p W Y Z * (aeval Y p)⁻¹)
        0 (aeval Y p)⁻¹ := by
  rw [aeval_fromBlocks_zero₂₁, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hW hY)]
  simp [Matrix.neg_mul]

end DivDiffCalculusRing

/-! ### 3. Bivariate divided difference, Kronecker representation, and split spectral formulas -/

section BivariateDivDiff

/-- Scalar bivariate divided difference of `p : R[X]` at `(s, t) : R × R`, summing
`p.coeff k * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j)` over `k ∈ p.support`. -/
def bivariateDivDiff {R : Type*} [Semiring R] (p : R[X]) (s t : R) : R :=
  ∑ k ∈ p.support, p.coeff k * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j)

section Semiring
variable {R S : Type*} [Semiring R] [Semiring S]

/-- Definitional expansion of `Matrix.bivariateDivDiff`. -/
theorem bivariateDivDiff_def (p : R[X]) (s t : R) :
    bivariateDivDiff p s t =
      ∑ k ∈ p.support, p.coeff k * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j) := by rfl

/-- The bivariate divided difference of the zero polynomial is `0`. -/
@[simp, grind =]
theorem bivariateDivDiff_zero (s t : R) : bivariateDivDiff (0 : R[X]) s t = 0 := by
  simp [bivariateDivDiff_def]

/-- Bivariate divided difference of a monomial `monomial k r`. -/
theorem bivariateDivDiff_monomial (k : ℕ) (r s t : R) :
    bivariateDivDiff (monomial k r) s t = r * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [bivariateDivDiff_def, support_monomial k hr, Finset.sum_singleton, coeff_monomial_same]

/-- The bivariate divided difference of a constant polynomial `C r` is `0`. -/
@[simp, grind =]
theorem bivariateDivDiff_C (r s t : R) : bivariateDivDiff (C r) s t = 0 := by
  rw [← monomial_zero_left, bivariateDivDiff_monomial, Finset.range_zero, Finset.sum_empty,
    mul_zero]

/-- The bivariate divided difference of `X` is `1`. -/
@[simp, grind =]
theorem bivariateDivDiff_X (s t : R) : bivariateDivDiff (X : R[X]) s t = 1 := by
  rw [← monomial_one_one_eq_X, bivariateDivDiff_monomial, one_mul, Finset.sum_range_one]; simp

/-- Bivariate divided difference of `X ^ k`: `∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j)`. -/
theorem bivariateDivDiff_X_pow (k : ℕ) (s t : R) :
    bivariateDivDiff (X ^ k : R[X]) s t = ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j) := by
  rw [← monomial_one_right_eq_X_pow, bivariateDivDiff_monomial, one_mul]

/-- Additivity of `Matrix.bivariateDivDiff` in the polynomial argument. -/
@[simp, grind =]
theorem bivariateDivDiff_add (p q : R[X]) (s t : R) :
    bivariateDivDiff (p + q) s t = bivariateDivDiff p s t + bivariateDivDiff q s t := by
  classical
  let term : ℕ → R := fun k ↦ ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j)
  have h1 : bivariateDivDiff (p + q) s t =
      ∑ k ∈ p.support ∪ q.support, (p + q).coeff k * term k :=
    Finset.sum_subset Polynomial.support_add fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_mul]
  have hp : bivariateDivDiff p s t = ∑ k ∈ p.support ∪ q.support, p.coeff k * term k :=
    Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_mul]
  have hq : bivariateDivDiff q s t = ∑ k ∈ p.support ∪ q.support, q.coeff k * term k :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_mul]
  rw [h1, hp, hq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul]

/-- `Matrix.bivariateDivDiff` commutes with ring homomorphisms. -/
theorem map_bivariateDivDiff (φ : R →+* S) (p : R[X]) (s t : R) :
    φ (bivariateDivDiff p s t) = bivariateDivDiff (p.map φ) (φ s) (φ t) := by
  classical
  let term : ℕ → S := fun k ↦ ∑ j ∈ Finset.range k, φ t ^ j * φ s ^ (k - 1 - j)
  have hmap : bivariateDivDiff (p.map φ) (φ s) (φ t) =
      ∑ k ∈ p.support, (p.map φ).coeff k * term k := by
    rw [bivariateDivDiff_def]
    exact Finset.sum_subset (Polynomial.support_map_subset φ p) fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_mul]
  rw [bivariateDivDiff_def, map_sum, hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, coeff_map, map_sum]
  exact congrArg (φ (p.coeff k) * ·) (Finset.sum_congr rfl fun j _ ↦ by simp)

/-- On the diagonal `(s, s)`, `bivariateDivDiff p s s` equals `p.derivative.eval s`. -/
@[simp, grind =]
theorem bivariateDivDiff_self (p : R[X]) (s : R) :
    bivariateDivDiff p s s = p.derivative.eval s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [bivariateDivDiff_add, hp, hq, derivative_add, eval_add]
  | monomial k r =>
    cases k with
    | zero => rw [monomial_zero_left, bivariateDivDiff_C, derivative_C, eval_zero]
    | succ k =>
      rw [bivariateDivDiff_monomial, derivative_monomial]
      have hterm : ∀ j ∈ Finset.range (k + 1), s ^ j * s ^ (k + 1 - 1 - j) = s ^ k := by
        intro j hj
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le hj']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, eval_monomial,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]

end Semiring

/-- Scalar divided-difference identity: `(s - t) * bivariateDivDiff p s t = p.eval s - p.eval t`
over any commutative ring `R`. -/
theorem mul_bivariateDivDiff {R : Type*} [CommRing R] (p : R[X]) (s t : R) :
    (s - t) * bivariateDivDiff p s t = p.eval s - p.eval t := by
  rw [bivariateDivDiff_def, Finset.mul_sum, eval_eq_sum_range, eval_eq_sum_range]
  have h1 : ∑ k ∈ p.support, (s - t) *
        (p.coeff k * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j)) =
      ∑ k ∈ p.support, p.coeff k * (s ^ k - t ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgeom : (s - t) * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j) = s ^ k - t ^ k := by
      have hswap : ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j) =
          ∑ j ∈ Finset.range k, s ^ j * t ^ (k - 1 - j) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
        rw [Nat.sub_sub_self hj', mul_comm]
      rw [hswap, mul_comm, geom_sum₂_mul s t k]
    calc
      (s - t) * (p.coeff k * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j))
        = p.coeff k * ((s - t) * ∑ j ∈ Finset.range k, t ^ j * s ^ (k - 1 - j)) := by ring
      _ = p.coeff k * (s ^ k - t ^ k) := by rw [hgeom]
  rw [h1]
  simp only [mul_sub, Finset.sum_sub_distrib, ← eval_eq_sum_range, eval_eq_sum, sum_def]

end BivariateDivDiff

section KroneckerDivDiffMatrix

/-- The `(n × m) × (n × m)` Kronecker matrix representing `Matrix.sylvesterDivDiff p W Y` in
column-stacking vectorization coordinates:
`∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k, (Yᵀ ^ j) ⊗ₖ (W ^ (k - 1 - j))`. -/
def sylvesterDivDiffMatrix {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    Matrix (n × m) (n × m) R :=
  ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k, (Yᵀ ^ j) ⊗ₖ (W ^ (k - 1 - j))

section CommSemiring
variable {m n R S : Type*} [CommSemiring R] [CommSemiring S]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Definitional expansion of `Matrix.sylvesterDivDiffMatrix`. -/
theorem sylvesterDivDiffMatrix_def (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiffMatrix p W Y =
      ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k, (Yᵀ ^ j) ⊗ₖ (W ^ (k - 1 - j)) := by rfl

/-- Vectorizing `sylvesterDivDiff p W Y Z` turns it into matrix-vector multiplication by
`sylvesterDivDiffMatrix p W Y`. -/
theorem vec_sylvesterDivDiff (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) (Z : Matrix m n R) :
    (sylvesterDivDiff p W Y Z).vec = sylvesterDivDiffMatrix p W Y *ᵥ Z.vec := by
  rw [sylvesterDivDiff_apply, sylvesterDivDiffMatrix_def, vec_sum, sum_mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vec_smul, smul_mulVec, vec_sum, sum_mulVec]
  refine congrArg (p.coeff k • ·) ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  rw [Nat.sub_sub_self hj', kronecker_mulVec_vec, ← transpose_pow, transpose_transpose]

/-- Conjugating `sylvesterDivDiff p W Y` by `vecLinearEquiv R` yields
`(sylvesterDivDiffMatrix p W Y).mulVecLin`. -/
theorem conj_vecLinearEquiv_sylvesterDivDiff (p : R[X]) (W : Matrix m m R) (Y : Matrix n n R) :
    (vecLinearEquiv R).conj (sylvesterDivDiff p W Y) =
      (sylvesterDivDiffMatrix p W Y).mulVecLin := by
  apply LinearMap.ext; intro v
  rw [LinearEquiv.conj_apply_apply, vecLinearEquiv_apply, vec_sylvesterDivDiff, mulVecLin_apply,
    vec_vecLinearEquiv_symm]

/-- At `X ^ 2`, `sylvesterDivDiffMatrix (X ^ 2) W Y = kroneckerSum Yᵀ W = Yᵀ ⊗ₖ 1 + 1 ⊗ₖ W`. -/
@[simp, grind =]
theorem sylvesterDivDiffMatrix_X_sq (W : Matrix m m R) (Y : Matrix n n R) :
    sylvesterDivDiffMatrix (X ^ 2) W Y = kroneckerSum Yᵀ W := by
  by_cases h10 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have hmon : (X ^ 2 : R[X]) = monomial 2 1 := (monomial_one_right_eq_X_pow 2).symm
    rw [hmon, sylvesterDivDiffMatrix_def, support_monomial 2 h10, Finset.sum_singleton,
      coeff_monomial_same, one_smul, Finset.sum_range_succ, Finset.sum_range_one]
    change (Yᵀ ^ 0) ⊗ₖ (W ^ 1) + (Yᵀ ^ 1) ⊗ₖ (W ^ 0) = kroneckerSum Yᵀ W
    rw [pow_zero, pow_zero, pow_one, pow_one, kroneckerSum_def, add_comm]

/-- `Matrix.sylvesterDivDiffMatrix` commutes with ring homomorphisms. -/
theorem sylvesterDivDiffMatrix_map (φ : R →+* S) (p : R[X]) (W : Matrix m m R)
    (Y : Matrix n n R) :
    (sylvesterDivDiffMatrix p W Y).map φ =
      sylvesterDivDiffMatrix (p.map φ) (W.map φ) (Y.map φ) := by
  classical
  let termS : ℕ → Matrix (n × m) (n × m) S := fun k ↦
    ∑ j ∈ Finset.range k, ((Y.map φ)ᵀ ^ j) ⊗ₖ ((W.map φ) ^ (k - 1 - j))
  have hrhs : sylvesterDivDiffMatrix (p.map φ) (W.map φ) (Y.map φ) =
      ∑ k ∈ p.support, (p.map φ).coeff k • termS k := by
    rw [sylvesterDivDiffMatrix_def]
    exact Finset.sum_subset (Polynomial.support_map_subset φ p) fun k _ hk ↦ by
      rw [notMem_support_iff.mp hk, zero_smul]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [hrhs, sylvesterDivDiffMatrix_def]
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coeff_map,
    kroneckerMap_apply, map_sum, map_mul, termS]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (φ (p.coeff k) * ·)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hY : φ ((Yᵀ ^ j) i₁ j₁) = ((Y.map φ)ᵀ ^ j) i₁ j₁ := by
    have hm := congr_fun₂ (map_pow (RingHom.mapMatrix φ) Yᵀ j) i₁ j₁
    simpa [RingHom.mapMatrix_apply, transpose_map] using hm
  have hW : φ ((W ^ (k - 1 - j)) i₂ j₂) = ((W.map φ) ^ (k - 1 - j)) i₂ j₂ := by
    have hm := congr_fun₂ (map_pow (RingHom.mapMatrix φ) W (k - 1 - j)) i₂ j₂
    simpa [RingHom.mapMatrix_apply] using hm
  rw [hY, hW]

end CommSemiring

end KroneckerDivDiffMatrix

section SplitSpectralFormulas

private lemma charpoly_unit_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (P.val * M * (P⁻¹ : (Matrix n n R)ˣ).val).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]

private lemma roots_of_isUpperTriangular {n K : Type*} [Fintype n] [LinearOrder n]
    [CommRing K] [IsDomain K] {T : Matrix n n K} (hT : T.IsUpperTriangular) :
    T.charpoly.roots = Finset.univ.val.map fun i ↦ T i i := by
  rw [Matrix.charpoly_of_isUpperTriangular T hT,
    show (∏ i : n, (X - C (T i i))) =
      ((Finset.univ.val.map fun i : n ↦ T i i).map fun a ↦ X - C a).prod by
        rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

private lemma isUpperTriangular_reindex_toLex_kronecker {p q : ℕ} {R : Type*} [MulZeroClass R]
    {T₁ : Matrix (Fin p) (Fin p) R} {T₂ : Matrix (Fin q) (Fin q) R}
    (h₁ : T₁.IsUpperTriangular) (h₂ : T₂.IsUpperTriangular) :
    ((T₁ ⊗ₖ T₂).reindex toLex toLex).IsUpperTriangular := by
  intro i j hij; have hij' : j < i := hij
  change (T₁ ⊗ₖ T₂) (ofLex i) (ofLex j) = 0; rw [kronecker_apply]
  rcases Prod.Lex.lt_iff.mp hij' with hlt | ⟨_, hlt⟩
  · rw [h₁ hlt, zero_mul]
  · rw [h₂ hlt, mul_zero]

private lemma isUpperTriangular_pow {d : ℕ} {R : Type*} [Semiring R]
    {T : Matrix (Fin d) (Fin d) R} (hT : T.IsUpperTriangular) :
    ∀ k : ℕ, (T ^ k).IsUpperTriangular
  | 0 => pow_zero T ▸ blockTriangular_one
  | k + 1 => pow_succ T k ▸ (isUpperTriangular_pow hT k).mul hT

private lemma diag_of_isUpperTriangular_pow {d : ℕ} {R : Type*} [Semiring R]
    {T : Matrix (Fin d) (Fin d) R} (hT : T.IsUpperTriangular) :
    ∀ (k : ℕ) (i : Fin d), (T ^ k) i i = (T i i) ^ k
  | 0, _ => by simp
  | k + 1, i => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single i,
      diag_of_isUpperTriangular_pow hT k i]
    · intro b _ hb
      rcases lt_trichotomy i b with hlt | rfl | hgt
      · rw [hT hlt, mul_zero]
      · exact (hb rfl).elim
      · rw [isUpperTriangular_pow hT k hgt, zero_mul]
    · simp

private lemma prod_map_product_map {α β α' β' M : Type*} [CommMonoid M]
    (s : Multiset α) (t : Multiset β) (f : α → α') (g : β → β') (h : α' × β' → M) :
    (((s.map f) ×ˢ (t.map g)).map h).prod =
      ((s ×ˢ t).map fun ab ↦ h (f ab.1, g ab.2)).prod := by
  rw [Multiset.prod_map_product_eq_prod_prod, Multiset.prod_map_product_eq_prod_prod]
  simp [Multiset.map_map]

private lemma exists_upperTriangular_reindex_fin {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] [IsAlgClosed K] (A : Matrix m m K) :
    ∃ (T : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K)
      (P : (Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K)ˣ),
      T.IsUpperTriangular ∧ T.charpoly = A.charpoly ∧
      P.val * A.reindex (Fintype.equivFin m) (Fintype.equivFin m) *
        (P⁻¹ : (Matrix _ _ K)ˣ).val = T := by
  let A₀ : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K :=
    A.reindex (Fintype.equivFin m) (Fintype.equivFin m)
  let U : PaperLib.ModuleWithEndo K := ⟨Fin (Fintype.card m) → K, A₀.mulVecLin⟩
  obtain ⟨ι, hfin, hord, b, _, h_up, _, _⟩ :=
    PaperLib.ModuleWithEndo.hasSplitSpectrum_of_isAlgClosed U
  have hcard : Fintype.card ι = Fintype.card m := by
    simpa [U] using (Module.finrank_eq_card_basis b).symm
  let e : ι ≃o Fin (Fintype.card m) := (Fintype.orderIsoFinOfCardEq ι hcard).symm
  let b' : Module.Basis (Fin (Fintype.card m)) K (Fin (Fintype.card m) → K) := b.reindex e.toEquiv
  let bStd := Pi.basisFun K (Fin (Fintype.card m))
  let P : (Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K)ˣ :=
    ⟨LinearMap.toMatrix bStd b' LinearMap.id, LinearMap.toMatrix b' bStd LinearMap.id,
     by rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id],
     by rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]⟩
  let T : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K :=
    LinearMap.toMatrix b' b' A₀.mulVecLin
  have hconj : P.val * A₀ * (P⁻¹ : (Matrix _ _ K)ˣ).val = T := by
    have hA₀ : A₀ = LinearMap.toMatrix bStd bStd A₀.mulVecLin := by ext i j; simp [bStd]
    change LinearMap.toMatrix bStd b' LinearMap.id * A₀ *
      LinearMap.toMatrix b' bStd LinearMap.id = LinearMap.toMatrix b' b' A₀.mulVecLin
    conv_lhs => rw [hA₀]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  have hT_ut : T.IsUpperTriangular := fun i j hij ↦ by
    have he : e.symm j < e.symm i := e.symm.lt_iff_lt.mpr hij
    simpa [T, b', LinearMap.toMatrix_apply, U] using h_up (e.symm j) (e.symm i) he
  exact ⟨T, P, hT_ut,
    hconj ▸ (charpoly_unit_conj P A₀).trans (charpoly_reindex (Fintype.equivFin m) A), hconj⟩

private lemma unit_conj_pow {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    ∀ k : ℕ, P.val * M ^ k * (P⁻¹ : (Matrix n n R)ˣ).val =
      (P.val * M * (P⁻¹ : (Matrix n n R)ˣ).val) ^ k
  | 0 => by simp [P.mul_inv]
  | k + 1 => by
    rw [pow_succ, pow_succ, ← unit_conj_pow P M k]
    calc P.val * (M ^ k * M) * (P⁻¹ : (Matrix n n R)ˣ).val
        = P.val * M ^ k * ((P⁻¹ : (Matrix n n R)ˣ).val * P.val) * M *
            (P⁻¹ : (Matrix n n R)ˣ).val := by rw [P.inv_mul]; simp [Matrix.mul_assoc]
      _ = P.val * M ^ k * (P⁻¹ : (Matrix n n R)ˣ).val *
            (P.val * M * (P⁻¹ : (Matrix n n R)ˣ).val) := by simp [Matrix.mul_assoc]

private lemma reindex_pow {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Semiring R] (σ : α ≃ β) (A : Matrix α α R) :
    ∀ r : ℕ, (A ^ r).reindex σ σ = (A.reindex σ σ) ^ r
  | 0 => by ext i j; simp [Matrix.one_apply]
  | r + 1 => by
    rw [pow_succ, pow_succ, ← reindex_pow σ A r]
    ext i j; simp [Matrix.mul_apply, ← σ.symm.sum_comp]

private lemma charpoly_sylvesterDivDiffMatrix_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (p : K[X]) (W : Matrix m m K) (Y : Matrix n n K) :
    (sylvesterDivDiffMatrix p W Y).charpoly =
      ((W.charpoly.roots ×ˢ Y.charpoly.roots).map
        fun pq ↦ X - C (bivariateDivDiff p pq.1 pq.2)).prod := by
  obtain ⟨TW, PW, hTW, hcpW, hPW⟩ := exists_upperTriangular_reindex_fin W
  obtain ⟨TY, PY, hTY, hcpY, hPY⟩ := exists_upperTriangular_reindex_fin Yᵀ
  have hcpY' : TY.charpoly = Y.charpoly := hcpY.trans (charpoly_transpose Y)
  let e := (Fintype.equivFin n).prodCongr (Fintype.equivFin m)
  let PQ : (Matrix (Fin (Fintype.card n) × Fin (Fintype.card m))
      (Fin (Fintype.card n) × Fin (Fintype.card m)) K)ˣ :=
    ⟨PY.val ⊗ₖ PW.val, (PY⁻¹ : (Matrix _ _ K)ˣ).val ⊗ₖ (PW⁻¹ : (Matrix _ _ K)ˣ).val,
     by rw [← mul_kronecker_mul, PY.mul_inv, PW.mul_inv, one_kronecker_one],
     by rw [← mul_kronecker_mul, PY.inv_mul, PW.inv_mul, one_kronecker_one]⟩
  let M : Matrix (Fin (Fintype.card n) × Fin (Fintype.card m))
      (Fin (Fintype.card n) × Fin (Fintype.card m)) K :=
    ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k, (TY ^ j) ⊗ₖ (TW ^ (k - 1 - j))
  have hreindex : (sylvesterDivDiffMatrix p W Y).reindex e e =
      ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k,
        ((Yᵀ.reindex (Fintype.equivFin n) (Fintype.equivFin n)) ^ j) ⊗ₖ
          ((W.reindex (Fintype.equivFin m) (Fintype.equivFin m)) ^ (k - 1 - j)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [sylvesterDivDiffMatrix_def]
    simp only [reindex_apply, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      kroneckerMap_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (p.coeff k • ·)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hY' := congr_fun₂ (reindex_pow (Fintype.equivFin n) Yᵀ j) i₁ j₁
    have hW' := congr_fun₂ (reindex_pow (Fintype.equivFin m) W (k - 1 - j)) i₂ j₂
    simpa [e, reindex_apply] using congrArg₂ (· * ·) hY' hW'
  have hconj : PQ.val * (sylvesterDivDiffMatrix p W Y).reindex e e *
      (PQ⁻¹ : (Matrix _ _ K)ˣ).val = M := by
    rw [hreindex, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg (p.coeff k • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    change (PY.val ⊗ₖ PW.val) * _ *
      ((PY⁻¹ : (Matrix _ _ K)ˣ).val ⊗ₖ (PW⁻¹ : (Matrix _ _ K)ˣ).val) = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, unit_conj_pow, unit_conj_pow, hPY, hPW]
  have hM_ut : (M.reindex toLex toLex).IsUpperTriangular := by
    intro a b hab
    change M (ofLex a) (ofLex b) = 0
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
    exact isUpperTriangular_reindex_toLex_kronecker
      (isUpperTriangular_pow hTY j) (isUpperTriangular_pow hTW (k - 1 - j)) hab
  have hM_diag : ∀ ij : Fin (Fintype.card n) ×ₗ Fin (Fintype.card m),
      (M.reindex toLex toLex) ij ij =
        bivariateDivDiff p (TW (ofLex ij).2 (ofLex ij).2) (TY (ofLex ij).1 (ofLex ij).1) := by
    intro ij
    change M (ofLex ij) (ofLex ij) = _
    simp only [M, bivariateDivDiff_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kroneckerMap_apply, diag_of_isUpperTriangular_pow hTY, diag_of_isUpperTriangular_pow hTW]
  rw [← charpoly_reindex e (sylvesterDivDiffMatrix p W Y), ← charpoly_unit_conj PQ, hconj,
    ← charpoly_reindex toLex M, Matrix.charpoly_of_isUpperTriangular _ hM_ut,
    ← hcpW, ← hcpY', roots_of_isUpperTriangular hTW, roots_of_isUpperTriangular hTY]
  simp_rw [hM_diag]
  rw [← Equiv.prod_comp toLex, Fintype.prod_prod_type]
  change (∏ x : Fin (Fintype.card n), ∏ y : Fin (Fintype.card m),
      (X - C (bivariateDivDiff p (TW y y) (TY x x)))) = _
  rw [Finset.prod_comm, prod_map_product_map, Multiset.prod_map_product_eq_prod_prod]
  rfl

private noncomputable def domainToAlgClosure (K : Type*) [CommRing K] [IsDomain K] :
    K →+* AlgebraicClosure (FractionRing K) :=
  (algebraMap (FractionRing K) _).comp (algebraMap K (FractionRing K))

private lemma domainToAlgClosure_injective (K : Type*) [CommRing K] [IsDomain K] :
    Function.Injective (domainToAlgClosure K) :=
  (algebraMap (FractionRing K) _).injective.comp (IsFractionRing.injective K (FractionRing K))

section SplitsDomain
variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [CommRing K] [IsDomain K]

/-- **Split characteristic polynomial of `Matrix.sylvesterDivDiffMatrix`.** Over an integral domain
`K`, if `W.charpoly` and `Y.charpoly` split, `(sylvesterDivDiffMatrix p W Y).charpoly` factors as
the product of `X - C (bivariateDivDiff p a b)` over `(a, b) ∈ W.charpoly.roots ×ˢ Y.charpoly.roots`
counted with algebraic multiplicity. -/
theorem charpoly_sylvesterDivDiffMatrix_of_splits (p : K[X]) {W : Matrix m m K} {Y : Matrix n n K}
    (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    (sylvesterDivDiffMatrix p W Y).charpoly =
      ((W.charpoly.roots ×ˢ Y.charpoly.roots).map
        fun pq ↦ X - C (bivariateDivDiff p pq.1 pq.2)).prod := by
  let φ := domainToAlgClosure K
  apply Polynomial.map_injective φ (domainToAlgClosure_injective K)
  rw [← charpoly_map, sylvesterDivDiffMatrix_map, charpoly_sylvesterDivDiffMatrix_of_isAlgClosed,
    charpoly_map, charpoly_map, hW.roots_map_of_injective (domainToAlgClosure_injective K),
    hY.roots_map_of_injective (domainToAlgClosure_injective K), prod_map_product_map,
    Polynomial.map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun pq _ ↦ ?_)
  symm
  change (X - C (bivariateDivDiff p pq.1 pq.2)).map φ =
    X - C (bivariateDivDiff (p.map φ) (φ pq.1) (φ pq.2))
  rw [Polynomial.map_sub, Polynomial.map_X, map_C, map_bivariateDivDiff]

/-- **Split characteristic polynomial of the operator `Matrix.sylvesterDivDiff p W Y`.** -/
theorem charpoly_sylvesterDivDiff_of_splits (p : K[X]) {W : Matrix m m K} {Y : Matrix n n K}
    (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    (sylvesterDivDiff p W Y).charpoly =
      ((W.charpoly.roots ×ˢ Y.charpoly.roots).map
        fun pq ↦ X - C (bivariateDivDiff p pq.1 pq.2)).prod := by
  rw [← (vecLinearEquiv K).charpoly_conj (sylvesterDivDiff p W Y),
    conj_vecLinearEquiv_sylvesterDivDiff, charpoly_mulVecLin,
    charpoly_sylvesterDivDiffMatrix_of_splits p hW hY]

/-- **Split determinant formula for `Matrix.sylvesterDivDiffMatrix`.** -/
theorem det_sylvesterDivDiffMatrix_of_splits (p : K[X]) {W : Matrix m m K} {Y : Matrix n n K}
    (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    (sylvesterDivDiffMatrix p W Y).det =
      ((W.charpoly.roots ×ˢ Y.charpoly.roots).map
        fun pq ↦ bivariateDivDiff p pq.1 pq.2).prod := by
  have hcp := charpoly_sylvesterDivDiffMatrix_of_splits p hW hY
  have hs : (sylvesterDivDiffMatrix p W Y).charpoly.Splits :=
    hcp ▸ Splits.multisetProd fun f hf ↦ by
      obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hf; exact Splits.X_sub_C _
  have hroots : (sylvesterDivDiffMatrix p W Y).charpoly.roots =
      (W.charpoly.roots ×ˢ Y.charpoly.roots).map fun pq ↦ bivariateDivDiff p pq.1 pq.2 := by
    have hmap : ((W.charpoly.roots ×ˢ Y.charpoly.roots).map
        fun pq ↦ X - C (bivariateDivDiff p pq.1 pq.2)) =
        (((W.charpoly.roots ×ˢ Y.charpoly.roots).map
          fun pq ↦ bivariateDivDiff p pq.1 pq.2).map fun a ↦ X - C a) := by
      rw [Multiset.map_map]; rfl
    rw [hcp, hmap, roots_multiset_prod_X_sub_C]
  rw [det_eq_prod_roots_charpoly_of_splits hs, hroots]

/-- **Split determinant formula for the operator `Matrix.sylvesterDivDiff p W Y`.** -/
theorem det_sylvesterDivDiff_of_splits (p : K[X]) {W : Matrix m m K} {Y : Matrix n n K}
    (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    LinearMap.det (sylvesterDivDiff p W Y) =
      ((W.charpoly.roots ×ˢ Y.charpoly.roots).map
        fun pq ↦ bivariateDivDiff p pq.1 pq.2).prod := by
  have hconj : LinearMap.det ((vecLinearEquiv K).conj (sylvesterDivDiff p W Y)) =
      LinearMap.det (sylvesterDivDiff p W Y) := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [← hconj, conj_vecLinearEquiv_sylvesterDivDiff, det_mulVecLin,
    det_sylvesterDivDiffMatrix_of_splits p hW hY]

/-- Nonvanishing criterion for `(sylvesterDivDiffMatrix p W Y).det` over an integral domain when
`W.charpoly` and `Y.charpoly` split. -/
theorem det_sylvesterDivDiffMatrix_ne_zero_iff_of_splits (p : K[X]) {W : Matrix m m K}
    {Y : Matrix n n K} (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    (sylvesterDivDiffMatrix p W Y).det ≠ 0 ↔
      ∀ a ∈ W.charpoly.roots, ∀ b ∈ Y.charpoly.roots, bivariateDivDiff p a b ≠ 0 := by
  rw [det_sylvesterDivDiffMatrix_of_splits p hW hY, ne_eq, Multiset.prod_eq_zero_iff,
    Multiset.mem_map]
  exact ⟨fun h a ha b hb h0 ↦ h ⟨(a, b), Multiset.mem_product.mpr ⟨ha, hb⟩, h0⟩,
    fun h ⟨⟨a, b⟩, hmem, h0⟩ ↦
      h a (Multiset.mem_product.mp hmem).1 b (Multiset.mem_product.mp hmem).2 h0⟩

end SplitsDomain

section SplitsField
variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K]

/-- Over a field `K`, if `W.charpoly` and `Y.charpoly` split, `sylvesterDivDiff p W Y` is bijective
if and only if `bivariateDivDiff p a b ≠ 0` for all characteristic roots `a` of `W` and `b` of `Y`.
-/
theorem bijective_sylvesterDivDiff_iff_of_splits (p : K[X]) {W : Matrix m m K} {Y : Matrix n n K}
    (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    Function.Bijective (sylvesterDivDiff p W Y) ↔
      ∀ a ∈ W.charpoly.roots, ∀ b ∈ Y.charpoly.roots, bivariateDivDiff p a b ≠ 0 := by
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_sylvesterDivDiff_of_splits p hW hY, ← det_sylvesterDivDiffMatrix_of_splits p hW hY,
    det_sylvesterDivDiffMatrix_ne_zero_iff_of_splits p hW hY]

/-- Over an algebraically closed field `K`, `sylvesterDivDiff p W Y` is bijective if and only if
`bivariateDivDiff p a b ≠ 0` for all characteristic roots `a` of `W` and `b` of `Y`. -/
theorem bijective_sylvesterDivDiff_iff_of_isAlgClosed [IsAlgClosed K] (p : K[X])
    (W : Matrix m m K) (Y : Matrix n n K) :
    Function.Bijective (sylvesterDivDiff p W Y) ↔
      ∀ a ∈ W.charpoly.roots, ∀ b ∈ Y.charpoly.roots, bivariateDivDiff p a b ≠ 0 :=
  bijective_sylvesterDivDiff_iff_of_splits p (IsAlgClosed.splits _) (IsAlgClosed.splits _)

end SplitsField

section AddMulSylvester

/-- Over any commutative ring `R`, the operator `Z ↦ W * Z + Z * Y` on `Matrix m n R` is bijective
if and only if `W.charpoly` and `(-Y).charpoly` are coprime in `R[X]`. -/
theorem bijective_add_mul_iff_isCoprime_charpoly {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (W : Matrix m m R) (Y : Matrix n n R) :
    Function.Bijective (fun Z : Matrix m n R ↦ W * Z + Z * Y) ↔
      IsCoprime W.charpoly (-Y).charpoly := by
  have heq : (fun Z : Matrix m n R ↦ W * Z + Z * Y) = ⇑(W.sylvesterMap (-Y)) := by
    ext Z i j; simp [sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add]
  rw [heq, bijective_sylvesterMap_iff_isCoprime_charpoly]

/-- Over a field `K` where `W.charpoly` and `Y.charpoly` split, the operator `Z ↦ W * Z + Z * Y` is
bijective if and only if `-μ ∉ Y.charpoly.roots` for every `μ ∈ W.charpoly.roots`. -/
theorem bijective_add_mul_iff_of_splits {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K] {W : Matrix m m K} {Y : Matrix n n K}
    (hW : W.charpoly.Splits) (hY : Y.charpoly.Splits) :
    Function.Bijective (fun Z : Matrix m n K ↦ W * Z + Z * Y) ↔
      ∀ μ ∈ W.charpoly.roots, -μ ∉ Y.charpoly.roots := by
  have heq : (fun Z : Matrix m n K ↦ W * Z + Z * Y) = ⇑(sylvesterDivDiff (X ^ 2) W Y) := by
    ext Z i j; rw [sylvesterDivDiff_X_sq]
  have hdiv : ∀ a b : K, bivariateDivDiff (X ^ 2 : K[X]) a b = a + b := fun a b ↦ by
    rw [bivariateDivDiff_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
    change b ^ 0 * a ^ 1 + b ^ 1 * a ^ 0 = a + b
    rw [pow_zero, pow_zero, pow_one, pow_one, one_mul, mul_one]
  rw [heq, bijective_sylvesterDivDiff_iff_of_splits (X ^ 2) hW hY]
  exact ⟨fun h μ hμ hneg ↦ h μ hμ (-μ) hneg (by rw [hdiv, add_neg_cancel]),
    fun h μ hμ ν hν h0 ↦ h μ hμ (eq_neg_of_add_eq_zero_right (hdiv μ ν ▸ h0) ▸ hν)⟩

end AddMulSylvester

end SplitSpectralFormulas

/-! ### 4. Field descent for linear matrix systems -/

section FieldDescent

/-- **Field descent for `Matrix.mulVec` equations.** Over any field extension `K / H` and any row
index type `m` and finite column index type `n`,
`(M.map (algebraMap H K)) *ᵥ x = algebraMap H K ∘ b` is solvable over `K` if and only if
`M *ᵥ x = b` is solvable over `H`. -/
theorem exists_mulVec_eq_map_iff {H K m n : Type*} [Field H] [Field K] [Algebra H K] [Fintype n]
    (M : Matrix m n H) (b : m → H) :
    (∃ x : n → K, (M.map (algebraMap H K)) *ᵥ x = algebraMap H K ∘ b) ↔
      (∃ x : n → H, M *ᵥ x = b) := by
  constructor
  · rintro ⟨x, hx⟩
    have hker : LinearMap.ker (Algebra.linearMap H K) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (algebraMap H K).injective
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap H K) hker
    have hπ_alg : ∀ c : H, π (algebraMap H K c) = c := fun c ↦ by
      simpa using LinearMap.congr_fun hπ c
    refine ⟨fun j ↦ π (x j), funext fun i ↦ ?_⟩
    have hi := congr_arg π (congr_fun hx i)
    simp only [Function.comp_apply, hπ_alg, mulVec, dotProduct, map_apply, map_sum] at hi ⊢
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hi
    rw [← Algebra.smul_def (M i j) (x j), map_smul, smul_eq_mul]
  · rintro ⟨x, rfl⟩
    exact ⟨algebraMap H K ∘ x, funext fun i ↦ by simp [mulVec, dotProduct]⟩

/-- **Injective field descent for `Matrix.mulVec` equations.** If `(M.map (algebraMap H K)).mulVec`
is injective and `(M.map (algebraMap H K)) *ᵥ y = algebraMap H K ∘ b`, then `y` descends uniquely to
a vector `x : n → H` satisfying `M *ᵥ x = b` and `y = algebraMap H K ∘ x`. -/
theorem exists_mulVec_eq_of_injective_map {H K m n : Type*} [Field H] [Field K] [Algebra H K]
    [Fintype n] {M : Matrix m n H} {b : m → H} {y : n → K}
    (hinj : Function.Injective (M.map (algebraMap H K)).mulVec)
    (hy : (M.map (algebraMap H K)) *ᵥ y = algebraMap H K ∘ b) :
    ∃ x : n → H, M *ᵥ x = b ∧ y = algebraMap H K ∘ x := by
  obtain ⟨x, hx⟩ := (exists_mulVec_eq_map_iff M b).mp ⟨y, hy⟩
  refine ⟨x, hx, hinj ?_⟩
  rw [hy, ← hx]; ext i; simp [mulVec, dotProduct]

/-- **Field descent for two-sided linear matrix equations.** Over any field extension `K / H`,
arbitrary outer index types `l, q`, and finite inner index types `m, n`, the linear matrix equation
`∑ j : Fin k, a j • A j * X * B j = C` has a solution in `Matrix m n K` if and only if it has a
solution in `Matrix m n H`. -/
theorem exists_sum_mul_eq_map_iff {H K l m n q : Type*} [Field H] [Field K] [Algebra H K]
    [Fintype m] [Fintype n] {k : ℕ}
    (a : Fin k → H) (A : Fin k → Matrix l m H) (B : Fin k → Matrix n q H) (C : Matrix l q H) :
    (∃ X : Matrix m n K,
        (∑ j : Fin k, algebraMap H K (a j) •
          (A j).map (algebraMap H K) * X * (B j).map (algebraMap H K)) =
        C.map (algebraMap H K)) ↔
      (∃ X : Matrix m n H, (∑ j : Fin k, a j • A j * X * B j) = C) := by
  let MH : Matrix (q × l) (n × m) H := ∑ j : Fin k, a j • ((B j)ᵀ ⊗ₖ A j)
  have hvecH : ∀ X : Matrix m n H,
      (∑ j : Fin k, a j • A j * X * B j).vec = MH *ᵥ X.vec := fun X ↦ by
    rw [vec_sum, sum_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, vec_smul, smul_mulVec, kronecker_mulVec_vec,
      transpose_transpose]
  have hMH_map : MH.map (algebraMap H K) =
      ∑ j : Fin k, algebraMap H K (a j) •
        (((B j).map (algebraMap H K))ᵀ ⊗ₖ (A j).map (algebraMap H K)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [MH, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Algebra.smul_def]
  have hvecK : ∀ X : Matrix m n K,
      (∑ j : Fin k, algebraMap H K (a j) •
        (A j).map (algebraMap H K) * X * (B j).map (algebraMap H K)).vec =
        MH.map (algebraMap H K) *ᵥ X.vec := fun X ↦ by
    rw [hMH_map, vec_sum, sum_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, vec_smul, smul_mulVec, kronecker_mulVec_vec,
      transpose_transpose]
  have hC_vec : (C.map (algebraMap H K)).vec = algebraMap H K ∘ C.vec := rfl
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨v, hvH⟩ := (exists_mulVec_eq_map_iff MH C.vec).mp
      ⟨X.vec, by rw [← hvecK, hX, hC_vec]⟩
    refine ⟨(vecLinearEquiv H).symm v, vec_inj.mp ?_⟩
    rw [hvecH, vec_vecLinearEquiv_symm]; exact hvH
  · rintro ⟨X, rfl⟩
    refine ⟨X.map (algebraMap H K), vec_inj.mp ?_⟩
    rw [hvecK, hC_vec, hvecH]; ext ij; simp [mulVec, dotProduct]

end FieldDescent

/-! ### 5. Concrete nontrivial witnesses on `Fin 2` over `ℤ` and `ℚ` -/

section Witnesses

/-- Positive `Fin 2` witness over `ℤ` for `Matrix.aeval_fromBlocks_zero₂₁` at `p = X ^ 2 + X` on a
nontrivial off-diagonal block `Z = 1`. -/
theorem aeval_fromBlocks_zero₂₁_fin_two_int_witness :
    let W : Matrix (Fin 2) (Fin 2) ℤ := (2 : ℤ) • 1
    let Y : Matrix (Fin 2) (Fin 2) ℤ := (3 : ℤ) • 1
    let p : ℤ[X] := X ^ 2 + X
    aeval (fromBlocks W 1 0 Y) p =
      fromBlocks ((6 : ℤ) • 1) ((6 : ℤ) • 1) 0 ((12 : ℤ) • 1) ∧
    sylvesterDivDiff p W Y 1 = (6 : ℤ) • 1 := by
  dsimp only
  have hW : aeval ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) (X ^ 2 + X : ℤ[X]) = (6 : ℤ) • 1 := by
    rw [map_add, map_pow, aeval_X]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hY : aeval ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) (X ^ 2 + X : ℤ[X]) = (12 : ℤ) • 1 := by
    rw [map_add, map_pow, aeval_X]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hZ : sylvesterDivDiff (X ^ 2 + X : ℤ[X]) ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
      ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 = (6 : ℤ) • 1 := by
    rw [sylvesterDivDiff_add, LinearMap.add_apply, sylvesterDivDiff_X_sq, sylvesterDivDiff_X,
      LinearMap.id_apply]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact ⟨by rw [aeval_fromBlocks_zero₂₁, hW, hY, hZ], hZ⟩

/-- Chain-rule sanity witness on `Fin 2` over `ℤ`: in `sylvesterDivDiff (p.comp q) W Y Z`, the outer
divided difference acts on `Z' = sylvesterDivDiff q W Y Z` linearly rather than multiplying by `Z'`;
at `p = X`, `q = X`, `W = Y = 1`, `Z = 2 • 1`, the true value is `2 • 1` rather than `4 • 1`. -/
theorem sylvesterDivDiff_comp_fin_two_int_witness :
    sylvesterDivDiff ((X : ℤ[X]).comp X)
      (1 : Matrix (Fin 2) (Fin 2) ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ)
      ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) = (2 : ℤ) • 1 ∧
    ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ≠ (4 : ℤ) • 1 :=
  ⟨by rw [sylvesterDivDiff_comp, sylvesterDivDiff_X, sylvesterDivDiff_X, LinearMap.id_apply,
      LinearMap.id_apply],
   fun h ↦ by have h00 := congr_fun₂ h 0 0; revert h00; decide⟩

/-- Positive and negative `Fin 2` witnesses over `ℚ` for the Sylvester-sum operator
`Z ↦ W * Z + Z * Y`: `W = 1, Y = 1` is bijective (`1 + 1 = 2 ≠ 0`), whereas `W = 1, Y = -1` is
not bijective (`1 + (-1) = 0`). -/
theorem bijective_add_mul_fin_two_rat_witnesses :
    Function.Bijective
      (fun Z : Matrix (Fin 2) (Fin 2) ℚ ↦
        (1 : Matrix (Fin 2) (Fin 2) ℚ) * Z + Z * (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    ¬ Function.Bijective
      (fun Z : Matrix (Fin 2) (Fin 2) ℚ ↦
        (1 : Matrix (Fin 2) (Fin 2) ℚ) * Z + Z * (-1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  constructor
  · rw [bijective_add_mul_iff_isCoprime_charpoly]
    have hc1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).charpoly = (X - 1) ^ 2 := by
      rw [charpoly_one, Fintype.card_fin]
    have hcm1 : (-1 : Matrix (Fin 2) (Fin 2) ℚ).charpoly = (X + 1) ^ 2 := by
      rw [charpoly_neg, charpoly_one, Fintype.card_fin]
      simp only [pow_comp, sub_comp, X_comp, one_comp]; ring
    rw [hc1, hcm1]
    have hcop : IsCoprime (X - 1 : ℚ[X]) (X + 1 : ℚ[X]) :=
      ⟨-C (1 / 2 : ℚ), C (1 / 2 : ℚ), by
        have h1 : (1 : ℚ[X]) = C 1 := C_1.symm
        calc -C (1 / 2 : ℚ) * (X - 1) + C (1 / 2 : ℚ) * (X + 1)
            = C (1 / 2 : ℚ) * (1 + 1) := by ring
          _ = C (1 / 2 : ℚ) * (C 1 + C 1) := by rw [← h1]
          _ = C ((1 / 2 : ℚ) * (1 + 1)) := by rw [← C_add, ← C_mul]
          _ = 1 := by norm_num⟩
    exact hcop.pow
  · intro hbij
    have h0 : (1 : Matrix (Fin 2) (Fin 2) ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) +
        (1 : Matrix (Fin 2) (Fin 2) ℚ) * (-1 : Matrix (Fin 2) (Fin 2) ℚ) =
        (1 : Matrix (Fin 2) (Fin 2) ℚ) * 0 + 0 * (-1 : Matrix (Fin 2) (Fin 2) ℚ) := by simp
    have hval : (1 : ℚ) = 0 := by simpa using congr_fun₂ (hbij.1 h0) 0 0
    exact one_ne_zero hval

end Witnesses

end Matrix
