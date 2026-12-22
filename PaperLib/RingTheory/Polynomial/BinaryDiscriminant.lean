module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SylvesterResultant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Homogeneous Binary-Form Discriminants and Symmetric Matrix Pencils

This module develops the homogeneous Sylvester discriminant of binary forms of fixed degree `d`
over a commutative ring `R`, its $(\mathrm{GL}_1 \times \mathrm{GL}_2)$-semi-invariance and
multiple-root characterization, and its application to symmetric matrix pencils `(K, L)`:

1. **Binary forms, partial derivatives, Euler identity, and substitution**: representing
   $F(u, v) = \sum_{k=0}^d f_k u^{d-k} v^k$ by `f : Fin (d + 1) → R` (matching
   `AlgebraicGeometry.evalBinaryForm d f u v`), we define `Polynomial.binaryFormToPoly`, partial
   derivatives `Polynomial.binaryFormDerivX` ($\partial_u F$) and `Polynomial.binaryFormDerivY`
   ($\partial_v F$), linear substitution `Polynomial.binaryFormSubst`, linear-form products
   `Polynomial.prodLinearForm`, and prove Euler's identity `Polynomial.evalBinaryForm_euler`.
2. **Homogeneous binary-form discriminant (`Polynomial.binaryFormDiscr`)**: defined via
   `AlgebraicGeometry.sylvesterMat` of the partial derivatives, bridged to `Polynomial.resultant`
   and `Polynomial.discr` (`Polynomial.binaryFormDiscr_eq_discr`), characterized over algebraically
   closed fields (`Polynomial.binaryFormDiscr_eq_zero_iff_common_zero_deriv`,
   `Polynomial.binaryFormDiscr_eq_zero_iff_singular`), evaluated on linear-form products
   (`Polynomial.binaryFormDiscr_prodLinearForm`), shown $(\mathrm{GL}_1 \times
   \mathrm{GL}_2)$-semi-invariant of exact weights `(2 * (d - 1), d * (d - 1))`
   (`Polynomial.binaryFormDiscr_smul`, `Polynomial.binaryFormDiscr_subst`), and evaluated on
   $u^d + v^d$ (`Polynomial.binaryFormDiscr_sumPowBinaryForm`) for weight uniqueness over `ℚ`.
3. **Symmetric matrix pencils, Jacobi's identity, and discriminant tangency**: for `K, L` of size
   `e × e`, we define `Polynomial.pencilDetPoly` ($\det(X K + L)$),
   `Polynomial.pencilDetBinaryForm`, and `Polynomial.pencilDiscr`, prove Jacobi's derivative
   identity `Polynomial.eval_derivative_pencilDetPoly`, exact $(\mathrm{GL}_e \times
   \mathrm{GL}_2)$-semi-invariance (`Polynomial.pencilDiscr_congruence`,
   `Polynomial.pencilDiscr_linearComb`), a nondegenerate diagonal witness and universal Sylvester
   diagonal monomial coefficient $e^{e - 2} e!$
   (`Polynomial.coeff_sylvester_diag_monomial_pencilDiscr`) with weight uniqueness over `ℚ`, the
   corank-1 symmetric adjugate tangency equivalence
   `Polynomial.trace_adjugate_mul_eq_zero_iff_dotProduct`, and the virtual divisor class
   `Polynomial.discriminantPencilClass` with `[Nontrivial]` witnesses.

## Main declarations

- `Polynomial.binaryFormToPoly`, `Polynomial.binaryFormDerivX`, `Polynomial.binaryFormDerivY`,
  `Polynomial.evalBinaryForm_euler`, `Polynomial.binaryFormSubst`, `Polynomial.prodLinearForm`.
- `Polynomial.binaryFormDiscr`, `Polynomial.binaryFormDiscr_eq_discr`,
  `Polynomial.binaryFormDiscr_eq_zero_iff_common_zero_deriv`,
  `Polynomial.binaryFormDiscr_eq_zero_iff_singular`,
  `Polynomial.binaryFormDiscr_prodLinearForm`, `Polynomial.binaryFormDiscr_smul`,
  `Polynomial.binaryFormDiscr_subst`, `Polynomial.sumPowBinaryForm`,
  `Polynomial.binaryFormDiscr_sumPowBinaryForm`,
  `Polynomial.eq_two_mul_sub_one_of_binaryFormDiscr_smul_rat`,
  `Polynomial.eq_mul_sub_one_of_binaryFormDiscr_subst_rat`.
- `Polynomial.pencilDetPoly`, `Polynomial.pencilDetBinaryForm`,
  `Polynomial.eval_derivative_pencilDetPoly`, `Polynomial.pencilDiscr`,
  `Polynomial.pencilDiscr_diagonal`, `Polynomial.pencilDiscr_congruence`,
  `Polynomial.pencilDiscr_linearComb`, `Polynomial.pencilDiscr_one_diagonal_nat_ne_zero`,
  `Polynomial.coeff_sylvester_diag_monomial_pencilDiscr`,
  `Polynomial.eq_four_mul_sub_one_of_pencilDiscr_congruence_rat`,
  `Polynomial.eq_mul_sub_one_of_pencilDiscr_linearComb_rat`.
- `Polynomial.two_le_finrank_ker_of_adjugate_eq_zero`,
  `Polynomial.exists_ne_zero_trace_adjugate_mul_eq_dotProduct`,
  `Polynomial.trace_adjugate_mul_eq_zero_iff_dotProduct`.
- `Polynomial.discriminantPencilClass`, `Polynomial.exists_discriminantPencilClass_ne_zero`,
  `Polynomial.exists_discriminantPencilClass_eq_zero_of_ne_zero`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Polynomial

/-! ### Section 1: Binary Forms, Partial Derivatives, Euler Identity, and Substitution -/

section BinaryFormsSemiring

variable {R : Type*} [CommSemiring R]

/-- Dehomogenization of a degree-`d` binary form `f : Fin (d + 1) → R` to
`∑ k : Fin (d + 1), C (f k) * X ^ k.1`. -/
noncomputable def binaryFormToPoly (d : ℕ) (f : Fin (d + 1) → R) : R[X] :=
  ∑ k : Fin (d + 1), C (f k) * X ^ k.val

lemma binaryFormToPoly_def (d : ℕ) (f : Fin (d + 1) → R) :
    binaryFormToPoly d f = ∑ k : Fin (d + 1), C (f k) * X ^ k.val := rfl

@[simp, grind =]
lemma coeff_binaryFormToPoly (d : ℕ) (f : Fin (d + 1) → R) (k : ℕ) :
    (binaryFormToPoly d f).coeff k = if hk : k < d + 1 then f ⟨k, hk⟩ else 0 := by
  change (lcoeff R k) (∑ j : Fin (d + 1), C (f j) * X ^ j.val) = _
  rw [map_sum]
  by_cases hk : k < d + 1
  · simp only [hk, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [coeff_X_pow]
    · exact fun j _ hj ↦ by simp [coeff_X_pow, show k ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [coeff_X_pow, show k ≠ j.val by omega]

lemma natDegree_binaryFormToPoly_le (d : ℕ) (f : Fin (d + 1) → R) :
    (binaryFormToPoly d f).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le (f j) j.val).trans (Nat.le_of_lt_succ j.isLt)

@[simp, grind =]
lemma eval_binaryFormToPoly (d : ℕ) (f : Fin (d + 1) → R) (t : R) :
    (binaryFormToPoly d f).eval t = AlgebraicGeometry.evalBinaryForm d f 1 t := by
  change evalRingHom t (∑ k : Fin (d + 1), C (f k) * X ^ k.val) =
    f ⬝ᵥ AlgebraicGeometry.veroneseHom d 1 t
  rw [map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, dotProduct,
    AlgebraicGeometry.veroneseHom_apply, one_pow, one_mul]

lemma map_binaryFormToPoly {S : Type*} [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (f : Fin (d + 1) → R) :
    (binaryFormToPoly d f).map φ = binaryFormToPoly d (fun k ↦ φ (f k)) := by
  ext k; rw [coeff_map, coeff_binaryFormToPoly, coeff_binaryFormToPoly]; split_ifs <;> simp

lemma binaryFormToPoly_injective (d : ℕ) :
    Function.Injective (binaryFormToPoly (R := R) d) := fun f g hfg ↦ by
  ext k; simpa [k.isLt] using congrArg (fun p : R[X] ↦ p.coeff k.val) hfg

/-- Partial derivative $\partial F / \partial u$ of $F(u, v) = \sum_{k=0}^d f_k u^{d-k} v^k$:
its `k`-th coefficient is `(d - k) * f k`. -/
def binaryFormDerivX (d : ℕ) (f : Fin (d + 1) → R) : Fin d → R :=
  fun k ↦ ((d - k.val : ℕ) : R) * f ⟨k.val, by omega⟩

lemma binaryFormDerivX_def (d : ℕ) (f : Fin (d + 1) → R) :
    binaryFormDerivX d f = fun k ↦ ((d - k.val : ℕ) : R) * f ⟨k.val, by omega⟩ := rfl

@[simp, grind =]
lemma binaryFormDerivX_apply (d : ℕ) (f : Fin (d + 1) → R) (k : Fin d) :
    binaryFormDerivX d f k = ((d - k.val : ℕ) : R) * f ⟨k.val, by omega⟩ := rfl

@[simp, grind =]
lemma binaryFormDerivX_smul (d : ℕ) (c : R) (f : Fin (d + 1) → R) :
    binaryFormDerivX d (c • f) = c • binaryFormDerivX d f := by
  ext k; simp only [binaryFormDerivX_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma binaryFormDerivX_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (f : Fin (d + 1) → R) :
    (fun k ↦ φ (binaryFormDerivX d f k)) = binaryFormDerivX d (fun k ↦ φ (f k)) := by
  ext k; simp [binaryFormDerivX_apply]

/-- Partial derivative $\partial F / \partial v$ of $F(u, v) = \sum_{k=0}^d f_k u^{d-k} v^k$:
its `k`-th coefficient is `(k + 1) * f (k + 1)`. -/
def binaryFormDerivY (d : ℕ) (f : Fin (d + 1) → R) : Fin d → R :=
  fun k ↦ ((k.val + 1 : ℕ) : R) * f ⟨k.val + 1, by omega⟩

lemma binaryFormDerivY_def (d : ℕ) (f : Fin (d + 1) → R) :
    binaryFormDerivY d f = fun k ↦ ((k.val + 1 : ℕ) : R) * f ⟨k.val + 1, by omega⟩ := rfl

@[simp, grind =]
lemma binaryFormDerivY_apply (d : ℕ) (f : Fin (d + 1) → R) (k : Fin d) :
    binaryFormDerivY d f k = ((k.val + 1 : ℕ) : R) * f ⟨k.val + 1, by omega⟩ := rfl

@[simp, grind =]
lemma binaryFormDerivY_smul (d : ℕ) (c : R) (f : Fin (d + 1) → R) :
    binaryFormDerivY d (c • f) = c • binaryFormDerivY d f := by
  ext k; simp only [binaryFormDerivY_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma binaryFormDerivY_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (f : Fin (d + 1) → R) :
    (fun k ↦ φ (binaryFormDerivY d f k)) = binaryFormDerivY d (fun k ↦ φ (f k)) := by
  ext k; simp [binaryFormDerivY_apply]

private lemma evalBinaryForm_eq_sum {S : Type*} [CommSemiring S] (D : ℕ)
    (f : Fin (D + 1) → S) (u v : S) :
    AlgebraicGeometry.evalBinaryForm D f u v =
      ∑ k : Fin (D + 1), f k * (u ^ (D - k.val) * v ^ k.val) := by
  change f ⬝ᵥ AlgebraicGeometry.veroneseHom D u v = _
  exact Finset.sum_congr rfl fun k _ ↦ by rw [AlgebraicGeometry.veroneseHom_apply]

/-- Euler's homogeneous derivative identity for binary forms of degree `d + 1`:
$u \partial_u F(u, v) + v \partial_v F(u, v) = (d + 1) F(u, v)$. -/
theorem evalBinaryForm_euler (d : ℕ) (f : Fin (d + 2) → R) (u v : R) :
    u * AlgebraicGeometry.evalBinaryForm d (binaryFormDerivX (d + 1) f) u v +
      v * AlgebraicGeometry.evalBinaryForm d (binaryFormDerivY (d + 1) f) u v =
    ((d + 1 : ℕ) : R) * AlgebraicGeometry.evalBinaryForm (d + 1) f u v := by
  simp only [evalBinaryForm_eq_sum, Finset.mul_sum]
  have hX : ∑ k : Fin (d + 1),
      u * (binaryFormDerivX (d + 1) f k * (u ^ (d - k.val) * v ^ k.val)) =
      ∑ k : Fin (d + 2), ((d + 1 - k.val : ℕ) : R) * f k * (u ^ (d + 1 - k.val) * v ^ k.val) := by
    symm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [binaryFormDerivX_apply, Fin.val_castSucc]
      rw [show (⟨k.val, by omega⟩ : Fin (d + 2)) = k.castSucc from rfl,
        show d + 1 - k.val = (d - k.val) + 1 by omega, pow_succ]; ring
  have hY : ∑ k : Fin (d + 1),
      v * (binaryFormDerivY (d + 1) f k * (u ^ (d - k.val) * v ^ k.val)) =
      ∑ k : Fin (d + 2), (k.val : R) * f k * (u ^ (d + 1 - k.val) * v ^ k.val) := by
    symm; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [binaryFormDerivY_apply, Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ]
      rw [show (⟨k.val + 1, by omega⟩ : Fin (d + 2)) = k.succ from rfl]; ring
  rw [hX, hY, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← add_mul, ← add_mul, show ((d + 1 - k.val : ℕ) : R) + (k.val : R) = ((d + 1 : ℕ) : R) by
      rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)], mul_assoc]

lemma binaryFormToPoly_derivY (d : ℕ) (f : Fin (d + 2) → R) :
    binaryFormToPoly d (binaryFormDerivY (d + 1) f) = (binaryFormToPoly (d + 1) f).derivative := by
  ext k; rw [coeff_binaryFormToPoly, coeff_derivative, coeff_binaryFormToPoly]
  by_cases hk : k < d + 1
  · simp only [hk, show k + 1 < d + 2 by omega, ↓reduceDIte, binaryFormDerivY_apply,
      Nat.cast_add, Nat.cast_one]; ring
  · simp [hk, show ¬ k + 1 < d + 2 by omega]

private lemma evalBinaryForm_mul_linear {e : ℕ} (p : R[X]) (hp : p.natDegree ≤ e) (a b u v : R) :
    AlgebraicGeometry.evalBinaryForm (e + 1) (fun j ↦ ((C a * X + C b) * p).coeff j.val) u v =
      (b * u + a * v) * AlgebraicGeometry.evalBinaryForm e (fun j ↦ p.coeff j.val) u v := by
  have hcoeff : ∀ j : ℕ, ((C a * X + C b) * p).coeff j =
      b * p.coeff j + (if j = 0 then 0 else a * p.coeff (j - 1)) := fun j ↦ by
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, add_comm]; cases j <;> simp
  simp only [evalBinaryForm_eq_sum]; simp_rw [hcoeff, add_mul]; rw [Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (e + 2), b * p.coeff j.val * (u ^ (e + 1 - j.val) * v ^ j.val) =
      b * u * ∑ j : Fin (e + 1), p.coeff j.val * (u ^ (e - j.val) * v ^ j.val) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp), mul_zero, zero_mul, add_zero,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Fin.val_castSucc, show e + 1 - j.val = (e - j.val) + 1 by omega, pow_succ]; ring
  have h2 : ∑ j : Fin (e + 2),
      (if j.val = 0 then 0 else a * p.coeff (j.val - 1)) * (u ^ (e + 1 - j.val) * v ^ j.val) =
      a * v * ∑ j : Fin (e + 1), p.coeff j.val * (u ^ (e - j.val) * v ^ j.val) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, zero_mul, zero_add,
      Fin.val_succ, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  rw [h1, h2, ← add_mul]

end BinaryFormsSemiring

section BinaryFormsRing

variable {R : Type*} [CommRing R]

lemma binaryFormToPoly_derivX (d : ℕ) (f : Fin (d + 2) → R) :
    binaryFormToPoly d (binaryFormDerivX (d + 1) f) =
      C ((d + 1 : ℕ) : R) * binaryFormToPoly (d + 1) f -
        X * (binaryFormToPoly (d + 1) f).derivative := by
  ext k; rw [coeff_binaryFormToPoly, coeff_sub, coeff_C_mul, coeff_binaryFormToPoly]
  cases k with
  | zero => simp [binaryFormDerivX_apply]
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, coeff_binaryFormToPoly]
    by_cases hm : m + 1 < d + 1
    · simp only [hm, show m + 1 < d + 2 by omega, ↓reduceDIte, binaryFormDerivX_apply,
        Nat.cast_sub (show m + 1 ≤ d + 1 by omega)]; push_cast; ring
    · by_cases htop : m + 1 = d + 1
      · have hmd : m = d := by omega
        subst hmd; simp only [lt_self_iff_false, ↓reduceDIte, Nat.lt_succ_self]; push_cast; ring
      · simp [hm, show ¬ m + 1 < d + 2 by omega]

/-- Linear substitution of a degree-`d` binary form `f` by `M : Matrix (Fin 2) (Fin 2) R`,
producing `F(M 0 0 * u + M 0 1 * v, M 1 0 * u + M 1 1 * v)`. -/
noncomputable def binaryFormSubst (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (f : Fin (d + 1) → R) : Fin (d + 1) → R :=
  Matrix.vecMul f (AlgebraicGeometry.symPowMat d M)

lemma binaryFormSubst_def (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (f : Fin (d + 1) → R) :
    binaryFormSubst d M f = Matrix.vecMul f (AlgebraicGeometry.symPowMat d M) := rfl

@[simp, grind =]
theorem evalBinaryForm_subst (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (f : Fin (d + 1) → R) (u v : R) :
    AlgebraicGeometry.evalBinaryForm d (binaryFormSubst d M f) u v =
      AlgebraicGeometry.evalBinaryForm d f (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v) := by
  change (binaryFormSubst d M f) ⬝ᵥ AlgebraicGeometry.veroneseHom d u v =
    f ⬝ᵥ AlgebraicGeometry.veroneseHom d (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v)
  rw [binaryFormSubst_def, ← Matrix.dotProduct_mulVec,
    AlgebraicGeometry.symPowMat_mulVec_veroneseHom]

@[simp, grind =]
lemma binaryFormSubst_smul (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (c : R) (f : Fin (d + 1) → R) :
    binaryFormSubst d M (c • f) = c • binaryFormSubst d M f := by
  rw [binaryFormSubst_def, binaryFormSubst_def, Matrix.smul_vecMul]

@[simp, grind =]
lemma binaryFormSubst_zero (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    binaryFormSubst d M 0 = 0 := by rw [binaryFormSubst_def, Matrix.zero_vecMul]

lemma binaryFormSubst_sum {ι : Type*} (s : Finset ι) (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (f : ι → Fin (d + 1) → R) :
    binaryFormSubst d M (∑ i ∈ s, f i) = ∑ i ∈ s, binaryFormSubst d M (f i) := by
  ext j
  simp only [binaryFormSubst_def, Matrix.vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma symPowMat_apply_eq {S : Type*} [CommRing S] (d : ℕ) (M : Matrix (Fin 2) (Fin 2) S)
    (m j : Fin (d + 1)) :
    AlgebraicGeometry.symPowMat d M m j =
      ((C (M 0 0) + C (M 0 1) * X) ^ (d - m.val) * (C (M 1 0) +
          C (M 1 1) * X) ^ m.val).coeff j.val :=
  rfl

lemma binaryFormSubst_map {S : Type*} [CommRing S] (φ : R →+* S)
    (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (f : Fin (d + 1) → R) :
    (fun k ↦ φ (binaryFormSubst d M f k)) =
      binaryFormSubst d (φ.mapMatrix M) (fun k ↦ φ (f k)) := by
  have hsym : (AlgebraicGeometry.symPowMat d M).map φ =
      AlgebraicGeometry.symPowMat d (φ.mapMatrix M) := by
    ext m j
    rw [Matrix.map_apply, symPowMat_apply_eq, symPowMat_apply_eq, ← coeff_map, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_C, map_C, map_X]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  ext j; simp only [binaryFormSubst_def, Matrix.vecMul, dotProduct, map_sum, map_mul]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (φ (f m) * ·) (congrFun (congrFun hsym m) j)

/-- Degree-`e` binary form representing $\prod_{i=0}^{e-1} (\ell_i u + k_i v)$. -/
noncomputable def prodLinearForm {e : ℕ} (k ℓ : Fin e → R) : Fin (e + 1) → R :=
  fun j ↦ (∏ i : Fin e, (C (k i) * X + C (ℓ i))).coeff j.val

lemma prodLinearForm_def {e : ℕ} (k ℓ : Fin e → R) :
    prodLinearForm k ℓ = fun j ↦ (∏ i : Fin e, (C (k i) * X + C (ℓ i))).coeff j.val := rfl

@[simp, grind =]
lemma prodLinearForm_apply {e : ℕ} (k ℓ : Fin e → R) (j : Fin (e + 1)) :
    prodLinearForm k ℓ j = (∏ i : Fin e, (C (k i) * X + C (ℓ i))).coeff j.val := rfl

private lemma natDegree_prod_linear_le {e : ℕ} (k ℓ : Fin e → R) :
    (∏ i : Fin e, (C (k i) * X + C (ℓ i))).natDegree ≤ e := by
  have h1 : ∀ i : Fin e, (C (k i) * X + C (ℓ i)).natDegree ≤ 1 := fun i ↦
    (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simpa [natDegree_C] using (natDegree_X_le (R := R)))) (by simp))
  exact (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans (by simp))

@[simp, grind =]
lemma binaryFormToPoly_prodLinearForm {e : ℕ} (k ℓ : Fin e → R) :
    binaryFormToPoly e (prodLinearForm k ℓ) = ∏ i : Fin e, (C (k i) * X + C (ℓ i)) := by
  ext j; rw [coeff_binaryFormToPoly]
  by_cases hj : j < e + 1
  · simp [hj, prodLinearForm_apply]
  · simp only [hj, ↓reduceDIte]
    exact (coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_prod_linear_le k ℓ) (by omega))).symm

lemma prodLinearForm_map {S : Type*} [CommRing S] (φ : R →+* S) {e : ℕ} (k ℓ : Fin e → R) :
    (fun j ↦ φ (prodLinearForm k ℓ j)) = prodLinearForm (fun i ↦ φ (k i)) (fun i ↦ φ (ℓ i)) := by
  ext j; simp only [prodLinearForm_apply, ← coeff_map, Polynomial.map_prod, Polynomial.map_add,
    Polynomial.map_mul, map_C, map_X]

/-- Evaluating `Polynomial.prodLinearForm k ℓ` at `(u, v)` gives
$\prod_{i=0}^{e-1} (\ell_i u + k_i v)$. -/
@[simp, grind =]
theorem evalBinaryForm_prodLinearForm {e : ℕ} (k ℓ : Fin e → R) (u v : R) :
    AlgebraicGeometry.evalBinaryForm e (prodLinearForm k ℓ) u v =
      ∏ i : Fin e, (ℓ i * u + k i * v) := by
  induction e with
  | zero => rw [evalBinaryForm_eq_sum]; simp [prodLinearForm_apply]
  | succ m ih =>
    have hstep : prodLinearForm k ℓ = fun j : Fin (m + 2) ↦
        ((C (k 0) * X + C (ℓ 0)) * ∏ i : Fin m, (C (k i.succ) * X + C (ℓ i.succ))).coeff j.val := by
      ext j; rw [prodLinearForm_apply, Fin.prod_univ_succ]
    rw [hstep, evalBinaryForm_mul_linear _ (natDegree_prod_linear_le _ _), Fin.prod_univ_succ]
    exact congrArg ((ℓ 0 * u + k 0 * v) * ·) (ih (k ∘ Fin.succ) (ℓ ∘ Fin.succ))

private lemma binaryFormToPoly_subst (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (f : Fin (d + 1) → R) :
    binaryFormToPoly d (binaryFormSubst d M f) =
      AlgebraicGeometry.evalBinaryForm d (fun k ↦ C (f k))
        (C (M 0 0) + C (M 0 1) * X) (C (M 1 0) + C (M 1 1) * X) := by
  let A : R[X] := C (M 0 0) + C (M 0 1) * X; let B : R[X] := C (M 1 0) + C (M 1 1) * X
  have hdeg_lin : ∀ a b : R, (C a + C b * X).natDegree ≤ 1 := fun a b ↦
    (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simpa [natDegree_C] using (natDegree_X_le (R := R)))))
  ext j; rw [coeff_binaryFormToPoly, evalBinaryForm_eq_sum]
  change _ = (lcoeff R j) (∑ m : Fin (d + 1), C (f m) * (A ^ (d - m.val) * B ^ m.val))
  rw [map_sum]
  by_cases hj : j < d + 1
  · simp only [hj, ↓reduceDIte, binaryFormSubst_def, Matrix.vecMul, dotProduct,
      lcoeff_apply, coeff_C_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [symPowMat_apply_eq]
  · simp only [hj, ↓reduceDIte]; refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    have hdm : (C (f m) * (A ^ (d - m.val) * B ^ m.val)).natDegree ≤ d := natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact natDegree_mul_le.trans ((add_le_add
        ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hdeg_lin _ _)))
        ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hdeg_lin _ _)))).trans (by omega)))
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdm (by omega))

/-- Linear substitution of a product of linear forms transforms each factor contravariantly. -/
theorem binaryFormSubst_prodLinearForm {e : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (k ℓ : Fin e → R) :
    binaryFormSubst e M (prodLinearForm k ℓ) =
      prodLinearForm (fun i ↦ M 0 1 * ℓ i + M 1 1 * k i)
        (fun i ↦ M 0 0 * ℓ i + M 1 0 * k i) := by
  apply binaryFormToPoly_injective e
  rw [binaryFormToPoly_subst, prodLinearForm_map (C : R →+* R[X]),
    evalBinaryForm_prodLinearForm, binaryFormToPoly_prodLinearForm]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [map_add, map_mul]; ring

end BinaryFormsRing

/-! ### Section 2: Homogeneous Binary-Form Discriminant and Semi-Invariance -/

section BinaryFormDiscr

variable {R : Type*} [CommRing R]

/-- The homogeneous Sylvester discriminant of a degree-`d` binary form `f : Fin (d + 1) → R`,
defined for `d = m + 1` as `(AlgebraicGeometry.sylvesterMat m (binaryFormDerivX (m + 1) f)
(binaryFormDerivY (m + 1) f)).det` (and `1` for `d = 0`). -/
def binaryFormDiscr : ∀ (d : ℕ), (Fin (d + 1) → R) → R
  | 0, _ => 1
  | d + 1, f =>
    (AlgebraicGeometry.sylvesterMat d
      (binaryFormDerivX (d + 1) f) (binaryFormDerivY (d + 1) f)).det

@[simp, grind =]
lemma binaryFormDiscr_zero (f : Fin 1 → R) : binaryFormDiscr 0 f = 1 := rfl

@[simp, grind =]
lemma binaryFormDiscr_one (f : Fin 2 → R) : binaryFormDiscr 1 f = 1 := by simp [binaryFormDiscr]

lemma binaryFormDiscr_succ (d : ℕ) (f : Fin (d + 2) → R) :
    binaryFormDiscr (d + 1) f =
      (AlgebraicGeometry.sylvesterMat d
        (binaryFormDerivX (d + 1) f) (binaryFormDerivY (d + 1) f)).det := rfl

lemma binaryFormDiscr_map {S : Type*} [CommRing S] (φ : R →+* S) (d : ℕ) (f : Fin (d + 1) → R) :
    φ (binaryFormDiscr d f) = binaryFormDiscr d (fun k ↦ φ (f k)) := by
  cases d with
  | zero => simp [binaryFormDiscr_zero]
  | succ m =>
    rw [binaryFormDiscr_succ, binaryFormDiscr_succ, RingHom.map_det, RingHom.mapMatrix_apply,
      AlgebraicGeometry.sylvesterMat_map, binaryFormDerivX_map, binaryFormDerivY_map]

private lemma sylvesterMat_apply_eq {S : Type*} [CommSemiring S] (D : ℕ)
    (f g : Fin (D + 1) → S) (r c : Fin (2 * D)) :
    AlgebraicGeometry.sylvesterMat D f g r c =
      if c.val < D then
        if _ : c.val ≤ r.val ∧ r.val - c.val ≤ D then f ⟨r.val - c.val, by omega⟩ else 0
      else
        if _ : c.val - D ≤ r.val ∧ r.val - (c.val - D) ≤ D then
          g ⟨r.val - (c.val - D), by omega⟩
        else 0 := rfl

/-- Scaling semi-invariance of `Polynomial.binaryFormDiscr`: for `1 ≤ d`, scaling a degree-`d`
binary form by `u : R` multiplies its discriminant by `u ^ (2 * (d - 1))`. -/
theorem binaryFormDiscr_smul {d : ℕ} (hd : 1 ≤ d) (u : R) (f : Fin (d + 1) → R) :
    binaryFormDiscr d (u • f) = u ^ (2 * (d - 1)) * binaryFormDiscr d f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [binaryFormDiscr_succ, binaryFormDiscr_succ, binaryFormDerivX_smul, binaryFormDerivY_smul]
  rw [show AlgebraicGeometry.sylvesterMat m (u • binaryFormDerivX (m + 1) f)
      (u • binaryFormDerivY (m + 1) f) = u • AlgebraicGeometry.sylvesterMat m
        (binaryFormDerivX (m + 1) f) (binaryFormDerivY (m + 1) f) by
      ext r c; rw [Matrix.smul_apply, sylvesterMat_apply_eq, sylvesterMat_apply_eq]
      simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp,
    Matrix.det_smul, Fintype.card_fin]; simp

@[simp, grind =]
lemma binaryFormDiscr_zero_form {d : ℕ} (hd : 2 ≤ d) :
    binaryFormDiscr d (0 : Fin (d + 1) → R) = 0 := by
  have h := binaryFormDiscr_smul (by omega : 1 ≤ d) (0 : R) (0 : Fin (d + 1) → R)
  rwa [zero_smul, zero_pow (by omega), zero_mul] at h

/-- `AlgebraicGeometry.sylvesterMat D f g` has determinant equal to Mathlib's
`Polynomial.resultant (binaryFormToPoly D g) (binaryFormToPoly D f) D D`. -/
theorem det_sylvesterMat_eq_resultant (D : ℕ) (f g : Fin (D + 1) → R) :
    (AlgebraicGeometry.sylvesterMat D f g).det =
      resultant (binaryFormToPoly D g) (binaryFormToPoly D f) D D := by
  rw [resultant, ← Matrix.det_reindex_self (finCongr (two_mul D).symm)]
  congr 1; ext r c; rw [Matrix.reindex_apply, Matrix.submatrix_apply, sylvesterMat_apply_eq]
  simp only [finCongr_symm, finCongr_apply, sylvester, Matrix.of_apply, Fin.val_cast]
  by_cases hc : c.val < D
  · rw [show (Fin.cast (two_mul D) c : Fin (D + D)) = Fin.castAdd D ⟨c.val, hc⟩ by ext; simp,
      Fin.addCases_left]
    simp only [hc, ↓reduceIte, Set.mem_Icc, coeff_binaryFormToPoly]
    split_ifs <;> first | rfl | omega
  · rw [show (Fin.cast (two_mul D) c : Fin (D + D)) = Fin.natAdd D ⟨c.val - D, by omega⟩ by
      ext; simp; omega, Fin.addCases_right]
    simp only [hc, ↓reduceIte, Set.mem_Icc, coeff_binaryFormToPoly]
    split_ifs <;> first | rfl | omega

/-- Unconditional resultant relation between `Polynomial.binaryFormDiscr (d + 1) f` and
`Polynomial.resultant p.derivative p d (d + 1)` where `p = binaryFormToPoly (d + 1) f`. -/
theorem binaryFormDiscr_mul_leading_eq_resultant (d : ℕ) (f : Fin (d + 2) → R) :
    ((d + 1 : ℕ) : R) * f (Fin.last (d + 1)) * binaryFormDiscr (d + 1) f =
      ((d + 1 : ℕ) : R) ^ d *
        resultant (binaryFormToPoly (d + 1) f).derivative
          (binaryFormToPoly (d + 1) f) d (d + 1) := by
  let p := binaryFormToPoly (d + 1) f; let q := binaryFormToPoly d (binaryFormDerivX (d + 1) f)
  have hq_eq : q = C ((d + 1 : ℕ) : R) * p + p.derivative * (-X) := by
    rw [show q = binaryFormToPoly d (binaryFormDerivX (d + 1) f) from rfl,
      binaryFormToPoly_derivX]; ring
  have hdeg_p' : p.derivative.natDegree ≤ d := by
    rw [← binaryFormToPoly_derivY]; exact natDegree_binaryFormToPoly_le d _
  have hcoeff_p' : p.derivative.coeff d = ((d + 1 : ℕ) : R) * f (Fin.last (d + 1)) := by
    rw [coeff_derivative, coeff_binaryFormToPoly]
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    change f (Fin.last (d + 1)) * ((d : R) + 1) = _; push_cast; ring
  have hadd := resultant_add_right_deg p.derivative q d d 1 (natDegree_binaryFormToPoly_le d _)
  rw [hcoeff_p', pow_one] at hadd
  rw [binaryFormDiscr_succ, det_sylvesterMat_eq_resultant, binaryFormToPoly_derivY, ← hadd, hq_eq]
  have hnegX : (-X : R[X]).natDegree + d ≤ d + 1 := by
    rw [natDegree_neg, add_comm d 1]; exact Nat.add_le_add_right (natDegree_X_le (R := R)) d
  rw [resultant_add_mul_right _ _ _ _ _ hnegX hdeg_p', resultant_C_mul_right]

/-- Exact bridge between `Polynomial.binaryFormDiscr` and Mathlib's `Polynomial.discr` over an
integral domain when `((d + 1 : ℕ) : R) ≠ 0` and `f (Fin.last (d + 1)) ≠ 0`. -/
theorem binaryFormDiscr_eq_discr [IsDomain R] {d : ℕ} (hd : 1 ≤ d)
    (hchar : ((d + 1 : ℕ) : R) ≠ 0) (f : Fin (d + 2) → R) (htop : f (Fin.last (d + 1)) ≠ 0) :
    binaryFormDiscr (d + 1) f =
      (-1 : R) ^ ((d + 1) * d / 2) * ((d + 1 : ℕ) : R) ^ (d - 1) *
        (binaryFormToPoly (d + 1) f).discr := by
  let p := binaryFormToPoly (d + 1) f
  have hdeg : p.natDegree = d + 1 := le_antisymm (natDegree_binaryFormToPoly_le (d + 1) f)
    (le_natDegree_of_ne_zero (by rw [coeff_binaryFormToPoly]; simpa [Fin.last] using htop))
  have hpos : 0 < p.degree := by
    rw [degree_eq_natDegree (by intro h0; simp [h0] at hdeg), hdeg]
    exact_mod_cast Nat.succ_pos d
  have hlead : p.leadingCoeff = f (Fin.last (d + 1)) := by
    rw [leadingCoeff, hdeg, coeff_binaryFormToPoly]; simp [Fin.last]
  have hres := binaryFormDiscr_mul_leading_eq_resultant d f
  have hcomm : resultant p.derivative p d (d + 1) = resultant p p.derivative (d + 1) d := by
    rw [resultant_comm, (Nat.even_mul_succ_self d).neg_one_pow, one_mul]
  have hderiv := resultant_deriv hpos
  rw [hdeg, Nat.add_sub_cancel, hlead] at hderiv; rw [hcomm, hderiv] at hres
  have hpow : ((d + 1 : ℕ) : R) ^ d = ((d + 1 : ℕ) : R) * ((d + 1 : ℕ) : R) ^ (d - 1) := by
    cases d with | zero => omega | succ m => simp [pow_succ']
  exact mul_left_cancel₀ (mul_ne_zero hchar htop) (by rw [hres, hpow]; ring)

/-- Over an integral domain with `((d + 1 : ℕ) : R) ≠ 0` and nonzero leading coefficient,
`binaryFormDiscr (d + 1) f = 0` iff `(binaryFormToPoly (d + 1) f).discr = 0`. -/
theorem binaryFormDiscr_eq_zero_iff_discr_eq_zero [IsDomain R] {d : ℕ} (hd : 1 ≤ d)
    (hchar : ((d + 1 : ℕ) : R) ≠ 0) (f : Fin (d + 2) → R) (htop : f (Fin.last (d + 1)) ≠ 0) :
    binaryFormDiscr (d + 1) f = 0 ↔ (binaryFormToPoly (d + 1) f).discr = 0 := by
  rw [binaryFormDiscr_eq_discr hd hchar f htop, mul_assoc, mul_eq_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    or_iff_right (pow_ne_zero _ hchar)]

/-- Over an algebraically closed field `K`, a binary form of degree `d + 1 ≥ 2` has vanishing
`Polynomial.binaryFormDiscr` iff its two partial derivatives share a projective zero. -/
theorem binaryFormDiscr_eq_zero_iff_common_zero_deriv {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) (f : Fin (d + 2) → K) :
    binaryFormDiscr (d + 1) f = 0 ↔
      ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        AlgebraicGeometry.evalBinaryForm d (binaryFormDerivX (d + 1) f) u v = 0 ∧
        AlgebraicGeometry.evalBinaryForm d (binaryFormDerivY (d + 1) f) u v = 0 := by
  rw [binaryFormDiscr_succ]
  constructor
  · intro hdet; by_contra hno; push Not at hno
    exact AlgebraicGeometry.sylvesterMat_det_ne_zero_of_no_common_zero hd _ _ hno hdet
  · rintro ⟨u, v, huv, hx, hy⟩; by_contra hdet
    exact AlgebraicGeometry.no_common_zero_of_sylvesterMat_det_ne_zero hd _ _ hdet u v huv hx hy

/-- Multiple projective root characterization over an algebraically closed field `K` with
`((d + 1 : ℕ) : K) ≠ 0`: `binaryFormDiscr (d + 1) f = 0` iff `f` and both partial derivatives
vanish simultaneously at some `(u, v) ≠ (0, 0)`. -/
theorem binaryFormDiscr_eq_zero_iff_singular {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 1 ≤ d) (hchar : ((d + 1 : ℕ) : K) ≠ 0) (f : Fin (d + 2) → K) :
    binaryFormDiscr (d + 1) f = 0 ↔
      ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        AlgebraicGeometry.evalBinaryForm (d + 1) f u v = 0 ∧
        AlgebraicGeometry.evalBinaryForm d (binaryFormDerivX (d + 1) f) u v = 0 ∧
        AlgebraicGeometry.evalBinaryForm d (binaryFormDerivY (d + 1) f) u v = 0 := by
  rw [binaryFormDiscr_eq_zero_iff_common_zero_deriv hd f]
  refine ⟨fun ⟨u, v, huv, hx, hy⟩ ↦ ?_, fun ⟨u, v, huv, _, hx, hy⟩ ↦ ⟨u, v, huv, hx, hy⟩⟩
  have heul := evalBinaryForm_euler d f u v
  rw [hx, hy, mul_zero, mul_zero, add_zero] at heul
  exact ⟨u, v, huv, (mul_eq_zero.mp heul.symm).resolve_left hchar, hx, hy⟩

private lemma add_tri_div_two (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self m).two_dvd
    rw [Nat.add_sub_cancel, mul_comm (m + 1) m, hk,
      show (m + 2) * (m + 1) = 2 * (m + 1) + 2 * k by rw [← hk]; ring]; omega

private lemma prod_Ioi_const_eq_pow {α : Type*} [CommMonoid α] (e : ℕ) (c : α) :
    (∏ i : Fin e, ∏ _j ∈ Finset.Ioi i, c) = c ^ (e * (e - 1) / 2) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp_rw [Fin.prod_Ioi_succ, ih]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add,
      Nat.add_sub_cancel, add_tri_div_two]

private lemma prod_erase_eq_sign_mul_sq_prod_Ioi :
    ∀ {e : ℕ} (a : Fin e → Fin e → R), (∀ i j, a j i = -a i j) →
      (∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, a i j) =
        (-1 : R) ^ (e * (e - 1) / 2) * (∏ i : Fin e, ∏ j ∈ Finset.Ioi i, a i j) ^ 2
  | 0, _, _ => by simp
  | n + 1, a, hskew => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0_erase : Finset.univ.erase (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Fin.coe_succEmb, true_and]
      exact ⟨fun hx ↦ let ⟨y, hy⟩ := x.eq_succ_of_ne_zero hx; ⟨y, hy.symm⟩,
        fun ⟨y, hy⟩ ↦ hy ▸ Fin.succ_ne_zero y⟩
    have hsucc_erase : ∀ i : Fin n,
        (∏ j ∈ Finset.univ.erase i.succ, a i.succ j) =
          (-a 0 i.succ) * ∏ j ∈ Finset.univ.erase i, a i.succ j.succ := fun i ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm,
        Finset.mem_univ _⟩), hskew 0 i.succ]
      congr 1
      refine (Finset.prod_bij (fun (j : Fin n) _ ↦ j.succ) ?_
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
      · exact fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_erase.mpr
          ⟨(Fin.succ_injective n).ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        obtain ⟨y, rfl⟩ := j.eq_succ_of_ne_zero hj.1
        exact ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ hj.2 (congrArg Fin.succ h), Finset.mem_univ _⟩, rfl⟩
    rw [h0_erase, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp_rw [Fin.coe_succEmb, hsucc_erase, Fin.prod_Ioi_succ, Finset.prod_mul_distrib]
    rw [prod_erase_eq_sign_mul_sq_prod_Ioi (fun i j ↦ a i.succ j.succ) (fun i j ↦ hskew _ _),
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_pow, Nat.add_sub_cancel,
      ← add_tri_div_two n, pow_add, sq]; ring

private lemma binaryFormDiscr_prodLinearForm_of_field {K : Type*} [Field K] {d : ℕ}
    (hchar : ((d + 2 : ℕ) : K) ≠ 0) (k ℓ : Fin (d + 2) → K) (hk : ∀ i, k i ≠ 0) :
    binaryFormDiscr (d + 2) (prodLinearForm k ℓ) =
      (-1 : K) ^ ((d + 2) * (d + 1) / 2) * ((d + 2 : ℕ) : K) ^ d *
        (Matrix.projVandermonde k ℓ).det ^ 2 := by
  let p : K[X] := ∏ i : Fin (d + 2), (C (k i) * X + C (ℓ i))
  have hdeg1 : ∀ i, (C (k i) * X + C (ℓ i)).natDegree = 1 := fun i ↦ by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_C_mul (hk i)]
  have hlead1 : ∀ i, (C (k i) * X + C (ℓ i)).leadingCoeff = k i := fun i ↦ by
    rw [leadingCoeff, hdeg1 i, coeff_add, coeff_C_mul_X, coeff_C]; simp
  have hne_prod : (∏ i : Fin (d + 2), k i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hk i
  have hprod_lead : (∏ i : Fin (d + 2), (C (k i) * X + C (ℓ i)).leadingCoeff) ≠ 0 := by
    simp_rw [hlead1]; exact hne_prod
  have hp_deg : p.natDegree = d + 2 := by rw [natDegree_prod' _ _ hprod_lead]; simp [hdeg1]
  have hp_lead : p.leadingCoeff = ∏ i : Fin (d + 2), k i := by
    rw [leadingCoeff_prod' _ _ hprod_lead]; simp_rw [hlead1]
  have htop_ne : prodLinearForm k ℓ (Fin.last (d + 2)) ≠ 0 := by
    rw [prodLinearForm_apply, Fin.val_last]; change p.coeff (d + 2) ≠ 0
    rwa [show p.coeff (d + 2) = p.leadingCoeff by rw [leadingCoeff, hp_deg], hp_lead]
  rw [binaryFormDiscr_eq_discr (by omega) hchar _ htop_ne, binaryFormToPoly_prodLinearForm]
  congr 1
  let α : Fin (d + 2) → K := fun i ↦ -ℓ i / k i
  have hp_factor : p = C (∏ i : Fin (d + 2), k i) * ∏ i : Fin (d + 2), (X - C (α i)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      have hki := hk i
      rw [mul_sub, ← map_mul, show k i * α i = -ℓ i by dsimp [α]; field_simp [hki],
        map_neg, sub_neg_eq_add]
  have hp_splits : p.Splits :=
    hp_factor ▸ Splits.mul (Splits.C _) (Splits.prod fun i _ ↦ Splits.X_sub_C _)
  have hp_roots : p.roots = Finset.univ.val.map α := by
    rw [hp_factor, roots_C_mul _ hne_prod,
      show (∏ i : Fin (d + 2), (X - C (α i))) =
        ((Finset.univ.val.map α).map fun a ↦ X - C a).prod by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  have hres1 := resultant_deriv (show 0 < p.degree by
    rw [degree_eq_natDegree (by intro h0; simp [h0] at hp_deg), hp_deg]
    exact_mod_cast Nat.succ_pos (d + 1))
  rw [hp_deg, show d + 2 - 1 = d + 1 by omega, hp_lead] at hres1
  have hres2 := resultant_eq_prod_eval p p.derivative (d + 1) (by
    rw [show p = binaryFormToPoly (d + 2) (prodLinearForm k ℓ) from
      (binaryFormToPoly_prodLinearForm k ℓ).symm, ← binaryFormToPoly_derivY]
    exact natDegree_binaryFormToPoly_le _ _) hp_splits
  rw [hp_deg, hp_lead, hp_roots, Multiset.map_map] at hres2
  have hp'_eval : ∀ i : Fin (d + 2), p.derivative.eval (α i) =
      k i * (k i)⁻¹ ^ (d + 1) * ∏ j ∈ Finset.univ.erase i, (k i * ℓ j - k j * ℓ i) := fun i ↦ by
    have hd_prod : p.derivative = ∑ m : Fin (d + 2),
        (C (k m) * ∏ j ∈ Finset.univ.erase m, (C (k j) * X + C (ℓ j))) := by
      dsimp only [p]; rw [derivative_prod_finset]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
          mul_one, derivative_C, add_zero, mul_comm]
    change evalRingHom (α i) p.derivative = _
    rw [hd_prod, map_sum, Finset.sum_eq_single i]
    · simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod]
      have hki := hk i
      have hcard : (Finset.univ.erase i : Finset (Fin (d + 2))).card = d + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      rw [mul_assoc, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [eval_add, eval_mul, eval_C, eval_X, α]; field_simp [hki]; ring
    · intro m _ hmi; have hki := hk i
      have h0 : (C (k i) * X + C (ℓ i)).eval (α i) = 0 := by
        simp only [eval_add, eval_mul, eval_C, eval_X, α]; field_simp [hki]; ring
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmi.symm, Finset.mem_univ i⟩) h0, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hprod_eval : (Multiset.map (p.derivative.eval ∘ α) Finset.univ.val).prod =
      (∏ i : Fin (d + 2), k i) * (∏ i : Fin (d + 2), k i)⁻¹ ^ (d + 1) *
        ∏ i : Fin (d + 2), ∏ j ∈ Finset.univ.erase i, (k i * ℓ j - k j * ℓ i) := by
    change (∏ i : Fin (d + 2), p.derivative.eval (α i)) = _
    simp_rw [hp'_eval, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib]
  have hcancel : (∏ i : Fin (d + 2), k i) ^ (d + 1) *
      ((∏ i : Fin (d + 2), k i) * (∏ i : Fin (d + 2), k i)⁻¹ ^ (d + 1)) =
      ∏ i : Fin (d + 2), k i := by
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hne_prod, one_pow, mul_one]
  rw [hprod_eval, ← mul_assoc, hcancel,
    prod_erase_eq_sign_mul_sq_prod_Ioi (fun i j ↦ k i * ℓ j - k j * ℓ i) (fun _ _ ↦ by ring),
    show d + 2 - 1 = d + 1 by omega] at hres2
  have hdet_eq : (∏ i : Fin (d + 2), ∏ j ∈ Finset.Ioi i, (k i * ℓ j - k j * ℓ i)) ^ 2 =
      (Matrix.projVandermonde k ℓ).det ^ 2 := by
    rw [Matrix.det_projVandermonde]
    have h1 : ∀ i : Fin (d + 2), (∏ j ∈ Finset.Ioi i, (k j * ℓ i - k i * ℓ j)) =
        (∏ _j ∈ Finset.Ioi i, (-1 : K)) * ∏ j ∈ Finset.Ioi i, (k i * ℓ j - k j * ℓ i) :=
      fun i ↦ by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring
    simp_rw [h1, Finset.prod_mul_distrib, prod_Ioi_const_eq_pow, mul_pow, ← pow_mul, mul_comm _ 2,
      pow_mul]; norm_num
  rw [hdet_eq, hres1] at hres2
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne_prod)
    (by linear_combination hres2)

/-- Exact formula for `Polynomial.binaryFormDiscr` on a product of `e ≥ 1` linear binary forms
$\prod_{i=0}^{e-1} (\ell_i u + k_i v)$ over any commutative ring `R`: it equals
$(-1)^{\binom{e}{2}} e^{e-2} \det(\mathrm{projVandermonde}(k, \ell))^2$. -/
theorem binaryFormDiscr_prodLinearForm {e : ℕ} (he : 1 ≤ e) (k ℓ : Fin e → R) :
    binaryFormDiscr e (prodLinearForm k ℓ) =
      (-1 : R) ^ (e * (e - 1) / 2) * (e : R) ^ (e - 2) *
        (Matrix.projVandermonde k ℓ).det ^ 2 := by
  cases e with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp [binaryFormDiscr_one, Matrix.projVandermonde_apply]
    | succ d =>
      let S := MvPolynomial (Fin (d + 2) × Bool) ℤ
      let K := FractionRing S; let ι : S →+* K := algebraMap S K
      let kG : Fin (d + 2) → S := fun i ↦ MvPolynomial.X (i, true)
      let ℓG : Fin (d + 2) → S := fun i ↦ MvPolynomial.X (i, false)
      have hkG_ne : ∀ i : Fin (d + 2), ι (kG i) ≠ 0 := fun i h0 ↦ MvPolynomial.X_ne_zero
        (i, true) ((IsFractionRing.injective S K) (h0.trans (map_zero ι).symm))
      have hchar : ((d + 2 : ℕ) : K) ≠ 0 := fun h0 ↦
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) (MvPolynomial.C_injective _ ℤ
          ((IsFractionRing.injective S K) (by simpa only [map_natCast, map_zero] using h0)))
      have hS : binaryFormDiscr (d + 2) (prodLinearForm kG ℓG) =
          (-1 : S) ^ ((d + 2) * (d + 1) / 2) * ((d + 2 : ℕ) : S) ^ d *
            (Matrix.projVandermonde kG ℓG).det ^ 2 := by
        apply IsFractionRing.injective S K; change ι _ = ι _
        rw [binaryFormDiscr_map, prodLinearForm_map,
          binaryFormDiscr_prodLinearForm_of_field hchar _ _ hkG_ne, map_mul, map_mul, map_pow,
          map_pow, map_pow, map_neg, map_one, map_natCast, RingHom.map_det,
          ← Matrix.projVandermonde_map]
      let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
        | (i, true) => k i | (i, false) => ℓ i
      have hR := congrArg ev hS
      rw [binaryFormDiscr_map, prodLinearForm_map, map_mul, map_mul, map_pow, map_pow, map_pow,
        map_neg, map_one, map_natCast, RingHom.map_det, ← Matrix.projVandermonde_map,
        _root_.funext fun i ↦ MvPolynomial.eval₂Hom_X' _ _ (i, true),
        _root_.funext fun i ↦ MvPolynomial.eval₂Hom_X' _ _ (i, false)] at hR
      simpa only [show d + 1 + 1 - 1 = d + 1 by omega, show d + 1 + 1 - 2 = d by omega] using hR

private lemma exists_prod_linear_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (m : ℕ) (p : K[X]), p ≠ 0 → p.natDegree ≤ m + 1 →
      ∃ k ℓ : Fin (m + 1) → K, p = ∏ i : Fin (m + 1), (C (k i) * X + C (ℓ i))
  | m, p, hp_ne, hp_deg => by
    by_cases h0 : p.natDegree = 0
    · refine ⟨0, fun i ↦ if i.val = 0 then p.coeff 0 else 1, ?_⟩
      rw [Fin.prod_univ_succ]; simp only [Pi.zero_apply, map_zero, zero_mul, zero_add,
        Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, map_one,
        Finset.prod_const_one, mul_one]; exact eq_C_of_natDegree_eq_zero h0
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p (by
        rw [degree_eq_natDegree hp_ne]; exact_mod_cast h0)
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hα
      have hq_ne : q ≠ 0 := fun h ↦ hp_ne (by rw [hq, h, mul_zero])
      have hq_deg : q.natDegree + 1 = p.natDegree := by
        rw [hq, natDegree_mul (X_sub_C_ne_zero α) hq_ne, natDegree_X_sub_C, add_comm]
      cases m with
      | zero =>
        refine ⟨fun _ ↦ q.coeff 0, fun _ ↦ -q.coeff 0 * α, ?_⟩
        rw [Fin.prod_univ_one, hq, eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)]
        simp [sub_eq_add_neg]; ring
      | succ m' =>
        obtain ⟨k', ℓ', hk'⟩ := exists_prod_linear_of_isAlgClosed m' q hq_ne (by omega)
        refine ⟨Fin.cons 1 k', Fin.cons (-α) ℓ', ?_⟩
        rw [Fin.prod_univ_succ, hq, hk']; simp [sub_eq_add_neg]

/-- $\mathrm{GL}_2$-semi-invariance of `Polynomial.binaryFormDiscr`: for `1 ≤ d`, linear
substitution by any `M : Matrix (Fin 2) (Fin 2) R` multiplies the discriminant of a degree-`d`
binary form by `M.det ^ (d * (d - 1))`. -/
theorem binaryFormDiscr_subst {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin 2) (Fin 2) R)
    (f : Fin (d + 1) → R) :
    binaryFormDiscr d (binaryFormSubst d M f) = M.det ^ (d * (d - 1)) * binaryFormDiscr d f := by
  cases d with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp [binaryFormDiscr_one]
    | succ n =>
      let S := MvPolynomial (Fin 2 × Fin 2 ⊕ Fin (n + 3)) ℤ
      let L := FractionRing S; let K := AlgebraicClosure L
      let ι : S →+* K := (algebraMap L K).comp (algebraMap S L)
      let MG : Matrix (Fin 2) (Fin 2) S := Matrix.of fun r c ↦ MvPolynomial.X (Sum.inl (r, c))
      let fG : Fin (n + 3) → S := fun j ↦ MvPolynomial.X (Sum.inr j)
      have hS : binaryFormDiscr (n + 2) (binaryFormSubst (n + 2) MG fG) =
          MG.det ^ ((n + 2) * (n + 1)) * binaryFormDiscr (n + 2) fG := by
        apply (algebraMap L K).injective.comp (IsFractionRing.injective S L); change ι _ = ι _
        rw [binaryFormDiscr_map, binaryFormSubst_map, map_mul, map_pow, RingHom.map_det,
          binaryFormDiscr_map]
        set MK := ι.mapMatrix MG; set fK : Fin (n + 3) → K := fun j ↦ ι (fG j)
        by_cases hfK : fK = 0
        · rw [hfK, binaryFormSubst_zero, binaryFormDiscr_zero_form (by omega), mul_zero]
        · have hp_ne : binaryFormToPoly (n + 2) fK ≠ 0 := fun h0 ↦
            hfK (binaryFormToPoly_injective (n + 2) (by rw [h0]; simp [binaryFormToPoly_def]))
          obtain ⟨k, ℓ, hkl⟩ := exists_prod_linear_of_isAlgClosed (n + 1)
            (binaryFormToPoly (n + 2) fK) hp_ne (natDegree_binaryFormToPoly_le (n + 2) fK)
          have hf_eq : fK = prodLinearForm k ℓ :=
            binaryFormToPoly_injective (n + 2) (by rw [binaryFormToPoly_prodLinearForm, hkl])
          rw [hf_eq, binaryFormSubst_prodLinearForm, binaryFormDiscr_prodLinearForm (by omega),
            binaryFormDiscr_prodLinearForm (by omega)]
          have hdet_v : (Matrix.projVandermonde
              (fun i ↦ MK 0 1 * ℓ i + MK 1 1 * k i)
              (fun i ↦ MK 0 0 * ℓ i + MK 1 0 * k i)).det =
              MK.det ^ ((n + 2) * (n + 1) / 2) * (Matrix.projVandermonde k ℓ).det := by
            rw [Matrix.det_projVandermonde, Matrix.det_projVandermonde]
            have hfac : ∀ i : Fin (n + 2),
                (∏ j ∈ Finset.Ioi i,
                  ((MK 0 1 * ℓ j + MK 1 1 * k j) * (MK 0 0 * ℓ i + MK 1 0 * k i) -
                    (MK 0 1 * ℓ i + MK 1 1 * k i) * (MK 0 0 * ℓ j + MK 1 0 * k j))) =
                (∏ _j ∈ Finset.Ioi i, MK.det) *
                  ∏ j ∈ Finset.Ioi i, (k j * ℓ i - k i * ℓ j) := fun i ↦ by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ by rw [Matrix.det_fin_two]; ring
            simp_rw [hfac, Finset.prod_mul_distrib, prod_Ioi_const_eq_pow]; rfl
          rw [hdet_v, mul_pow, ← pow_mul, Nat.div_mul_cancel (by
            rw [mul_comm]; exact (Nat.even_mul_succ_self (n + 1)).two_dvd)]; ring
      let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
        | Sum.inl (r, c) => M r c | Sum.inr j => f j
      have hR := congrArg ev hS
      rw [binaryFormDiscr_map, binaryFormSubst_map, map_mul, map_pow, RingHom.map_det,
        binaryFormDiscr_map, show ev.mapMatrix MG = M by
          ext r c; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl (r, c)),
        _root_.funext fun j ↦ MvPolynomial.eval₂Hom_X' _ _ (Sum.inr j)] at hR
      simpa only [Nat.add_sub_cancel] using hR

/-- The Fermat binary form $u^d + v^d$ in `Fin (d + 1) → R` (for `1 ≤ d`). -/
def sumPowBinaryForm (d : ℕ) : Fin (d + 1) → R :=
  fun k ↦ if k.val = 0 ∨ k.val = d then 1 else 0

lemma sumPowBinaryForm_def (d : ℕ) :
    sumPowBinaryForm (R := R) d = fun k ↦ if k.val = 0 ∨ k.val = d then 1 else 0 := rfl

@[simp, grind =]
lemma sumPowBinaryForm_apply (d : ℕ) (k : Fin (d + 1)) :
    sumPowBinaryForm (R := R) d k = if k.val = 0 ∨ k.val = d then 1 else 0 := rfl

@[simp, grind =]
lemma evalBinaryForm_sumPowBinaryForm {d : ℕ} (hd : 1 ≤ d) (u v : R) :
    AlgebraicGeometry.evalBinaryForm d (sumPowBinaryForm d) u v = u ^ d + v ^ d := by
  rw [evalBinaryForm_eq_sum]; simp only [sumPowBinaryForm_apply]
  rw [Finset.sum_eq_add (0 : Fin (d + 1)) (Fin.last d)
    (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)]
  · simp
  · exact fun k _ hk ↦ by
      simp [show k.val ≠ 0 from fun h ↦ hk.1 (Fin.ext h), show k.val ≠ d from fun h ↦ hk.2
          (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Explicit evaluation of `Polynomial.binaryFormDiscr` on $u^d + v^d$: for `1 ≤ d`,
`binaryFormDiscr d (sumPowBinaryForm d) = (d : R) ^ (2 * (d - 1))`. -/
theorem binaryFormDiscr_sumPowBinaryForm {d : ℕ} (hd : 1 ≤ d) :
    binaryFormDiscr d (sumPowBinaryForm (R := R) d) = (d : R) ^ (2 * (d - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [binaryFormDiscr_succ]
  have hmat : AlgebraicGeometry.sylvesterMat m
      (binaryFormDerivX (m + 1) (sumPowBinaryForm (R := R) (m + 1)))
      (binaryFormDerivY (m + 1) (sumPowBinaryForm (R := R) (m + 1))) =
      Matrix.diagonal (fun _ : Fin (2 * m) ↦ ((m + 1 : ℕ) : R)) := by
    ext r c; rw [sylvesterMat_apply_eq, Matrix.diagonal_apply]
    by_cases hc : c.val < m
    · simp only [hc, ↓reduceIte]
      by_cases hrc : c.val ≤ r.val ∧ r.val - c.val ≤ m
      · rw [dite_eq_left hrc]; simp only [binaryFormDerivX_apply, sumPowBinaryForm_apply]
        by_cases heq : r = c
        · subst heq; simp
        · simp [heq, show r.val - c.val ≠ 0 from fun h ↦ heq (Fin.ext (by omega)),
            show r.val - c.val ≠ m + 1 by omega]
      · rw [dite_eq_right hrc, ite_eq_right (fun h : r = c ↦ hrc (h ▸ ⟨le_rfl, by omega⟩))]
    · simp only [hc, ↓reduceIte]
      by_cases hrc : c.val - m ≤ r.val ∧ r.val - (c.val - m) ≤ m
      · rw [dite_eq_left hrc]; simp only [binaryFormDerivY_apply, sumPowBinaryForm_apply]
        by_cases heq : r = c
        · subst heq; simp [show r.val - (r.val - m) = m by omega]
        · rw [ite_eq_right (not_or.mpr ⟨Nat.succ_ne_zero _, fun h ↦ heq (Fin.ext (by omega))⟩),
            mul_zero, ite_eq_right heq]
      · rw [dite_eq_right hrc, ite_eq_right (fun h : r = c ↦ hrc (h ▸ ⟨by omega, by omega⟩))]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp

/-- Nonvanishing of `binaryFormDiscr d (sumPowBinaryForm d)` in characteristic zero (`1 ≤ d`). -/
theorem binaryFormDiscr_sumPowBinaryForm_ne_zero [CharZero R] [IsDomain R] {d : ℕ} (hd : 1 ≤ d) :
    binaryFormDiscr d (sumPowBinaryForm (R := R) d) ≠ 0 := by
  rw [binaryFormDiscr_sumPowBinaryForm hd]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))

/-- Uniqueness of the $\mathrm{GL}_1$-character exponent of `Polynomial.binaryFormDiscr` over `ℚ`:
for `1 ≤ d`, the unique scaling exponent is `2 * (d - 1)`. -/
theorem eq_two_mul_sub_one_of_binaryFormDiscr_smul_rat {d m : ℕ} (hd : 1 ≤ d)
    (h : ∀ (u : ℚ) (f : Fin (d + 1) → ℚ),
      binaryFormDiscr d (u • f) = u ^ m * binaryFormDiscr d f) :
    m = 2 * (d - 1) := by
  have h1 := h 2 (sumPowBinaryForm d); rw [binaryFormDiscr_smul hd] at h1
  exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
    (mul_right_cancel₀ (binaryFormDiscr_sumPowBinaryForm_ne_zero (R := ℚ) hd) h1)).symm

/-- Uniqueness of the $\mathrm{GL}_2$-character exponent of `Polynomial.binaryFormDiscr` over `ℚ`:
for `1 ≤ d`, the unique substitution exponent is `d * (d - 1)`. -/
theorem eq_mul_sub_one_of_binaryFormDiscr_subst_rat {d n : ℕ} (hd : 1 ≤ d)
    (h : ∀ (M : Matrix (Fin 2) (Fin 2) ℚ) (f : Fin (d + 1) → ℚ),
      binaryFormDiscr d (binaryFormSubst d M f) = M.det ^ n * binaryFormDiscr d f) :
    n = d * (d - 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal fun i : Fin 2 ↦ if i.val = 0 then 2 else 1
  have h1 := h M (sumPowBinaryForm d)
  rw [binaryFormDiscr_subst hd, show M.det = 2 by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num] at h1
  exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
    (mul_right_cancel₀ (binaryFormDiscr_sumPowBinaryForm_ne_zero (R := ℚ) hd) h1)).symm

end BinaryFormDiscr

/-! ### Section 3: Symmetric Matrix Pencils, Jacobi's Identity, and Discriminant Semi-Invariance -/

section MatrixPencil

variable {R : Type*} [CommRing R] {e : ℕ}

/-- Characteristic determinant polynomial $\det(X \cdot K + L) \in R[X]$ of a matrix pencil
`(K, L)` over a commutative ring `R`. -/
noncomputable def pencilDetPoly (K L : Matrix (Fin e) (Fin e) R) : R[X] :=
  ((X : R[X]) • K.map C + L.map C).det

lemma pencilDetPoly_def (K L : Matrix (Fin e) (Fin e) R) :
    pencilDetPoly K L = ((X : R[X]) • K.map C + L.map C).det := rfl

@[simp, grind =]
lemma eval_pencilDetPoly (K L : Matrix (Fin e) (Fin e) R) (t : R) :
    (pencilDetPoly K L).eval t = (t • K + L).det := by
  rw [pencilDetPoly_def, ← coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]

lemma map_pencilDetPoly {S : Type*} [CommRing S] (φ : R →+* S) (K L : Matrix (Fin e) (Fin e) R) :
    (pencilDetPoly K L).map φ = pencilDetPoly (φ.mapMatrix K) (φ.mapMatrix L) := by
  rw [pencilDetPoly_def, pencilDetPoly_def, ← coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j; simp [RingHom.mapMatrix_apply]

@[simp, grind =]
lemma coeff_zero_pencilDetPoly (K L : Matrix (Fin e) (Fin e) R) :
    (pencilDetPoly K L).coeff 0 = L.det := by
  rw [coeff_zero_eq_eval_zero, eval_pencilDetPoly, zero_smul, zero_add]

@[simp, grind =]
lemma pencilDetPoly_diagonal (k ℓ : Fin e → R) :
    pencilDetPoly (Matrix.diagonal k) (Matrix.diagonal ℓ) =
      ∏ i : Fin e, (C (k i) * X + C (ℓ i)) := by
  rw [pencilDetPoly_def, show (X : R[X]) • (Matrix.diagonal k).map C + (Matrix.diagonal ℓ).map C =
    Matrix.diagonal (fun i ↦ C (k i) * X + C (ℓ i)) by
      ext i j; by_cases hij : i = j <;> simp [hij, mul_comm X], Matrix.det_diagonal]

lemma pencilDetPoly_congruence (g K L : Matrix (Fin e) (Fin e) R) :
    pencilDetPoly (g * K * gᵀ) (g * L * gᵀ) = (g.det ^ 2) • pencilDetPoly K L := by
  rw [pencilDetPoly_def, pencilDetPoly_def, show (X : R[X]) • (g * K * gᵀ).map C +
      (g * L * gᵀ).map C = (C.mapMatrix g) * ((X : R[X]) • K.map C + L.map C) * (C.mapMatrix gᵀ) by
      simp only [← RingHom.mapMatrix_apply (C : R →+* R[X]), map_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul],
    Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det C, ← RingHom.map_det C, Matrix.det_transpose,
    smul_eq_C_mul, map_pow]; ring

lemma natDegree_pencilDetPoly_le (K L : Matrix (Fin e) (Fin e) R) :
    (pencilDetPoly K L).natDegree ≤ e := by
  rw [pencilDetPoly_def, Matrix.det_apply']
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le e, fun σ _ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [show (∏ i : Fin e, ((X : R[X]) • K.map C + L.map C) (σ i) i) =
    ∏ i : Fin e, (C (K (σ i) i) * X + C (L (σ i) i)) from
    Finset.prod_congr rfl fun i _ ↦ by simp [mul_comm X]]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, natDegree_prod_linear_le]

/-- Degree-`e` binary form extracted from the coefficients of `Polynomial.pencilDetPoly K L`,
evaluating at `(u, v)` to `(v • K + u • L).det`. -/
noncomputable def pencilDetBinaryForm (K L : Matrix (Fin e) (Fin e) R) : Fin (e + 1) → R :=
  fun k ↦ (pencilDetPoly K L).coeff k.val

lemma pencilDetBinaryForm_def (K L : Matrix (Fin e) (Fin e) R) :
    pencilDetBinaryForm K L = fun k ↦ (pencilDetPoly K L).coeff k.val := rfl

@[simp, grind =]
lemma pencilDetBinaryForm_apply (K L : Matrix (Fin e) (Fin e) R) (k : Fin (e + 1)) :
    pencilDetBinaryForm K L k = (pencilDetPoly K L).coeff k.val := rfl

@[simp, grind =]
lemma binaryFormToPoly_pencilDetBinaryForm (K L : Matrix (Fin e) (Fin e) R) :
    binaryFormToPoly e (pencilDetBinaryForm K L) = pencilDetPoly K L := by
  ext k; rw [coeff_binaryFormToPoly]
  by_cases hk : k < e + 1
  · simp [hk, pencilDetBinaryForm_apply]
  · simp only [hk, ↓reduceDIte]
    exact (coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_pencilDetPoly_le K L) (by omega))).symm

lemma pencilDetBinaryForm_map {S : Type*} [CommRing S] (φ : R →+* S)
    (K L : Matrix (Fin e) (Fin e) R) :
    (fun k ↦ φ (pencilDetBinaryForm K L k)) =
      pencilDetBinaryForm (φ.mapMatrix K) (φ.mapMatrix L) := by
  ext k; rw [pencilDetBinaryForm_apply, pencilDetBinaryForm_apply, ← coeff_map, map_pencilDetPoly]

@[simp, grind =]
lemma pencilDetBinaryForm_diagonal (k ℓ : Fin e → R) :
    pencilDetBinaryForm (Matrix.diagonal k) (Matrix.diagonal ℓ) = prodLinearForm k ℓ := by
  ext j; rw [pencilDetBinaryForm_apply, pencilDetPoly_diagonal, prodLinearForm_apply]

lemma pencilDetBinaryForm_congruence (g K L : Matrix (Fin e) (Fin e) R) :
    pencilDetBinaryForm (g * K * gᵀ) (g * L * gᵀ) = g.det ^ 2 • pencilDetBinaryForm K L := by
  ext k; rw [pencilDetBinaryForm_apply, pencilDetPoly_congruence, Pi.smul_apply,
    AddMonoidAlgebra.coeff_smul_apply, pencilDetBinaryForm_apply]

private lemma pencilDetBinaryForm_eq_sum (K L : Matrix (Fin e) (Fin e) R) :
    pencilDetBinaryForm K L =
      ∑ σ : Equiv.Perm (Fin e), ((Equiv.Perm.sign σ : ℤ) : R) •
        prodLinearForm (fun i ↦ K (σ i) i) (fun i ↦ L (σ i) i) := by
  ext j; change (lcoeff R j.val) (pencilDetPoly K L) = _
  rw [pencilDetPoly_def, Matrix.det_apply', map_sum]
  simp only [lcoeff_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodLinearForm_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show (∏ i : Fin e, ((X : R[X]) • K.map C + L.map C) (σ i) i) =
    ∏ i : Fin e, (C (K (σ i) i) * X + C (L (σ i) i)) from
    Finset.prod_congr rfl fun i _ ↦ by simp [mul_comm X]]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Homogeneous evaluation of `Polynomial.pencilDetBinaryForm K L` at `(u, v)` equals
`(v • K + u • L).det`. -/
@[simp, grind =]
theorem evalBinaryForm_pencilDetBinaryForm (K L : Matrix (Fin e) (Fin e) R) (u v : R) :
    AlgebraicGeometry.evalBinaryForm e (pencilDetBinaryForm K L) u v = (v • K + u • L).det := by
  rw [pencilDetBinaryForm_eq_sum, Matrix.det_apply', evalBinaryForm_eq_sum]
  have hsum : ∑ j : Fin (e + 1), (∑ σ : Equiv.Perm (Fin e), ((Equiv.Perm.sign σ : ℤ) : R) •
      prodLinearForm (fun i ↦ K (σ i) i) (fun i ↦ L (σ i) i)) j * (u ^ (e - j.val) * v ^ j.val) =
      ∑ σ : Equiv.Perm (Fin e), ((Equiv.Perm.sign σ : ℤ) : R) *
        AlgebraicGeometry.evalBinaryForm e
          (prodLinearForm (fun i ↦ K (σ i) i) (fun i ↦ L (σ i) i)) u v := by
    simp only [evalBinaryForm_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [hsum]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [evalBinaryForm_prodLinearForm, show (∏ i : Fin e, (L (σ i) i * u + K (σ i) i * v)) =
      ∏ i : Fin e, (v • K + u • L) (σ i) i from Finset.prod_congr rfl fun i _ ↦ by simp; ring]

private lemma pencilDetBinaryForm_linearComb (a b c d : R) (K L : Matrix (Fin e) (Fin e) R) :
    pencilDetBinaryForm (a • K + b • L) (c • K + d • L) =
      binaryFormSubst e
        (Matrix.of fun r s : Fin 2 ↦
          if r.val = 0 then (if s.val = 0 then d else b) else (if s.val = 0 then c else a))
        (pencilDetBinaryForm K L) := by
  rw [pencilDetBinaryForm_eq_sum, pencilDetBinaryForm_eq_sum, binaryFormSubst_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [binaryFormSubst_smul, binaryFormSubst_prodLinearForm]
  congr 1
  refine congr_arg₂ prodLinearForm (_root_.funext fun i ↦ ?_) (_root_.funext fun i ↦ ?_) <;>
    · simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma derivative_det_matrix_poly :
    ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) R[X]),
      P.det.derivative = ∑ i : Fin n, (P.updateRow i (fun j ↦ (P i j).derivative)).det
  | 0, P => by simp
  | m + 1, P => by
    rw [Matrix.det_succ_row_zero, derivative_sum]
    have hterm : ∀ j : Fin (m + 1),
        ((-1 : R[X]) ^ (j : ℕ) * P 0 j * (P.submatrix Fin.succ j.succAbove).det).derivative =
          (-1 : R[X]) ^ (j : ℕ) * (P 0 j).derivative * (P.submatrix Fin.succ j.succAbove).det +
            ∑ k : Fin m, (-1 : R[X]) ^ (j : ℕ) * P 0 j *
              ((P.submatrix Fin.succ j.succAbove).updateRow k
                (fun c ↦ (P k.succ (j.succAbove c)).derivative)).det := fun j ↦ by
      have hsign : ((-1 : R[X]) ^ (j : ℕ)).derivative = 0 := by
        rw [show (-1 : R[X]) ^ (j : ℕ) = C ((-1 : R) ^ (j : ℕ)) by simp, derivative_C]
      rw [derivative_mul, derivative_mul, hsign, zero_mul, zero_add,
        derivative_det_matrix_poly, Finset.mul_sum]; rfl
    simp_rw [hterm]; rw [Finset.sum_add_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · rw [Matrix.det_succ_row_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.updateRow_self]; congr 2
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero k).symm]; congr 2; ext r c
      by_cases hrk : r = k
      · subst hrk; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hrk, Matrix.updateRow_ne ((Fin.succ_injective m).ne hrk)]

/-- Jacobi's derivative identity for `Polynomial.pencilDetPoly`: for any `e × e` matrices `K, L`
over a commutative ring `R` and any `t : R`,
$\frac{d}{dX}\det(X K + L)\big|_{X = t} = \mathrm{tr}(\mathrm{adj}(t K + L) \cdot K)$. -/
theorem eval_derivative_pencilDetPoly (K L : Matrix (Fin e) (Fin e) R) (t : R) :
    (pencilDetPoly K L).derivative.eval t = ((t • K + L).adjugate * K).trace := by
  let P : Matrix (Fin e) (Fin e) R[X] := (X : R[X]) • K.map C + L.map C
  have hP_eval : (evalRingHom t).mapMatrix P = t • K + L := by
    ext i j; simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
  have hP_deriv : ∀ i j : Fin e, (P i j).derivative.eval t = K i j := fun i j ↦ by
    rw [show P i j = C (K i j) * X + C (L i j) by simp [P, mul_comm X], derivative_add,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one, derivative_C,
      add_zero, eval_C]
  change evalRingHom t (pencilDetPoly K L).derivative = _
  rw [pencilDetPoly_def, derivative_det_matrix_poly P, map_sum, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : evalRingHom t (P.updateRow i fun j ↦ (P i j).derivative).det =
      ((t • K + L).updateRow i (K i)).det := by
    rw [RingHom.map_det]; congr 1; ext r c
    by_cases hri : r = i
    · subst hri; simp [hP_deriv]
    · simpa [Matrix.updateRow_ne hri] using congrFun (congrFun hP_eval r) c
  rw [hupd, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, Matrix.mulVec, dotProduct]
  simp [Matrix.transpose_apply]

/-- Homogeneous degree-`e` binary-form discriminant of a matrix pencil `(K, L)` over `R`. -/
noncomputable def pencilDiscr (K L : Matrix (Fin e) (Fin e) R) : R :=
  binaryFormDiscr e (pencilDetBinaryForm K L)

lemma pencilDiscr_def (K L : Matrix (Fin e) (Fin e) R) :
    pencilDiscr K L = binaryFormDiscr e (pencilDetBinaryForm K L) := rfl

lemma map_pencilDiscr {S : Type*} [CommRing S] (φ : R →+* S) (K L : Matrix (Fin e) (Fin e) R) :
    φ (pencilDiscr K L) = pencilDiscr (φ.mapMatrix K) (φ.mapMatrix L) := by
  rw [pencilDiscr_def, pencilDiscr_def, binaryFormDiscr_map, pencilDetBinaryForm_map]

@[simp, grind =]
lemma pencilDiscr_diagonal (he : 1 ≤ e) (k ℓ : Fin e → R) :
    pencilDiscr (Matrix.diagonal k) (Matrix.diagonal ℓ) =
      (-1 : R) ^ (e * (e - 1) / 2) * (e : R) ^ (e - 2) *
        (Matrix.projVandermonde k ℓ).det ^ 2 := by
  rw [pencilDiscr_def, pencilDetBinaryForm_diagonal, binaryFormDiscr_prodLinearForm he]

/-- Congruence semi-invariance of `Polynomial.pencilDiscr`: for `1 ≤ e`, simultaneous congruence
`(K, L) ↦ (g * K * gᵀ, g * L * gᵀ)` multiplies `pencilDiscr K L` by `g.det ^ (4 * (e - 1))`. -/
theorem pencilDiscr_congruence (he : 1 ≤ e) (g K L : Matrix (Fin e) (Fin e) R) :
    pencilDiscr (g * K * gᵀ) (g * L * gᵀ) = g.det ^ (4 * (e - 1)) * pencilDiscr K L := by
  rw [pencilDiscr_def, pencilDetBinaryForm_congruence, binaryFormDiscr_smul he,
    ← pow_mul, show 2 * (2 * (e - 1)) = 4 * (e - 1) by omega, pencilDiscr_def]

/-- $\mathrm{GL}_2$ pencil-action semi-invariance of `Polynomial.pencilDiscr`: for `1 ≤ e`,
replacing `(K, L)` by `(a • K + b • L, c • K + d • L)` multiplies `pencilDiscr K L` by
`(a * d - b * c) ^ (e * (e - 1))`. -/
theorem pencilDiscr_linearComb (he : 1 ≤ e) (a b c d : R) (K L : Matrix (Fin e) (Fin e) R) :
    pencilDiscr (a • K + b • L) (c • K + d • L) =
      (a * d - b * c) ^ (e * (e - 1)) * pencilDiscr K L := by
  rw [pencilDiscr_def, pencilDetBinaryForm_linearComb, binaryFormDiscr_subst he, pencilDiscr_def]
  congr 2; rw [Matrix.det_fin_two]; simp; ring

/-- Nondegenerate diagonal pencil witness over any characteristic-zero field: for `2 ≤ e`,
the pencil `(1, diag(0, 1, ..., e - 1))` has nonzero discriminant. -/
theorem pencilDiscr_one_diagonal_nat_ne_zero {K : Type*} [Field K] [CharZero K]
    {e : ℕ} (he : 2 ≤ e) :
    pencilDiscr (1 : Matrix (Fin e) (Fin e) K) (Matrix.diagonal fun i : Fin e ↦
        (i.val : K)) ≠ 0 := by
  rw [← Matrix.diagonal_one, pencilDiscr_diagonal (by omega), Matrix.det_projVandermonde]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))) (pow_ne_zero 2 ?_)
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
  simp only [one_mul]; exact sub_ne_zero.mpr (Nat.cast_injective.ne (Nat.ne_of_lt hij))

/-- Exact Sylvester diagonal monomial theorem: in `MvPolynomial (Fin e × Bool) R` (`1 ≤ e`), the
coefficient of $(\prod_i K_{ii})^{e-1} (\prod_i L_{ii})^{e-1}$ in `pencilDiscr (diag K) (diag L)`
equals $e^{e - 2} \cdot e!$. -/
theorem coeff_sylvester_diag_monomial_pencilDiscr (he : 1 ≤ e) :
    (pencilDiscr
        (Matrix.diagonal fun i : Fin e ↦
          (MvPolynomial.X (i, true) : MvPolynomial (Fin e × Bool) R))
        (Matrix.diagonal fun i : Fin e ↦
          (MvPolynomial.X (i, false) : MvPolynomial (Fin e × Bool) R))).coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin e × Bool ↦ e - 1) =
      (e : R) ^ (e - 2) * (e.factorial : R) := by
  set k : Fin e → MvPolynomial (Fin e × Bool) R := fun i ↦ MvPolynomial.X (i, true)
  set ℓ : Fin e → MvPolynomial (Fin e × Bool) R := fun i ↦ MvPolynomial.X (i, false)
  set m : (Fin e × Bool) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ e - 1)
  rw [pencilDiscr_diagonal he]
  have hsign_rev : ((Equiv.Perm.sign (Fin.revPerm (n := e)) : ℤˣ) : R) =
      (-1 : R) ^ (e * (e - 1) / 2) := by
    have hZ : ((Equiv.Perm.sign (Fin.revPerm (n := e)) : ℤˣ) : ℤ) =
        (-1 : ℤ) ^ (e * (e - 1) / 2) := by
      let v : Fin e → ℤ := fun i ↦ (i : ℤ)
      have hdet1 := congrArg Matrix.det (show Matrix.vandermonde (v ∘ Fin.revPerm) =
        (Matrix.vandermonde v).submatrix Fin.revPerm id by ext i j; simp)
      rw [Matrix.det_permute, Matrix.det_vandermonde, Matrix.det_vandermonde] at hdet1
      have hinner : ∀ i : Fin e, ∏ j ∈ Finset.Ioi i, ((v ∘ Fin.revPerm) j - (v ∘ Fin.revPerm) i) =
          (∏ _j ∈ Finset.Ioi i, (-1 : ℤ)) * ∏ j ∈ Finset.Ioi i, (v j - v i) := fun i ↦ by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
          have := i.isLt; have := j.isLt; simp only [Function.comp_apply, Fin.revPerm_apply,
            Fin.val_rev, v]; omega
      simp_rw [hinner, Finset.prod_mul_distrib, prod_Ioi_const_eq_pow] at hdet1
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr
        fun j hj ↦ by have := Fin.lt_def.mp (Finset.mem_Ioi.mp hj); simp only [v]; omega)
        hdet1.symm
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using congrArg (Int.cast : ℤ → R) hZ
  let exp : Equiv.Perm (Fin e) → ((Fin e × Bool) →₀ ℕ) := fun σ ↦
    Finsupp.equivFunOnFinite.symm (fun p ↦ if p.2 then (σ p.1 : ℕ) else ((σ p.1).rev : ℕ))
  have hdet_eq : (Matrix.projVandermonde k ℓ).det = ∑ σ : Equiv.Perm (Fin e),
      MvPolynomial.monomial (exp σ) ((Equiv.Perm.sign σ : ℤ) : R) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hterm : (∏ i : Fin e, Matrix.projVandermonde k ℓ i (σ i)) =
        MvPolynomial.monomial (exp σ) (1 : R) := by
      have h1 : (∏ i : Fin e, Matrix.projVandermonde k ℓ i (σ i)) =
          ∏ p : Fin e × Bool, MvPolynomial.X p ^ exp σ p := by
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Fintype.prod_bool, Matrix.projVandermonde_apply]; simp [k, ℓ, exp]
      rw [h1, ← MvPolynomial.prod_X_pow_eq_monomial]
      exact (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]).symm
    simp only [Matrix.transpose_apply, hterm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hadd_eq : ∀ σ τ : Equiv.Perm (Fin e), exp σ + exp τ = m ↔ τ = σ.trans Fin.revPerm :=
    fun σ τ ↦ ⟨fun h ↦ Equiv.ext fun i ↦ Fin.ext (by
        have hi := DFunLike.congr_fun h (i, true)
        simp only [add_apply, exp, m, Finsupp.equivFunOnFinite_symm_apply_apply,
          ↓reduceIte, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at hi ⊢
        have := (σ i).isLt; omega),
      fun h ↦ by
        subst h; ext ⟨i, b⟩; have := (σ i).isLt; cases b <;> simp [exp, m, Fin.val_rev] <;> omega⟩
  have hcoeff_sq : ((Matrix.projVandermonde k ℓ).det ^ 2).coeff m =
      (-1 : R) ^ (e * (e - 1) / 2) * (e.factorial : R) := by
    rw [sq, hdet_eq, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hrow : ∀ σ : Equiv.Perm (Fin e),
        ((MvPolynomial.monomial (exp σ) ((Equiv.Perm.sign σ : ℤ) : R)) *
          ∑ τ : Equiv.Perm (Fin e),
            MvPolynomial.monomial (exp τ) ((Equiv.Perm.sign τ : ℤ) : R)).coeff m =
        (-1 : R) ^ (e * (e - 1) / 2) := fun σ ↦ by
      rw [Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single (σ.trans Fin.revPerm)]
      · rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr fun h ↦ (h ((hadd_eq σ _).mpr rfl).symm).elim,
          Equiv.Perm.sign_trans, Units.val_mul, Int.cast_mul, ← mul_assoc,
          mul_comm ((Equiv.Perm.sign σ : ℤ) : R), mul_assoc,
          show ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs],
          mul_one, hsign_rev]
      · exact fun τ _ hne ↦ by
          rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
            ite_eq_right_iff.mpr fun h ↦ (hne ((hadd_eq σ τ).mp h.symm)).elim]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (e.factorial : R)]
  rw [show ((-1 : MvPolynomial (Fin e × Bool) R) ^ (e * (e - 1) / 2) *
      (e : MvPolynomial (Fin e × Bool) R) ^ (e - 2)) =
      MvPolynomial.C ((-1 : R) ^ (e * (e - 1) / 2) * (e : R) ^ (e - 2)) by simp,
    MvPolynomial.coeff_C_mul, hcoeff_sq]
  have hsign_sq : (-1 : R) ^ (e * (e - 1) / 2) * (-1 : R) ^ (e * (e - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination ((e : R) ^ (e - 2) * (e.factorial : R)) * hsign_sq

/-- Over any characteristic-zero commutative ring `R`, the Sylvester diagonal monomial coefficient
of `pencilDiscr` is nonzero (`1 ≤ e`). -/
theorem coeff_sylvester_diag_monomial_pencilDiscr_ne_zero [CharZero R] (he : 1 ≤ e) :
    (pencilDiscr
        (Matrix.diagonal fun i : Fin e ↦
          (MvPolynomial.X (i, true) : MvPolynomial (Fin e × Bool) R))
        (Matrix.diagonal fun i : Fin e ↦
          (MvPolynomial.X (i, false) : MvPolynomial (Fin e × Bool) R))).coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin e × Bool ↦ e - 1) ≠ 0 := by
  rw [coeff_sylvester_diag_monomial_pencilDiscr he,
    show (e : R) ^ (e - 2) * (e.factorial : R) = ((e ^ (e - 2) * e.factorial : ℕ) : R) by
      push_cast; rfl]
  exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero e))

/-- Uniqueness of the $\mathrm{GL}_e$-congruence weight of `Polynomial.pencilDiscr` over `ℚ`:
for `2 ≤ e`, the unique exponent is `4 * (e - 1)`. -/
theorem eq_four_mul_sub_one_of_pencilDiscr_congruence_rat {e m : ℕ} (he : 2 ≤ e)
    (h : ∀ g K L : Matrix (Fin e) (Fin e) ℚ,
      pencilDiscr (g * K * gᵀ) (g * L * gᵀ) = g.det ^ m * pencilDiscr K L) :
    m = 4 * (e - 1) := by
  let g : Matrix (Fin e) (Fin e) ℚ := Matrix.diagonal fun i : Fin e ↦ if i.val = 0 then 2 else 1
  have hgdet : g.det = 2 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, by omega⟩ : Fin e)]
    · simp
    · exact fun i _ hi ↦ by simp [show i.val ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have h1 := h g 1 (Matrix.diagonal fun i : Fin e ↦ (i.val : ℚ))
  rw [pencilDiscr_congruence (by omega), hgdet] at h1
  exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
    (mul_right_cancel₀ (pencilDiscr_one_diagonal_nat_ne_zero (K := ℚ) he) h1)).symm

/-- Uniqueness of the $\mathrm{GL}_2$-pencil weight of `Polynomial.pencilDiscr` over `ℚ`:
for `2 ≤ e`, the unique exponent is `e * (e - 1)`. -/
theorem eq_mul_sub_one_of_pencilDiscr_linearComb_rat {e n : ℕ} (he : 2 ≤ e)
    (h : ∀ (a b c d : ℚ) (K L : Matrix (Fin e) (Fin e) ℚ),
      pencilDiscr (a • K + b • L) (c • K + d • L) = (a * d - b * c) ^ n * pencilDiscr K L) :
    n = e * (e - 1) := by
  have h1 := h 2 0 0 1 1 (Matrix.diagonal fun i : Fin e ↦ (i.val : ℚ))
  rw [pencilDiscr_linearComb (by omega), show (2 : ℚ) * 1 - 0 * 0 = 2 by norm_num] at h1
  exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
    (mul_right_cancel₀ (pencilDiscr_one_diagonal_nat_ne_zero (K := ℚ) he) h1)).symm

end MatrixPencil

/-! ### Section 4: Corank-1 Symmetric Adjugate Tangency Characterization -/

section CorankOneTangency

variable {K : Type*} [Field K] {e : ℕ}

private lemma det_eq_zero_iff_pos_finrank_ker (M : Matrix (Fin e) (Fin e) K) :
    M.det = 0 ↔ 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by
  rw [← Matrix.exists_mulVec_eq_zero_iff, Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨fun ⟨v, hv_ne, hv⟩ ↦ ⟨⟨v, LinearMap.mem_ker.mpr hv⟩, by simpa using hv_ne⟩,
    fun ⟨⟨v, hv⟩, hv_ne⟩ ↦ ⟨v, by simpa using hv_ne, LinearMap.mem_ker.mp hv⟩⟩

/-- Over any field `K`, if `2 ≤ e` and `M₀.adjugate = 0`, then
`2 ≤ Module.finrank K (LinearMap.ker M₀.mulVecLin)`. -/
theorem two_le_finrank_ker_of_adjugate_eq_zero (he : 2 ≤ e)
    {M₀ : Matrix (Fin e) (Fin e) K} (hadj : M₀.adjugate = 0) :
    2 ≤ Module.finrank K (LinearMap.ker M₀.mulVecLin) := by
  by_contra hlt2
  have hdet0 : M₀.det = 0 := by
    have hmul := Matrix.mul_adjugate M₀; rw [hadj, Matrix.mul_zero] at hmul
    simpa using (congrFun (congrFun hmul ⟨0, by omega⟩) ⟨0, by omega⟩).symm
  obtain ⟨⟨v, hv_mem⟩, hv_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    ((det_eq_zero_iff_pos_finrank_ker M₀).mp hdet0)
  have hv_ne : v ≠ 0 := Subtype.coe_ne_coe.mpr hv_ne_sub
  have hker_eq1 : Module.finrank K (LinearMap.ker M₀.mulVecLin) = 1 := by
    have hpos := (det_eq_zero_iff_pos_finrank_ker M₀).mp hdet0; omega
  have hspan : LinearMap.ker M₀.mulVecLin = K ∙ v := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)
    (by rw [finrank_span_singleton hv_ne, hker_eq1])).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin e, v i₀ ≠ 0 :=
    by_contra fun hall ↦ hv_ne (_root_.funext fun i ↦ by_contra fun h ↦ hall ⟨i, h⟩)
  have hrange_lt : Module.finrank K (LinearMap.range M₀.mulVecLin) <
      Module.finrank K (Fin e → K) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
    rw [Module.finrank_fin_fun] at hrn ⊢; omega
  obtain ⟨w, hw⟩ := Submodule.exists_of_finrank_lt (LinearMap.range M₀.mulVecLin) hrange_lt
  have hcol_det0 : (M₀.updateCol i₀ w).det = 0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hadj, Matrix.zero_mulVec,
      Pi.zero_apply]
  obtain ⟨⟨u, hu_mem⟩, hu_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    ((det_eq_zero_iff_pos_finrank_ker _).mp hcol_det0)
  have hu_eq : M₀.mulVec (Function.update u i₀ 0) + u i₀ • w = 0 := by
    have hmv : (M₀.updateCol i₀ w).mulVec u = M₀.mulVec (Function.update u i₀ 0) + u i₀ • w := by
      ext r; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [Matrix.updateCol_self, Function.update_self, mul_zero, zero_add, add_comm, mul_comm]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by
        have hne := Finset.ne_of_mem_erase hx
        rw [Matrix.updateCol_ne hne, Function.update_of_ne hne]
    rw [← hmv]; exact LinearMap.mem_ker.mp hu_mem
  have hui₀ : u i₀ = 0 := by_contra fun hui₀_ne ↦ hw (-u i₀) (neg_ne_zero.mpr hui₀_ne)
    ⟨Function.update u i₀ 0, by
      rw [Matrix.mulVecLin_apply, neg_smul, eq_neg_iff_add_eq_zero]; exact hu_eq⟩
  have hu_ker : u ∈ LinearMap.ker M₀.mulVecLin := LinearMap.mem_ker.mpr (by
    rwa [hui₀, zero_smul, add_zero, show Function.update u i₀ 0 = u by
      ext x; by_cases hx : x = i₀ <;> simp [hx, hui₀]] at hu_eq)
  rw [hspan, Submodule.mem_span_singleton] at hu_ker
  rcases hu_ker with ⟨c, rfl⟩
  exact (Subtype.coe_ne_coe.mpr hu_ne_sub)
    (by simp [(mul_eq_zero.mp (by simpa using hui₀)).resolve_right hi₀])

/-- Exact rank-1 factorization of the classical adjugate trace pairing for a corank-1 symmetric
matrix `M₀` over a field `K`. -/
theorem exists_ne_zero_trace_adjugate_mul_eq_dotProduct
    {M₀ : Matrix (Fin e) (Fin e) K} (hM₀ : M₀.IsSymm)
    (hker : Module.finrank K (LinearMap.ker M₀.mulVecLin) = 1)
    {v : Fin e → K} (hv_ne : v ≠ 0) (hv_ker : M₀.mulVec v = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ N : Matrix (Fin e) (Fin e) K,
      (M₀.adjugate * N).trace = c * dotProduct v (N.mulVec v) := by
  have he_ne0 : e ≠ 0 := by
    rintro rfl; have hle := Submodule.finrank_le (LinearMap.ker M₀.mulVecLin)
    rw [Module.finrank_fin_fun] at hle; omega
  by_cases he1 : e = 1
  · subst he1
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (_root_.funext fun i : Fin 1 ↦ by fin_cases i; exact h0)
    refine ⟨(v 0 * v 0)⁻¹, inv_ne_zero (mul_ne_zero hv0 hv0), fun N ↦ ?_⟩
    rw [show M₀.adjugate = 1 by ext i j; fin_cases i; fin_cases j; simp [Matrix.adjugate_apply],
      Matrix.one_mul, Matrix.trace]
    simp only [Matrix.diag_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_one]; field_simp [hv0]
  · have hdet0 : M₀.det = 0 := (det_eq_zero_iff_pos_finrank_ker M₀).mpr (by omega)
    have hspan : LinearMap.ker M₀.mulVecLin = K ∙ v := (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hv_ker))
      (by rw [finrank_span_singleton hv_ne, hker])).symm
    have hadj_col : ∀ j : Fin e, ∃ c : K, (fun i ↦ M₀.adjugate i j) = c • v := fun j ↦ by
      have hmul : M₀ * M₀.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet0, zero_smul]
      have hcol_ker : (fun i ↦ M₀.adjugate i j) ∈ LinearMap.ker M₀.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hmul i) j
      rw [hspan, Submodule.mem_span_singleton] at hcol_ker
      rcases hcol_ker with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin e, v i₀ ≠ 0 :=
      by_contra fun hall ↦ hv_ne (_root_.funext fun i ↦ by_contra fun h ↦ hall ⟨i, h⟩)
    obtain ⟨c₀, hc₀⟩ := hadj_col i₀; let c : K := c₀ / v i₀
    have hadj_entry : ∀ i j : Fin e, M₀.adjugate i j = c * v i * v j := fun i j ↦ by
      obtain ⟨cj, hcj⟩ := hadj_col j
      have hij := congrFun hcj i; have hi₀j := congrFun hcj i₀; have hji₀ := congrFun hc₀ j
      have hj_symm : M₀.adjugate i₀ j = M₀.adjugate j i₀ := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hM₀.adjugate.eq j) i₀
      simp only [Pi.smul_apply, smul_eq_mul] at hij hi₀j hji₀
      have hcj_val : cj = c * v j := by
        dsimp only [c]; rw [div_mul_eq_mul_div, eq_div_iff hi₀, ← hi₀j, hj_symm, hji₀]
      rw [hij, hcj_val, mul_right_comm]
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have h2 := two_le_finrank_ker_of_adjugate_eq_zero (by omega) (M₀ := M₀) (by
        ext i j; rw [hadj_entry, hc0, zero_mul, zero_mul, Matrix.zero_apply])
      omega
    refine ⟨c, hc_ne, fun N ↦ ?_⟩
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, hadj_entry]
    rw [Finset.sum_comm, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Corank-1 tangency characterization over any field `K`: if `M₀` is symmetric with
`Module.finrank K (LinearMap.ker M₀.mulVecLin) = 1` and nonzero kernel vector `v`, then
`(M₀.adjugate * N).trace = 0 ↔ dotProduct v (N.mulVec v) = 0`. -/
theorem trace_adjugate_mul_eq_zero_iff_dotProduct
    {M₀ : Matrix (Fin e) (Fin e) K} (hM₀ : M₀.IsSymm)
    (hker : Module.finrank K (LinearMap.ker M₀.mulVecLin) = 1)
    {v : Fin e → K} (hv_ne : v ≠ 0) (hv_ker : M₀.mulVec v = 0)
    (N : Matrix (Fin e) (Fin e) K) :
    (M₀.adjugate * N).trace = 0 ↔ dotProduct v (N.mulVec v) = 0 := by
  obtain ⟨c, hc_ne, hc⟩ := exists_ne_zero_trace_adjugate_mul_eq_dotProduct hM₀ hker hv_ne hv_ker
  rw [hc N, mul_eq_zero]; simp [hc_ne]

end CorankOneTangency

/-! ### Section 5: Discriminant Pencil Virtual Class -/

section DiscriminantPencilClass

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The virtual divisor class $(e - 1)(e\, c_1(F) - (e^2 + e - 4)\, c_1(E))$ associated to a
discriminant locus of pencils of rank-`e` symmetric forms, valued in any `ℚ`-module `M`. -/
def discriminantPencilClass (e : ℕ) (c1E c1F : M) : M :=
  ((e : ℚ) - 1) • ((e : ℚ) • c1F - ((e : ℚ) ^ 2 + (e : ℚ) - 4) • c1E)

lemma discriminantPencilClass_def (e : ℕ) (c1E c1F : M) :
    discriminantPencilClass e c1E c1F =
      ((e : ℚ) - 1) • ((e : ℚ) • c1F - ((e : ℚ) ^ 2 + (e : ℚ) - 4) • c1E) := rfl

@[simp, grind =]
lemma discriminantPencilClass_one (c1E c1F : M) : discriminantPencilClass 1 c1E c1F = 0 := by
  simp [discriminantPencilClass_def]

@[simp, grind =]
lemma discriminantPencilClass_zero_both (e : ℕ) : discriminantPencilClass e (0 : M) 0 = 0 := by
  simp [discriminantPencilClass_def]

lemma discriminantPencilClass_add (e : ℕ) (c1E₁ c1E₂ c1F₁ c1F₂ : M) :
    discriminantPencilClass e (c1E₁ + c1E₂) (c1F₁ + c1F₂) =
      discriminantPencilClass e c1E₁ c1F₁ + discriminantPencilClass e c1E₂ c1F₂ := by
  simp only [discriminantPencilClass_def, smul_add, smul_sub]; abel

lemma discriminantPencilClass_smul (e : ℕ) (a : ℚ) (c1E c1F : M) :
    discriminantPencilClass e (a • c1E) (a • c1F) = a • discriminantPencilClass e c1E c1F := by
  simp only [discriminantPencilClass_def, smul_sub, smul_comm _ a]

lemma map_discriminantPencilClass {N : Type*} [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (e : ℕ) (c1E c1F : M) :
    f (discriminantPencilClass e c1E c1F) = discriminantPencilClass e (f c1E) (f c1F) := by
  simp only [discriminantPencilClass_def, map_smul, map_sub]

/-- Non-vacuity witness: in any nontrivial `ℚ`-module `M`, for `2 ≤ e` there exist classes
`c1E, c1F : M` with `discriminantPencilClass e c1E c1F ≠ 0`. -/
theorem exists_discriminantPencilClass_ne_zero [Nontrivial M] {e : ℕ} (he : 2 ≤ e) :
    ∃ c1E c1F : M, discriminantPencilClass e c1E c1F ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have heq : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
  refine ⟨0, x, ?_⟩; rw [discriminantPencilClass_def, smul_zero, sub_zero, smul_smul]
  exact smul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hx

/-- Non-tautology witness: in any nontrivial `ℚ`-module `M`, for `2 ≤ e` there exist nonzero
classes `c1E, c1F : M` whose discriminant pencil class vanishes. -/
theorem exists_discriminantPencilClass_eq_zero_of_ne_zero [Nontrivial M] {e : ℕ} (he : 2 ≤ e) :
    ∃ c1E c1F : M, c1E ≠ 0 ∧ c1F ≠ 0 ∧ discriminantPencilClass e c1E c1F = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have heq : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
  refine ⟨(e : ℚ) • x, ((e : ℚ) ^ 2 + (e : ℚ) - 4) • x,
    smul_ne_zero (by linarith) hx, smul_ne_zero (by nlinarith) hx, ?_⟩
  rw [discriminantPencilClass_def, smul_smul, smul_smul, mul_comm (e : ℚ), sub_self, smul_zero]

end DiscriminantPencilClass

end Polynomial
