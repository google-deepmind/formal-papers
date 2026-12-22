module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Formal Moment Functionals, Hankel Quasi-Definiteness, and Three-Term Orthogonal Polynomials

This module develops the algebraic theory of univariate moment functionals, Hankel determinants,
Laurent-series constant-term residue functionals, Padé orthogonality, and three-term orthogonal
polynomial recurrences over commutative rings and fields.

## Main declarations

* `PaperLib.Polynomial.momentFunctional`, `PaperLib.Polynomial.apply_eq_momentFunctional`,
  `PaperLib.Polynomial.hankelMatrix`,
  `PaperLib.Polynomial.IsQuasiDefinite`, `PaperLib.Polynomial.IsOrthogonalFamily`,
  `PaperLib.Polynomial.IsOrthogonalPrefix`,
  `PaperLib.Polynomial.coeffPrefixMatrix`,
  `PaperLib.Polynomial.prod_leadingCoeff_sq_mul_det_hankelMatrix`,
  `PaperLib.Polynomial.IsOrthogonalFamily.isQuasiDefinite`,
  `PaperLib.Polynomial.apply_mul_eq_zero_of_degree_lt`,
  `PaperLib.Polynomial.apply_mul_eq_zero_of_natDegree_lt`.
* `PaperLib.Polynomial.evalAtInf`, `PaperLib.Polynomial.seriesFunctional`,
  `PaperLib.Polynomial.residueFunctional`,
  `PaperLib.Polynomial.residueFunctional_eq_coeff_zero`,
  `PaperLib.Polynomial.residueFunctional_mul_eq_zero_of_coeff_lt`,
  `PaperLib.Polynomial.residueFunctional_mul_eq_zero_of_le_order`,
  `PaperLib.Polynomial.isOrthogonalFamily_residueFunctional_of_coeff_lt`.
* `PaperLib.Polynomial.monicThreeTerm`, `PaperLib.Polynomial.apply_sq_eq_of_threeTerm`,
  `PaperLib.Polynomial.apply_sq_monicThreeTerm`,
  `PaperLib.Polynomial.apply_sq_monicThreeTerm_eq_prod`,
  `PaperLib.Polynomial.not_isQuasiDefinite_const_one`, `PaperLib.Polynomial.chebyshevUFunctional`,
  `PaperLib.Polynomial.isQuasiDefinite_chebyshevUFunctional`.
-/

public section

noncomputable section

open scoped PowerSeries LaurentSeries Matrix

open Polynomial
namespace PaperLib.Polynomial

/-! ### 1. Moment Functionals, Hankel Matrices, and Quasi-Definiteness -/

section Semiring
variable {R : Type*} [Semiring R]

/-- The `R`-linear moment functional on `R[X]` associated with `μ : ℕ → R`. -/
@[expose] def momentFunctional (μ : ℕ → R) : R[X] →ₗ[R] R := lsum fun i ↦ LinearMap.mulRight R (μ i)

theorem momentFunctional_def (μ : ℕ → R) :
    momentFunctional μ = lsum fun i ↦ LinearMap.mulRight R (μ i) := rfl

theorem momentFunctional_apply (μ : ℕ → R) (p : R[X]) :
    momentFunctional μ p = ∑ i ∈ p.support, p.coeff i * μ i := rfl

@[simp, grind =] theorem momentFunctional_monomial (μ : ℕ → R) (n : ℕ) (c : R) :
    momentFunctional μ (monomial n c) = c * μ n := by
  simp [momentFunctional_def, sum_monomial_index]

@[simp, grind =] theorem momentFunctional_C (μ : ℕ → R) (c : R) :
    momentFunctional μ (C c) = c * μ 0 := by rw [← monomial_zero_left, momentFunctional_monomial]

@[simp, grind =] theorem momentFunctional_one (μ : ℕ → R) : momentFunctional μ 1 = μ 0 := by
  rw [← C_1, momentFunctional_C, one_mul]

@[simp, grind =] theorem momentFunctional_X_pow (μ : ℕ → R) (n : ℕ) :
    momentFunctional μ (X ^ n) = μ n := by
  rw [← monomial_one_right_eq_X_pow, momentFunctional_monomial, one_mul]

@[simp, grind =] theorem momentFunctional_X (μ : ℕ → R) : momentFunctional μ X = μ 1 := by
  simpa using momentFunctional_X_pow μ 1

/-- Every `R`-linear functional `L : R[X] →ₗ[R] R` is the moment functional of `n ↦ L (X ^ n)`. -/
theorem eq_momentFunctional (L : R[X] →ₗ[R] R) : L = momentFunctional (fun n ↦ L (X ^ n)) := by
  refine lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul,
    smul_eq_mul, momentFunctional_X_pow]

/-- Evaluation of `L : R[X] →ₗ[R] R` agrees with `momentFunctional (fun n ↦ L (X ^ n))`. -/
theorem apply_eq_momentFunctional (L : R[X] →ₗ[R] R) (p : R[X]) :
    L p = momentFunctional (fun n ↦ L (X ^ n)) p := DFunLike.congr_fun (eq_momentFunctional L) p

/-- Two `R`-linear functionals on `R[X]` coincide if and only if they agree on all `X ^ n`. -/
theorem linearMap_ext_X_pow {L₁ L₂ : R[X] →ₗ[R] R} : L₁ = L₂ ↔ ∀ n : ℕ, L₁ (X ^ n) = L₂ (X ^ n) :=
  ⟨fun h n ↦ DFunLike.congr_fun h (X ^ n),
    fun h ↦ by rw [eq_momentFunctional L₁, eq_momentFunctional L₂, _root_.funext h]⟩

/-- The `n × n` Hankel moment matrix `(L (X ^ (i + j)))_{0 ≤ i, j < n}` attached to `L`. -/
@[expose] def hankelMatrix (L : R[X] →ₗ[R] R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ L (X ^ ((i : ℕ) + (j : ℕ)))

theorem hankelMatrix_def (L : R[X] →ₗ[R] R) (n : ℕ) :
    hankelMatrix L n = Matrix.of fun i j : Fin n ↦ L (X ^ ((i : ℕ) + (j : ℕ))) := rfl

@[simp, grind =] theorem hankelMatrix_apply (L : R[X] →ₗ[R] R) (n : ℕ) (i j : Fin n) :
    hankelMatrix L n i j = L (X ^ ((i : ℕ) + (j : ℕ))) := rfl

@[simp] theorem transpose_hankelMatrix (L : R[X] →ₗ[R] R) (n : ℕ) :
    (hankelMatrix L n)ᵀ = hankelMatrix L n := by ext i j; simp [add_comm]

theorem isSymm_hankelMatrix (L : R[X] →ₗ[R] R) (n : ℕ) : (hankelMatrix L n).IsSymm :=
  transpose_hankelMatrix L n

@[grind =] theorem hankelMatrix_momentFunctional_apply (μ : ℕ → R) (n : ℕ) (i j : Fin n) :
    hankelMatrix (momentFunctional μ) n i j = μ ((i : ℕ) + (j : ℕ)) := by
  simp [hankelMatrix_apply]

theorem hankelMatrix_momentFunctional (μ : ℕ → R) (n : ℕ) :
    hankelMatrix (momentFunctional μ) n = Matrix.of fun i j : Fin n ↦ μ ((i : ℕ) + (j : ℕ)) := by
  ext i j; simp

end Semiring

section CommRing
variable {R : Type*} [CommRing R]

/-- A formal linear functional `L : R[X] →ₗ[R] R` is *quasi-definite* if every leading principal
Hankel moment matrix `hankelMatrix L n` has nonzero determinant. -/
@[expose] def IsQuasiDefinite (L : R[X] →ₗ[R] R) : Prop := ∀ n : ℕ, (hankelMatrix L n).det ≠ 0

theorem isQuasiDefinite_def (L : R[X] →ₗ[R] R) :
    IsQuasiDefinite L = ∀ n : ℕ, (hankelMatrix L n).det ≠ 0 := rfl

@[grind =] theorem isQuasiDefinite_iff {L : R[X] →ₗ[R] R} :
    IsQuasiDefinite L ↔ ∀ n : ℕ, (hankelMatrix L n).det ≠ 0 := Iff.rfl

theorem IsQuasiDefinite.det_ne_zero {L : R[X] →ₗ[R] R} (hL : IsQuasiDefinite L) (n : ℕ) :
    (hankelMatrix L n).det ≠ 0 := hL n

theorem IsQuasiDefinite.apply_one_ne_zero {L : R[X] →ₗ[R] R} (hL : IsQuasiDefinite L) : L 1 ≠ 0 :=
  by simpa [Matrix.det_unique] using hL.det_ne_zero 1

theorem IsQuasiDefinite.ne_zero {L : R[X] →ₗ[R] R} (hL : IsQuasiDefinite L) :
    L ≠ 0 := fun h0 ↦ hL.apply_one_ne_zero (by simp [h0])

/-- Scaling a quasi-definite functional by `c ≠ 0` over a domain preserves quasi-definiteness. -/
theorem IsQuasiDefinite.smul [NoZeroDivisors R] {L : R[X] →ₗ[R] R} (hL : IsQuasiDefinite L)
    {c : R} (hc : c ≠ 0) : IsQuasiDefinite (c • L) := fun n ↦ by
  rw [show hankelMatrix (c • L) n = c • hankelMatrix L n by ext; simp, Matrix.det_smul,
    Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero n hc) (hL.det_ne_zero n)

/-! ### 2. Formal Orthogonal Polynomial Families and Hankel Determinant Factorization -/

/-- A sequence `P : ℕ → R[X]` is a *formal orthogonal polynomial family* for `L` if each `P i` is
nonzero of degree `i`, `L (P i * P j) = 0` for `i ≠ j`, and `L (P i ^ 2) ≠ 0` for all `i`. -/
@[expose] def IsOrthogonalFamily (L : R[X] →ₗ[R] R) (P : ℕ → R[X]) : Prop :=
  (∀ i, (P i).natDegree = i ∧ P i ≠ 0) ∧
    (∀ i j, i ≠ j → L (P i * P j) = 0) ∧ ∀ i, L (P i ^ 2) ≠ 0

theorem isOrthogonalFamily_def (L : R[X] →ₗ[R] R) (P : ℕ → R[X]) :
    IsOrthogonalFamily L P = ((∀ i, (P i).natDegree = i ∧ P i ≠ 0) ∧
      (∀ i j, i ≠ j → L (P i * P j) = 0) ∧ ∀ i, L (P i ^ 2) ≠ 0) := rfl

@[grind =] theorem isOrthogonalFamily_iff {L : R[X] →ₗ[R] R} {P : ℕ → R[X]} :
    IsOrthogonalFamily L P ↔ (∀ i, (P i).natDegree = i ∧ P i ≠ 0) ∧
      (∀ i j, i ≠ j → L (P i * P j) = 0) ∧ ∀ i, L (P i ^ 2) ≠ 0 := Iff.rfl

theorem IsOrthogonalFamily.natDegree_eq {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) (i : ℕ) : (P i).natDegree = i := (hP.1 i).1

theorem IsOrthogonalFamily.ne_zero {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) (i : ℕ) : P i ≠ 0 := (hP.1 i).2

theorem IsOrthogonalFamily.degree_eq {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) (i : ℕ) : (P i).degree = i :=
  (degree_eq_natDegree (hP.ne_zero i)).trans (congrArg Nat.cast (hP.natDegree_eq i))

theorem IsOrthogonalFamily.leadingCoeff_ne_zero {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) (i : ℕ) : (P i).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (hP.ne_zero i)

theorem IsOrthogonalFamily.apply_mul_eq_zero {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) {i j : ℕ} (hij : i ≠ j) : L (P i * P j) = 0 := hP.2.1 i j hij

theorem IsOrthogonalFamily.apply_sq_ne_zero {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) (i : ℕ) : L (P i ^ 2) ≠ 0 := hP.2.2 i

theorem IsOrthogonalFamily.smul_functional [NoZeroDivisors R] {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) {c : R} (hc : c ≠ 0) : IsOrthogonalFamily (c • L) P :=
  ⟨hP.1, fun _ _ hij ↦ by simp [hP.apply_mul_eq_zero hij],
    fun i ↦ by simpa using mul_ne_zero hc (hP.apply_sq_ne_zero i)⟩

/-- Prefix version of formal orthogonality on `{0, ..., n - 1}`. -/
@[expose] def IsOrthogonalPrefix (L : R[X] →ₗ[R] R) (P : ℕ → R[X]) (n : ℕ) : Prop :=
  (∀ i < n, (P i).natDegree = i ∧ P i ≠ 0) ∧ ∀ i < n, ∀ j < n, i ≠ j → L (P i * P j) = 0

theorem isOrthogonalPrefix_def (L : R[X] →ₗ[R] R) (P : ℕ → R[X]) (n : ℕ) :
    IsOrthogonalPrefix L P n = ((∀ i < n, (P i).natDegree = i ∧ P i ≠ 0) ∧
      ∀ i < n, ∀ j < n, i ≠ j → L (P i * P j) = 0) := rfl

@[grind =] theorem isOrthogonalPrefix_iff {L : R[X] →ₗ[R] R} {P : ℕ → R[X]} {n : ℕ} :
    IsOrthogonalPrefix L P n ↔ (∀ i < n, (P i).natDegree = i ∧ P i ≠ 0) ∧
      ∀ i < n, ∀ j < n, i ≠ j → L (P i * P j) = 0 := Iff.rfl

theorem IsOrthogonalFamily.isOrthogonalPrefix {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) (n : ℕ) : IsOrthogonalPrefix L P n :=
  ⟨fun i _ ↦ hP.1 i, fun _ _ _ _ hij ↦ hP.apply_mul_eq_zero hij⟩

/-- Lower-triangular coefficient matrix `(P i).coeff j` (`0 ≤ i, j < n`) of `P`. -/
@[expose] def coeffPrefixMatrix (P : ℕ → R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ (P i).coeff j

theorem coeffPrefixMatrix_def (P : ℕ → R[X]) (n : ℕ) :
    coeffPrefixMatrix P n = Matrix.of fun i j : Fin n ↦ (P i).coeff j := rfl

@[simp, grind =] theorem coeffPrefixMatrix_apply (P : ℕ → R[X]) (n : ℕ) (i j : Fin n) :
    coeffPrefixMatrix P n i j = (P i).coeff j := rfl

/-- If `(P i).natDegree ≤ i` for all `i < n`, then `coeffPrefixMatrix P n` is lower triangular. -/
theorem isLowerTriangular_coeffPrefixMatrix {P : ℕ → R[X]} {n : ℕ}
    (hdeg : ∀ i < n, (P i).natDegree ≤ i) : (coeffPrefixMatrix P n).IsLowerTriangular :=
  fun i _ hij ↦ coeff_eq_zero_of_natDegree_lt ((hdeg i i.isLt).trans_lt hij)

/-- Determinant of `coeffPrefixMatrix P n` for a degree-graded prefix `(P i).natDegree = i`. -/
theorem det_coeffPrefixMatrix {P : ℕ → R[X]} {n : ℕ} (hdeg : ∀ i < n, (P i).natDegree = i) :
    (coeffPrefixMatrix P n).det = ∏ i : Fin n, (P i).leadingCoeff := by
  rw [Matrix.det_of_isLowerTriangular _
    (isLowerTriangular_coeffPrefixMatrix fun i hi ↦ (hdeg i hi).le)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [coeffPrefixMatrix_apply, ← coeff_natDegree, hdeg i i.isLt]

/-- Congruence identity expressing `L (P i * P j)` from `hankelMatrix` and `coeffPrefixMatrix`. -/
theorem coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_apply (L : R[X] →ₗ[R] R)
    {P : ℕ → R[X]} {n : ℕ} (hdeg : ∀ i < n, (P i).natDegree ≤ i) (i j : Fin n) :
    (coeffPrefixMatrix P n * hankelMatrix L n * (coeffPrefixMatrix P n)ᵀ) i j = L (P i * P j) := by
  have hsum : ∀ k : Fin n, P k = ∑ a : Fin n, C ((P k).coeff a) * X ^ (a : ℕ) := fun k ↦ by
    have h := as_sum_range_C_mul_X_pow' (P k) (n := n) ((hdeg k k.isLt).trans_lt k.isLt)
    rwa [← Fin.sum_univ_eq_sum_range] at h
  conv_rhs => rw [hsum i, hsum j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coeffPrefixMatrix_apply, hankelMatrix_apply,
    Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (C ((P i).coeff a) * X ^ (a : ℕ)) * (C ((P j).coeff b) * X ^ (b : ℕ)) =
      ((P i).coeff a * (P j).coeff b) • X ^ ((a : ℕ) + (b : ℕ)) by
    rw [smul_eq_C_mul, C_mul, pow_add]; ring, map_smul, smul_eq_mul]; ring

/-- For an orthogonal prefix of length `n`, `C * hankelMatrix L n * Cᵀ` is diagonal. -/
theorem coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_eq_diagonal {L : R[X] →ₗ[R] R}
    {P : ℕ → R[X]} {n : ℕ} (hP : IsOrthogonalPrefix L P n) :
    coeffPrefixMatrix P n * hankelMatrix L n * (coeffPrefixMatrix P n)ᵀ =
      Matrix.diagonal (fun i : Fin n ↦ L (P i ^ 2)) := by
  ext i j
  rw [coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_apply L
    (fun k hk ↦ (hP.1 k hk).1.le) i j, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [sq]
  · rw [ite_eq_right hij]; exact hP.2 i i.isLt j j.isLt (Fin.val_ne_of_ne hij)

/-- **Gram–Hankel Determinant Factorization**: for any formal orthogonal prefix of length `n`,
`(∏ i : Fin n, (P i).leadingCoeff) ^ 2 * (hankelMatrix L n).det = ∏ i : Fin n, L (P i ^ 2)`. -/
theorem prod_leadingCoeff_sq_mul_det_hankelMatrix {L : R[X] →ₗ[R] R} {P : ℕ → R[X]} {n : ℕ}
    (hP : IsOrthogonalPrefix L P n) :
    (∏ i : Fin n, (P i).leadingCoeff) ^ 2 * (hankelMatrix L n).det = ∏ i : Fin n, L (P i ^ 2) := by
  have hdet := congrArg Matrix.det (coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_eq_diagonal hP)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_coeffPrefixMatrix (fun i hi ↦ (hP.1 i hi).1), Matrix.det_diagonal] at hdet
  linear_combination hdet

/-- Specialization of `prod_leadingCoeff_sq_mul_det_hankelMatrix` to `IsOrthogonalFamily`. -/
theorem IsOrthogonalFamily.prod_leadingCoeff_sq_mul_det_hankelMatrix {L : R[X] →ₗ[R] R}
    {P : ℕ → R[X]} (hP : IsOrthogonalFamily L P) (n : ℕ) :
    (∏ i : Fin n, (P i).leadingCoeff) ^ 2 * (hankelMatrix L n).det = ∏ i : Fin n, L (P i ^ 2) :=
  PaperLib.Polynomial.prod_leadingCoeff_sq_mul_det_hankelMatrix (hP.isOrthogonalPrefix n)

/-- Over a domain, any `IsOrthogonalFamily` forces `IsQuasiDefinite L`. -/
theorem IsOrthogonalFamily.isQuasiDefinite [NoZeroDivisors R] {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hP : IsOrthogonalFamily L P) : IsQuasiDefinite L := by
  have : Nontrivial R := nontrivial_of_ne (L (P 0 ^ 2)) 0 (hP.apply_sq_ne_zero 0)
  intro n
  have hprod : ∏ i : Fin n, L (P i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP.apply_sq_ne_zero i
  rw [← hP.prod_leadingCoeff_sq_mul_det_hankelMatrix n] at hprod
  exact right_ne_zero_of_mul hprod

/-- If `(P j)_{j < i}` have unit leading coefficients and are orthogonal to `P i`, then `P i` is
`L`-orthogonal to every polynomial `q` with `q.degree < i` (including `q = 0`). -/
theorem apply_mul_eq_zero_of_degree_lt {L : R[X] →ₗ[R] R} {P : ℕ → R[X]} {i : ℕ}
    (hdeg : ∀ j < i, (P j).natDegree = j ∧ IsUnit (P j).leadingCoeff)
    (horth : ∀ j < i, L (P i * P j) = 0) {q : R[X]} (hq : q.degree < i) : L (P i * q) = 0 := by
  nontriviality R
  let S : Polynomial.Sequence R :=
    { elems' := fun k ↦ if hk : k < i then P k else X ^ k
      degree_eq' := fun k ↦ by
        split_ifs with hk
        · have hne := Polynomial.leadingCoeff_ne_zero.mp (hdeg k hk).2.ne_zero
          exact (degree_eq_natDegree hne).trans (congrArg Nat.cast (hdeg k hk).1)
        · exact degree_X_pow k }
  have hmem : q ∈ Submodule.span R (S '' Set.Iio i) := by
    rw [S.span_degreeLT fun j hj ↦ by simpa [S, hj] using (hdeg j hj).2, mem_degreeLT]; exact hq
  refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, map_add, ih₁, ih₂, add_zero])
    (fun c _ _ ih ↦ by rw [mul_smul_comm, map_smul, ih, smul_zero]) hmem
  rcases hr with ⟨j, hj, rfl⟩
  simp only [Set.mem_Iio] at hj; simpa [S, hj] using horth j hj

/-- Lower-degree orthogonality under `q ≠ 0` and `q.natDegree < i` when leading coefficients below
`i` are units. -/
theorem apply_mul_eq_zero_of_natDegree_lt {L : R[X] →ₗ[R] R} {P : ℕ → R[X]} {i : ℕ}
    (hdeg : ∀ j < i, (P j).natDegree = j ∧ IsUnit (P j).leadingCoeff)
    (horth : ∀ j < i, L (P i * P j) = 0) {q : R[X]} (hq0 : q ≠ 0) (hq : q.natDegree < i) :
    L (P i * q) = 0 :=
  apply_mul_eq_zero_of_degree_lt hdeg horth ((natDegree_lt_iff_degree_lt hq0).mp hq)

/-- If `p` is `L`-orthogonal to `X ^ j` for all `j < i`, then `L (p * q) = 0` for `q.degree < i`. -/
theorem apply_mul_eq_zero_of_forall_lt_X_pow {L : R[X] →ₗ[R] R} {p q : R[X]} {i : ℕ}
    (horth : ∀ j < i, L (X ^ j * p) = 0) (hq : q.degree < i) : L (p * q) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [as_sum_range_C_mul_X_pow' q ((natDegree_lt_iff_degree_lt hq0).mpr hq),
      Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [show p * (C (q.coeff j) * X ^ j) = q.coeff j • (X ^ j * p) by rw [smul_eq_C_mul]; ring,
      map_smul, horth j (Finset.mem_range.mp hj), smul_zero]

/-- Pairwise orthogonality from monomial orthogonality `∀ j < i, L (X ^ j * P i) = 0`. -/
theorem pairwise_apply_mul_eq_zero_of_forall_lt_X_pow {L : R[X] →ₗ[R] R} {P : ℕ → R[X]}
    (hdeg : ∀ i, (P i).natDegree ≤ i) (horth : ∀ i, ∀ j < i, L (X ^ j * P i) = 0)
    {i j : ℕ} (hij : i ≠ j) : L (P i * P j) = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [mul_comm]
    exact apply_mul_eq_zero_of_forall_lt_X_pow (horth j)
      (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ((hdeg i).trans_lt hlt)))
  · exact absurd rfl hij
  · exact apply_mul_eq_zero_of_forall_lt_X_pow (horth i)
      (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ((hdeg j).trans_lt hgt)))

end CommRing

section FieldOrthogonal
variable {K : Type*} [Field K]

/-- Over a field, any `IsOrthogonalFamily` satisfies `L (P i * q) = 0` whenever `q.degree < i`. -/
theorem IsOrthogonalFamily.apply_mul_eq_zero_of_degree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {i : ℕ} {q : K[X]} (hq : q.degree < i) : L (P i * q) = 0 :=
  PaperLib.Polynomial.apply_mul_eq_zero_of_degree_lt
    (fun j _ ↦ ⟨hP.natDegree_eq j, (hP.leadingCoeff_ne_zero j).isUnit⟩)
    (fun _ hj ↦ hP.apply_mul_eq_zero hj.ne') hq

/-- Over a field, any `IsOrthogonalFamily` satisfies `L (P i * q) = 0` for nonzero `q` of degree
strictly below `i`. -/
theorem IsOrthogonalFamily.apply_mul_eq_zero_of_natDegree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {i : ℕ} {q : K[X]} (hq0 : q ≠ 0) (hq : q.natDegree < i) :
    L (P i * q) = 0 :=
  hP.apply_mul_eq_zero_of_degree_lt ((natDegree_lt_iff_degree_lt hq0).mp hq)

theorem IsOrthogonalFamily.apply_X_pow_mul_eq_zero_of_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {j i : ℕ} (hji : j < i) : L (X ^ j * P i) = 0 := by
  rw [mul_comm]; exact hP.apply_mul_eq_zero_of_degree_lt (by simpa [degree_X_pow] using hji)

end FieldOrthogonal

/-! ### 3. Formal Power-Series and Laurent Residue Functionals & Padé Orthogonality -/

section ResidueFunctional
variable {R : Type*} [CommRing R]

/-- Evaluation of `p ∈ R[X]` at `u⁻¹ = single (-1) 1` inside `LaurentSeries R`. -/
@[expose] def evalAtInf : R[X] →ₐ[R] LaurentSeries R := aeval (HahnSeries.single (-1 : ℤ) (1 : R))

theorem evalAtInf_def : (evalAtInf (R := R)) = aeval (HahnSeries.single (-1 : ℤ) (1 : R)) := rfl

@[simp, grind =] theorem evalAtInf_X : evalAtInf (X : R[X]) = HahnSeries.single (-1 : ℤ) (1 : R) :=
  aeval_X _

@[simp, grind =] theorem evalAtInf_C (c : R) : evalAtInf (C c) = HahnSeries.C c := by
  rw [evalAtInf_def, aeval_C, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

@[simp, grind =] theorem evalAtInf_X_pow (n : ℕ) :
    evalAtInf (X ^ n : R[X]) = HahnSeries.single (-(n : ℤ)) (1 : R) := by
  rw [map_pow, evalAtInf_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]

@[simp, grind =] theorem evalAtInf_monomial (n : ℕ) (c : R) :
    evalAtInf (monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, evalAtInf_C, evalAtInf_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- The formal power-series moment functional on `R[X]` attached to `g ∈ R⟦X⟧`. -/
@[expose] def seriesFunctional (g : R⟦X⟧) : R[X] →ₗ[R] R := momentFunctional fun n ↦ g.coeff n

theorem seriesFunctional_def (g : R⟦X⟧) :
    seriesFunctional g = momentFunctional fun n ↦ g.coeff n := rfl

@[simp, grind =] theorem seriesFunctional_X_pow (g : R⟦X⟧) (n : ℕ) :
    seriesFunctional g (X ^ n) = g.coeff n := momentFunctional_X_pow _ n

@[simp, grind =] theorem seriesFunctional_C (g : R⟦X⟧) (c : R) :
    seriesFunctional g (C c) = c * g.coeff 0 := momentFunctional_C _ c

/-- The formal Laurent residue moment functional on `R[X]` attached to `Ω ∈ R⸨X⸩`, sending `X ^ n`
to `Ω.coeff n = [u^0] (Ω(u) u^{-n}) = Res_{u=0} Ω(u) u^{-n} du/u`. -/
@[expose] def residueFunctional (Ω : LaurentSeries R) : R[X] →ₗ[R] R :=
  momentFunctional fun n ↦ Ω.coeff (n : ℤ)

theorem residueFunctional_def (Ω : LaurentSeries R) :
    residueFunctional Ω = momentFunctional fun n ↦ Ω.coeff (n : ℤ) := rfl

@[simp, grind =] theorem residueFunctional_X_pow (Ω : LaurentSeries R) (n : ℕ) :
    residueFunctional Ω (X ^ n) = Ω.coeff (n : ℤ) := momentFunctional_X_pow _ n

@[simp, grind =] theorem residueFunctional_C (Ω : LaurentSeries R) (c : R) :
    residueFunctional Ω (C c) = c * Ω.coeff 0 := momentFunctional_C _ c

@[simp, grind =] theorem residueFunctional_ofPowerSeries (g : R⟦X⟧) :
    residueFunctional (g : LaurentSeries R) = seriesFunctional g := by
  rw [linearMap_ext_X_pow]; intro n; simp [HahnSeries.ofPowerSeries_apply_coeff]

/-- **Laurent Constant-Term Identity**: `residueFunctional Ω p = (Ω * evalAtInf p).coeff 0`. -/
theorem residueFunctional_eq_coeff_zero (Ω : LaurentSeries R) (p : R[X]) :
    residueFunctional Ω p = (Ω * evalAtInf p).coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, mul_add, HahnSeries.coeff_add]
  | monomial n c =>
    rw [residueFunctional_def, momentFunctional_monomial, evalAtInf_monomial]
    simpa [add_neg_cancel, mul_comm c] using
      (HahnSeries.coeff_mul_single_add (x := Ω) (r := c) (a := (n : ℤ)) (b := -(n : ℤ))).symm

/-- Constant-term representation for `seriesFunctional g p` via coercion of `g ∈ R⟦X⟧`. -/
theorem seriesFunctional_eq_coeff_zero (g : R⟦X⟧) (p : R[X]) :
    seriesFunctional g p = ((g : LaurentSeries R) * evalAtInf p).coeff 0 := by
  rw [← residueFunctional_ofPowerSeries, residueFunctional_eq_coeff_zero]

/-- Shifting by `X ^ j` shifts the Laurent coefficient index:
`residueFunctional Ω (X ^ j * p) = (Ω * evalAtInf p).coeff j`. -/
theorem residueFunctional_X_pow_mul_eq_coeff (Ω : LaurentSeries R) (j : ℕ) (p : R[X]) :
    residueFunctional Ω (X ^ j * p) = (Ω * evalAtInf p).coeff (j : ℤ) := by
  rw [residueFunctional_eq_coeff_zero, map_mul, evalAtInf_X_pow, ← mul_assoc, mul_comm Ω, mul_assoc]
  simpa [neg_add_cancel] using HahnSeries.coeff_single_mul_add (x := Ω * evalAtInf p)
    (r := (1 : R)) (a := (j : ℤ)) (b := -(j : ℤ))

/-- **Padé Orthogonality Criterion (coefficient form)**: if `[u^m] (Ω(u) p(u⁻¹)) = 0` for all
`0 ≤ m < k`, then `residueFunctional Ω (p * q) = 0` whenever `q.degree < k`. -/
theorem residueFunctional_mul_eq_zero_of_coeff_lt {Ω : LaurentSeries R} {p q : R[X]} {k : ℕ}
    (hp : ∀ m : ℕ, m < k → (Ω * evalAtInf p).coeff (m : ℤ) = 0) (hq : q.degree < k) :
    residueFunctional Ω (p * q) = 0 :=
  apply_mul_eq_zero_of_forall_lt_X_pow
    (fun j hj ↦ (residueFunctional_X_pow_mul_eq_coeff Ω j p).trans (hp j hj)) hq

/-- **Padé Orthogonality Criterion (order form)**: if `Ω * evalAtInf p` has formal order at least
`k` (or vanishes), then `residueFunctional Ω (p * q) = 0` whenever `q.degree < k`. -/
theorem residueFunctional_mul_eq_zero_of_le_order {Ω : LaurentSeries R} {p q : R[X]} {k : ℕ}
    (hord : (k : ℤ) ≤ (Ω * evalAtInf p).order ∨ Ω * evalAtInf p = 0) (hq : q.degree < k) :
    residueFunctional Ω (p * q) = 0 := by
  refine residueFunctional_mul_eq_zero_of_coeff_lt (fun m hm ↦ ?_) hq
  rcases hord with hle | h0
  · exact HahnSeries.coeff_eq_zero_of_lt_order ((Int.ofNat_lt.mpr hm).trans_le hle)
  · simp [h0]

/-- Leading-moment evaluation from the `k`-th Padé remainder coefficient. -/
theorem residueFunctional_mul_eq_coeff_mul_coeff {Ω : LaurentSeries R} {p q : R[X]} {k : ℕ}
    (hp : ∀ m : ℕ, m < k → (Ω * evalAtInf p).coeff (m : ℤ) = 0) (hq : q.natDegree ≤ k) :
    residueFunctional Ω (p * q) = q.coeff k * (Ω * evalAtInf p).coeff (k : ℤ) := by
  conv_lhs =>
    rw [as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq), Finset.range_add_one,
      Finset.sum_insert Finset.notMem_range_self]
  rw [mul_add, map_add, ← Fin.sum_univ_eq_sum_range,
    residueFunctional_mul_eq_zero_of_coeff_lt hp (degree_sum_fin_lt _), add_zero,
    show p * (C (q.coeff k) * X ^ k) = q.coeff k • (X ^ k * p) by rw [smul_eq_C_mul]; ring,
    map_smul, residueFunctional_X_pow_mul_eq_coeff, smul_eq_mul]

/-- Padé orthogonality criterion for an entire polynomial sequence `P : ℕ → R[X]`. -/
theorem isOrthogonalFamily_residueFunctional_of_coeff_lt {Ω : LaurentSeries R} {P : ℕ → R[X]}
    (hdeg : ∀ i, (P i).natDegree = i ∧ P i ≠ 0)
    (hpad : ∀ i, ∀ m < i, (Ω * evalAtInf (P i)).coeff (m : ℤ) = 0)
    (hnorm : ∀ i, (P i).leadingCoeff * (Ω * evalAtInf (P i)).coeff (i : ℤ) ≠ 0) :
    IsOrthogonalFamily (residueFunctional Ω) P := by
  refine ⟨hdeg, fun _ _ hij ↦ ?_, fun i ↦ ?_⟩
  · exact pairwise_apply_mul_eq_zero_of_forall_lt_X_pow (fun k ↦ (hdeg k).1.le)
      (fun k m hm ↦ (residueFunctional_X_pow_mul_eq_coeff Ω m (P k)).trans (hpad k m hm)) hij
  · have hlead : (P i).coeff i = (P i).leadingCoeff := by rw [← coeff_natDegree, (hdeg i).1]
    rw [sq, residueFunctional_mul_eq_coeff_mul_coeff (hpad i) (hdeg i).1.le, hlead]; exact hnorm i

end ResidueFunctional

/-! ### 4. Three-Term Recurrences and Formal Squared-Norm Ratios -/

section CommRingThreeTerm
variable {R : Type*} [CommRing R]

/-- Monic three-term recurrence sequence `p_0 = 1`, `p_1 = X - α_0`,
`p_{n+2} = (X - α_{n+1}) p_{n+1} - β_{n+1} p_n` over any commutative ring `R`. -/
@[expose] def monicThreeTerm (α β : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => X - C (α 0)
  | n + 2 => (X - C (α (n + 1))) * monicThreeTerm α β (n + 1) - C (β (n + 1)) * monicThreeTerm α β n

theorem monicThreeTerm_def (α β : ℕ → R) (n : ℕ) :
    monicThreeTerm α β n = match n with
      | 0 => 1 | 1 => X - C (α 0)
      | m + 2 =>
          (X - C (α (m + 1))) * monicThreeTerm α β (m + 1) - C (β (m + 1)) * monicThreeTerm α β m :=
  match n with | 0 => rfl | 1 => rfl | _ + 2 => rfl

@[simp, grind =] theorem monicThreeTerm_zero (α β : ℕ → R) : monicThreeTerm α β 0 = 1 := rfl

@[simp, grind =] theorem monicThreeTerm_one (α β : ℕ → R) : monicThreeTerm α β 1 = X - C (α 0) :=
  rfl

@[simp, grind =] theorem monicThreeTerm_add_two (α β : ℕ → R) (n : ℕ) :
    monicThreeTerm α β (n + 2) =
      (X - C (α (n + 1))) * monicThreeTerm α β (n + 1) - C (β (n + 1)) * monicThreeTerm α β n := rfl

private theorem monic_and_natDegree_monicThreeTerm [Nontrivial R] (α β : ℕ → R) (n : ℕ) :
    (monicThreeTerm α β n).Monic ∧ (monicThreeTerm α β n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | one => exact ⟨monic_X_sub_C (α 0), natDegree_X_sub_C (α 0)⟩
  | more m ih0 ih1 =>
    have hm1 := (monic_X_sub_C (α (m + 1))).mul ih1.1
    have hd1 : ((X - C (α (m + 1))) * monicThreeTerm α β (m + 1)).natDegree = m + 2 := by
      rw [(monic_X_sub_C (α (m + 1))).natDegree_mul ih1.1, natDegree_X_sub_C, ih1.2, add_comm]
    have hd0 : (C (β (m + 1)) * monicThreeTerm α β m).natDegree <
        ((X - C (α (m + 1))) * monicThreeTerm α β (m + 1)).natDegree := by
      rw [hd1]; exact (natDegree_C_mul_le (β (m + 1)) _).trans_lt (by omega)
    exact ⟨hm1.sub_of_left (degree_lt_degree hd0),
      (natDegree_sub_eq_left_of_natDegree_lt hd0).trans hd1⟩

/-- Every polynomial in `monicThreeTerm α β` is monic. -/
theorem monic_monicThreeTerm (α β : ℕ → R) (n : ℕ) : (monicThreeTerm α β n).Monic := by
  nontriviality R; exact (monic_and_natDegree_monicThreeTerm α β n).1

/-- Exact `natDegree` of `monicThreeTerm α β n` over a nontrivial commutative ring. -/
@[simp, grind =] theorem natDegree_monicThreeTerm [Nontrivial R] (α β : ℕ → R) (n : ℕ) :
    (monicThreeTerm α β n).natDegree = n := (monic_and_natDegree_monicThreeTerm α β n).2

/-- Multiplication by `X` on `monicThreeTerm`: `X * p_n = p_{n+1} + α_n p_n + β_n p_{n-1}` (with
`0` for `n = 0`). -/
theorem X_mul_monicThreeTerm (α β : ℕ → R) (n : ℕ) :
    X * monicThreeTerm α β n =
      monicThreeTerm α β (n + 1) + C (α n) * monicThreeTerm α β n +
        if n = 0 then 0 else C (β n) * monicThreeTerm α β (n - 1) := by
  cases n with
  | zero =>
    simp only [zero_add, monicThreeTerm_zero, monicThreeTerm_one, mul_one, ↓reduceIte, add_zero]
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, monicThreeTerm_add_two]
    ring

/-- Base-step multiplication relation `X * p_0 = p_1 + α_0 p_0` for `monicThreeTerm`. -/
theorem X_mul_monicThreeTerm_zero (α β : ℕ → R) :
    X * monicThreeTerm α β 0 = monicThreeTerm α β 1 + C (α 0) * monicThreeTerm α β 0 := by
  simp

/-- Inductive multiplication relation
`X * p_{n+1} = p_{n+2} + α_{n+1} p_{n+1} + β_{n+1} p_n` for `monicThreeTerm`. -/
theorem X_mul_monicThreeTerm_add_one (α β : ℕ → R) (n : ℕ) :
    X * monicThreeTerm α β (n + 1) =
      monicThreeTerm α β (n + 2) + C (α (n + 1)) * monicThreeTerm α β (n + 1) +
        C (β (n + 1)) * monicThreeTerm α β n := by
  simpa using X_mul_monicThreeTerm α β (n + 1)

end CommRingThreeTerm

section FieldThreeTerm
variable {K : Type*} [Field K]

/-- **Three-Term Recurrence Squared-Norm Ratio**: over a field `K`, suppose `(P i)` has exact
degree `i` with `P i ≠ 0`, `L (X ^ j * P i) = 0` for all `j < i`, `P 1 = (a_1 X + d_1) P 0`, and
`P (i + 1) = (a_{i+1} X + d_{i+1}) P i + b_{i+1} P (i - 1)` for `i ≥ 1` with `a_k ≠ 0` (`k ≥ 1`).
Then for every `i ≥ 1`, `L (P i ^ 2) = -b (i + 1) * a i / a (i + 1) * L (P (i - 1) ^ 2)`. -/
theorem apply_sq_eq_of_threeTerm {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {a d b : ℕ → K}
    (hdeg : ∀ i, (P i).natDegree = i ∧ P i ≠ 0) (horth : ∀ i, ∀ j < i, L (X ^ j * P i) = 0)
    (ha : ∀ i, 1 ≤ i → a i ≠ 0) (hP1 : P 1 = (C (a 1) * X + C (d 1)) * P 0)
    (hrec : ∀ i, 1 ≤ i →
      P (i + 1) = (C (a (i + 1)) * X + C (d (i + 1))) * P i + C (b (i + 1)) * P (i - 1))
    {i : ℕ} (hi : 1 ≤ i) : L (P i ^ 2) = -b (i + 1) * a i / a (i + 1) * L (P (i - 1) ^ 2) := by
  have horth_lt {m : ℕ} {q : K[X]} (hq : q.degree < m) : L (P m * q) = 0 :=
    apply_mul_eq_zero_of_forall_lt_X_pow (horth m) hq
  have hdeg_lt (m n : ℕ) (hmn : m < n) : (P m).degree < n :=
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ((hdeg m).1.trans_lt hmn))
  have hc_lt (c : K) (m n : ℕ) (hmn : m < n) : (C c * P m).degree < (n : WithBot ℕ) :=
    degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr ((natDegree_C_mul_le c (P m)).trans_lt ((hdeg m).1.trans_lt hmn)))
  have hstep : ∃ q : K[X], q.degree < i ∧ C (a i) * X * P (i - 1) = P i - q := by
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact ⟨C (d 1) * P 0, hc_lt (d 1) 0 1 Nat.zero_lt_one, by rw [Nat.sub_self, hP1]; ring⟩
    · refine ⟨C (d i) * P (i - 1) + C (b i) * P (i - 2),
        (degree_add_le _ _).trans_lt (max_lt (hc_lt _ _ _ (by omega)) (hc_lt _ _ _ (by omega))), ?_⟩
      have hprev := hrec (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega] at hprev
      linear_combination -hprev
  rcases hstep with ⟨q, hq, hXP⟩
  have hXP_pair : a i * L (P i * (X * P (i - 1))) = L (P i ^ 2) := by
    have hcalc := congrArg (fun r ↦ L (P i * r)) hXP
    rwa [show P i * (C (a i) * X * P (i - 1)) = a i • (P i * (X * P (i - 1))) by
      rw [smul_eq_C_mul]; ring, map_smul, smul_eq_mul, mul_sub, map_sub, horth_lt hq, sub_zero,
      ← sq] at hcalc
  have hzero : L (P (i + 1) * P (i - 1)) = 0 := horth_lt (hdeg_lt (i - 1) (i + 1) (by omega))
  rw [hrec i hi, show ((C (a (i + 1)) * X + C (d (i + 1))) * P i + C (b (i + 1)) * P (i - 1)) *
      P (i - 1) = a (i + 1) • (P i * (X * P (i - 1))) + d (i + 1) • (P i * P (i - 1)) +
        b (i + 1) • (P (i - 1) ^ 2) by simp only [smul_eq_C_mul]; ring,
    map_add, map_add, map_smul, map_smul, map_smul,
    horth_lt (hdeg_lt (i - 1) i (by omega)), smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at hzero
  rw [show -b (i + 1) * a i / a (i + 1) * L (P (i - 1) ^ 2) =
      (-b (i + 1) * a i * L (P (i - 1) ^ 2)) / a (i + 1) by ring,
    eq_div_iff (ha (i + 1) (by omega))]
  linear_combination -a (i + 1) * hXP_pair + a i * hzero

/-- Specialization of `apply_sq_eq_of_threeTerm` to `monicThreeTerm α β`. -/
theorem apply_sq_monicThreeTerm {L : K[X] →ₗ[K] K} {α β : ℕ → K}
    (horth : ∀ i, ∀ j < i, L (X ^ j * monicThreeTerm α β i) = 0) {i : ℕ} (hi : 1 ≤ i) :
    L (monicThreeTerm α β i ^ 2) = β i * L (monicThreeTerm α β (i - 1) ^ 2) := by
  have h := apply_sq_eq_of_threeTerm (L := L) (P := monicThreeTerm α β)
    (a := fun _ ↦ 1) (d := fun k ↦ -α (k - 1)) (b := fun k ↦ -β (k - 1))
    (fun k ↦ ⟨natDegree_monicThreeTerm α β k, (monic_monicThreeTerm α β k).ne_zero⟩)
    horth (fun _ _ ↦ one_ne_zero) (by simp [sub_eq_add_neg])
    (fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
      rw [show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega,
        Nat.add_sub_cancel, monicThreeTerm_add_two]
      simp [sub_eq_add_neg]) hi
  simpa [Nat.add_sub_cancel] using h

/-- Iterated closed-form product for the formal squared norms of `monicThreeTerm α β`. -/
theorem apply_sq_monicThreeTerm_eq_prod {L : K[X] →ₗ[K] K} {α β : ℕ → K}
    (horth : ∀ i, ∀ j < i, L (X ^ j * monicThreeTerm α β i) = 0) (n : ℕ) :
    L (monicThreeTerm α β n ^ 2) = L 1 * ∏ k ∈ Finset.range n, β (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [apply_sq_monicThreeTerm horth (Nat.succ_pos m), show m + 1 - 1 = m by omega, ih,
      Finset.prod_range_succ]; ring

end FieldThreeTerm

/-! ### 5. Non-Vacuity Witnesses: Degenerate vs. Quasi-Definite Moment Functionals -/

section Witnesses

/-- Negative witness over `ℚ`: the constant-one moment functional `μ_n = 1` is *not* quasi-definite
because its `2 × 2` Hankel matrix is all ones and has determinant `0`. -/
theorem not_isQuasiDefinite_const_one :
    ¬ IsQuasiDefinite (momentFunctional fun _ : ℕ ↦ (1 : ℚ)) := fun hQ ↦
  hQ.det_ne_zero 2 (by rw [Matrix.det_fin_two]; simp)

/-- Algebraic semicircle functional on `ℚ[X]` realized inside `LaurentSeries ℚ`: evaluating `p(X)`
at `(u + u⁻¹)/2`, multiplying by `-(u - u⁻¹)^2 / 2`, and extracting the constant term `coeff 0`. -/
@[expose] def chebyshevUFunctional : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := -(1 / 2 : ℚ) *
    (((HahnSeries.single 1 (1 : ℚ) - HahnSeries.single (-1) 1) ^ 2 *
      aeval ((1 / 2 : ℚ) • (HahnSeries.single 1 (1 : ℚ) + HahnSeries.single (-1) 1)) p)).coeff 0
  map_add' p q := by rw [map_add, mul_add, HahnSeries.coeff_add, mul_add]
  map_smul' c p := by
    rw [smul_eq_C_mul, map_mul, aeval_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, ← mul_assoc, mul_comm _ (HahnSeries.C c), mul_assoc,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      RingHom.id_apply]; ring

theorem chebyshevUFunctional_def (p : ℚ[X]) :
    chebyshevUFunctional p = -(1 / 2 : ℚ) * (((HahnSeries.single 1 (1 : ℚ) -
      HahnSeries.single (-1) 1) ^ 2 * aeval ((1 / 2 : ℚ) •
        (HahnSeries.single 1 (1 : ℚ) + HahnSeries.single (-1) 1)) p)).coeff 0 := rfl

private theorem single_mul_unit (a b : ℤ) :
    (HahnSeries.single a (1 : ℚ)) * HahnSeries.single b 1 = HahnSeries.single (a + b) 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private theorem add_single_mul_sub_single (m : ℤ) :
    (HahnSeries.single 1 (1 : ℚ) + HahnSeries.single (-1) 1) *
      (HahnSeries.single (m + 1) 1 - HahnSeries.single (-(m + 1)) 1) =
      HahnSeries.single (m + 2) 1 - HahnSeries.single (-(m + 2)) 1 +
        (HahnSeries.single m 1 - HahnSeries.single (-m) 1) := by
  rw [show (HahnSeries.single 1 (1 : ℚ) + HahnSeries.single (-1) 1) *
      (HahnSeries.single (m + 1) 1 - HahnSeries.single (-(m + 1)) 1) =
      HahnSeries.single 1 1 * HahnSeries.single (m + 1) 1 -
        HahnSeries.single 1 1 * HahnSeries.single (-(m + 1)) 1 +
        HahnSeries.single (-1) 1 * HahnSeries.single (m + 1) 1 -
        HahnSeries.single (-1) 1 * HahnSeries.single (-(m + 1)) 1 by ring,
    single_mul_unit, single_mul_unit, single_mul_unit, single_mul_unit,
    show (1 : ℤ) + (m + 1) = m + 2 by omega, show (1 : ℤ) + -(m + 1) = -m by omega,
    show (-1 : ℤ) + (m + 1) = m by omega, show (-1 : ℤ) + -(m + 1) = -(m + 2) by omega]; ring

private theorem mul_sub_single_aeval_chebyshev_U (n : ℕ) :
    (HahnSeries.single 1 (1 : ℚ) - HahnSeries.single (-1) 1) *
      aeval ((1 / 2 : ℚ) • (HahnSeries.single 1 (1 : ℚ) + HahnSeries.single (-1) 1))
        (Chebyshev.U ℚ n) =
      HahnSeries.single ((n : ℤ) + 1) 1 - HahnSeries.single (-((n : ℤ) + 1)) 1 := by
  let y : LaurentSeries ℚ := (1 / 2 : ℚ) • (HahnSeries.single 1 1 + HahnSeries.single (-1) 1)
  let s : LaurentSeries ℚ := HahnSeries.single 1 1 - HahnSeries.single (-1) 1
  change s * aeval y (Chebyshev.U ℚ n) = _
  have h2 : (2 : LaurentSeries ℚ) * y = HahnSeries.single 1 1 + HahnSeries.single (-1) 1 := by
    dsimp [y]; rw [two_mul, ← add_smul]; norm_num
  induction n using Nat.twoStepInduction with
  | zero => simp [s, Chebyshev.U_zero]
  | one =>
    simp only [Nat.cast_one, Chebyshev.U_one, map_mul, map_ofNat, aeval_X, h2]
    rw [mul_comm]; simpa [s] using add_single_mul_sub_single 0
  | more m ih0 ih1 =>
    push_cast; push_cast at ih1
    rw [Chebyshev.U_add_two, map_sub, map_mul, map_mul, map_ofNat, aeval_X, h2, mul_sub,
      show s * ((HahnSeries.single 1 1 + HahnSeries.single (-1) 1) *
        aeval y (Chebyshev.U ℚ ((m : ℤ) + 1))) =
        (HahnSeries.single 1 1 + HahnSeries.single (-1) 1) *
          (s * aeval y (Chebyshev.U ℚ ((m : ℤ) + 1))) by ring,
      ih1, ih0, add_single_mul_sub_single ((m : ℤ) + 1),
      show (m : ℤ) + 1 + 2 = (m : ℤ) + 2 + 1 by omega]; ring

/-- Orthonormality of `Chebyshev.U ℚ n` with respect to `chebyshevUFunctional`. -/
theorem chebyshevUFunctional_U_mul_U (m n : ℕ) :
    chebyshevUFunctional (Chebyshev.U ℚ m * Chebyshev.U ℚ n) = if m = n then 1 else 0 := by
  rw [chebyshevUFunctional_def, map_mul]
  let y : LaurentSeries ℚ := (1 / 2 : ℚ) • (HahnSeries.single 1 1 + HahnSeries.single (-1) 1)
  let s : LaurentSeries ℚ := HahnSeries.single 1 1 - HahnSeries.single (-1) 1
  change -(1 / 2 : ℚ) * (s ^ 2 * (aeval y (Chebyshev.U ℚ m) * aeval y (Chebyshev.U ℚ n))).coeff 0 =
    if m = n then 1 else 0
  rw [show s ^ 2 * (aeval y (Chebyshev.U ℚ m) * aeval y (Chebyshev.U ℚ n)) =
      (s * aeval y (Chebyshev.U ℚ m)) * (s * aeval y (Chebyshev.U ℚ n)) by ring,
    mul_sub_single_aeval_chebyshev_U m, mul_sub_single_aeval_chebyshev_U n,
    show (HahnSeries.single ((m : ℤ) + 1) (1 : ℚ) - HahnSeries.single (-((m : ℤ) + 1)) 1) *
      (HahnSeries.single ((n : ℤ) + 1) 1 - HahnSeries.single (-((n : ℤ) + 1)) 1) =
      HahnSeries.single ((m : ℤ) + 1) 1 * HahnSeries.single ((n : ℤ) + 1) 1 -
        HahnSeries.single ((m : ℤ) + 1) 1 * HahnSeries.single (-((n : ℤ) + 1)) 1 -
        HahnSeries.single (-((m : ℤ) + 1)) 1 * HahnSeries.single ((n : ℤ) + 1) 1 +
        HahnSeries.single (-((m : ℤ) + 1)) 1 * HahnSeries.single (-((n : ℤ) + 1)) 1 by ring,
    single_mul_unit, single_mul_unit, single_mul_unit, single_mul_unit]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single,
    ite_eq_right (by omega : (0 : ℤ) ≠ (m : ℤ) + 1 + ((n : ℤ) + 1)),
    ite_eq_right (by omega : (0 : ℤ) ≠ -((m : ℤ) + 1) + -((n : ℤ) + 1))]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left (by omega : (0 : ℤ) = (m : ℤ) + 1 + -((m : ℤ) + 1)),
      ite_eq_left (by omega : (0 : ℤ) = -((m : ℤ) + 1) + ((m : ℤ) + 1)), ite_eq_left rfl]; norm_num
  · rw [ite_eq_right (by omega : (0 : ℤ) ≠ (m : ℤ) + 1 + -((n : ℤ) + 1)),
      ite_eq_right (by omega : (0 : ℤ) ≠ -((m : ℤ) + 1) + ((n : ℤ) + 1)), ite_eq_right hmn]
    norm_num

/-- Positive witness: `Chebyshev.U ℚ` is an orthogonal family for `chebyshevUFunctional`. -/
theorem isOrthogonalFamily_chebyshevUFunctional :
    IsOrthogonalFamily chebyshevUFunctional (fun n : ℕ ↦ Chebyshev.U ℚ n) :=
  ⟨fun i ↦ ⟨Chebyshev.natDegree_U_natCast ℚ i, Chebyshev.U_ne_zero ℚ i (by omega)⟩,
    fun _ _ hij ↦ by rw [chebyshevUFunctional_U_mul_U, ite_eq_right hij],
    fun _ ↦ by rw [sq, chebyshevUFunctional_U_mul_U, ite_eq_left rfl]; exact one_ne_zero⟩

/-- Positive witness over `ℚ`: `chebyshevUFunctional` is quasi-definite. -/
theorem isQuasiDefinite_chebyshevUFunctional : IsQuasiDefinite chebyshevUFunctional :=
  isOrthogonalFamily_chebyshevUFunctional.isQuasiDefinite

end Witnesses

end PaperLib.Polynomial

end
