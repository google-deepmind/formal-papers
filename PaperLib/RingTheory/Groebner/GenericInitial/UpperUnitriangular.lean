module

public import PaperLib.RingTheory.Groebner.GenericInitial.Basic
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Coordinate.Bialgebra

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Upper Unitriangular Sufficiency for Generic Initial Ideals and `Fin 2` Witnesses

This module establishes lower-triangular invariance of initial ideals under ascending monomial
orders, the Zariski-open `U * L` matrix decomposition via trailing principal minors, upper
unitriangular sufficiency for generic initial ideals over arbitrary (finite or infinite) fields
(Bermejo–Gimenez), parametric generator-matrix pivot equivalence for Algorithm 1, and concrete
`Fin 2` witnesses over `ℚ` for the ascending graded lexicographic order `MonomialOrder.ascDegLex`.

## Main declarations

- Upper unitriangular matrices & `U * L` decomposition:
  `Matrix.upperUnitriangularMat`, `Matrix.trailingPrincipalMinorsProd`,
  `Matrix.ulDecomposition_of_trailingPrincipalMinorsProd`,
  `Matrix.exists_poly_ulDecomposition`.
- Lower-triangular invariance & upper unitriangular sufficiency (Bermejo–Gimenez):
  `MonomialOrder.IsAscending`, `MonomialOrder.HasDegreeWeight`,
  `MonomialOrder.initialIdeal_linearSubstMap_lowerTriangular`,
  `MonomialOrder.upperUnitriangularDegreeMatrix`, `MonomialOrder.GenShiftIdx`,
  `MonomialOrder.upperUnitriangularGenMatrix`,
  `MonomialOrder.greedyPivotCols_upperUnitriangularDegreeMatrix_eq`,
  `MonomialOrder.genericPivotExponents_upperUnitriangular_eq`,
  `MonomialOrder.span_genShift_linearSubst_eq_homogeneousPiece`,
  `MonomialOrder.greedyPivotCols_upperUnitriangularGenMatrix_eq`,
  `MonomialOrder.exists_poly_upperUnitriangular_initialIdeal_eq_genericInitialIdeal`.
- Ascending graded lexicographic order & `Fin 2` witnesses over `ℚ`:
  `MonomialOrder.ascDegLex`, `MonomialOrder.isAscending_ascDegLex`,
  `MonomialOrder.hasDegreeWeight_ascDegLex`, `MonomialOrder.not_isAscending_degLex_fin_two`,
  `MonomialOrder.genericInitialIdeal_witness_X0_mul_X1`,
  `MonomialOrder.initialIdeal_upperUnitriangular_witness_iff`.
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder Matrix

/-! ### 1. Ascending monomial orders, degree weights, and `U * L` matrix decomposition -/

namespace MonomialOrder

/-- A monomial order `m` on `Fin n` is ascending if `X_i ≺[m] X_j` whenever `i < j`. -/
def IsAscending {n : ℕ} (m : MonomialOrder (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → m.toSyn (Finsupp.single i 1) < m.toSyn (Finsupp.single j 1)

/-- Definitional unfolding of `MonomialOrder.IsAscending`. -/
theorem isAscending_def {n : ℕ} (m : MonomialOrder (Fin n)) :
    m.IsAscending ↔
      ∀ i j : Fin n, i < j → m.toSyn (Finsupp.single i 1) < m.toSyn (Finsupp.single j 1) :=
  Iff.rfl

/-- A monomial order `m` on `Fin n` has degree weights if on each fixed total degree `q`, there is
a weight vector `w : Fin n → ℕ` strictly compatible with `m`. -/
def HasDegreeWeight {n : ℕ} (m : MonomialOrder (Fin n)) : Prop :=
  ∀ q : ℕ, ∃ w : Fin n → ℕ, ∀ α β : Fin n →₀ ℕ, α.degree = q → β.degree = q →
    m.toSyn α < m.toSyn β → ∑ k, w k * α k < ∑ k, w k * β k

/-- Definitional unfolding of `MonomialOrder.HasDegreeWeight`. -/
theorem hasDegreeWeight_def {n : ℕ} (m : MonomialOrder (Fin n)) :
    m.HasDegreeWeight ↔
      ∀ q : ℕ, ∃ w : Fin n → ℕ, ∀ α β : Fin n →₀ ℕ, α.degree = q → β.degree = q →
        m.toSyn α < m.toSyn β → ∑ k, w k * α k < ∑ k, w k * β k := Iff.rfl

end MonomialOrder

namespace Matrix

section UpperUnitriangular
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Upper unitriangular `n × n` matrix parameterized by
`a : TauCeti.UpperUnitriangular.Index (Fin n) → R`, with `1` on the diagonal, `0` strictly below
the diagonal, and `a ⟨(i, j), hij⟩` for `i < j`. Kept computable (upstream
`TauCeti.unitDiagonalMatrixOfEntries` is noncomputable). -/
def upperUnitriangularMat (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hij : i < j then a ⟨(i, j), hij⟩ else if i = j then 1 else 0

/-- Definitional unfolding of `Matrix.upperUnitriangularMat`. -/
theorem upperUnitriangularMat_def (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) :
    upperUnitriangularMat a =
      Matrix.of fun i j ↦
        if hij : i < j then a ⟨(i, j), hij⟩ else if i = j then 1 else 0 := rfl

@[simp, grind =] theorem upperUnitriangularMat_apply
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) (i j : Fin n) :
    upperUnitriangularMat a i j =
      if hij : i < j then a ⟨(i, j), hij⟩ else if i = j then 1 else 0 := rfl

@[grind =] theorem upperUnitriangularMat_apply_diag
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) (i : Fin n) :
    upperUnitriangularMat a i i = 1 := by simp

theorem upperUnitriangularMat_apply_of_lt (a : TauCeti.UpperUnitriangular.Index (Fin n) → R)
    {i j : Fin n} (hij : i < j) :
    upperUnitriangularMat a i j = a ⟨(i, j), hij⟩ := by simp [hij]

theorem upperUnitriangularMat_apply_of_gt (a : TauCeti.UpperUnitriangular.Index (Fin n) → R)
    {i j : Fin n} (hji : j < i) :
    upperUnitriangularMat a i j = 0 := by
  simp [not_lt_of_gt hji, ne_of_gt hji]

/-- `upperUnitriangularMat a` is upper triangular. -/
theorem isUpperTriangular_upperUnitriangularMat
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) :
    (upperUnitriangularMat a).IsUpperTriangular :=
  fun _ _ hji ↦ upperUnitriangularMat_apply_of_gt a hji

/-- `upperUnitriangularMat a` is upper unitriangular. -/
theorem isUpperUnitriangular_upperUnitriangularMat
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) :
    (upperUnitriangularMat a).IsUpperUnitriangular :=
  (isUpperUnitriangular_def _).mpr
    ⟨isUpperTriangular_upperUnitriangularMat a, upperUnitriangularMat_apply_diag a⟩

end UpperUnitriangular

@[grind =] theorem map_aeval_upperUnitriangular_genericMatrix {n : ℕ} {R A : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → A) :
    (TauCeti.UpperUnitriangular.genericMatrix R (Fin n)).map (aeval a) =
      upperUnitriangularMat a := by
  have h := TauCeti.UpperUnitriangular.map_aeval_genericMatrix R (Fin n)
    (upperUnitriangularMat a) (isUpperUnitriangular_upperUnitriangularMat a)
  have ha : (fun ij : TauCeti.UpperUnitriangular.Index (Fin n) ↦
      upperUnitriangularMat a ij.val.1 ij.val.2) = a := by
    funext ij; exact upperUnitriangularMat_apply_of_lt a ij.property
  rwa [ha] at h

section UpperUnitriangularRing
variable {n : ℕ} {R : Type*} [CommRing R]

@[simp, grind =] theorem det_upperUnitriangularMat
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → R) :
    (upperUnitriangularMat a).det = 1 :=
  (isUpperUnitriangular_upperUnitriangularMat a).det_eq_one

/-- `upperUnitriangularMat 0` is the identity matrix. -/
@[simp, grind =] theorem upperUnitriangularMat_zero :
    upperUnitriangularMat (0 : TauCeti.UpperUnitriangular.Index (Fin n) → R) = 1 := by
  ext i j; simp only [upperUnitriangularMat_apply, Pi.zero_apply, Matrix.one_apply]
  split_ifs with hij heq
  · exfalso; exact (ne_of_lt hij) heq
  · rfl
  · rfl
  · rfl

end UpperUnitriangularRing

section ULDecomposition

private def finZeroAddEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr i => i.succ
  invFun j := Fin.cases (Sum.inl 0) Sum.inr j
  left_inv x := by
    rcases x with i | i
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rfl
    · simp
  right_inv j := by refine Fin.cases ?_ ?_ j <;> simp

/-- Product of all trailing principal minors of the generic `n × n` matrix in
`MvPolynomial (Fin n × Fin n) R`. -/
noncomputable def trailingPrincipalMinorsProd (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n × Fin n) R :=
  match n with
  | 0 => 1
  | m + 1 =>
    (MonomialOrder.genericMatrix (m + 1) R).det *
      aeval (fun p : Fin m × Fin m ↦ (X (p.1.succ, p.2.succ) :
        MvPolynomial (Fin (m + 1) × Fin (m + 1)) R)) (trailingPrincipalMinorsProd m R)

/-- Definitional unfolding of `Matrix.trailingPrincipalMinorsProd` at `0`. -/
@[simp, grind =] theorem trailingPrincipalMinorsProd_zero (R : Type*) [CommRing R] :
    trailingPrincipalMinorsProd 0 R = 1 := rfl

private theorem aeval_one_trailingPrincipalMinorsProd (n : ℕ) (R : Type*) [CommRing R] :
    aeval (Function.uncurry (1 : Matrix (Fin n) (Fin n) R))
      (trailingPrincipalMinorsProd n R) = 1 := by
  induction n with
  | zero => simp [trailingPrincipalMinorsProd]
  | succ m ih =>
    simp only [trailingPrincipalMinorsProd, map_mul]
    have hd1 : aeval (Function.uncurry (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R))
        (MonomialOrder.genericMatrix (m + 1) R).det = 1 := by
      change (aeval (Function.uncurry (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R))).toRingHom
        (MonomialOrder.genericMatrix (m + 1) R).det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have hm1 : (MonomialOrder.genericMatrix (m + 1) R).map
          (aeval (Function.uncurry (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R))).toRingHom = 1 := by
        ext i j; simp [Function.uncurry]
      rw [hm1, Matrix.det_one]
    have hcomp : aeval (Function.uncurry (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R))
        (aeval (fun p : Fin m × Fin m ↦ (X (p.1.succ, p.2.succ) :
            MvPolynomial (Fin (m + 1) × Fin (m + 1)) R))
          (trailingPrincipalMinorsProd m R)) =
        aeval (Function.uncurry (1 : Matrix (Fin m) (Fin m) R))
          (trailingPrincipalMinorsProd m R) := by
      rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩; simp [Function.uncurry, Matrix.one_apply]
    rw [hd1, hcomp, ih, mul_one]

/-- If all trailing principal minors of `A : Matrix (Fin n) (Fin n) L` are nonzero over a field `L`
(with `Algebra K L`), then `A` factors as `upperUnitriangularMat a * L_mat` with `L_mat` invertible
and lower triangular. -/
theorem ulDecomposition_of_trailingPrincipalMinorsProd {K L : Type*} [CommRing K] [Field L]
    [Algebra K L] {n : ℕ} {A : Matrix (Fin n) (Fin n) L}
    (hA : aeval (Function.uncurry A) (trailingPrincipalMinorsProd n K) ≠ 0) :
    ∃ (a : TauCeti.UpperUnitriangular.Index (Fin n) → L) (L_mat : Matrix (Fin n) (Fin n) L),
      L_mat.IsLowerTriangular ∧ IsUnit L_mat.det ∧ A = upperUnitriangularMat a * L_mat := by
  induction n with
  | zero =>
    exact ⟨fun x ↦ Fin.elim0 x.val.1, 1, fun i ↦ Fin.elim0 i, by simp,
      Matrix.ext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    simp only [trailingPrincipalMinorsProd, map_mul] at hA
    have hdetA : A.det ≠ 0 := by
      have heq : aeval (Function.uncurry A) (MonomialOrder.genericMatrix (m + 1) K).det =
          A.det := by
        change (aeval (Function.uncurry A)).toRingHom
          (MonomialOrder.genericMatrix (m + 1) K).det = A.det
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
        congr 1; ext i j; simp [Function.uncurry]
      exact heq ▸ left_ne_zero_of_mul hA
    have hPm_A : aeval (Function.uncurry (A.submatrix Fin.succ Fin.succ))
        (trailingPrincipalMinorsProd m K) ≠ 0 := by
      have hcomp : aeval (Function.uncurry A)
          (aeval (fun p : Fin m × Fin m ↦ (X (p.1.succ, p.2.succ) :
              MvPolynomial (Fin (m + 1) × Fin (m + 1)) K))
            (trailingPrincipalMinorsProd m K)) =
          aeval (Function.uncurry (A.submatrix Fin.succ Fin.succ))
            (trailingPrincipalMinorsProd m K) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro ⟨i, j⟩
        simp [Function.uncurry]
      exact hcomp ▸ right_ne_zero_of_mul hA
    obtain ⟨a_m, L_m, hLm_low, hLm_unit, hD_eq⟩ := ih hPm_A
    let e := finZeroAddEquiv m
    let M_blk : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) L := A.submatrix e e
    let A11 := M_blk.toBlocks₁₁
    let B12 := M_blk.toBlocks₁₂
    let C21 := M_blk.toBlocks₂₁
    let D22 := M_blk.toBlocks₂₂
    have hD22_eq : D22 = upperUnitriangularMat a_m * L_m := by
      rw [← hD_eq]; ext i j; rfl
    have hdetD : D22.det ≠ 0 := by
      rw [hD22_eq, Matrix.det_mul, det_upperUnitriangularMat, one_mul]
      exact hLm_unit.ne_zero
    let _ : Invertible D22.det := invertibleOfNonzero hdetD
    let _ : Invertible D22 := Matrix.invertibleOfDetInvertible D22
    have hschur : M_blk =
        fromBlocks 1 (B12 * ⅟D22) 0 1 * fromBlocks (A11 - B12 * ⅟D22 * C21) 0 0 D22 *
          fromBlocks 1 0 (⅟D22 * C21) 1 := by
      rw [← fromBlocks_toBlocks M_blk]
      exact fromBlocks_eq_of_invertible₂₂ A11 B12 C21 D22
    let U_m := upperUnitriangularMat a_m
    let iD : Matrix (Fin m) (Fin m) L := ⅟D22
    let S11 : Matrix (Fin 1) (Fin 1) L := A11 - B12 * iD * C21
    let U_blk : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) L :=
      fromBlocks 1 (B12 * iD * U_m) 0 U_m
    let L_blk : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) L :=
      fromBlocks S11 0 (L_m * (iD * C21)) L_m
    have hM_prod : M_blk = U_blk * L_blk := by
      have hmid : fromBlocks S11 0 0 D22 * fromBlocks 1 0 (iD * C21) 1 =
          fromBlocks 1 0 0 U_m * L_blk := by
        simp only [L_blk, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.mul_one, Matrix.one_mul]
        rw [hD22_eq, Matrix.mul_assoc U_m L_m]
      change M_blk = fromBlocks 1 (B12 * iD) 0 1 * fromBlocks S11 0 0 D22 *
        fromBlocks 1 0 (iD * C21) 1 at hschur
      rw [hschur, Matrix.mul_assoc, hmid, ← Matrix.mul_assoc]
      congr 1
      simp only [U_blk, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, Matrix.one_mul]
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) L := U_blk.submatrix e.symm e.symm
    let L_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) L := L_blk.submatrix e.symm e.symm
    have hA_UL : A = U * L_mat := by
      have h1 : A = M_blk.submatrix e.symm e.symm := by
        ext i j; simp [M_blk, Matrix.submatrix_apply]
      rw [h1, hM_prod, ← Matrix.submatrix_mul_equiv U_blk L_blk _ e.symm]
    have he_zero : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr rfl
    have he_succ : ∀ k : Fin m, e.symm k.succ = Sum.inr k := fun k ↦ e.symm_apply_eq.mpr rfl
    have hU_diag : ∀ i : Fin (m + 1), U i i = 1 := fun i ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [U, U_blk, he_zero]
      · simp [U, U_blk, U_m, he_succ k]
    have hU_upper : U.IsUpperTriangular := fun i j hji ↦ by
      change j < i at hji
      refine Fin.cases (fun h0 ↦ False.elim (Fin.not_lt_zero j h0)) (fun i' hji ↦ ?_) i hji
      refine Fin.cases (fun _ ↦ ?_) (fun j' hji' ↦ ?_) j hji
      · simp [U, U_blk, he_succ i', he_zero]
      · have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hji'
        simp only [U, U_blk, Matrix.submatrix_apply, he_succ, fromBlocks_apply₂₂]
        exact upperUnitriangularMat_apply_of_gt a_m hij'
    let a : TauCeti.UpperUnitriangular.Index (Fin (m + 1)) → L := fun p ↦ U p.val.1 p.val.2
    have hU_eq : U = upperUnitriangularMat a := by
      ext i j; simp only [upperUnitriangularMat_apply, a]
      split_ifs with hij heq
      · rfl
      · subst heq; exact hU_diag i
      · exact hU_upper (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq))
    have hL_low : L_mat.IsLowerTriangular := fun i j hij ↦ by
      change i < j at hij
      refine Fin.cases (fun h0 ↦ False.elim (Fin.not_lt_zero i h0)) (fun j' hij ↦ ?_) j hij
      refine Fin.cases (fun _ ↦ ?_) (fun i' hij' ↦ ?_) i hij
      · simp [L_mat, L_blk, he_zero, he_succ j']
      · have hij'' : i' < j' := Fin.succ_lt_succ_iff.mp hij'
        simp only [L_mat, L_blk, Matrix.submatrix_apply, he_succ, fromBlocks_apply₂₂]
        exact hLm_low hij''
    have hL_det : IsUnit L_mat.det := by
      have hdet_prod : A.det = U.det * L_mat.det := by rw [hA_UL, Matrix.det_mul]
      rw [hU_eq, det_upperUnitriangularMat, one_mul] at hdet_prod
      exact hdet_prod ▸ IsUnit.mk0 _ hdetA
    exact ⟨a, L_mat, hL_low, hL_det, hU_eq ▸ hA_UL⟩

/-- **Zariski-open `U * L` decomposition.** Over any field `K`, there exists a nonzero polynomial
`P ∈ MvPolynomial (Fin n × Fin n) K` (given by `trailingPrincipalMinorsProd n K`) such that every
`A : Matrix (Fin n) (Fin n) K` with `aeval (Function.uncurry A) P ≠ 0` factors as
`A = upperUnitriangularMat a * L` with `L` invertible and lower triangular (`L.IsLowerTriangular`).
-/
theorem exists_poly_ulDecomposition {K : Type*} [Field K] (n : ℕ) :
    ∃ P : MvPolynomial (Fin n × Fin n) K, P ≠ 0 ∧
      ∀ A : Matrix (Fin n) (Fin n) K, aeval (Function.uncurry A) P ≠ 0 →
        ∃ (a : TauCeti.UpperUnitriangular.Index (Fin n) → K) (L : Matrix (Fin n) (Fin n) K),
          L.IsLowerTriangular ∧ IsUnit L.det ∧ A = upperUnitriangularMat a * L :=
  ⟨trailingPrincipalMinorsProd n K, fun h0 ↦
      one_ne_zero ((aeval_one_trailingPrincipalMinorsProd n K).symm.trans (by rw [h0, map_zero])),
    fun _ hPA ↦ ulDecomposition_of_trailingPrincipalMinorsProd hPA⟩

end ULDecomposition

end Matrix

/-! ### 2. Lower-triangular invariance of initial ideals -/

namespace MonomialOrder

section LowerTriangularInvariance
variable {n : ℕ} {K : Type*} [Field K]

private theorem degree_linearSubst_lowerTriangular_X {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) {L : Matrix (Fin n) (Fin n) K}
    (hL_low : L.IsLowerTriangular) (hL_det : IsUnit L.det) (i : Fin n) :
    linearSubst L (X i) ≠ 0 ∧ m.degree (linearSubst L (X i)) = Finsupp.single i 1 := by
  have hdiag_ne : L i i ≠ 0 := fun h0 ↦ by
    have hdet0 : L.det = 0 := by
      rw [Matrix.det_of_isLowerTriangular L hL_low]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    exact hL_det.ne_zero hdet0
  have hsum : linearSubst L (X i) =
      monomial (Finsupp.single i 1) (L i i) +
        ∑ j ∈ Finset.univ.filter (· < i), monomial (Finsupp.single j 1) (L i j) := by
    rw [linearSubst_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [X, C_mul_monomial, mul_one]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (· < i)]
    have hzero : ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ ¬ j < i),
        monomial (Finsupp.single j 1) (L i j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨hjne, hnotlt⟩ := Finset.mem_filter.mp hj
        have hij : i < j := lt_of_le_of_ne (not_lt.mp hnotlt) (Finset.mem_erase.mp hjne).1.symm
        rw [hL_low hij, monomial_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩
  have hcoeff_i : (linearSubst L (X i)).coeff (Finsupp.single i 1) = L i i := by
    have hadd_c : ∀ p q : MvPolynomial (Fin n) K,
        (p + q).coeff (Finsupp.single i 1) =
          p.coeff (Finsupp.single i 1) + q.coeff (Finsupp.single i 1) :=
      fun p q ↦ map_add (MvPolynomial.coeffAddMonoidHom (Finsupp.single i 1)) p q
    rw [hsum, hadd_c, coeff_monomial, ite_eq_left rfl, coeff_sum]
    have h0 : ∑ j ∈ Finset.univ.filter (· < i),
        (monomial (Finsupp.single j 1) (L i j)).coeff (Finsupp.single i 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hji : j < i := (Finset.mem_filter.mp hj).2
        rw [coeff_monomial, ite_eq_right fun heq ↦ ne_of_gt hji
          (Finsupp.single_left_injective one_ne_zero heq)]
    rw [h0, add_zero]
  have hne0 : linearSubst L (X i) ≠ 0 := fun h0 ↦ hdiag_ne (by rw [← hcoeff_i, h0]; simp)
  refine ⟨hne0, m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr fun δ hδ ↦ ?_)
    (m.le_degree (mem_support_iff.mpr (hcoeff_i ▸ hdiag_ne))))⟩
  rw [hsum] at hδ
  rcases Finset.mem_union.mp (support_add hδ) with hδ1 | hδ2
  · rw [Finset.mem_singleton.mp (support_monomial_subset hδ1)]
  · obtain ⟨j, hj, hδj⟩ := Finset.mem_biUnion.mp (support_sum hδ2)
    rw [Finset.mem_singleton.mp (support_monomial_subset hδj)]
    exact le_of_lt (hm_asc j i (Finset.mem_filter.mp hj).2)

private theorem degree_linearSubst_lowerTriangular_monomial {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) {L : Matrix (Fin n) (Fin n) K}
    (hL_low : L.IsLowerTriangular) (hL_det : IsUnit L.det) (α : Fin n →₀ ℕ) :
    linearSubst L (monomial α 1) ≠ 0 ∧ m.degree (linearSubst L (monomial α 1)) = α := by
  classical
  have hprod_eq : linearSubst L (monomial α 1) =
      ∏ i ∈ α.support, (linearSubst L (X i)) ^ (α i) := by
    rw [monomial_eq, map_mul, show linearSubst L (C 1) = 1 by simp [linearSubst_eq_aeval],
      one_mul, Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
  have hterm : ∀ i : Fin n, (linearSubst L (X i)) ^ (α i) ≠ 0 ∧
      m.degree ((linearSubst L (X i)) ^ (α i)) = α i • Finsupp.single i 1 := fun i ↦ by
    obtain ⟨hne, hdeg⟩ := degree_linearSubst_lowerTriangular_X hm_asc hL_low hL_det i
    exact ⟨pow_ne_zero _ hne, by rw [m.degree_pow, hdeg]⟩
  have hprod_deg : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (linearSubst L (X i)) ^ (α i)) ≠ 0 ∧
        m.degree (∏ i ∈ s, (linearSubst L (X i)) ^ (α i)) =
          ∑ i ∈ s, α i • Finsupp.single i 1 := by
    intro s; induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      exact ⟨mul_ne_zero (hterm a).1 ih.1,
        by rw [m.degree_mul (hterm a).1 ih.1, (hterm a).2, ih.2]⟩
  obtain ⟨hne, hdeg⟩ := hprod_deg α.support
  rw [← hprod_eq] at hne hdeg
  refine ⟨hne, hdeg.trans ?_⟩
  ext k
  have hsum_k : (∑ i ∈ α.support, α i • Finsupp.single i 1) k =
      ∑ i ∈ α.support, (α i • Finsupp.single i 1) k :=
    map_sum (FunLike.evalLinearMap ℕ (Fin n →₀ ℕ) k) _ _
  rw [hsum_k]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite,
    mul_one, mul_zero]
  by_cases hk : k ∈ α.support
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right (Ne.symm hjk))
      (fun h ↦ False.elim (h hk)), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hkj : k = j ↦ hk (hkj.symm ▸ hj),
      Finsupp.notMem_support_iff.mp hk]

private theorem degree_linearSubst_lowerTriangular {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) {L : Matrix (Fin n) (Fin n) K}
    (hL_low : L.IsLowerTriangular) (hL_det : IsUnit L.det)
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    linearSubst L f ≠ 0 ∧ m.degree (linearSubst L f) = m.degree f := by
  classical
  have hne : linearSubst L f ≠ 0 := fun h0 ↦
    hf ((linearSubstEquiv L hL_det).injective (by simpa using h0))
  refine ⟨hne, ?_⟩
  let α := m.degree f
  have hα_supp : α ∈ f.support := m.degree_mem_support hf
  have hdecomp : f = C (f.coeff α) * monomial α 1 +
      ∑ β ∈ f.support.erase α, C (f.coeff β) * monomial β 1 := by
    conv_lhs => rw [f.as_sum]
    rw [← Finset.add_sum_erase _ _ hα_supp]
    simp_rw [C_mul_monomial, mul_one]
  have hLf : linearSubst L f =
      C (f.coeff α) * linearSubst L (monomial α 1) +
        ∑ β ∈ f.support.erase α, C (f.coeff β) * linearSubst L (monomial β 1) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_mul, show linearSubst L (C (f.coeff α)) = C (f.coeff α) by
      simp [linearSubst_eq_aeval], map_sum]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, show linearSubst L (C (f.coeff β)) = C (f.coeff β) by
      simp [linearSubst_eq_aeval]]
  have hcα : (C (f.coeff α) : MvPolynomial (Fin n) K) ≠ 0 := by
    simp [mem_support_iff.mp hα_supp]
  obtain ⟨hmα_ne, hmα_deg⟩ := degree_linearSubst_lowerTriangular_monomial hm_asc hL_low hL_det α
  have hdegC : ∀ c : K, m.degree (C c : MvPolynomial (Fin n) K) = 0 := fun c ↦ by
    change m.degree (monomial 0 c) = 0
    rw [m.degree_monomial]
    split_ifs <;> rfl
  have hmain_deg : m.degree (C (f.coeff α) * linearSubst L (monomial α 1)) = α := by
    rw [m.degree_mul hcα hmα_ne, hdegC, zero_add, hmα_deg]
  let rest := ∑ β ∈ f.support.erase α, C (f.coeff β) * linearSubst L (monomial β 1)
  rcases eq_or_ne rest 0 with hrest0 | hrest_ne
  · rw [hLf, show ∑ β ∈ f.support.erase α, C (f.coeff β) * linearSubst L (monomial β 1) = 0 from
      hrest0, add_zero, hmain_deg]
  · have hrest_lt : m.degree rest ≺[m] α := by
      have hsup_le := m.degree_sum_le (s := f.support.erase α)
        (f := fun β ↦ C (f.coeff β) * linearSubst L (monomial β 1))
      have hne_s : (f.support.erase α).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hrest_ne (by simp [rest, hempty])
      obtain ⟨β₀, hβ₀, hmax⟩ := Finset.exists_max_image (f.support.erase α)
        (fun β ↦ m.toSyn (m.degree (C (f.coeff β) * linearSubst L (monomial β 1)))) hne_s
      have hle_β₀ : m.toSyn (m.degree rest) ≤
          m.toSyn (m.degree (C (f.coeff β₀) * linearSubst L (monomial β₀ 1))) :=
        hsup_le.trans (Finset.sup_le fun β hβ ↦ hmax β hβ)
      obtain ⟨hβ₀_ne, hβ₀_supp⟩ := Finset.mem_erase.mp hβ₀
      have hcβ₀ : (C (f.coeff β₀) : MvPolynomial (Fin n) K) ≠ 0 := by
        simp [mem_support_iff.mp hβ₀_supp]
      obtain ⟨hmβ₀_ne, hmβ₀_deg⟩ :=
        degree_linearSubst_lowerTriangular_monomial hm_asc hL_low hL_det β₀
      have hdeg_β₀ : m.degree (C (f.coeff β₀) * linearSubst L (monomial β₀ 1)) = β₀ := by
        rw [m.degree_mul hcβ₀ hmβ₀_ne, hdegC, zero_add, hmβ₀_deg]
      rw [hdeg_β₀] at hle_β₀
      exact lt_of_le_of_lt hle_β₀ (lt_of_le_of_ne (m.le_degree hβ₀_supp)
        fun heq ↦ hβ₀_ne (m.toSyn.injective heq))
    rw [hLf, m.degree_add_of_lt (hmain_deg.symm ▸ hrest_lt), hmain_deg]

/-- **Lower-triangular invariance of initial ideals.** For an ascending monomial order `m` on
`Fin n` and any invertible lower-triangular matrix `L` over a field `K`,
`m.initialIdeal (I.linearSubstMap L) = m.initialIdeal I` for every ideal `I`. -/
theorem initialIdeal_linearSubstMap_lowerTriangular {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) (I : Ideal (MvPolynomial (Fin n) K))
    {L : Matrix (Fin n) (Fin n) K} (hL_low : L.IsLowerTriangular) (hL_det : IsUnit L.det) :
    m.initialIdeal (I.linearSubstMap L) = m.initialIdeal I := by
  have hinv_low : L⁻¹.IsLowerTriangular := by
    let _ : Invertible L.det := invertibleOfNonzero hL_det.ne_zero
    let _ : Invertible L := Matrix.invertibleOfDetInvertible L
    exact Matrix.blockTriangular_inv_of_blockTriangular hL_low
  have hinv_det : IsUnit L⁻¹.det := by
    have h1 : (L * L⁻¹).det = 1 := by rw [Matrix.mul_nonsing_inv L hL_det, Matrix.det_one]
    rw [Matrix.det_mul] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hsub : ∀ (J : Ideal (MvPolynomial (Fin n) K)) (M : Matrix (Fin n) (Fin n) K),
      M.IsLowerTriangular → IsUnit M.det → m.initialIdeal J ≤ m.initialIdeal (J.linearSubstMap M) :=
    fun J M hM_low hM_det ↦ by
      rw [initialIdeal_eq_span_monomial, Ideal.span_le]
      rintro _ ⟨α, ⟨f, ⟨hfJ, hf0⟩, rfl⟩, rfl⟩
      have hf0' : f ≠ 0 := by simpa using hf0
      obtain ⟨hMf0, hMf_deg⟩ := degree_linearSubst_lowerTriangular hm_asc hM_low hM_det hf0'
      change monomial (m.degree f) 1 ∈ m.initialIdeal (J.linearSubstMap M)
      rw [← hMf_deg]
      exact monomial_degree_mem_initialIdeal (Ideal.mem_map_of_mem _ hfJ) hMf0
  refine le_antisymm ?_ (hsub I L hL_low hL_det)
  have h2 := hsub (I.linearSubstMap L) L⁻¹ hinv_low hinv_det
  rwa [← Ideal.linearSubstMap_mul, Matrix.mul_nonsing_inv L hL_det, Ideal.linearSubstMap_one] at h2

end LowerTriangularInvariance

/-! ### 3. Upper unitriangular sufficiency and parametric generator matrices -/

section UpperUnitriangularSufficiency
variable {n : ℕ} {K : Type*} [Field K]

/-- Parametric degree-`q` coefficient matrix for `I` under
`TauCeti.UpperUnitriangular.genericMatrix K (Fin n)` over
`MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K`. -/
noncomputable def upperUnitriangularDegreeMatrix (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    Matrix (Fin (Module.finrank K (I.homogeneousPiece q)))
      (degreeMonomials n q) (MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K) :=
  let b := Module.finBasis K (I.homogeneousPiece q)
  Matrix.of fun k α ↦
    (linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
      (MvPolynomial.map C (b k : MvPolynomial (Fin n) K))).coeff α.val

/-- Definitional unfolding of `MonomialOrder.upperUnitriangularDegreeMatrix`. -/
theorem upperUnitriangularDegreeMatrix_def (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    upperUnitriangularDegreeMatrix I q =
      Matrix.of fun k α ↦
        (linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
          (MvPolynomial.map C
            (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val :=
  rfl

@[simp, grind =] theorem upperUnitriangularDegreeMatrix_apply
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ)
    (k : Fin (Module.finrank K (I.homogeneousPiece q))) (α : degreeMonomials n q) :
    upperUnitriangularDegreeMatrix I q k α =
      (linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
        (MvPolynomial.map C
          (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val :=
  rfl

/-- Specialization of `upperUnitriangularDegreeMatrix I q` at
`a : TauCeti.UpperUnitriangular.Index (Fin n) → K` equals
`evalDegreeMatrix I q id (Matrix.upperUnitriangularMat a)`. -/
theorem upperUnitriangularDegreeMatrix_map_aeval (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ)
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → K) :
    (upperUnitriangularDegreeMatrix I q).map (aeval a) =
      evalDegreeMatrix I q (RingHom.id K) (Matrix.upperUnitriangularMat a) := by
  ext k α
  simp only [Matrix.map_apply, upperUnitriangularDegreeMatrix_apply, evalDegreeMatrix_apply]
  change (aeval a).toRingHom
    ((linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
      (MvPolynomial.map C _)).coeff α.val) = _
  rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]
  have hcomp : (aeval a).toRingHom.comp C = RingHom.id K := by ext; simp
  have hmat : (TauCeti.UpperUnitriangular.genericMatrix K (Fin n)).map (aeval a).toRingHom =
      Matrix.upperUnitriangularMat a := Matrix.map_aeval_upperUnitriangular_genericMatrix a
  rw [hcomp, hmat]

private theorem upperUnitriangularDegreeMatrix_map_fractionRing
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    let R_u := MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K
    let F_u := FractionRing R_u
    (upperUnitriangularDegreeMatrix I q).map (algebraMap R_u F_u) =
      evalDegreeMatrix I q ((algebraMap R_u F_u).comp C)
        ((TauCeti.UpperUnitriangular.genericMatrix K (Fin n)).map (algebraMap R_u F_u)) := by
  intro R_u F_u; ext k α
  simp only [Matrix.map_apply, upperUnitriangularDegreeMatrix_apply, evalDegreeMatrix_apply]
  rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Upper unitriangular pivot identity.** Over any field `K` (finite or infinite), for an
ascending monomial order `m` and homogeneous ideal `I`, the greedy pivot columns of
`upperUnitriangularDegreeMatrix I q` over
`FractionRing (MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K)` coincide with
`genericPivotCols m I q`. -/
theorem greedyPivotCols_upperUnitriangularDegreeMatrix_eq {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    let R_u := MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K
    let F_u := FractionRing R_u
    greedyPivotCols m ((upperUnitriangularDegreeMatrix I q).map (algebraMap R_u F_u)) =
      genericPivotCols m I q := by
  intro R_u F_u
  let R := MvPolynomial (Fin n × Fin n) K
  let F := FractionRing R
  let B_u := upperUnitriangularDegreeMatrix I q
  let B_uF := B_u.map (algebraMap R_u F_u)
  let B_gen := genericDegreeMatrix I q
  let B_F := B_gen.map (algebraMap R F)
  let S_u := greedyPivotCols m B_uF
  let S_g := genericPivotCols m I q
  let emb : R →ₐ[K] R_u :=
    aeval (Function.uncurry (TauCeti.UpperUnitriangular.genericMatrix K (Fin n)))
  have hB_emb : B_gen.map emb.toRingHom = B_u := by
    refine Matrix.ext fun k α ↦ ?_
    simp only [Matrix.map_apply, B_gen, B_u, genericDegreeMatrix_apply,
      upperUnitriangularDegreeMatrix_apply]
    rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]
    have hcomp : emb.toRingHom.comp C = C := RingHom.ext fun x ↦ by
      change emb (C x) = C x
      exact aeval_C _ x
    have hmat : (genericMatrix n K).map emb.toRingHom =
        TauCeti.UpperUnitriangular.genericMatrix K (Fin n) := Matrix.ext fun i j ↦ by
      change emb (X (i, j)) = TauCeti.UpperUnitriangular.genericMatrix K (Fin n) i j
      exact aeval_X _ (i, j)
    rw [hcomp, hmat]
  obtain ⟨r_u, hr_u⟩ := exists_minor_ne_zero_generic_greedyPivotCols m B_u
  have hr_g_ne : (B_gen.submatrix r_u (Subtype.val : S_u → _)).det ≠ 0 := fun h0 ↦ by
    have hdet_u : (B_u.submatrix r_u (Subtype.val : S_u → _)).det =
        emb.toRingHom (B_gen.submatrix r_u (Subtype.val : S_u → _)).det := by
      rw [← det_submatrix_map emb.toRingHom B_gen r_u Subtype.val, hB_emb]
    exact hr_u (by rw [hdet_u, h0, map_zero])
  have hr_F_ne : (B_F.submatrix r_u (Subtype.val : S_u → _)).det ≠ 0 := fun h0 ↦
    hr_g_ne (IsFractionRing.injective R F (by
      rw [← det_submatrix_map (algebraMap R F) B_gen r_u Subtype.val, h0, map_zero]))
  have hle1 := finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m B_F
    ((exists_minor_ne_zero_iff_linearIndependent_cols B_F S_u).mp ⟨r_u, hr_F_ne⟩)
  let A_F : Matrix (Fin n) (Fin n) F := (genericMatrix n K).map (algebraMap R F)
  have hP_AF : aeval (Function.uncurry A_F) (Matrix.trailingPrincipalMinorsProd n K) ≠ 0 := by
    have haeval_id : (aeval (Function.uncurry A_F)).toRingHom = algebraMap R F := by
      have halg : aeval (Function.uncurry A_F) = IsScalarTower.toAlgHom K R F := by
        apply MvPolynomial.algHom_ext
        rintro ⟨i, j⟩
        rw [aeval_X]
        rfl
      rw [halg]
      rfl
    change (aeval (Function.uncurry A_F)).toRingHom (Matrix.trailingPrincipalMinorsProd n K) ≠ 0
    rw [haeval_id]
    intro h0
    have hP0 : Matrix.trailingPrincipalMinorsProd n K = 0 :=
      IsFractionRing.injective R F (by rwa [map_zero])
    exact one_ne_zero ((Matrix.aeval_one_trailingPrincipalMinorsProd n K).symm.trans
      (by rw [hP0, map_zero]))
  obtain ⟨a_F, L_F, hL_F_low, hL_F_det, hAF_eq⟩ :=
    Matrix.ulDecomposition_of_trailingPrincipalMinorsProd hP_AF
  let φ : K →+* F := (algebraMap R F).comp C
  have hU_F_det : IsUnit (Matrix.upperUnitriangularMat a_F).det := by
    rw [Matrix.det_upperUnitriangularMat]; exact isUnit_one
  have hAF_det : IsUnit A_F.det := by
    rw [hAF_eq, Matrix.det_mul]; exact hU_F_det.mul hL_F_det
  have hsp_AF := evalDegreeMatrix_span_and_rank hI q φ hAF_det
  have hBF_eval : B_F = evalDegreeMatrix I q φ A_F := by
    ext k α
    simp only [B_F, B_gen, Matrix.map_apply, genericDegreeMatrix_apply, evalDegreeMatrix_apply,
      φ, A_F]
    rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]
  rw [← hBF_eval] at hsp_AF
  have hpiv_AF : S_g.image Subtype.val =
      leadingExponentsOfDeg m ((I.map (MvPolynomial.map φ)).linearSubstMap A_F) q :=
    image_greedyPivotCols_eq_leadingExponentsOfDeg m
      (isHomogeneous_map_field φ hI).linearSubstMap B_F hsp_AF.1
  have hinit_eq : m.initialIdeal ((I.map (MvPolynomial.map φ)).linearSubstMap A_F) =
      m.initialIdeal
        ((I.map (MvPolynomial.map φ)).linearSubstMap (Matrix.upperUnitriangularMat a_F)) := by
    rw [hAF_eq, Ideal.linearSubstMap_mul]
    exact initialIdeal_linearSubstMap_lowerTriangular hm_asc _ hL_F_low hL_F_det
  have hlead_eq : leadingExponentsOfDeg m ((I.map (MvPolynomial.map φ)).linearSubstMap A_F) q =
      leadingExponentsOfDeg m
        ((I.map (MvPolynomial.map φ)).linearSubstMap (Matrix.upperUnitriangularMat a_F)) q := by
    ext α; simp [mem_leadingExponentsOfDeg, hinit_eq]
  have hsp_UF := evalDegreeMatrix_span_and_rank hI q φ hU_F_det
  let ev_aF : R_u →ₐ[K] F := aeval a_F
  have hBu_ev : B_u.map ev_aF = evalDegreeMatrix I q φ (Matrix.upperUnitriangularMat a_F) := by
    refine Matrix.ext fun k α ↦ ?_
    simp only [Matrix.map_apply, B_u, upperUnitriangularDegreeMatrix_apply, evalDegreeMatrix_apply]
    change ev_aF.toRingHom
      ((linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
        (MvPolynomial.map C _)).coeff α.val) = _
    rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]
    have hcomp : ev_aF.toRingHom.comp C = φ := RingHom.ext fun x ↦ by
      change aeval a_F (C x) = algebraMap R F (C x)
      rw [aeval_C]
      exact IsScalarTower.algebraMap_apply K R F x
    have hmat : (TauCeti.UpperUnitriangular.genericMatrix K (Fin n)).map ev_aF.toRingHom =
        Matrix.upperUnitriangularMat a_F := Matrix.map_aeval_upperUnitriangular_genericMatrix a_F
    rw [hcomp, hmat]
  rw [← hBu_ev] at hsp_UF
  have hpiv_UF : (greedyPivotCols m (B_u.map ev_aF)).image Subtype.val =
      leadingExponentsOfDeg m
        ((I.map (MvPolynomial.map φ)).linearSubstMap (Matrix.upperUnitriangularMat a_F)) q :=
    image_greedyPivotCols_eq_leadingExponentsOfDeg m
      (isHomogeneous_map_field φ hI).linearSubstMap (B_u.map ev_aF) hsp_UF.1
  have hSg_eq_ev : greedyPivotCols m (B_u.map ev_aF) = S_g :=
    Finset.image_injective Subtype.val_injective (hpiv_UF.trans (hlead_eq.symm.trans hpiv_AF.symm))
  obtain ⟨r_g, hr_g⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols (B_u.map ev_aF) S_g).mpr
    (hSg_eq_ev ▸ linearIndependent_cols_greedyPivotCols m (B_u.map ev_aF))
  have hr_u_ne : (B_u.submatrix r_g (Subtype.val : S_g → _)).det ≠ 0 := fun h0 ↦
    hr_g (by
      rw [show B_u.map ev_aF = B_u.map ev_aF.toRingHom from rfl, det_submatrix_map, h0, map_zero])
  have hr_uF_ne : (B_uF.submatrix r_g (Subtype.val : S_g → _)).det ≠ 0 := fun h0 ↦
    hr_u_ne (IsFractionRing.injective R_u F_u (by
      rw [← det_submatrix_map (algebraMap R_u F_u) B_u r_g Subtype.val, h0, map_zero]))
  have hle2 := finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m B_uF
    ((exists_minor_ne_zero_iff_linearIndependent_cols B_uF S_g).mp ⟨r_g, hr_uF_ne⟩)
  change S_u = S_g
  rw [← genericPivotCols_def] at hle1
  rcases hle1 with hlt1 | heq1
  · rcases hle2 with hlt2 | heq2
    · exact False.elim (finsetLexLt_asymm hlt1 hlt2)
    · exact heq2.symm
  · exact heq1

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Upper unitriangular generic pivot exponents.** For an ascending monomial order `m` and
homogeneous ideal `I`, the generic pivot exponents computed from
`upperUnitriangularDegreeMatrix I q` over
`FractionRing (MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K)` equal
`genericPivotExponents m I q`. -/
theorem genericPivotExponents_upperUnitriangular_eq {m : MonomialOrder (Fin n)}
    (hm_asc : m.IsAscending) {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    let R_u := MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K
    let F_u := FractionRing R_u
    (greedyPivotCols m ((upperUnitriangularDegreeMatrix I q).map
      (algebraMap R_u F_u))).image Subtype.val = genericPivotExponents m I q := by
  intro R_u F_u
  rw [greedyPivotCols_upperUnitriangularDegreeMatrix_eq hm_asc hI q, genericPivotExponents_def]

/-- Row index type for the degree-`q` parametric generator matrix of a family `g : κ → MvPolynomial`
of homogeneous polynomials of degrees `d : κ → ℕ`: pairs `(k, β)` with `d k ≤ q` and
`β ∈ degreeMonomials n (q - d k)`. -/
abbrev GenShiftIdx (n : ℕ) {κ : Type*} (d : κ → ℕ) (q : ℕ) : Type _ :=
  Σ k : {k : κ // d k ≤ q}, degreeMonomials n (q - d k.val)

/-- Parametric degree-`q` coefficient matrix built directly from a homogeneous generating family
`g : κ → MvPolynomial (Fin n) K` of degrees `d : κ → ℕ` under
`TauCeti.UpperUnitriangular.genericMatrix K (Fin n)` (used in parametric upper-unitriangular
generic initial ideal computation). -/
noncomputable def upperUnitriangularGenMatrix {κ : Type*}
    (g : κ → MvPolynomial (Fin n) K) (d : κ → ℕ) (q : ℕ) :
    Matrix (GenShiftIdx n d q) (degreeMonomials n q)
      (MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K) :=
  Matrix.of fun idx α ↦
    (monomial idx.2.val 1 *
      linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
        (MvPolynomial.map C (g idx.1.val))).coeff α.val

/-- Definitional unfolding of `MonomialOrder.upperUnitriangularGenMatrix`. -/
theorem upperUnitriangularGenMatrix_def {κ : Type*}
    (g : κ → MvPolynomial (Fin n) K) (d : κ → ℕ) (q : ℕ) :
    upperUnitriangularGenMatrix g d q =
      Matrix.of fun idx α ↦
        (monomial idx.2.val 1 *
          linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
            (MvPolynomial.map C (g idx.1.val))).coeff α.val := rfl

@[simp, grind =] theorem upperUnitriangularGenMatrix_apply {κ : Type*}
    (g : κ → MvPolynomial (Fin n) K) (d : κ → ℕ) (q : ℕ)
    (idx : GenShiftIdx n d q) (α : degreeMonomials n q) :
    upperUnitriangularGenMatrix g d q idx α =
      (monomial idx.2.val 1 *
        linearSubst (TauCeti.UpperUnitriangular.genericMatrix K (Fin n))
          (MvPolynomial.map C (g idx.1.val))).coeff α.val := rfl

/-- Specialization of `upperUnitriangularGenMatrix g d q` at
`a : TauCeti.UpperUnitriangular.Index (Fin n) → K`. -/
theorem upperUnitriangularGenMatrix_map_aeval {κ : Type*}
    (g : κ → MvPolynomial (Fin n) K) (d : κ → ℕ) (q : ℕ)
    (a : TauCeti.UpperUnitriangular.Index (Fin n) → K) :
    (upperUnitriangularGenMatrix g d q).map (aeval a) =
      Matrix.of fun idx α ↦
        (monomial idx.2.val 1 *
          linearSubst (Matrix.upperUnitriangularMat a) (g idx.1.val)).coeff α.val := by
  ext idx α
  simp only [Matrix.map_apply, upperUnitriangularGenMatrix_apply, Matrix.of_apply]
  change (aeval a).toRingHom _ = _
  rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one,
    MvPolynomial.map_linearSubst, MvPolynomial.map_map]
  have hcomp : (aeval a).toRingHom.comp C = RingHom.id K := RingHom.ext fun x ↦ aeval_C a x
  have hmat : (TauCeti.UpperUnitriangular.genericMatrix K (Fin n)).map (aeval a).toRingHom =
      Matrix.upperUnitriangularMat a := Matrix.map_aeval_upperUnitriangular_genericMatrix a
  rw [hcomp, hmat, MvPolynomial.map_id]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra in
/-- Over any extension field `L` with `φ : K →+* L` and invertible matrix `A`, if `I` is spanned by
homogeneous polynomials `g : κ → MvPolynomial (Fin n) K` of degrees `d k`, then the shifted products
`monomial β 1 * linearSubst A (map φ (g k))` span
`((I.map (MvPolynomial.map φ)).linearSubstMap A).homogeneousPiece q`. -/
theorem span_genShift_linearSubst_eq_homogeneousPiece {L : Type*} [Field L] (φ : K →+* L)
    {κ : Type*} (g : κ → MvPolynomial (Fin n) K) (d : κ → ℕ)
    (hg_hom : ∀ k, (g k).IsHomogeneous (d k))
    {I : Ideal (MvPolynomial (Fin n) K)} (hI_span : Ideal.span (Set.range g) = I)
    {A : Matrix (Fin n) (Fin n) L} (hA : IsUnit A.det) (q : ℕ) :
    Submodule.span L (Set.range fun idx : GenShiftIdx n d q ↦
      monomial idx.2.val (1 : L) * linearSubst A (MvPolynomial.map φ (g idx.1.val))) =
      ((I.map (MvPolynomial.map φ)).linearSubstMap A).homogeneousPiece q := by
  classical
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
    rw [← hI_span]; refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨k, rfl⟩; exact ⟨d k, hg_hom k⟩
  have hsub_base : ∀ (m_deg : ℕ),
      (I.homogeneousPiece m_deg : Set (MvPolynomial (Fin n) K)) ⊆
        (Submodule.span K (Set.range fun idx : GenShiftIdx n d m_deg ↦
          monomial idx.2.val (1 : K) * g idx.1.val) : Set (MvPolynomial (Fin n) K)) := by
    intro m_deg f ⟨hfI, hfhom⟩
    rw [← hI_span] at hfI
    have hgen : ∀ p ∈ Ideal.span (Set.range g), ∀ sdeg : ℕ,
        homogeneousComponent sdeg p ∈ Submodule.span K (Set.range fun idx : GenShiftIdx n d sdeg ↦
          monomial idx.2.val (1 : K) * g idx.1.val) := fun p hp ↦
      Submodule.span_induction
        (p := fun p _ ↦ ∀ sdeg : ℕ, homogeneousComponent sdeg p ∈ Submodule.span K
          (Set.range fun idx : GenShiftIdx n d sdeg ↦ monomial idx.2.val (1 : K) * g idx.1.val))
        (by
          rintro _ ⟨k, rfl⟩ sdeg
          rw [homogeneousComponent_of_mem (hg_hom k)]
          split_ifs with heq
          · subst heq
            have h0 : (0 : Fin n →₀ ℕ) ∈ degreeMonomials n (d k - d k) := by simp
            let hidx : GenShiftIdx n d (d k) := ⟨⟨k, le_rfl⟩, ⟨0, h0⟩⟩
            have hmem := Submodule.subset_span (R := K)
              (s := Set.range fun idx : GenShiftIdx n d (d k) ↦
                monomial idx.2.val (1 : K) * g idx.1.val)
              ⟨hidx, rfl⟩
            simpa [hidx] using hmem
          · exact Submodule.zero_mem _)
        (fun _ ↦ by simp)
        (fun _ _ _ _ hx hy sdeg ↦ by rw [map_add]; exact Submodule.add_mem _ (hx sdeg) (hy sdeg))
        (fun r x _ ih sdeg ↦ by
          have hrx : homogeneousComponent sdeg (r * x) =
              ∑ α ∈ r.support, r.coeff α • homogeneousComponent sdeg (monomial α (1 : K) * x) := by
            conv_lhs => rw [r.as_sum, Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [show monomial α (r.coeff α) * x = r.coeff α • (monomial α 1 * x) by
              rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one], map_smul]
          rw [smul_eq_mul, hrx]
          refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ?_
          rw [mul_comm (monomial α 1) x,
            (isHomogeneous_monomial (1 : K) rfl).homogeneousComponent_mul_right x sdeg]
          split_ifs with hαd
          · refine Submodule.span_induction
              (p := fun y _ ↦ y * monomial α (1 : K) ∈ Submodule.span K
                (Set.range fun idx : GenShiftIdx n d sdeg ↦ monomial idx.2.val
                    (1 : K) * g idx.1.val))
              (by
                rintro _ ⟨⟨⟨k, hk⟩, ⟨β, hβ⟩⟩, rfl⟩
                have hk' : d k ≤ sdeg := le_trans hk (Nat.sub_le _ _)
                have hβα : β + α ∈ degreeMonomials n (sdeg - d k) := by
                  have hβdeg : β.degree = sdeg - α.degree - d k := mem_degreeMonomials.mp hβ
                  rw [mem_degreeMonomials, map_add, hβdeg]
                  omega
                rw [mul_right_comm, monomial_mul_monomial, mul_one]
                exact Submodule.subset_span ⟨⟨⟨k, hk'⟩, ⟨β + α, hβα⟩⟩, rfl⟩)
              (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
              (fun _ _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha)
              (ih (sdeg - α.degree))
          · exact Submodule.zero_mem _) hp
    rw [← homogeneousComponent_eq_self hfhom]
    exact hgen f hfI m_deg
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨idx, rfl⟩
    have hgI : g idx.1.val ∈ I := hI_span ▸ Ideal.subset_span ⟨idx.1.val, rfl⟩
    have hmap_g : MvPolynomial.map φ (g idx.1.val) ∈ I.map (MvPolynomial.map φ) :=
      Ideal.mem_map_of_mem _ hgI
    have hlin_g : linearSubst A (MvPolynomial.map φ (g idx.1.val)) ∈
        (I.map (MvPolynomial.map φ)).linearSubstMap A :=
      Ideal.mem_map_of_mem _ hmap_g
    have hhom_g : (linearSubst A (MvPolynomial.map φ (g idx.1.val))).IsHomogeneous (d idx.1.val) :=
      IsHomogeneous.linearSubst
        (fun γ hγ ↦ hg_hom idx.1.val fun h0 ↦ hγ (by rw [coeff_map, h0, map_zero])) A
    have hhom_prod : (monomial idx.2.val (1 : L) *
        linearSubst A (MvPolynomial.map φ (g idx.1.val))).IsHomogeneous q := by
      have h := (isHomogeneous_monomial (1 : L) (mem_degreeMonomials.mp idx.2.property)).mul hhom_g
      rwa [Nat.sub_add_cancel idx.1.property] at h
    exact ⟨Ideal.mul_mem_left _ _ hlin_g, hhom_prod⟩
  · have hsp := evalDegreeMatrix_span_and_rank hI q φ hA
    have hrow : ∀ j, ∑ α : degreeMonomials n q, monomial α.val (evalDegreeMatrix I q φ A j α) =
        linearSubst A (MvPolynomial.map φ
          (Module.finBasis K (I.homogeneousPiece q) j : MvPolynomial (Fin n) K)) := fun j ↦
      degreeRowPoly_coeff_eq <| IsHomogeneous.linearSubst
        (fun β hβ ↦ (Module.finBasis K (I.homogeneousPiece q) j).property.2
          fun h0 ↦ hβ (by rw [coeff_map, h0, map_zero])) _
    rw [← hsp.1, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [hrow j]
    let bj := (Module.finBasis K (I.homogeneousPiece q) j : MvPolynomial (Fin n) K)
    have hbj : bj ∈ Submodule.span K (Set.range fun idx : GenShiftIdx n d q ↦
        monomial idx.2.val (1 : K) * g idx.1.val) :=
      hsub_base q (Module.finBasis K (I.homogeneousPiece q) j).property
    refine Submodule.span_induction
      (p := fun y _ ↦ linearSubst A (MvPolynomial.map φ y) ∈ Submodule.span L
        (Set.range fun idx : GenShiftIdx n d q ↦
          monomial idx.2.val (1 : L) * linearSubst A (MvPolynomial.map φ (g idx.1.val))))
      (by
        rintro _ ⟨idx, rfl⟩
        rw [map_mul, map_mul, MvPolynomial.map_monomial, map_one]
        have hlin_mon : (linearSubst A (monomial idx.2.val (1 : L))).IsHomogeneous
            (q - d idx.1.val) :=
          (isHomogeneous_monomial 1 (mem_degreeMonomials.mp idx.2.property)).linearSubst A
        rw [← degreeRowPoly_coeff_eq hlin_mon, degreeRowPoly_def, Finset.sum_mul]
        refine Submodule.sum_mem _ fun γ _ ↦ ?_
        rw [show monomial γ.val ((linearSubst A (monomial idx.2.val 1)).coeff γ.val) *
            linearSubst A (MvPolynomial.map φ (g idx.1.val)) =
            ((linearSubst A (monomial idx.2.val 1)).coeff γ.val) •
              (monomial γ.val 1 * linearSubst A (MvPolynomial.map φ (g idx.1.val))) by
          rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨idx.1, γ⟩, rfl⟩))
      (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb)
      (fun r y _ hy ↦ by
        rw [smul_eq_C_mul, map_mul, map_C, map_mul,
          show linearSubst A (C (φ r)) = C (φ r) by simp [linearSubst_eq_aeval], ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ hy) hbj

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Parametric generic pivot theorem.** For any finite homogeneous generating family
`g : κ → MvPolynomial (Fin n) K` of `I` (with degrees `d : κ → ℕ`) and ascending monomial order `m`,
the greedy pivot columns of `upperUnitriangularGenMatrix g d q` over
`FractionRing (MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K)` equal
`genericPivotCols m I q`, and its rank over that fraction field equals
`Module.finrank K (I.homogeneousPiece q)` (and the specialized matrix at any
`a : TauCeti.UpperUnitriangular.Index (Fin n) → K` has the same rank
`Module.finrank K (I.homogeneousPiece q)`). -/
theorem greedyPivotCols_upperUnitriangularGenMatrix_eq {κ : Type*} [Finite κ]
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending)
    (g : κ → MvPolynomial (Fin n) K) (d : κ → ℕ)
    (hg_hom : ∀ k, (g k).IsHomogeneous (d k))
    {I : Ideal (MvPolynomial (Fin n) K)} (hI_span : Ideal.span (Set.range g) = I) (q : ℕ) :
    let R_u := MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K
    let F_u := FractionRing R_u
    greedyPivotCols m ((upperUnitriangularGenMatrix g d q).map (algebraMap R_u F_u)) =
      genericPivotCols m I q ∧
    ((upperUnitriangularGenMatrix g d q).map (algebraMap R_u F_u)).rank =
      Module.finrank K (I.homogeneousPiece q) ∧
    ∀ a : TauCeti.UpperUnitriangular.Index (Fin n) → K,
      ((upperUnitriangularGenMatrix g d q).map (aeval a)).rank =
        Module.finrank K (I.homogeneousPiece q) := by
  classical
  intro R_u F_u
  have _ : Fintype κ := Fintype.ofFinite κ
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
    rw [← hI_span]; refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨k, rfl⟩; exact ⟨d k, hg_hom k⟩
  let φ_u : K →+* F_u := (algebraMap R_u F_u).comp C
  let U_F := (TauCeti.UpperUnitriangular.genericMatrix K (Fin n)).map (algebraMap R_u F_u)
  have hU_F : IsUnit U_F.det := IsUnit.mk0 _ fun h0 ↦ by
    have hdet : U_F.det = 1 :=
      ((TauCeti.UpperUnitriangular.isUpperUnitriangular_genericMatrix K (Fin n)).map
        (algebraMap R_u F_u)).det_eq_one
    exact one_ne_zero (hdet.symm.trans h0)
  let M_F := (upperUnitriangularGenMatrix g d q).map (algebraMap R_u F_u)
  have hrow_F : ∀ idx : GenShiftIdx n d q,
      ∑ α : degreeMonomials n q, monomial α.val (M_F idx α) =
        monomial idx.2.val (1 : F_u) * linearSubst U_F (MvPolynomial.map φ_u (g idx.1.val)) :=
    fun idx ↦ by
      have hhom_g : (linearSubst U_F (MvPolynomial.map φ_u (g idx.1.val))).IsHomogeneous
          (d idx.1.val) :=
        IsHomogeneous.linearSubst
          (fun γ hγ ↦ hg_hom idx.1.val fun h0 ↦ hγ (by rw [coeff_map, h0, map_zero])) U_F
      have hhom : (monomial idx.2.val (1 : F_u) *
          linearSubst U_F (MvPolynomial.map φ_u (g idx.1.val))).IsHomogeneous q := by
        have h := (isHomogeneous_monomial (1 : F_u)
            (mem_degreeMonomials.mp idx.2.property)).mul hhom_g
        rwa [Nat.sub_add_cancel idx.1.property] at h
      have hentry : ∀ α : degreeMonomials n q, M_F idx α =
          (monomial idx.2.val (1 : F_u) *
            linearSubst U_F (MvPolynomial.map φ_u (g idx.1.val))).coeff α.val := fun α ↦ by
        simp only [M_F, Matrix.map_apply, upperUnitriangularGenMatrix_apply, U_F, φ_u]
        rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one,
          MvPolynomial.map_linearSubst, MvPolynomial.map_map]
      simp_rw [hentry]
      exact degreeRowPoly_coeff_eq hhom
  have hspan_F : Submodule.span F_u (Set.range fun idx : GenShiftIdx n d q ↦
      ∑ α : degreeMonomials n q, monomial α.val (M_F idx α)) =
      ((I.map (MvPolynomial.map φ_u)).linearSubstMap U_F).homogeneousPiece q := by
    simp_rw [hrow_F]
    exact span_genShift_linearSubst_eq_homogeneousPiece φ_u g d hg_hom hI_span hU_F q
  have hpiv_M := image_greedyPivotCols_eq_leadingExponentsOfDeg m
    (isHomogeneous_map_field φ_u hI).linearSubstMap M_F hspan_F
  have hsp_Bu := evalDegreeMatrix_span_and_rank hI q φ_u hU_F
  rw [← upperUnitriangularDegreeMatrix_map_fractionRing I q] at hsp_Bu
  have hpiv_Bu := image_greedyPivotCols_eq_leadingExponentsOfDeg m
    (isHomogeneous_map_field φ_u hI).linearSubstMap _ hsp_Bu.1
  have heq_piv : greedyPivotCols m M_F = genericPivotCols m I q := by
    have h1 := Finset.image_injective Subtype.val_injective (hpiv_M.trans hpiv_Bu.symm)
    exact h1.trans (greedyPivotCols_upperUnitriangularDegreeMatrix_eq hm_asc hI q)
  have hrank_F : M_F.rank = Module.finrank K (I.homogeneousPiece q) := by
    rw [← card_greedyPivotCols m M_F, heq_piv, ← greedyPivotCols_upperUnitriangularDegreeMatrix_eq
      hm_asc hI q, card_greedyPivotCols, hsp_Bu.2]
  refine ⟨heq_piv, hrank_F, fun a ↦ ?_⟩
  let M_a := (upperUnitriangularGenMatrix g d q).map (aeval a)
  have hUa : IsUnit (Matrix.upperUnitriangularMat a).det := by
    rw [Matrix.det_upperUnitriangularMat]; exact isUnit_one
  have hspan_a : Submodule.span K (Set.range fun idx : GenShiftIdx n d q ↦
      ∑ α : degreeMonomials n q, monomial α.val (M_a idx α)) =
      (I.linearSubstMap (Matrix.upperUnitriangularMat a)).homogeneousPiece q := by
    have hrow_a : ∀ idx : GenShiftIdx n d q,
        ∑ α : degreeMonomials n q, monomial α.val (M_a idx α) =
          monomial idx.2.val (1 : K) * linearSubst (Matrix.upperUnitriangularMat a) (g idx.1.val) :=
      fun idx ↦ by
        have hhom_g : (linearSubst (Matrix.upperUnitriangularMat a) (g idx.1.val)).IsHomogeneous
            (d idx.1.val) := (hg_hom idx.1.val).linearSubst (Matrix.upperUnitriangularMat a)
        have hhom : (monomial idx.2.val (1 : K) *
            linearSubst (Matrix.upperUnitriangularMat a) (g idx.1.val)).IsHomogeneous q := by
          have h := (isHomogeneous_monomial (1 : K)
              (mem_degreeMonomials.mp idx.2.property)).mul hhom_g
          rwa [Nat.sub_add_cancel idx.1.property] at h
        have hentry : ∀ α : degreeMonomials n q, M_a idx α =
            (monomial idx.2.val (1 : K) *
              linearSubst (Matrix.upperUnitriangularMat a) (g idx.1.val)).coeff α.val := fun α ↦ by
          change ((upperUnitriangularGenMatrix g d q).map (aeval a)) idx α = _
          rw [upperUnitriangularGenMatrix_map_aeval, Matrix.of_apply]
        simp_rw [hentry]
        exact degreeRowPoly_coeff_eq hhom
    simp_rw [hrow_a]
    have hsp0 := span_genShift_linearSubst_eq_homogeneousPiece (RingHom.id K) g d hg_hom hI_span
      hUa q
    rwa [show MvPolynomial.map (RingHom.id K) = RingHom.id (MvPolynomial (Fin n) K) from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id] at hsp0
  have hpiv_a := image_greedyPivotCols_eq_leadingExponentsOfDeg m hI.linearSubstMap M_a hspan_a
  rw [← card_greedyPivotCols m M_a,
    ← Finset.card_image_of_injective _ Subtype.val_injective, hpiv_a,
    card_leadingExponentsOfDeg m hI.linearSubstMap, Ideal.finrank_homogeneous_linearSubstMap hUa]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Upper unitriangular Zariski-open sufficiency** (Bermejo–Gimenez). For an ascending monomial
order `m` on `Fin n` and a homogeneous ideal `I` in `MvPolynomial (Fin n) K` over any field `K`,
there exists a nonzero polynomial `P ∈ MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K`
such that for every `a : TauCeti.UpperUnitriangular.Index (Fin n) → K` with `aeval a P ≠ 0`,
`m.initialIdeal (I.linearSubstMap (Matrix.upperUnitriangularMat a)) = m.genericInitialIdeal I`. -/
theorem exists_poly_upperUnitriangular_initialIdeal_eq_genericInitialIdeal
    {m : MonomialOrder (Fin n)} (hm_asc : m.IsAscending)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    ∃ P : MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K, P ≠ 0 ∧
      ∀ a : TauCeti.UpperUnitriangular.Index (Fin n) → K, aeval a P ≠ 0 →
        m.initialIdeal (I.linearSubstMap (Matrix.upperUnitriangularMat a)) =
          m.genericInitialIdeal I := by
  classical
  let M : Finset (Fin n →₀ ℕ) := minimalMonomialFinset (m.genericInitialIdeal I)
  have hminor : ∀ q : ℕ, ∃ P_q : MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K,
      P_q ≠ 0 ∧ ∀ a : TauCeti.UpperUnitriangular.Index (Fin n) → K, aeval a P_q ≠ 0 →
        leadingExponentsOfDeg m (I.linearSubstMap (Matrix.upperUnitriangularMat a)) q =
          genericPivotExponents m I q := fun q ↦ by
    obtain ⟨r, hr⟩ := exists_minor_ne_zero_generic_greedyPivotCols m
      (upperUnitriangularDegreeMatrix I q)
    refine ⟨((upperUnitriangularDegreeMatrix I q).submatrix r Subtype.val).det, hr,
      fun a hPa ↦ ?_⟩
    have hUa : IsUnit (Matrix.upperUnitriangularMat a).det := by
      rw [Matrix.det_upperUnitriangularMat]; exact isUnit_one
    have hsp := evalDegreeMatrix_span_and_rank hI q (RingHom.id K) hUa
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (MvPolynomial (Fin n) K) from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id,
      ← upperUnitriangularDegreeMatrix_map_aeval I q a] at hsp
    have hpiv := (greedyPivotCols_map_aeval_eq_iff m (upperUnitriangularDegreeMatrix I q)
      a).mpr ⟨r, hPa⟩
    rw [← image_greedyPivotCols_eq_leadingExponentsOfDeg m hI.linearSubstMap _ hsp.1, hpiv,
      greedyPivotCols_upperUnitriangularDegreeMatrix_eq hm_asc hI q, genericPivotExponents_def]
  choose P_q hP_q_ne hP_q_spec using hminor
  let P : MvPolynomial (TauCeti.UpperUnitriangular.Index (Fin n)) K :=
    ∏ q ∈ M.image Finsupp.degree, P_q q
  refine ⟨P, Finset.prod_ne_zero_iff.mpr fun q _ ↦ hP_q_ne q, fun a hPa ↦ ?_⟩
  rw [map_prod] at hPa
  have hUa : IsUnit (Matrix.upperUnitriangularMat a).det := by
    rw [Matrix.det_upperUnitriangularMat]; exact isUnit_one
  have hle : m.genericInitialIdeal I ≤
      m.initialIdeal (I.linearSubstMap (Matrix.upperUnitriangularMat a)) := by
    rw [(isMonomialIdeal_genericInitialIdeal m I).eq_span_minimalMonomialFinset, Ideal.span_le]
    rintro _ ⟨α, hαM, rfl⟩
    have hlead := hP_q_spec α.degree a
      ((Finset.prod_ne_zero_iff.mp hPa) α.degree (Finset.mem_image_of_mem _ hαM))
    have hα_gin : α ∈ leadingExponentsOfDeg m (m.genericInitialIdeal I) α.degree := by
      rw [mem_leadingExponentsOfDeg,
        initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m]
      exact ⟨rfl, (mem_minimalMonomialFinset_iff.mp hαM).prop⟩
    rw [leadingExponentsOfDeg_genericInitialIdeal m hI α.degree, ← hlead,
      mem_leadingExponentsOfDeg] at hα_gin
    exact hα_gin.2
  ext p
  rw [mem_initialIdeal_iff_forall_monomial, (isMonomialIdeal_genericInitialIdeal m I).mem_iff]
  refine forall₂_congr fun α _ ↦ ?_
  have hsub : leadingExponentsOfDeg m (m.genericInitialIdeal I) α.degree ⊆
      leadingExponentsOfDeg m (I.linearSubstMap (Matrix.upperUnitriangularMat a)) α.degree :=
    fun β hβ ↦ by
      rw [mem_leadingExponentsOfDeg,
        initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m] at hβ
      rw [mem_leadingExponentsOfDeg]; exact ⟨hβ.1, hle hβ.2⟩
  have hcard :
      (leadingExponentsOfDeg m (I.linearSubstMap (Matrix.upperUnitriangularMat a)) α.degree).card ≤
        (leadingExponentsOfDeg m (m.genericInitialIdeal I) α.degree).card := by
    rw [card_leadingExponentsOfDeg m hI.linearSubstMap,
      Ideal.finrank_homogeneous_linearSubstMap hUa,
      card_leadingExponentsOfDeg m (isHomogeneous_genericInitialIdeal m I),
      finrank_homogeneous_genericInitialIdeal_eq m hI]
  have hiff := Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub hcard) α
  rw [mem_leadingExponentsOfDeg, mem_leadingExponentsOfDeg,
    initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m] at hiff
  exact ⟨fun h ↦ (hiff.mpr ⟨rfl, h⟩).2, fun h ↦ (hiff.mp ⟨rfl, h⟩).2⟩

end UpperUnitriangularSufficiency

/-! ### 4. Ascending graded lexicographic order and `Fin 2` witnesses over `ℚ` -/

section AscDegLexWitnesses

/-- Ascending graded lexicographic monomial order on `Fin n`: compares total degree first, then
breaks ties lexicographically after reversing variables via `Fin.revPerm` so that
`X 0 ≺ X 1 ≺ ⋯ ≺ X (n - 1)` (coinciding on `Fin 2` with ascending graded reverse lexicographic
order). -/
noncomputable def ascDegLex (n : ℕ) : MonomialOrder (Fin n) where
  syn := DegLex (Fin n →₀ ℕ)
  toSyn := (Finsupp.domCongr Fin.revPerm).trans { toEquiv := toDegLex, map_add' := toDegLex_add }
  toSyn_monotone a b hab := by
    simp only [AddEquiv.trans_apply, AddEquiv.coe_mk, Finsupp.DegLex.le_iff, ofDegLex_toDegLex,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
    by_cases ha : a.degree < b.degree
    · exact Or.inl ha
    · refine Or.inr ⟨le_antisymm ?_ (not_lt.mp ha), Finsupp.toLex_monotone fun i ↦ ?_⟩
      · rw [← add_tsub_cancel_of_le hab, map_add]
        exact Nat.le_add_right a.degree (b - a).degree
      · rw [← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_eq_mapDomain,
          Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
        exact hab (Fin.revPerm.symm i)

/-- Definitional unfolding of `(ascDegLex n).toSyn`. -/
theorem ascDegLex_toSyn (n : ℕ) :
    (ascDegLex n).toSyn =
      (Finsupp.domCongr Fin.revPerm).trans { toEquiv := toDegLex, map_add' := toDegLex_add } := rfl

@[simp, grind =] theorem ascDegLex_le_iff {n : ℕ} {a b : Fin n →₀ ℕ} :
    a ≼[ascDegLex n] b ↔
      a.mapDomain Fin.revPerm ≼[MonomialOrder.degLex] b.mapDomain Fin.revPerm := by
  change toDegLex (Finsupp.domCongr Fin.revPerm a) ≤
    toDegLex (Finsupp.domCongr Fin.revPerm b) ↔ _
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    MonomialOrder.degLex_le_iff]

@[simp, grind =] theorem ascDegLex_lt_iff {n : ℕ} {a b : Fin n →₀ ℕ} :
    a ≺[ascDegLex n] b ↔
      a.mapDomain Fin.revPerm ≺[MonomialOrder.degLex] b.mapDomain Fin.revPerm := by
  change toDegLex (Finsupp.domCongr Fin.revPerm a) <
    toDegLex (Finsupp.domCongr Fin.revPerm b) ↔ _
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    MonomialOrder.degLex_lt_iff]

/-- `ascDegLex n` is an ascending monomial order (`X_i ≺ X_j` for `i < j`). -/
theorem isAscending_ascDegLex (n : ℕ) : (ascDegLex n).IsAscending := by
  intro i j hij
  show Finsupp.single i 1 ≺[ascDegLex n] Finsupp.single j 1
  rw [ascDegLex_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    MonomialOrder.degLex_single_lt_iff]
  exact Fin.rev_lt_rev.mpr hij

/-- Standard `degLex` on `Fin 2` is NOT ascending (`X_1 ≺[degLex] X_0`), witnessing non-triviality
of `MonomialOrder.IsAscending`. -/
theorem not_isAscending_degLex_fin_two :
    ¬ (MonomialOrder.degLex : MonomialOrder (Fin 2)).IsAscending := by
  rw [isAscending_def]
  intro h
  have h01 := h 0 1 (by decide)
  have h10 : Finsupp.single (1 : Fin 2) 1 ≺[MonomialOrder.degLex] Finsupp.single 0 1 := by
    rw [MonomialOrder.degLex_single_lt_iff]; decide
  exact lt_asymm h01 h10

/-- `ascDegLex n` admits strict degree weights `w_k = (q + 1)^k` on every fixed total degree `q`. -/
theorem hasDegreeWeight_ascDegLex (n : ℕ) : (ascDegLex n).HasDegreeWeight := by
  intro q
  refine ⟨fun k : Fin n ↦ (q + 1) ^ (k : ℕ), fun α β hα hβ hlt ↦ ?_⟩
  have hdeg_map : ∀ γ : Fin n →₀ ℕ, (γ.mapDomain Fin.revPerm).degree = γ.degree := fun γ ↦ by
    simp [Finsupp.degree_mapDomain]
  change α ≺[ascDegLex n] β at hlt
  rw [ascDegLex_lt_iff, MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff] at hlt
  simp only [ofDegLex_toDegLex, hdeg_map, hα, hβ, lt_irrefl, false_or, true_and] at hlt
  rw [Finsupp.Lex.lt_iff] at hlt
  obtain ⟨r, hr_eq, hr_lt⟩ := hlt
  have hmap_apply : ∀ (γ : Fin n →₀ ℕ) (t : Fin n),
      (γ.mapDomain Fin.revPerm) t = γ (Fin.rev t) := fun γ t ↦ by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
    simp
  let k₀ : Fin n := Fin.rev r
  have hk₀_lt : α k₀ < β k₀ := by
    change (α.mapDomain Fin.revPerm) r < (β.mapDomain Fin.revPerm) r at hr_lt
    rwa [hmap_apply, hmap_apply] at hr_lt
  have hgt_eq : ∀ k : Fin n, k₀ < k → α k = β k := fun k hk ↦ by
    have hrev_lt : Fin.rev k < r := by
      have := Fin.rev_lt_rev.mpr hk
      simpa [k₀, Fin.rev_rev] using this
    have heq : (α.mapDomain Fin.revPerm) (Fin.rev k) =
        (β.mapDomain Fin.revPerm) (Fin.rev k) := hr_eq (Fin.rev k) hrev_lt
    rw [hmap_apply, hmap_apply, Fin.rev_rev] at heq
    exact heq
  have hα_le : ∀ k : Fin n, α k ≤ q := fun k ↦ by
    rw [← hα, Finsupp.degree_apply]
    change α k ≤ ∑ i ∈ α.support, α i
    by_cases hk : k ∈ α.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
    · rw [Finsupp.notMem_support_iff.mp hk]; exact Nat.zero_le _
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (q + 1) ^ j * q < (q + 1) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have hsplit_sum : ∀ γ : Fin n →₀ ℕ,
      ∑ k : Fin n, (q + 1) ^ (k : ℕ) * γ k =
        ∑ k ∈ Finset.univ.filter (· < k₀), (q + 1) ^ (k : ℕ) * γ k +
          ((q + 1) ^ (k₀ : ℕ) * γ k₀ +
            ∑ k ∈ Finset.univ.filter (k₀ < ·), (q + 1) ^ (k : ℕ) * γ k) := fun γ ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k₀) (· < k₀)]
    have hfilter1 : (Finset.univ.erase k₀).filter (· < k₀) = Finset.univ.filter (· < k₀) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    have hfilter2 : (Finset.univ.erase k₀).filter (fun k ↦ ¬ k < k₀) =
        Finset.univ.filter (k₀ < ·) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, not_lt]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne.symm, fun h ↦ ⟨ne_of_gt h, le_of_lt h⟩⟩
    rw [hfilter1, hfilter2]; ring
  rw [hsplit_sum α, hsplit_sum β]
  have heq_high : ∑ k ∈ Finset.univ.filter (k₀ < ·), (q + 1) ^ (k : ℕ) * α k =
      ∑ k ∈ Finset.univ.filter (k₀ < ·), (q + 1) ^ (k : ℕ) * β k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hgt_eq k (Finset.mem_filter.mp hk).2]
  have hlow_bound : ∑ k ∈ Finset.univ.filter (· < k₀), (q + 1) ^ (k : ℕ) * α k <
      (q + 1) ^ (k₀ : ℕ) := by
    calc ∑ k ∈ Finset.univ.filter (· < k₀), (q + 1) ^ (k : ℕ) * α k
        ≤ ∑ k ∈ Finset.univ.filter (· < k₀), (q + 1) ^ (k : ℕ) * q :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (hα_le k)
      _ ≤ ∑ j ∈ Finset.range (k₀ : ℕ), (q + 1) ^ j * q := by
          have hinj : ∀ a ∈ Finset.univ.filter (· < k₀), ∀ b ∈ Finset.univ.filter (· < k₀),
              (a : ℕ) = (b : ℕ) → a = b := fun _ _ _ _ h ↦ Fin.ext h
          rw [← Finset.sum_image (f := fun j ↦ (q + 1) ^ j * q) (g := Fin.val) hinj]
          exact Finset.sum_le_sum_of_subset fun j hj ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      _ < (q + 1) ^ (k₀ : ℕ) := hgeom (k₀ : ℕ)
  have hmid : (q + 1) ^ (k₀ : ℕ) * α k₀ + (q + 1) ^ (k₀ : ℕ) ≤ (q + 1) ^ (k₀ : ℕ) * β k₀ := by
    have := Nat.mul_le_mul_left ((q + 1) ^ (k₀ : ℕ)) hk₀_lt
    linarith
  have hbeta_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (· < k₀), (q + 1) ^ (k : ℕ) * β k :=
    Nat.zero_le _
  omega

private theorem initialIdeal_linearSubstMap_X0_mul_X1 {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (h01 : A 0 1 * A 1 1 ≠ 0) :
    (ascDegLex 2).initialIdeal
        ((Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) K))).linearSubstMap A) =
      Ideal.span ({X 1 ^ 2} : Set (MvPolynomial (Fin 2) K)) := by
  let f : MvPolynomial (Fin 2) K := linearSubst A (X 0 * X 1)
  have hspan : (Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) K))).linearSubstMap A =
      Ideal.span {f} := by
    rw [Ideal.linearSubstMap_def, Ideal.map_span, Set.image_singleton]; rfl
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let e00 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  have hf_eq : f =
      monomial e11 (A 0 1 * A 1 1) +
        (monomial e01 (A 0 0 * A 1 1 + A 0 1 * A 1 0) + monomial e00 (A 0 0 * A 1 0)) := by
    have hX : ∀ i : Fin 2, linearSubst A (X i) =
        monomial (Finsupp.single (0 : Fin 2) 1) (A i 0) +
          monomial (Finsupp.single (1 : Fin 2) 1) (A i 1) := fun i ↦ by
      rw [linearSubst_X, Fin.sum_univ_two, X, X, C_mul_monomial, C_mul_monomial, mul_one, mul_one]
    change linearSubst A (X 0 * X 1) = _
    rw [map_mul, hX 0, hX 1]
    have hmul :
        (monomial (Finsupp.single (0 : Fin 2) 1) (A 0 0) +
            monomial (Finsupp.single (1 : Fin 2) 1) (A 0 1)) *
          (monomial (Finsupp.single (0 : Fin 2) 1) (A 1 0) +
            monomial (Finsupp.single (1 : Fin 2) 1) (A 1 1)) =
        monomial (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (A 0 1 * A 1 1) +
          ((monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (A 0 0 * A 1 1) +
              monomial (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1)
                (A 0 1 * A 1 0)) +
            monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1)
              (A 0 0 * A 1 0)) := by
      simp only [add_mul, mul_add, monomial_mul_monomial]; abel
    rw [hmul, ← Finsupp.single_add (1 : Fin 2) 1 1, ← Finsupp.single_add (0 : Fin 2) 1 1,
      add_comm (Finsupp.single (1 : Fin 2) 1) (Finsupp.single (0 : Fin 2) 1), ← map_add]
  have hlt1 : (ascDegLex 2).toSyn e01 < (ascDegLex 2).toSyn e11 := by
    have h01_lt : (ascDegLex 2).toSyn (Finsupp.single 0 1) <
        (ascDegLex 2).toSyn (Finsupp.single 1 1) := isAscending_ascDegLex 2 0 1 (by decide)
    change (ascDegLex 2).toSyn (Finsupp.single 0 1 + Finsupp.single 1 1) <
      (ascDegLex 2).toSyn (Finsupp.single 1 2)
    rw [show Finsupp.single (1 : Fin 2) 2 = Finsupp.single 1 1 + Finsupp.single 1 1 by
      rw [← Finsupp.single_add], map_add, map_add]
    exact add_lt_add_left h01_lt _
  have hlt2 : (ascDegLex 2).toSyn e00 < (ascDegLex 2).toSyn e11 := by
    have h01_lt : (ascDegLex 2).toSyn (Finsupp.single 0 1) <
        (ascDegLex 2).toSyn (Finsupp.single 1 1) := isAscending_ascDegLex 2 0 1 (by decide)
    change (ascDegLex 2).toSyn (Finsupp.single 0 2) < (ascDegLex 2).toSyn (Finsupp.single 1 2)
    rw [show Finsupp.single (0 : Fin 2) 2 = Finsupp.single 0 1 + Finsupp.single 0 1 by
        rw [← Finsupp.single_add],
      show Finsupp.single (1 : Fin 2) 2 = Finsupp.single 1 1 + Finsupp.single 1 1 by
        rw [← Finsupp.single_add], map_add, map_add]
    exact add_lt_add h01_lt h01_lt
  have hne1 : e01 ≠ e11 := fun h ↦ ne_of_lt hlt1 (congrArg _ h)
  have hne2 : e00 ≠ e11 := fun h ↦ ne_of_lt hlt2 (congrArg _ h)
  have hf_coeff : f.coeff e11 = A 0 1 * A 1 1 := by
    have hadd_c : ∀ p q : MvPolynomial (Fin 2) K,
        (p + q).coeff e11 = p.coeff e11 + q.coeff e11 :=
      fun p q ↦ map_add (MvPolynomial.coeffAddMonoidHom e11) p q
    rw [hf_eq, hadd_c, hadd_c, coeff_monomial, ite_eq_left rfl, coeff_monomial,
      ite_eq_right hne1.symm, coeff_monomial, ite_eq_right hne2.symm, add_zero, add_zero]
  have hf_deg : (ascDegLex 2).degree f = e11 := by
    apply (ascDegLex 2).toSyn.injective
    refine le_antisymm ((ascDegLex 2).degree_le_iff.mpr fun δ hδ ↦ ?_) ?_
    · rw [hf_eq] at hδ
      rcases Finset.mem_union.mp (support_add hδ) with h1 | h2
      · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
      · rcases Finset.mem_union.mp (support_add h2) with h2a | h2b
        · rw [Finset.mem_singleton.mp (support_monomial_subset h2a)]; exact le_of_lt hlt1
        · rw [Finset.mem_singleton.mp (support_monomial_subset h2b)]; exact le_of_lt hlt2
    · exact (ascDegLex 2).le_degree (mem_support_iff.mpr (hf_coeff ▸ h01))
  have hf_lc : (ascDegLex 2).leadingCoeff f = A 0 1 * A 1 1 := by
    rw [leadingCoeff, hf_deg, hf_coeff]
  rw [hspan, initialIdeal_span_singleton, leadingTerm, hf_deg, hf_lc]
  have hX1_sq : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) = monomial e11 1 := X_pow_eq_monomial
  rw [hX1_sq]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ rfl
    rw [← mul_one (A 0 1 * A 1 1), ← C_mul_monomial]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rintro _ rfl
    have hinv : monomial e11 (1 : K) =
        C (A 0 1 * A 1 1)⁻¹ * monomial e11 (A 0 1 * A 1 1) := by
      rw [C_mul_monomial, inv_mul_cancel₀ h01]
    rw [hinv]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Concrete `Fin 2` witness over `ℚ`.** The generic initial ideal of the non-quasi-stable
monomial ideal `(X_0 X_1)` in `ℚ[X_0, X_1]` with respect to `ascDegLex 2` is the strongly stable
ideal `(X_1^2)`. -/
theorem genericInitialIdeal_witness_X0_mul_X1 :
    (ascDegLex 2).genericInitialIdeal
        (Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) =
      Ideal.span ({X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) := by
  have hI : (Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))).IsHomogeneous
      (homogeneousSubmodule (Fin 2) ℚ) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ rfl
    exact ⟨2, (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ 1)⟩
  let Q : MvPolynomial (Fin 2 × Fin 2) ℚ := X (0, 1) * X (1, 1)
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  refine (genericInitialIdeal_unique (ascDegLex 2) hI hQ fun A hQA ↦ ?_).symm
  have h01 : A 0 1 * A 1 1 ≠ 0 := by simpa [Q, Function.uncurry] using hQA
  exact initialIdeal_linearSubstMap_X0_mul_X1 A h01

/-- **Exact Zariski-open witness on `TauCeti.UpperUnitriangular.Index (Fin 2)` over `ℚ`.** Under
the upper unitriangular coordinate change `X_0 ↦ X_0 + a_{0,1} X_1, X_1 ↦ X_1`, the initial ideal
of `(X_0 X_1)` with respect to `ascDegLex 2` equals
`(ascDegLex 2).genericInitialIdeal (X_0 X_1) = (X_1^2)` if and only if `a_{0,1} ≠ 0`
(at `a_{0,1} = 0` it stays `(X_0 X_1) ≠ (X_1^2)`). -/
theorem initialIdeal_upperUnitriangular_witness_iff
    (a : TauCeti.UpperUnitriangular.Index (Fin 2) → ℚ) :
    (ascDegLex 2).initialIdeal
        ((Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))).linearSubstMap
          (Matrix.upperUnitriangularMat a)) =
      (ascDegLex 2).genericInitialIdeal
        (Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) ↔
      a ⟨(0, 1), by decide⟩ ≠ 0 := by
  rw [genericInitialIdeal_witness_X0_mul_X1]
  refine ⟨fun heq ha0 ↦ ?_, fun hne ↦ ?_⟩
  · have ha_zero : a = 0 := by
      ext ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · exact ha0
      · exact False.elim (not_lt_of_gt (by decide : (1 : Fin 2) > 0) hij)
      · exact False.elim (lt_irrefl _ hij)
    rw [ha_zero, Matrix.upperUnitriangularMat_zero, Ideal.linearSubstMap_one] at heq
    have hmonI : IsMonomialIdeal (Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) := by
      have hx : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        simp [X, monomial_mul_monomial]
      rw [hx, ← Set.image_singleton (f := fun α ↦ monomial α (1 : ℚ))]
      exact isMonomialIdeal_span_monomial_image _
    rw [initialIdeal_eq_self_of_isMonomialIdeal hmonI] at heq
    have hmem : (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.span ({X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ)) :=
      heq ▸ Ideal.subset_span rfl
    let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ := aeval (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    have hev0 : ev (X 1 ^ 2) = 0 := by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      simpa [ev] using congrArg ev hq
    have hev1 : ev (X 1 ^ 2) = 1 := by simp [ev]
    exact one_ne_zero (hev1.symm.trans hev0)
  · refine initialIdeal_linearSubstMap_X0_mul_X1 (Matrix.upperUnitriangularMat a) ?_
    rw [Matrix.upperUnitriangularMat_apply_of_lt a (by decide),
      Matrix.upperUnitriangularMat_apply_diag a 1, mul_one]
    exact hne

end AscDegLexWitnesses

end MonomialOrder
