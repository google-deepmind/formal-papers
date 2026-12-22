/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Schur-Reduced Semi-Generalized Sylvester Equations and Saddle-Point Lifting

This module develops the direct column-by-column Schur solver for semi-generalized Sylvester
equations $A X + E X M + F = 0$ over commutative rings with involution, $\mathbb{C}$, and
$\mathbb{R}$, together with the index-1 saddle-point block linear-system lifting for
Schur-complement state matrices $A = J_1 - J_2 J_4^{-1} J_3$. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `Matrix.semiGenSylvesterMap`: the $R$-linear semi-generalized Sylvester operator
  $X \mapsto A X + E X M$ on `Matrix n r R`.
- `Matrix.semiGenSylvesterTriCol`, `Matrix.semiGenSylvesterTriSolve`: recursive column-by-column
  forward-substitution solver for upper-triangular $S$.
- `Matrix.semiGenSylvesterSchurSolve`: Schur-reduced solver recovering
  $X = \widetilde{X} Q^{\mathrm{H}}$ from a unitary Schur factorization $M = Q S Q^{\mathrm{H}}$.
- `Matrix.index1SaddleMatrix`: the shifted $2 \times 2$ block saddle-point matrix
  `fromBlocks (J₁ + s • E₁) J₂ J₃ J₄` associated with an index-1 descriptor pencil.

## Main results

- **Unitary covariance & column decoupling**: `Matrix.semiGenSylvesterMap_mul_right`,
  `Matrix.semiGenSylvester_eq_zero_iff_mul_unitary`, `Matrix.semiGenSylvester_eq_zero_iff_cols`.
- **Triangular & Schur solver correctness and uniqueness**: `Matrix.semiGenSylvesterTriSolve_spec`,
  `Matrix.eq_semiGenSylvesterTriSolve_of_eq_zero`, `Matrix.existsUnique_semiGenSylvester_tri`,
  `Matrix.semiGenSylvesterSchurSolve_spec`, `Matrix.eq_semiGenSylvesterSchurSolve_of_eq_zero`,
  `Matrix.existsUnique_semiGenSylvester_of_schur`.
- **Complex & real spectral unique solvability**: `Matrix.existsUnique_semiGenSylvester_complex`,
  `Matrix.existsUnique_semiGenSylvester_real`.
- **Index-1 saddle-point lifting**: `Matrix.index1SaddleMatrix_mulVec_iff`,
  `Matrix.index1SaddleMatrix_mulVec_zero_iff`, `Matrix.det_index1SaddleMatrix`,
  `Matrix.isUnit_index1SaddleMatrix_iff`, `Matrix.inv_index1SaddleMatrix_mulVec_inl`.
- **Concrete `Fin 2` witnesses**: `Matrix.semiGenSylvester_fin2_witness`,
  `Matrix.index1Saddle_fin2_witness`, `Matrix.semiGenSylvester_singular_shift_witness`.

## References

* R. H. Bartels and G. W. Stewart, "Algorithm 432 [C2]: Solution of the matrix equation
  $AX + XB = C$ [F4]", *Comm. ACM* **15** (1972), no. 9, 820–826, DOI `10.1145/361573.361582`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th edition, Johns Hopkins University
  Press, Baltimore, MD, 2013, ISBN `978-1-4214-0794-4`, DOI `10.56021/9781421407944`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  DOI `10.1017/cbo9780511810817`.
* V. Simoncini, "Computational Methods for Linear Matrix Equations", *SIAM Rev.* **58** (2016),
  no. 3, 377–441, DOI `10.1137/130912839`.
* Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, Mohammaed Sahadat-Hossain,
  *Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical
  Systems*, arXiv:2101.04566 (2021) (source licensed under CC BY 4.0).

## Tags

Sylvester equation, semi-generalized Sylvester equation, Bartels-Stewart algorithm,
Schur decomposition, saddle-point system, Schur complement
-/

public section

namespace Matrix

/-! ### 1. Semi-Generalized Sylvester Operator and Unitary Reduction -/

section SemiGenSylvesterOp

variable {n r R : Type*} [Fintype n] [Fintype r] [CommSemiring R]

/-- The semi-generalized Sylvester linear operator `X ↦ A * X + E * X * M` on `Matrix n r R`. -/
@[expose] def semiGenSylvesterMap (A E : Matrix n n R) (M : Matrix r r R) :
    Matrix n r R →ₗ[R] Matrix n r R where
  toFun X := A * X + E * X * M
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    exact add_add_add_comm _ _ _ _
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

/-- Definitional expansion of `Matrix.semiGenSylvesterMap`. -/
theorem semiGenSylvesterMap_def (A E : Matrix n n R) (M : Matrix r r R) :
    (semiGenSylvesterMap A E M : Matrix n r R → Matrix n r R) = fun X ↦ A * X + E * X * M :=
  rfl

/-- Evaluation of `Matrix.semiGenSylvesterMap A E M` at `X`. -/
@[simp, grind =]
theorem semiGenSylvesterMap_apply (A E : Matrix n n R) (M : Matrix r r R) (X : Matrix n r R) :
    semiGenSylvesterMap A E M X = A * X + E * X * M :=
  rfl

/-- Evaluating `semiGenSylvesterMap 0 E M` at `X` yields `E * X * M`. -/
theorem semiGenSylvesterMap_zero_left (E : Matrix n n R) (M : Matrix r r R) (X : Matrix n r R) :
    semiGenSylvesterMap (0 : Matrix n n R) E M X = E * X * M := by
  simp [semiGenSylvesterMap_apply]

/-- Evaluating `semiGenSylvesterMap A 0 M` at `X` yields `A * X`. -/
theorem semiGenSylvesterMap_zero_mid (A : Matrix n n R) (M : Matrix r r R) (X : Matrix n r R) :
    semiGenSylvesterMap A (0 : Matrix n n R) M X = A * X := by
  simp [semiGenSylvesterMap_apply]

/-- Evaluating `semiGenSylvesterMap A E 0` at `X` yields `A * X`. -/
theorem semiGenSylvesterMap_zero_right (A E : Matrix n n R) (X : Matrix n r R) :
    semiGenSylvesterMap A E (0 : Matrix r r R) X = A * X := by
  simp [semiGenSylvesterMap_apply]

/-- Right-multiplying `semiGenSylvesterMap A E M X` by `Q` gives
`A * (X * Q) + E * (X * Q) * S` whenever `M * Q = Q * S`. -/
theorem semiGenSylvesterMap_mul_right (A E : Matrix n n R) {M Q S : Matrix r r R}
    (hMQ : M * Q = Q * S) (X : Matrix n r R) :
    semiGenSylvesterMap A E M X * Q = semiGenSylvesterMap A E S (X * Q) := by
  simp only [semiGenSylvesterMap_apply, Matrix.add_mul, Matrix.mul_assoc, hMQ]

end SemiGenSylvesterOp

section UnitaryReduction

variable {n r R : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]

/-- **Unitary right-transformation covariance**: if `Q` satisfies `Q * Qᴴ = 1`, `Qᴴ * Q = 1`, and
`M = Q * S * Qᴴ`, then `A * X + E * X * M + F = 0` holds if and only if `X̃ = X * Q` solves
`A * X̃ + E * X̃ * S + F * Q = 0`. -/
theorem semiGenSylvester_eq_zero_iff_mul_unitary (A E : Matrix n n R) {M Q S : Matrix r r R}
    (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1) (hM : M = Q * S * Qᴴ)
    (X F : Matrix n r R) :
    A * X + E * X * M + F = 0 ↔ A * (X * Q) + E * (X * Q) * S + F * Q = 0 := by
  have hMQ : M * Q = Q * S := by
    rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, hQ'Q, Matrix.mul_one]
  constructor
  · intro h
    calc
      A * (X * Q) + E * (X * Q) * S + F * Q
          = (A * X + E * X * M + F) * Q := by
            simp only [Matrix.add_mul, Matrix.mul_assoc, hMQ]
      _ = (0 : Matrix n r R) * Q := by rw [h]
      _ = 0 := Matrix.zero_mul Q
  · intro h
    have hSQ' : S * Qᴴ = Qᴴ * M := by
      rw [hM, ← Matrix.mul_assoc Qᴴ, ← Matrix.mul_assoc Qᴴ, hQ'Q, Matrix.one_mul]
    calc
      A * X + E * X * M + F
          = A * (X * (Q * Qᴴ)) + E * (X * (Q * Qᴴ)) * M + F * (Q * Qᴴ) := by
            rw [hQQ, Matrix.mul_one, Matrix.mul_one]
      _ = (A * (X * Q) + E * (X * Q) * S + F * Q) * Qᴴ := by
            simp only [Matrix.add_mul, Matrix.mul_assoc, hSQ']
      _ = (0 : Matrix n r R) * Qᴴ := by rw [h]
      _ = 0 := Matrix.zero_mul Qᴴ

end UnitaryReduction

/-! ### 2. Upper-Triangular Column Decoupling and Recursive Back-Substitution Solver -/

section TriangularCols

variable {n : Type*} {r : ℕ} {R : Type*} [CommRing R]

private lemma mul_col_eq_sum (M : Matrix n (Fin r) R) (S : Matrix (Fin r) (Fin r) R) (j : Fin r) :
    (M * S).col j = ∑ i : Fin r, S i j • M.col i := by
  ext k
  simp only [col_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (M k i) (S i j)

private lemma mul_col_eq_sum_lt_add_diag (M : Matrix n (Fin r) R) {S : Matrix (Fin r) (Fin r) R}
    (hS : S.IsUpperTriangular) (j : Fin r) :
    (M * S).col j = S j j • M.col j + ∑ i : Fin r with i < j, S i j • M.col i := by
  rw [mul_col_eq_sum]
  have hzero : ∀ i : Fin r, ¬ i ≤ j → S i j • M.col i = 0 := fun i hi ↦ by
    have hlt : j < i := not_le.mp hi
    rw [hS hlt, zero_smul]
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin r ↦ i ≤ j) fun i _ hne ↦ by
    by_contra hnot; exact hne (hzero i hnot)]
  have hpart : Finset.univ.filter (fun i : Fin r ↦ i ≤ j) =
      insert j (Finset.univ.filter (fun i : Fin r ↦ i < j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  rw [hpart, Finset.sum_insert (by simp)]

private lemma col_mul_eq_mulVec [Fintype n] (A : Matrix n n R) (X : Matrix n (Fin r) R)
    (j : Fin r) : (A * X).col j = A *ᵥ X.col j := by
  ext k; simp [col_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- **Upper-triangular column decoupling**: when `S : Matrix (Fin r) (Fin r) R` is upper
triangular, `A * X + E * X * S + F = 0` holds if and only if every column `j : Fin r` satisfies
`(A + S j j • E) *ᵥ X.col j = -F.col j - E *ᵥ ∑ i ∈ univ.filter (· < j), S i j • X.col i`. -/
theorem semiGenSylvester_eq_zero_iff_cols [Fintype n] (A E : Matrix n n R)
    {S : Matrix (Fin r) (Fin r) R} (hS : S.IsUpperTriangular) (X F : Matrix n (Fin r) R) :
    A * X + E * X * S + F = 0 ↔
      ∀ j : Fin r,
        (A + S j j • E) *ᵥ X.col j =
          -F.col j - E *ᵥ (∑ i : Fin r with i < j, S i j • X.col i) := by
  have hcol : ∀ j : Fin r,
      (A * X + E * X * S + F).col j =
        (A + S j j • E) *ᵥ X.col j + E *ᵥ (∑ i : Fin r with i < j, S i j • X.col i) + F.col j := by
    intro j
    have hEXS : (E * X * S).col j =
        (S j j • E) *ᵥ X.col j + E *ᵥ (∑ i : Fin r with i < j, S i j • X.col i) := by
      rw [Matrix.mul_assoc, col_mul_eq_mulVec, mul_col_eq_sum_lt_add_diag X hS j,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec]
    ext k
    have hEXSk := congrFun hEXS k
    have hAXk := congrFun (col_mul_eq_mulVec A X j) k
    simp only [col_apply, Matrix.add_apply, Pi.add_apply] at hEXSk hAXk ⊢
    rw [hEXSk, hAXk, Matrix.add_mulVec, Pi.add_apply]
    ring
  constructor
  · intro h j
    have hj : (A * X + E * X * S + F).col j = 0 := by rw [h]; rfl
    rw [hcol j] at hj
    ext k
    have hjk := congrFun hj k
    simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at hjk ⊢
    linear_combination hjk
  · intro h
    ext k j
    change (A * X + E * X * S + F).col j k = 0
    rw [hcol j, h j]
    simp

end TriangularCols

section TriangularSolver

variable {n : Type*} {r : ℕ} {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Recursive column solver `X̃.col j` for the upper-triangular semi-generalized Sylvester equation
`A * X̃ + E * X̃ * S + F̃ = 0`, computed by forward column substitution on `j : Fin r`. -/
@[expose] noncomputable def semiGenSylvesterTriCol (A E : Matrix n n R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n (Fin r) R) : (j : Fin r) → (n → R)
  | j =>
    (A + S j j • E)⁻¹ *ᵥ
      (-F.col j - E *ᵥ ∑ i ∈ (Finset.univ.filter (fun i : Fin r ↦ i < j)).attach,
        S i.val j • semiGenSylvesterTriCol A E S F i.val)
termination_by j => j.val
decreasing_by
  exact (Finset.mem_filter.mp i.property).2

/-- Definitional recurrence equation for `Matrix.semiGenSylvesterTriCol`. -/
theorem semiGenSylvesterTriCol_eq (A E : Matrix n n R) (S : Matrix (Fin r) (Fin r) R)
    (F : Matrix n (Fin r) R) (j : Fin r) :
    semiGenSylvesterTriCol A E S F j =
      (A + S j j • E)⁻¹ *ᵥ
        (-F.col j - E *ᵥ ∑ i : Fin r with i < j,
          S i j • semiGenSylvesterTriCol A E S F i) := by
  rw [semiGenSylvesterTriCol]
  dsimp only
  congr 3
  exact Finset.sum_attach _ (fun i : Fin r ↦ S i j • semiGenSylvesterTriCol A E S F i)

/-- Matrix assembled from the recursive column solver `Matrix.semiGenSylvesterTriCol`. -/
@[expose] noncomputable def semiGenSylvesterTriSolve (A E : Matrix n n R)
    (S : Matrix (Fin r) (Fin r) R) (F : Matrix n (Fin r) R) : Matrix n (Fin r) R :=
  Matrix.of fun k j ↦ semiGenSylvesterTriCol A E S F j k

/-- Definitional expansion of `Matrix.semiGenSylvesterTriSolve`. -/
theorem semiGenSylvesterTriSolve_def (A E : Matrix n n R) (S : Matrix (Fin r) (Fin r) R)
    (F : Matrix n (Fin r) R) :
    semiGenSylvesterTriSolve A E S F =
      Matrix.of fun k j ↦ semiGenSylvesterTriCol A E S F j k :=
  rfl

/-- Column `j` of `Matrix.semiGenSylvesterTriSolve A E S F` equals
`Matrix.semiGenSylvesterTriCol A E S F j`. -/
@[simp, grind =]
theorem col_semiGenSylvesterTriSolve (A E : Matrix n n R) (S : Matrix (Fin r) (Fin r) R)
    (F : Matrix n (Fin r) R) (j : Fin r) :
    (semiGenSylvesterTriSolve A E S F).col j = semiGenSylvesterTriCol A E S F j :=
  rfl

/-- Entry `(k, j)` of `Matrix.semiGenSylvesterTriSolve A E S F`. -/
@[simp, grind =]
theorem semiGenSylvesterTriSolve_apply (A E : Matrix n n R) (S : Matrix (Fin r) (Fin r) R)
    (F : Matrix n (Fin r) R) (k : n) (j : Fin r) :
    semiGenSylvesterTriSolve A E S F k j = semiGenSylvesterTriCol A E S F j k :=
  rfl

/-- **Correctness of the triangular semi-generalized Sylvester solver**: if `S` is upper triangular
and every shifted pencil `A + S j j • E` is a unit, then `semiGenSylvesterTriSolve A E S F` solves
`A * X + E * X * S + F = 0`. -/
theorem semiGenSylvesterTriSolve_spec (A E : Matrix n n R) {S : Matrix (Fin r) (Fin r) R}
    (hS : S.IsUpperTriangular) (hunit : ∀ j : Fin r, IsUnit (A + S j j • E))
    (F : Matrix n (Fin r) R) :
    A * semiGenSylvesterTriSolve A E S F + E * semiGenSylvesterTriSolve A E S F * S + F = 0 := by
  rw [semiGenSylvester_eq_zero_iff_cols A E hS]
  intro j
  rw [col_semiGenSylvesterTriSolve, semiGenSylvesterTriCol_eq, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hunit j)), one_mulVec]
  rfl

/-- **Uniqueness of the triangular semi-generalized Sylvester solver**: if `S` is upper triangular
and every shifted pencil `A + S j j • E` is a unit, any solution of `A * X + E * X * S + F = 0`
equals `semiGenSylvesterTriSolve A E S F`. -/
theorem eq_semiGenSylvesterTriSolve_of_eq_zero (A E : Matrix n n R) {S : Matrix (Fin r) (Fin r) R}
    (hS : S.IsUpperTriangular) (hunit : ∀ j : Fin r, IsUnit (A + S j j • E))
    {X F : Matrix n (Fin r) R} (hX : A * X + E * X * S + F = 0) :
    X = semiGenSylvesterTriSolve A E S F := by
  have hcols := (semiGenSylvester_eq_zero_iff_cols A E hS X F).mp hX
  have hcol_eq : ∀ m : ℕ, ∀ (hm : m < r),
      X.col ⟨m, hm⟩ = semiGenSylvesterTriCol A E S F ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let j : Fin r := ⟨m, hm⟩
      have hsum : (∑ i : Fin r with i < j, S i j • X.col i) =
          ∑ i : Fin r with i < j, S i j • semiGenSylvesterTriCol A E S F i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : i.val < m := (Finset.mem_filter.mp hi).2
        have hih := ih i.val hilt i.isLt
        simpa using congrArg (S i j • ·) hih
      have hj := hcols j
      rw [hsum] at hj
      calc
        X.col j = (A + S j j • E)⁻¹ *ᵥ ((A + S j j • E) *ᵥ X.col j) := by
          rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hunit j)),
            one_mulVec]
        _ = (A + S j j • E)⁻¹ *ᵥ
              (-F.col j - E *ᵥ ∑ i : Fin r with i < j,
                S i j • semiGenSylvesterTriCol A E S F i) := by
          rw [hj]
        _ = semiGenSylvesterTriCol A E S F j := (semiGenSylvesterTriCol_eq A E S F j).symm
  ext k j
  exact congrFun (hcol_eq j.val j.isLt) k

/-- **Unique solvability of the upper-triangular semi-generalized Sylvester equation**. -/
theorem existsUnique_semiGenSylvester_tri (A E : Matrix n n R) {S : Matrix (Fin r) (Fin r) R}
    (hS : S.IsUpperTriangular) (hunit : ∀ j : Fin r, IsUnit (A + S j j • E))
    (F : Matrix n (Fin r) R) :
    ∃! X : Matrix n (Fin r) R, A * X + E * X * S + F = 0 :=
  ⟨semiGenSylvesterTriSolve A E S F, semiGenSylvesterTriSolve_spec A E hS hunit F,
    fun _ hX ↦ eq_semiGenSylvesterTriSolve_of_eq_zero A E hS hunit hX⟩

end TriangularSolver

/-! ### 3. Schur-Reduced Semi-Generalized Sylvester Solver over Star Rings, `ℂ`, and `ℝ` -/

section SchurSolver

variable {n : Type*} {r : ℕ} {R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- **Schur-reduced semi-generalized Sylvester solver**: given a Schur factor `Q` and upper
triangular `S` for `M = Q * S * Qᴴ`, solves `A * X̃ + E * X̃ * S + F * Q = 0` by column
back-substitution and recovers `X = X̃ * Qᴴ`. -/
@[expose] noncomputable def semiGenSylvesterSchurSolve (A E : Matrix n n R)
    (Q S : Matrix (Fin r) (Fin r) R) (F : Matrix n (Fin r) R) : Matrix n (Fin r) R :=
  semiGenSylvesterTriSolve A E S (F * Q) * Qᴴ

/-- Definitional expansion of `Matrix.semiGenSylvesterSchurSolve`. -/
theorem semiGenSylvesterSchurSolve_def (A E : Matrix n n R) (Q S : Matrix (Fin r) (Fin r) R)
    (F : Matrix n (Fin r) R) :
    semiGenSylvesterSchurSolve A E Q S F = semiGenSylvesterTriSolve A E S (F * Q) * Qᴴ :=
  rfl

/-- **Correctness of the Schur semi-generalized Sylvester solver** (Bartels–Stewart /
Sorensen–Antoulas–Benner–Köhler–Saak): if `Q * Qᴴ = 1`, `Qᴴ * Q = 1`, `M = Q * S * Qᴴ` with `S`
upper triangular, and every shifted pencil `A + S j j • E` is invertible, then
`semiGenSylvesterSchurSolve A E Q S F` solves `A * X + E * X * M + F = 0`. -/
theorem semiGenSylvesterSchurSolve_spec (A E : Matrix n n R) {M Q S : Matrix (Fin r) (Fin r) R}
    (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1) (hM : M = Q * S * Qᴴ)
    (hS : S.IsUpperTriangular) (hunit : ∀ j : Fin r, IsUnit (A + S j j • E))
    (F : Matrix n (Fin r) R) :
    A * semiGenSylvesterSchurSolve A E Q S F +
      E * semiGenSylvesterSchurSolve A E Q S F * M + F = 0 := by
  rw [semiGenSylvester_eq_zero_iff_mul_unitary A E hQQ hQ'Q hM]
  have hmul : semiGenSylvesterSchurSolve A E Q S F * Q =
      semiGenSylvesterTriSolve A E S (F * Q) := by
    rw [semiGenSylvesterSchurSolve_def, Matrix.mul_assoc, hQ'Q, Matrix.mul_one]
  rw [hmul]
  exact semiGenSylvesterTriSolve_spec A E hS hunit (F * Q)

/-- **Uniqueness of the Schur semi-generalized Sylvester solver**. -/
theorem eq_semiGenSylvesterSchurSolve_of_eq_zero (A E : Matrix n n R)
    {M Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hM : M = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hunit : ∀ j : Fin r, IsUnit (A + S j j • E)) {X F : Matrix n (Fin r) R}
    (hX : A * X + E * X * M + F = 0) :
    X = semiGenSylvesterSchurSolve A E Q S F := by
  have hXQ : A * (X * Q) + E * (X * Q) * S + F * Q = 0 :=
    (semiGenSylvester_eq_zero_iff_mul_unitary A E hQQ hQ'Q hM X F).mp hX
  have htri : X * Q = semiGenSylvesterTriSolve A E S (F * Q) :=
    eq_semiGenSylvesterTriSolve_of_eq_zero A E hS hunit hXQ
  rw [semiGenSylvesterSchurSolve_def, ← htri, Matrix.mul_assoc, hQQ, Matrix.mul_one]

/-- **Unique solvability of `A * X + E * X * M + F = 0` from a Schur decomposition**. -/
theorem existsUnique_semiGenSylvester_of_schur (A E : Matrix n n R)
    {M Q S : Matrix (Fin r) (Fin r) R} (hQQ : Q * Qᴴ = 1) (hQ'Q : Qᴴ * Q = 1)
    (hM : M = Q * S * Qᴴ) (hS : S.IsUpperTriangular)
    (hunit : ∀ j : Fin r, IsUnit (A + S j j • E)) (F : Matrix n (Fin r) R) :
    ∃! X : Matrix n (Fin r) R, A * X + E * X * M + F = 0 :=
  ⟨semiGenSylvesterSchurSolve A E Q S F,
    semiGenSylvesterSchurSolve_spec A E hQQ hQ'Q hM hS hunit F,
    fun _ hX ↦ eq_semiGenSylvesterSchurSolve_of_eq_zero A E hQQ hQ'Q hM hS hunit hX⟩

end SchurSolver

section ComplexAndRealSchur

variable {n : Type*} {r : ℕ} [Fintype n] [DecidableEq n]

private lemma map_semiGenSylvester {m k R S : Type*} [Fintype m] [Fintype k]
    [CommRing R] [CommRing S] (f : R →+* S)
    (A E : Matrix m m R) (M : Matrix k k R) (X F : Matrix m k R) :
    (A * X + E * X * M + F).map f =
      A.map f * X.map f + E.map f * X.map f * M.map f + F.map f := by
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul]

private lemma map_conj_ofReal {m k : Type*} (P : Matrix m k ℝ) :
    (P.map Complex.ofReal).map (starRingEnd ℂ) = P.map Complex.ofReal := by
  ext i j
  simp

/-- **Complex unique solvability via Schur triangularization**: over `ℂ`, if `A + μ • E` is
nonsingular for every root `μ` of `M.charpoly`, then `A * X + E * X * M + F = 0` admits a unique
solution for every right-hand side `F`. -/
theorem existsUnique_semiGenSylvester_complex (A E : Matrix n n ℂ) (M : Matrix (Fin r) (Fin r) ℂ)
    (hspec : ∀ μ : ℂ, M.charpoly.eval μ = 0 → (A + μ • E).det ≠ 0)
    (F : Matrix n (Fin r) ℂ) :
    ∃! X : Matrix n (Fin r) ℂ, A * X + E * X * M + F = 0 := by
  obtain ⟨Q, hQ, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular M
  set S : Matrix (Fin r) (Fin r) ℂ := star Q * M * Q
  have hQQ : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQ'Q : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hM : M = Q * S * Qᴴ := by
    simp only [S, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [hQQ, Matrix.mul_one, ← Matrix.mul_assoc Q, hQQ, Matrix.one_mul]
  have hunit : ∀ j : Fin r, IsUnit (A + S j j • E) := fun j ↦ by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply hspec (S j j)
    rw [charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hQ htri, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [S])
  exact existsUnique_semiGenSylvester_of_schur A E hQQ hQ'Q hM htri hunit F

/-- **Real unique solvability via complex Schur triangularization and conjugate invariance**: over
`ℝ`, if `(A.map Complex.ofReal + μ • E.map Complex.ofReal).det ≠ 0` for every complex root `μ` of
`(M.map Complex.ofReal).charpoly`, then `A * X + E * X * M + F = 0` admits a unique real solution
for every `F : Matrix n (Fin r) ℝ`. -/
theorem existsUnique_semiGenSylvester_real (A E : Matrix n n ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (hspec : ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 →
      (A.map Complex.ofReal + μ • E.map Complex.ofReal).det ≠ 0)
    (F : Matrix n (Fin r) ℝ) :
    ∃! X : Matrix n (Fin r) ℝ, A * X + E * X * M + F = 0 := by
  let Aℂ := A.map Complex.ofReal
  let Eℂ := E.map Complex.ofReal
  let Mℂ := M.map Complex.ofReal
  let Fℂ := F.map Complex.ofReal
  obtain ⟨Z, hZ, hZuniq⟩ := existsUnique_semiGenSylvester_complex Aℂ Eℂ Mℂ hspec Fℂ
  have hZbar : Aℂ * Z.map (starRingEnd ℂ) + Eℂ * Z.map (starRingEnd ℂ) * Mℂ + Fℂ = 0 := by
    have hconj := congrArg (Matrix.map · (starRingEnd ℂ)) hZ
    rw [map_semiGenSylvester (starRingEnd ℂ), Matrix.map_zero (starRingEnd ℂ) (map_zero _),
      map_conj_ofReal A, map_conj_ofReal E, map_conj_ofReal M, map_conj_ofReal F] at hconj
    exact hconj
  have hZreal : Z.map (starRingEnd ℂ) = Z := hZuniq _ hZbar
  let X : Matrix n (Fin r) ℝ := Z.map Complex.re
  have hXmap : X.map Complex.ofReal = Z := by
    ext i j
    have hij := congrFun (congrFun hZreal i) j
    simp only [Matrix.map_apply] at hij ⊢
    exact Complex.conj_eq_iff_re.mp hij
  have hXsol : A * X + E * X * M + F = 0 := by
    have hlift : (A * X + E * X * M + F).map Complex.ofReal = 0 :=
      (map_semiGenSylvester Complex.ofRealHom A E M X F).trans <| by
        change Aℂ * X.map Complex.ofReal + Eℂ * X.map Complex.ofReal * Mℂ + Fℂ = 0
        rw [hXmap]
        exact hZ
    ext i j
    exact Complex.ofReal_injective (by simpa using congrFun (congrFun hlift i) j)
  refine ⟨X, hXsol, fun Y hY ↦ ?_⟩
  have hYlift : Aℂ * Y.map Complex.ofReal + Eℂ * Y.map Complex.ofReal * Mℂ + Fℂ = 0 :=
    (map_semiGenSylvester Complex.ofRealHom A E M Y F).symm.trans
      (by rw [hY, Matrix.map_zero Complex.ofRealHom (map_zero _)])
  have hYZ : Y.map Complex.ofReal = Z := hZuniq _ hYlift
  ext i j
  exact Complex.ofReal_injective (by
    simpa only [Matrix.map_apply] using congrFun (congrFun (hYZ.trans hXmap.symm) i) j)

end ComplexAndRealSchur

/-! ### 4. Index-1 Descriptor Saddle-Point Lifting Equivalence -/

section Index1SaddleDef

variable {n₁ n₂ R : Type*} [CommRing R]

/-- The shifted `2 × 2` block saddle-point matrix
`fromBlocks (J₁ + s • E₁) J₂ J₃ J₄` associated with an index-1 descriptor system
`(E₁, J₁, J₂, J₃, J₄)` at shift `s`. -/
@[expose] def index1SaddleMatrix (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R) (s : R) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R :=
  fromBlocks (J₁ + s • E₁) J₂ J₃ J₄

/-- Definitional expansion of `Matrix.index1SaddleMatrix`. -/
theorem index1SaddleMatrix_def (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R) (s : R) :
    index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s = fromBlocks (J₁ + s • E₁) J₂ J₃ J₄ :=
  rfl

/-- At shift `s = 0`, `Matrix.index1SaddleMatrix` reduces to `fromBlocks J₁ J₂ J₃ J₄`. -/
@[simp, grind =]
theorem index1SaddleMatrix_zero (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) (J₄ : Matrix n₂ n₂ R) :
    index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ 0 = fromBlocks J₁ J₂ J₃ J₄ := by
  simp [index1SaddleMatrix_def]

end Index1SaddleDef

section Index1SaddleMulVec

variable {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]

private lemma sum_elim_eq_sum_elim_iff {α β γ : Type*} (f₁ f₂ : α → γ) (g₁ g₂ : β → γ) :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ := by
  constructor
  · intro h
    exact ⟨funext fun a ↦ congrFun h (Sum.inl a), funext fun b ↦ congrFun h (Sum.inr b)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **General index-1 saddle-point lifting equivalence**: assuming `J₄` is a unit, the block system
`index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s *ᵥ Sum.elim x γ = Sum.elim f g` holds if and only if
`((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) *ᵥ x = f - J₂ *ᵥ (J₄⁻¹ *ᵥ g)` and
`γ = J₄⁻¹ *ᵥ (g - J₃ *ᵥ x)`. -/
theorem index1SaddleMatrix_mulVec_iff (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄) (s : R)
    (x : n₁ → R) (γ : n₂ → R) (f : n₁ → R) (g : n₂ → R) :
    index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s *ᵥ Sum.elim x γ = Sum.elim f g ↔
      ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) *ᵥ x = f - J₂ *ᵥ (J₄⁻¹ *ᵥ g) ∧
        γ = J₄⁻¹ *ᵥ (g - J₃ *ᵥ x) := by
  have hJ₄_det : IsUnit J₄.det := (isUnit_iff_isUnit_det J₄).mp hJ₄
  have hmul_inv : J₄ * J₄⁻¹ = 1 := Matrix.mul_nonsing_inv J₄ hJ₄_det
  have hinv_mul : J₄⁻¹ * J₄ = 1 := Matrix.nonsing_inv_mul J₄ hJ₄_det
  rw [index1SaddleMatrix_def, fromBlocks_mulVec, sum_elim_eq_sum_elim_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsimp : ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) *ᵥ x =
      (J₁ + s • E₁) *ᵥ x - (J₂ * J₄⁻¹ * J₃) *ᵥ x := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec]
    ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have htriple : J₂ *ᵥ (J₄⁻¹ *ᵥ (J₃ *ᵥ x)) = (J₂ * J₄⁻¹ * J₃) *ᵥ x := by
    rw [Matrix.mul_assoc J₂ J₄⁻¹ J₃, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    have hγ : γ = J₄⁻¹ *ᵥ (g - J₃ *ᵥ x) := by
      have h2' : J₄ *ᵥ γ = g - J₃ *ᵥ x := eq_sub_of_add_eq' h2
      rw [← h2', mulVec_mulVec, hinv_mul, one_mulVec]
    refine ⟨?_, hγ⟩
    rw [hγ, Matrix.mulVec_sub, Matrix.mulVec_sub, htriple] at h1
    rw [hsimp]
    ext k
    have hk := congrFun h1 k
    simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
    linear_combination hk
  · rintro ⟨hx, hγ⟩
    refine ⟨?_, ?_⟩
    · rw [hsimp] at hx
      rw [hγ, Matrix.mulVec_sub, Matrix.mulVec_sub, htriple]
      ext k
      have hk := congrFun hx k
      simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
      linear_combination hk
    · rw [hγ, mulVec_mulVec, hmul_inv, one_mulVec, add_sub_cancel]

/-- **Sparse saddle-point lifting for homogeneous algebraic equations**: assuming `J₄` is a unit,
`index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s *ᵥ Sum.elim x γ = Sum.elim f 0` holds if and only if
`((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) *ᵥ x = f` and `γ = -(J₄⁻¹ *ᵥ (J₃ *ᵥ x))`. -/
theorem index1SaddleMatrix_mulVec_zero_iff (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄) (s : R)
    (x : n₁ → R) (γ : n₂ → R) (f : n₁ → R) :
    index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s *ᵥ Sum.elim x γ = Sum.elim f 0 ↔
      ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) *ᵥ x = f ∧ γ = -(J₄⁻¹ *ᵥ (J₃ *ᵥ x)) := by
  rw [index1SaddleMatrix_mulVec_iff E₁ J₁ J₂ J₃ hJ₄ s x γ f 0]
  simp only [mulVec_zero, sub_zero, zero_sub, mulVec_neg]

end Index1SaddleMulVec

section Index1SaddleDet

variable {n₁ n₂ R : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]

/-- **Schur determinant factorization for the index-1 saddle-point matrix**: when `J₄` is a unit,
`(index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s).det = J₄.det * ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁).det`. -/
theorem det_index1SaddleMatrix (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄) (s : R) :
    (index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s).det =
      J₄.det * ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁).det := by
  let _ : Invertible J₄ := hJ₄.invertible
  have hinv : (⅟J₄ : Matrix n₂ n₂ R) = J₄⁻¹ := by
    rw [Matrix.invOf_eq_nonsing_inv]
  rw [index1SaddleMatrix_def, det_fromBlocks₂₂, hinv]
  congr 1
  congr 1
  abel

/-- **Invertibility equivalence for the index-1 saddle-point matrix**: when `J₄` is a unit,
`index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s` is a unit if and only if the dense Schur-complement shifted
matrix `(J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁` is a unit. -/
theorem isUnit_index1SaddleMatrix_iff (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄) (s : R) :
    IsUnit (index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s) ↔
      IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det,
    det_index1SaddleMatrix E₁ J₁ J₂ J₃ hJ₄ s, IsUnit.mul_iff]
  exact and_iff_right ((isUnit_iff_isUnit_det J₄).mp hJ₄)

/-- **Upper-block inverse recovery**: when `J₄` and `(J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁` are units,
restricting `(index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s)⁻¹ *ᵥ Sum.elim f 0` to `Sum.inl` recovers
`((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁)⁻¹ *ᵥ f`. -/
theorem inv_index1SaddleMatrix_mulVec_inl (E₁ J₁ : Matrix n₁ n₁ R) (J₂ : Matrix n₁ n₂ R)
    (J₃ : Matrix n₂ n₁ R) {J₄ : Matrix n₂ n₂ R} (hJ₄ : IsUnit J₄) (s : R)
    (hshift : IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁)) (f : n₁ → R) :
    (fun i ↦ ((index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s)⁻¹ *ᵥ Sum.elim f 0) (Sum.inl i)) =
      ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁)⁻¹ *ᵥ f := by
  set K := index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ s
  have hK : IsUnit K := (isUnit_index1SaddleMatrix_iff E₁ J₁ J₂ J₃ hJ₄ s).mpr hshift
  set v := K⁻¹ *ᵥ Sum.elim f 0
  have hv_eq : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
    ext z; cases z <;> rfl
  have hKv : K *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = Sum.elim f 0 := by
    rw [hv_eq, mulVec_mulVec, Matrix.mul_nonsing_inv K ((isUnit_iff_isUnit_det K).mp hK),
      one_mulVec]
  have hmain := ((index1SaddleMatrix_mulVec_zero_iff E₁ J₁ J₂ J₃ hJ₄ s
    (v ∘ Sum.inl) (v ∘ Sum.inr) f).mp hKv).1
  calc
    (fun i ↦ v (Sum.inl i)) = v ∘ Sum.inl := rfl
    _ = ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁)⁻¹ *ᵥ
          (((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁) *ᵥ (v ∘ Sum.inl)) := by
      rw [mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hshift), one_mulVec]
    _ = ((J₁ - J₂ * J₄⁻¹ * J₃) + s • E₁)⁻¹ *ᵥ f := by rw [hmain]

end Index1SaddleDet

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for the upper-triangular and Schur semi-generalized
Sylvester solver over `ℝ`: with non-identity `E = diag(2, 1)`, `A = diag(-2, -3)`, upper-triangular
non-diagonal `S = !![-1, 1; 0, -2]`, and `F = !![4, -2; 0, 5]`, both shifted pencils are invertible
and the unique solution is `X = 1`. -/
theorem semiGenSylvester_fin2_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, -3]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -2 else 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 4 else if i = 0 ∧ j = 1 then -2 else if i = 1 ∧ j = 1 then 5 else 0
    S.IsUpperTriangular ∧
      (∀ j : Fin 2, IsUnit (A + S j j • E)) ∧
      semiGenSylvesterTriSolve A E S F = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      A * (1 : Matrix (Fin 2) (Fin 2) ℝ) + E * (1 : Matrix (Fin 2) (Fin 2) ℝ) * S + F = 0 := by
  intro E A S F
  have hS : S.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    fin_cases i <;> fin_cases j <;> simp_all [S]
  have hunit : ∀ j : Fin 2, IsUnit (A + S j j • E) := fun j ↦ by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    fin_cases j <;> norm_num [A, E, S]
  have hsol : A * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      E * (1 : Matrix (Fin 2) (Fin 2) ℝ) * S + F = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, E, S, F, Matrix.mul_apply, Fin.sum_univ_two]
  have htri : semiGenSylvesterTriSolve A E S F = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (eq_semiGenSylvesterTriSolve_of_eq_zero A E hS hunit hsol).symm
  exact ⟨hS, hunit, htri, hsol⟩

/-- Concrete `Fin 2 ⊕ Fin 1` non-vacuity witness for index-1 saddle-point lifting over `ℝ`:
`E₁ = 1`, `J₁ = diag(-1, -2)`, `J₂ = ![1, 0]ᵀ`, `J₃ = ![1, 0]`, `J₄ = 1`, `s = -1`, showing
invertibility of both the dense Schur-complement shifted matrix and the lifted `3 × 3` saddle-point
matrix, and exact upper-block solution recovery. -/
theorem index1Saddle_fin2_witness :
    let E₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, -2]
    let J₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let J₃ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let J₄ : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit J₄ ∧
      IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁) ∧
      IsUnit (index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ (-1)) ∧
      (fun i ↦ ((index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ (-1))⁻¹ *ᵥ
        Sum.elim ![3, 6] 0) (Sum.inl i)) = ![-1, -2] := by
  intro E₁ J₁ J₂ J₃ J₄
  have hJ₄ : IsUnit J₄ := isUnit_one
  have hA : (J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁ = diagonal ![-3, -3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E₁, J₁, J₂, J₃, J₄, Matrix.mul_apply]
  have hshift : IsUnit ((J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁) := by
    rw [hA, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    norm_num
  have hK : IsUnit (index1SaddleMatrix E₁ J₁ J₂ J₃ J₄ (-1)) :=
    (isUnit_index1SaddleMatrix_iff E₁ J₁ J₂ J₃ hJ₄ (-1)).mpr hshift
  refine ⟨hJ₄, hshift, hK, ?_⟩
  rw [inv_index1SaddleMatrix_mulVec_inl E₁ J₁ J₂ J₃ hJ₄ (-1) hshift ![3, 6]]
  have hcheck : ((J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁) *ᵥ ![-1, -2] = ![3, 6] := by
    rw [hA]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  calc
    ((J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁)⁻¹ *ᵥ ![3, 6]
        = ((J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁)⁻¹ *ᵥ
            (((J₁ - J₂ * J₄⁻¹ * J₃) + (-1 : ℝ) • E₁) *ᵥ ![-1, -2]) := by
          rw [hcheck]
    _ = ![-1, -2] := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hshift), one_mulVec]

/-- Sharpness witness on `Fin 2`: when a diagonal entry `S 0 0 = 1` of upper-triangular `S` cancels
an eigenvalue `-1` of `(A, E)`, `A + S 0 0 • E` is not a unit and the homogeneous equation
`A * X + E * X * S = 0` admits a nonzero solution `X = single 0 0 1`. -/
theorem semiGenSylvester_singular_shift_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, -2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    let X : Matrix (Fin 2) (Fin 2) ℝ := single 0 0 1
    S.IsUpperTriangular ∧ ¬ IsUnit (A + S 0 0 • E) ∧ X ≠ 0 ∧ A * X + E * X * S = 0 := by
  intro E A S X
  refine ⟨fun i j hij ↦ by change j < i at hij; fin_cases i <;> fin_cases j <;> simp_all [S],
    ?_, ?_, ?_⟩
  · intro hu
    have hd : (A + S 0 0 • E).det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)
    rw [det_fin_two] at hd
    norm_num [A, E, S] at hd
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [X] at h00
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, E, S, X, Matrix.mul_apply, Fin.sum_univ_two]

end Witnesses

end Matrix
