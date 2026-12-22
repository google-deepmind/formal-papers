/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.PencilInertia
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import PaperLib.Analysis.Matrix.CongruenceDiag
import TauCeti.Analysis.Matrix.Hermitian.Signature.Basic

/-!
# Indefinite Matrix Pencils, Normalized Signature Diagonalization, and Trace Minimization

This module develops the spectral theory and variational trace characterization of real symmetric
indefinite matrix pencils $(A, J_{n,d})$, where $A \in M_{(n+d) \times (n+d)}(\mathbb{R})$ is
symmetric positive (semi)definite and
$$J_{n,d} \coloneqq \mathrm{diag}(I_n, -I_d)
  \in M_{(\mathrm{Fin}\,n \oplus \mathrm{Fin}\,d) \times (\mathrm{Fin}\,n \oplus \mathrm{Fin}\,d)}
    (\mathbb{R})$$
is the canonical indefinite signature matrix (`Matrix.indefiniteSignature`):

1. **Indefinite signature matrix `Matrix.indefiniteSignature`**: block definition
   `Matrix.fromBlocks 1 0 0 (-1)`, entrywise `@[simp, grind =]` evaluation lemmas, symmetry and
   Hermiticity, involution `J_{n,d}^2 = 1`, unit determinant, and split quadratic form
   $x^{\top} J_{n,d} x = \sum_{i < n} x_{\mathrm{inl}(i)}^2 - \sum_{j < d} x_{\mathrm{inr}(j)}^2$.
2. **Simultaneous and $J_{n,d}$-normalized congruence diagonalization**: simultaneous congruence of
   a positive-definite matrix $A$ and a nonsingular symmetric matrix $B$, and—via Sylvester's law
   of inertia (`Matrix.IsHermitian.signature_congr`)—existence of an invertible $J_{n,d}$-orthogonal
   matrix $V$ ($V^{\top} J_{n,d} V = J_{n,d}$) diagonalizing $A > 0$ to
   $V^{\top} A V = \mathrm{diag}(|\lambda_1|, \dots, |\lambda_{n+d}|)$ with $n$ positive
   generalized eigenvalues and $d$ negative generalized eigenvalues satisfying
   $A v_k = \lambda_k J_{n,d} v_k$.
3. **Sorted generalized eigenvalues and Kovač-Striko–Veselić trace minimization**: sorted pencil
   eigenvalues `Matrix.indefinitePencilEigenvalues₀` defined from the symmetric congruence
   $A^{1/2} J_{n,d} A^{1/2}$, characteristic polynomial invariance
   $\det(t I - J_{n,d} A) = \det(t I - A^{1/2} J_{n,d} A^{1/2})$, Courant–Fischer inertia sign
   separation ($\lambda_0 \ge \dots \ge \lambda_{n-1} \ge 0 \ge \lambda_n \ge \dots \ge
   \lambda_{n+d-1}$, strict when $A > 0$), and the Kovač-Striko–Veselić variational trace bound
   $$-\sum_{j < d} \lambda_{n + j}(A, J_{n,d}) \le \mathrm{tr}(X^{\top} A X)$$
   for all $X \in M_{(n+d) \times d}(\mathbb{R})$ with $X^{\top} J_{n,d} X = -I_d$, together with
   exact attainment by generalized eigenvectors.

## Main declarations

- `Matrix.PosDef.isSymm`: real positive-definite matrices are symmetric.
- `Matrix.indefiniteSignature`, `Matrix.indefiniteSignature_def`,
  `Matrix.indefiniteSignature_inl_inl`, `Matrix.indefiniteSignature_inl_inr`,
  `Matrix.indefiniteSignature_inr_inl`, `Matrix.indefiniteSignature_inr_inr`,
  `Matrix.isHermitian_indefiniteSignature`, `Matrix.isSymm_indefiniteSignature`,
  `Matrix.indefiniteSignature_mul_self`, `Matrix.isUnit_det_indefiniteSignature`,
  `Matrix.dotProduct_indefiniteSignature_mulVec`: canonical signature matrix $J_{n,d}$ and API.
- `Matrix.PosDef.exists_simultaneous_congruence_diag_of_isUnit`: simultaneous congruence
  diagonalization of an SPD matrix and a nonsingular symmetric matrix.
- `Matrix.PosDef.exists_indefiniteSignature_congruence_diag_pos`,
  `Matrix.PosDef.exists_indefiniteSignature_congruence_diag`: normalized $J_{n,d}$-orthogonal
  congruence diagonalization of an SPD matrix.
- `Matrix.indefinitePencilEigenvalues₀`, `Matrix.indefinitePencilEigenvalues₀_def`,
  `Matrix.indefinitePencilEigenvalues₀_antitone`, `Matrix.charpoly_indefiniteSignature_mul_eq`,
  `Matrix.indefinitePencilEigenvalues₀_nonneg`,
  `Matrix.indefinitePencilEigenvalues₀_nonpos`,
  `Matrix.PosDef.indefinitePencilEigenvalues₀_pos`,
  `Matrix.PosDef.indefinitePencilEigenvalues₀_neg`: sorted generalized eigenvalues, characteristic
  polynomial identity, and inertia sign separation.
- `Matrix.trace_transpose_mul_mul_ge_of_posSemidef`,
  `Matrix.trace_transpose_mul_mul_eq_of_eigenvectors`,
  `Matrix.PosDef.exists_eigenvectors_indefinitePencil`: Kovač-Striko–Veselić trace minimization and
  eigenvector attainment.

## References

* Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward
  Error*, arXiv:2605.09211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module (finrank)
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-- Every positive-definite matrix over a ring with trivial star involution is symmetric. -/
theorem PosDef.isSymm {ι R : Type*} [Ring R] [PartialOrder R] [StarRing R] [TrivialStar R]
    {M : Matrix ι ι R} (hM : M.PosDef) : M.IsSymm :=
  hM.isHermitian.isSymm

/-! ### 1. Canonical Indefinite Signature Matrix $J_{n,d}$ -/

section IndefiniteSignature

/-- The canonical indefinite signature matrix `J_{n,d} = diag(I_n, -I_d)` on `Fin n ⊕ Fin d`. -/
def indefiniteSignature (n d : ℕ) : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Definitional expansion of `Matrix.indefiniteSignature`. -/
theorem indefiniteSignature_def (n d : ℕ) :
    indefiniteSignature n d = Matrix.fromBlocks 1 0 0 (-1) :=
  rfl

@[simp, grind =]
theorem indefiniteSignature_inl_inl (n d : ℕ) (i j : Fin n) :
    indefiniteSignature n d (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [indefiniteSignature_def, Matrix.one_apply]

@[simp, grind =]
theorem indefiniteSignature_inl_inr (n d : ℕ) (i : Fin n) (j : Fin d) :
    indefiniteSignature n d (Sum.inl i) (Sum.inr j) = 0 := by
  simp [indefiniteSignature_def]

@[simp, grind =]
theorem indefiniteSignature_inr_inl (n d : ℕ) (i : Fin d) (j : Fin n) :
    indefiniteSignature n d (Sum.inr i) (Sum.inl j) = 0 := by
  simp [indefiniteSignature_def]

@[simp, grind =]
theorem indefiniteSignature_inr_inr (n d : ℕ) (i j : Fin d) :
    indefiniteSignature n d (Sum.inr i) (Sum.inr j) = if i = j then -1 else 0 := by
  simp [indefiniteSignature_def, Matrix.one_apply, apply_ite]

/-- `indefiniteSignature n d` is Hermitian. -/
theorem isHermitian_indefiniteSignature (n d : ℕ) :
    (indefiniteSignature n d).IsHermitian := by
  rw [indefiniteSignature_def]
  exact (isHermitian_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).fromBlocks (by simp)
    (isHermitian_one : (1 : Matrix (Fin d) (Fin d) ℝ).IsHermitian).neg

/-- `indefiniteSignature n d` is symmetric. -/
theorem isSymm_indefiniteSignature (n d : ℕ) :
    (indefiniteSignature n d).IsSymm :=
  (isHermitian_indefiniteSignature n d).isSymm

/-- `indefiniteSignature n d` is an involution: `J_{n,d} * J_{n,d} = 1`. -/
@[simp, grind =]
theorem indefiniteSignature_mul_self (n d : ℕ) :
    indefiniteSignature n d * indefiniteSignature n d = 1 := by
  rw [indefiniteSignature_def, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

/-- `indefiniteSignature n d` has unit determinant. -/
theorem isUnit_det_indefiniteSignature (n d : ℕ) :
    IsUnit (indefiniteSignature n d).det := by
  have hu : IsUnit (indefiniteSignature n d) :=
    ⟨⟨indefiniteSignature n d, indefiniteSignature n d,
      indefiniteSignature_mul_self n d, indefiniteSignature_mul_self n d⟩, rfl⟩
  exact (isUnit_iff_isUnit_det _).mp hu

/-- Bilinear evaluation of `indefiniteSignature n d`:
`x ⬝ᵥ (J_{n,d} *ᵥ y) = ∑ i, x (inl i) * y (inl i) - ∑ j, x (inr j) * y (inr j)`. -/
theorem dotProduct_indefiniteSignature_mulVec_right (n d : ℕ) (x y : Fin n ⊕ Fin d → ℝ) :
    x ⬝ᵥ (indefiniteSignature n d *ᵥ y) =
      (∑ i : Fin n, x (Sum.inl i) * y (Sum.inl i)) -
        ∑ j : Fin d, x (Sum.inr j) * y (Sum.inr j) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Quadratic form of `indefiniteSignature n d`:
`x ⬝ᵥ (J_{n,d} *ᵥ x) = ∑ i, x (inl i) ^ 2 - ∑ j, x (inr j) ^ 2`. -/
@[simp, grind =]
theorem dotProduct_indefiniteSignature_mulVec (n d : ℕ) (x : Fin n ⊕ Fin d → ℝ) :
    x ⬝ᵥ (indefiniteSignature n d *ᵥ x) =
      (∑ i : Fin n, x (Sum.inl i) ^ 2) - ∑ j : Fin d, x (Sum.inr j) ^ 2 := by
  rw [dotProduct_indefiniteSignature_mulVec_right]
  simp only [sq]

end IndefiniteSignature

/-! ### 2. Simultaneous Congruence and $J_{n,d}$-Orthogonal Diagonalization -/

section SimultaneousCongruenceJ

/-- **Simultaneous congruence diagonalization** of a positive-definite real matrix `A` and a
nonsingular real symmetric matrix `B`: there exist an invertible matrix `V` and vectors `a b` with
`∀ i, b i ≠ 0` such that `Vᵀ * A * V = diagonal a`, `Vᵀ * B * V = diagonal b`, and
`A *ᵥ (fun j ↦ V j i) = (a i / b i) • (B *ᵥ (fun j ↦ V j i))`. -/
theorem PosDef.exists_simultaneous_congruence_diag_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.IsSymm) (hBdet : IsUnit B.det) :
    ∃ (V : Matrix ι ι ℝ) (a b : ι → ℝ),
      IsUnit V ∧ (∀ i, b i ≠ 0) ∧ Vᵀ * A * V = diagonal a ∧ Vᵀ * B * V = diagonal b ∧
        ∀ i, A *ᵥ (fun j ↦ V j i) = (a i / b i) • (B *ᵥ (fun j ↦ V j i)) := by
  obtain ⟨V, b, hV, hVAV, hVBV⟩ := hA.exists_simultaneous_congruence_diag hB
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hVTdet : IsUnit Vᵀ.det := by rw [det_transpose]; exact hVdet
  have hb : ∀ i, b i ≠ 0 := by
    have hprod : IsUnit (∏ i : ι, b i) := by
      rw [← det_diagonal, ← hVBV, det_mul, det_mul]
      exact (hVTdet.mul hBdet).mul hVdet
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod.ne_zero i (Finset.mem_univ i)
  refine ⟨V, fun _ ↦ 1, b, hV, hb, by simpa using hVAV, hVBV, fun i ↦ ?_⟩
  have hVTunit : IsUnit Vᵀ := (isUnit_iff_isUnit_det Vᵀ).mpr hVTdet
  have hinj : Function.Injective Vᵀ.mulVec := mulVec_injective_of_isUnit hVTunit
  have hcol : B *ᵥ (fun j ↦ V j i) = b i • (A *ᵥ (fun j ↦ V j i)) := by
    apply hinj
    ext k
    have hkB : (Vᵀ *ᵥ (B *ᵥ (fun j ↦ V j i))) k = (Vᵀ * B * V) k i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hkA : (Vᵀ *ᵥ (b i • (A *ᵥ (fun j ↦ V j i)))) k = b i * (Vᵀ * A * V) k i := by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hkB, hkA, hVBV, hVAV, diagonal_apply, Matrix.one_apply]
    split_ifs with hki
    · subst hki; simp
    · simp
  rw [hcol, smul_smul, one_div, inv_mul_cancel₀ (hb i), one_smul]

private lemma signature_indefiniteSignature (n d : ℕ) :
    (isHermitian_indefiniteSignature n d).signature = (n : ℤ) - d := by
  have h1_herm : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_one
  have h2_herm : (-1 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := isHermitian_one.neg
  have hblk :
      (h1_herm.fromBlocks (Matrix.conjTranspose_zero : (0 : Matrix (Fin n) (Fin d) ℝ)ᴴ = 0)
        h2_herm).signature =
      (isHermitian_indefiniteSignature n d).signature :=
    rfl
  have hsig_blk :
      (h1_herm.fromBlocks (Matrix.conjTranspose_zero : (0 : Matrix (Fin n) (Fin d) ℝ)ᴴ = 0)
        h2_herm).signature =
      h1_herm.signature + h2_herm.signature :=
    IsHermitian.signature_fromBlocks_zero h1_herm h2_herm
  rw [← hblk, hsig_blk]
  have h1 : h1_herm.signature = n := by
    have hsig := IsHermitian.signature_diagonal (𝕜 := ℝ) (d := fun _ : Fin n ↦ (1 : ℝ))
    have hsum :
        (∑ _ : Fin n, if 0 < (1 : ℝ) then (1 : ℤ) else if (1 : ℝ) < 0 then -1 else 0) = n := by
      simp
    have heq : h1_herm.signature =
        (Matrix.isHermitian_diagonal_of_self_adjoint (fun _ : Fin n ↦ (1 : ℝ))
          (by ext i; simp)).signature := by
      congr 1
    exact heq.trans (hsig.trans hsum)
  have h2 : h2_herm.signature = -(d : ℤ) := by
    have hsig := IsHermitian.signature_diagonal (𝕜 := ℝ) (d := fun _ : Fin d ↦ (-1 : ℝ))
    have hsum :
        (∑ _ : Fin d, if 0 < (-1 : ℝ) then (1 : ℤ) else if (-1 : ℝ) < 0 then -1 else 0) =
          -(d : ℤ) := by
      simp
    have heq : h2_herm.signature =
        (Matrix.isHermitian_diagonal_of_self_adjoint (fun _ : Fin d ↦ (-1 : ℝ))
          (by ext i; simp)).signature := by
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    exact heq.trans (hsig.trans hsum)
  rw [h1, h2]
  omega

private lemma congr_submatrix_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M P : Matrix ι ι ℝ) (σ : ι ≃ ι) (s : ι → ℝ) (k l : ι) :
    ((P.submatrix id σ * diagonal s)ᵀ * M * (P.submatrix id σ * diagonal s)) k l =
      s k * ((Pᵀ * M * P) (σ k) (σ l)) * s l := by
  let Q := P.submatrix id σ
  have hassoc : (Q * diagonal s)ᵀ * M * (Q * diagonal s) =
      diagonal s * (Qᵀ * M * Q) * diagonal s := by
    rw [transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [hassoc, mul_diagonal, diagonal_mul]
  have hQ : (Qᵀ * M * Q) k l = (Pᵀ * M * P) (σ k) (σ l) := by
    simp only [Q, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  rw [hQ]

/-- **Positive $J_{n,d}$-normalized congruence diagonalization**: for any positive-definite
`A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ`, there exist an invertible `V` and strictly
positive entries `μ` such that `Vᵀ * J_{n,d} * V = J_{n,d}` and `Vᵀ * A * V = diagonal μ`. -/
theorem PosDef.exists_indefiniteSignature_congruence_diag_pos {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef) :
    ∃ (V : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (μ : Fin n ⊕ Fin d → ℝ),
      IsUnit V ∧
      Vᵀ * indefiniteSignature n d * V = indefiniteSignature n d ∧
      Vᵀ * A * V = diagonal μ ∧
      (∀ k : Fin n ⊕ Fin d, 0 < μ k) := by
  obtain ⟨P, d0, hP, hPAP, hPJP⟩ :=
    hA.exists_simultaneous_congruence_diag (isSymm_indefiniteSignature n d)
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPTdet : IsUnit Pᵀ.det := by rw [det_transpose]; exact hPdet
  have hd0_ne : ∀ k, d0 k ≠ 0 := by
    have hprod : IsUnit (∏ k : Fin n ⊕ Fin d, d0 k) := by
      rw [← det_diagonal, ← hPJP, det_mul, det_mul]
      exact (hPTdet.mul (isUnit_det_indefiniteSignature n d)).mul hPdet
    exact fun k ↦ Finset.prod_ne_zero_iff.mp hprod.ne_zero k (Finset.mem_univ k)
  have hsig_eq :
      (∑ k : Fin n ⊕ Fin d, if 0 < d0 k then (1 : ℤ) else if d0 k < 0 then -1 else 0) =
        (n : ℤ) - d := by
    have hconj : Pᵀ * indefiniteSignature n d * (Pᵀ)ᴴ =
        (Matrix.diagonal d0).map ((↑) : ℝ → ℝ) := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hPJP
    rw [← signature_indefiniteSignature n d,
      ← IsHermitian.signature_eq_of_congr_diagonal hPTdet
        (isHermitian_indefiniteSignature n d) hconj]
  let posSet := Finset.univ.filter (fun k : Fin n ⊕ Fin d ↦ 0 < d0 k)
  let negSet := Finset.univ.filter (fun k : Fin n ⊕ Fin d ↦ d0 k < 0)
  have hpart : posSet.card + negSet.card = n + d := by
    have hdisj : Disjoint posSet negSet := by
      rw [Finset.disjoint_filter]
      intro k _ hk1 hk2
      linarith
    have hunion : posSet ∪ negSet = Finset.univ := by
      ext k
      simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy (d0 k) 0 with hlt | heq | hgt
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr hlt⟩
      · exact absurd heq (hd0_ne k)
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hdiff : (posSet.card : ℤ) - (negSet.card : ℤ) = (n : ℤ) - d := by
    have hsum :
        (∑ k : Fin n ⊕ Fin d, if 0 < d0 k then (1 : ℤ) else if d0 k < 0 then -1 else 0) =
          (posSet.card : ℤ) - (negSet.card : ℤ) := by
      have hpos : (posSet.card : ℤ) =
          ∑ k : Fin n ⊕ Fin d, if 0 < d0 k then (1 : ℤ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp
      have hneg : (negSet.card : ℤ) =
          ∑ k : Fin n ⊕ Fin d, if d0 k < 0 then (1 : ℤ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp
      rw [hpos, hneg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h1 h2
      · linarith
      · ring
      · ring
      · ring
    exact hsum.symm.trans hsig_eq
  have hposCard : posSet.card = n := by omega
  have hnegCard : negSet.card = d := by omega
  have hposSubtypeCard : Fintype.card {k : Fin n ⊕ Fin d // 0 < d0 k} = n := by
    simpa [posSet, Fintype.card_subtype] using hposCard
  have hnegSubtypeCard : Fintype.card {k : Fin n ⊕ Fin d // d0 k < 0} = d := by
    simpa [negSet, Fintype.card_subtype] using hnegCard
  let ePos : Fin n ≃ {k : Fin n ⊕ Fin d // 0 < d0 k} :=
    (Fintype.equivFinOfCardEq hposSubtypeCard).symm
  let eNeg : Fin d ≃ {k : Fin n ⊕ Fin d // d0 k < 0} :=
    (Fintype.equivFinOfCardEq hnegSubtypeCard).symm
  let σ : Fin n ⊕ Fin d ≃ Fin n ⊕ Fin d :=
    { toFun := Sum.elim (fun i ↦ (ePos i).val) (fun j ↦ (eNeg j).val)
      invFun := fun k ↦
        if hk : 0 < d0 k then Sum.inl (ePos.symm ⟨k, hk⟩)
        else Sum.inr (eNeg.symm ⟨k, lt_of_le_of_ne (not_lt.mp hk) (hd0_ne k)⟩)
      left_inv := by
        rintro (i | j)
        · simp [(ePos i).property]
        · have hj : ¬ 0 < d0 (eNeg j).val := not_lt.mpr (eNeg j).property.le
          simp [hj]
      right_inv := by
        intro k
        by_cases hk : 0 < d0 k
        · simp [hk]
        · simp [hk] }
  let s : Fin n ⊕ Fin d → ℝ := fun k ↦ (Real.sqrt |d0 (σ k)|)⁻¹
  let V : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ := P.submatrix id σ * diagonal s
  have hs_pos : ∀ k, 0 < s k := fun k ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hd0_ne (σ k))))
  have hV_unit : IsUnit V := by
    have hPσ_unit : IsUnit (P.submatrix id σ) := by
      refine ⟨⟨P.submatrix id σ, P⁻¹.submatrix σ id, ?_, ?_⟩, rfl⟩
      · ext r c
        rw [Matrix.mul_apply]
        simp only [submatrix_apply, id_eq]
        rw [Fintype.sum_equiv σ _ (fun x ↦ P r x * P⁻¹ x c) (fun _ ↦ rfl)]
        rw [← Matrix.mul_apply, mul_nonsing_inv P hPdet]
      · ext r c
        rw [Matrix.mul_apply]
        simp only [submatrix_apply, id_eq]
        rw [← Matrix.mul_apply, nonsing_inv_mul P hPdet, Matrix.one_apply, Matrix.one_apply]
        simp only [σ.apply_eq_iff_eq]
    have hs_det : IsUnit (diagonal s).det := by
      rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun k _ ↦ (hs_pos k).ne'
    exact hPσ_unit.mul ((isUnit_iff_isUnit_det _).mpr hs_det)
  refine ⟨V, fun k ↦ |d0 (σ k)|⁻¹, hV_unit, ?_, ?_, fun k ↦
    inv_pos.mpr (abs_pos.mpr (hd0_ne (σ k)))⟩
  · ext k l
    rw [congr_submatrix_mul_diagonal (indefiniteSignature n d) P σ s k l, hPJP, diagonal_apply]
    by_cases h : k = l
    · subst h
      simp only [↓reduceIte]
      rcases k with i | j
      · have hpos : 0 < d0 (σ (Sum.inl i)) := (ePos i).property
        have habs : |d0 (σ (Sum.inl i))| = d0 (σ (Sum.inl i)) := abs_of_pos hpos
        have hsq : s (Sum.inl i) * d0 (σ (Sum.inl i)) * s (Sum.inl i) = 1 := by
          have hrt : Real.sqrt (d0 (σ (Sum.inl i))) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          simp only [s, habs]
          field_simp [hrt]
          rw [Real.sq_sqrt hpos.le]
        simpa using hsq
      · have hneg : d0 (σ (Sum.inr j)) < 0 := (eNeg j).property
        have habs : |d0 (σ (Sum.inr j))| = -d0 (σ (Sum.inr j)) := abs_of_neg hneg
        have hsq : s (Sum.inr j) * d0 (σ (Sum.inr j)) * s (Sum.inr j) = -1 := by
          have hrt : Real.sqrt (-d0 (σ (Sum.inr j))) ≠ 0 :=
            (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
          simp only [s, habs]
          field_simp [hrt]
          rw [Real.sq_sqrt (neg_pos.mpr hneg).le]
          ring
        simpa using hsq
    · have hne : σ k ≠ σ l := fun heq ↦ h (σ.injective heq)
      simp only [hne, ↓reduceIte, mul_zero, zero_mul]
      rcases k with i | j <;> rcases l with i' | j'
      · rw [indefiniteSignature_inl_inl]
        exact (ite_eq_right_iff.mpr fun heq ↦ False.elim (h (congrArg Sum.inl heq))).symm
      · exact (indefiniteSignature_inl_inr n d i j').symm
      · exact (indefiniteSignature_inr_inl n d j i').symm
      · rw [indefiniteSignature_inr_inr]
        exact (ite_eq_right_iff.mpr fun heq ↦ False.elim (h (congrArg Sum.inr heq))).symm
  · ext k l
    rw [congr_submatrix_mul_diagonal A P σ s k l, hPAP, Matrix.one_apply, diagonal_apply]
    by_cases h : k = l
    · subst h
      simp only [↓reduceIte, mul_one, s]
      rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
    · have hne : σ k ≠ σ l := fun heq ↦ h (σ.injective heq)
      simp [h, hne]

/-- **Normalized $J_{n,d}$-congruence diagonalization with signed generalized eigenvalues**:
given `A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ` with `A.PosDef`, there exist an invertible
matrix `V` and generalized eigenvalues `lam : Fin n ⊕ Fin d → ℝ` such that
`Vᵀ * J_{n,d} * V = J_{n,d}`, `Vᵀ * A * V = diagonal (fun k ↦ |lam k|)`,
`∀ i : Fin n, 0 < lam (Sum.inl i)`, `∀ j : Fin d, lam (Sum.inr j) < 0`, and
`A *ᵥ (fun r ↦ V r k) = lam k • (J_{n,d} *ᵥ (fun r ↦ V r k))` for every `k`. -/
theorem PosDef.exists_indefiniteSignature_congruence_diag {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef) :
    ∃ (V : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (lam : Fin n ⊕ Fin d → ℝ),
      IsUnit V ∧
      Vᵀ * indefiniteSignature n d * V = indefiniteSignature n d ∧
      Vᵀ * A * V = diagonal (fun k ↦ |lam k|) ∧
      (∀ i : Fin n, 0 < lam (Sum.inl i)) ∧
      (∀ j : Fin d, lam (Sum.inr j) < 0) ∧
      (∀ k : Fin n ⊕ Fin d,
        A *ᵥ (fun r ↦ V r k) = lam k • (indefiniteSignature n d *ᵥ (fun r ↦ V r k))) := by
  obtain ⟨V, μ, hV, hVJV, hVAV, hμ⟩ := hA.exists_indefiniteSignature_congruence_diag_pos
  let lam : Fin n ⊕ Fin d → ℝ := Sum.elim (fun i ↦ μ (Sum.inl i)) (fun j ↦ -μ (Sum.inr j))
  have hlam_pos : ∀ i : Fin n, 0 < lam (Sum.inl i) := fun i ↦ hμ (Sum.inl i)
  have hlam_neg : ∀ j : Fin d, lam (Sum.inr j) < 0 := fun j ↦ neg_neg_of_pos (hμ (Sum.inr j))
  have habs : (fun k ↦ |lam k|) = μ := by
    ext (i | j)
    · exact abs_of_pos (hlam_pos i)
    · dsimp [lam]
      rw [abs_neg, abs_of_pos (hμ (Sum.inr j))]
  have hAV : A * V = indefiniteSignature n d * V * diagonal lam := by
    have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
    have hVTunit : IsUnit Vᵀ := (isUnit_iff_isUnit_det Vᵀ).mpr (by rw [det_transpose]; exact hVdet)
    have hleft : Vᵀ * (A * V) = Vᵀ * (indefiniteSignature n d * V * diagonal lam) := by
      rw [← Matrix.mul_assoc, hVAV]
      have hJ : Vᵀ * (indefiniteSignature n d * V * diagonal lam) =
          (Vᵀ * indefiniteSignature n d * V) * diagonal lam := by
        simp only [Matrix.mul_assoc]
      rw [hJ, hVJV]
      ext k l
      rcases k with i | j <;> rcases l with i' | j'
      · by_cases hij : i = i' <;> simp [Matrix.mul_apply, diagonal_apply, lam, hij]
      · simp [Matrix.mul_apply, diagonal_apply, lam]
      · simp [Matrix.mul_apply, diagonal_apply, lam]
      · by_cases hij : j = j' <;> simp [Matrix.mul_apply, diagonal_apply, lam, hij]
    exact hVTunit.mul_left_cancel hleft
  refine ⟨V, lam, hV, hVJV, habs ▸ hVAV, hlam_pos, hlam_neg, fun k ↦ ?_⟩
  ext r
  have hcol := congrFun (congrFun hAV r) k
  rw [Matrix.mul_diagonal] at hcol
  simp only [Matrix.mul_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol ⊢
  rw [hcol, mul_comm]

end SimultaneousCongruenceJ

/-! ### 3. Sorted Generalized Eigenvalues and Kovač-Striko–Veselić Trace Minimization -/

section SortedEigenvaluesAndTrace

/-- Decreasingly sorted generalized eigenvalues of the indefinite pencil `(A, J_{n,d})`, defined as
the sorted eigenvalues of `CFC.sqrt A * J_{n,d} * (CFC.sqrt A)ᵀ`. -/
noncomputable def indefinitePencilEigenvalues₀ (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) : Fin (n + d) → ℝ :=
  fun k ↦
    (isHermitian_mul_mul_transpose (CFC.sqrt A)
      (isHermitian_indefiniteSignature n d)).eigenvalues₀
      (Fin.cast (by simp only [Fintype.card_sum, Fintype.card_fin]) k)

/-- Definitional expansion of `Matrix.indefinitePencilEigenvalues₀`. -/
theorem indefinitePencilEigenvalues₀_def (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) :
    indefinitePencilEigenvalues₀ n d A = fun k ↦
      (isHermitian_mul_mul_transpose (CFC.sqrt A)
        (isHermitian_indefiniteSignature n d)).eigenvalues₀
        (Fin.cast (by simp only [Fintype.card_sum, Fintype.card_fin]) k) :=
  rfl

/-- `indefinitePencilEigenvalues₀ n d A` is nonincreasing (`Antitone`). -/
theorem indefinitePencilEigenvalues₀_antitone (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) :
    Antitone (indefinitePencilEigenvalues₀ n d A) := by
  intro i j hij
  exact (isHermitian_mul_mul_transpose (CFC.sqrt A)
    (isHermitian_indefiniteSignature n d)).eigenvalues₀_antitone hij

/-- Characteristic polynomial identity for `A.PosSemidef`:
`(J_{n,d} * A).charpoly = (CFC.sqrt A * J_{n,d} * CFC.sqrt A).charpoly`. -/
theorem charpoly_indefiniteSignature_mul_eq {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosSemidef) :
    (indefiniteSignature n d * A).charpoly =
      (CFC.sqrt A * indefiniteSignature n d * CFC.sqrt A).charpoly := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  calc
    (indefiniteSignature n d * A).charpoly
      = (indefiniteSignature n d * (CFC.sqrt A * CFC.sqrt A)).charpoly := by
          conv_lhs => rw [← hsq]
    _ = ((indefiniteSignature n d * CFC.sqrt A) * CFC.sqrt A).charpoly := by
          rw [Matrix.mul_assoc]
    _ = (CFC.sqrt A * (indefiniteSignature n d * CFC.sqrt A)).charpoly :=
          Matrix.charpoly_mul_comm _ _
    _ = (CFC.sqrt A * indefiniteSignature n d * CFC.sqrt A).charpoly := by
          rw [Matrix.mul_assoc]

private lemma finrank_euclideanSpace_sum (n d : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin d)) = n + d := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma indefinitePencilEigenvalues₀_eq_linMap_eigenvalues (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (k : Fin (n + d)) :
    let hH := isHermitian_mul_mul_transpose (CFC.sqrt A) (isHermitian_indefiniteSignature n d)
    indefinitePencilEigenvalues₀ n d A k =
      (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues (finrank_euclideanSpace_sum n d) k := by
  intro hH
  simp only [indefinitePencilEigenvalues₀_def, IsHermitian.eigenvalues₀]
  exact LinearMap.IsSymmetric.eigenvalues_cast (isSymmetric_toEuclideanLin_iff.mpr hH)
    finrank_euclideanSpace (finrank_euclideanSpace_sum n d)
    (by simp only [Fintype.card_sum, Fintype.card_fin]) _

private lemma inner_toEuclideanLin_sqrt_mul_J_sqrt (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin d)) :
    let H := CFC.sqrt A * indefiniteSignature n d * (CFC.sqrt A)ᵀ
    let y := (CFC.sqrt A)ᵀ *ᵥ x.ofLp
    ⟪x, H.toEuclideanLin x⟫_ℝ =
      (∑ i : Fin n, y (Sum.inl i) ^ 2) - ∑ j : Fin d, y (Sum.inr j) ^ 2 := by
  intro H y
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply, dotProduct_comm]
  have hquad : x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) = y ⬝ᵥ (indefiniteSignature n d *ᵥ y) := by
    simp only [H, y, Matrix.mul_assoc, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [hquad, dotProduct_indefiniteSignature_mulVec]

private lemma exists_unit_ker_inr_le_eigenvalue (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) {i : ℕ} (hi : i < n) :
    let S := CFC.sqrt A
    let H := S * indefiniteSignature n d * Sᵀ
    ∃ x : EuclideanSpace ℝ (Fin n ⊕ Fin d),
      ‖x‖ = 1 ∧ (∀ j : Fin d, (Sᵀ *ᵥ x.ofLp) (Sum.inr j) = 0) ∧
        RCLike.re ⟪H.toEuclideanLin x, x⟫_ℝ ≤ indefinitePencilEigenvalues₀ n d A ⟨i, by omega⟩ := by
  intro S H
  let hH := isHermitian_mul_mul_transpose S (isHermitian_indefiniteSignature n d)
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let hn := finrank_euclideanSpace_sum n d
  rw [indefinitePencilEigenvalues₀_eq_linMap_eigenvalues]
  let φ : EuclideanSpace ℝ (Fin n ⊕ Fin d) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x j ↦ (Sᵀ *ᵥ x.ofLp) (Sum.inr j)
      map_add' := fun x y ↦ by ext j; simp [mulVec_add]
      map_smul' := fun c x ↦ by ext j; simp [mulVec_smul] }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin d)) := LinearMap.ker φ
  have hdim : i + 1 ≤ finrank ℝ W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : finrank ℝ (LinearMap.range φ) ≤ d := by
      have hle := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_fin_fun] using hle
    rw [hn] at hrn
    dsimp [W]
    omega
  obtain ⟨x, hxW, hx1, hxle⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn ⟨i, by omega⟩ W hdim
  exact ⟨x, hx1, fun j ↦ congrFun (LinearMap.mem_ker.mp hxW) j, hxle⟩

private lemma exists_unit_ker_inl_le_neg_eigenvalue (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) {j : ℕ} (hj : j < d) :
    let S := CFC.sqrt A
    let H := S * indefiniteSignature n d * Sᵀ
    ∃ x : EuclideanSpace ℝ (Fin n ⊕ Fin d),
      ‖x‖ = 1 ∧ (∀ r : Fin n, (Sᵀ *ᵥ x.ofLp) (Sum.inl r) = 0) ∧
        RCLike.re ⟪(-H.toEuclideanLin) x, x⟫_ℝ ≤
          -indefinitePencilEigenvalues₀ n d A ⟨n + j, by omega⟩ := by
  intro S H
  let hH := isHermitian_mul_mul_transpose S (isHermitian_indefiniteSignature n d)
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let hn := finrank_euclideanSpace_sum n d
  rw [indefinitePencilEigenvalues₀_eq_linMap_eigenvalues]
  let ψ : EuclideanSpace ℝ (Fin n ⊕ Fin d) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x r ↦ (Sᵀ *ᵥ x.ofLp) (Sum.inl r)
      map_add' := fun x y ↦ by ext r; simp [mulVec_add]
      map_smul' := fun c x ↦ by ext r; simp [mulVec_smul] }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin d)) := LinearMap.ker ψ
  let k' : Fin (n + d) := ⟨d - 1 - j, by omega⟩
  have hk'_val : (k' : ℕ) = d - 1 - j := rfl
  have hdim : (k' : ℕ) + 1 ≤ finrank ℝ W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange : finrank ℝ (LinearMap.range ψ) ≤ n := by
      have hle := Submodule.finrank_le (LinearMap.range ψ)
      simpa [Module.finrank_fin_fun] using hle
    rw [hn] at hrn
    dsimp [W, k']
    omega
  obtain ⟨x, hxW, hx1, hxle⟩ :=
    hT.neg.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn k' W hdim
  have hneg_eig : hT.neg.eigenvalues hn k' = -hT.eigenvalues hn ⟨n + j, by omega⟩ := by
    rw [hT.eigenvalues_neg hn k']
    congr 2
    ext
    simp only [Fin.val_rev, hk'_val]
    omega
  exact ⟨x, hx1, fun r ↦ congrFun (LinearMap.mem_ker.mp hxW) r, hneg_eig ▸ hxle⟩

/-- The first `n` sorted generalized eigenvalues of `(A, J_{n,d})` are nonnegative:
`0 ≤ indefinitePencilEigenvalues₀ n d A ⟨i, _⟩` for `i < n`. -/
theorem indefinitePencilEigenvalues₀_nonneg (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)
    {i : ℕ} (hi : i < n) :
    0 ≤ indefinitePencilEigenvalues₀ n d A ⟨i, by omega⟩ := by
  obtain ⟨x, _, hzero, hxle⟩ := exists_unit_ker_inr_le_eigenvalue n d A hi
  have hnonneg :
      0 ≤ RCLike.re ⟪(CFC.sqrt A * indefiniteSignature n d * (CFC.sqrt A)ᵀ).toEuclideanLin x,
        x⟫_ℝ := by
    rw [RCLike.re_to_real, real_inner_comm, inner_toEuclideanLin_sqrt_mul_J_sqrt]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, sub_zero]
    exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  exact hnonneg.trans hxle

/-- The last `d` sorted generalized eigenvalues of `(A, J_{n,d})` are nonpositive:
`indefinitePencilEigenvalues₀ n d A ⟨n + j, _⟩ ≤ 0` for `j < d`. -/
theorem indefinitePencilEigenvalues₀_nonpos (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)
    {j : ℕ} (hj : j < d) :
    indefinitePencilEigenvalues₀ n d A ⟨n + j, by omega⟩ ≤ 0 := by
  obtain ⟨x, _, hzero, hxle⟩ := exists_unit_ker_inl_le_neg_eigenvalue n d A hj
  have hnonneg :
      0 ≤ RCLike.re ⟪(-(CFC.sqrt A * indefiniteSignature n d * (CFC.sqrt A)ᵀ).toEuclideanLin) x,
        x⟫_ℝ := by
    rw [RCLike.re_to_real, LinearMap.neg_apply, inner_neg_left, real_inner_comm,
      inner_toEuclideanLin_sqrt_mul_J_sqrt]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_sub, neg_neg]
    exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  linarith

/-- For `A.PosDef`, the first `n` sorted generalized eigenvalues of `(A, J_{n,d})` are strictly
positive: `0 < indefinitePencilEigenvalues₀ n d A ⟨i, _⟩` for `i < n`. -/
theorem PosDef.indefinitePencilEigenvalues₀_pos {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef)
    {i : ℕ} (hi : i < n) :
    0 < indefinitePencilEigenvalues₀ n d A ⟨i, by omega⟩ := by
  let S := CFC.sqrt A
  have hSdet : IsUnit S.det := hA.posDef_cfcSqrt.2
  obtain ⟨x, hx1, hzero, hxle⟩ := exists_unit_ker_inr_le_eigenvalue n d A hi
  have hxne : x.ofLp ≠ 0 := fun h0 ↦ by
    have hx0 : x = 0 := WithLp.ofLp_injective _ h0
    simp [hx0] at hx1
  have hSTunit : IsUnit Sᵀ := (isUnit_iff_isUnit_det Sᵀ).mpr (by rw [det_transpose]; exact hSdet)
  have hyne : Sᵀ *ᵥ x.ofLp ≠ 0 := fun h0 ↦
    hxne ((mulVec_injective_of_isUnit hSTunit) (by simpa using h0))
  obtain ⟨r, hr⟩ : ∃ r : Fin n, (Sᵀ *ᵥ x.ofLp) (Sum.inl r) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hyne
    funext z
    rcases z with r | j
    · exact hnone r
    · exact hzero j
  have hpos : 0 < RCLike.re ⟪(S * indefiniteSignature n d * Sᵀ).toEuclideanLin x, x⟫_ℝ := by
    rw [RCLike.re_to_real, real_inner_comm, inner_toEuclideanLin_sqrt_mul_J_sqrt]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, sub_zero]
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨r, Finset.mem_univ _, sq_pos_of_ne_zero hr⟩
  exact hpos.trans_le hxle

/-- For `A.PosDef`, the last `d` sorted generalized eigenvalues of `(A, J_{n,d})` are strictly
negative: `indefinitePencilEigenvalues₀ n d A ⟨n + j, _⟩ < 0` for `j < d`. -/
theorem PosDef.indefinitePencilEigenvalues₀_neg {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef)
    {j : ℕ} (hj : j < d) :
    indefinitePencilEigenvalues₀ n d A ⟨n + j, by omega⟩ < 0 := by
  let S := CFC.sqrt A
  have hSdet : IsUnit S.det := hA.posDef_cfcSqrt.2
  obtain ⟨x, hx1, hzero, hxle⟩ := exists_unit_ker_inl_le_neg_eigenvalue n d A hj
  have hxne : x.ofLp ≠ 0 := fun h0 ↦ by
    have hx0 : x = 0 := WithLp.ofLp_injective _ h0
    simp [hx0] at hx1
  have hSTunit : IsUnit Sᵀ := (isUnit_iff_isUnit_det Sᵀ).mpr (by rw [det_transpose]; exact hSdet)
  have hyne : Sᵀ *ᵥ x.ofLp ≠ 0 := fun h0 ↦
    hxne ((mulVec_injective_of_isUnit hSTunit) (by simpa using h0))
  obtain ⟨s, hs⟩ : ∃ s : Fin d, (Sᵀ *ᵥ x.ofLp) (Sum.inr s) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hyne
    funext z
    rcases z with r | s
    · exact hzero r
    · exact hnone s
  have hpos :
      0 < RCLike.re ⟪(-(S * indefiniteSignature n d * Sᵀ).toEuclideanLin) x, x⟫_ℝ := by
    rw [RCLike.re_to_real, LinearMap.neg_apply, inner_neg_left, real_inner_comm,
      inner_toEuclideanLin_sqrt_mul_J_sqrt]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_sub, neg_neg]
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨s, Finset.mem_univ _, sq_pos_of_ne_zero hs⟩
  linarith

private lemma sortedPencilEigenvector_spec (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (k : Fin (n + d)) :
    let S := CFC.sqrt A
    let H := S * indefiniteSignature n d * Sᵀ
    let hH := isHermitian_mul_mul_transpose S (isHermitian_indefiniteSignature n d)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin d)))
    let i := e (Fin.cast (by simp only [Fintype.card_sum, Fintype.card_fin]) k)
    H *ᵥ ⇑(hH.eigenvectorBasis i) =
      indefinitePencilEigenvalues₀ n d A k • ⇑(hH.eigenvectorBasis i) := by
  intro S _ hH e i
  have heig : hH.eigenvalues i = indefinitePencilEigenvalues₀ n d A k := by
    simp only [indefinitePencilEigenvalues₀_def, IsHermitian.eigenvalues, i]
    rw [e.symm_apply_apply]
  rw [← heig]
  exact hH.mulVec_eigenvectorBasis i

private lemma sortedPencilEigenvector_dotProduct (n d : ℕ)
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (k l : Fin (n + d)) :
    let S := CFC.sqrt A
    let hH := isHermitian_mul_mul_transpose S (isHermitian_indefiniteSignature n d)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin d)))
    let i := e (Fin.cast (by simp only [Fintype.card_sum, Fintype.card_fin]) k)
    let j := e (Fin.cast (by simp only [Fintype.card_sum, Fintype.card_fin]) l)
    ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis j) = if k = l then 1 else 0 := by
  intro S hH e i j
  have hinner :
      ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
        ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis j⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j]
  have hij : (i = j) ↔ (k = l) := by
    simp only [i, j, e.apply_eq_iff_eq, Fin.ext_iff, Fin.val_cast]
  simp only [hij]

private lemma dotProduct_mulVec_eq_transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec]
  conv_lhs => rw [← transpose_transpose A, vecMul_transpose]

private lemma hyperbolicGram_lower_bound {n d r : ℕ}
    {W : Matrix (Fin n ⊕ Fin d) (Fin r) ℝ} {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hW : Wᵀ * indefiniteSignature n d * W = -1)
    (hX : Xᵀ * indefiniteSignature n d * X = -1)
    (y : Fin r → ℝ) :
    let B := Wᵀ * indefiniteSignature n d * X
    y ⬝ᵥ y ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
  intro B
  let X₁ : Matrix (Fin n) (Fin d) ℝ := fun i j ↦ X (Sum.inl i) j
  let X₂ : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ X (Sum.inr i) j
  have hX₂_gram : X₂ᵀ * X₂ = 1 + X₁ᵀ * X₁ := by
    ext j k
    have hjk := congrFun (congrFun hX j) k
    dsimp [X₁, X₂]
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type,
      indefiniteSignature_inl_inl, indefiniteSignature_inl_inr, indefiniteSignature_inr_inl,
      indefiniteSignature_inr_inr, mul_ite, mul_one, mul_zero, mul_neg, neg_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_neg_distrib, Matrix.neg_apply, Matrix.one_apply]
      at hjk
    change ∑ x : Fin d, X (Sum.inr x) j * X (Sum.inr x) k =
      (if j = k then 1 else 0) + ∑ x : Fin n, X (Sum.inl x) j * X (Sum.inl x) k
    linarith
  have hX₂_unit : IsUnit X₂ := by
    have hX₁_psd : (X₁ᵀ * X₁).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X₁
    have hpd : (X₂ᵀ * X₂).PosDef := by
      rw [hX₂_gram]
      exact PosDef.one.add_posSemidef hX₁_psd
    have hdet : IsUnit (X₂ᵀ * X₂).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
    rw [det_mul, det_transpose] at hdet
    exact (isUnit_iff_isUnit_det X₂).mpr (isUnit_of_mul_isUnit_left hdet)
  let u : Fin n ⊕ Fin d → ℝ := W *ᵥ y
  let u₁ : Fin n → ℝ := fun i ↦ u (Sum.inl i)
  let u₂ : Fin d → ℝ := fun j ↦ u (Sum.inr j)
  have hy_norm : y ⬝ᵥ y = u₂ ⬝ᵥ u₂ - u₁ ⬝ᵥ u₁ := by
    have h1 : -(y ⬝ᵥ y) = y ⬝ᵥ ((Wᵀ * indefiniteSignature n d * W) *ᵥ y) := by
      rw [hW, neg_mulVec, one_mulVec, dotProduct_neg]
    have h2 : y ⬝ᵥ ((Wᵀ * indefiniteSignature n d * W) *ᵥ y) =
        u ⬝ᵥ (indefiniteSignature n d *ᵥ u) := by
      simp only [u, Matrix.mul_assoc, ← mulVec_mulVec]
      rw [dotProduct_mulVec, vecMul_transpose]
    rw [h2, dotProduct_indefiniteSignature_mulVec] at h1
    have hsum1 : ∑ i : Fin n, u (Sum.inl i) ^ 2 = u₁ ⬝ᵥ u₁ := by
      simp only [dotProduct, u₁, sq]
    have hsum2 : ∑ j : Fin d, u (Sum.inr j) ^ 2 = u₂ ⬝ᵥ u₂ := by
      simp only [dotProduct, u₂, sq]
    linarith
  let z : Fin d → ℝ := X₂⁻¹ *ᵥ u₂
  have hX₂z : X₂ *ᵥ z = u₂ := by
    rw [mulVec_mulVec, mul_nonsing_inv X₂ ((isUnit_iff_isUnit_det X₂).mp hX₂_unit), one_mulVec]
  have hu₂_norm : u₂ ⬝ᵥ u₂ = z ⬝ᵥ z + (X₁ *ᵥ z) ⬝ᵥ (X₁ *ᵥ z) := by
    have hX₂Tz : X₂ᵀ *ᵥ u₂ = (X₂ᵀ * X₂) *ᵥ z := by rw [← hX₂z, mulVec_mulVec]
    have hX₁Tz : X₁ᵀ *ᵥ (X₁ *ᵥ z) = (X₁ᵀ * X₁) *ᵥ z := by rw [mulVec_mulVec]
    have h1 : u₂ ⬝ᵥ u₂ = (X₂ᵀ *ᵥ u₂) ⬝ᵥ z := by
      conv_lhs => arg 2; rw [← hX₂z]
      exact dotProduct_mulVec_eq_transpose_mulVec_dotProduct X₂ u₂ z
    have h2 : (X₁ *ᵥ z) ⬝ᵥ (X₁ *ᵥ z) = (X₁ᵀ *ᵥ (X₁ *ᵥ z)) ⬝ᵥ z :=
      dotProduct_mulVec_eq_transpose_mulVec_dotProduct X₁ (X₁ *ᵥ z) z
    rw [h1, hX₂Tz, hX₂_gram, add_mulVec, one_mulVec, add_dotProduct, ← hX₁Tz, ← h2]
  let d₁ : Fin n → ℝ := u₁ - X₁ *ᵥ z
  have hu₁_eq : u₁ = d₁ + X₁ *ᵥ z := by ext i; simp [d₁]
  have hBy : Bᵀ *ᵥ y = X₁ᵀ *ᵥ d₁ - z := by
    have hBT : Bᵀ = Xᵀ * indefiniteSignature n d * W := by
      simp only [B, transpose_mul, transpose_transpose, (isSymm_indefiniteSignature n d).eq,
        Matrix.mul_assoc]
    rw [hBT, ← mulVec_mulVec, ← mulVec_mulVec]
    change Xᵀ *ᵥ (indefiniteSignature n d *ᵥ u) = X₁ᵀ *ᵥ d₁ - z
    ext j
    have hX₂Tz : (X₂ᵀ *ᵥ u₂) j = z j + (X₁ᵀ *ᵥ (X₁ *ᵥ z)) j := by
      rw [← hX₂z, mulVec_mulVec, hX₂_gram, add_mulVec, one_mulVec, Pi.add_apply, ← mulVec_mulVec]
    have hsum : (Xᵀ *ᵥ (indefiniteSignature n d *ᵥ u)) j =
        (X₁ᵀ *ᵥ u₁) j - (X₂ᵀ *ᵥ u₂) j := by
      change (fun r ↦ X r j) ⬝ᵥ (indefiniteSignature n d *ᵥ u) =
        (X₁ᵀ *ᵥ u₁) j - (X₂ᵀ *ᵥ u₂) j
      rw [dotProduct_indefiniteSignature_mulVec_right]
      rfl
    have h3 : (X₁ᵀ *ᵥ d₁) j = (X₁ᵀ *ᵥ u₁) j - (X₁ᵀ *ᵥ (X₁ *ᵥ z)) j := by
      rw [show d₁ = u₁ - X₁ *ᵥ z from rfl, mulVec_sub, Pi.sub_apply]
    rw [hsum, hX₂Tz, Pi.sub_apply, h3]
    ring
  have hdiff :
      (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) - y ⬝ᵥ y =
        (X₁ᵀ *ᵥ d₁) ⬝ᵥ (X₁ᵀ *ᵥ d₁) + d₁ ⬝ᵥ d₁ := by
    rw [hBy, hy_norm, hu₂_norm, hu₁_eq]
    have hcross : z ⬝ᵥ (X₁ᵀ *ᵥ d₁) = (X₁ *ᵥ z) ⬝ᵥ d₁ := by
      rw [dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct, hcross,
      dotProduct_comm (X₁ᵀ *ᵥ d₁) z, dotProduct_comm d₁ (X₁ *ᵥ z)]
    ring
  have hpos : 0 ≤ (X₁ᵀ *ᵥ d₁) ⬝ᵥ (X₁ᵀ *ᵥ d₁) + d₁ ⬝ᵥ d₁ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  linarith

private lemma indefiniteSignature_mulVec_mulVec (n d : ℕ) (v : Fin n ⊕ Fin d → ℝ) :
    indefiniteSignature n d *ᵥ (indefiniteSignature n d *ᵥ v) = v := by
  rw [mulVec_mulVec, indefiniteSignature_mul_self, one_mulVec]

private lemma neg_eigenvector_family_spec {n d r : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosSemidef)
    (idx : Fin r → Fin (n + d)) (hidx_inj : Function.Injective idx)
    (hidx_neg : ∀ m, indefinitePencilEigenvalues₀ n d A (idx m) < 0) :
    let S := CFC.sqrt A
    let hH := isHermitian_mul_mul_transpose S (isHermitian_indefiniteSignature n d)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin d)))
    let μ : Fin r → ℝ := fun m ↦ -indefinitePencilEigenvalues₀ n d A (idx m)
    let W : Matrix (Fin n ⊕ Fin d) (Fin r) ℝ := fun row m ↦
      (Real.sqrt (μ m))⁻¹ *
        (indefiniteSignature n d *ᵥ
          (S *ᵥ ⇑(hH.eigenvectorBasis (e (Fin.cast (by simp) (idx m)))))) row
    (∀ m, 0 < μ m) ∧
    Wᵀ * indefiniteSignature n d * W = -1 ∧
    A * W = -indefiniteSignature n d * W * diagonal μ ∧
    (∀ m : Fin r,
      A *ᵥ (fun row ↦ W row m) =
        indefinitePencilEigenvalues₀ n d A (idx m) •
          (indefiniteSignature n d *ᵥ (fun row ↦ W row m))) := by
  intro S hH e μ W
  let H := S * indefiniteSignature n d * Sᵀ
  have hμ_pos : ∀ m, 0 < μ m := fun m ↦ neg_pos.mpr (hidx_neg m)
  have hST : Sᵀ = S :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian).isSymm.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let u : Fin r → (Fin n ⊕ Fin d → ℝ) := fun m ↦
    ⇑(hH.eigenvectorBasis (e (Fin.cast (by simp) (idx m))))
  have hu_eig : ∀ m, H *ᵥ u m = (-μ m) • u m := by
    intro m
    simpa [μ, u, S, H, hH, e] using sortedPencilEigenvector_spec n d A (idx m)
  have hu_dot : ∀ m m', u m ⬝ᵥ u m' = if m = m' then 1 else 0 := by
    intro m m'
    have h := sortedPencilEigenvector_dotProduct n d A (idx m) (idx m')
    simpa [u, S, H, hH, e, hidx_inj.eq_iff] using h
  have hWcol : ∀ m, (fun row ↦ W row m) =
      (Real.sqrt (μ m))⁻¹ • (indefiniteSignature n d *ᵥ (S *ᵥ u m)) := by
    intro m; rfl
  have hWJW : Wᵀ * indefiniteSignature n d * W = -1 := by
    ext m m'
    have hmm' : (Wᵀ * indefiniteSignature n d * W) m m' =
        (fun row ↦ W row m) ⬝ᵥ (indefiniteSignature n d *ᵥ (fun row ↦ W row m')) := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hmm', hWcol m, hWcol m', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, indefiniteSignature_mulVec_mulVec]
    have hdot : (indefiniteSignature n d *ᵥ (S *ᵥ u m)) ⬝ᵥ (S *ᵥ u m') =
        u m ⬝ᵥ (H *ᵥ u m') := by
      have step1 : (indefiniteSignature n d *ᵥ (S *ᵥ u m)) ⬝ᵥ (S *ᵥ u m') =
          (indefiniteSignature n d *ᵥ (S *ᵥ u m')) ⬝ᵥ (S *ᵥ u m) := by
        rw [dotProduct_comm,
          dotProduct_mulVec_eq_transpose_mulVec_dotProduct
            (indefiniteSignature n d) (S *ᵥ u m') (S *ᵥ u m),
          (isSymm_indefiniteSignature n d).eq]
      have step2 : (indefiniteSignature n d *ᵥ (S *ᵥ u m')) ⬝ᵥ (S *ᵥ u m) =
          (S *ᵥ (indefiniteSignature n d *ᵥ (S *ᵥ u m'))) ⬝ᵥ u m := by
        rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct S
          (indefiniteSignature n d *ᵥ (S *ᵥ u m')) (u m), hST]
      rw [step1, step2, dotProduct_comm]
      simp only [H, hST, ← mulVec_mulVec]
    rw [hdot, hu_eig m', dotProduct_smul, smul_eq_mul, hu_dot m m', Matrix.neg_apply,
      Matrix.one_apply]
    by_cases h : m = m'
    · subst h
      have hrt : Real.sqrt (μ m) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos m)).ne'
      simp only [↓reduceIte]
      field_simp [hrt]
      rw [Real.sq_sqrt (hμ_pos m).le]
    · simp [h]
  have hcol_eig : ∀ m : Fin r,
      A *ᵥ (fun row ↦ W row m) =
        indefinitePencilEigenvalues₀ n d A (idx m) •
          (indefiniteSignature n d *ᵥ (fun row ↦ W row m)) := by
    intro m
    rw [hWcol m, mulVec_smul, mulVec_smul, indefiniteSignature_mulVec_mulVec]
    conv_lhs => rw [← hSS]
    rw [← mulVec_mulVec, show S *ᵥ (indefiniteSignature n d *ᵥ (S *ᵥ u m)) = H *ᵥ u m by
      simp [H, hST, ← mulVec_mulVec], hu_eig m, mulVec_smul, smul_smul, smul_smul,
      mul_comm (Real.sqrt (μ m))⁻¹ (-μ m)]
    simp [μ]
  have hAW : A * W = -indefiniteSignature n d * W * diagonal μ := by
    ext row m
    have hlhs : (A * W) row m = (A *ᵥ (fun r' ↦ W r' m)) row := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    have hrhs : (-indefiniteSignature n d * W * diagonal μ) row m =
        indefinitePencilEigenvalues₀ n d A (idx m) *
          (indefiniteSignature n d *ᵥ (fun r' ↦ W r' m)) row := by
      rw [Matrix.mul_diagonal, Matrix.neg_mul]
      simp only [Matrix.neg_apply, Matrix.mul_apply, mulVec, dotProduct, μ]
      ring
    rw [hlhs, hrhs, hcol_eig m, Pi.smul_apply, smul_eq_mul]
  exact ⟨hμ_pos, hWJW, hAW, hcol_eig⟩

/-- **Kovač-Striko–Veselić variational trace minimization**: for any positive-semidefinite
`A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ` and any `X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ`
satisfying `Xᵀ * J_{n,d} * X = -1`,
`-(∑ j : Fin d, indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩) ≤ (Xᵀ * A * X).trace`. -/
theorem trace_transpose_mul_mul_ge_of_posSemidef {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hX : Xᵀ * indefiniteSignature n d * X = -1) :
    -(∑ j : Fin d, indefinitePencilEigenvalues₀ n d A ⟨n + j.val, by omega⟩) ≤
      (Xᵀ * A * X).trace := by
  let eig := indefinitePencilEigenvalues₀ n d A
  let sNeg : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ eig ⟨n + j.val, by omega⟩ < 0)
  let r := sNeg.card
  let eNeg : Fin r ≃ sNeg := sNeg.equivFin.symm
  let idx : Fin r → Fin (n + d) := fun m ↦ ⟨n + (eNeg m).val.val, by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro m₁ m₂ h
    have h1 : (eNeg m₁).val.val = (eNeg m₂).val.val := by
      have := congrArg (Fin.val : Fin (n + d) → ℕ) h
      dsimp [idx] at this
      omega
    exact eNeg.injective (Subtype.ext (Fin.ext h1))
  have hidx_neg : ∀ m, eig (idx m) < 0 :=
    fun m ↦ (Finset.mem_filter.mp (eNeg m).property).2
  obtain ⟨hμ_pos, hWJW, hAW, _⟩ :=
    neg_eigenvector_family_spec hA idx hidx_inj hidx_neg
  let S := CFC.sqrt A
  let H := S * indefiniteSignature n d * Sᵀ
  let hH := isHermitian_mul_mul_transpose S (isHermitian_indefiniteSignature n d)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin d)))
  let μ : Fin r → ℝ := fun m ↦ -eig (idx m)
  let W : Matrix (Fin n ⊕ Fin d) (Fin r) ℝ := fun row m ↦
    (Real.sqrt (μ m))⁻¹ *
      (indefiniteSignature n d *ᵥ
        (S *ᵥ ⇑(hH.eigenvectorBasis (e (Fin.cast (by simp) (idx m)))))) row
  let B : Matrix (Fin r) (Fin d) ℝ := Wᵀ * indefiniteSignature n d * X
  have hWTJW : Wᵀ * indefiniteSignature n d * W = -1 := hWJW
  have hAW' : A * W = -indefiniteSignature n d * W * diagonal μ := hAW
  have hWAW : Wᵀ * A * W = diagonal μ := by
    calc
      Wᵀ * A * W = Wᵀ * (A * W) := Matrix.mul_assoc _ _ _
      _ = Wᵀ * (-indefiniteSignature n d * W * diagonal μ) := by rw [hAW']
      _ = -(Wᵀ * indefiniteSignature n d * W) * diagonal μ := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = diagonal μ := by rw [hWTJW, neg_neg, Matrix.one_mul]
  have hWAX : Wᵀ * A * X = -diagonal μ * B := by
    have hAT : Aᵀ = A := hA.isHermitian.isSymm.eq
    calc
      Wᵀ * A * X = (A * W)ᵀ * X := by rw [transpose_mul, hAT]
      _ = (-indefiniteSignature n d * W * diagonal μ)ᵀ * X := by rw [hAW']
      _ = -diagonal μ * (Wᵀ * indefiniteSignature n d * X) := by
            simp only [Matrix.neg_mul, transpose_neg, transpose_mul, diagonal_transpose,
              (isSymm_indefiniteSignature n d).eq, Matrix.mul_assoc]
      _ = -diagonal μ * B := rfl
  have hXAW : Xᵀ * A * W = -Bᵀ * diagonal μ := by
    calc
      Xᵀ * A * W = Xᵀ * (A * W) := Matrix.mul_assoc _ _ _
      _ = Xᵀ * (-indefiniteSignature n d * W * diagonal μ) := by rw [hAW']
      _ = -(Wᵀ * indefiniteSignature n d * X)ᵀ * diagonal μ := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, transpose_mul, transpose_transpose,
              (isSymm_indefiniteSignature n d).eq, Matrix.mul_assoc]
      _ = -Bᵀ * diagonal μ := rfl
  have hschur : (X + W * B)ᵀ * A * (X + W * B) = Xᵀ * A * X - Bᵀ * diagonal μ * B := by
    calc
      (X + W * B)ᵀ * A * (X + W * B)
        = Xᵀ * A * X + Xᵀ * A * (W * B) + (W * B)ᵀ * A * X + (W * B)ᵀ * A * (W * B) := by
            simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
            abel
      _ = Xᵀ * A * X + (Xᵀ * A * W) * B + Bᵀ * (Wᵀ * A * X) + Bᵀ * (Wᵀ * A * W) * B := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = Xᵀ * A * X + (-Bᵀ * diagonal μ) * B + Bᵀ * (-diagonal μ * B) + Bᵀ * diagonal μ * B := by
            rw [hXAW, hWAX, hWAW]
      _ = Xᵀ * A * X - Bᵀ * diagonal μ * B := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            abel
  have hpsd : ((X + W * B)ᵀ * A * (X + W * B)).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same (X + W * B)
  have htr_le : (Bᵀ * diagonal μ * B).trace ≤ (Xᵀ * A * X).trace := by
    have htr_nn : 0 ≤ ((X + W * B)ᵀ * A * (X + W * B)).trace := hpsd.trace_nonneg
    rw [hschur, trace_sub, sub_nonneg] at htr_nn
    exact htr_nn
  have htr_B : (Bᵀ * diagonal μ * B).trace =
      ∑ m : Fin r, μ m * ((Bᵀ *ᵥ Pi.single m 1) ⬝ᵥ (Bᵀ *ᵥ Pi.single m 1)) := by
    simp only [Matrix.trace, Matrix.diag]
    calc
      ∑ j : Fin d, (Bᵀ * diagonal μ * B) j j
        = ∑ j : Fin d, ∑ m : Fin r, μ m * (B m j * B m j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_eq_single m]
            · simp only [↓reduceIte, transpose_apply]
              ring
            · intro x _ hx
              simp [hx]
            · intro hm
              exact absurd (Finset.mem_univ _) hm
      _ = ∑ m : Fin r, ∑ j : Fin d, μ m * (B m j * B m j) := Finset.sum_comm
      _ = ∑ m : Fin r, μ m * ((Bᵀ *ᵥ Pi.single m 1) ⬝ᵥ (Bᵀ *ᵥ Pi.single m 1)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hBmj : (Bᵀ *ᵥ Pi.single m (1 : ℝ)) j = B m j := by
              simp only [mulVec, dotProduct, transpose_apply]
              rw [Finset.sum_eq_single m]
              · simp
              · intro x _ hx
                simp [Pi.single_eq_of_ne hx]
              · intro hm
                exact absurd (Finset.mem_univ _) hm
            rw [hBmj]
  have hsum_μ : ∑ m : Fin r, μ m ≤ (Bᵀ * diagonal μ * B).trace := by
    rw [htr_B]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1 : (Pi.single m (1 : ℝ) : Fin r → ℝ) ⬝ᵥ Pi.single m 1 = 1 := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hlb := hyperbolicGram_lower_bound hWTJW hX (Pi.single m 1)
    rw [h1] at hlb
    exact le_mul_of_one_le_right (hμ_pos m).le hlb
  have hsum_eq :
      ∑ m : Fin r, μ m = -(∑ j : Fin d, eig ⟨n + j.val, by omega⟩) := by
    rw [← Finset.sum_neg_distrib]
    have hbij : ∑ m : Fin r, μ m = ∑ j ∈ sNeg, -eig ⟨n + j.val, by omega⟩ := by
      refine Finset.sum_bij (fun m _ ↦ (eNeg m).val) (fun m _ ↦ (eNeg m).property)
        (fun m₁ _ m₂ _ h ↦ eNeg.injective (Subtype.ext h))
        (fun j hj ↦ ⟨eNeg.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
        (fun m _ ↦ rfl)
    have hsplit :
        (∑ j : Fin d, -eig ⟨n + j.val, by omega⟩) =
          ∑ j ∈ sNeg, -eig ⟨n + j.val, by omega⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ sNeg) fun j _ hj ↦ ?_
      have hle : eig ⟨n + j.val, by omega⟩ ≤ 0 :=
        indefinitePencilEigenvalues₀_nonpos n d A j.isLt
      have hnlt : ¬ eig ⟨n + j.val, by omega⟩ < 0 := by
        simpa [sNeg] using hj
      have heq0 : eig ⟨n + j.val, by omega⟩ = 0 := le_antisymm hle (not_lt.mp hnlt)
      simp [heq0]
    exact hbij.trans hsplit.symm
  rw [← hsum_eq]
  exact hsum_μ.trans htr_le

/-- **Eigenvector trace equality for indefinite pencils**: if `Xᵀ * J_{n,d} * X = -1` and
every column `j` of `X` is a generalized eigenvector
`A *ᵥ X_{·,j} = λ_{n+j} • (J_{n,d} *ᵥ X_{·,j})`, then
`(Xᵀ * A * X).trace = -(∑ j : Fin d, indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩)`. -/
theorem trace_transpose_mul_mul_eq_of_eigenvectors {n d : ℕ}
    (A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hX : Xᵀ * indefiniteSignature n d * X = -1)
    (heig : ∀ j : Fin d,
      A *ᵥ (fun r ↦ X r j) =
        indefinitePencilEigenvalues₀ n d A ⟨n + j.val, by omega⟩ •
          (indefiniteSignature n d *ᵥ (fun r ↦ X r j))) :
    (Xᵀ * A * X).trace =
      -(∑ j : Fin d, indefinitePencilEigenvalues₀ n d A ⟨n + j.val, by omega⟩) := by
  simp only [Matrix.trace, Matrix.diag, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcolA : (Xᵀ * A * X) j j = (fun r ↦ X r j) ⬝ᵥ (A *ᵥ (fun r ↦ X r j)) := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hcolJ : (Xᵀ * indefiniteSignature n d * X) j j =
      (fun r ↦ X r j) ⬝ᵥ (indefiniteSignature n d *ᵥ (fun r ↦ X r j)) := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hcolA, heig j, dotProduct_smul, smul_eq_mul, ← hcolJ, hX, Matrix.neg_apply,
    Matrix.one_apply_eq]
  ring

/-- **Existence of attaining generalized eigenvector matrix for `A.PosDef`**: whenever `A.PosDef`,
there exists `X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ` with `Xᵀ * J_{n,d} * X = -1`,
`A *ᵥ X_{·,j} = λ_{n+j} • (J_{n,d} *ᵥ X_{·,j})` for all `j : Fin d`, and
`(Xᵀ * A * X).trace = -(∑ j : Fin d, indefinitePencilEigenvalues₀ n d A ⟨n + j.1, by omega⟩)`. -/
theorem PosDef.exists_eigenvectors_indefinitePencil {n d : ℕ}
    {A : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hA : A.PosDef) :
    ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
      Xᵀ * indefiniteSignature n d * X = -1 ∧
      (∀ j : Fin d,
        A *ᵥ (fun r ↦ X r j) =
          indefinitePencilEigenvalues₀ n d A ⟨n + j.val, by omega⟩ •
            (indefiniteSignature n d *ᵥ (fun r ↦ X r j))) ∧
      (Xᵀ * A * X).trace =
        -(∑ j : Fin d, indefinitePencilEigenvalues₀ n d A ⟨n + j.val, by omega⟩) := by
  let idx : Fin d → Fin (n + d) := fun j ↦ ⟨n + j.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
    have := congrArg (Fin.val : Fin (n + d) → ℕ) h
    exact Fin.ext (by dsimp [idx] at this; omega)
  have hidx_neg : ∀ j : Fin d, indefinitePencilEigenvalues₀ n d A (idx j) < 0 :=
    fun j ↦ hA.indefinitePencilEigenvalues₀_neg j.isLt
  obtain ⟨_, hWJW, _, hcol_eig⟩ :=
    neg_eigenvector_family_spec hA.posSemidef idx hidx_inj hidx_neg
  refine ⟨_, hWJW, hcol_eig, trace_transpose_mul_mul_eq_of_eigenvectors A hWJW hcol_eig⟩

end SortedEigenvaluesAndTrace

end Matrix
