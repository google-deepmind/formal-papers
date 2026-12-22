/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Paige Householder Reflections and Backward-Error Orthogonalizations

This module develops Paige's augmented Householder reflections, row-stacked matrix–vector
compatibility for `Fin.append`, and Paige's backward-error orthogonalization theorem relating a
block-orthogonal factorization with residual perturbations to an exact orthonormal-column
factorization inside `namespace Matrix`. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `Matrix.paigeReflectVec`: augmented Householder reflection vector `v(i, u) = Fin.append (-eᵢ) u`.
* `Matrix.paigeReflect`: augmented Householder reflection matrix `P(i, u) = 1 - v(i, u) v(i, u)ᵀ`.

## Main results

* `Matrix.stackRows_mulVec`: compatibility of `Matrix.stackRows A B` multiplication with
  `Fin.append`.
* `Matrix.dotProduct_paigeReflectVec_self`, `Matrix.norm_paigeReflectVec`,
  `Matrix.paigeReflect_transpose`, `Matrix.paigeReflect_mul_self`,
  `Matrix.paigeReflect_mem_orthogonalGroup`, `Matrix.paigeReflect_mulVec`,
  `Matrix.paigeReflect_mulVec_self`, `Matrix.paigeReflect_mulVec_top_single_eq`,
  `Matrix.paigeReflect_mulVec_top_single_ne`, `Matrix.paigeReflect_mulVec_bot`: symmetry,
  unit-vector orthogonality and involution, and block coordinate actions of `Matrix.paigeReflect`.
* `Matrix.exists_orthonormalCols_add_mul_transpose_mul`: Paige's orthogonalization decomposition
  `P₂₁ + M * (P₁₁ᵀ * P₁₁) = U_bar` with `U_bar.IsOrthonormalCols`, `spectralNorm M ≤ 1`,
  `1 / 2 ≤ spectralNorm M` (when `0 < n`), and `spectralNorm (M * P₁₁ᵀ) ≤ 1`.
* `Matrix.exists_paige_backward_error`,
  `Matrix.exists_paige_backward_error_of_mem_orthogonalGroup`: `√2`-bounded backward-error
  orthogonalization theorems for block-orthogonal and full orthogonal-group factorizations.
* `Matrix.exists_paige_decomp_fin_two`, `Matrix.exists_paigeReflect_fin_two`: concrete `n = m = 2`
  non-diagonal witnesses establishing non-vacuity and sharpness of the bounds.

## References

* C. C. Paige, "A useful form of unitary matrix obtained from any sequence of unit 2-norm
  n-vectors", *SIAM J. Matrix Anal. Appl.* (2009).
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, Chapter 5, ISBN 978-1-4214-0794-4.
* Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*,
  arXiv:2303.06943 (2023) (source licensed under CC BY 4.0).

## Tags

Paige reflection, augmented Householder, backward error, orthogonalization, singular value
decomposition
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Private `Fin.append` Helpers and Row-Stacked Matrix Action -/

section StackHelpers

private lemma append_apply_lt {α : Type*} {n m : ℕ} (a : Fin n → α) (b : Fin m → α)
    {k : Fin (n + m)} (hk : k.val < n) :
    Fin.append a b k = a ⟨k.val, hk⟩ :=
  have hk_eq : k = Fin.castAdd m ⟨k.val, hk⟩ := Fin.ext rfl
  (congrArg (Fin.append a b) hk_eq).trans (Fin.append_left a b ⟨k.val, hk⟩)

private lemma append_apply_ge {α : Type*} {n m : ℕ} (a : Fin n → α) (b : Fin m → α)
    {k : Fin (n + m)} (hk : n ≤ k.val) :
    Fin.append a b k = b ⟨k.val - n, by omega⟩ :=
  have hk_eq : k = Fin.natAdd n ⟨k.val - n, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  (congrArg (Fin.append a b) hk_eq).trans (Fin.append_right a b ⟨k.val - n, by omega⟩)

private lemma dotProduct_append {n m : ℕ} (a₁ a₂ : Fin n → ℝ) (b₁ b₂ : Fin m → ℝ) :
    dotProduct (Fin.append a₁ b₁) (Fin.append a₂ b₂) =
      dotProduct a₁ a₂ + dotProduct b₁ b₂ := by
  rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type, dotProduct]

private lemma norm_sq_append {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Fin.append a b)‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]

/-- Action of a row-stacked matrix `stackRows A B` on a vector `x` equals the concatenated vector
`Fin.append (A *ᵥ x) (B *ᵥ x)`. -/
@[simp, grind =]
theorem stackRows_mulVec {n m p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) :
    stackRows A B *ᵥ x = Fin.append (A *ᵥ x) (B *ᵥ x) := by
  funext k
  rw [Matrix.mulVec, dotProduct]
  by_cases hk : k.val < n
  · simp [append_apply_lt, stackRows_apply, hk, Matrix.mulVec, dotProduct]
  · have hge : n ≤ k.val := not_lt.mp hk
    simp [append_apply_ge _ _ hge, stackRows_apply, hk, Matrix.mulVec, dotProduct]

end StackHelpers

/-! ### 2. Paige Householder Reflections (`Matrix.paigeReflectVec`, `Matrix.paigeReflect`) -/

section PaigeReflect

/-- The augmented Householder reflection vector `v(i, u) = Fin.append (-eᵢ) u ∈ ℝⁿ⁺ᵐ` associated
with top-block coordinate `i : Fin n` and bottom-block vector `u : Fin m → ℝ`. -/
@[expose] def paigeReflectVec {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.append (-Pi.single i (1 : ℝ)) u

/-- Definitional expansion of `Matrix.paigeReflectVec`. -/
theorem paigeReflectVec_def {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) :
    paigeReflectVec i u = Fin.append (-Pi.single i (1 : ℝ)) u :=
  rfl

/-- Explicit piecewise coordinate formula for `Matrix.paigeReflectVec`. -/
theorem paigeReflectVec_apply {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) (k : Fin (n + m)) :
    paigeReflectVec i u k =
      if h : k.val < n then (if (⟨k.val, h⟩ : Fin n) = i then -1 else 0)
      else u ⟨k.val - n, by omega⟩ := by
  rw [paigeReflectVec_def]
  by_cases hk : k.val < n
  · rw [dite_eq_left hk, append_apply_lt _ _ hk]
    simp only [Pi.neg_apply, Pi.single_apply]
    split_ifs <;> simp
  · have hge : n ≤ k.val := not_lt.mp hk
    rw [dite_eq_right hk, append_apply_ge _ _ hge]

/-- Evaluation of `Matrix.paigeReflectVec i u` on the top block `k.1 < n`. -/
@[simp, grind =]
theorem paigeReflectVec_apply_top {n m : ℕ} (i : Fin n) (u : Fin m → ℝ)
    {k : Fin (n + m)} (hk : k.val < n) :
    paigeReflectVec i u k = if (⟨k.val, hk⟩ : Fin n) = i then -1 else 0 := by
  rw [paigeReflectVec_apply, dite_eq_left hk]

/-- Evaluation of `Matrix.paigeReflectVec i u` on the bottom block `n ≤ k.1`. -/
@[simp, grind =]
theorem paigeReflectVec_apply_bot {n m : ℕ} (i : Fin n) (u : Fin m → ℝ)
    {k : Fin (n + m)} (hk : n ≤ k.val) :
    paigeReflectVec i u k = u ⟨k.val - n, by omega⟩ := by
  rw [paigeReflectVec_apply, dite_eq_right (not_lt.mpr hk)]

/-- For a unit vector `u` (`dotProduct u u = 1`), the Paige reflection vector satisfies
`v(i, u) ⬝ᵥ v(i, u) = 2`. -/
theorem dotProduct_paigeReflectVec_self {n m : ℕ} (i : Fin n) {u : Fin m → ℝ}
    (hu : dotProduct u u = 1) :
    dotProduct (paigeReflectVec i u) (paigeReflectVec i u) = 2 := by
  rw [paigeReflectVec_def, dotProduct_append, hu]
  have htop : dotProduct (-Pi.single i (1 : ℝ)) (-Pi.single i (1 : ℝ)) = 1 := by
    rw [dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_single, mul_one, Pi.single_eq_same]
  rw [htop]
  norm_num

/-- For a unit vector `u` (`dotProduct u u = 1`), the Paige reflection vector has Euclidean norm
`√2`. -/
theorem norm_paigeReflectVec {n m : ℕ} (i : Fin n) {u : Fin m → ℝ} (hu : dotProduct u u = 1) :
    ‖WithLp.toLp 2 (paigeReflectVec i u)‖ = Real.sqrt 2 := by
  have hsq : ‖WithLp.toLp 2 (paigeReflectVec i u)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot := dotProduct_paigeReflectVec_self i hu
    have hsum :
        (∑ x : Fin (n + m), ‖(WithLp.toLp 2 (paigeReflectVec i u)) x‖ ^ 2) =
          dotProduct (paigeReflectVec i u) (paigeReflectVec i u) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsum, hdot]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
    (by rw [hsq, Real.sq_sqrt (by norm_num)])

/-- Paige's augmented Householder reflection `P(i, u) = I - v(i, u) v(i, u)ᵀ` in
`M_{(n+m) × (n+m)}(ℝ)`. When `u` is a unit vector, `‖v(i, u)‖² = 2`, so the Householder scaling
factor `2 / ‖v‖²` equals `1`. -/
@[expose] def paigeReflect {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  1 - Matrix.vecMulVec (paigeReflectVec i u) (paigeReflectVec i u)

/-- Definitional expansion of `Matrix.paigeReflect`. -/
theorem paigeReflect_def {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) :
    paigeReflect i u = 1 - Matrix.vecMulVec (paigeReflectVec i u) (paigeReflectVec i u) :=
  rfl

/-- Entrywise formula for `Matrix.paigeReflect`. -/
@[simp, grind =]
theorem paigeReflect_apply {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) (a b : Fin (n + m)) :
    paigeReflect i u a b =
      (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) a b -
        paigeReflectVec i u a * paigeReflectVec i u b :=
  rfl

/-- Every Paige reflection matrix is symmetric: `(paigeReflect i u)ᵀ = paigeReflect i u`. -/
@[simp, grind =]
theorem paigeReflect_transpose {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) :
    (paigeReflect i u)ᵀ = paigeReflect i u := by
  ext a b
  simp only [Matrix.transpose_apply, paigeReflect_apply, Matrix.one_apply, eq_comm]
  ring

/-- For a unit vector `u` (`dotProduct u u = 1`), `paigeReflect i u` is an involution:
`P(i, u) * P(i, u) = 1`. -/
theorem paigeReflect_mul_self {n m : ℕ} (i : Fin n) {u : Fin m → ℝ} (hu : dotProduct u u = 1) :
    paigeReflect i u * paigeReflect i u = 1 := by
  rw [paigeReflect_def, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hvv :
      Matrix.vecMulVec (paigeReflectVec i u) (paigeReflectVec i u) *
          Matrix.vecMulVec (paigeReflectVec i u) (paigeReflectVec i u) =
        (2 : ℝ) • Matrix.vecMulVec (paigeReflectVec i u) (paigeReflectVec i u) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum :
        ∑ k : Fin (n + m),
            paigeReflectVec i u a * paigeReflectVec i u k *
              (paigeReflectVec i u k * paigeReflectVec i u b) =
          (dotProduct (paigeReflectVec i u) (paigeReflectVec i u)) *
            (paigeReflectVec i u a * paigeReflectVec i u b) := by
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, dotProduct_paigeReflectVec_self i hu]
  rw [hvv]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For a unit vector `u` (`dotProduct u u = 1`), `paigeReflect i u` lies in the real orthogonal
group `Matrix.orthogonalGroup (Fin (n + m)) ℝ`. -/
theorem paigeReflect_mem_orthogonalGroup {n m : ℕ} (i : Fin n) {u : Fin m → ℝ}
    (hu : dotProduct u u = 1) :
    paigeReflect i u ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, paigeReflect_transpose]
  exact paigeReflect_mul_self i hu

/-- Matrix–vector action of `paigeReflect i u`:
`P(i, u) *ᵥ x = x - (v(i, u) ⬝ᵥ x) • v(i, u)`. -/
theorem paigeReflect_mulVec {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) (x : Fin (n + m) → ℝ) :
    paigeReflect i u *ᵥ x =
      x - (dotProduct (paigeReflectVec i u) x) • paigeReflectVec i u := by
  rw [paigeReflect_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  funext k
  simp

/-- For a unit vector `u` (`dotProduct u u = 1`), `paigeReflect i u` negates its defining vector
`paigeReflectVec i u`. -/
theorem paigeReflect_mulVec_self {n m : ℕ} (i : Fin n) {u : Fin m → ℝ}
    (hu : dotProduct u u = 1) :
    paigeReflect i u *ᵥ paigeReflectVec i u = -paigeReflectVec i u := by
  rw [paigeReflect_mulVec, dotProduct_paigeReflectVec_self i hu]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

/-- `paigeReflect i u` maps the `i`-th top-block standard basis vector `Fin.append eᵢ 0` to the
bottom-block vector `Fin.append 0 u` (independently of `‖u‖`). -/
@[simp, grind =]
theorem paigeReflect_mulVec_top_single_eq {n m : ℕ} (i : Fin n) (u : Fin m → ℝ) :
    paigeReflect i u *ᵥ Fin.append (Pi.single i (1 : ℝ)) (0 : Fin m → ℝ) =
      Fin.append (0 : Fin n → ℝ) u := by
  rw [paigeReflect_mulVec, paigeReflectVec_def, dotProduct_append, dotProduct_zero, add_zero,
    neg_dotProduct, dotProduct_single, mul_one, Pi.single_eq_same]
  funext k
  by_cases hk : k.val < n
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, append_apply_lt _ _ hk,
      Pi.zero_apply, Pi.neg_apply]
    ring
  · have hge : n ≤ k.val := not_lt.mp hk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, append_apply_ge _ _ hge,
      Pi.zero_apply]
    ring

/-- For `j ≠ i`, `paigeReflect i u` fixes the `j`-th top-block standard basis vector
`Fin.append eⱼ 0`. -/
theorem paigeReflect_mulVec_top_single_ne {n m : ℕ} {i j : Fin n} (hji : j ≠ i)
    (u : Fin m → ℝ) :
    paigeReflect i u *ᵥ Fin.append (Pi.single j (1 : ℝ)) (0 : Fin m → ℝ) =
      Fin.append (Pi.single j (1 : ℝ)) (0 : Fin m → ℝ) := by
  rw [paigeReflect_mulVec, paigeReflectVec_def, dotProduct_append, dotProduct_zero, add_zero,
    neg_dotProduct, dotProduct_single, mul_one, Pi.single_eq_of_ne hji, neg_zero, zero_smul,
    sub_zero]

/-- Action of `paigeReflect i u` on a purely bottom-block vector `Fin.append 0 w`:
`P(i, u) *ᵥ Fin.append 0 w = Fin.append 0 w - (u ⬝ᵥ w) • paigeReflectVec i u`. -/
theorem paigeReflect_mulVec_bot {n m : ℕ} (i : Fin n) (u w : Fin m → ℝ) :
    paigeReflect i u *ᵥ Fin.append (0 : Fin n → ℝ) w =
      Fin.append (0 : Fin n → ℝ) w - (dotProduct u w) • paigeReflectVec i u := by
  rw [paigeReflect_mulVec, paigeReflectVec_def, dotProduct_append, dotProduct_zero, zero_add]

end PaigeReflect

/-! ### 3. Paige's Orthogonalization Decomposition and Backward-Error Bounds -/

section PaigeTheorem

private lemma spectralNorm_diagonal_le {n : ℕ} {d : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, |d i| ≤ c) : spectralNorm (Matrix.diagonal d) ≤ c := by
  refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    change (Matrix.diagonal d *ᵥ x.ofLp) i = d i * x.ofLp i
    exact Matrix.mulVec_diagonal d x.ofLp i
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)

private lemma abs_le_spectralNorm_diagonal {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    |d i| ≤ spectralNorm (Matrix.diagonal d) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have happly : (Matrix.diagonal d).toEuclideanLin e = d i • e := by
    ext j
    change (Matrix.diagonal d *ᵥ e.ofLp) j = (d i • e).ofLp j
    rw [Matrix.mulVec_diagonal]
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal d) e
  rw [happly, norm_smul, Real.norm_eq_abs, he, mul_one, mul_one] at hle
  exact hle

private lemma norm_sq_toEuclideanLin_stackRows {n m p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖(stackRows A B).toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin x‖ ^ 2 := by
  have hvec : (stackRows A B).toEuclideanLin x =
      WithLp.toLp 2 (Fin.append (A *ᵥ x.ofLp) (B *ᵥ x.ofLp)) := by
    ext k
    change (stackRows A B *ᵥ x.ofLp) k = Fin.append (A *ᵥ x.ofLp) (B *ᵥ x.ofLp) k
    rw [stackRows_mulVec]
  rw [hvec, norm_sq_append]
  rfl

private lemma spectralNorm_le_one_of_transpose_mul_add_eq_one {n m : ℕ}
    {P₁₁ : Matrix (Fin n) (Fin n) ℝ} {P₂₁ : Matrix (Fin m) (Fin n) ℝ}
    (hP : P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1) :
    spectralNorm P₁₁ ≤ 1 ∧ spectralNorm P₂₁ ≤ 1 := by
  have hnorm_sum : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖P₁₁.toEuclideanLin x‖ ^ 2 + ‖P₂₁.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    have hstack : (stackRows P₁₁ P₂₁).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_stackRows_mul_stackRows, hP]
    have hiso : ‖(stackRows P₁₁ P₂₁).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 :=
      hstack.norm_toEuclideanLin x ▸ rfl
    rw [← norm_sq_toEuclideanLin_stackRows, hiso]
  refine ⟨(Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_,
    (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_⟩
  · rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [hnorm_sum x, sq_nonneg ‖P₂₁.toEuclideanLin x‖])
  · rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [hnorm_sum x, sq_nonneg ‖P₁₁.toEuclideanLin x‖])

/-- **Paige's orthogonalization decomposition** (Paige 2009): given `n ≤ m` and real matrices
`P₁₁ ∈ M_{n × n}(ℝ)`, `P₂₁ ∈ M_{m × n}(ℝ)` satisfying `P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1`, there exist
`U_bar, M ∈ M_{m × n}(ℝ)` such that `U_bar` has orthonormal columns, `spectralNorm M ≤ 1`,
`1 / 2 ≤ spectralNorm M` whenever `0 < n`, `P₂₁ + M * (P₁₁ᵀ * P₁₁) = U_bar`, and
`spectralNorm (M * P₁₁ᵀ) ≤ 1`. -/
theorem exists_orthonormalCols_add_mul_transpose_mul {n m : ℕ} (hnm : n ≤ m)
    (P₁₁ : Matrix (Fin n) (Fin n) ℝ) (P₂₁ : Matrix (Fin m) (Fin n) ℝ)
    (hP : P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1) :
    ∃ U_bar M : Matrix (Fin m) (Fin n) ℝ,
      U_bar.IsOrthonormalCols ∧
      spectralNorm M ≤ 1 ∧
      (0 < n → (1 / 2 : ℝ) ≤ spectralNorm M) ∧
      P₂₁ + M * (P₁₁ᵀ * P₁₁) = U_bar ∧
      spectralNorm (M * P₁₁ᵀ) ≤ 1 := by
  -- Step 1: Extract a compact SVD `P₂₁ = D₀.U * diag(D₀.s) * D₀.Vᵀ` with `0 ≤ D₀.s i ≤ 1`.
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD P₂₁
  have hthin := hD.toOrderedThinSVD
  have hmin : min m n = n := Nat.min_eq_right hnm
  let D₀ : CompactSVD m n n := D.toThin.castRank hmin
  have hD₀ : D₀.IsCompactSVD P₂₁ := hthin.1.castRank hmin
  rcases hD₀ with ⟨hU₁, hW_orth, hs_nonneg, hP₂₁_eval⟩
  have hPnorm : spectralNorm P₁₁ ≤ 1 ∧ spectralNorm P₂₁ ≤ 1 :=
    spectralNorm_le_one_of_transpose_mul_add_eq_one hP
  have hW_mem : D₀.V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hW_orth)
  have hW_mul_trans : D₀.V * D₀.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW_mem
  have hs_le_one : ∀ i : Fin n, D₀.s i ≤ 1 := by
    intro i
    have hdiag_norm : spectralNorm (Matrix.diagonal D₀.s) = spectralNorm P₂₁ := by
      rw [hP₂₁_eval, CompactSVD.eval_def, hW_orth.spectralNorm_mul_transpose_right,
        hU₁.spectralNorm_mul_left]
    have habs : |D₀.s i| ≤ spectralNorm P₂₁ := by
      rw [← hdiag_norm]
      exact abs_le_spectralNorm_diagonal D₀.s i
    exact (le_abs_self _).trans (habs.trans hPnorm.2)
  -- Step 2: Construct `U_bar = D₀.U * D₀.Vᵀ` and `M = D₀.U * diag((1 + sᵢ)⁻¹) * D₀.Vᵀ`.
  let U_bar : Matrix (Fin m) (Fin n) ℝ := D₀.U * D₀.Vᵀ
  let d : Fin n → ℝ := fun i ↦ (1 + D₀.s i)⁻¹
  let M : Matrix (Fin m) (Fin n) ℝ := D₀.U * Matrix.diagonal d * D₀.Vᵀ
  have hU_bar_orth : U_bar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc D₀.Uᵀ, Matrix.isOrthonormalCols_iff.mp hU₁,
      Matrix.one_mul, hW_mul_trans]
  -- Step 3: Establish spectral-norm bounds `1 / 2 ≤ spectralNorm M ≤ 1` (when `0 < n`).
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ inv_pos.mpr (by linarith [hs_nonneg i])
  have hd_le_one : ∀ i : Fin n, d i ≤ 1 := fun i ↦
    inv_le_one_of_one_le₀ (by linarith [hs_nonneg i])
  have hd_ge_half : ∀ i : Fin n, (1 / 2 : ℝ) ≤ d i := fun i ↦ by
    rw [one_div]
    exact inv_anti₀ (by linarith [hs_nonneg i]) (by linarith [hs_le_one i])
  have hM_norm_eq : spectralNorm M = spectralNorm (Matrix.diagonal d) := by
    dsimp [M]
    rw [hW_orth.spectralNorm_mul_transpose_right, hU₁.spectralNorm_mul_left]
  have hM_le_one : spectralNorm M ≤ 1 := by
    rw [hM_norm_eq]
    refine spectralNorm_diagonal_le zero_le_one fun i ↦ ?_
    rw [abs_of_pos (hd_pos i)]
    exact hd_le_one i
  have hM_ge_half : 0 < n → (1 / 2 : ℝ) ≤ spectralNorm M := fun hn ↦ by
    rw [hM_norm_eq]
    have h0 : |d ⟨0, hn⟩| ≤ spectralNorm (Matrix.diagonal d) :=
      abs_le_spectralNorm_diagonal d ⟨0, hn⟩
    rw [abs_of_pos (hd_pos ⟨0, hn⟩)] at h0
    exact (hd_ge_half ⟨0, hn⟩).trans h0
  -- Step 4: Verify the orthogonalization identity `P₂₁ + M * (P₁₁ᵀ * P₁₁) = U_bar`.
  have hP₂₁_gram : P₂₁ᵀ * P₂₁ = D₀.V * Matrix.diagonal (fun i ↦ D₀.s i ^ 2) * D₀.Vᵀ := by
    rw [hP₂₁_eval, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc
      D₀.V * (Matrix.diagonal D₀.s * D₀.Uᵀ) * (D₀.U * Matrix.diagonal D₀.s * D₀.Vᵀ)
          = D₀.V * Matrix.diagonal D₀.s * (D₀.Uᵀ * D₀.U) * Matrix.diagonal D₀.s * D₀.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D₀.V * (Matrix.diagonal D₀.s * Matrix.diagonal D₀.s) * D₀.Vᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hU₁, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D₀.V * Matrix.diagonal (fun i ↦ D₀.s i ^ 2) * D₀.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3
            funext i
            exact (sq (D₀.s i)).symm
  have hP₁₁_gram : P₁₁ᵀ * P₁₁ = D₀.V * Matrix.diagonal (fun i ↦ 1 - D₀.s i ^ 2) * D₀.Vᵀ := by
    have hsub : P₁₁ᵀ * P₁₁ = 1 - P₂₁ᵀ * P₂₁ := eq_sub_of_add_eq hP
    rw [hsub, hP₂₁_gram, ← hW_mul_trans]
    calc
      D₀.V * D₀.Vᵀ - D₀.V * Matrix.diagonal (fun i ↦ D₀.s i ^ 2) * D₀.Vᵀ
          = D₀.V * (1 - Matrix.diagonal (fun i ↦ D₀.s i ^ 2)) * D₀.Vᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = D₀.V * Matrix.diagonal (fun i ↦ 1 - D₀.s i ^ 2) * D₀.Vᵀ := by
            congr 2
            ext a b
            by_cases hab : a = b <;> simp [hab]
  have hdecomp : P₂₁ + M * (P₁₁ᵀ * P₁₁) = U_bar := by
    have hMP : M * (P₁₁ᵀ * P₁₁) = D₀.U * Matrix.diagonal (fun i ↦ 1 - D₀.s i) * D₀.Vᵀ := by
      rw [hP₁₁_gram]
      dsimp [M]
      calc
        D₀.U * Matrix.diagonal d * D₀.Vᵀ *
            (D₀.V * Matrix.diagonal (fun i ↦ 1 - D₀.s i ^ 2) * D₀.Vᵀ)
            = D₀.U * Matrix.diagonal d * (D₀.Vᵀ * D₀.V) *
                Matrix.diagonal (fun i ↦ 1 - D₀.s i ^ 2) * D₀.Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = D₀.U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ 1 - D₀.s i ^ 2)) * D₀.Vᵀ := by
              rw [Matrix.isOrthonormalCols_iff.mp hW_orth, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = D₀.U * Matrix.diagonal (fun i ↦ 1 - D₀.s i) * D₀.Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 3
              funext i
              dsimp [d]
              have hne : 1 + D₀.s i ≠ 0 := by linarith [hs_nonneg i]
              field_simp [hne]
              ring
    rw [hMP, hP₂₁_eval, CompactSVD.eval_def]
    calc
      D₀.U * Matrix.diagonal D₀.s * D₀.Vᵀ + D₀.U * Matrix.diagonal (fun i ↦ 1 - D₀.s i) * D₀.Vᵀ
          = D₀.U * (Matrix.diagonal D₀.s + Matrix.diagonal (fun i ↦ 1 - D₀.s i)) * D₀.Vᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = D₀.U * (1 : Matrix (Fin n) (Fin n) ℝ) * D₀.Vᵀ := by
            congr 2
            ext a b
            by_cases hab : a = b
            · subst hab; simp
            · simp [hab]
      _ = U_bar := by rw [Matrix.mul_one]
  -- Step 5: Bound `spectralNorm (M * P₁₁ᵀ) ≤ 1` by submultiplicativity.
  have hMP₁₁_le_one : spectralNorm (M * P₁₁ᵀ) ≤ 1 := by
    calc
      spectralNorm (M * P₁₁ᵀ) ≤ spectralNorm M * spectralNorm P₁₁ᵀ :=
        Matrix.spectralNorm_mul_le M P₁₁ᵀ
      _ = spectralNorm M * spectralNorm P₁₁ := by rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul hM_le_one hPnorm.1 (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨U_bar, M, hU_bar_orth, hM_le_one, hM_ge_half, hdecomp, hMP₁₁_le_one⟩

/-- **Paige's backward-error orthogonalization theorem** (Paige 2009): given `n ≤ m`,
`P₁₁ ∈ M_{n × n}(ℝ)`, `P₂₁ ∈ M_{m × n}(ℝ)` with `P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1`, and matrices
`A, F₂ ∈ M_{m × n}(ℝ)`, `B, F₁ ∈ M_{n × n}(ℝ)` satisfying `F₁ = P₁₁ * B` and `A + F₂ = P₂₁ * B`,
there exist `U_bar, M ∈ M_{m × n}(ℝ)` such that `U_bar` has orthonormal columns,
`spectralNorm M ≤ 1`, `1 / 2 ≤ spectralNorm M` whenever `0 < n`,
`A + (M * P₁₁ᵀ * F₁ + F₂) = U_bar * B`, and
`spectralNorm (M * P₁₁ᵀ * F₁ + F₂) ≤ √2 * spectralNorm (stackRows F₁ F₂)`. -/
theorem exists_paige_backward_error {n m : ℕ} (hnm : n ≤ m)
    (P₁₁ : Matrix (Fin n) (Fin n) ℝ) (P₂₁ : Matrix (Fin m) (Fin n) ℝ)
    (hP : P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (F₁ : Matrix (Fin n) (Fin n) ℝ) (F₂ : Matrix (Fin m) (Fin n) ℝ)
    (hF₁ : F₁ = P₁₁ * B) (hF₂ : A + F₂ = P₂₁ * B) :
    ∃ U_bar M : Matrix (Fin m) (Fin n) ℝ,
      U_bar.IsOrthonormalCols ∧
      spectralNorm M ≤ 1 ∧
      (0 < n → (1 / 2 : ℝ) ≤ spectralNorm M) ∧
      A + (M * P₁₁ᵀ * F₁ + F₂) = U_bar * B ∧
      spectralNorm (M * P₁₁ᵀ * F₁ + F₂) ≤ Real.sqrt 2 * spectralNorm (stackRows F₁ F₂) := by
  -- Step 1: Apply Paige's orthogonalization decomposition to `(P₁₁, P₂₁)`.
  obtain ⟨U_bar, M, hU_bar, hM_le, hM_ge, hdecomp, hMP₁₁_le⟩ :=
    exists_orthonormalCols_add_mul_transpose_mul hnm P₁₁ P₂₁ hP
  -- Step 2: Recombine `F₁ = P₁₁ * B` and `A + F₂ = P₂₁ * B` into the backward-error factorization.
  have hfact : A + (M * P₁₁ᵀ * F₁ + F₂) = U_bar * B := by
    calc
      A + (M * P₁₁ᵀ * F₁ + F₂) = (A + F₂) + M * P₁₁ᵀ * F₁ := by abel
      _ = P₂₁ * B + M * P₁₁ᵀ * (P₁₁ * B) := by rw [hF₂, hF₁]
      _ = (P₂₁ + M * (P₁₁ᵀ * P₁₁)) * B := by rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = U_bar * B := by rw [hdecomp]
  -- Step 3: Bound `spectralNorm (M * P₁₁ᵀ * F₁ + F₂) ≤ √2 * spectralNorm (stackRows F₁ F₂)`.
  have hbound :
      spectralNorm (M * P₁₁ᵀ * F₁ + F₂) ≤ Real.sqrt 2 * spectralNorm (stackRows F₁ F₂) := by
    refine (Matrix.spectralNorm_le_iff
      (mul_nonneg (Real.sqrt_nonneg 2) (Matrix.spectralNorm_nonneg _))).mpr fun x ↦ ?_
    have hsplit : (M * P₁₁ᵀ * F₁ + F₂).toEuclideanLin x =
        (M * P₁₁ᵀ).toEuclideanLin (F₁.toEuclideanLin x) + F₂.toEuclideanLin x := by
      ext i
      change ((M * P₁₁ᵀ * F₁ + F₂) *ᵥ x.ofLp) i =
        ((M * P₁₁ᵀ) *ᵥ (F₁ *ᵥ x.ofLp)) i + (F₂ *ᵥ x.ofLp) i
      rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_mulVec]
    have htri : ‖(M * P₁₁ᵀ * F₁ + F₂).toEuclideanLin x‖ ≤
        ‖F₁.toEuclideanLin x‖ + ‖F₂.toEuclideanLin x‖ := by
      rw [hsplit]
      calc
        ‖(M * P₁₁ᵀ).toEuclideanLin (F₁.toEuclideanLin x) + F₂.toEuclideanLin x‖
            ≤ ‖(M * P₁₁ᵀ).toEuclideanLin (F₁.toEuclideanLin x)‖ + ‖F₂.toEuclideanLin x‖ :=
          norm_add_le _ _
        _ ≤ spectralNorm (M * P₁₁ᵀ) * ‖F₁.toEuclideanLin x‖ + ‖F₂.toEuclideanLin x‖ := by
          gcongr
          exact Matrix.norm_toEuclideanLin_le_spectralNorm _ _
        _ ≤ 1 * ‖F₁.toEuclideanLin x‖ + ‖F₂.toEuclideanLin x‖ := by gcongr
        _ = ‖F₁.toEuclideanLin x‖ + ‖F₂.toEuclideanLin x‖ := by rw [one_mul]
    have hcs : ‖F₁.toEuclideanLin x‖ + ‖F₂.toEuclideanLin x‖ ≤
        Real.sqrt 2 * ‖(stackRows F₁ F₂).toEuclideanLin x‖ := by
      refine (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_toEuclideanLin_stackRows]
      nlinarith [sq_nonneg (‖F₁.toEuclideanLin x‖ - ‖F₂.toEuclideanLin x‖)]
    calc
      ‖(M * P₁₁ᵀ * F₁ + F₂).toEuclideanLin x‖
          ≤ ‖F₁.toEuclideanLin x‖ + ‖F₂.toEuclideanLin x‖ := htri
      _ ≤ Real.sqrt 2 * ‖(stackRows F₁ F₂).toEuclideanLin x‖ := hcs
      _ ≤ Real.sqrt 2 * (spectralNorm (stackRows F₁ F₂) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ x)
          (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * spectralNorm (stackRows F₁ F₂) * ‖x‖ := (mul_assoc _ _ _).symm
  exact ⟨U_bar, M, hU_bar, hM_le, hM_ge, hfact, hbound⟩

/-- **Orthogonal-group corollary of Paige's backward-error theorem**: given `n ≤ m`, an orthogonal
matrix `P ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ`, and matrices `A ∈ M_{m × n}(ℝ)`,
`B ∈ M_{n × n}(ℝ)`, `F ∈ M_{(n + m) × n}(ℝ)` satisfying `stackRows 0 A + F = P * stackRows B 0`,
let `P₁₁` and `P₂₁` be the top-left `n × n` and bottom-left `m × n` blocks of `P`, and `F₁`, `F₂`
the top `n × n` and bottom `m × n` blocks of `F`. Then there exist `U_bar, M ∈ M_{m × n}(ℝ)` with
`U_bar.IsOrthonormalCols`, `spectralNorm M ≤ 1`, `1 / 2 ≤ spectralNorm M` when `0 < n`,
`A + (M * P₁₁ᵀ * F₁ + F₂) = U_bar * B`, and
`spectralNorm (M * P₁₁ᵀ * F₁ + F₂) ≤ √2 * spectralNorm F`. -/
theorem exists_paige_backward_error_of_mem_orthogonalGroup {n m : ℕ} (hnm : n ≤ m)
    (P : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (F : Matrix (Fin (n + m)) (Fin n) ℝ)
    (hEq : stackRows (0 : Matrix (Fin n) (Fin n) ℝ) A + F =
      P * stackRows B (0 : Matrix (Fin m) (Fin n) ℝ)) :
    let P₁₁ : Matrix (Fin n) (Fin n) ℝ := P.submatrix (Fin.castAdd m) (Fin.castAdd m)
    let F₁ : Matrix (Fin n) (Fin n) ℝ := F.submatrix (Fin.castAdd m) id
    let F₂ : Matrix (Fin m) (Fin n) ℝ := F.submatrix (Fin.natAdd n) id
    ∃ U_bar M : Matrix (Fin m) (Fin n) ℝ,
      U_bar.IsOrthonormalCols ∧
      spectralNorm M ≤ 1 ∧
      (0 < n → (1 / 2 : ℝ) ≤ spectralNorm M) ∧
      A + (M * P₁₁ᵀ * F₁ + F₂) = U_bar * B ∧
      spectralNorm (M * P₁₁ᵀ * F₁ + F₂) ≤ Real.sqrt 2 * spectralNorm F := by
  intro P₁₁ F₁ F₂
  let P₂₁ : Matrix (Fin m) (Fin n) ℝ := P.submatrix (Fin.natAdd n) (Fin.castAdd m)
  -- Step 1: Restrict `Pᵀ * P = 1` to the leading `n` columns (`P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1`).
  have hPgram : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n + m)) ℝ).mp hP
  have hP₁₂_gram : P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1 := by
    rw [← Matrix.transpose_stackRows_mul_stackRows]
    have hstackP : stackRows P₁₁ P₂₁ = P.submatrix id (Fin.castAdd m) := by
      ext i j
      rw [Matrix.stackRows_apply, Matrix.submatrix_apply, id_eq]
      split_ifs with hi
      · rfl
      · simp only [P₂₁, Matrix.submatrix_apply]
        congr 1
        exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [hstackP]
    ext a b
    have hab := congrFun (congrFun hPgram (Fin.castAdd m a)) (Fin.castAdd m b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castAdd_injective n m).eq_iff] using hab
  -- Step 2: Reassemble `F = stackRows F₁ F₂` and match top/bottom blocks in `hEq`.
  have hFstack : stackRows F₁ F₂ = F := by
    ext i j
    rw [Matrix.stackRows_apply]
    split_ifs with hi
    · rfl
    · simp only [F₂, Matrix.submatrix_apply, id_eq]
      congr 1
      exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  have hPB : P * stackRows B (0 : Matrix (Fin m) (Fin n) ℝ) = stackRows (P₁₁ * B) (P₂₁ * B) := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.stackRows_apply, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_natAdd,
      show ∀ x : Fin m, ¬ n + x.val < n from fun x ↦ by omega, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    split_ifs with hi
    · simp only [Matrix.mul_apply, P₁₁, Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx : i = Fin.castAdd m ⟨i.val, hi⟩ := Fin.ext rfl
      rw [← hidx]
    · simp only [Matrix.mul_apply, P₂₁, Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx : i = Fin.natAdd n ⟨i.val - n, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [← hidx]
  have hblocks : stackRows F₁ (A + F₂) = stackRows (P₁₁ * B) (P₂₁ * B) := by
    have hadd : stackRows (0 : Matrix (Fin n) (Fin n) ℝ) A + stackRows F₁ F₂ =
        stackRows F₁ (A + F₂) := by
      ext i j
      rw [Matrix.add_apply, Matrix.stackRows_apply, Matrix.stackRows_apply, Matrix.stackRows_apply]
      split_ifs with hi <;> simp
    rw [← hadd, hFstack, hEq, hPB]
  obtain ⟨hF₁, hF₂⟩ := Matrix.stackRows_eq_iff.mp hblocks
  simpa only [hFstack] using
    exists_paige_backward_error hnm P₁₁ P₂₁ hP₁₂_gram A B F₁ F₂ hF₁ hF₂

end PaigeTheorem

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `n = m = 2` non-diagonal witness for `exists_orthonormalCols_add_mul_transpose_mul`
using scaled Givens blocks `P₁₁ = (3/5) · G`, `P₂₁ = (4/5) · G` with `s₀ = s₁ = 4/5 ∈ (0, 1)`,
yielding `P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1` and `1/2 ≤ spectralNorm M ≤ 1`. -/
theorem exists_paige_decomp_fin_two :
    ∃ P₁₁ P₂₁ U_bar M : Matrix (Fin 2) (Fin 2) ℝ,
      P₁₁ 0 1 ≠ 0 ∧
      P₂₁ 0 1 ≠ 0 ∧
      P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1 ∧
      U_bar.IsOrthonormalCols ∧
      (1 / 2 : ℝ) ≤ spectralNorm M ∧
      spectralNorm M ≤ 1 ∧
      P₂₁ + M * (P₁₁ᵀ * P₁₁) = U_bar ∧
      spectralNorm (M * P₁₁ᵀ) ≤ 1 := by
  let P₁₁ : Matrix (Fin 2) (Fin 2) ℝ := ((3 : ℝ) / 5) • Matrix.givensFinTwo
  let P₂₁ : Matrix (Fin 2) (Fin 2) ℝ := ((4 : ℝ) / 5) • Matrix.givensFinTwo
  have hG : Matrix.givensFinTwoᵀ * Matrix.givensFinTwo = 1 :=
    Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo
  have hP : P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1 := by
    have hP1 : P₁₁ᵀ * P₁₁ = ((9 : ℝ) / 25) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [P₁₁]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul]
      norm_num
    have hP2 : P₂₁ᵀ * P₂₁ = ((16 : ℝ) / 25) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [P₂₁]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul]
      norm_num
    rw [hP1, hP2, ← add_smul]
    norm_num
  obtain ⟨U_bar, M, hU_bar, hM_le, hM_ge, hdecomp, hMP⟩ :=
    exists_orthonormalCols_add_mul_transpose_mul (le_refl 2) P₁₁ P₂₁ hP
  have hP₁₁_ne : P₁₁ 0 1 ≠ 0 := by
    change ((3 : ℝ) / 5) * Matrix.givensFinTwo 0 1 ≠ 0
    exact mul_ne_zero (by norm_num) Matrix.givensFinTwo_offDiag_ne_zero
  have hP₂₁_ne : P₂₁ 0 1 ≠ 0 := by
    change ((4 : ℝ) / 5) * Matrix.givensFinTwo 0 1 ≠ 0
    exact mul_ne_zero (by norm_num) Matrix.givensFinTwo_offDiag_ne_zero
  exact ⟨P₁₁, P₂₁, U_bar, M, hP₁₁_ne, hP₂₁_ne, hP, hU_bar, hM_ge (by decide), hM_le, hdecomp, hMP⟩

/-- Concrete `n = m = 2` witness for `Matrix.paigeReflect` with unit vector `u = (3/5, 4/5)`,
verifying membership in `Matrix.orthogonalGroup (Fin 4) ℝ`, non-diagonality, and exact `Fin.append`
action on both top-block basis vectors. -/
theorem exists_paigeReflect_fin_two :
    let u : Fin 2 → ℝ := fun k ↦ if k = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5
    paigeReflect (0 : Fin 2) u ∈ Matrix.orthogonalGroup (Fin (2 + 2)) ℝ ∧
      paigeReflect (0 : Fin 2) u 0 2 ≠ 0 ∧
      paigeReflect (0 : Fin 2) u *ᵥ Fin.append (Pi.single 0 (1 : ℝ)) (0 : Fin 2 → ℝ) =
        Fin.append (0 : Fin 2 → ℝ) u ∧
      paigeReflect (0 : Fin 2) u *ᵥ Fin.append (Pi.single 1 (1 : ℝ)) (0 : Fin 2 → ℝ) =
        Fin.append (Pi.single 1 (1 : ℝ)) (0 : Fin 2 → ℝ) := by
  intro u
  have hu : dotProduct u u = 1 := by
    rw [dotProduct, Fin.sum_univ_two]
    dsimp [u]
    norm_num
  have hne : paigeReflect (0 : Fin 2) u 0 2 ≠ 0 := by
    rw [paigeReflect_apply, paigeReflectVec_apply_top _ _ (by decide),
      paigeReflectVec_apply_bot _ _ (by decide)]
    dsimp [u]
    norm_num
  exact ⟨paigeReflect_mem_orthogonalGroup 0 hu, hne,
    paigeReflect_mulVec_top_single_eq 0 u,
    paigeReflect_mulVec_top_single_ne (by decide) u⟩

end Witnesses

end Matrix
