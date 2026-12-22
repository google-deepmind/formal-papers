module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.SchroederSequence
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coupled 4-Color Octahedron Recurrence for Large Schröder Hankel Determinants

This module establishes the shifted Hankel determinant identities and the coupled 4-color
octahedron recurrence for roof-normalized Hankel determinants of weighted Large Schröder sequences
over an arbitrary field `F`:

1. **Unshifted and shifted Hankel determinants**: definitions of `Combinatorics.hankel0`,
   `Combinatorics.hankel1`, and `Combinatorics.hankel2`, and block-Toeplitz proofs of the two
   color-swapped shifted Hankel determinant identities `Combinatorics.hankel1_succ` and
   `Combinatorics.hankel0_eq_pow_mul_hankel1`.
2. **Roof normalization and Desnanot–Jacobi condensation**: the normalization roof product
   `Combinatorics.schroederRoof` and normalized Hankel determinant
   `Combinatorics.normSchroederHankel`, satisfying the coupled 4-color octahedron recurrence
   `Combinatorics.normSchroederHankel_octahedron` (`Combinatorics.normSchroederHankel_add_two_mul`)
   via `Matrix.det_interiorCore_mul_det`.
3. **Uniform tiling specialization**: when `2 ≠ 0` in `F`, evaluation at `(1, 1, 1, 1)` yields
   `2 ^ (k * (k + 1) / 2)` (`Combinatorics.normSchroederHankel_ones`, `Combinatorics.hankel1_ones`).

## Main declarations

* `Combinatorics.hankel0`, `Combinatorics.hankel1`, `Combinatorics.hankel2`: unshifted and shifted
  Hankel determinants of `Combinatorics.schroederSeq`.
* `Combinatorics.hankel1_succ`, `Combinatorics.hankel0_eq_pow_mul_hankel1`: color-swapped shifted
  Hankel determinant identities.
* `Combinatorics.schroederRoof`, `Combinatorics.schroederRoof_ne_zero`,
  `Combinatorics.normSchroederHankel`: roof product and normalized Large Schröder Hankel
  determinant.
* `Combinatorics.normSchroederHankel_add_two_mul`, `Combinatorics.normSchroederHankel_octahedron`,
  `Combinatorics.normSchroederHankel_ones`, `Combinatorics.hankel1_ones`: coupled 4-color
  octahedron recurrence and uniform Aztec-diamond specialization.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

open scoped Matrix

section MatrixHelpers

variable {F : Type*} [Field F]

variable (F) in
private def revMatrix (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if i.val + j.val + 1 = n then 1 else 0

private lemma mul_revMatrix_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (i : Fin m) (j : Fin n) :
    (M * revMatrix F n) i j = M i ⟨n - 1 - j.val, by omega⟩ := by
  rw [Matrix.mul_apply]
  set r₀ : Fin n := ⟨n - 1 - j.val, by omega⟩
  rw [Finset.sum_eq_single r₀]
  · simp [revMatrix, show r₀.val + j.val + 1 = n by dsimp [r₀]; omega]
  · intro r _ hr
    simp [revMatrix, show r.val + j.val + 1 ≠ n from fun heq ↦ hr (Fin.ext (by dsimp [r₀]; omega))]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ r₀))

private lemma det_revMatrix_succ (n : ℕ) :
    (revMatrix F (n + 1)).det = (-1 : F) ^ n * (revMatrix F n).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
  · have hsub : (revMatrix F (n + 1)).submatrix Fin.succ (Fin.last n).succAbove =
        revMatrix F n := by
      ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_last, revMatrix, Matrix.of_apply,
        Fin.val_succ, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
    rw [show revMatrix F (n + 1) 0 (Fin.last n) = 1 by simp [revMatrix], hsub, Fin.val_last,
      mul_one]
  · intro j _ hj
    have hjlt : j.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h ↦ hj (Fin.ext h))
    have h0 : revMatrix F (n + 1) 0 j = 0 := by
      simp only [revMatrix, Matrix.of_apply, Fin.val_zero, Nat.zero_add]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [h0, mul_zero, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma det_of_left_cols_eq_one {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) F)
    (hM : ∀ (i : Fin (p + q)) (j : Fin p),
      M i (Fin.castAdd q j) = if i.val = j.val then 1 else 0) :
    M.det = (Matrix.of fun i j : Fin q ↦ M (Fin.natAdd p i) (Fin.natAdd p j)).det := by
  have hblk : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) F)
        (Matrix.of fun i j ↦ M (Fin.castAdd q i) (Fin.natAdd p j)) 0
        (Matrix.of fun i j ↦ M (Fin.natAdd p i) (Fin.natAdd p j)) := by
    ext (i | i) (j | j)
    · simp [hM, Matrix.one_apply, Fin.ext_iff]
    · simp
    · simp [hM, show p + i.val ≠ j.val by omega]
    · simp
  have heq := congrArg Matrix.det hblk
  rwa [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul] at heq

end MatrixHelpers

section HankelIdentities

variable {F : Type*} [Field F]

/-- Unshifted `(k + 1) × (k + 1)` Hankel determinant `det [S_{i + j}]_{0 ≤ i, j ≤ k}`. -/
def hankel0 (y₀ y₁ y₂ y₃ : F) (k : ℕ) : F :=
  (Matrix.of fun i j : Fin (k + 1) ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val)).det

/-- Definitional formula for `Combinatorics.hankel0`. -/
theorem hankel0_def (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel0 y₀ y₁ y₂ y₃ k =
      (Matrix.of fun i j : Fin (k + 1) ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val)).det := by rfl

@[simp, grind =]
theorem hankel0_zero (y₀ y₁ y₂ y₃ : F) : hankel0 y₀ y₁ y₂ y₃ 0 = 1 := by simp [hankel0_def]

/-- Once-shifted `k × k` Hankel determinant `det [S_{i + j + 1}]_{0 ≤ i, j < k}`. -/
def hankel1 (y₀ y₁ y₂ y₃ : F) (k : ℕ) : F :=
  (Matrix.of fun i j : Fin k ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val + 1)).det

/-- Definitional formula for `Combinatorics.hankel1`. -/
theorem hankel1_def (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel1 y₀ y₁ y₂ y₃ k =
      (Matrix.of fun i j : Fin k ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val + 1)).det := by rfl

@[simp, grind =]
theorem hankel1_zero (y₀ y₁ y₂ y₃ : F) : hankel1 y₀ y₁ y₂ y₃ 0 = 1 := by simp [hankel1_def]

@[simp, grind =]
theorem hankel1_one (y₀ y₁ y₂ y₃ : F) : hankel1 y₀ y₁ y₂ y₃ 1 = 1 + y₁ := by simp [hankel1_def]

/-- Twice-shifted `k × k` Hankel determinant `det [S_{i + j + 2}]_{0 ≤ i, j < k}`. -/
def hankel2 (y₀ y₁ y₂ y₃ : F) (k : ℕ) : F :=
  (Matrix.of fun i j : Fin k ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val + 2)).det

/-- Definitional formula for `Combinatorics.hankel2`. -/
theorem hankel2_def (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel2 y₀ y₁ y₂ y₃ k =
      (Matrix.of fun i j : Fin k ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val + 2)).det := by rfl

@[simp, grind =]
theorem hankel2_zero (y₀ y₁ y₂ y₃ : F) : hankel2 y₀ y₁ y₂ y₃ 0 = 1 := by simp [hankel2_def]

private lemma two_mul_sum_range_id (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring

private lemma sum_range_odd (k : ℕ) : ∑ i ∈ Finset.range k, (2 * i + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma det_scaled_hankel (a : ℕ → F) (u : F) (n shift dL dR : ℕ) :
    (Matrix.of fun i j : Fin n ↦ u ^ (i.val + dL + (j.val + dR)) * a (i.val + j.val + shift)).det =
      u ^ (∑ i ∈ Finset.range n, (i + dL) + ∑ j ∈ Finset.range n, (j + dR)) *
        (Matrix.of fun i j : Fin n ↦ a (i.val + j.val + shift)).det := by
  have hfac : (Matrix.of fun i j : Fin n ↦ u ^ (i.val + dL + (j.val + dR)) * a (i.val + j.val +
      shift)) =
      Matrix.diagonal (fun i : Fin n ↦ u ^ (i.val + dL)) *
        (Matrix.of fun i j : Fin n ↦ a (i.val + j.val + shift)) *
        Matrix.diagonal (fun j : Fin n ↦ u ^ (j.val + dR)) := by
    ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp only [Matrix.of_apply, pow_add]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun i ↦ u ^ (i + dL)) n,
    Fin.prod_univ_eq_prod_range (fun j ↦ u ^ (j + dR)) n,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]; ring

private lemma det_finSeqToeplitz_transpose_of_zero_eq_one {a : ℕ → F} (ha : a 0 = 1) (N : ℕ) :
    (PaperLib.Matrix.finSeqToeplitz N a)ᵀ.det = 1 := by
  rw [Matrix.det_transpose]
  have hup : (PaperLib.Matrix.finSeqToeplitz N a).IsUpperTriangular := fun i j hij ↦ by
    have : ¬ i ≤ j := not_le.mpr hij
    simp [PaperLib.Matrix.finSeqToeplitz_apply, this]
  rw [Matrix.det_of_isUpperTriangular hup]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [PaperLib.Matrix.finSeqToeplitz_apply, ha]

private lemma finSeqToeplitz_transpose_mul_eq_one {a b : ℕ → F}
    (hab : ∀ n, ∑ c ∈ Finset.range (n + 1), a (n - c) * b c = if n = 0 then 1 else 0) (N : ℕ) :
    (PaperLib.Matrix.finSeqToeplitz N a)ᵀ * (PaperLib.Matrix.finSeqToeplitz N b)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, PaperLib.Matrix.finSeqToeplitz_mul_eq]
  ext i j
  simp only [Matrix.transpose_apply, PaperLib.Matrix.finSeqToeplitz_apply, Matrix.one_apply]
  split_ifs with hji hij hij
  · have hk : i.val - j.val = 0 := by have := Fin.ext_iff.mp hij; omega
    have hconv := hab (i.val - j.val)
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a y * b x), hk] at hconv
    simpa [hk, mul_comm] using hconv
  · have hk : i.val - j.val ≠ 0 := fun h0 ↦ hij (Fin.ext (by omega))
    have hconv := hab (i.val - j.val)
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a y * b x),
      ite_eq_right hk] at hconv
    simpa [mul_comm] using hconv
  · exact False.elim (hji (by subst hij; exact le_rfl))
  · rfl

private lemma hankel1_succ_eq_neg_one_pow_mul_det_recip (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel1 y₀ y₁ y₂ y₃ (k + 1) =
      (-1 : F) ^ (k + 1) *
        (Matrix.of fun i j : Fin (k + 1) ↦ schroederRecip y₀ y₁ y₂ y₃ (i.val + j.val + 1)).det := by
  set m := k + 1
  let S := schroederSeq y₀ y₁ y₂ y₃
  let g := schroederRecip y₀ y₁ y₂ y₃
  let L' := ((PaperLib.Matrix.finSeqToeplitz (m + m) S)ᵀ).submatrix finSumFinEquiv finSumFinEquiv
  let G' := ((PaperLib.Matrix.finSeqToeplitz (m + m) g)ᵀ).submatrix finSumFinEquiv finSumFinEquiv
  have hLG : L' * G' = 1 := by
    dsimp only [L', G']
    rw [Matrix.submatrix_mul_equiv,
      finSeqToeplitz_transpose_mul_eq_one (sum_schroederSeq_mul_schroederRecip y₀ y₁ y₂ y₃),
      Matrix.submatrix_one_equiv]
  have hblk : L'.toBlocks₂₁ * G'.toBlocks₁₁ + L'.toBlocks₂₂ * G'.toBlocks₂₁ = 0 := by
    ext i j
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂] using congr_fun₂ hLG (Sum.inr i) (Sum.inl j)
  have hL22 : L'.toBlocks₂₂ = (PaperLib.Matrix.finSeqToeplitz m S)ᵀ := by
    ext i j; simp only [L', Matrix.toBlocks₂₂, Matrix.submatrix_apply, finSumFinEquiv_apply_right,
      Matrix.transpose_apply, PaperLib.Matrix.finSeqToeplitz_apply, Matrix.of_apply, Fin.le_def,
      Fin.val_natAdd, Nat.add_le_add_iff_left, Nat.add_sub_add_left]
  have hG11 : G'.toBlocks₁₁ = (PaperLib.Matrix.finSeqToeplitz m g)ᵀ := by
    ext i j; simp only [G', Matrix.toBlocks₁₁, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
      Matrix.transpose_apply, PaperLib.Matrix.finSeqToeplitz_apply, Matrix.of_apply, Fin.le_def,
      Fin.val_castAdd]
  have hdet := congrArg Matrix.det (eq_neg_of_add_eq_zero_left hblk)
  rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, Matrix.det_mul, hG11, hL22,
    det_finSeqToeplitz_transpose_of_zero_eq_one (schroederRecip_zero y₀ y₁ y₂ y₃) m,
    det_finSeqToeplitz_transpose_of_zero_eq_one (schroederSeq_zero y₀ y₁ y₂ y₃) m, mul_one,
    one_mul] at hdet
  have hrev : ∀ a : ℕ → F,
      (((PaperLib.Matrix.finSeqToeplitz (m + m) a)ᵀ).submatrix
          finSumFinEquiv finSumFinEquiv).toBlocks₂₁ * revMatrix F m =
        Matrix.of fun i j : Fin m ↦ a (i.val + j.val + 1) := fun a ↦ by
    ext i j; rw [mul_revMatrix_apply]
    simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, finSumFinEquiv_apply_right,
      finSumFinEquiv_apply_left, Matrix.transpose_apply, PaperLib.Matrix.finSeqToeplitz_apply,
      Fin.le_def, Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show m + i.val - (m - 1 - j.val) = i.val + j.val + 1 by omega]
  calc
    hankel1 y₀ y₁ y₂ y₃ m = (L'.toBlocks₂₁ * revMatrix F m).det := by rw [hrev S, hankel1_def]
    _ = L'.toBlocks₂₁.det * (revMatrix F m).det := Matrix.det_mul _ _
    _ = (-1 : F) ^ m * (G'.toBlocks₂₁ * revMatrix F m).det := by
      rw [hdet, mul_assoc, Matrix.det_mul]
    _ = (-1 : F) ^ m * (Matrix.of fun i j : Fin m ↦ g (i.val + j.val + 1)).det := by rw [hrev g]

/-- **Shifted Hankel Determinant Identity A.** For every `k : ℕ`, `hankel1` at order `k + 1`
decomposes in terms of the color-swapped `hankel0` and `hankel2` at order `k`. -/
theorem hankel1_succ (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel1 y₀ y₁ y₂ y₃ (k + 1) =
      (y₀ * y₂)⁻¹ ^ ((k + 1) * k) *
        (hankel0 y₁ y₀ y₃ y₂ k + y₁ * hankel2 y₁ y₀ y₃ y₂ k) := by
  rw [hankel1_succ_eq_neg_one_pow_mul_det_recip]
  set u₁ : F := (y₀ * y₂)⁻¹
  let St := schroederSeq y₁ y₀ y₃ y₂
  let Q : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
    Matrix.of fun i j ↦ u₁ ^ (i.val + j.val) * St (i.val + j.val)
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
    Q.updateRow 0 (Q 0 + fun j ↦ if j = 0 then y₁ else 0)
  have hHg : (Matrix.of fun i j : Fin (k + 1) ↦ schroederRecip y₀ y₁ y₂ y₃ (i.val + j.val + 1)) =
      -P := by
    ext i j; simp only [Matrix.of_apply, schroederRecip_succ, Matrix.neg_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [P, Matrix.updateRow_self, Pi.add_apply, Q, Matrix.of_apply, Fin.val_zero,
        Nat.zero_add]
      by_cases hj : j = 0
      · subst hj
        simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul, St, schroederSeq_zero]; ring
      · simp only [Fin.val_eq_zero_iff, hj, ↓reduceIte, sub_zero, add_zero]; rfl
    · have hi' : i.val ≠ 0 := Fin.val_ne_of_ne hi
      simp only [P, Matrix.updateRow_ne hi, Q, Matrix.of_apply, show i.val + j.val ≠ 0 by omega,
        ↓reduceIte, sub_zero]; rfl
  rw [hHg, Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]
  dsimp only [P]
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  have hQdet : Q.det = u₁ ^ ((k + 1) * k) * hankel0 y₁ y₀ y₃ y₂ k := by
    have hsc := det_scaled_hankel St u₁ (k + 1) 0 0 0
    simp only [Nat.add_zero, ← two_mul, two_mul_sum_range_id (k + 1), Nat.add_sub_cancel] at hsc
    rwa [← hankel0_def] at hsc
  have hRdet : (Q.updateRow 0 (fun j ↦ if j = 0 then y₁ else 0)).det =
      y₁ * (u₁ ^ ((k + 1) * k) * hankel2 y₁ y₀ y₃ y₂ k) := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1))]
    · have hsub : (Q.updateRow 0 (fun j ↦ if j = 0 then y₁ else 0)).submatrix
          Fin.succ (0 : Fin (k + 1)).succAbove =
          Matrix.of fun r s : Fin k ↦ u₁ ^ (r.val + 1 + (s.val + 1)) * St (r.val + s.val + 2) := by
        ext r s
        simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Matrix.updateRow_ne
          (Fin.succ_ne_zero r), Q, Matrix.of_apply, Fin.val_succ]
        rw [show r.val + 1 + (s.val + 1) = r.val + s.val + 2 by omega]
      have hsum : ∑ r ∈ Finset.range k, (r + 1) = ∑ i ∈ Finset.range (k + 1), i := by
        rw [Finset.sum_range_succ']; simp
      rw [hsub, det_scaled_hankel St u₁ k 2 1 1, ← hankel2_def, ← two_mul, hsum,
        two_mul_sum_range_id (k + 1), Nat.add_sub_cancel]; simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  rw [hQdet, hRdet]; ring

private lemma hankel0_eq_neg_one_pow_mul_det_recip2 (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel0 y₀ y₁ y₂ y₃ k =
      (-1 : F) ^ k *
        (Matrix.of fun i j : Fin k ↦ schroederRecip y₀ y₁ y₂ y₃ (i.val + j.val + 2)).det := by
  set m := k + (k + 1)
  let S := schroederSeq y₀ y₁ y₂ y₃
  let g := schroederRecip y₀ y₁ y₂ y₃
  let L := (PaperLib.Matrix.finSeqToeplitz m S)ᵀ
  let G := (PaperLib.Matrix.finSeqToeplitz m g)ᵀ
  let A : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun i j ↦
      if h : j.val < k then (if i.val = j.val then 1 else 0) else L i ⟨j.val - k, by omega⟩
  let A₁₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) F := Matrix.of fun i j ↦ S (k + i.val - j.val)
  have hAdet : A.det = A₁₁.det := by
    rw [det_of_left_cols_eq_one A (fun i j ↦ by simp [A, j.isLt])]; congr 1; ext i j
    simp only [A, Matrix.of_apply, Fin.val_natAdd, show ¬ k + j.val < k by omega, ↓reduceDIte,
      L, Matrix.transpose_apply, PaperLib.Matrix.finSeqToeplitz_apply, Fin.le_def,
      Nat.add_sub_cancel_left]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hGA_lt : ∀ (i : Fin m) {j : Fin m}, j.val < k → (G * A) i j = G i j := fun i j hj ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [A, hj]
    · intro s _ hs; simp [A, hj, Fin.val_ne_of_ne hs]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  have hGA_ge : ∀ (i : Fin m) {j : Fin m}, k ≤ j.val →
      (G * A) i j = if i.val = j.val - k then 1 else 0 := fun i j hj ↦ by
    have hGL : (G * L) i ⟨j.val - k, by omega⟩ =
        (1 : Matrix (Fin m) (Fin m) F) i ⟨j.val - k, by omega⟩ := by
      rw [finSeqToeplitz_transpose_mul_eq_one (sum_schroederRecip_mul_schroederSeq y₀ y₁ y₂ y₃)]
    have hcol : (G * A) i j = (G * L) i ⟨j.val - k, by omega⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [A, not_lt.mpr hj]
    rw [hcol, hGL]; simp [Matrix.one_apply, Fin.ext_iff]
  let ec : Fin ((k + 1) + k) ≃ Fin m := finCongr (Nat.add_comm (k + 1) k)
  let k₀ : Fin ((k + 1) + k) := ⟨k, by omega⟩
  let B := ((G * A).submatrix ec ec).submatrix id (finCycle k₀)
  let D : Matrix (Fin k) (Fin k) F := Matrix.of fun i j ↦ g (k + 1 + i.val - j.val)
  have hBdet : B.det = D.det := by
    rw [det_of_left_cols_eq_one B (fun i j ↦ by
      simp only [B, Matrix.submatrix_apply, id_eq]
      have hval : (ec (finCycle k₀ (Fin.castAdd k j))).val = j.val + k := by
        have hjlt : j.val + k < k + 1 + k := by have := j.isLt; omega
        simpa [ec, finCycle_apply, k₀, Fin.add_def] using Nat.mod_eq_of_lt hjlt
      rw [hGA_ge _ (by rw [hval]; omega), hval, show (ec i).val =
          i.val from rfl, Nat.add_sub_cancel])]
    congr 1; ext i j
    simp only [B, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    have hval : (ec (finCycle k₀ (Fin.natAdd (k + 1) j))).val = j.val := by
      have hjlt := j.isLt
      have hmod : (k + 1 + j.val + k) % (k + 1 + k) = j.val := by
        rw [show k + 1 + j.val + k = (k + 1 + k) + j.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      simpa [ec, finCycle_apply, k₀, Fin.add_def] using hmod
    rw [hGA_lt _ (by rw [hval]; exact j.isLt)]
    simp only [G, Matrix.transpose_apply, PaperLib.Matrix.finSeqToeplitz_apply, Fin.le_def, hval,
      show (ec (Fin.natAdd (k + 1) i)).val = k + 1 + i.val from rfl]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hsign : Equiv.Perm.sign (finCycle k₀) = 1 := by
    have heq : finCycle k₀ = (finRotate ((k + 1) + k)) ^ k :=
      DFunLike.coe_injective (by rw [finCycle_eq_finRotate_iterate, Equiv.Perm.coe_pow])
    rw [heq, map_pow, sign_finRotate, show k + 1 + k - 1 = 2 * k by omega, pow_mul,
      neg_one_sq, one_pow, one_pow]
  have hBdet2 : B.det = A₁₁.det := by
    dsimp only [B]
    rw [Matrix.det_permute', hsign, Units.val_one, Int.cast_one, one_mul,
      Matrix.det_submatrix_equiv_self, Matrix.det_mul,
      det_finSeqToeplitz_transpose_of_zero_eq_one (schroederRecip_zero y₀ y₁ y₂ y₃), one_mul,
      hAdet]
  have hAD : A₁₁.det = D.det := hBdet2.symm.trans hBdet
  have hArev : A₁₁ * revMatrix F (k + 1) = Matrix.of fun i j : Fin (k + 1) ↦ S (i.val + j.val) := by
    ext i j; rw [mul_revMatrix_apply]
    simp only [A₁₁, Matrix.of_apply, show k + i.val - (k + 1 - 1 - j.val) = i.val + j.val by omega]
  have hDrev : D * revMatrix F k = Matrix.of fun i j : Fin k ↦ g (i.val + j.val + 2) := by
    ext i j; rw [mul_revMatrix_apply]
    simp only [D, Matrix.of_apply, show k + 1 + i.val - (k - 1 - j.val) =
        i.val + j.val + 2 by omega]
  calc
    hankel0 y₀ y₁ y₂ y₃ k = (A₁₁ * revMatrix F (k + 1)).det := by rw [hArev, hankel0_def]
    _ = A₁₁.det * (revMatrix F (k + 1)).det := Matrix.det_mul _ _
    _ = D.det * ((-1 : F) ^ k * (revMatrix F k).det) := by rw [hAD, det_revMatrix_succ]
    _ = (-1 : F) ^ k * (D * revMatrix F k).det := by rw [Matrix.det_mul]; ring
    _ = (-1 : F) ^ k * (Matrix.of fun i j : Fin k ↦ g (i.val + j.val + 2)).det := by rw [hDrev]

/-- **Shifted Hankel Determinant Identity B.** For every `k : ℕ`, the unshifted `(k + 1) × (k + 1)`
Hankel determinant `hankel0` equals `(y₀ * y₂)⁻¹ ^ (k ^ 2)` times the color-swapped once-shifted
`k × k` Hankel determinant `hankel1`. -/
theorem hankel0_eq_pow_mul_hankel1 (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel0 y₀ y₁ y₂ y₃ k = (y₀ * y₂)⁻¹ ^ (k ^ 2) * hankel1 y₁ y₀ y₃ y₂ k := by
  rw [hankel0_eq_neg_one_pow_mul_det_recip2]
  set u₁ : F := (y₀ * y₂)⁻¹
  let St := schroederSeq y₁ y₀ y₃ y₂
  let M : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun i j ↦ u₁ ^ (i.val + 1 + (j.val + 0)) * St (i.val + j.val + 1)
  have hrec : (Matrix.of fun i j : Fin k ↦ schroederRecip y₀ y₁ y₂ y₃ (i.val + j.val + 2)) =
      -M := by
    ext i j; dsimp only [M]
    rw [Matrix.of_apply, Matrix.neg_apply, Matrix.of_apply,
      show i.val + j.val + 2 = (i.val + j.val + 1) + 1 by omega, schroederRecip_succ,
      ite_eq_right_iff.mpr fun h ↦ by omega, sub_zero,
      show i.val + 1 + (j.val + 0) = i.val + j.val + 1 by omega]
  rw [hrec, Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]
  dsimp only [M]
  rw [det_scaled_hankel St u₁ k 1 1 0, ← hankel1_def,
    show ∑ i ∈ Finset.range k, (i + 1) + ∑ j ∈ Finset.range k, (j + 0) = k ^ 2 by
      rw [← Finset.sum_add_distrib, show ∑ x ∈ Finset.range k, (x + 1 + (x + 0)) =
        ∑ x ∈ Finset.range k, (2 * x + 1) from Finset.sum_congr rfl fun _ _ ↦ by omega,
        sum_range_odd]]

end HankelIdentities

section OctahedronRecurrence

variable {F : Type*} [Field F]

/-- Normalization roof product `∏_{r < k} ∏_{y < 2r + 1} schroederU y₀ y₁ y₂ y₃ y` converting
Large Schröder Hankel determinants into the 4-color octahedron array. -/
def schroederRoof (y₀ y₁ y₂ y₃ : F) (k : ℕ) : F :=
  ∏ r : Fin k, ∏ y ∈ Finset.range (2 * r.val + 1), schroederU y₀ y₁ y₂ y₃ y

/-- Definitional formula for `Combinatorics.schroederRoof`. -/
theorem schroederRoof_def (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    schroederRoof y₀ y₁ y₂ y₃ k =
      ∏ r : Fin k, ∏ y ∈ Finset.range (2 * r.val + 1), schroederU y₀ y₁ y₂ y₃ y := by rfl

@[simp, grind =]
theorem schroederRoof_zero (y₀ y₁ y₂ y₃ : F) : schroederRoof y₀ y₁ y₂ y₃ 0 = 1 := by
  simp [schroederRoof_def]

@[simp, grind =]
theorem schroederRoof_one (y₀ y₁ y₂ y₃ : F) : schroederRoof y₀ y₁ y₂ y₃ 1 = 1 := by
  simp [schroederRoof_def]

/-- Step-product recurrence for `schroederRoof` from `k` to `k + 1`. -/
theorem schroederRoof_succ (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    schroederRoof y₀ y₁ y₂ y₃ (k + 1) =
      schroederRoof y₀ y₁ y₂ y₃ k * ∏ y ∈ Finset.range (2 * k + 1), schroederU y₀ y₁ y₂ y₃ y := by
  rw [schroederRoof_def, schroederRoof_def, Fin.prod_univ_castSucc]; simp

/-- Nonvanishing of `schroederRoof` whenever all four color parameters are nonzero. -/
theorem schroederRoof_ne_zero {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (k : ℕ) :
    schroederRoof y₀ y₁ y₂ y₃ k ≠ 0 := by
  rw [schroederRoof_def]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun y _ ↦ schroederU_ne_zero hy₀ hy₁ hy₂ hy₃ y

private lemma prod_range_schroederU (y₀ y₁ y₂ y₃ : F) (r : ℕ) :
    ∏ y ∈ Finset.range (2 * r + 1), schroederU y₀ y₁ y₂ y₃ y =
      (y₀ * y₂)⁻¹ ^ (r * (r + 1)) * (y₁ * y₃)⁻¹ ^ (r ^ 2) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, schroederU_def _ _ _ _ (2 * m + 1),
      schroederU_def _ _ _ _ (2 * m + 1 + 1), show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (m + 1) * (m + 2) = m * (m + 1) + (m + 1) + (m + 1) by ring,
      show (m + 1) ^ 2 = m ^ 2 + m + (m + 1) by ring]
    simp only [pow_add]; ring

private lemma schroederRoof_succ_eq_mul_pow (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    schroederRoof y₀ y₁ y₂ y₃ (k + 1) =
      schroederRoof y₀ y₁ y₂ y₃ k * ((y₀ * y₂)⁻¹ ^ (k * (k + 1)) * (y₁ * y₃)⁻¹ ^ (k ^ 2)) := by
  rw [schroederRoof_succ, prod_range_schroederU]

private lemma schroederRoof_sq_mul_pow_comm (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    (schroederRoof y₁ y₀ y₃ y₂ k) ^ 2 * (y₀ * y₂)⁻¹ ^ (k * (k - 1)) =
      (schroederRoof y₀ y₁ y₂ y₃ k) ^ 2 * (y₁ * y₃)⁻¹ ^ (k * (k - 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [schroederRoof_succ_eq_mul_pow y₁ y₀ y₃ y₂ m, schroederRoof_succ_eq_mul_pow y₀ y₁ y₂ y₃ m]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [show (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) by ring]
      simp only [mul_pow, ← pow_mul, pow_add]
      linear_combination (y₀ * y₂)⁻¹ ^ (2 * ((r + 1) ^ 2) + 2 * (r + 1)) *
        (y₁ * y₃)⁻¹ ^ (2 * ((r + 1) * (r + 2))) * ih

private lemma hankel2_mul_hankel0_succ (y₀ y₁ y₂ y₃ : F) (m : ℕ) :
    hankel2 y₀ y₁ y₂ y₃ m * hankel0 y₀ y₁ y₂ y₃ (m + 1) =
      hankel0 y₀ y₁ y₂ y₃ m * hankel2 y₀ y₁ y₂ y₃ (m + 1) -
        (hankel1 y₀ y₁ y₂ y₃ (m + 1)) ^ 2 := by
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
    Matrix.of fun i j ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val)
  have hdj := Matrix.det_interiorCore_mul_det M
  have hcore : (Matrix.interiorCore M).det = hankel2 y₀ y₁ y₂ y₃ m := by
    rw [hankel2_def]; congr 1; ext i j
    simp only [Matrix.interiorCore_apply, M, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
    congr 1; omega
  have hll : (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det =
      hankel0 y₀ y₁ y₂ y₃ m := by rw [hankel0_def]; congr 1; ext i j; simp [M]
  have h00 : (M.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det =
      hankel2 y₀ y₁ y₂ y₃ (m + 1) := by
    rw [hankel2_def]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove, M, Matrix.of_apply, Fin.val_succ]
    congr 1; omega
  have hl0 : (M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det =
      hankel1 y₀ y₁ y₂ y₃ (m + 1) := by
    rw [hankel1_def]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove, M, Matrix.of_apply,
      Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
  have h0l : (M.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det =
      hankel1 y₀ y₁ y₂ y₃ (m + 1) := by
    rw [hankel1_def]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, M, Matrix.of_apply,
      Fin.val_succ, Fin.val_castSucc]; congr 1; omega
  rw [hcore, (hankel0_def y₀ y₁ y₂ y₃ (m + 1)).symm, hll, h00, hl0, h0l, ← sq] at hdj
  exact hdj

/-- Normalized Large Schröder Hankel determinant
`normSchroederHankel y₀ y₁ y₂ y₃ k = hankel1 y₀ y₁ y₂ y₃ k / schroederRoof y₀ y₁ y₂ y₃ k`. -/
def normSchroederHankel (y₀ y₁ y₂ y₃ : F) (k : ℕ) : F :=
  hankel1 y₀ y₁ y₂ y₃ k / schroederRoof y₀ y₁ y₂ y₃ k

/-- Definitional formula for `Combinatorics.normSchroederHankel`. -/
theorem normSchroederHankel_def (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    normSchroederHankel y₀ y₁ y₂ y₃ k =
      hankel1 y₀ y₁ y₂ y₃ k / schroederRoof y₀ y₁ y₂ y₃ k := by rfl

@[simp, grind =]
theorem normSchroederHankel_zero (y₀ y₁ y₂ y₃ : F) :
    normSchroederHankel y₀ y₁ y₂ y₃ 0 = 1 := by simp [normSchroederHankel_def]

@[simp, grind =]
theorem normSchroederHankel_one (y₀ y₁ y₂ y₃ : F) :
    normSchroederHankel y₀ y₁ y₂ y₃ 1 = 1 + y₁ := by simp [normSchroederHankel_def]

/-- **Coupled 4-color octahedron recurrence** (addition-by-2 index form) for normalized Large
Schröder Hankel determinants over any field `F` when `y₀, y₁, y₂, y₃` are nonzero. -/
theorem normSchroederHankel_add_two_mul {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (m : ℕ) :
    normSchroederHankel y₀ y₁ y₂ y₃ (m + 2) * normSchroederHankel y₀ y₁ y₂ y₃ m =
      (normSchroederHankel y₀ y₁ y₂ y₃ (m + 1)) ^ 2 +
        y₁ ^ (m + 2) * y₃ ^ (m + 1) * (normSchroederHankel y₁ y₀ y₃ y₂ (m + 1)) ^ 2 := by
  have hdj := hankel2_mul_hankel0_succ y₁ y₀ y₃ y₂ m
  have hidA0 := hankel1_succ y₀ y₁ y₂ y₃ m
  have hidA1 := hankel1_succ y₀ y₁ y₂ y₃ (m + 1)
  have hidB0 := hankel0_eq_pow_mul_hankel1 y₁ y₀ y₃ y₂ m
  have hidB1 := hankel0_eq_pow_mul_hankel1 y₁ y₀ y₃ y₂ (m + 1)
  have hR1 := schroederRoof_succ_eq_mul_pow y₀ y₁ y₂ y₃ m
  have hR2 := schroederRoof_succ_eq_mul_pow y₀ y₁ y₂ y₃ (m + 1)
  have hRcomm := schroederRoof_sq_mul_pow_comm y₀ y₁ y₂ y₃ (m + 1)
  set u₁ : F := (y₀ * y₂)⁻¹
  set ut₁ : F := (y₁ * y₃)⁻¹
  have hu₁ : u₁ ≠ 0 := inv_ne_zero (mul_ne_zero hy₀ hy₂)
  have hut₁ : ut₁ ≠ 0 := inv_ne_zero (mul_ne_zero hy₁ hy₃)
  have hlin : hankel0 y₁ y₀ y₃ y₂ m *
        (hankel0 y₁ y₀ y₃ y₂ (m + 1) + y₁ * hankel2 y₁ y₀ y₃ y₂ (m + 1)) =
      (hankel0 y₁ y₀ y₃ y₂ m + y₁ * hankel2 y₁ y₀ y₃ y₂ m) *
        hankel0 y₁ y₀ y₃ y₂ (m + 1) +
        y₁ * (hankel1 y₁ y₀ y₃ y₂ (m + 1)) ^ 2 := by linear_combination -y₁ * hdj
  have hrel : u₁ ^ ((m + 1) * m) * ut₁ ^ (m ^ 2) *
        hankel1 y₀ y₁ y₂ y₃ (m + 2) * hankel1 y₀ y₁ y₂ y₃ m =
      u₁ ^ ((m + 2) * (m + 1)) * ut₁ ^ ((m + 1) ^ 2) * (hankel1 y₀ y₁ y₂ y₃ (m + 1)) ^ 2 +
        u₁ ^ ((m + 2) * (m + 1)) * u₁ ^ ((m + 1) * m) * y₁ *
          (hankel1 y₁ y₀ y₃ y₂ (m + 1)) ^ 2 := by
    calc
      u₁ ^ ((m + 1) * m) * ut₁ ^ (m ^ 2) *
          hankel1 y₀ y₁ y₂ y₃ (m + 2) * hankel1 y₀ y₁ y₂ y₃ m =
        u₁ ^ ((m + 2) * (m + 1)) * u₁ ^ ((m + 1) * m) *
          (hankel0 y₁ y₀ y₃ y₂ m *
            (hankel0 y₁ y₀ y₃ y₂ (m + 1) + y₁ * hankel2 y₁ y₀ y₃ y₂ (m + 1))) := by
        rw [hidA1, hidB0]; ring
      _ = u₁ ^ ((m + 2) * (m + 1)) * u₁ ^ ((m + 1) * m) *
          ((hankel0 y₁ y₀ y₃ y₂ m + y₁ * hankel2 y₁ y₀ y₃ y₂ m) *
            hankel0 y₁ y₀ y₃ y₂ (m + 1) + y₁ * (hankel1 y₁ y₀ y₃ y₂ (m + 1)) ^ 2) := by
        rw [hlin]
      _ = u₁ ^ ((m + 2) * (m + 1)) * ut₁ ^ ((m + 1) ^ 2) * (hankel1 y₀ y₁ y₂ y₃ (m + 1)) ^ 2 +
          u₁ ^ ((m + 2) * (m + 1)) * u₁ ^ ((m + 1) * m) * y₁ *
            (hankel1 y₁ y₀ y₃ y₂ (m + 1)) ^ 2 := by
        rw [hidB1, hidA0]; ring
  rw [(div_mul_cancel₀ (hankel1 y₀ y₁ y₂ y₃ m) (schroederRoof_ne_zero hy₀ hy₁ hy₂ hy₃ m)).symm,
    (div_mul_cancel₀ (hankel1 y₀ y₁ y₂ y₃ (m + 1))
      (schroederRoof_ne_zero hy₀ hy₁ hy₂ hy₃ (m + 1))).symm,
    (div_mul_cancel₀ (hankel1 y₀ y₁ y₂ y₃ (m + 2))
      (schroederRoof_ne_zero hy₀ hy₁ hy₂ hy₃ (m + 2))).symm,
    (div_mul_cancel₀ (hankel1 y₁ y₀ y₃ y₂ (m + 1))
      (schroederRoof_ne_zero hy₁ hy₀ hy₃ hy₂ (m + 1))).symm,
    ← normSchroederHankel_def, ← normSchroederHankel_def,
    ← normSchroederHankel_def, ← normSchroederHankel_def] at hrel
  simp only [Nat.add_sub_cancel] at hRcomm
  rw [Nat.mul_comm m (m + 1)] at hR1
  rw [Nat.mul_comm (m + 1) (m + 2)] at hR2
  set C : F := (schroederRoof y₀ y₁ y₂ y₃ (m + 1)) ^ 2 *
    u₁ ^ ((m + 2) * (m + 1)) * ut₁ ^ ((m + 1) ^ 2)
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (schroederRoof_ne_zero hy₀ hy₁ hy₂ hy₃ (m + 1)))
      (pow_ne_zero _ hu₁))
    (pow_ne_zero _ hut₁)
  have hyut : y₁ * ut₁ ^ ((m + 1) * m) = y₁ ^ (m + 2) * y₃ ^ (m + 1) * ut₁ ^ ((m + 1) ^ 2) := by
    have hpow : y₁ ^ (m + 1) * y₃ ^ (m + 1) * ut₁ ^ (m + 1) = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (mul_ne_zero hy₁ hy₃), one_pow]
    rw [show (m + 1) ^ 2 = (m + 1) * m + (m + 1) by ring, pow_add]
    linear_combination -y₁ * ut₁ ^ ((m + 1) * m) * hpow
  have hLHS : u₁ ^ ((m + 1) * m) * ut₁ ^ (m ^ 2) *
      (normSchroederHankel y₀ y₁ y₂ y₃ (m + 2) * schroederRoof y₀ y₁ y₂ y₃ (m + 2)) *
      (normSchroederHankel y₀ y₁ y₂ y₃ m * schroederRoof y₀ y₁ y₂ y₃ m) =
      (normSchroederHankel y₀ y₁ y₂ y₃ (m + 2) * normSchroederHankel y₀ y₁ y₂ y₃ m) * C := by
    dsimp only [C]; rw [hR2, hR1]; ring
  have hRHS : u₁ ^ ((m + 2) * (m + 1)) * ut₁ ^ ((m + 1) ^ 2) *
        (normSchroederHankel y₀ y₁ y₂ y₃ (m + 1) * schroederRoof y₀ y₁ y₂ y₃ (m + 1)) ^ 2 +
      u₁ ^ ((m + 2) * (m + 1)) * u₁ ^ ((m + 1) * m) * y₁ *
        (normSchroederHankel y₁ y₀ y₃ y₂ (m + 1) * schroederRoof y₁ y₀ y₃ y₂ (m + 1)) ^ 2 =
      ((normSchroederHankel y₀ y₁ y₂ y₃ (m + 1)) ^ 2 +
        y₁ ^ (m + 2) * y₃ ^ (m + 1) * (normSchroederHankel y₁ y₀ y₃ y₂ (m + 1)) ^ 2) * C := by
    dsimp only [C]
    linear_combination
      u₁ ^ ((m + 2) * (m + 1)) * y₁ * (normSchroederHankel y₁ y₀ y₃ y₂ (m + 1)) ^ 2 * hRcomm +
      u₁ ^ ((m + 2) * (m + 1)) * (normSchroederHankel y₁ y₀ y₃ y₂ (m + 1)) ^ 2 *
        (schroederRoof y₀ y₁ y₂ y₃ (m + 1)) ^ 2 * hyut
  rw [hLHS, hRHS] at hrel
  exact mul_right_cancel₀ hC hrel

/-- **Coupled 4-color octahedron recurrence** for normalized Large Schröder Hankel determinants:
for every `k ≥ 1` and nonzero `y₀, y₁, y₂, y₃ : F`,
`N(k + 1) * N(k - 1) = N(k)^2 + y₁^(k + 1) * y₃^k * Nt(k)^2`. -/
theorem normSchroederHankel_octahedron {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    normSchroederHankel y₀ y₁ y₂ y₃ (k + 1) * normSchroederHankel y₀ y₁ y₂ y₃ (k - 1) =
      (normSchroederHankel y₀ y₁ y₂ y₃ k) ^ 2 +
        y₁ ^ (k + 1) * y₃ ^ k * (normSchroederHankel y₁ y₀ y₃ y₂ k) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using normSchroederHankel_add_two_mul hy₀ hy₁ hy₂ hy₃ m

private lemma mul_succ_div_two_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ (by omega)]

/-- Uniform-weight specialization: when `2 ≠ 0` in `F`, `normSchroederHankel 1 1 1 1 k` equals
the Aztec-diamond tiling count `2 ^ (k * (k + 1) / 2)`. -/
theorem normSchroederHankel_ones (h2 : (2 : F) ≠ 0) :
    ∀ k : ℕ, normSchroederHankel (1 : F) 1 1 1 k = (2 : F) ^ (k * (k + 1) / 2)
  | 0 => by simp
  | 1 => by simp [one_add_one_eq_two]
  | m + 2 => by
    have ih0 := normSchroederHankel_ones h2 m
    have ih1 := normSchroederHankel_ones h2 (m + 1)
    have hoct := normSchroederHankel_add_two_mul
      (one_ne_zero : (1 : F) ≠ 0) one_ne_zero one_ne_zero one_ne_zero m
    rw [ih0, ih1] at hoct
    simp only [one_pow, one_mul] at hoct
    have hexp : (m + 2) * (m + 3) / 2 + m * (m + 1) / 2 =
        2 * ((m + 1) * (m + 2) / 2) + 1 := by
      rw [mul_succ_div_two_succ (m + 1), mul_succ_div_two_succ m]; omega
    apply mul_right_cancel₀ (pow_ne_zero (m * (m + 1) / 2) h2)
    rw [hoct, ← pow_add, hexp, pow_succ' (2 : F), pow_mul' (2 : F)]; ring

/-- Uniform-weight specialization for the unnormalized once-shifted Large Schröder Hankel
determinant `hankel1 1 1 1 1 k = 2 ^ (k * (k + 1) / 2)` when `2 ≠ 0` in `F`. -/
theorem hankel1_ones (h2 : (2 : F) ≠ 0) (k : ℕ) :
    hankel1 (1 : F) 1 1 1 k = (2 : F) ^ (k * (k + 1) / 2) := by
  have hroof : schroederRoof (1 : F) 1 1 1 k = 1 := by
    rw [schroederRoof_def]
    exact Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ by simp [schroederU_def]
  have hnorm := normSchroederHankel_ones h2 k
  rwa [normSchroederHankel_def, hroof, div_one] at hnorm

end OctahedronRecurrence

end Combinatorics
