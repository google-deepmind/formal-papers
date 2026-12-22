/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# Weak Real Schur Reduction, Eigenvalue Parity, and Special Orthogonal Exponentials

This module develops real orthogonal block-triangularization along prescribed real characteristic
roots, negative real eigenvalue parity for matrices with positive determinant, and explicit
exponentials of planar $\mathfrak{so}(2)$ generators and even-count diagonal sign flips.

## Main declarations

- `Matrix.IsLeadingBlockUpperTriangular`, `Matrix.isLeadingBlockUpperTriangular_def`,
  `Matrix.isLeadingBlockUpperTriangular_iff`,
  `Matrix.isLeadingBlockUpperTriangular_iff_blockTriangular`,
  `Matrix.isLeadingBlockUpperTriangular_zero`, `Matrix.isLeadingBlockUpperTriangular_one`,
  `Matrix.isLeadingBlockUpperTriangular_zero_cols`,
  `Matrix.diagonal_mul_of_isLeadingBlockUpperTriangular`,
  `Matrix.not_isLeadingBlockUpperTriangular_single`,
  `Matrix.IsLeadingBlockUpperTriangular.charpoly_eq`: leading-`k` block upper triangularity,
  algebraic closure under left diagonal multiplication, sharpness, and charpoly factorization.
- `Matrix.exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots`: weak real Schur
  block reduction along any submultiset `L` of real characteristic roots.
- `Matrix.even_card_filter_neg_roots_charpoly_of_det_pos`: negative real root parity for
  `0 < M.det`.
- `Matrix.rotGen2`, `Matrix.rotGen2_def`, `Matrix.rotGen2_transpose`, `Matrix.rotGen2_smul`,
  `Matrix.exp_rotGen2`, `Matrix.exp_rotGen2_pi`: planar $\mathfrak{so}(2)$ generator and its
  exponential.
- `Matrix.signDiagonal`, `Matrix.signDiagonal_def`, `Matrix.signDiagonal_apply`,
  `Matrix.signDiagonal_mul_self`, `Matrix.signDiagonal_mem_orthogonalGroup`,
  `Matrix.det_signDiagonal`, `Matrix.signDiagonal_mem_range_exp_of_even`,
  `Matrix.neg_one_fin_one_not_mem_range_exp`: diagonal sign-flip matrices, even-count exponential
  range membership, and $1 \times 1$ reflection non-membership witness.

## Source correspondence

- `Matrix.IsLeadingBlockUpperTriangular`,
  `Matrix.isLeadingBlockUpperTriangular_def`, `Matrix.isLeadingBlockUpperTriangular_iff`,
  `Matrix.isLeadingBlockUpperTriangular_zero`, `Matrix.isLeadingBlockUpperTriangular_one`,
  `Matrix.diagonal_mul_of_isLeadingBlockUpperTriangular`, `Matrix.rotGen2`, `Matrix.rotGen2_smul`,
  `Matrix.signDiagonal`, `Matrix.signDiagonal_def`, `Matrix.signDiagonal_apply`,
  `Matrix.signDiagonal_mul_self`, `Matrix.det_signDiagonal`.
- `Matrix.IsLeadingBlockUpperTriangular.charpoly_eq`,
  `Matrix.exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots`,
  `Matrix.even_card_filter_neg_roots_charpoly_of_det_pos`, `Matrix.exp_rotGen2`,
  `Matrix.exp_rotGen2_pi`, `Matrix.signDiagonal_mem_range_exp_of_even`,
  `Matrix.neg_one_fin_one_not_mem_range_exp`.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace

namespace Matrix

/-! ### Weak Real Schur Block Reduction -/

section IsLeadingBlockUpperTriangular

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is leading-`k` block upper triangular if all entries
strictly below the diagonal in its first `k` columns vanish (`A i j = 0` for `j < k` and
`j < i`). -/
def IsLeadingBlockUpperTriangular {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Prop :=
  ∀ i j : Fin n, j.val < k → j.val < i.val → A i j = 0

/-- Definitional expansion of `Matrix.IsLeadingBlockUpperTriangular`. -/
theorem isLeadingBlockUpperTriangular_def {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    A.IsLeadingBlockUpperTriangular k = (∀ i j : Fin n, j.val < k → j.val < i.val → A i j = 0) := by
      rfl

/-- Characterization of `Matrix.IsLeadingBlockUpperTriangular`. -/
theorem isLeadingBlockUpperTriangular_iff {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} {k : ℕ} :
    A.IsLeadingBlockUpperTriangular k ↔ ∀ i j : Fin n, j.val < k → j.val < i.val → A i j = 0 := by
      rfl

/-- Leading-`k` block upper triangularity is equivalent to `BlockTriangular` with respect to the
clamped index ranking `fun i : Fin n ↦ min i.1 k`. -/
theorem isLeadingBlockUpperTriangular_iff_blockTriangular {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} {k : ℕ} :
    A.IsLeadingBlockUpperTriangular k ↔ A.BlockTriangular (fun i : Fin n ↦ min i.val k) := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hjk hij ↦ ?_⟩
  · dsimp only at hij
    exact h i j (by omega) (by omega)
  · exact h (by dsimp only; omega)

/-- The zero matrix is leading-`k` block upper triangular for every `k`. -/
@[simp]
theorem isLeadingBlockUpperTriangular_zero {n : ℕ} {R : Type*} [Zero R] (k : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).IsLeadingBlockUpperTriangular k :=
  fun _ _ _ _ ↦ rfl

/-- The identity matrix is leading-`k` block upper triangular for every `k`. -/
@[simp]
theorem isLeadingBlockUpperTriangular_one {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).IsLeadingBlockUpperTriangular k :=
  fun _ _ _ hij ↦ one_apply_ne (Fin.ne_of_gt hij)

/-- Every square matrix is leading-`0` block upper triangular. -/
@[simp]
theorem isLeadingBlockUpperTriangular_zero_cols {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) : A.IsLeadingBlockUpperTriangular 0 :=
  fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)

/-- Left multiplication by a diagonal matrix preserves `Matrix.IsLeadingBlockUpperTriangular`. -/
theorem diagonal_mul_of_isLeadingBlockUpperTriangular {n : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] {A : Matrix (Fin n) (Fin n) R} {k : ℕ}
    (hA : A.IsLeadingBlockUpperTriangular k) (s : Fin n → R) :
    (diagonal s * A).IsLeadingBlockUpperTriangular k := by
  intro i j hjk hij
  rw [diagonal_mul, hA i j hjk hij, mul_zero]

/-- Sharpness witness: on `Fin (n + 2)`, the strictly lower entry matrix `single 1 0 1` fails
`IsLeadingBlockUpperTriangular (k + 1)` for every `k`. -/
theorem not_isLeadingBlockUpperTriangular_single {n k : ℕ} {R : Type*}
    [Zero R] [One R] [NeZero (1 : R)] :
    ¬ (Matrix.single (1 : Fin (n + 2)) (0 : Fin (n + 2)) (1 : R)).IsLeadingBlockUpperTriangular
      (k + 1) := by
  intro h
  have h10 : (0 : Fin (n + 2)).val < (1 : Fin (n + 2)).val := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  have hzero := h 1 0 (Nat.zero_lt_succ k) h10
  simp at hzero

/-- If `A : Matrix (Fin n) (Fin n) R` is leading-`k` block upper triangular with `k ≤ n`, its
characteristic polynomial factors into the leading `k` linear factors `(X - C (A i i))` and the
characteristic polynomial of the trailing `(n - k) × (n - k)` principal submatrix. -/
theorem IsLeadingBlockUpperTriangular.charpoly_eq {n k : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLeadingBlockUpperTriangular k) (hkn : k ≤ n) :
    A.charpoly =
      (A.submatrix (fun j : Fin (n - k) ↦ (⟨k + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))
        (fun j : Fin (n - k) ↦ (⟨k + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))).charpoly *
        ∏ i : Fin k, (X -
          C (A ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩)) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
  let B : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) R := reindex e.symm e.symm A
  have he_inl (i : Fin k) : (e (Sum.inl i)).val = i.val := by
    simp [e, finSumFinEquiv_apply_left]
  have he_inr (j : Fin (n - k)) : (e (Sum.inr j)).val = k + j.val := by
    simp [e, finSumFinEquiv_apply_right]
  have hB_eq : B = fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
    have h21 : B.toBlocks₂₁ = 0 := by
      ext i j
      simp only [B, toBlocks₂₁, reindex_apply, Equiv.symm_symm, submatrix_apply, of_apply,
        Matrix.zero_apply]
      apply hA
      · rw [he_inl]; exact j.isLt
      · rw [he_inl, he_inr]; omega
    rw [← h21, fromBlocks_toBlocks]
  have hB11 : B.toBlocks₁₁.IsUpperTriangular := by
    intro i j hij
    simp only [B, toBlocks₁₁, reindex_apply, Equiv.symm_symm, submatrix_apply, of_apply]
    apply hA
    · rw [he_inl]; exact j.isLt
    · rw [he_inl, he_inl]; exact hij
  have hB_char : A.charpoly = B.charpoly := (charpoly_reindex e.symm A).symm
  rw [hB_char]
  conv_lhs => rw [hB_eq]
  rw [charpoly_fromBlocks_zero₂₁, charpoly_of_isUpperTriangular _ hB11, mul_comm]
  congr 1

end IsLeadingBlockUpperTriangular

section WeakRealSchur

private lemma exists_ker_of_eval_charpoly_real {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [eval_charpoly] at hμ
  have hneg : scalar (Fin d) μ - A = -(A - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

private lemma charpoly_conj_orthogonal {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (Qᵀ * M * Q).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).mp hQ,
    Matrix.one_mul]

private lemma prod_X_sub_C_roots_list (L : List ℝ) :
    (∏ i : Fin L.length, (X - C L[i.val])).roots = (L : Multiset ℝ) := by
  have hprod : (∏ i : Fin L.length, (X - C L[i.val])) =
      (((Finset.univ : Finset (Fin L.length)).val.map fun i ↦ L[i.val]).map
        fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, roots_multiset_prod_X_sub_C]
  change (List.finRange L.length : Multiset (Fin L.length)).map (fun i ↦ L[i.val]) = ↑L
  rw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_getElem]

private lemma weak_real_schur_aux :
    ∀ (L : List ℝ) (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      (L : Multiset ℝ) ≤ M.charpoly.roots →
      ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
        let A := Qᵀ * M * Q
        A.IsLeadingBlockUpperTriangular L.length ∧
        (∀ (i : Fin n) (hi : i.val < L.length), A i i = L[i.val]'hi) := by
  intro L
  induction L with
  | nil =>
    intro n M _
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, List.length_nil,
      isLeadingBlockUpperTriangular_zero_cols, true_and]
    exact fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | cons μ L' ih =>
    intro n M hL
    have hμ_mem : μ ∈ M.charpoly.roots := Multiset.subset_of_le hL (by simp)
    have hn_ne : n ≠ 0 := by rintro rfl; simp [Matrix.charpoly] at hμ_mem
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hμ_root : M.charpoly.eval μ = 0 := isRoot_of_mem_roots hμ_mem
    obtain ⟨v0, hv0_ne, hv0_eig⟩ := exists_ker_of_eval_charpoly_real hμ_root
    let u0_raw : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 v0
    let u0 : EuclideanSpace ℝ (Fin (d + 1)) := (‖u0_raw‖⁻¹ : ℝ) • u0_raw
    have hu0_norm : ‖u0‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.mpr fun h ↦ hv0_ne (congrArg WithLp.ofLp h))]
    have hMu0 : M *ᵥ u0.ofLp = μ • u0.ofLp := by
      change M *ᵥ ((‖u0_raw‖⁻¹ : ℝ) • v0) = μ • ((‖u0_raw‖⁻¹ : ℝ) • v0)
      rw [mulVec_smul, hv0_eig, smul_comm]
    have horth : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u0) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩; subst hi hj; simp [inner_self_eq_norm_sq_to_K, hu0_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hb0 : b 0 = u0 := hb 0 (Set.mem_singleton 0)
    let Q1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix b.toBasis
    have hQ1 : Q1 ∈ orthogonalGroup (Fin (d + 1)) ℝ := by
      have hU :=
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toMatrix_orthonormalBasis_mem_unitary b
      rw [mem_orthogonalGroup_iff]
      simpa [Q1, mem_unitaryGroup_iff, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hU
    have hQ1_apply (j k) : Q1 j k = (b k).ofLp j := by simp [Q1, Module.Basis.toMatrix_apply]
    have hMQ1_col0 : ∀ j, (M * Q1) j 0 = μ * u0.ofLp j := fun j ↦ by
      rw [Matrix.mul_apply, show (∑ k, M j k * Q1 k 0) = (M *ᵥ u0.ofLp) j by
        simp [mulVec, dotProduct, hQ1_apply, hb0], hMu0]; rfl
    let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Q1ᵀ * M * Q1
    have hB_col : ∀ i : Fin (d + 1), B i 0 = μ * ⟪b i, b 0⟫_ℝ := fun i ↦ by
      rw [show B = Q1ᵀ * (M * Q1) from Matrix.mul_assoc _ _ _, Matrix.mul_apply, hb0,
        PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [transpose_apply, hQ1_apply, hMQ1_col0 k, RCLike.inner_apply]
      change (b i).ofLp k * (μ * u0.ofLp k) = μ * (u0.ofLp k * (b i).ofLp k)
      ring
    have hB00 : B 0 0 = μ := by
      rw [hB_col 0, real_inner_self_eq_norm_sq, hb0, hu0_norm, one_pow, mul_one]
    have hB_col0 : ∀ i : Fin d, B i.succ 0 = 0 := fun i ↦ by
      rw [hB_col i.succ, b.orthonormal.2 (Fin.succ_ne_zero i), mul_zero]
    have hB_tri1 : B.IsLeadingBlockUpperTriangular 1 := by
      intro i j hj hij
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt hij)
      exact hB_col0 i'
    let M1 : Matrix (Fin d) (Fin d) ℝ := B.submatrix Fin.succ Fin.succ
    have hB_char : B.charpoly = M1.charpoly * (X - C μ) := by
      have hchar := hB_tri1.charpoly_eq (Nat.succ_le_succ (Nat.zero_le d))
      rw [Fin.prod_univ_one] at hchar
      rw [hchar, show (⟨(0 : Fin 1).val, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 from rfl, hB00]
      congr 2; ext i j
      simp only [M1, submatrix_apply]
      congr 1 <;> exact Fin.ext (Nat.add_comm 1 _)
    have hM_char : M.charpoly = (X - C μ) * M1.charpoly := by
      rw [← charpoly_conj_orthogonal hQ1 M, hB_char, mul_comm]
    have hL' : (L' : Multiset ℝ) ≤ M1.charpoly.roots := by
      have hroots : M.charpoly.roots = μ ::ₘ M1.charpoly.roots := by
        rw [hM_char, roots_mul (mul_ne_zero (X_sub_C_ne_zero μ) (charpoly_monic M1).ne_zero),
          roots_X_sub_C, Multiset.singleton_add]
      rw [hroots] at hL
      exact (Multiset.cons_le_cons_iff μ).mp (by simpa using hL)
    obtain ⟨Q2, hQ2, hA2_tri, hA2_diag⟩ := ih d M1 hL'
    let e1 : Fin 1 ⊕ Fin d ≃ Fin (d + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
    have he1_inl (i : Fin 1) : e1 (Sum.inl i) = 0 := by
      ext; simp [e1, finSumFinEquiv_apply_left, Fin.eq_zero i]
    have he1_inr (j : Fin d) : e1 (Sum.inr j) = j.succ := Fin.ext (by simp [e1])
    let Q_ext : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      reindex e1 e1 (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q2)
    have hQ_ext_t : Q_extᵀ =
        reindex e1 e1 (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q2ᵀ) := by
      ext i j
      rcases hi : e1.symm i with a | a <;> rcases hj : e1.symm j with b | b <;>
        simp [Q_ext, hi, hj, Fin.eq_zero]
    have hQ_ext : Q_ext ∈ orthogonalGroup (Fin (d + 1)) ℝ := by
      rw [mem_orthogonalGroup_iff, hQ_ext_t]
      have hQ2_ort : Q2 * Q2ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ2
      change (Matrix.reindexRingEquiv ℝ e1) (fromBlocks 1 0 0 Q2) *
          (Matrix.reindexRingEquiv ℝ e1) (fromBlocks 1 0 0 Q2ᵀ) = 1
      rw [← map_mul, fromBlocks_multiply]
      simp [hQ2_ort, fromBlocks_one]
    refine ⟨Q1 * Q_ext, Submonoid.mul_mem _ hQ1 hQ_ext, ?_⟩
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Q1 * Q_ext)ᵀ * M * (Q1 * Q_ext)
    change A.IsLeadingBlockUpperTriangular (μ :: L').length ∧
      (∀ (i : Fin (d + 1)) (hi : i.val < (μ :: L').length), A i i = (μ :: L')[i.val]'hi)
    have hB_sub : B.submatrix e1 e1 =
        fromBlocks (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inl))
          (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inr)) 0 M1 := by
      ext (i | i) (j | j) <;> simp [M1, he1_inl, he1_inr, hB_col0]
    have hA_sub : A.submatrix e1 e1 =
        fromBlocks (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inl))
          (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inr) * Q2) 0 (Q2ᵀ * M1 * Q2) := by
      have hconj : A.submatrix e1 e1 =
          Q_extᵀ.submatrix e1 e1 * B.submatrix e1 e1 * Q_ext.submatrix e1 e1 := by
        rw [show A = Q_extᵀ * B * Q_ext by simp only [A, B, transpose_mul, Matrix.mul_assoc]]
        change (Matrix.reindexRingEquiv ℝ e1.symm) (Q_extᵀ * B * Q_ext) = _
        rw [map_mul, map_mul]; rfl
      have hQ_ext_sub : Q_ext.submatrix e1 e1 =
          fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q2 := by ext i j; simp [Q_ext]
      have hQ_ext_t_sub : Q_extᵀ.submatrix e1 e1 =
          fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q2ᵀ := by rw [hQ_ext_t]; ext i j; simp
      rw [hconj, hQ_ext_t_sub, hQ_ext_sub, hB_sub, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    have hA00 : A 0 0 = μ := by
      simpa [he1_inl, hB00] using congrFun (congrFun hA_sub (Sum.inl 0)) (Sum.inl 0)
    have hA_col0 : ∀ i : Fin d, A i.succ 0 = 0 := fun i ↦ by
      simpa [he1_inl, he1_inr] using congrFun (congrFun hA_sub (Sum.inr i)) (Sum.inl 0)
    have hA_succ : A.submatrix Fin.succ Fin.succ = Q2ᵀ * M1 * Q2 := by
      ext i j; simpa [he1_inr] using congrFun (congrFun hA_sub (Sum.inr i)) (Sum.inr j)
    refine ⟨?_, ?_⟩
    · intro i j hj hij
      rw [List.length_cons] at hj
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt hij)
        exact hA_col0 i'
      · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hij
        obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        change (A.submatrix Fin.succ Fin.succ) i' j' = 0
        rw [hA_succ]
        exact hA2_tri i' j' (Nat.succ_lt_succ_iff.mp hj) (Nat.succ_lt_succ_iff.mp hij)
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hA00
      · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        change (A.submatrix Fin.succ Fin.succ) i' i' = (μ :: L')[i'.val + 1]'(by simpa using hi)
        rw [hA_succ]
        exact hA2_diag i' (Nat.succ_lt_succ_iff.mp (by simpa using hi))

/-- **Weak real Schur block reduction**: for any real `n × n` matrix `M` and any list `L` of real
characteristic roots (`(L : Multiset ℝ) ≤ M.charpoly.roots`), there exists an orthogonal matrix
`Q ∈ orthogonalGroup (Fin n) ℝ` such that `A := Qᵀ * M * Q` is leading-`L.length` block upper
triangular, carries `L` on its first `L.length` diagonal entries, and has trailing
`(n - L.length) × (n - L.length)` block complementary to `L` in both `charpoly` and `roots`. -/
theorem exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {L : List ℝ} (hL : (L : Multiset ℝ) ≤ M.charpoly.roots) :
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
      let A := Qᵀ * M * Q
      A.IsLeadingBlockUpperTriangular L.length ∧
      (∀ (i : Fin n) (hi : i.val < L.length), A i i = L[i.val]'hi) ∧
      (A.submatrix
        (fun j : Fin (n - L.length) ↦ (⟨L.length + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))
        (fun j : Fin (n - L.length) ↦
          (⟨L.length + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))).charpoly *
          (∏ i : Fin L.length, (X - C L[i.val])) = M.charpoly ∧
      (A.submatrix
        (fun j : Fin (n - L.length) ↦ (⟨L.length + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))
        (fun j : Fin (n - L.length) ↦
          (⟨L.length + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))).charpoly.roots +
          ↑L = M.charpoly.roots := by
  obtain ⟨Q, hQ, htri, hdiag⟩ := weak_real_schur_aux L n M hL
  have hkn : L.length ≤ n := by
    simpa [charpoly_natDegree_eq_dim] using
      (Multiset.card_le_card hL).trans (card_roots' M.charpoly)
  have hchar : ((Qᵀ * M * Q).submatrix
      (fun j : Fin (n - L.length) ↦ (⟨L.length + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))
      (fun j : Fin (n - L.length) ↦
        (⟨L.length + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ : Fin n))).charpoly *
      (∏ i : Fin L.length, (X - C L[i.val])) = M.charpoly := by
    have h := (htri.charpoly_eq hkn).symm.trans (charpoly_conj_orthogonal hQ M)
    rw [← h]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hdiag ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ i.isLt]
  refine ⟨Q, hQ, htri, hdiag, hchar, ?_⟩
  have hprod_ne : (∏ i : Fin L.length, (X - C L[i.val])) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _
  rw [← hchar, roots_mul (mul_ne_zero (charpoly_monic _).ne_zero hprod_ne),
    prod_X_sub_C_roots_list]

private lemma prod_pos_iff_even_card_of_forall_neg (s : Multiset ℝ) (hs : ∀ x ∈ s, x < 0) :
    0 < s.prod ↔ Even s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a < 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x < 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hs_ne : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hs' 0 h0).false
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.even_add_one, ← ih hs']
    exact ⟨fun hpos hpos_s ↦ not_le_of_gt hpos (mul_neg_of_neg_of_pos ha hpos_s).le,
      fun hnpos ↦ mul_pos_of_neg_of_neg ha (lt_of_le_of_ne (not_lt.mp hnpos) hs_ne)⟩

/-- If a real square matrix `M` has strictly positive determinant, then its characteristic
polynomial has an even number of negative real roots (counted with algebraic multiplicity). -/
theorem even_card_filter_neg_roots_charpoly_of_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : 0 < M.det) :
    Even (M.charpoly.roots.filter (· < 0)).card := by
  obtain ⟨c, hc_nonneg, hdet⟩ := M.exists_det_aeval_eq_mul_prod_roots X
  simp only [aeval_X, eval_X, Multiset.map_id'] at hdet
  have hroots_pos : 0 < M.charpoly.roots.prod := pos_of_mul_pos_right (hdet ▸ hM) hc_nonneg
  have h0_not_mem : (0 : ℝ) ∉ M.charpoly.roots := fun h0 ↦
    hroots_pos.ne' (Multiset.prod_eq_zero h0)
  have hsplit : M.charpoly.roots.prod =
      (M.charpoly.roots.filter (· < 0)).prod * (M.charpoly.roots.filter fun x ↦ ¬ x < 0).prod := by
    conv_lhs => rw [← Multiset.filter_add_not (· < 0) M.charpoly.roots]
    rw [Multiset.prod_add]
  have hnonneg_pos : 0 < (M.charpoly.roots.filter fun x ↦ ¬ x < 0).prod :=
    Multiset.prod_pos fun x hx ↦ by
      obtain ⟨hx_mem, hx_nlt⟩ := Multiset.mem_filter.mp hx
      exact lt_of_le_of_ne (not_lt.mp hx_nlt) (fun h0 : 0 = x ↦ h0_not_mem (h0 ▸ hx_mem))
  have hneg_pos : 0 < (M.charpoly.roots.filter (· < 0)).prod :=
    pos_of_mul_pos_left (hsplit ▸ hroots_pos) hnonneg_pos.le
  exact (prod_pos_iff_even_card_of_forall_neg _ fun x hx ↦
    (Multiset.mem_filter.mp hx).2).mp hneg_pos

end WeakRealSchur

/-! ### `SO(2)` Plane Rotation Generator and Sign-Flip Diagonal Exponentials -/

section RotGen2

/-- The canonical skew-symmetric $2 \times 2$ infinitesimal rotation generator
$\begin{pmatrix} 0 & -t \\ t & 0 \end{pmatrix}$. -/
def rotGen2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -t], ![t, 0]]

/-- Definitional expansion of `Matrix.rotGen2`. -/
theorem rotGen2_def (t : ℝ) : rotGen2 t = Matrix.of ![![0, -t], ![t, 0]] := by rfl

@[simp, grind =] theorem rotGen2_zero_zero (t : ℝ) : rotGen2 t 0 0 = 0 := by rfl

@[simp, grind =] theorem rotGen2_zero_one (t : ℝ) : rotGen2 t 0 1 = -t := by rfl

@[simp, grind =] theorem rotGen2_one_zero (t : ℝ) : rotGen2 t 1 0 = t := by rfl

@[simp, grind =] theorem rotGen2_one_one (t : ℝ) : rotGen2 t 1 1 = 0 := by rfl

/-- `Matrix.rotGen2` is skew-symmetric. -/
theorem rotGen2_transpose (t : ℝ) : (rotGen2 t)ᵀ = -rotGen2 t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scaling the unit planar rotation generator gives `Matrix.rotGen2 t`. -/
theorem rotGen2_smul (t : ℝ) : t • rotGen2 1 = rotGen2 t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma rotGen2_sq (t : ℝ) :
    rotGen2 t ^ 2 = -(t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_two]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma rotGen2_pow_two_mul (t : ℝ) (m : ℕ) :
    rotGen2 t ^ (2 * m) = ((-1) ^ m * t ^ (2 * m)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih, rotGen2_sq, smul_mul_smul_comm,
      mul_one]
    congr 1; rw [pow_succ (-1 : ℝ), pow_add]; ring

private lemma rotGen2_pow_two_mul_add_one (t : ℝ) (m : ℕ) :
    rotGen2 t ^ (2 * m + 1) = ((-1) ^ m * t ^ (2 * m + 1)) • rotGen2 1 := by
  rw [pow_succ, rotGen2_pow_two_mul, ← rotGen2_smul t, smul_mul_smul_comm, one_mul, pow_succ]
  congr 1; ring

/-- The matrix exponential of `Matrix.rotGen2 t` is the planar rotation matrix through angle `t`. -/
theorem exp_rotGen2 (t : ℝ) :
    NormedSpace.exp (rotGen2 t) =
      Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]] := by
  ext i j
  have hexp := exp_series_hasSum_exp_apply (rotGen2 t) i j
  have hcos : HasSum (fun m : ℕ ↦ ((2 * m).factorial⁻¹ : ℚ) • ((-1 : ℝ) ^ m * t ^ (2 * m)))
      (Real.cos t) := by
    simpa [Rat.smul_def, div_eq_inv_mul, mul_assoc] using Real.hasSum_cos t
  have hsin : HasSum (fun m : ℕ ↦ ((2 * m + 1).factorial⁻¹ : ℚ) • ((-1 : ℝ) ^ m * t ^ (2 * m + 1)))
      (Real.sin t) := by
    simpa [Rat.smul_def, div_eq_inv_mul, mul_assoc] using Real.hasSum_sin t
  have hz : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
  have htarget : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (rotGen2 t ^ k) i j)
      ((Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]) i j) := by
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [← add_zero (Real.cos t)]
      exact HasSum.even_add_odd (f := fun k ↦ (k.factorial⁻¹ : ℚ) • (rotGen2 t ^ k) 0 0)
        (by convert hcos using 1; ext m; simp [rotGen2_pow_two_mul])
        (by convert hz using 1; ext m; simp [rotGen2_pow_two_mul_add_one])
    · rw [← zero_add (-Real.sin t)]
      exact HasSum.even_add_odd (f := fun k ↦ (k.factorial⁻¹ : ℚ) • (rotGen2 t ^ k) 0 1)
        (by convert hz using 1; ext m; simp [rotGen2_pow_two_mul])
        (by convert hsin.neg using 1; ext m; simp [rotGen2_pow_two_mul_add_one, smul_neg])
    · rw [← zero_add (Real.sin t)]
      exact HasSum.even_add_odd (f := fun k ↦ (k.factorial⁻¹ : ℚ) • (rotGen2 t ^ k) 1 0)
        (by convert hz using 1; ext m; simp [rotGen2_pow_two_mul])
        (by convert hsin using 1; ext m; simp [rotGen2_pow_two_mul_add_one])
    · rw [← add_zero (Real.cos t)]
      exact HasSum.even_add_odd (f := fun k ↦ (k.factorial⁻¹ : ℚ) • (rotGen2 t ^ k) 1 1)
        (by convert hcos using 1; ext m; simp [rotGen2_pow_two_mul])
        (by convert hz using 1; ext m; simp [rotGen2_pow_two_mul_add_one])
  exact hexp.unique htarget

/-- Exponentiating `Matrix.rotGen2 Real.pi` gives `-1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
@[simp]
theorem exp_rotGen2_pi :
    NormedSpace.exp (rotGen2 Real.pi) = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [exp_rotGen2]; ext i j; fin_cases i <;> fin_cases j <;> simp

end RotGen2

section SignDiagonal

/-- The `n × n` diagonal sign matrix with `-1` on the first `k` diagonal entries (`i.1 < k`) and
`1` on the remaining diagonal entries. -/
def signDiagonal (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i : Fin n ↦ if i.val < k then (-1 : ℝ) else 1

/-- Definitional expansion of `Matrix.signDiagonal`. -/
theorem signDiagonal_def (n k : ℕ) :
    signDiagonal n k = diagonal fun i : Fin n ↦ if i.val < k then (-1 : ℝ) else 1 := by rfl

/-- Entrywise formula for `Matrix.signDiagonal`. -/
@[simp, grind =]
theorem signDiagonal_apply (n k : ℕ) (i j : Fin n) :
    signDiagonal n k i j = if i = j then (if i.val < k then (-1 : ℝ) else 1) else 0 := by
  simp [signDiagonal, diagonal_apply]

/-- Entrywise formula for left multiplication by `Matrix.signDiagonal n k`. -/
@[simp]
theorem signDiagonal_mul_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (signDiagonal n k * A) i j = if i.val < k then -A i j else A i j := by
  rw [signDiagonal_def, diagonal_mul]
  split_ifs <;> simp

/-- Left multiplication by `Matrix.signDiagonal n k` preserves leading-`k` block upper
triangularity. -/
theorem signDiagonal_mul_of_isLeadingBlockUpperTriangular {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsLeadingBlockUpperTriangular k) :
    (signDiagonal n k * A).IsLeadingBlockUpperTriangular k := by
  rw [signDiagonal_def]
  exact diagonal_mul_of_isLeadingBlockUpperTriangular hA _

/-- `Matrix.signDiagonal n k` is an involution. -/
theorem signDiagonal_mul_self (n k : ℕ) : signDiagonal n k * signDiagonal n k = 1 := by
  rw [signDiagonal_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; split_ifs <;> norm_num

/-- Every `Matrix.signDiagonal n k` is orthogonal. -/
theorem signDiagonal_mem_orthogonalGroup (n k : ℕ) :
    signDiagonal n k ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, signDiagonal_def, diagonal_transpose, ← signDiagonal_def,
    signDiagonal_mul_self]

/-- Determinant of `Matrix.signDiagonal n k`: `(-1) ^ min k n`. -/
theorem det_signDiagonal (n k : ℕ) : (signDiagonal n k).det = (-1 : ℝ) ^ min k n := by
  rw [signDiagonal_def, det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  congr 1
  have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < k).image Fin.val =
      Finset.range (min k n) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨hx ▸ hi, hx ▸ i.isLt⟩, fun ⟨hxk, hxn⟩ ↦ ⟨⟨x, hxn⟩, hxk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Every diagonal sign matrix `Matrix.signDiagonal n k` with `Even k` and `k ≤ n` lies in the
image of the real matrix exponential. -/
theorem signDiagonal_mem_range_exp_of_even {n k : ℕ} (hk : Even k) (hkn : k ≤ n) :
    signDiagonal n k ∈
      Set.range (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  rw [even_iff_exists_two_mul] at hk
  obtain ⟨m, rfl⟩ := hk
  let r := n - 2 * m
  let e : (Fin 2 × Fin m) ⊕ Fin r ≃ Fin n :=
    (finProdFinEquiv.sumCongr (Equiv.refl (Fin r))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn)))
  let B0 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
    blockDiagonal fun _ : Fin m ↦ rotGen2 Real.pi
  let X0 : Matrix ((Fin 2 × Fin m) ⊕ Fin r) ((Fin 2 × Fin m) ⊕ Fin r) ℝ :=
    fromBlocks B0 0 0 (0 : Matrix (Fin r) (Fin r) ℝ)
  refine ⟨reindex e e X0, ?_⟩
  have hexp_reindex : NormedSpace.exp (reindex e e X0) = reindex e e (NormedSpace.exp X0) := by
    ext i j
    refine exp_apply_eq_of_forall_pow_apply_eq (reindex e e X0) X0 i j (e.symm i) (e.symm j)
      fun p ↦ congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
        ((Matrix.reindexRingEquiv ℝ e).map_pow X0 p).symm
  have hexp_B0 : NormedSpace.exp B0 = -(1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases hb : b1 = b2
    · subst hb
      have heq := exp_apply_eq_of_forall_pow_apply_eq B0 (rotGen2 Real.pi) (a1, b1) (a2, b1) a1 a2
        fun p ↦ by
          change (B0 ^ p) (a1, b1) (a2, b1) = (rotGen2 Real.pi ^ p) a1 a2
          rw [show B0 = blockDiagonal fun _ : Fin m ↦ rotGen2 Real.pi from rfl,
            ← blockDiagonal_pow, blockDiagonal_apply_eq, Pi.pow_apply]
      rw [heq, exp_rotGen2_pi]
      by_cases ha : a1 = a2 <;> simp [ha]
    · have h := exp_series_hasSum_exp_apply B0 (a1, b1) (a2, b2)
      simp only [B0, ← blockDiagonal_pow, blockDiagonal_apply_ne _ _ _ hb, smul_zero] at h
      simpa [hb] using h.unique hasSum_zero
  have hneg1 : -(1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) = diagonal fun _ ↦ (-1 : ℝ) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  have hexp_X0 : NormedSpace.exp X0 =
      diagonal (Sum.elim (fun _ : Fin 2 × Fin m ↦ (-1 : ℝ)) (fun _ : Fin r ↦ 1)) := by
    rw [show X0 = fromBlocks B0 0 0 (0 : Matrix (Fin r) (Fin r) ℝ) from rfl,
      exp_fromBlocks_diagonal, hexp_B0, hneg1, NormedSpace.exp_zero, ← diagonal_one,
      fromBlocks_diagonal]
  rw [hexp_reindex, hexp_X0, signDiagonal_def]
  ext i j
  simp only [reindex_apply, submatrix_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases hi : e.symm i with p | q
    · have hlt : i.val < 2 * m := by
        rw [(Equiv.symm_apply_eq e).mp hi]
        simpa [e, finSumFinEquiv_apply_left] using (finProdFinEquiv p).isLt
      simp [hlt]
    · have hnlt : ¬ i.val < 2 * m := by
        rw [(Equiv.symm_apply_eq e).mp hi]; simp [e, finSumFinEquiv_apply_right]
      simp [hnlt]
  · simp [hij, (e.symm.injective.ne hij)]

/-- Non-vacuity separation witness: `-(1 : Matrix (Fin 1) (Fin 1) ℝ)` does not lie in the image
of `NormedSpace.exp`, showing the evenness hypothesis in
`Matrix.signDiagonal_mem_range_exp_of_even` is necessary. -/
theorem neg_one_fin_one_not_mem_range_exp :
    -(1 : Matrix (Fin 1) (Fin 1) ℝ) ∉
      Set.range (NormedSpace.exp : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ) := by
  rintro ⟨X, hX⟩
  have hdet := congrArg Matrix.det hX
  rw [Matrix.det_exp, det_neg, det_one, Fintype.card_fin, pow_one, mul_one,
    ← Real.exp_eq_exp_ℝ] at hdet
  linarith [Real.exp_pos X.trace]

end SignDiagonal

end Matrix
