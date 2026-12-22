/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.RealSymmetricSpectrum
public import PaperLib.Analysis.Matrix.RealSchur
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.LinearAlgebra.Matrix.Realify

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Real Matrix Exponentials, Two-Exponential Factorizations, and `GL_n(ℝ)` Components

This module develops the real matrix exponential theory on top of
`PaperLib.Analysis.Matrix.RealSchur` and
`PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity`:

- The negative-ray criterion for real matrix logarithms via real characteristic roots.
- The Mortini–Rupp two-exponential factorization for real matrices with positive determinant
  and its reflection-augmented counterpart for negative determinant.
- Characterization of the positive- and negative-determinant sets `G⁺` and `G⁻` as products of
  matrix exponentials, their path-connectedness, and their identification as the connected
  components of `GL_n(ℝ)` containing `1` and a coordinate reflection.
- The unconditional square characterization of `Set.range (NormedSpace.exp : Matrix ι ι ℝ → _)`
  and the doubled block-diagonal logarithm theorem `fromBlocks A 0 0 A ∈ Set.range exp` for every
  invertible real matrix `A`, proved via `TauCeti`'s `Matrix.realify`.

## Main declarations

- `Matrix.mem_realSymmSpectrum_iff_isRoot_charpoly`,
  `Matrix.ofReal_mem_realSymmSpectrum_iff_isRoot_charpoly`,
  `Matrix.mem_range_exp_of_forall_nonpos_not_isRoot_charpoly`: identification of
  `realSymmSpectrum M` with roots of `M.charpoly` and the negative-ray real matrix logarithm
  criterion.
- `Matrix.exists_eq_exp_mul_exp_of_det_pos_fin`, `Matrix.exists_eq_exp_mul_exp_of_det_pos`:
  every real square matrix with `0 < M.det` factors as `exp B₁ * exp B₂`.
- `Matrix.det_exp_pos`, `Matrix.reflectDiag`, `Matrix.reflectDiag_def`,
  `Matrix.reflectDiag_apply`, `Matrix.reflectDiag_mul_self`, `Matrix.det_reflectDiag`,
  `Matrix.exists_eq_reflectDiag_mul_exp_mul_exp_of_det_neg`,
  `Matrix.exists_eq_signDiagonal_one_mul_exp_mul_exp_of_det_neg`: positivity of `det (exp B)`,
  single-coordinate diagonal reflection, and two-exponential factorization for `M.det < 0`.
- `Matrix.posDet_eq_mul_range_exp`, `Matrix.posDet_eq_list_prod_exp`,
  `Matrix.negDet_eq_reflectDiag_mul_range_exp`, `Matrix.negDet_eq_reflectDiag_mul_list_prod_exp`,
  `Matrix.isPathConnected_posDet`, `Matrix.isPathConnected_negDet`,
  `Matrix.connectedComponentIn_isUnit_one_eq_posDet`,
  `Matrix.connectedComponentIn_isUnit_reflectDiag_eq_negDet`: exponential-product
  characterizations, path-connectedness, and connected components of `GL_n(ℝ)`.
- `Matrix.exists_sq_of_mem_range_exp`, `Matrix.mem_range_exp_iff_isUnit_and_exists_sq`,
  `Matrix.zero_notMem_range_exp`, `Matrix.realify_exp_half_sq_eq_fromBlocks`,
  `Matrix.fromBlocks_diag_self_mem_range_exp_of_isUnit`,
  `Matrix.reindex_fromBlocks_diag_self_mem_range_exp_of_isUnit`: unconditional square
  characterization of real matrix exponentials (with singular witness `0`) and doubled
  block-diagonal logarithms via `Matrix.realify`.
-/

public section

noncomputable section

open Polynomial

namespace Matrix

/-! ### Negative-Ray Real Matrix Exponential Criterion -/

section NegativeRay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex number `z` belongs to the Kaplansky real-symmetric spectrum of a real square matrix
`M` if and only if `z` is a root of the complexified characteristic polynomial of `M`. -/
theorem mem_realSymmSpectrum_iff_isRoot_charpoly (M : Matrix ι ι ℝ) (z : ℂ) :
    z ∈ realSymmSpectrum M ↔ (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [realSymmSpectrum_eq_spectrum_map, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Polynomial.IsRoot.def,
    ← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal]

/-- A real scalar `(x : ℂ)` belongs to the Kaplansky real-symmetric spectrum of a real square
matrix `M` if and only if `x` is a root of `M.charpoly`. -/
theorem ofReal_mem_realSymmSpectrum_iff_isRoot_charpoly (M : Matrix ι ι ℝ) (x : ℝ) :
    (x : ℂ) ∈ realSymmSpectrum M ↔ M.charpoly.IsRoot x := by
  rw [mem_realSymmSpectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    ← Polynomial.eval₂_eq_eval_map, show (x : ℂ) = algebraMap ℝ ℂ x from rfl,
    Polynomial.eval₂_at_apply, Polynomial.IsRoot.def,
    map_eq_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective]

/-- If a real square matrix `M` has no nonpositive real characteristic roots, then `M` lies in the
image of the real matrix exponential. -/
theorem mem_range_exp_of_forall_nonpos_not_isRoot_charpoly {M : Matrix ι ι ℝ}
    (h : ∀ x : ℝ, x ≤ 0 → ¬ M.charpoly.IsRoot x) :
    M ∈ Set.range (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  open scoped Norms.Operator in
  exact NormedSpace.mem_range_exp_of_forall_nonpos_notMem_realSymmSpectrum fun s hs ↦
    (ofReal_mem_realSymmSpectrum_iff_isRoot_charpoly M s).not.mpr (h s hs)

end NegativeRay

/-! ### Mortini–Rupp Two-Exponential Factorization -/

section TwoExponential

/-- Every real `n × n` matrix with strictly positive determinant factors as a product of two real
matrix exponentials `NormedSpace.exp B₁ * NormedSpace.exp B₂`. -/
theorem exists_eq_exp_mul_exp_of_det_pos_fin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : 0 < M.det) :
    ∃ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ, M = NormedSpace.exp B₁ * NormedSpace.exp B₂ := by
  let S : Multiset ℝ := M.charpoly.roots.filter (· < 0)
  obtain ⟨L, hL_eq⟩ := Quotient.exists_rep S
  change (L : Multiset ℝ) = S at hL_eq
  have hL_le : (L : Multiset ℝ) ≤ M.charpoly.roots :=
    hL_eq ▸ Multiset.filter_le (· < 0) M.charpoly.roots
  have hL_even : Even L.length := by
    have hcard : (L : Multiset ℝ).card = S.card := congrArg Multiset.card hL_eq
    rw [Multiset.coe_card] at hcard
    rw [hcard]
    exact even_card_filter_neg_roots_charpoly_of_det_pos hM
  have hL_neg : ∀ i : Fin L.length, L[i.val] < 0 := fun i ↦ by
    have hmem : L[i.val] ∈ S := hL_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem i.isLt)
    exact (Multiset.mem_filter.mp hmem).2
  have hkn : L.length ≤ n := by
    simpa [charpoly_natDegree_eq_dim] using
      (Multiset.card_le_card hL_le).trans (Polynomial.card_roots' M.charpoly)
  obtain ⟨Q, hQ, htri, hdiag, _, hroots⟩ :=
    exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots M hL_le
  let A : Matrix (Fin n) (Fin n) ℝ := Qᵀ * M * Q
  let k : ℕ := L.length
  let idx : Fin (n - k) → Fin n := fun j ↦ ⟨k + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩
  let D : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := A.submatrix idx idx
  have hD_no_neg : ∀ x : ℝ, x < 0 → ¬ D.charpoly.IsRoot x := by
    have hfilt : (D.charpoly.roots + (L : Multiset ℝ)).filter (· < 0) = S := by
      rw [hroots]
    rw [Multiset.filter_add] at hfilt
    have hL_filt : (L : Multiset ℝ).filter (· < 0) = S := by
      rw [Multiset.filter_eq_self.mpr]
      · exact hL_eq
      · intro x hx
        have hmem : x ∈ S := hL_eq ▸ hx
        exact (Multiset.mem_filter.mp hmem).2
    rw [hL_filt, add_eq_right] at hfilt
    intro x hx hroot
    have hx_mem : x ∈ D.charpoly.roots :=
      (Polynomial.mem_roots (charpoly_monic D).ne_zero).mpr hroot
    have hx_filt : x ∈ D.charpoly.roots.filter (· < 0) := Multiset.mem_filter.mpr ⟨hx_mem, hx⟩
    rw [hfilt] at hx_filt
    exact Multiset.notMem_zero x hx_filt
  let P : Matrix (Fin n) (Fin n) ℝ := signDiagonal n k
  have hPA_tri : (P * A).IsLeadingBlockUpperTriangular k :=
    signDiagonal_mul_of_isLeadingBlockUpperTriangular htri
  have hPA_sub : (P * A).submatrix idx idx = D := by
    ext i j
    simp only [P, D, submatrix_apply, signDiagonal_mul_apply]
    have hnot : ¬ (idx i).val < k := Nat.not_lt.mpr (Nat.le_add_right k i.val)
    simp [hnot]
  have hPA_diag : ∀ i : Fin k,
      (P * A) ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ =
          -L[i.val] := by
    intro i
    simp only [P, signDiagonal_mul_apply, i.isLt, ↓reduceIte]
    exact congrArg Neg.neg (hdiag ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ i.isLt)
  have hPA_char : (P * A).charpoly = D.charpoly * ∏ i : Fin k, (X - C (-L[i.val])) := by
    rw [hPA_tri.charpoly_eq hkn, hPA_sub]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hPA_diag i]
  have hQ_mul : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hQ_mul' : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hPA_det_pos : 0 < (P * A).det := by
    have hP_det : P.det = 1 := by
      rw [det_signDiagonal, Nat.min_eq_left hkn]
      exact Even.neg_one_pow hL_even
    have hA_det : A.det = M.det := by
      have hQ_det : Qᵀ.det * Q.det = 1 := by rw [← det_mul, hQ_mul', det_one]
      calc
        A.det = Qᵀ.det * M.det * Q.det := by simp [A, det_mul]
        _ = (Qᵀ.det * Q.det) * M.det := by ring
        _ = M.det := by rw [hQ_det, one_mul]
    rw [det_mul, hP_det, one_mul, hA_det]
    exact hM
  have hPA_no_nonpos : ∀ x : ℝ, x ≤ 0 → ¬ (P * A).charpoly.IsRoot x := by
    intro x hx hroot
    rcases eq_or_lt_of_le hx with rfl | hx_neg
    · rw [Polynomial.IsRoot.def, eval_charpoly, Matrix.scalar_apply, diagonal_zero,
        zero_sub, det_neg, Fintype.card_fin, mul_eq_zero] at hroot
      exact hPA_det_pos.ne' (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    · rw [hPA_char, Polynomial.IsRoot.def, eval_mul, mul_eq_zero] at hroot
      rcases hroot with hDroot | hprod
      · exact hD_no_neg x hx_neg hDroot
      · rw [eval_prod, Finset.prod_eq_zero_iff] at hprod
        obtain ⟨i, _, hi⟩ := hprod
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
        linarith [hL_neg i]
  obtain ⟨B, hB⟩ := mem_range_exp_of_forall_nonpos_not_isRoot_charpoly hPA_no_nonpos
  obtain ⟨C, hC⟩ := signDiagonal_mem_range_exp_of_even hL_even hkn
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨Q, Qᵀ, hQ_mul, hQ_mul'⟩
  refine ⟨u * C * u⁻¹, u * B * u⁻¹, ?_⟩
  rw [Matrix.exp_units_conj, Matrix.exp_units_conj, hC, hB]
  change M = Q * P * Qᵀ * (Q * (P * A) * Qᵀ)
  calc
    M = 1 * M * 1 := by simp
    _ = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [hQ_mul]
    _ = Q * A * Qᵀ := by simp [A, Matrix.mul_assoc]
    _ = Q * (P * P * A) * Qᵀ := by rw [signDiagonal_mul_self, Matrix.one_mul]
    _ = Q * P * (Qᵀ * Q) * (P * A) * Qᵀ := by rw [hQ_mul']; simp [Matrix.mul_assoc]
    _ = Q * P * Qᵀ * (Q * (P * A) * Qᵀ) := by simp [Matrix.mul_assoc]

/-- Every real square matrix with strictly positive determinant factors as a product of two real
matrix exponentials `NormedSpace.exp B₁ * NormedSpace.exp B₂`. -/
theorem exists_eq_exp_mul_exp_of_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : 0 < M.det) :
    ∃ B₁ B₂ : Matrix ι ι ℝ, M = NormedSpace.exp B₁ * NormedSpace.exp B₂ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hM' : 0 < (reindex e e M).det := by rwa [det_reindex_self]
  obtain ⟨B₁, B₂, hB⟩ := exists_eq_exp_mul_exp_of_det_pos_fin hM'
  refine ⟨reindex e.symm e.symm B₁, reindex e.symm e.symm B₂, ?_⟩
  rw [exp_reindex, exp_reindex]
  have hmul : reindex e.symm e.symm (NormedSpace.exp B₁) *
      reindex e.symm e.symm (NormedSpace.exp B₂) =
      reindex e.symm e.symm (NormedSpace.exp B₁ * NormedSpace.exp B₂) := by
    exact ((Matrix.reindexRingEquiv ℝ e.symm).map_mul (NormedSpace.exp B₁)
      (NormedSpace.exp B₂)).symm
  rw [hmul, ← hB]
  simp [reindex_apply]

end TwoExponential

/-! ### Determinant Sign, Coordinate Reflection, and Negative-Determinant Factorization -/

section ReflectionAndDetSign

/-- The determinant of every real matrix exponential is strictly positive. -/
theorem det_exp_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    0 < (NormedSpace.exp B).det := by
  rw [Matrix.det_exp, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos B.trace

/-- The single-coordinate diagonal reflection negating coordinate `i₀` and fixing all others. -/
def reflectDiag {ι : Type*} [DecidableEq ι] (i₀ : ι) : Matrix ι ι ℝ :=
  diagonal fun j ↦ if j = i₀ then (-1 : ℝ) else 1

/-- Definitional expansion of `Matrix.reflectDiag`. -/
theorem reflectDiag_def {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    reflectDiag i₀ = diagonal fun j ↦ if j = i₀ then (-1 : ℝ) else 1 := by rfl

/-- Entrywise formula for `Matrix.reflectDiag`. -/
@[simp, grind =]
theorem reflectDiag_apply {ι : Type*} [DecidableEq ι] (i₀ i j : ι) :
    reflectDiag i₀ i j = if i = j then (if i = i₀ then (-1 : ℝ) else 1) else 0 := by
  simp [reflectDiag, diagonal_apply]

/-- `Matrix.reflectDiag i₀` is an involution. -/
@[simp]
theorem reflectDiag_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    reflectDiag i₀ * reflectDiag i₀ = 1 := by
  rw [reflectDiag_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext j; split_ifs <;> norm_num

/-- `Matrix.reflectDiag i₀` has determinant `-1`. -/
@[simp]
theorem det_reflectDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    (reflectDiag i₀).det = -1 := by
  rw [reflectDiag_def, det_diagonal, Finset.prod_ite_eq' Finset.univ i₀]
  simp

/-- Every real square matrix with strictly negative determinant factors as
`reflectDiag i₀ * exp B₁ * exp B₂` for any chosen coordinate `i₀`. -/
theorem exists_eq_reflectDiag_mul_exp_mul_exp_of_det_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {M : Matrix ι ι ℝ} (hM : M.det < 0) :
    ∃ B₁ B₂ : Matrix ι ι ℝ, M = reflectDiag i₀ * NormedSpace.exp B₁ * NormedSpace.exp B₂ := by
  have hpos : 0 < (reflectDiag i₀ * M).det := by
    rw [det_mul, det_reflectDiag]
    linarith
  obtain ⟨B₁, B₂, hB⟩ := exists_eq_exp_mul_exp_of_det_pos hpos
  refine ⟨B₁, B₂, ?_⟩
  calc
    M = reflectDiag i₀ * (reflectDiag i₀ * M) := by
      rw [← Matrix.mul_assoc, reflectDiag_mul_self, Matrix.one_mul]
    _ = reflectDiag i₀ * (NormedSpace.exp B₁ * NormedSpace.exp B₂) := by rw [hB]
    _ = reflectDiag i₀ * NormedSpace.exp B₁ * NormedSpace.exp B₂ := (Matrix.mul_assoc _ _ _).symm

/-- Every real `n × n` matrix with strictly negative determinant factors as
`signDiagonal n 1 * exp B₁ * exp B₂`. -/
theorem exists_eq_signDiagonal_one_mul_exp_mul_exp_of_det_neg {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det < 0) :
    ∃ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ,
      M = signDiagonal n 1 * NormedSpace.exp B₁ * NormedSpace.exp B₂ := by
  have hn : 1 ≤ n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    simp at hM
    linarith
  have hpos : 0 < (signDiagonal n 1 * M).det := by
    rw [det_mul, det_signDiagonal, Nat.min_eq_left hn, pow_one]
    linarith
  obtain ⟨B₁, B₂, hB⟩ := exists_eq_exp_mul_exp_of_det_pos_fin hpos
  refine ⟨B₁, B₂, ?_⟩
  calc
    M = signDiagonal n 1 * (signDiagonal n 1 * M) := by
      rw [← Matrix.mul_assoc, signDiagonal_mul_self, Matrix.one_mul]
    _ = signDiagonal n 1 * (NormedSpace.exp B₁ * NormedSpace.exp B₂) := by rw [hB]
    _ = signDiagonal n 1 * NormedSpace.exp B₁ * NormedSpace.exp B₂ := (Matrix.mul_assoc _ _ _).symm

end ReflectionAndDetSign

/-! ### Determinant-Sign Components of `GL_n(ℝ)` -/

section Components

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_list_prod_exp_pos (L : List (Matrix ι ι ℝ)) :
    0 < (L.map NormedSpace.exp).prod.det := by
  induction L with
  | nil => simp
  | cons B L' ih =>
    rw [List.map_cons, List.prod_cons, det_mul]
    exact mul_pos (det_exp_pos B) ih

/-- The positive-determinant matrices coincide with products of two real matrix exponentials. -/
theorem posDet_eq_mul_range_exp :
    {M : Matrix ι ι ℝ | 0 < M.det} =
      {M : Matrix ι ι ℝ | ∃ B₁ B₂ : Matrix ι ι ℝ, M = NormedSpace.exp B₁ * NormedSpace.exp B₂} := by
  ext M
  refine ⟨exists_eq_exp_mul_exp_of_det_pos, ?_⟩
  rintro ⟨B₁, B₂, rfl⟩
  simp only [Set.mem_ofPred_eq, det_mul]
  exact mul_pos (det_exp_pos B₁) (det_exp_pos B₂)

/-- The positive-determinant matrices coincide with nonempty finite products of real matrix
exponentials. -/
theorem posDet_eq_list_prod_exp :
    {M : Matrix ι ι ℝ | 0 < M.det} =
      {M : Matrix ι ι ℝ |
        ∃ L : List (Matrix ι ι ℝ), L ≠ [] ∧ M = (L.map NormedSpace.exp).prod} := by
  ext M
  constructor
  · intro hM
    obtain ⟨B₁, B₂, rfl⟩ := exists_eq_exp_mul_exp_of_det_pos hM
    exact ⟨[B₁, B₂], by simp, by simp⟩
  · rintro ⟨L, _, rfl⟩
    exact det_list_prod_exp_pos L

/-- For any coordinate `i₀`, the negative-determinant matrices coincide with
`reflectDiag i₀ * exp B₁ * exp B₂`. -/
theorem negDet_eq_reflectDiag_mul_range_exp (i₀ : ι) :
    {M : Matrix ι ι ℝ | M.det < 0} =
      {M : Matrix ι ι ℝ |
        ∃ B₁ B₂ : Matrix ι ι ℝ, M = reflectDiag i₀ * NormedSpace.exp B₁ * NormedSpace.exp B₂} := by
  ext M
  refine ⟨exists_eq_reflectDiag_mul_exp_mul_exp_of_det_neg i₀, ?_⟩
  rintro ⟨B₁, B₂, rfl⟩
  simp only [Set.mem_ofPred_eq, det_mul, det_reflectDiag]
  have hpos := mul_pos (det_exp_pos B₁) (det_exp_pos B₂)
  linarith

/-- For any coordinate `i₀`, the negative-determinant matrices coincide with `reflectDiag i₀` times
a nonempty finite product of real matrix exponentials. -/
theorem negDet_eq_reflectDiag_mul_list_prod_exp (i₀ : ι) :
    {M : Matrix ι ι ℝ | M.det < 0} =
      {M : Matrix ι ι ℝ |
        ∃ L : List (Matrix ι ι ℝ), L ≠ [] ∧ M = reflectDiag i₀ * (L.map NormedSpace.exp).prod} := by
  ext M
  constructor
  · intro hM
    obtain ⟨B₁, B₂, rfl⟩ := exists_eq_reflectDiag_mul_exp_mul_exp_of_det_neg i₀ hM
    exact ⟨[B₁, B₂], by simp, by simp [Matrix.mul_assoc]⟩
  · rintro ⟨L, _, rfl⟩
    simp only [Set.mem_ofPred_eq, det_mul, det_reflectDiag]
    linarith [det_list_prod_exp_pos L]

private lemma continuous_exp_matrix :
    Continuous (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  open scoped Norms.Operator in
  exact NormedSpace.exp_continuous

/-- The positive-determinant subset `{M : Matrix ι ι ℝ | 0 < M.det}` is path-connected. -/
theorem isPathConnected_posDet : IsPathConnected {M : Matrix ι ι ℝ | 0 < M.det} := by
  refine ⟨1, by simp, fun M hM ↦ ?_⟩
  obtain ⟨B₁, B₂, rfl⟩ := exists_eq_exp_mul_exp_of_det_pos hM
  let f : unitInterval → Matrix ι ι ℝ :=
    fun t ↦ NormedSpace.exp ((t : ℝ) • B₁) * NormedSpace.exp ((t : ℝ) • B₂)
  have hf_cont : Continuous f :=
    (continuous_exp_matrix.comp (continuous_subtypeVal.smul continuous_const)).mul
      (continuous_exp_matrix.comp (continuous_subtypeVal.smul continuous_const))
  refine ⟨⟨⟨f, hf_cont⟩, by simp [f], by simp [f]⟩, fun t ↦ ?_⟩
  simp only [Path.coe_mk_mk, f, Set.mem_ofPred_eq, det_mul]
  exact mul_pos (det_exp_pos _) (det_exp_pos _)

/-- On any nonempty finite index type `ι`, the negative-determinant subset
`{M : Matrix ι ι ℝ | M.det < 0}` is path-connected. -/
theorem isPathConnected_negDet [Nonempty ι] : IsPathConnected {M : Matrix ι ι ℝ | M.det < 0} := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have himg : (fun M : Matrix ι ι ℝ ↦ reflectDiag i₀ * M) '' {M : Matrix ι ι ℝ | 0 < M.det} =
      {M : Matrix ι ι ℝ | M.det < 0} := by
    ext M
    constructor
    · rintro ⟨N, hN, rfl⟩
      simp only [Set.mem_ofPred_eq, det_mul, det_reflectDiag] at hN ⊢
      linarith
    · intro hM
      refine ⟨reflectDiag i₀ * M, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, det_mul, det_reflectDiag] at hM ⊢
        linarith
      · dsimp only
        rw [← Matrix.mul_assoc, reflectDiag_mul_self, Matrix.one_mul]
  rw [← himg]
  exact isPathConnected_posDet.image (continuous_const.mul continuous_id)

private lemma isUnit_eq_posDet_union_negDet :
    {M : Matrix ι ι ℝ | IsUnit M} =
      {M : Matrix ι ι ℝ | 0 < M.det} ∪ {M : Matrix ι ι ℝ | M.det < 0} := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_union, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ⟨fun h ↦ (ne_iff_lt_or_gt.mp h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩

/-- The connected component of `1` in the invertible real matrices `{M : Matrix ι ι ℝ | IsUnit M}`
is `{M : Matrix ι ι ℝ | 0 < M.det}`. -/
theorem connectedComponentIn_isUnit_one_eq_posDet :
    connectedComponentIn {M : Matrix ι ι ℝ | IsUnit M} 1 = {M : Matrix ι ι ℝ | 0 < M.det} := by
  apply Set.Subset.antisymm
  · have hopen_pos : IsOpen {M : Matrix ι ι ℝ | 0 < M.det} :=
      isOpen_lt continuous_const continuous_id.matrix_det
    have hopen_neg : IsOpen {M : Matrix ι ι ℝ | M.det < 0} :=
      isOpen_lt continuous_id.matrix_det continuous_const
    have hsub : connectedComponentIn {M : Matrix ι ι ℝ | IsUnit M} 1 ⊆
        {M : Matrix ι ι ℝ | 0 < M.det} ∪ {M : Matrix ι ι ℝ | M.det < 0} := by
      rw [← isUnit_eq_posDet_union_negDet]
      exact connectedComponentIn_subset _ _
    have hne : (connectedComponentIn {M : Matrix ι ι ℝ | IsUnit M} 1 ∩
        {M : Matrix ι ι ℝ | 0 < M.det}).Nonempty :=
      ⟨1, mem_connectedComponentIn isUnit_one, by simp⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen_pos hopen_neg
      (Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)) hsub hne
  · refine isPathConnected_posDet.isConnected.isPreconnected.subset_connectedComponentIn
      (by simp) fun M hM ↦ ?_
    rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact ne_of_gt hM

/-- For any coordinate `i₀`, the connected component of `reflectDiag i₀` in the invertible real
matrices `{M : Matrix ι ι ℝ | IsUnit M}` is `{M : Matrix ι ι ℝ | M.det < 0}`. -/
theorem connectedComponentIn_isUnit_reflectDiag_eq_negDet (i₀ : ι) :
    connectedComponentIn {M : Matrix ι ι ℝ | IsUnit M} (reflectDiag i₀) =
      {M : Matrix ι ι ℝ | M.det < 0} := by
  have : Nonempty ι := ⟨i₀⟩
  have href_unit : IsUnit (reflectDiag i₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_reflectDiag]
    exact isUnit_one.neg
  apply Set.Subset.antisymm
  · have hopen_pos : IsOpen {M : Matrix ι ι ℝ | 0 < M.det} :=
      isOpen_lt continuous_const continuous_id.matrix_det
    have hopen_neg : IsOpen {M : Matrix ι ι ℝ | M.det < 0} :=
      isOpen_lt continuous_id.matrix_det continuous_const
    have hsub : connectedComponentIn {M : Matrix ι ι ℝ | IsUnit M} (reflectDiag i₀) ⊆
        {M : Matrix ι ι ℝ | M.det < 0} ∪ {M : Matrix ι ι ℝ | 0 < M.det} := by
      rw [Set.union_comm, ← isUnit_eq_posDet_union_negDet]
      exact connectedComponentIn_subset _ _
    have hne : (connectedComponentIn {M : Matrix ι ι ℝ | IsUnit M} (reflectDiag i₀) ∩
        {M : Matrix ι ι ℝ | M.det < 0}).Nonempty :=
      ⟨reflectDiag i₀, mem_connectedComponentIn href_unit, by simp⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen_neg hopen_pos
      (Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Set.mem_ofPred_eq.mp h2) (Set.mem_ofPred_eq.mp h1)) hsub hne
  · refine isPathConnected_negDet.isConnected.isPreconnected.subset_connectedComponentIn
      (by simp) fun M hM ↦ ?_
    rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact ne_of_lt hM

end Components

/-! ### Unconditional Square Characterization and Doubled Block-Diagonal Logarithms -/

section SquaresAndDoubledBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every real matrix in the image of `NormedSpace.exp` is the square of a real matrix. -/
theorem exists_sq_of_mem_range_exp {M : Matrix ι ι ℝ}
    (hM : M ∈ Set.range (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ)) :
    ∃ N : Matrix ι ι ℝ, M = N ^ 2 := by
  obtain ⟨B, rfl⟩ := hM
  exact ⟨NormedSpace.exp ((1 / 2 : ℝ) • B), by rw [sq, ← Matrix.exp_eq_mul_exp_half]⟩

/-- A real square matrix lies in the image of `NormedSpace.exp` if and only if it is invertible
and is the square of a real matrix. -/
theorem mem_range_exp_iff_isUnit_and_exists_sq (M : Matrix ι ι ℝ) :
    M ∈ Set.range (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) ↔
      IsUnit M ∧ ∃ N : Matrix ι ι ℝ, M = N ^ 2 := by
  constructor
  · intro h
    refine ⟨?_, exists_sq_of_mem_range_exp h⟩
    obtain ⟨B, rfl⟩ := h
    exact Matrix.isUnit_exp B
  · rintro ⟨hM, hsq⟩
    exact (Matrix.mem_range_exp_iff_exists_sq_of_isUnit hM).mpr hsq

/-- Sharpness witness: on any nonempty finite index type, the singular square `0 = 0 ^ 2` does not
lie in the image of `NormedSpace.exp`. -/
theorem zero_notMem_range_exp [Nonempty ι] :
    (0 : Matrix ι ι ℝ) ∉ Set.range (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  rintro ⟨B, hB⟩
  exact not_isUnit_zero (hB ▸ Matrix.isUnit_exp B)

/-- If `NormedSpace.exp H = A.map (algebraMap ℝ ℂ)` for a real matrix `A`, then the realification
of `NormedSpace.exp ((1 / 2 : ℝ) • H)` squares to the doubled block-diagonal matrix
`Matrix.fromBlocks A 0 0 A`. -/
theorem realify_exp_half_sq_eq_fromBlocks {A : Matrix ι ι ℝ} {H : Matrix ι ι ℂ}
    (hH : NormedSpace.exp H = A.map (algebraMap ℝ ℂ)) :
    (NormedSpace.exp ((1 / 2 : ℝ) • H)).realify ^ 2 = Matrix.fromBlocks A 0 0 A := by
  rw [sq, ← Matrix.realify_mul, ← Matrix.exp_eq_mul_exp_half, hH, Matrix.realify_map_ofReal]

/-- For every invertible real square matrix `A`, the doubled block-diagonal matrix
`Matrix.fromBlocks A 0 0 A` lies in the image of the real matrix exponential. -/
theorem fromBlocks_diag_self_mem_range_exp_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    Matrix.fromBlocks A 0 0 A ∈
      Set.range (NormedSpace.exp : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  have hAc : IsUnit (A.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hA.map (algebraMap ℝ ℂ)
  obtain ⟨H, hH⟩ := Matrix.mem_range_exp_of_isUnit hAc
  have hblock_unit : IsUnit (Matrix.fromBlocks A 0 0 A) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    exact hdet.mul hdet
  exact (Matrix.mem_range_exp_iff_exists_sq_of_isUnit hblock_unit).mpr
    ⟨(NormedSpace.exp ((1 / 2 : ℝ) • H)).realify, (realify_exp_half_sq_eq_fromBlocks hH).symm⟩

/-- `Fin (n + n)` reindexed version of `Matrix.fromBlocks_diag_self_mem_range_exp_of_isUnit`:
for every invertible real `n × n` matrix `A`, the `2n × 2n` doubled block-diagonal matrix lies in
the image of the real matrix exponential. -/
theorem reindex_fromBlocks_diag_self_mem_range_exp_of_isUnit {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 A) ∈
      Set.range (NormedSpace.exp :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ → Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := by
  obtain ⟨B, hB⟩ := fromBlocks_diag_self_mem_range_exp_of_isUnit hA
  refine ⟨reindex finSumFinEquiv finSumFinEquiv B, ?_⟩
  rw [exp_reindex, hB]

end SquaresAndDoubledBlocks

end Matrix
