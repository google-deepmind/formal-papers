/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.RealSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Real Conformal Block-Schur Decomposition and Off-Diagonal Scaling

This module develops the real conformal block-Schur normal form for arbitrary square matrices
`M : Matrix (Fin n) (Fin n) ℝ` under `GL_n(ℝ)` conjugation, together with arbitrary
off-diagonal ε-compression preserving the diagonal `1 × 1` and `2 × 2` conformal blocks:

1. **Invariant 1D / 2D conformal pair (`Matrix.exists_real_eigenvector_or_conformal_pair`)**:
   every nonempty real square matrix either admits a real eigenvector or a linearly independent
   pair `(v, u)` spanning a `2`-dimensional invariant subspace on which `M` acts as the conformal
   block `Matrix.conformalBlock2 a b = Matrix.of ![![a, -b], ![b, a]]` with `0 < b`.
2. **Block descriptors and `Matrix.IsRealBlockSchur`**: recursive characterization of block upper
   triangular matrices with `1 × 1` real diagonal entries `[r]` and `2 × 2` conformal diagonal
   blocks `Matrix.conformalBlock2 a b` (`0 < b`), block index maps `Matrix.blockIndex`,
   `Matrix.BlockTriangular` compatibility, complex characteristic root multiset
   `Matrix.blockRoots`, and invariance under block-constant diagonal similarity.
3. **Existence and ε-compression (`Matrix.exists_isUnit_realBlockSchur`,
   `Matrix.IsRealBlockSchur.exists_offDiag_scale_lt`)**: every `M : Matrix (Fin n) (Fin n) ℝ`
   is `GL_n(ℝ)`-similar to a real conformal block-Schur matrix carrying all complex eigenvalues,
   and positive diagonal scaling preserves the diagonal blocks while compressing all strictly
   off-block entries (and Frobenius off-block norm) below any `ε > 0`.
4. **Sharpness and non-vacuity witnesses**: `conformalBlock2 1 1` and a sheared `2 × 2` matrix
   with eigenvalues `± i` that admits `GL₂(ℝ)` conformal reduction yet cannot be placed in real
   block-Schur form by any orthogonal matrix `Q ∈ orthogonalGroup (Fin 2) ℝ`.

## Main declarations

- `Matrix.exists_real_eigenvector_or_conformal_pair`,
  `Matrix.exists_invariant_submodule_finrank_one_or_two`.
- `Matrix.conformalBlock2`, `Matrix.conformalBlock2_def`, `Matrix.conformalBlock2_zero_zero`,
  `Matrix.conformalBlock2_zero_one`, `Matrix.conformalBlock2_one_zero`,
  `Matrix.conformalBlock2_one_one`, `Matrix.conformalBlock2_eq_smul_one_add_rotGen2`,
  `Matrix.conformalBlock2_add_transpose`, `Matrix.det_conformalBlock2`,
  `Matrix.trace_conformalBlock2`, `Matrix.charpoly_conformalBlock2`,
  `Matrix.charpoly_map_conformalBlock2`, `Matrix.roots_charpoly_map_conformalBlock2`.
- `Matrix.blockSumDim`, `Matrix.blockSumDim_nil`, `Matrix.blockSumDim_cons_inl`,
  `Matrix.blockSumDim_cons_inr`, `Matrix.blockRoots`, `Matrix.blockRoots_nil`,
  `Matrix.blockRoots_cons_inl`, `Matrix.blockRoots_cons_inr`, `Matrix.card_blockRoots`,
  `Matrix.blockIndex`, `Matrix.blockIndex_nil`, `Matrix.blockIndex_cons_inl_zero`,
  `Matrix.blockIndex_cons_inl_succ`, `Matrix.blockIndex_cons_inr_zero`,
  `Matrix.blockIndex_cons_inr_one`, `Matrix.blockIndex_cons_inr_succ_succ`,
  `Matrix.blockIndex_mono`.
- `Matrix.IsRealBlockSchur`, `Matrix.isRealBlockSchur_nil_zero`,
  `Matrix.isRealBlockSchur_nil_iff`, `Matrix.isRealBlockSchur_cons_inl`,
  `Matrix.isRealBlockSchur_cons_inr`, `Matrix.isRealBlockSchur_conformalBlock2`,
  `Matrix.isRealBlockSchur_cast`, `Matrix.IsRealBlockSchur.blockSumDim_eq`,
  `Matrix.IsRealBlockSchur.pos_im_of_inr_mem`, `Matrix.IsRealBlockSchur.blockTriangular`,
  `Matrix.IsRealBlockSchur.blockLowerPart_eq_zero`,
  `Matrix.IsRealBlockSchur.charpoly_map_roots`, `Matrix.IsRealBlockSchur.diagonal_conj`.
- `Matrix.exists_isUnit_realBlockSchur`, `Matrix.IsRealBlockSchur.exists_offDiag_scale_lt`,
  `Matrix.IsRealBlockSchur.exists_offDiag_scale_frobenius_lt`,
  `Matrix.exists_isUnit_realBlockSchur_offDiag_lt`,
  `Matrix.exists_isUnit_realBlockSchur_offDiag_frobenius_lt`.
- `Matrix.conformalBlock2_one_one_isRealBlockSchur`,
  `Matrix.exists_isUnit_realBlockSchur_shear_witness`,
  `Matrix.not_exists_orthogonalGroup_realBlockSchur_shear_witness`.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace Matrix

/-! ### Invariant 1D / 2D Conformal Subspaces and Complex-Conjugate Eigenpairs -/

section InvariantOneOrTwo

private lemma exists_complex_eigenvector_im_nonneg {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (z : ℂ) (w : Fin n → ℂ), 0 ≤ z.im ∧ w ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ w = z • w := by
  let Mc : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ)
  have hdeg : 0 < Mc.charpoly.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Mc.charpoly (ne_of_gt hdeg)
  have hdet : (Mc - z • 1).det = 0 := by
    have hev : Mc.charpoly.eval z = 0 := hz
    rw [eval_charpoly] at hev
    have hneg : scalar (Fin n) z - Mc = -(Mc - z • 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hev
    exact hev.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨w, hw_ne, hw_ker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hMw : Mc *ᵥ w = z • w :=
    sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hw_ker)
  by_cases him : 0 ≤ z.im
  · exact ⟨z, w, him, hw_ne, hMw⟩
  · refine ⟨star z, fun i ↦ star (w i), ?_, ?_, ?_⟩
    · simp only [Complex.star_def, Complex.conj_im]
      linarith
    · intro hzero
      apply hw_ne
      ext i
      exact star_eq_zero.mp (congrFun hzero i)
    · ext i
      have hconj := congrArg star (congrFun hMw i)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Mc, Matrix.map_apply,
        Complex.coe_algebraMap] at hconj ⊢
      simpa [star_sum, Complex.star_def] using hconj

private lemma conformal_pair_linearIndependent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {a b : ℝ} (hb : b ≠ 0) {v u : Fin n → ℝ} (hvu_ne : v ≠ 0 ∨ u ≠ 0)
    (hMv : M *ᵥ v = a • v + b • u) (hMu : M *ᵥ u = (-b) • v + a • u) :
    LinearIndependent ℝ ![v, u] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hM_hc : M *ᵥ (c 0 • v + c 1 • u) = 0 := by rw [hc, mulVec_zero]
  rw [mulVec_add, mulVec_smul, mulVec_smul, hMv, hMu] at hM_hc
  have hcomb : ((-c 1 * b) • v + (c 0 * b) • u) = 0 := by
    ext i
    have hi := congrFun hM_hc i
    have h0 := congrFun hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi h0 ⊢
    linear_combination hi - a * h0
  have hrot : (-c 1) • v + c 0 • u = 0 := by
    have hfactor : b • ((-c 1) • v + c 0 • u) = 0 := by
      ext i
      have hi := congrFun hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    exact (smul_eq_zero.mp hfactor).resolve_left hb
  have hv_zero : (c 0 ^ 2 + c 1 ^ 2) • v = 0 := by
    ext i
    have h1 := congrFun hc i
    have h2 := congrFun hrot i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linear_combination c 0 * h1 - c 1 * h2
  have hu_zero : (c 0 ^ 2 + c 1 ^ 2) • u = 0 := by
    ext i
    have h1 := congrFun hc i
    have h2 := congrFun hrot i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linear_combination c 1 * h1 + c 0 * h2
  have hsq_zero : c 0 ^ 2 + c 1 ^ 2 = 0 := by
    by_contra hne
    rcases hvu_ne with hv_ne | hu_ne
    · exact hv_ne ((smul_eq_zero.mp hv_zero).resolve_left hne)
    · exact hu_ne ((smul_eq_zero.mp hu_zero).resolve_left hne)
  have hc0 : c 0 = 0 := by nlinarith
  have hc1 : c 1 = 0 := by nlinarith
  intro i
  fin_cases i <;> assumption

/-- **Real eigenvector or 2D conformal invariant pair**: every nonempty real square matrix
`M : Matrix (Fin n) (Fin n) ℝ` (`0 < n`) admits either a real eigenvector `v ≠ 0` with
`M *ᵥ v = r • v`, or a linearly independent pair `![v, u]` and scalars `a, b : ℝ` with `0 < b`
such that `M *ᵥ v = a • v + b • u` and `M *ᵥ u = (-b) • v + a • u`. -/
theorem exists_real_eigenvector_or_conformal_pair {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∃ r : ℝ, ∃ v : Fin n → ℝ, v ≠ 0 ∧ M *ᵥ v = r • v) ∨
    (∃ a b : ℝ, 0 < b ∧ ∃ v u : Fin n → ℝ,
      LinearIndependent ℝ ![v, u] ∧ M *ᵥ v = a • v + b • u ∧ M *ᵥ u = (-b) • v + a • u) := by
  obtain ⟨z, w, hz_nonneg, hw_ne, hMw⟩ := exists_complex_eigenvector_im_nonneg hn M
  by_cases hz_im : z.im = 0
  · left
    let a : ℝ := z.re
    let v : Fin n → ℝ := fun i ↦ (w i).re
    let u : Fin n → ℝ := fun i ↦ (w i).im
    have hz_eq : z = (a : ℂ) := Complex.ext rfl (by simp [hz_im])
    have hMv : M *ᵥ v = a • v := by
      ext i
      have hi := congrArg Complex.re (congrFun hMw i)
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
        smul_eq_mul, hz_eq, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hi
      exact hi
    have hMu : M *ᵥ u = a • u := by
      ext i
      have hi := congrArg Complex.im (congrFun hMw i)
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
        smul_eq_mul, hz_eq, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at hi
      exact hi
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    by_cases hre : (w i₀).re ≠ 0
    · exact ⟨a, v, fun h ↦ hre (congrFun h i₀), hMv⟩
    · have him : (w i₀).im ≠ 0 := fun him0 ↦
        hi₀ (Complex.ext (not_ne_iff.mp hre) him0)
      exact ⟨a, u, fun h ↦ him (congrFun h i₀), hMu⟩
  · right
    have hb_pos : 0 < z.im := lt_of_le_of_ne hz_nonneg (Ne.symm hz_im)
    let v : Fin n → ℝ := fun i ↦ (w i).re
    let u : Fin n → ℝ := fun i ↦ -(w i).im
    have hMv : M *ᵥ v = z.re • v + z.im • u := by
      ext i
      have hi := congrArg Complex.re (congrFun hMw i)
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
        smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hi
      simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, u]
      linarith
    have hMu : M *ᵥ u = (-z.im) • v + z.re • u := by
      ext i
      have hi := congrArg Complex.im (congrFun hMw i)
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
        smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at hi
      simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, u,
        mul_neg, Finset.sum_neg_distrib]
      linarith
    have hvu_ne : v ≠ 0 ∨ u ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
      by_cases hre : (w i₀).re ≠ 0
      · exact Or.inl fun h ↦ hre (congrFun h i₀)
      · refine Or.inr fun h ↦ hi₀ (Complex.ext (not_ne_iff.mp hre) ?_)
        simpa [u] using congrFun h i₀
    exact ⟨z.re, z.im, hb_pos, v, u,
      conformal_pair_linearIndependent hb_pos.ne' hvu_ne hMv hMu, hMv, hMu⟩

/-- Every nonempty real square matrix `M : Matrix (Fin n) (Fin n) ℝ` (`0 < n`) admits an
`M`-invariant subspace `W` of dimension `1` or `2`. -/
theorem exists_invariant_submodule_finrank_one_or_two {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ W : Submodule ℝ (Fin n → ℝ),
      (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) ∧
      ∀ x ∈ W, M *ᵥ x ∈ W := by
  rcases exists_real_eigenvector_or_conformal_pair hn M with
    ⟨r, v, hv_ne, hMv⟩ | ⟨a, b, _, v, u, hvu, hMv, hMu⟩
  · refine ⟨Submodule.span ℝ {v}, Or.inl (finrank_span_singleton hv_ne), fun x hx ↦ ?_⟩
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [mulVec_smul, hMv, smul_comm]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)))
  · refine ⟨Submodule.span ℝ (Set.range ![v, u]), Or.inr ?_, fun x hx ↦ ?_⟩
    · rw [finrank_span_eq_card hvu, Fintype.card_fin]
    · rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, rfl⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mulVec_add,
        mulVec_smul, hMv, hMu]
      have hv_mem : v ∈ Submodule.span ℝ (Set.range ![v, u]) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hu_mem : u ∈ Submodule.span ℝ (Set.range ![v, u]) :=
        Submodule.subset_span ⟨1, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ hv_mem) (Submodule.smul_mem _ _ hu_mem)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ hv_mem) (Submodule.smul_mem _ _ hu_mem)))

end InvariantOneOrTwo

/-! ### `2 × 2` Conformal Blocks, Block Partitions, and `IsRealBlockSchur` -/

section ConformalBlockAndDescriptors

/-- The canonical `2 × 2` real conformal block
$\begin{pmatrix} a & -b \\ b & a \end{pmatrix} = a I_2 + \mathrm{rotGen2}(b)$. -/
def conformalBlock2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, -b], ![b, a]]

/-- Definitional expansion of `Matrix.conformalBlock2`. -/
theorem conformalBlock2_def (a b : ℝ) :
    conformalBlock2 a b = Matrix.of ![![a, -b], ![b, a]] := by rfl

@[simp, grind =] theorem conformalBlock2_zero_zero (a b : ℝ) : conformalBlock2 a b 0 0 = a := by
  simp [conformalBlock2]

@[simp, grind =] theorem conformalBlock2_zero_one (a b : ℝ) : conformalBlock2 a b 0 1 = -b := by
  simp [conformalBlock2]

@[simp, grind =] theorem conformalBlock2_one_zero (a b : ℝ) : conformalBlock2 a b 1 0 = b := by
  simp [conformalBlock2]

@[simp, grind =] theorem conformalBlock2_one_one (a b : ℝ) : conformalBlock2 a b 1 1 = a := by
  simp [conformalBlock2]

/-- Decomposition `conformalBlock2 a b = a • 1 + rotGen2 b`. -/
theorem conformalBlock2_eq_smul_one_add_rotGen2 (a b : ℝ) :
    conformalBlock2 a b = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + rotGen2 b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetric part of `conformalBlock2 a b`: `C + Cᵀ = (2 * a) • 1`. -/
theorem conformalBlock2_add_transpose (a b : ℝ) :
    conformalBlock2 a b + (conformalBlock2 a b)ᵀ = (2 * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Determinant of `Matrix.conformalBlock2 a b`. -/
@[simp, grind =]
theorem det_conformalBlock2 (a b : ℝ) : (conformalBlock2 a b).det = a ^ 2 + b ^ 2 := by
  rw [det_fin_two]
  simp only [conformalBlock2_zero_zero, conformalBlock2_one_one, conformalBlock2_zero_one,
    conformalBlock2_one_zero]
  ring

/-- Trace of `Matrix.conformalBlock2 a b`. -/
@[simp, grind =]
theorem trace_conformalBlock2 (a b : ℝ) : (conformalBlock2 a b).trace = 2 * a := by
  rw [trace, Fin.sum_univ_two]
  simp only [diag_apply, conformalBlock2_zero_zero, conformalBlock2_one_one]
  ring

/-- Real characteristic polynomial of `Matrix.conformalBlock2 a b`. -/
theorem charpoly_conformalBlock2 (a b : ℝ) :
    (conformalBlock2 a b).charpoly = (X - C a) ^ 2 + C (b ^ 2) := by
  rw [Matrix.charpoly, det_fin_two]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    conformalBlock2_zero_zero, conformalBlock2_zero_one, conformalBlock2_one_zero,
    conformalBlock2_one_one, map_neg, neg_neg, map_pow]
  ring

/-- Complex characteristic polynomial factorization of `Matrix.conformalBlock2 a b`. -/
theorem charpoly_map_conformalBlock2 (a b : ℝ) :
    (conformalBlock2 a b).charpoly.map (algebraMap ℝ ℂ) =
      (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) := by
  rw [charpoly_conformalBlock2]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
    Complex.coe_algebraMap]
  have hsq : C ((b : ℂ) * Complex.I) ^ 2 = -C ((b : ℂ) ^ 2) := by
    rw [← map_pow, mul_pow, Complex.I_sq, mul_neg_one, map_neg]
  calc ((X - C (a : ℂ)) ^ 2 + C ((b ^ 2 : ℝ) : ℂ) : ℂ[X])
      = (X - C (a : ℂ)) ^ 2 + C ((b : ℂ) ^ 2) := by simp
    _ = (X - C (a : ℂ)) ^ 2 - C ((b : ℂ) * Complex.I) ^ 2 := by rw [hsq, sub_neg_eq_add]
    _ = ((X - C (a : ℂ)) - C ((b : ℂ) * Complex.I)) *
          ((X - C (a : ℂ)) + C ((b : ℂ) * Complex.I)) := by ring
    _ = (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) *
          (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) := by
        simp only [map_add, map_sub]
        ring

/-- Complex characteristic roots of `Matrix.conformalBlock2 a b`. -/
@[simp]
theorem roots_charpoly_map_conformalBlock2 (a b : ℝ) :
    ((conformalBlock2 a b).charpoly.map (algebraMap ℝ ℂ)).roots =
      ((a : ℂ) + (b : ℂ) * Complex.I) ::ₘ ((a : ℂ) - (b : ℂ) * Complex.I) ::ₘ 0 := by
  rw [charpoly_map_conformalBlock2,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- Total matrix dimension spanned by a list of `1 × 1` real (`Sum.inl`) and `2 × 2` conformal
(`Sum.inr`) block descriptors. -/
def blockSumDim : List (ℝ ⊕ ℝ × ℝ) → ℕ
  | [] => 0
  | Sum.inl _ :: bs => blockSumDim bs + 1
  | Sum.inr _ :: bs => blockSumDim bs + 2

@[simp, grind =] theorem blockSumDim_nil : blockSumDim [] = 0 := by simp [blockSumDim]

@[simp, grind =]
theorem blockSumDim_cons_inl (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockSumDim (Sum.inl r :: bs) = blockSumDim bs + 1 := by simp [blockSumDim]

@[simp, grind =]
theorem blockSumDim_cons_inr (p : ℝ × ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockSumDim (Sum.inr p :: bs) = blockSumDim bs + 2 := by simp [blockSumDim]

/-- Complex characteristic root multiset encoded by a block descriptor list `bs`. -/
def blockRoots : List (ℝ ⊕ ℝ × ℝ) → Multiset ℂ
  | [] => 0
  | Sum.inl r :: bs => (r : ℂ) ::ₘ blockRoots bs
  | Sum.inr (a, b) :: bs =>
      ((a : ℂ) + (b : ℂ) * Complex.I) ::ₘ ((a : ℂ) - (b : ℂ) * Complex.I) ::ₘ blockRoots bs

@[simp, grind =] theorem blockRoots_nil : blockRoots [] = 0 := by simp [blockRoots]

@[simp, grind =]
theorem blockRoots_cons_inl (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockRoots (Sum.inl r :: bs) = (r : ℂ) ::ₘ blockRoots bs := by simp [blockRoots]

@[simp, grind =]
theorem blockRoots_cons_inr (a b : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockRoots (Sum.inr (a, b) :: bs) =
      ((a : ℂ) + (b : ℂ) * Complex.I) ::ₘ ((a : ℂ) - (b : ℂ) * Complex.I) ::ₘ blockRoots bs := by
  simp [blockRoots]

/-- The cardinality of `Matrix.blockRoots bs` equals `Matrix.blockSumDim bs`. -/
@[simp, grind =]
theorem card_blockRoots (bs : List (ℝ ⊕ ℝ × ℝ)) : (blockRoots bs).card = blockSumDim bs := by
  induction bs with
  | nil => simp
  | cons x bs ih =>
    rcases x with r | ⟨a, b⟩ <;> simp [ih]

/-- Block index `0, 1, ...` assigned to row/column coordinate `k : ℕ` by block list `bs`. -/
def blockIndex : List (ℝ ⊕ ℝ × ℝ) → ℕ → ℕ
  | [], _ => 0
  | Sum.inl _ :: _, 0 => 0
  | Sum.inl _ :: bs, k + 1 => blockIndex bs k + 1
  | Sum.inr _ :: _, 0 => 0
  | Sum.inr _ :: _, 1 => 0
  | Sum.inr _ :: bs, k + 2 => blockIndex bs k + 1

@[simp, grind =] theorem blockIndex_nil (k : ℕ) : blockIndex [] k = 0 := by simp [blockIndex]

@[simp, grind =]
theorem blockIndex_cons_inl_zero (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockIndex (Sum.inl r :: bs) 0 = 0 := by simp [blockIndex]

@[simp, grind =]
theorem blockIndex_cons_inl_succ (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) (k : ℕ) :
    blockIndex (Sum.inl r :: bs) (k + 1) = blockIndex bs k + 1 := by simp [blockIndex]

@[simp, grind =]
theorem blockIndex_cons_inr_zero (p : ℝ × ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockIndex (Sum.inr p :: bs) 0 = 0 := by simp [blockIndex]

@[simp, grind =]
theorem blockIndex_cons_inr_one (p : ℝ × ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockIndex (Sum.inr p :: bs) 1 = 0 := by simp [blockIndex]

@[simp, grind =]
theorem blockIndex_cons_inr_succ_succ (p : ℝ × ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) (k : ℕ) :
    blockIndex (Sum.inr p :: bs) (k + 2) = blockIndex bs k + 1 := by simp [blockIndex]

/-- `Matrix.blockIndex bs` is monotone in the coordinate index. -/
theorem blockIndex_mono (bs : List (ℝ ⊕ ℝ × ℝ)) {i j : ℕ} (hij : i ≤ j) :
    blockIndex bs i ≤ blockIndex bs j := by
  induction bs generalizing i j with
  | nil => simp
  | cons x bs ih =>
    rcases x with r | ⟨a, b⟩
    · cases i with
      | zero => simp
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => exact Nat.succ_le_succ (ih (by omega))
    · rcases i with _ | _ | i'
      · simp
      · cases j with
        | zero => omega
        | succ j' =>
          cases j' <;> simp
      · rcases j with _ | _ | j'
        · omega
        · omega
        · exact Nat.succ_le_succ (ih (by omega))

end ConformalBlockAndDescriptors

section IsRealBlockSchur

/-- A square real matrix `A : Matrix (Fin n) (Fin n) ℝ` is in **real conformal block-Schur form**
with block list `bs : List (ℝ ⊕ ℝ × ℝ)` if `A` is block upper triangular with `1 × 1` diagonal
entries `[r]` for `Sum.inl r` and `2 × 2` conformal blocks `Matrix.conformalBlock2 a b` (`0 < b`)
for `Sum.inr (a, b)`. -/
def IsRealBlockSchur : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → List (ℝ ⊕ ℝ × ℝ) → Prop
  | 0, _, [] => True
  | _ + 1, _, [] => False
  | 0, _, _ :: _ => False
  | n + 1, A, Sum.inl r :: bs =>
      A 0 0 = r ∧
      (∀ i : Fin n, A i.succ 0 = 0) ∧
      IsRealBlockSchur (A.submatrix Fin.succ Fin.succ) bs
  | 1, _, Sum.inr _ :: _ => False
  | n + 2, A, Sum.inr (a, b) :: bs =>
      0 < b ∧
      A 0 0 = a ∧ A 0 1 = -b ∧ A 1 0 = b ∧ A 1 1 = a ∧
      (∀ i : Fin n, A i.succ.succ 0 = 0 ∧ A i.succ.succ 1 = 0) ∧
      IsRealBlockSchur (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) bs

/-- The empty `0 × 0` matrix satisfies `IsRealBlockSchur []`. -/
@[simp]
theorem isRealBlockSchur_nil_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : A.IsRealBlockSchur [] := trivial

/-- A matrix satisfies `IsRealBlockSchur []` iff its dimension is `0`. -/
theorem isRealBlockSchur_nil_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsRealBlockSchur [] ↔ n = 0 := by
  cases n <;> simp [IsRealBlockSchur]

/-- Recursive characterization of `Matrix.IsRealBlockSchur` for a leading `1 × 1` block. -/
theorem isRealBlockSchur_cons_inl {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ)
    (bs : List (ℝ ⊕ ℝ × ℝ)) :
    A.IsRealBlockSchur (Sum.inl r :: bs) ↔
      A 0 0 = r ∧ (∀ i : Fin n, A i.succ 0 = 0) ∧
      (A.submatrix Fin.succ Fin.succ).IsRealBlockSchur bs :=
  Iff.rfl

/-- Recursive characterization of `Matrix.IsRealBlockSchur` for a leading `2 × 2` conformal
block. -/
theorem isRealBlockSchur_cons_inr {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (a b : ℝ)
    (bs : List (ℝ ⊕ ℝ × ℝ)) :
    A.IsRealBlockSchur (Sum.inr (a, b) :: bs) ↔
      0 < b ∧ A 0 0 = a ∧ A 0 1 = -b ∧ A 1 0 = b ∧ A 1 1 = a ∧
      (∀ i : Fin n, A i.succ.succ 0 = 0 ∧ A i.succ.succ 1 = 0) ∧
      (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).IsRealBlockSchur bs :=
  Iff.rfl

/-- Every `conformalBlock2 a b` with `0 < b` is in real conformal block-Schur form with
block list `[Sum.inr (a, b)]`. -/
theorem isRealBlockSchur_conformalBlock2 {a b : ℝ} (hb : 0 < b) :
    (conformalBlock2 a b).IsRealBlockSchur [Sum.inr (a, b)] := by
  rw [isRealBlockSchur_cons_inr]
  exact ⟨hb, rfl, rfl, rfl, rfl, fun i ↦ Fin.elim0 i, isRealBlockSchur_nil_zero _⟩

/-- `Matrix.IsRealBlockSchur` is invariant under dimension-equality reindexing via `Fin.cast`. -/
theorem isRealBlockSchur_cast :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)) {m n : ℕ} (h : m = n) (A : Matrix (Fin n) (Fin n) ℝ),
      (A.submatrix (Fin.cast h) (Fin.cast h)).IsRealBlockSchur bs ↔ A.IsRealBlockSchur bs
  | [], 0, 0, _, _ => by simp
  | [], _ + 1, 0, h, _ => by omega
  | [], 0, _ + 1, h, _ => by omega
  | [], _ + 1, _ + 1, _, _ => by simp [isRealBlockSchur_nil_iff]
  | Sum.inl _ :: _, 0, _, h, _ => by subst h; simp [IsRealBlockSchur]
  | Sum.inl _ :: _, _ + 1, 0, h, _ => by omega
  | Sum.inl r :: bs', m + 1, n + 1, h, A => by
    have h' : m = n := Nat.succ.inj h
    simp only [isRealBlockSchur_cons_inl, submatrix_apply]
    have h0 : Fin.cast h (0 : Fin (m + 1)) = (0 : Fin (n + 1)) := rfl
    have hsucc (i : Fin m) : Fin.cast h i.succ = (Fin.cast h' i).succ := Fin.ext rfl
    have hsub :
        ((A.submatrix (Fin.cast h) (Fin.cast h)).submatrix Fin.succ Fin.succ) =
          (A.submatrix Fin.succ Fin.succ).submatrix (Fin.cast h') (Fin.cast h') := by
      ext i j; simp
    simp only [h0, hsucc, hsub, isRealBlockSchur_cast bs' h']
    exact ⟨fun ⟨h00, hcol, hrec⟩ ↦ ⟨h00, fun i ↦ by simpa using hcol (Fin.cast h'.symm i), hrec⟩,
      fun ⟨h00, hcol, hrec⟩ ↦ ⟨h00, fun i ↦ hcol (Fin.cast h' i), hrec⟩⟩
  | Sum.inr _ :: _, 0, _, h, _ => by subst h; simp [IsRealBlockSchur]
  | Sum.inr _ :: _, 1, _, h, _ => by subst h; simp [IsRealBlockSchur]
  | Sum.inr _ :: _, _ + 2, 0, h, _ => by omega
  | Sum.inr _ :: _, _ + 2, 1, h, _ => by omega
  | Sum.inr (a, b) :: bs', m + 2, n + 2, h, A => by
    have h' : m = n := by omega
    simp only [isRealBlockSchur_cons_inr, submatrix_apply]
    have hsub :
        ((A.submatrix (Fin.cast h) (Fin.cast h)).submatrix
            (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) =
          (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).submatrix
            (Fin.cast h') (Fin.cast h') := by
      ext i j; simp
    have h0 : Fin.cast h (0 : Fin (m + 2)) = (0 : Fin (n + 2)) := rfl
    have h1 : Fin.cast h (1 : Fin (m + 2)) = (1 : Fin (n + 2)) := rfl
    have hss (i : Fin m) : Fin.cast h i.succ.succ = (Fin.cast h' i).succ.succ := Fin.ext rfl
    simp only [h0, h1, hss, hsub, isRealBlockSchur_cast bs' h']
    refine ⟨fun ⟨hb, h00, h01, h10, h11, hcol, hrec⟩ ↦
        ⟨hb, h00, h01, h10, h11, fun i ↦ ?_, hrec⟩,
      fun ⟨hb, h00, h01, h10, h11, hcol, hrec⟩ ↦
        ⟨hb, h00, h01, h10, h11, fun i ↦ ?_, hrec⟩⟩
    · simpa using hcol (Fin.cast h'.symm i)
    · simpa using hcol (Fin.cast h' i)

/-- If `A : Matrix (Fin n) (Fin n) ℝ` satisfies `IsRealBlockSchur A bs`, then
`blockSumDim bs = n`. -/
theorem IsRealBlockSchur.blockSumDim_eq :
    ∀ {bs : List (ℝ ⊕ ℝ × ℝ)} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      A.IsRealBlockSchur bs → blockSumDim bs = n
  | [], 0, _, _ => rfl
  | [], _ + 1, _, h => False.elim h
  | Sum.inl _ :: _, 0, _, h => False.elim h
  | Sum.inl _ :: bs', _ + 1, _, h => by
    rw [blockSumDim_cons_inl, h.2.2.blockSumDim_eq]
  | Sum.inr _ :: _, 0, _, h => False.elim h
  | Sum.inr _ :: _, 1, _, h => False.elim h
  | Sum.inr _ :: bs', _ + 2, _, h => by
    rw [blockSumDim_cons_inr, h.2.2.2.2.2.2.blockSumDim_eq]

/-- Every `2 × 2` conformal block entry `Sum.inr (a, b)` in a real block-Schur descriptor
satisfies `0 < b`. -/
theorem IsRealBlockSchur.pos_im_of_inr_mem :
    ∀ {bs : List (ℝ ⊕ ℝ × ℝ)} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ},
      A.IsRealBlockSchur bs → Sum.inr (a, b) ∈ bs → 0 < b
  | [], _, _, _, _, h, hmem => by simp at hmem
  | Sum.inl _ :: _, 0, _, _, _, h, _ => False.elim h
  | Sum.inl _ :: bs', _ + 1, A, a, b, h, hmem => by
    simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
    exact h.2.2.pos_im_of_inr_mem hmem
  | Sum.inr _ :: _, 0, _, _, _, h, _ => False.elim h
  | Sum.inr _ :: _, 1, _, _, _, h, _ => False.elim h
  | Sum.inr (a', b') :: bs', _ + 2, A, a, b, h, hmem => by
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq; exact h.1
    · exact h.2.2.2.2.2.2.pos_im_of_inr_mem hmem'

/-- A matrix in real conformal block-Schur form is `BlockTriangular` relative to
`fun i : Fin n ↦ blockIndex bs i.1`. -/
theorem IsRealBlockSchur.blockTriangular :
    ∀ {bs : List (ℝ ⊕ ℝ × ℝ)} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      A.IsRealBlockSchur bs → A.BlockTriangular (fun i : Fin n ↦ blockIndex bs i.val)
  | [], 0, _, _, i => Fin.elim0 i
  | [], _ + 1, _, h, _ => False.elim h
  | Sum.inl _ :: _, 0, _, h, _ => False.elim h
  | Sum.inl r :: bs', d + 1, A, h, i => by
    intro j hij
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => simp at hij
      | succ i' => exact h.2.1 i'
    | succ j' =>
      cases i using Fin.cases with
      | zero =>
        simp at hij
      | succ i' =>
        have hij' : blockIndex bs' j'.val < blockIndex bs' i'.val := by
          simpa using hij
        exact h.2.2.blockTriangular hij'
  | Sum.inr _ :: _, 0, _, h, _ => False.elim h
  | Sum.inr _ :: _, 1, _, h, _ => False.elim h
  | Sum.inr (a, b) :: bs', d + 2, A, h, i => by
    intro j hij
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => simp at hij
      | succ i1 =>
        cases i1 using Fin.cases with
        | zero => simp at hij
        | succ i2 => exact (h.2.2.2.2.2.1 i2).1
    | succ j1 =>
      cases j1 using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero => simp at hij
        | succ i1 =>
          cases i1 using Fin.cases with
          | zero => simp at hij
          | succ i2 => exact (h.2.2.2.2.2.1 i2).2
      | succ j2 =>
        cases i using Fin.cases with
        | zero => simp at hij
        | succ i1 =>
          cases i1 using Fin.cases with
          | zero => simp at hij
          | succ i2 =>
            have hij' : blockIndex bs' j2.val < blockIndex bs' i2.val := by
              simpa using hij
            exact h.2.2.2.2.2.2.blockTriangular hij'

/-- A matrix in real conformal block-Schur form has vanishing strictly block-lower part. -/
theorem IsRealBlockSchur.blockLowerPart_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur bs) :
    blockLowerPart (fun i : Fin n ↦ blockIndex bs i.val) A = 0 := by
  ext i j
  rw [blockLowerPart_apply, Matrix.zero_apply]
  split_ifs with hij
  · exact hA.blockTriangular hij
  · rfl

private lemma charpoly_cons_inl {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hcol : ∀ i : Fin d, A i.succ 0 = 0) :
    A.charpoly = (X - C (A 0 0)) * (A.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have htail : ∑ i : Fin d, (-1 : ℝ[X]) ^ (i.succ : ℕ) * A.charmatrix i.succ 0 *
      (A.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [charmatrix_apply_ne A i.succ 0 (Fin.succ_ne_zero i), hcol i, map_zero, neg_zero,
        mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, Fin.succAbove_zero]
  have hsub : A.charmatrix.submatrix Fin.succ Fin.succ =
      (A.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j; by_cases hij : i = j <;> simp [hij, Fin.succ_inj]
  rw [hsub, ← Matrix.charpoly]

private lemma charpoly_cons_inr {d : ℕ} (A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
    {a b : ℝ} (h00 : A 0 0 = a) (h01 : A 0 1 = -b) (h10 : A 1 0 = b) (h11 : A 1 1 = a)
    (hcol : ∀ i : Fin d, A i.succ.succ 0 = 0 ∧ A i.succ.succ 1 = 0) :
    A.charpoly =
      (conformalBlock2 a b).charpoly *
        (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly := by
  let e : Fin 2 ⊕ Fin d ≃ Fin (d + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 d))
  have he_inl0 : e (Sum.inl 0) = 0 := rfl
  have he_inl1 : e (Sum.inl 1) = 1 := rfl
  have he_inr (i : Fin d) : e (Sum.inr i) = i.succ.succ := Fin.ext (by simp [e])
  let B : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ := reindex e.symm e.symm A
  have hB_eq : B = fromBlocks (conformalBlock2 a b) B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
    have h11' : B.toBlocks₁₁ = conformalBlock2 a b := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, toBlocks₁₁, he_inl0, he_inl1, h00, h01, h10, h11]
    have h21' : B.toBlocks₂₁ = 0 := by
      ext i j
      fin_cases j <;>
        simp [B, toBlocks₂₁, he_inl0, he_inl1, he_inr, (hcol i).1, (hcol i).2]
    rw [← h11', ← h21', fromBlocks_toBlocks]
  have hB22 : B.toBlocks₂₂ = A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
    ext i j
    simp [B, toBlocks₂₂, he_inr]
  rw [← charpoly_reindex e.symm A]
  change B.charpoly = _
  conv_lhs => rw [hB_eq]
  rw [charpoly_fromBlocks_zero₂₁, hB22]

/-- Complex characteristic root multiset of a matrix in real conformal block-Schur form. -/
theorem IsRealBlockSchur.charpoly_map_roots :
    ∀ {bs : List (ℝ ⊕ ℝ × ℝ)} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      A.IsRealBlockSchur bs → (A.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots bs
  | [], 0, A, _ => by
    have hchar : A.charpoly = 1 := by
      rw [Matrix.charpoly, det_isEmpty]
    simp
  | [], _ + 1, _, h => False.elim h
  | Sum.inl _ :: _, 0, _, h => False.elim h
  | Sum.inl r :: bs', d + 1, A, h => by
    have hchar : A.charpoly = (X - C r) * (A.submatrix Fin.succ Fin.succ).charpoly := by
      rw [← h.1]
      exact charpoly_cons_inl A h.2.1
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (r : ℂ)) * ((A.submatrix Fin.succ Fin.succ).charpoly.map (algebraMap ℝ ℂ)) := by
      rw [hchar, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap]
    have hmon : ((A.submatrix Fin.succ Fin.succ).charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (charpoly_monic _).map _
    rw [hmap, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hmon.ne_zero), roots_X_sub_C,
      h.2.2.charpoly_map_roots, blockRoots_cons_inl]
    rfl
  | Sum.inr _ :: _, 0, _, h => False.elim h
  | Sum.inr _ :: _, 1, _, h => False.elim h
  | Sum.inr (a, b) :: bs', d + 2, A, h => by
    have hchar : A.charpoly =
        (conformalBlock2 a b).charpoly *
          (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly :=
      charpoly_cons_inr A h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
        ((conformalBlock2 a b).charpoly.map (algebraMap ℝ ℂ)) *
          ((A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly.map
            (algebraMap ℝ ℂ)) := by
      rw [hchar, Polynomial.map_mul]
    have hmon1 : ((conformalBlock2 a b).charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (charpoly_monic _).map _
    have hmon2 : ((A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).charpoly.map
        (algebraMap ℝ ℂ)).Monic :=
      (charpoly_monic _).map _
    rw [hmap, roots_mul (mul_ne_zero hmon1.ne_zero hmon2.ne_zero),
      roots_charpoly_map_conformalBlock2, h.2.2.2.2.2.2.charpoly_map_roots, blockRoots_cons_inr]
    change (((a : ℂ) + (b : ℂ) * Complex.I) ::ₘ ((a : ℂ) - (b : ℂ) * Complex.I) ::ₘ 0) +
        blockRoots bs' = _
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]

private lemma diagonal_inv_mul_diagonal_mul {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (diagonal d) ∧
      (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) ∧
      ((diagonal d)⁻¹ * A * diagonal d) =
        Matrix.of (fun i j ↦ (d i)⁻¹ * A i j * d j) := by
  have hmul1 : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hd i)
  have hunit : IsUnit (diagonal d) := IsUnit.of_mul_eq_one _ hmul1
  have hinv : (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) := Matrix.inv_eq_right_inv hmul1
  refine ⟨hunit, hinv, ?_⟩
  rw [hinv]
  ext i j
  simp [diagonal_mul, mul_diagonal]

/-- Conjugating a real conformal block-Schur matrix by a nonzero diagonal matrix that is
constant on each diagonal block preserves `Matrix.IsRealBlockSchur` and preserves its
block-diagonal part. -/
theorem IsRealBlockSchur.diagonal_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur bs)
    {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    (hconst : ∀ i j : Fin n, blockIndex bs i.val = blockIndex bs j.val → d i = d j) :
    ((diagonal d)⁻¹ * A * diagonal d).IsRealBlockSchur bs ∧
      blockDiagonalPart ((diagonal d)⁻¹ * A * diagonal d) (fun i : Fin n ↦ blockIndex bs i.val) =
        blockDiagonalPart A (fun i : Fin n ↦ blockIndex bs i.val) := by
  have hdiag_aux : ∀ (bs' : List (ℝ ⊕ ℝ × ℝ)) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
      (f : Fin m → ℝ),
      B.IsRealBlockSchur bs' → (∀ i, f i ≠ 0) →
      (∀ i j : Fin m, blockIndex bs' i.val = blockIndex bs' j.val → f i = f j) →
      ((diagonal f)⁻¹ * B * diagonal f).IsRealBlockSchur bs' := by
    intro bs'
    induction bs' with
    | nil =>
      intro m B f hB _ _
      rcases m with _ | m
      · exact isRealBlockSchur_nil_zero _
      · exact False.elim hB
    | cons x bs' ih =>
      intro m B f hB hf hfc
      rcases x with r | ⟨a, b⟩
      · rcases m with _ | m
        · exact False.elim hB
        · obtain ⟨_, _, hent⟩ := diagonal_inv_mul_diagonal_mul f hf B
          rw [isRealBlockSchur_cons_inl]
          have hsub : ((diagonal f)⁻¹ * B * diagonal f).submatrix Fin.succ Fin.succ =
              (diagonal (f ∘ Fin.succ))⁻¹ * (B.submatrix Fin.succ Fin.succ) *
                diagonal (f ∘ Fin.succ) := by
            have hinv' := (diagonal_inv_mul_diagonal_mul (f ∘ Fin.succ)
              (fun i ↦ hf i.succ) (B.submatrix Fin.succ Fin.succ)).2.2
            rw [hent, hinv']
            ext i j; rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [hent]; simp only [Matrix.of_apply, hB.1]
            calc (f 0)⁻¹ * r * f 0 = (f 0)⁻¹ * f 0 * r := by ring
              _ = r := by rw [inv_mul_cancel₀ (hf 0), one_mul]
          · intro i; rw [hent]; simp [hB.2.1 i]
          · rw [hsub]
            exact ih (B.submatrix Fin.succ Fin.succ) (f ∘ Fin.succ) hB.2.2
              (fun i ↦ hf i.succ) fun i j hij ↦
                hfc i.succ j.succ (by simpa [blockIndex_cons_inl_succ] using hij)
      · rcases m with _ | _ | m
        · exact False.elim hB
        · exact False.elim hB
        · obtain ⟨_, _, hent⟩ := diagonal_inv_mul_diagonal_mul f hf B
          have hf01 : f 0 = f 1 := hfc 0 1 rfl
          rw [isRealBlockSchur_cons_inr]
          have hsub : ((diagonal f)⁻¹ * B * diagonal f).submatrix
                (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
              (diagonal (f ∘ Fin.succ ∘ Fin.succ))⁻¹ *
                (B.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) *
                diagonal (f ∘ Fin.succ ∘ Fin.succ) := by
            have hinv' := (diagonal_inv_mul_diagonal_mul (f ∘ Fin.succ ∘ Fin.succ)
              (fun i ↦ hf i.succ.succ)
              (B.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ))).2.2
            rw [hent, hinv']
            ext i j; rfl
          refine ⟨hB.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hent]; simp only [Matrix.of_apply, hB.2.1]
            calc (f 0)⁻¹ * a * f 0 = (f 0)⁻¹ * f 0 * a := by ring
              _ = a := by rw [inv_mul_cancel₀ (hf 0), one_mul]
          · rw [hent]; simp only [Matrix.of_apply, hB.2.2.1, ← hf01]
            calc (f 0)⁻¹ * (-b) * f 0 = (f 0)⁻¹ * f 0 * (-b) := by ring
              _ = -b := by rw [inv_mul_cancel₀ (hf 0), one_mul]
          · rw [hent]; simp only [Matrix.of_apply, hB.2.2.2.1, ← hf01]
            calc (f 0)⁻¹ * b * f 0 = (f 0)⁻¹ * f 0 * b := by ring
              _ = b := by rw [inv_mul_cancel₀ (hf 0), one_mul]
          · rw [hent]; simp only [Matrix.of_apply, hB.2.2.2.2.1]
            calc (f 1)⁻¹ * a * f 1 = (f 1)⁻¹ * f 1 * a := by ring
              _ = a := by rw [inv_mul_cancel₀ (hf 1), one_mul]
          · intro i
            rw [hent]
            simp [(hB.2.2.2.2.2.1 i).1, (hB.2.2.2.2.2.1 i).2]
          · rw [hsub]
            exact ih (B.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ))
              (f ∘ Fin.succ ∘ Fin.succ) hB.2.2.2.2.2.2 (fun i ↦ hf i.succ.succ)
              fun i j hij ↦
                hfc i.succ.succ j.succ.succ (by simpa [blockIndex_cons_inr_succ_succ] using hij)
  refine ⟨hdiag_aux bs A d hA hd hconst, ?_⟩
  obtain ⟨_, _, hent⟩ := diagonal_inv_mul_diagonal_mul d hd A
  ext i j
  simp only [blockDiagonalPart_apply]
  split_ifs with hij
  · rw [hent, Matrix.of_apply, ← hconst i j hij]
    calc (d i)⁻¹ * A i j * d i = (d i)⁻¹ * d i * A i j := by ring
      _ = A i j := by rw [inv_mul_cancel₀ (hd i), one_mul]
  · rfl

end IsRealBlockSchur

/-! ### Existence of Real Conformal Block-Schur Form -/

section Existence

private lemma basis_extend_fin {k d : ℕ} {w : Fin k → (Fin (d + k) → ℝ)}
    (hw : LinearIndependent ℝ w) :
    ∃ b : Module.Basis (Fin (d + k)) ℝ (Fin (d + k) → ℝ),
      ∀ i : Fin k, b ⟨i.val, by omega⟩ = w i := by
  let bExt := Module.Basis.sumExtend hw
  let _ : Fintype (Fin k ⊕ Module.Basis.sumExtendIndex hw) :=
    FiniteDimensional.fintypeBasisIndex bExt
  have hfin_rest : Finite (Module.Basis.sumExtendIndex hw) :=
    Finite.of_injective
      (Sum.inr : Module.Basis.sumExtendIndex hw → Fin k ⊕ Module.Basis.sumExtendIndex hw)
      Sum.inr_injective
  have hcard_total :
      Nat.card (Fin k ⊕ Module.Basis.sumExtendIndex hw) = d + k := by
    rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis bExt,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
  have hcard_rest : Nat.card (Module.Basis.sumExtendIndex hw) = d := by
    rw [Nat.card_sum, Nat.card_fin] at hcard_total
    omega
  let eRest : Module.Basis.sumExtendIndex hw ≃ Fin d := Finite.equivFinOfCardEq hcard_rest
  let e : Fin k ⊕ Module.Basis.sumExtendIndex hw ≃ Fin (d + k) :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) eRest).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm k d)))
  refine ⟨bExt.reindex e, fun i ↦ ?_⟩
  have he : e (Sum.inl i) = ⟨i.val, by omega⟩ := by
    ext
    simp [e, finSumFinEquiv_apply_left]
  rw [← he, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.sumExtend_apply_inl]

private def liftBlockMatrix {k d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + k)) (Fin (d + k)) ℝ :=
  let e : Fin k ⊕ Fin d ≃ Fin (d + k) := finSumFinEquiv.trans (finCongr (Nat.add_comm k d))
  reindex e e (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 P)

private lemma liftBlockMatrix_conj {k d : ℕ} (B : Matrix (Fin (d + k)) (Fin (d + k)) ℝ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : IsUnit P)
    (hB_zero : ∀ (i : Fin d) (j : Fin k), B ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) :
    IsUnit (liftBlockMatrix (k := k) P) ∧
      (∀ (i j : Fin k),
        ((liftBlockMatrix (k := k) P)⁻¹ * B * liftBlockMatrix (k := k) P)
          ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
          B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) ∧
      (∀ (i : Fin d) (j : Fin k),
        ((liftBlockMatrix (k := k) P)⁻¹ * B * liftBlockMatrix (k := k) P)
          ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) ∧
      (((liftBlockMatrix (k := k) P)⁻¹ * B * liftBlockMatrix (k := k) P).submatrix
          (fun i : Fin d ↦ (⟨k + i.val, by omega⟩ : Fin (d + k)))
          (fun j : Fin d ↦ (⟨k + j.val, by omega⟩ : Fin (d + k))) =
        P⁻¹ * (B.submatrix
          (fun i : Fin d ↦ (⟨k + i.val, by omega⟩ : Fin (d + k)))
          (fun j : Fin d ↦ (⟨k + j.val, by omega⟩ : Fin (d + k)))) * P) := by
  let e : Fin k ⊕ Fin d ≃ Fin (d + k) := finSumFinEquiv.trans (finCongr (Nat.add_comm k d))
  have he_inl (i : Fin k) : e (Sum.inl i) = ⟨i.val, by omega⟩ := by
    ext; simp [e, finSumFinEquiv_apply_left]
  have he_inr (i : Fin d) : e (Sum.inr i) = ⟨k + i.val, by omega⟩ := by
    ext; simp [e, finSumFinEquiv_apply_right, Nat.add_comm]
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  let L : Matrix (Fin (d + k)) (Fin (d + k)) ℝ := liftBlockMatrix (k := k) P
  let Linv : Matrix (Fin (d + k)) (Fin (d + k)) ℝ := liftBlockMatrix (k := k) P⁻¹
  have hL_mul : L * Linv = 1 := by
    change (reindexRingEquiv ℝ e) (fromBlocks 1 0 0 P) *
      (reindexRingEquiv ℝ e) (fromBlocks 1 0 0 P⁻¹) = 1
    rw [← map_mul, fromBlocks_multiply]
    simp [hPPinv, fromBlocks_one]
  have hL_unit : IsUnit L := IsUnit.of_mul_eq_one Linv hL_mul
  have hL_inv : L⁻¹ = Linv := inv_eq_right_inv hL_mul
  let Bsub : Matrix (Fin k ⊕ Fin d) (Fin k ⊕ Fin d) ℝ := B.submatrix e e
  have hBsub : Bsub = fromBlocks Bsub.toBlocks₁₁ Bsub.toBlocks₁₂ 0 Bsub.toBlocks₂₂ := by
    have h21 : Bsub.toBlocks₂₁ = 0 := by
      ext i j
      simp [Bsub, toBlocks₂₁, he_inl, he_inr, hB_zero i j]
    rw [← h21, fromBlocks_toBlocks]
  have hB22 : Bsub.toBlocks₂₂ = B.submatrix
      (fun i : Fin d ↦ (⟨k + i.val, by omega⟩ : Fin (d + k)))
      (fun j : Fin d ↦ (⟨k + j.val, by omega⟩ : Fin (d + k))) := by
    ext i j
    simp [Bsub, toBlocks₂₂, he_inr]
  have hconj : (L⁻¹ * B * L).submatrix e e =
      fromBlocks Bsub.toBlocks₁₁ (Bsub.toBlocks₁₂ * P) 0 (P⁻¹ * Bsub.toBlocks₂₂ * P) := by
    have hre : (L⁻¹ * B * L).submatrix e e =
        L⁻¹.submatrix e e * Bsub * L.submatrix e e := by
      change (reindexRingEquiv ℝ e.symm) (L⁻¹ * B * L) = _
      rw [map_mul, map_mul]
      rfl
    have hLsub : L.submatrix e e = fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 P := by
      ext i j
      change (reindex e e (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 P)) (e i) (e j) = _
      simp [Equiv.symm_apply_apply]
    have hLinv_sub : L⁻¹.submatrix e e = fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 P⁻¹ := by
      rw [hL_inv]
      ext i j
      change (reindex e e (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 P⁻¹)) (e i) (e j) = _
      simp [Equiv.symm_apply_apply]
    rw [hre, hLinv_sub, hLsub, hBsub, fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  refine ⟨hL_unit, ?_, ?_, ?_⟩
  · intro i j
    have h := congrFun (congrFun hconj (Sum.inl i)) (Sum.inl j)
    simpa [L, Bsub, toBlocks₁₁, he_inl] using h
  · intro i j
    have h := congrFun (congrFun hconj (Sum.inr i)) (Sum.inl j)
    simpa [L, he_inl, he_inr] using h
  · ext i j
    have h := congrFun (congrFun hconj (Sum.inr i)) (Sum.inr j)
    rw [hB22] at h
    simpa [L, he_inr] using h

private lemma basis_change_conj_toMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℝ) :
    let P := (Pi.basisFun ℝ (Fin n)).toMatrix b
    IsUnit P ∧
      ∀ i j : Fin n, (P⁻¹ * M * P) i j = b.repr (M *ᵥ b j) i := by
  let e0 := Pi.basisFun ℝ (Fin n)
  let P := e0.toMatrix b
  let Q := b.toMatrix e0
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip e0 b
  have hP_unit : IsUnit P := IsUnit.of_mul_eq_one Q hPQ
  have hP_inv : P⁻¹ = Q := inv_eq_right_inv hPQ
  refine ⟨hP_unit, fun i j ↦ ?_⟩
  have hM : M = LinearMap.toMatrix e0 e0 M.mulVecLin := by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
  have hconj : P⁻¹ * M * P = LinearMap.toMatrix b b M.mulVecLin := by
    rw [hP_inv]
    conv_lhs => rw [hM]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b e0 b e0 M.mulVecLin
  rw [hconj, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]

private lemma conj_comp_liftBlockMatrix {k d : ℕ}
    (M P1 : Matrix (Fin (d + k)) (Fin (d + k)) ℝ) (hP1 : IsUnit P1)
    {P2 : Matrix (Fin d) (Fin d) ℝ} (hP2 : IsUnit P2)
    (hB_zero : ∀ (i : Fin d) (j : Fin k),
      (P1⁻¹ * M * P1) ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) :
    IsUnit (P1 * liftBlockMatrix (k := k) P2) ∧
      (∀ i j : Fin k,
        ((P1 * liftBlockMatrix (k := k) P2)⁻¹ * M * (P1 * liftBlockMatrix (k := k) P2))
          ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        (P1⁻¹ * M * P1) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) ∧
      (∀ (i : Fin d) (j : Fin k),
        ((P1 * liftBlockMatrix (k := k) P2)⁻¹ * M * (P1 * liftBlockMatrix (k := k) P2))
          ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) ∧
      (((P1 * liftBlockMatrix (k := k) P2)⁻¹ * M * (P1 * liftBlockMatrix (k := k) P2)).submatrix
          (fun i : Fin d ↦ (⟨k + i.val, by omega⟩ : Fin (d + k)))
          (fun j : Fin d ↦ (⟨k + j.val, by omega⟩ : Fin (d + k))) =
        P2⁻¹ * ((P1⁻¹ * M * P1).submatrix
          (fun i : Fin d ↦ (⟨k + i.val, by omega⟩ : Fin (d + k)))
          (fun j : Fin d ↦ (⟨k + j.val, by omega⟩ : Fin (d + k)))) * P2) := by
  obtain ⟨hPext, h_top, h_left, h_trail⟩ :=
    liftBlockMatrix_conj (k := k) (P1⁻¹ * M * P1) hP2 hB_zero
  have hP : IsUnit (P1 * liftBlockMatrix (k := k) P2) := hP1.mul hPext
  have hP_inv : (P1 * liftBlockMatrix (k := k) P2)⁻¹ =
      (liftBlockMatrix (k := k) P2)⁻¹ * P1⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have h1 : IsUnit P1.det := (Matrix.isUnit_iff_isUnit_det P1).mp hP1
    have h2 : IsUnit (liftBlockMatrix (k := k) P2).det :=
      (Matrix.isUnit_iff_isUnit_det (liftBlockMatrix (k := k) P2)).mp hPext
    calc (P1 * liftBlockMatrix (k := k) P2) * ((liftBlockMatrix (k := k) P2)⁻¹ * P1⁻¹)
        = P1 * (liftBlockMatrix (k := k) P2 * (liftBlockMatrix (k := k) P2)⁻¹) * P1⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = P1 * 1 * P1⁻¹ := by rw [mul_nonsing_inv _ h2]
      _ = 1 := by rw [Matrix.mul_one, mul_nonsing_inv _ h1]
  have hA_eq : (P1 * liftBlockMatrix (k := k) P2)⁻¹ * M * (P1 * liftBlockMatrix (k := k) P2) =
      (liftBlockMatrix (k := k) P2)⁻¹ * (P1⁻¹ * M * P1) * liftBlockMatrix (k := k) P2 := by
    simp only [hP_inv, Matrix.mul_assoc]
  rw [hA_eq]
  exact ⟨hP, h_top, h_left, h_trail⟩

/-- **Real Conformal Block-Schur Theorem**: every real square matrix `M : Matrix (Fin n) (Fin n) ℝ`
is similar via an invertible real matrix `P` (`IsUnit P`) to a matrix `A = P⁻¹ * M * P` in
real conformal block-Schur form with block list `bs : List (ℝ ⊕ ℝ × ℝ)` satisfying
`blockSumDim bs = n` and `(M.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots bs`. -/
theorem exists_isUnit_realBlockSchur :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
      ∃ (bs : List (ℝ ⊕ ℝ × ℝ)) (P : Matrix (Fin n) (Fin n) ℝ),
        IsUnit P ∧
        blockSumDim bs = n ∧
        (P⁻¹ * M * P).IsRealBlockSchur bs ∧
        (M.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots bs := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M
    rcases n with _ | d
    · refine ⟨[], 1, isUnit_one, rfl, isRealBlockSchur_nil_zero _, ?_⟩
      simp
    · rcases exists_real_eigenvector_or_conformal_pair (Nat.succ_pos d) M with
        ⟨r, v, hv_ne, hv_eig⟩ | ⟨a, b_im, hb_pos, v, u, hvu_indep, hMv, hMu⟩
      · have hw_indep : LinearIndependent ℝ (fun _ : Fin 1 ↦ v) :=
          linearIndependent_unique_iff.mpr hv_ne
        obtain ⟨b, hb0⟩ := basis_extend_fin hw_indep
        have hb_zero : b 0 = v := hb0 0
        let P1 := (Pi.basisFun ℝ (Fin (d + 1))).toMatrix b
        obtain ⟨hP1, hB_entry⟩ := basis_change_conj_toMatrix b M
        have hB00 : (P1⁻¹ * M * P1) 0 0 = r := by
          rw [hB_entry, hb_zero, hv_eig, map_smul, ← hb_zero, b.repr_self]
          simp
        have hB_col0 : ∀ i : Fin d, (P1⁻¹ * M * P1) i.succ 0 = 0 := fun i ↦ by
          rw [hB_entry, hb_zero, hv_eig, map_smul, ← hb_zero, b.repr_self]
          simp [Fin.succ_ne_zero i]
        let M1 := (P1⁻¹ * M * P1).submatrix Fin.succ Fin.succ
        obtain ⟨bs', P2, hP2, hdim', hschur', _⟩ := ih d (Nat.lt_succ_self d) M1
        have hfun : (Fin.succ : Fin d → Fin (d + 1)) =
            fun i : Fin d ↦ (⟨1 + i.val, by omega⟩ : Fin (d + 1)) :=
          funext fun i ↦ Fin.ext (by simp [Nat.add_comm])
        have hB_zero_block : ∀ (i : Fin d) (j : Fin 1),
            (P1⁻¹ * M * P1) ⟨1 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := fun i j ↦ by
          obtain rfl : j = 0 := Subsingleton.elim j 0
          have heq : (⟨1 + i.val, by omega⟩ : Fin (d + 1)) = i.succ := (congrFun hfun i).symm
          rw [heq]
          exact hB_col0 i
        obtain ⟨hP, h_top, h_left, h_trail⟩ :=
          conj_comp_liftBlockMatrix (k := 1) M P1 hP1 hP2 hB_zero_block
        let P := P1 * liftBlockMatrix (k := 1) P2
        have hA_schur : (P⁻¹ * M * P).IsRealBlockSchur (Sum.inl r :: bs') := by
          rw [isRealBlockSchur_cons_inl]
          refine ⟨?_, ?_, ?_⟩
          · rw [← hB00]; exact h_top 0 0
          · intro i; simpa [hfun] using h_left i 0
          · have hsub : (P⁻¹ * M * P).submatrix Fin.succ Fin.succ = P2⁻¹ * M1 * P2 := by
              change (P⁻¹ * M * P).submatrix Fin.succ Fin.succ =
                P2⁻¹ * (P1⁻¹ * M * P1).submatrix Fin.succ Fin.succ * P2
              rw [hfun]; exact h_trail
            rw [hsub]; exact hschur'
        have hchar : (M.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots (Sum.inl r :: bs') := by
          rw [← Matrix.charpoly_units_conj' hP.unit M]
          exact hA_schur.charpoly_map_roots
        exact ⟨Sum.inl r :: bs', P, hP, by simp [hdim'], hA_schur, hchar⟩
      · have hle : 2 ≤ d + 1 := by
          have h := hvu_indep.fintype_card_le_finrank
          rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
          exact h
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨b, hb_init⟩ := basis_extend_fin hvu_indep
        have hb0 : b 0 = v := hb_init 0
        have hb1 : b 1 = u := hb_init 1
        let P1 := (Pi.basisFun ℝ (Fin (d' + 2))).toMatrix b
        obtain ⟨hP1, hB_entry⟩ := basis_change_conj_toMatrix b M
        have hB00 : (P1⁻¹ * M * P1) 0 0 = a := by
          rw [hB_entry, hb0, hMv, map_add, map_smul, map_smul, ← hb0, ← hb1,
            b.repr_self, b.repr_self]
          simp
        have hB10 : (P1⁻¹ * M * P1) 1 0 = b_im := by
          rw [hB_entry, hb0, hMv, map_add, map_smul, map_smul, ← hb0, ← hb1,
            b.repr_self, b.repr_self]
          simp
        have hB01 : (P1⁻¹ * M * P1) 0 1 = -b_im := by
          rw [hB_entry, hb1, hMu, map_add, map_smul, map_smul, ← hb0, ← hb1,
            b.repr_self, b.repr_self]
          simp
        have hB11 : (P1⁻¹ * M * P1) 1 1 = a := by
          rw [hB_entry, hb1, hMu, map_add, map_smul, map_smul, ← hb0, ← hb1,
            b.repr_self, b.repr_self]
          simp
        have hne0 (i : Fin d') : (0 : Fin (d' + 2)) ≠ i.succ.succ := (Fin.succ_ne_zero _).symm
        have hne1 (i : Fin d') : (1 : Fin (d' + 2)) ≠ i.succ.succ :=
          (Fin.succ_inj.ne.mpr (Fin.succ_ne_zero i)).symm
        have hB_col0 : ∀ i : Fin d', (P1⁻¹ * M * P1) i.succ.succ 0 = 0 := fun i ↦ by
          rw [hB_entry, hb0, hMv, map_add, map_smul, map_smul, ← hb0, ← hb1,
            b.repr_self, b.repr_self]
          simp [hne1 i]
        have hB_col1 : ∀ i : Fin d', (P1⁻¹ * M * P1) i.succ.succ 1 = 0 := fun i ↦ by
          rw [hB_entry, hb1, hMu, map_add, map_smul, map_smul, ← hb0, ← hb1,
            b.repr_self, b.repr_self]
          simp [hne1 i]
        let M2 := (P1⁻¹ * M * P1).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
        obtain ⟨bs', P2, hP2, hdim', hschur', _⟩ := ih d' (by omega) M2
        have hfun : (Fin.succ ∘ Fin.succ : Fin d' → Fin (d' + 2)) =
            fun i : Fin d' ↦ (⟨2 + i.val, by omega⟩ : Fin (d' + 2)) :=
          funext fun i ↦ Fin.ext (by simp [Fin.val_succ]; omega)
        have hB_zero_block : ∀ (i : Fin d') (j : Fin 2),
            (P1⁻¹ * M * P1) ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := fun i j ↦ by
          have heq : (⟨2 + i.val, by omega⟩ : Fin (d' + 2)) = i.succ.succ :=
            congrFun hfun i |>.symm
          rw [heq]
          fin_cases j
          · exact hB_col0 i
          · exact hB_col1 i
        obtain ⟨hP, h_top, h_left, h_trail⟩ :=
          conj_comp_liftBlockMatrix (k := 2) M P1 hP1 hP2 hB_zero_block
        let P := P1 * liftBlockMatrix (k := 2) P2
        have hA_schur : (P⁻¹ * M * P).IsRealBlockSchur (Sum.inr (a, b_im) :: bs') := by
          rw [isRealBlockSchur_cons_inr]
          refine ⟨hb_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hB00]; exact h_top 0 0
          · rw [← hB01]; exact h_top 0 1
          · rw [← hB10]; exact h_top 1 0
          · rw [← hB11]; exact h_top 1 1
          · intro i
            have heq : i.succ.succ = ⟨2 + i.val, by omega⟩ := congrFun hfun i
            rw [heq]
            exact ⟨h_left i 0, h_left i 1⟩
          · have hsub : (P⁻¹ * M * P).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
                P2⁻¹ * M2 * P2 := by
              change (P⁻¹ * M * P).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
                P2⁻¹ * (P1⁻¹ * M * P1).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) * P2
              rw [hfun]; exact h_trail
            rw [hsub]; exact hschur'
        have hchar : (M.charpoly.map (algebraMap ℝ ℂ)).roots =
            blockRoots (Sum.inr (a, b_im) :: bs') := by
          rw [← Matrix.charpoly_units_conj' hP.unit M]
          exact hA_schur.charpoly_map_roots
        exact ⟨Sum.inr (a, b_im) :: bs', P, hP, by simp [hdim'], hA_schur, hchar⟩

end Existence

/-! ### Off-Diagonal `ε`-Compression -/

section OffDiagScaling

/-- **Off-diagonal `ε`-compression for real conformal block-Schur matrices**: for any matrix
`A : Matrix (Fin n) (Fin n) ℝ` satisfying `A.IsRealBlockSchur bs` and any `ε > 0`, there exists a
strictly positive diagonal scaling vector `d : Fin n → ℝ`, constant on each block of `bs`, such
that `A' := (diagonal d)⁻¹ * A * diagonal d` still satisfies `A'.IsRealBlockSchur bs` with the
exact same diagonal blocks (`blockDiagonalPart A' (fun i ↦ blockIndex bs i.1) = ...`),
while every off-block entry has `|A' i j| < ε` and the Euclidean off-block norm is `< ε`. -/
theorem IsRealBlockSchur.exists_offDiag_scale_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur bs) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Fin n → ℝ,
      (∀ i, 0 < d i) ∧
      (∀ i j : Fin n, blockIndex bs i.val = blockIndex bs j.val → d i = d j) ∧
      let D := diagonal d
      let A' := D⁻¹ * A * D
      IsUnit D ∧
      A'.IsRealBlockSchur bs ∧
      blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) =
        blockDiagonalPart A (fun k : Fin n ↦ blockIndex bs k.val) ∧
      (∀ i j : Fin n, blockIndex bs i.val ≠ blockIndex bs j.val → |A' i j| < ε) ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
        (A' i j - blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) i j) ^ 2) < ε := by
  let S : ℝ := 1 + ∑ p : Fin n, ∑ q : Fin n, |A p q|
  let N : ℝ := ((n * n : ℕ) + 1 : ℝ)
  let M₀ : ℝ := N * S
  have hS_pos : 0 < S := by
    have hsum : 0 ≤ ∑ p : Fin n, ∑ q : Fin n, |A p q| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hM₀_pos : 0 < M₀ := mul_pos hN_pos hS_pos
  let δ : ℝ := min 1 (ε / M₀)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hM₀_pos)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_ratio : δ ≤ ε / M₀ := min_le_right _ _
  let d : Fin n → ℝ := fun i ↦ δ ^ (blockIndex bs i.val)
  have hd_pos : ∀ i, 0 < d i := fun i ↦ pow_pos hδ_pos _
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd_pos i).ne'
  have hd_const : ∀ i j : Fin n, blockIndex bs i.val = blockIndex bs j.val → d i = d j :=
    fun i j hij ↦ by simp [d, hij]
  obtain ⟨hD_unit, _, hent⟩ := diagonal_inv_mul_diagonal_mul d hd_ne A
  obtain ⟨hA'_schur, hA'_diag⟩ := hA.diagonal_conj hd_ne hd_const
  let A' := (diagonal d)⁻¹ * A * diagonal d
  have hA'_entry_bound : ∀ i j : Fin n, blockIndex bs i.val ≠ blockIndex bs j.val →
      |A' i j| ≤ ε / N := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsub : 1 ≤ blockIndex bs j.val - blockIndex bs i.val := Nat.sub_pos_of_lt hlt
      have hpow_le : δ ^ (blockIndex bs j.val - blockIndex bs i.val) ≤ δ := by
        simpa using pow_le_pow_of_le_one hδ_pos.le hδ_le_one hsub
      have hratio : (d i)⁻¹ * d j = δ ^ (blockIndex bs j.val - blockIndex bs i.val) := by
        simp only [d]
        rw [mul_comm, ← pow_sub₀ δ hδ_pos.ne' hlt.le]
      have hA_le : |A i j| ≤ S := by
        have h1 : |A i j| ≤ ∑ q : Fin n, |A i q| :=
          Finset.single_le_sum (fun q _ ↦ abs_nonneg (A i q)) (Finset.mem_univ j)
        have h2 : ∑ q : Fin n, |A i q| ≤ ∑ p : Fin n, ∑ q : Fin n, |A p q| :=
          Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ abs_nonneg (A p q))
            (Finset.mem_univ i)
        linarith
      have hA'ij : A' i j = (d i)⁻¹ * d j * A i j := by
        change ((diagonal d)⁻¹ * A * diagonal d) i j = _
        rw [hent, Matrix.of_apply]; ring
      rw [hA'ij, hratio, abs_mul, abs_of_pos (pow_pos hδ_pos _)]
      calc δ ^ (blockIndex bs j.val - blockIndex bs i.val) * |A i j|
          ≤ δ * S := mul_le_mul hpow_le hA_le (abs_nonneg _) hδ_pos.le
        _ ≤ (ε / M₀) * S := mul_le_mul_of_nonneg_right hδ_le_ratio hS_pos.le
        _ = ε / N := by
            dsimp [M₀]
            field_simp [hN_pos.ne', hS_pos.ne']
    · have hzero : A' i j = 0 := hA'_schur.blockTriangular hgt
      rw [hzero, abs_zero]
      exact (div_pos hε hN_pos).le
  have hA'_lt : ∀ i j : Fin n, blockIndex bs i.val ≠ blockIndex bs j.val → |A' i j| < ε := by
    intro i j hij
    have hle := hA'_entry_bound i j hij
    by_cases hn0 : n = 0
    · subst hn0; exact Fin.elim0 i
    · have hN_gt_one : (1 : ℝ) < N := by
        have hnpos : (0 : ℝ) < (n * n : ℕ) := by positivity
        linarith
      exact hle.trans_lt (div_lt_self hε hN_gt_one)
  have hdiff_bound : ∀ i j : Fin n,
      (A' i j - blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) i j) ^ 2 ≤
        (ε / N) ^ 2 := fun i j ↦ by
    rw [blockDiagonalPart_apply]
    split_ifs with heq
    · simp [sq_nonneg]
    · rw [sub_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA'_entry_bound i j heq) 2
  have hsum_lt :
      ∑ i : Fin n, ∑ j : Fin n,
        (A' i j - blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) i j) ^ 2 <
          ε ^ 2 := by
    have hsum_le :
        ∑ i : Fin n, ∑ j : Fin n,
          (A' i j - blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) i j) ^ 2 ≤
          ((n * n : ℕ) : ℝ) * (ε / N) ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hdiff_bound i j).trans_eq ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hnat_lt : ((n * n : ℕ) : ℝ) < N ^ 2 := by
      have hm : (0 : ℝ) ≤ (n * n : ℕ) := Nat.cast_nonneg _
      nlinarith
    have hfrac_pos : 0 < (ε / N) ^ 2 := sq_pos_of_pos (div_pos hε hN_pos)
    calc ∑ i : Fin n, ∑ j : Fin n,
          (A' i j - blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) i j) ^ 2
        ≤ ((n * n : ℕ) : ℝ) * (ε / N) ^ 2 := hsum_le
      _ < N ^ 2 * (ε / N) ^ 2 := mul_lt_mul_of_pos_right hnat_lt hfrac_pos
      _ = ε ^ 2 := by field_simp [hN_pos.ne']
  exact ⟨d, hd_pos, hd_const, hD_unit, hA'_schur, hA'_diag, hA'_lt,
    (Real.sqrt_lt' hε).mpr hsum_lt⟩

/-- Frobenius-norm form of `Matrix.IsRealBlockSchur.exists_offDiag_scale_lt`. -/
theorem IsRealBlockSchur.exists_offDiag_scale_frobenius_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur bs) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Fin n → ℝ,
      (∀ i, 0 < d i) ∧
      (∀ i j : Fin n, blockIndex bs i.val = blockIndex bs j.val → d i = d j) ∧
      let D := diagonal d
      let A' := D⁻¹ * A * D
      IsUnit D ∧
      A'.IsRealBlockSchur bs ∧
      blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val) =
        blockDiagonalPart A (fun k : Fin n ↦ blockIndex bs k.val) ∧
      open scoped Matrix.Norms.Frobenius in
      ‖A' - blockDiagonalPart A' (fun k : Fin n ↦ blockIndex bs k.val)‖ < ε := by
  obtain ⟨d, hd_pos, hd_const, hD_unit, hA'_schur, hA'_diag, _, hsqrt_lt⟩ :=
    hA.exists_offDiag_scale_lt hε
  refine ⟨d, hd_pos, hd_const, hD_unit, hA'_schur, hA'_diag, ?_⟩
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  rw [Matrix.frobenius_norm_def]
  simp only [Matrix.sub_apply, Real.norm_eq_abs, sq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact hsqrt_lt

/-- **Combined Real Block-Schur and Off-Diagonal `ε`-Compression**: every real square matrix
`M : Matrix (Fin n) (Fin n) ℝ` can be conjugated by an invertible real matrix `P` into a real
conformal block-Schur matrix `A = P⁻¹ * M * P` whose complex characteristic roots match
`blockRoots bs` and whose strictly off-block entries all have magnitude `< ε`. -/
theorem exists_isUnit_realBlockSchur_offDiag_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (bs : List (ℝ ⊕ ℝ × ℝ)) (P : Matrix (Fin n) (Fin n) ℝ),
      IsUnit P ∧
      blockSumDim bs = n ∧
      (P⁻¹ * M * P).IsRealBlockSchur bs ∧
      (M.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots bs ∧
      (∀ i j : Fin n, blockIndex bs i.val ≠ blockIndex bs j.val → |(P⁻¹ * M * P) i j| < ε) ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
        ((P⁻¹ * M * P) i j -
          blockDiagonalPart (P⁻¹ * M * P)
            (fun k : Fin n ↦ blockIndex bs k.val) i j) ^ 2) < ε := by
  obtain ⟨bs, P0, hP0, hdim, hschur0, hroots⟩ := exists_isUnit_realBlockSchur M
  obtain ⟨d, _, _, hD_unit, hschur', _, hoff, hsqrt⟩ :=
    hschur0.exists_offDiag_scale_lt hε
  let D := diagonal d
  let P := P0 * D
  have hP : IsUnit P := hP0.mul hD_unit
  have hP_inv : P⁻¹ = D⁻¹ * P0⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have h1 : IsUnit P0.det := (Matrix.isUnit_iff_isUnit_det P0).mp hP0
    have h2 : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
    calc (P0 * D) * (D⁻¹ * P0⁻¹) = P0 * (D * D⁻¹) * P0⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P0 * 1 * P0⁻¹ := by rw [mul_nonsing_inv D h2]
      _ = 1 := by rw [Matrix.mul_one, mul_nonsing_inv P0 h1]
  have hconj : P⁻¹ * M * P = D⁻¹ * (P0⁻¹ * M * P0) * D := by
    simp only [P, hP_inv, Matrix.mul_assoc]
  rw [← hconj] at hschur' hoff hsqrt
  exact ⟨bs, P, hP, hdim, hschur', hroots, hoff, hsqrt⟩

/-- Frobenius-norm form of `Matrix.exists_isUnit_realBlockSchur_offDiag_lt`. -/
theorem exists_isUnit_realBlockSchur_offDiag_frobenius_lt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (bs : List (ℝ ⊕ ℝ × ℝ)) (P : Matrix (Fin n) (Fin n) ℝ),
      IsUnit P ∧
      blockSumDim bs = n ∧
      (P⁻¹ * M * P).IsRealBlockSchur bs ∧
      (M.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots bs ∧
      open scoped Matrix.Norms.Frobenius in
      ‖P⁻¹ * M * P -
        blockDiagonalPart (P⁻¹ * M * P) (fun k : Fin n ↦ blockIndex bs k.val)‖ < ε := by
  obtain ⟨bs, P, hP, hdim, hschur, hroots, _, hsqrt⟩ :=
    exists_isUnit_realBlockSchur_offDiag_lt M hε
  refine ⟨bs, P, hP, hdim, hschur, hroots, ?_⟩
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  rw [Matrix.frobenius_norm_def]
  simp only [Matrix.sub_apply, Real.norm_eq_abs, sq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact hsqrt

end OffDiagScaling

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness: `conformalBlock2 1 1` is in real conformal block-Schur form
with block list `[Sum.inr (1, 1)]` and complex eigenvalues `1 ± i`. -/
theorem conformalBlock2_one_one_isRealBlockSchur :
    (conformalBlock2 1 1).IsRealBlockSchur [Sum.inr (1, 1)] ∧
      ((conformalBlock2 1 1).charpoly.map (algebraMap ℝ ℂ)).roots =
        ((1 : ℂ) + Complex.I) ::ₘ ((1 : ℂ) - Complex.I) ::ₘ 0 := by
  exact ⟨isRealBlockSchur_conformalBlock2 one_pos, by simp⟩

/-- The sheared `2 × 2` matrix `![![0, -2], ![1 / 2, 0]]` admits a `GL₂(ℝ)` similarity to the
conformal block `conformalBlock2 0 1` with eigenvalues `± i`. -/
theorem exists_isUnit_realBlockSchur_shear_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -2], ![1 / 2, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    IsUnit P ∧
      (P⁻¹ * M * P).IsRealBlockSchur [Sum.inr (0, 1)] ∧
      (M.charpoly.map (algebraMap ℝ ℂ)).roots = blockRoots [Sum.inr (0, 1)] := by
  intro M P
  have hd : ∀ i : Fin 2, (![(2 : ℝ), 1] i) ≠ 0 := by intro i; fin_cases i <;> norm_num
  obtain ⟨hP, _, hent⟩ := diagonal_inv_mul_diagonal_mul ![2, 1] hd M
  have hconj : P⁻¹ * M * P = conformalBlock2 0 1 := by
    rw [hent]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨hP, hconj ▸ isRealBlockSchur_conformalBlock2 one_pos, ?_⟩
  have hcp : (P⁻¹ * M * P).charpoly = M.charpoly := Matrix.charpoly_units_conj' hP.unit M
  rw [← hcp, hconj]
  exact (isRealBlockSchur_conformalBlock2 one_pos (a := 0) (b := 1)).charpoly_map_roots

/-- **Orthogonal obstruction (sharpness of `GL_n(ℝ)` similarity)**: the sheared matrix
`M = ![![0, -2], ![1 / 2, 0]]` cannot be put into real conformal block-Schur form by any
orthogonal matrix `Q ∈ orthogonalGroup (Fin 2) ℝ`, showing that general invertible similarity
(`IsUnit P`) cannot be strengthened to orthogonal conjugation (`Q ∈ orthogonalGroup`). -/
theorem not_exists_orthogonalGroup_realBlockSchur_shear_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -2], ![1 / 2, 0]]
    ¬ ∃ Q ∈ orthogonalGroup (Fin 2) ℝ, ∃ bs : List (ℝ ⊕ ℝ × ℝ),
        (Qᵀ * M * Q).IsRealBlockSchur bs := by
  intro M ⟨Q, hQ, bs, hschur⟩
  have hdim : blockSumDim bs = 2 := hschur.blockSumDim_eq
  have hQ_mul : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hQ_unit : IsUnit Q := IsUnit.of_mul_eq_one Qᵀ hQ_mul
  have hQ_inv : Q⁻¹ = Qᵀ := inv_eq_right_inv hQ_mul
  have hcp : (Qᵀ * M * Q).charpoly = M.charpoly := by
    rw [← hQ_inv]
    exact Matrix.charpoly_units_conj' hQ_unit.unit M
  have hM_cp : M.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly, det_fin_two]
    simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero]
    have hmul : C (-2 : ℝ) * C (1 / 2 : ℝ) = -1 := by rw [← map_mul]; norm_num
    rw [neg_mul_neg, hmul]
    ring
  rcases bs with _ | ⟨x, bs1⟩
  · simp at hdim
  · rcases x with r | ⟨a, b⟩
    · rw [isRealBlockSchur_cons_inl] at hschur
      have hdiv := charpoly_cons_inl (Qᵀ * M * Q) hschur.2.1
      rw [hschur.1, hcp, hM_cp] at hdiv
      have hev := congrArg (Polynomial.eval r) hdiv
      simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_sub, eval_C, sub_self,
        zero_mul] at hev
      nlinarith
    · rcases bs1 with _ | ⟨y, bs2⟩
      · rw [isRealBlockSchur_cons_inr] at hschur
        have hC : Qᵀ * M * Q = conformalBlock2 a b := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [hschur.2.1, hschur.2.2.1, hschur.2.2.2.1, hschur.2.2.2.2.1]
        have htr : (Qᵀ * M * Q).trace = M.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ_mul, Matrix.one_mul]
        have hM_tr : M.trace = 0 := by rw [trace, Fin.sum_univ_two]; simp [M]
        rw [hC, trace_conformalBlock2, hM_tr] at htr
        have ha : a = 0 := by linarith
        have hsym_zero : Qᵀ * (M + Mᵀ) * Q = 0 := by
          have h1 : (Qᵀ * M * Q) + (Qᵀ * M * Q)ᵀ = 0 := by
            rw [hC, conformalBlock2_add_transpose, ha]; simp
          have h2 : (Qᵀ * M * Q) + (Qᵀ * M * Q)ᵀ = Qᵀ * (M + Mᵀ) * Q := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]
          exact h2.symm.trans h1
        have hM_sym_zero : M + Mᵀ = 0 := by
          calc M + Mᵀ = (Q * Qᵀ) * (M + Mᵀ) * (Q * Qᵀ) := by
                rw [hQ_mul, Matrix.one_mul, Matrix.mul_one]
            _ = Q * (Qᵀ * (M + Mᵀ) * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hsym_zero, Matrix.mul_zero, Matrix.zero_mul]
        have h01 := congrFun (congrFun hM_sym_zero 0) 1
        norm_num [M] at h01
      · rcases y with _ | _ <;> simp at hdim

end Witnesses

end Matrix
