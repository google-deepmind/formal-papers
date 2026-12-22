/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.LogMajorization
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.SemidefGeometricMean

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.UnitaryPolar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Zero-Extended Eigenvalues, Weak Log-Majorization, Tao's Block Bound, and Bhatia–Davis Schwarz

For finite matrices over an `RCLike` field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module
develops:

1. **Zero-extended decreasing eigenvalues (`Matrix.eigenvalues₀Ext`)**: pads
   `Matrix.IsHermitian.eigenvalues₀` by `0` beyond `Fintype.card n` and on non-Hermitian matrices,
   together with its monotonicity, unitary conjugation, nonnegative scaling, positive power, and
   direct-sum (`fromBlocks`) API.
2. **Weak log-majorization (`Matrix.IsWeaklyLogMajorizedBy`)**: $X \prec_{w\log} Y$ for positive
   semidefinite matrices (`TauCeti.IsLogMajorizedBy` on sorted eigenvalues, without determinant
   equality), with preorder, power, scaling, and unitary conjugation properties.
3. **Tao's block eigenvalue inequality (`Matrix.PosSemidef.two_mul_eigenvalues₀_abs_le`)**:
   if `fromBlocks A X Xᴴ B` is positive semidefinite, then $2\,\lambda_j(|X|) \le \lambda_j(M)$.
4. **Weyl multiplicative and Horn prefix-product inequalities**: if `H, A, B` are positive
   semidefinite with $H \le A^{1/2} W B^{1/2}$ for some unitary $W$, then
   $(\lambda_{j+k}^{\downarrow}(H))^2 \le \lambda_j^{\downarrow}(A)\,\lambda_k^{\downarrow}(B)$
   and $\bigl(\prod_{i<k}\lambda_i(H)\bigr)^2 \le
   \bigl(\prod_{i<k}\lambda_i(A)\bigr)\bigl(\prod_{i<k}\lambda_i(B)\bigr)$.
5. **Bhatia–Davis norm Schwarz inequality**
   (`Matrix.PosSemidef.seminorm_rpow_sq_le_of_le_sqrt_mul_unitary_mul_sqrt`),
   **unitarily invariant norm criterion**
   (`Matrix.isWeaklyLogMajorizedBy_iff_forall_seminorm_rpow_le`),
   **normalized trace limit to the determinant**
   (`Matrix.PosSemidef.tendsto_normalized_trace_rpow_det`),
   and **concrete `Fin 2` witnesses**.

## Main declarations

- `Matrix.eigenvalues₀Ext`, `Matrix.eigenvalues₀Ext_def`,
  `Matrix.eigenvalues₀Ext_eq_eigenvalues₀`, `Matrix.eigenvalues₀Ext_of_le`,
  `Matrix.eigenvalues₀Ext_of_not_isHermitian`, `Matrix.eigenvalues₀Ext_zero`,
  `Matrix.eigenvalues₀Ext_antitone_of_isHermitian`,
  `Matrix.eigenvalues₀Ext_antitone_of_posSemidef`,
  `Matrix.eigenvalues₀Ext_nonneg_of_posSemidef`, `Matrix.eigenvalues₀Ext_unitary_conj`,
  `Matrix.eigenvalues₀Ext_smul_of_nonneg`, `Matrix.eigenvalues₀Ext_rpow`,
  `Matrix.eigenvalues₀Ext_submatrix_equiv`, `Matrix.eigenvalues₀Ext_fromBlocks_self`,
  `Matrix.eigenvalues₀Ext_fromBlocks_comm`, `Matrix.eigenvalues₀Ext_mono`.
- `Matrix.IsWeaklyLogMajorizedBy`, `Matrix.isWeaklyLogMajorizedBy_def`,
  `Matrix.isWeaklyLogMajorizedBy_iff`, `Matrix.IsWeaklyLogMajorizedBy.posSemidef_left`,
  `Matrix.IsWeaklyLogMajorizedBy.posSemidef_right`,
  `Matrix.IsWeaklyLogMajorizedBy.eigenvalues₀_isLogMajorizedBy`,
  `Matrix.IsWeaklyLogMajorizedBy.prod_eigenvalues₀_le`,
  `Matrix.IsWeaklyLogMajorizedBy.prod_eigenvalues₀Ext_le`,
  `Matrix.PosSemidef.isWeaklyLogMajorizedBy_refl`, `Matrix.IsWeaklyLogMajorizedBy.trans`,
  `Matrix.IsWeaklyLogMajorizedBy.of_isLogMajorizedBy`, `Matrix.IsWeaklyLogMajorizedBy.rpow`,
  `Matrix.IsWeaklyLogMajorizedBy.smul`, `Matrix.isWeaklyLogMajorizedBy_unitary_conj_left_iff`,
  `Matrix.isWeaklyLogMajorizedBy_unitary_conj_right_iff`.
- `Matrix.PosSemidef.two_mul_eigenvalues₀_abs_le`,
  `Matrix.PosSemidef.two_mul_eigenvalues₀Ext_abs_le`.
- `Matrix.PosSemidef.eigenvalues₀Ext_sq_le_of_le_sqrt_mul_unitary_mul_sqrt`,
  `Matrix.PosSemidef.prod_eigenvalues₀_sq_le_of_le_sqrt_mul_unitary_mul_sqrt`,
  `Matrix.PosSemidef.eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean`,
  `Matrix.PosSemidef.prod_eigenvalues₀_sq_le_of_le_posSemidefGeometricMean`.
- `Matrix.PosSemidef.seminorm_rpow_sq_le_of_le_sqrt_mul_unitary_mul_sqrt`,
  `Matrix.PosSemidef.seminorm_rpow_sq_le_of_le_posSemidefGeometricMean`.
- `Matrix.isWeaklyLogMajorizedBy_iff_forall_seminorm_rpow_le`,
  `Matrix.PosSemidef.tendsto_normalized_trace_rpow_det`.
- `Matrix.exists_isWeaklyLogMajorizedBy_not_isLogMajorizedBy_fin_two`,
  `Matrix.exists_tao_block_equality_fin_two`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *Diagonal and off-diagonal blocks of positive definite
  partitioned matrices*, arXiv:2307.02034 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Module Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Zero-Extended Eigenvalues -/

section EigenvaluesExt

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Zero-extended decreasing eigenvalues of a matrix `A : Matrix n n 𝕜`: equals
`hA.eigenvalues₀ ⟨k, hk⟩` when `A` is Hermitian and `k < Fintype.card n`, and `0` otherwise. -/
def eigenvalues₀Ext (A : Matrix n n 𝕜) (k : ℕ) : ℝ :=
  @dite ℝ (A.IsHermitian ∧ k < Fintype.card n) (Classical.propDecidable _)
    (fun h ↦ h.1.eigenvalues₀ ⟨k, h.2⟩) (fun _ ↦ 0)

/-- Definitional expansion of `Matrix.eigenvalues₀Ext`. -/
theorem eigenvalues₀Ext_def (A : Matrix n n 𝕜) (k : ℕ) :
    eigenvalues₀Ext A k =
      @dite ℝ (A.IsHermitian ∧ k < Fintype.card n) (Classical.propDecidable _)
        (fun h ↦ h.1.eigenvalues₀ ⟨k, h.2⟩) (fun _ ↦ 0) := by rfl

/-- On a Hermitian matrix and index `k < Fintype.card n`, `eigenvalues₀Ext` agrees with
`Matrix.IsHermitian.eigenvalues₀`. -/
@[simp, grind =]
theorem eigenvalues₀Ext_eq_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk : k < Fintype.card n) :
    eigenvalues₀Ext A k = hA.eigenvalues₀ ⟨k, hk⟩ := by
  rw [eigenvalues₀Ext_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hA, hk⟩ h

/-- Beyond the matrix dimension `Fintype.card n ≤ k`, `eigenvalues₀Ext` vanishes. -/
@[simp, grind =]
theorem eigenvalues₀Ext_of_le (A : Matrix n n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    eigenvalues₀Ext A k = 0 := by
  rw [eigenvalues₀Ext_def]
  split_ifs with h
  · exact absurd h.2 (not_lt.mpr hk)
  · rfl

/-- On a non-Hermitian matrix, `eigenvalues₀Ext` vanishes identically. -/
@[simp]
theorem eigenvalues₀Ext_of_not_isHermitian {A : Matrix n n 𝕜} (hA : ¬ A.IsHermitian) (k : ℕ) :
    eigenvalues₀Ext A k = 0 := by
  rw [eigenvalues₀Ext_def]
  split_ifs with h
  · exact absurd h.1 hA
  · rfl

/-- The zero matrix has zero `eigenvalues₀Ext` at every index. -/
@[simp]
theorem eigenvalues₀Ext_zero (k : ℕ) :
    eigenvalues₀Ext (0 : Matrix n n 𝕜) k = 0 := by
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · rw [eigenvalues₀Ext_eq_eigenvalues₀ isHermitian_zero hk]
    have heig : (isHermitian_zero (n := n) (α := 𝕜)).eigenvalues = 0 :=
      (isHermitian_zero.eigenvalues_eq_zero_iff).mpr rfl
    have h0 := congrFun heig
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨k, hk⟩)
    simpa [IsHermitian.eigenvalues_apply_equivOfCardEq] using h0
  · exact eigenvalues₀Ext_of_le 0 hk

/-- Below `Fintype.card n`, `eigenvalues₀Ext` of a Hermitian matrix is nonincreasing. -/
theorem eigenvalues₀Ext_antitone_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {j k : ℕ} (hjk : j ≤ k) (hk : k < Fintype.card n) :
    eigenvalues₀Ext A k ≤ eigenvalues₀Ext A j := by
  have hj : j < Fintype.card n := lt_of_le_of_lt hjk hk
  rw [eigenvalues₀Ext_eq_eigenvalues₀ hA hk, eigenvalues₀Ext_eq_eigenvalues₀ hA hj]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hjk)

/-- Every zero-extended eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem eigenvalues₀Ext_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    0 ≤ eigenvalues₀Ext A k := by
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · rw [eigenvalues₀Ext_eq_eigenvalues₀ hA.isHermitian hk]
    exact hA.eigenvalues₀_nonneg ⟨k, hk⟩
  · rw [eigenvalues₀Ext_of_le A hk]

/-- For a positive semidefinite matrix, `eigenvalues₀Ext A` is globally antitone on `ℕ`. -/
theorem eigenvalues₀Ext_antitone_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    Antitone (eigenvalues₀Ext A) := by
  intro j k hjk
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · exact eigenvalues₀Ext_antitone_of_isHermitian hA.isHermitian hjk hk
  · rw [eigenvalues₀Ext_of_le A hk]
    exact eigenvalues₀Ext_nonneg_of_posSemidef hA j

private lemma isHermitian_unitary_conj_iff (A : Matrix n n 𝕜) {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) :
    (U * A * Uᴴ).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHermitian_mul_mul_conjTranspose U h⟩
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hrec : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  simpa only [hrec, conjTranspose_conjTranspose] using isHermitian_mul_mul_conjTranspose Uᴴ h

/-- Unitary conjugation preserves `Matrix.eigenvalues₀Ext`. -/
theorem eigenvalues₀Ext_unitary_conj (A : Matrix n n 𝕜) {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (k : ℕ) :
    eigenvalues₀Ext (U * A * Uᴴ) k = eigenvalues₀Ext A k := by
  by_cases hA : A.IsHermitian
  · have hUAU : (U * A * Uᴴ).IsHermitian := (isHermitian_unitary_conj_iff A hU).mpr hA
    rcases lt_or_ge k (Fintype.card n) with hk | hk
    · rw [eigenvalues₀Ext_eq_eigenvalues₀ hUAU hk, eigenvalues₀Ext_eq_eigenvalues₀ hA hk,
        hA.eigenvalues₀_mul_mul_star hU hUAU]
    · rw [eigenvalues₀Ext_of_le _ hk, eigenvalues₀Ext_of_le _ hk]
  · have hUAU : ¬ (U * A * Uᴴ).IsHermitian := by rwa [isHermitian_unitary_conj_iff A hU]
    rw [eigenvalues₀Ext_of_not_isHermitian hUAU, eigenvalues₀Ext_of_not_isHermitian hA]

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_real_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simpa using hA.smul (by simp : star (c : 𝕜) = (c : 𝕜))

/-- Nonnegative real scalar multiplication scales `eigenvalues₀Ext` linearly. -/
theorem eigenvalues₀Ext_smul_of_nonneg (A : Matrix n n 𝕜) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    eigenvalues₀Ext (c • A) k = c * eigenvalues₀Ext A k := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · by_cases hA : A.IsHermitian
    · have hcA : (c • A).IsHermitian := isHermitian_real_smul hA c
      rcases lt_or_ge k (Fintype.card n) with hk | hk
      · rw [eigenvalues₀Ext_eq_eigenvalues₀ hcA hk, eigenvalues₀Ext_eq_eigenvalues₀ hA hk]
        have hT := isSymmetric_toEuclideanLin_iff.mpr hA
        have hcT := isSymmetric_toEuclideanLin_iff.mpr hcA
        let w := hT.eigenvectorBasis finrank_euclideanSpace
        have hw (i : Fin (Fintype.card n)) :
            (c • A).toEuclideanLin (w i) = ((c * hA.eigenvalues₀ i : ℝ) : 𝕜) • w i := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.smul_apply,
            hT.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul, RCLike.ofReal_mul]
          rfl
        have hanti : Antitone fun i : Fin (Fintype.card n) ↦ c * hA.eigenvalues₀ i :=
          fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc
        exact congrFun
          (hcT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w.toBasis hanti hw) ⟨k, hk⟩
      · rw [eigenvalues₀Ext_of_le _ hk, eigenvalues₀Ext_of_le _ hk, mul_zero]
    · have hcA : ¬ (c • A).IsHermitian := fun h ↦
        hA (by simpa [smul_smul, inv_mul_cancel₀ hcpos.ne'] using isHermitian_real_smul h c⁻¹)
      rw [eigenvalues₀Ext_of_not_isHermitian hcA, eigenvalues₀Ext_of_not_isHermitian hA, mul_zero]

/-- For a positive semidefinite matrix `A` and `0 < r`, `eigenvalues₀Ext (A ^ r) k` equals
`(eigenvalues₀Ext A k) ^ r`. -/
theorem eigenvalues₀Ext_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r)
    (k : ℕ) :
    eigenvalues₀Ext (A ^ r) k = eigenvalues₀Ext A k ^ r := by
  have hAr : (A ^ r).PosSemidef := posSemidef_rpow A r
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · rw [eigenvalues₀Ext_eq_eigenvalues₀ hAr.isHermitian hk,
      eigenvalues₀Ext_eq_eigenvalues₀ hA.isHermitian hk, hA.eigenvalues₀_rpow hr hAr.isHermitian]
  · rw [eigenvalues₀Ext_of_le _ hk, eigenvalues₀Ext_of_le _ hk, Real.zero_rpow hr.ne']

/-- Reindexing a square matrix by an equivalence preserves `eigenvalues₀Ext`. -/
theorem eigenvalues₀Ext_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (A : Matrix n n 𝕜) (k : ℕ) :
    eigenvalues₀Ext (A.submatrix e e) k = eigenvalues₀Ext A k := by
  have hcard : Fintype.card m = Fintype.card n := Fintype.card_congr e
  have hherm : (A.submatrix e e).IsHermitian ↔ A.IsHermitian := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e⟩
    have hrec : (A.submatrix e e).submatrix e.symm e.symm = A := by simp
    rw [← hrec]
    exact h.submatrix e.symm
  by_cases hA : A.IsHermitian
  · have hAe : (A.submatrix e e).IsHermitian := hherm.mpr hA
    rcases lt_or_ge k (Fintype.card n) with hk | hk
    · have hkm : k < Fintype.card m := hcard.symm ▸ hk
      rw [eigenvalues₀Ext_eq_eigenvalues₀ hAe hkm, eigenvalues₀Ext_eq_eigenvalues₀ hA hk]
      have hchar : (A.submatrix e e).charpoly = A.charpoly := by
        simp only [Matrix.charpoly, Matrix.charmatrix]
        rw [← det_submatrix_equiv_self e]
        congr 1; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]
      have hsort : List.ofFn hAe.eigenvalues₀ = List.ofFn hA.eigenvalues₀ := by
        rw [← hAe.sort_roots_charpoly_eq_eigenvalues₀, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
          hchar]
      have hget := congrArg (fun l : List ℝ ↦ l[k]?) hsort
      simp only [List.getElem?_ofFn, hkm, hk, ↓reduceDIte] at hget
      exact Option.some.inj hget
    · rw [eigenvalues₀Ext_of_le _ (hcard.symm ▸ hk), eigenvalues₀Ext_of_le _ hk]
  · have hAe : ¬ (A.submatrix e e).IsHermitian := by rwa [hherm]
    rw [eigenvalues₀Ext_of_not_isHermitian hAe, eigenvalues₀Ext_of_not_isHermitian hA]

/-- Swapping block-diagonal summands `fromBlocks A 0 0 B` and `fromBlocks B 0 0 A` preserves
`eigenvalues₀Ext`. -/
theorem eigenvalues₀Ext_fromBlocks_comm {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) (k : ℕ) :
    eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) k =
      eigenvalues₀Ext (Matrix.fromBlocks B 0 0 A) k := by
  have hswap : Matrix.fromBlocks B 0 0 A =
      (Matrix.fromBlocks A 0 0 B).submatrix (Equiv.sumComm m n) (Equiv.sumComm m n) := by
    ext (i | i) (j | j) <;> rfl
  rw [hswap, eigenvalues₀Ext_submatrix_equiv (Equiv.sumComm m n)]

/-- Doubling a matrix via `fromBlocks A 0 0 A` duplicates each eigenvalue twice:
`eigenvalues₀Ext (fromBlocks A 0 0 A) k = eigenvalues₀Ext A (k / 2)`. -/
theorem eigenvalues₀Ext_fromBlocks_self (A : Matrix n n 𝕜) (k : ℕ) :
    eigenvalues₀Ext (Matrix.fromBlocks A 0 0 A) k = eigenvalues₀Ext A (k / 2) := by
  have hherm : (Matrix.fromBlocks A 0 0 A).IsHermitian ↔ A.IsHermitian := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i j; exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    · simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, h.eq]
  by_cases hA : A.IsHermitian
  · have hM : (Matrix.fromBlocks A 0 0 A).IsHermitian := hherm.mpr hA
    have hcard : Fintype.card (n ⊕ n) = 2 * Fintype.card n := by rw [Fintype.card_sum, two_mul]
    rcases lt_or_ge k (Fintype.card (n ⊕ n)) with hk | hk
    · have hk2 : k / 2 < Fintype.card n := by omega
      rw [eigenvalues₀Ext_eq_eigenvalues₀ hM hk, eigenvalues₀Ext_eq_eigenvalues₀ hA hk2]
      let μ : Fin (Fintype.card (n ⊕ n)) → ℝ :=
        fun i ↦ hA.eigenvalues₀ ⟨i.val / 2, by omega⟩
      have hanti : Antitone μ := fun i j hij ↦
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.div_le_div_right hij))
      let e : Fin (Fintype.card n) × Fin 2 ≃ Fin (Fintype.card (n ⊕ n)) :=
        { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
          invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
          left_inv := fun p ↦ Prod.ext (Fin.ext (by dsimp; have := p.2.isLt; omega))
            (Fin.ext (by dsimp; have := p.2.isLt; omega))
          right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
      have hchar : (Matrix.fromBlocks A 0 0 A).charpoly =
          ∏ i : Fin (Fintype.card (n ⊕ n)), (Polynomial.X - Polynomial.C (μ i : 𝕜)) := by
        calc (Matrix.fromBlocks A 0 0 A).charpoly
            = A.charpoly * A.charpoly := charpoly_fromBlocks_zero₁₂ A 0 A
          _ = (∏ i : Fin (Fintype.card n),
                (Polynomial.X - Polynomial.C (hA.eigenvalues₀ i : 𝕜))) *
              (∏ i : Fin (Fintype.card n),
                (Polynomial.X - Polynomial.C (hA.eigenvalues₀ i : 𝕜))) := by
              rw [hA.charpoly_eq]
              congr 1 <;> exact (Fintype.prod_equiv
                (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
                fun i ↦ by rw [hA.eigenvalues_apply_equivOfCardEq]).symm
          _ = ∏ p : Fin (Fintype.card n) × Fin 2,
                (Polynomial.X - Polynomial.C (hA.eigenvalues₀ p.1 : 𝕜)) := by
              rw [Fintype.prod_prod_type]
              simp_rw [Fin.prod_univ_two, Finset.prod_mul_distrib]
          _ = ∏ i : Fin (Fintype.card (n ⊕ n)),
                (Polynomial.X - Polynomial.C (μ i : 𝕜)) :=
              Fintype.prod_equiv e _ _ fun p ↦ by
                have hp : (⟨(e p : ℕ) / 2, by have := p.1.isLt; have := p.2.isLt; omega⟩ :
                    Fin (Fintype.card n)) = p.1 :=
                  Fin.ext (by dsimp [e]; have := p.2.isLt; omega)
                simp only [μ, hp]
      have hroots : ((Matrix.fromBlocks A 0 0 A).charpoly.roots.map RCLike.re) =
          Multiset.map μ Finset.univ.val := by
        rw [hchar, Polynomial.roots_prod]
        · simp [Function.comp_def]
        · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
      have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn μ := by
        rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
        apply List.mergeSort_of_pairwise
        simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
        exact hanti.sortedGE_ofFn
      exact congrFun (List.ofFn_injective hsort) ⟨k, hk⟩
    · rw [eigenvalues₀Ext_of_le _ hk, eigenvalues₀Ext_of_le _ (by omega)]
  · have hM : ¬ (Matrix.fromBlocks A 0 0 A).IsHermitian := by rwa [hherm]
    rw [eigenvalues₀Ext_of_not_isHermitian hM, eigenvalues₀Ext_of_not_isHermitian hA]

private lemma re_inner_toEuclideanLin_le_of_le {A B : Matrix n n 𝕜} (hAB : A ≤ B)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜 := by
  have hpos : (B - A).toEuclideanLin.IsPositive :=
    isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hAB)
  have hnn : 0 ≤ RCLike.re ⟪(B - A).toEuclideanLin x, x⟫_𝕜 := hpos.re_inner_nonneg_left x
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub] at hnn
  linarith

/-- Loewner monotonicity of `Matrix.eigenvalues₀Ext` for Hermitian matrices: `A ≤ B` implies
`eigenvalues₀Ext A k ≤ eigenvalues₀Ext B k` for every `k : ℕ`. -/
theorem eigenvalues₀Ext_mono {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) (k : ℕ) :
    eigenvalues₀Ext A k ≤ eigenvalues₀Ext B k := by
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · rw [eigenvalues₀Ext_eq_eigenvalues₀ hA hk, eigenvalues₀Ext_eq_eigenvalues₀ hB hk]
    exact LinearMap.IsSymmetric.eigenvalue_mono
      (isSymmetric_toEuclideanLin_iff.mpr hA)
      (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace
      (re_inner_toEuclideanLin_le_of_le hAB) ⟨k, hk⟩
  · rw [eigenvalues₀Ext_of_le _ hk, eigenvalues₀Ext_of_le _ hk]

end EigenvaluesExt

/-! ### Weak Log-Majorization -/

section WeakLogMajorization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Matrix weak log-majorization** ($X \prec_{w\log} Y$): positive semidefinite matrices `X, Y`
whose decreasing eigenvalue tuples satisfy `TauCeti.IsLogMajorizedBy` (prefix products of
`X` are bounded above by those of `Y`, without requiring determinant equality). -/
def IsWeaklyLogMajorizedBy (X Y : Matrix n n 𝕜) : Prop :=
  ∃ (hX : X.PosSemidef) (hY : Y.PosSemidef),
    TauCeti.IsLogMajorizedBy hX.isHermitian.eigenvalues₀ hY.isHermitian.eigenvalues₀

/-- Definitional expansion of `Matrix.IsWeaklyLogMajorizedBy`. -/
theorem isWeaklyLogMajorizedBy_def {X Y : Matrix n n 𝕜} :
    IsWeaklyLogMajorizedBy X Y ↔
      ∃ (hX : X.PosSemidef) (hY : Y.PosSemidef),
        TauCeti.IsLogMajorizedBy hX.isHermitian.eigenvalues₀ hY.isHermitian.eigenvalues₀ :=
  Iff.rfl

/-- Characterization of `Matrix.IsWeaklyLogMajorizedBy`. -/
@[grind =]
theorem isWeaklyLogMajorizedBy_iff {X Y : Matrix n n 𝕜} :
    IsWeaklyLogMajorizedBy X Y ↔
      ∃ (hX : X.PosSemidef) (hY : Y.PosSemidef),
        TauCeti.IsLogMajorizedBy hX.isHermitian.eigenvalues₀ hY.isHermitian.eigenvalues₀ :=
  Iff.rfl

/-- Left positive semidefiniteness extracted from `IsWeaklyLogMajorizedBy X Y`. -/
theorem IsWeaklyLogMajorizedBy.posSemidef_left {X Y : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy X Y) : X.PosSemidef := h.1

/-- Right positive semidefiniteness extracted from `IsWeaklyLogMajorizedBy X Y`. -/
theorem IsWeaklyLogMajorizedBy.posSemidef_right {X Y : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy X Y) : Y.PosSemidef := h.2.1

/-- Eigenvalue-tuple log-majorization extracted from `IsWeaklyLogMajorizedBy X Y`. -/
theorem IsWeaklyLogMajorizedBy.eigenvalues₀_isLogMajorizedBy {X Y : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy X Y) :
    TauCeti.IsLogMajorizedBy h.posSemidef_left.isHermitian.eigenvalues₀
      h.posSemidef_right.isHermitian.eigenvalues₀ := h.2.2

/-- Prefix-product inequality on `eigenvalues₀` from `IsWeaklyLogMajorizedBy X Y`. -/
theorem IsWeaklyLogMajorizedBy.prod_eigenvalues₀_le {X Y : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy X Y) (k : ℕ) :
    (∏ j : Fin (Fintype.card n) with j.val < k,
      h.posSemidef_left.isHermitian.eigenvalues₀ j) ≤
      ∏ j : Fin (Fintype.card n) with j.val < k,
        h.posSemidef_right.isHermitian.eigenvalues₀ j :=
  h.eigenvalues₀_isLogMajorizedBy.prod_le k

private lemma prod_range_eigenvalues₀Ext_eq_prod_filter {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    (∏ j ∈ Finset.range k, eigenvalues₀Ext A j) =
      ∏ j : Fin (Fintype.card n) with j.val < k, hA.eigenvalues₀ j := by
  refine Finset.prod_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_range.mp hj)
    (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
    (fun b hb ↦ ⟨b.val, Finset.mem_range.mpr (Finset.mem_filter.mp hb).2, Fin.eta b b.isLt⟩)
    (fun j hj ↦ eigenvalues₀Ext_eq_eigenvalues₀ hA (lt_of_lt_of_le (Finset.mem_range.mp hj) hk))

/-- Prefix-product inequality on `eigenvalues₀Ext` from `IsWeaklyLogMajorizedBy X Y`. -/
theorem IsWeaklyLogMajorizedBy.prod_eigenvalues₀Ext_le {X Y : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy X Y) (k : ℕ) :
    (∏ j ∈ Finset.range k, eigenvalues₀Ext X j) ≤
      ∏ j ∈ Finset.range k, eigenvalues₀Ext Y j := by
  rcases le_or_gt k (Fintype.card n) with hk | hk
  · rw [prod_range_eigenvalues₀Ext_eq_prod_filter h.posSemidef_left.isHermitian hk,
      prod_range_eigenvalues₀Ext_eq_prod_filter h.posSemidef_right.isHermitian hk]
    exact h.prod_eigenvalues₀_le k
  · have hzX : (∏ j ∈ Finset.range k, eigenvalues₀Ext X j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hk) (eigenvalues₀Ext_of_le X le_rfl)
    have hzY : (∏ j ∈ Finset.range k, eigenvalues₀Ext Y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hk) (eigenvalues₀Ext_of_le Y le_rfl)
    rw [hzX, hzY]

/-- Reflexivity of matrix weak log-majorization on positive semidefinite matrices. -/
theorem PosSemidef.isWeaklyLogMajorizedBy_refl {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    IsWeaklyLogMajorizedBy X X :=
  ⟨hX, hX,
    TauCeti.IsLogMajorizedBy.refl hX.isHermitian.eigenvalues₀_antitone hX.eigenvalues₀_nonneg⟩

/-- Transitivity of matrix weak log-majorization. -/
@[trans]
theorem IsWeaklyLogMajorizedBy.trans {X Y Z : Matrix n n 𝕜}
    (hXY : IsWeaklyLogMajorizedBy X Y) (hYZ : IsWeaklyLogMajorizedBy Y Z) :
    IsWeaklyLogMajorizedBy X Z :=
  ⟨hXY.posSemidef_left, hYZ.posSemidef_right,
    hXY.eigenvalues₀_isLogMajorizedBy.trans hYZ.eigenvalues₀_isLogMajorizedBy⟩

/-- Matrix log-majorization implies weak log-majorization. -/
theorem IsWeaklyLogMajorizedBy.of_isLogMajorizedBy {X Y : Matrix n n 𝕜}
    (h : IsLogMajorizedBy X Y) : IsWeaklyLogMajorizedBy X Y :=
  ⟨h.posSemidef_left, h.posSemidef_right, h.eigenvalues₀_isLogMajorizedBy⟩

/-- Positive real powers preserve matrix weak log-majorization. -/
theorem IsWeaklyLogMajorizedBy.rpow {X Y : Matrix n n 𝕜} (h : IsWeaklyLogMajorizedBy X Y)
    {r : ℝ} (hr : 0 < r) : IsWeaklyLogMajorizedBy (X ^ r) (Y ^ r) := by
  have hX := h.posSemidef_left
  have hY := h.posSemidef_right
  refine ⟨posSemidef_rpow X r, posSemidef_rpow Y r, ?_⟩
  rw [hX.eigenvalues₀_rpow hr, hY.eigenvalues₀_rpow hr]
  refine TauCeti.isLogMajorizedBy_iff.mpr
    ⟨fun _ _ hij ↦ Real.rpow_le_rpow (hX.eigenvalues₀_nonneg _)
        (hX.isHermitian.eigenvalues₀_antitone hij) hr.le,
      fun _ _ hij ↦ Real.rpow_le_rpow (hY.eigenvalues₀_nonneg _)
        (hY.isHermitian.eigenvalues₀_antitone hij) hr.le,
      fun i ↦ Real.rpow_nonneg (hX.eigenvalues₀_nonneg i) r,
      fun i ↦ Real.rpow_nonneg (hY.eigenvalues₀_nonneg i) r, fun k ↦ ?_⟩
  rw [Real.finsetProd_rpow _ _ (fun j _ ↦ hX.eigenvalues₀_nonneg j) r,
    Real.finsetProd_rpow _ _ (fun j _ ↦ hY.eigenvalues₀_nonneg j) r]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun j _ ↦ hX.eigenvalues₀_nonneg j)
    (h.prod_eigenvalues₀_le k) hr.le

/-- Nonnegative real scalar multiplication preserves matrix weak log-majorization. -/
theorem IsWeaklyLogMajorizedBy.smul {X Y : Matrix n n 𝕜} (h : IsWeaklyLogMajorizedBy X Y)
    {c : ℝ} (hc : 0 ≤ c) : IsWeaklyLogMajorizedBy (c • X) (c • Y) := by
  have hX := h.posSemidef_left
  have hY := h.posSemidef_right
  have hcX : (c • X).PosSemidef := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hX.smul (RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)
  have hcY : (c • Y).PosSemidef := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hY.smul (RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)
  refine ⟨hcX, hcY, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hcX.isHermitian.eigenvalues₀_antitone, hcY.isHermitian.eigenvalues₀_antitone,
      hcX.eigenvalues₀_nonneg, hcY.eigenvalues₀_nonneg, fun k ↦ ?_⟩⟩
  have heig (M : Matrix n n 𝕜) (hM : M.PosSemidef) (hcM : (c • M).PosSemidef)
      (j : Fin (Fintype.card n)) :
      hcM.isHermitian.eigenvalues₀ j = c * hM.isHermitian.eigenvalues₀ j := by
    rw [← eigenvalues₀Ext_eq_eigenvalues₀ hcM.isHermitian j.isLt,
      ← eigenvalues₀Ext_eq_eigenvalues₀ hM.isHermitian j.isLt]
    exact eigenvalues₀Ext_smul_of_nonneg M hc j.val
  simp_rw [heig X hX hcX, heig Y hY hcY, Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (h.prod_eigenvalues₀_le k) (pow_nonneg hc _)

private lemma unitary_conj_cancel {A U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    Uᴴ * (U * A * Uᴴ) * U = A := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  calc Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hUU', Matrix.one_mul, Matrix.mul_one]

private lemma isWeaklyLogMajorizedBy_of_unitary_conj {A U : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) : IsWeaklyLogMajorizedBy (U * A * Uᴴ) A := by
  have hUAU : (U * A * Uᴴ).PosSemidef := hA.mul_mul_conjTranspose_same U
  refine ⟨hUAU, hA, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hUAU.isHermitian.eigenvalues₀_antitone, hA.isHermitian.eigenvalues₀_antitone,
      hUAU.eigenvalues₀_nonneg, hA.eigenvalues₀_nonneg, fun k ↦ le_of_eq ?_⟩⟩
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← eigenvalues₀Ext_eq_eigenvalues₀ hUAU.isHermitian j.isLt,
    ← eigenvalues₀Ext_eq_eigenvalues₀ hA.isHermitian j.isLt,
    eigenvalues₀Ext_unitary_conj A hU j.val]

private lemma isWeaklyLogMajorizedBy_unitary_conj_symm {A U : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) : IsWeaklyLogMajorizedBy A (U * A * Uᴴ) := by
  have hU' : Uᴴ ∈ unitaryGroup n 𝕜 := Unitary.star_mem hU
  have h := isWeaklyLogMajorizedBy_of_unitary_conj (hA.mul_mul_conjTranspose_same U) hU'
  simpa only [conjTranspose_conjTranspose, unitary_conj_cancel hU] using h

/-- Unitary conjugation on the left preserves `Matrix.IsWeaklyLogMajorizedBy`. -/
@[simp]
theorem isWeaklyLogMajorizedBy_unitary_conj_left_iff {X Y U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) :
    IsWeaklyLogMajorizedBy (U * X * Uᴴ) Y ↔ IsWeaklyLogMajorizedBy X Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isWeaklyLogMajorizedBy_of_unitary_conj h.posSemidef_left hU).trans h⟩
  have hX : X.PosSemidef :=
    unitary_conj_cancel (A := X) hU ▸ h.posSemidef_left.conjTranspose_mul_mul_same U
  exact (isWeaklyLogMajorizedBy_unitary_conj_symm hX hU).trans h

/-- Unitary conjugation on the right preserves `Matrix.IsWeaklyLogMajorizedBy`. -/
@[simp]
theorem isWeaklyLogMajorizedBy_unitary_conj_right_iff {X Y U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) :
    IsWeaklyLogMajorizedBy X (U * Y * Uᴴ) ↔ IsWeaklyLogMajorizedBy X Y := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.trans (isWeaklyLogMajorizedBy_unitary_conj_symm h.posSemidef_right hU)⟩
  have hY : Y.PosSemidef :=
    unitary_conj_cancel (A := Y) hU ▸ h.posSemidef_right.conjTranspose_mul_mul_same U
  exact h.trans (isWeaklyLogMajorizedBy_of_unitary_conj hY hU)

private lemma l2_opNorm_le_of_isWeaklyLogMajorizedBy {X Y : Matrix n n 𝕜}
    (h : IsWeaklyLogMajorizedBy X Y) : ‖X‖ ≤ ‖Y‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim X 0, Subsingleton.elim Y 0]
  · rw [h.posSemidef_left.l2_opNorm_eq_eigenvalues₀_zero,
      h.posSemidef_right.l2_opNorm_eq_eigenvalues₀_zero]
    have h1 := h.prod_eigenvalues₀_le 1
    have h0 (v : Fin (Fintype.card n) → ℝ) :
        (∏ j : Fin (Fintype.card n) with j.val < 1, v j) = v ⟨0, Fintype.card_pos⟩ :=
      Finset.prod_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n))
        (fun j hj hne ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact absurd (Fin.ext (Nat.lt_one_iff.mp hj)) hne)
        (fun hnot ↦ absurd (by simp) hnot)
    rwa [h0, h0] at h1

end WeakLogMajorization

/-! ### Tao's Block Eigenvalue Inequality -/

section TaoBlock

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Tao's block eigenvalue inequality**: if `M = [[A, X], [Xᴴ, B]]` is positive semidefinite,
then `2 * λ_j(|X|) ≤ λ_j(M)` for every `j : Fin (Fintype.card n)`. -/
theorem PosSemidef.two_mul_eigenvalues₀_abs_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : Fin (Fintype.card n)) :
    2 * (isHermitian_abs X).eigenvalues₀ j ≤
      hM.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_sum]) j) := by
  obtain ⟨U, hU, hUX⟩ := exists_unitary_mul_abs_eq X
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hUX' : Uᴴ * X = CFC.abs X := by
    nth_rw 1 [← hUX]
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hXU : Xᴴ * U = CFC.abs X := by
    calc Xᴴ * U = (Uᴴ * X)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (CFC.abs X)ᴴ := by rw [hUX']
      _ = CFC.abs X := (isHermitian_abs X).eq
  let c : 𝕜 := (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜)
  have hc_conj : star c = c := by simp [c]
  have hc_sq : c * c = (2 : 𝕜)⁻¹ := by
    have hr : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (((2 : ℝ)⁻¹ : ℝ) : 𝕜) = (2 : 𝕜)⁻¹ := by push_cast; rfl
    rw [← h2, ← hr]; simp [c]
  let J : Matrix (n ⊕ n) n 𝕜 := Matrix.fromRows (c • U) (c • (1 : Matrix n n 𝕜))
  let K : Matrix (n ⊕ n) n 𝕜 := Matrix.fromRows (c • U) ((-c) • (1 : Matrix n n 𝕜))
  have hJJ : Jᴴ * J = 1 := by
    simp only [J, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_smul,
      conjTranspose_one, hc_conj, fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hUU', Matrix.mul_one, hc_sq]
    ext i k; by_cases hik : i = k <;> simp [hik, Matrix.one_apply]
    norm_num
  have hquad (s : 𝕜) (hs : star s = s) :
      (Matrix.fromRows (c • U) (s • (1 : Matrix n n 𝕜)))ᴴ *
          Matrix.fromBlocks A X Xᴴ B * Matrix.fromRows (c • U) (s • (1 : Matrix n n 𝕜)) =
        (c * c) • (Uᴴ * A * U) + (c * s) • (Uᴴ * X + Xᴴ * U) + (s * s) • B := by
    rw [Matrix.mul_assoc, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_one, hc_conj, hs, fromBlocks_mul_fromRows,
      fromCols_mul_fromRows]
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, mul_comm s c]
    abel
  have hJ : Jᴴ * Matrix.fromBlocks A X Xᴴ B * J =
      (2 : 𝕜)⁻¹ • (Uᴴ * A * U) + (2 : 𝕜)⁻¹ • (Uᴴ * X + Xᴴ * U) + (2 : 𝕜)⁻¹ • B := by
    simpa only [J, hc_sq] using hquad c hc_conj
  have hK : Kᴴ * Matrix.fromBlocks A X Xᴴ B * K =
      (2 : 𝕜)⁻¹ • (Uᴴ * A * U) - (2 : 𝕜)⁻¹ • (Uᴴ * X + Xᴴ * U) + (2 : 𝕜)⁻¹ • B := by
    simpa only [K, mul_neg, neg_mul, neg_neg, neg_smul, ← sub_eq_add_neg, hc_sq] using
      hquad (-c) (by simp [hc_conj])
  have hdiff : Jᴴ * Matrix.fromBlocks A X Xᴴ B * J - (2 : ℝ) • CFC.abs X =
      Kᴴ * Matrix.fromBlocks A X Xᴴ B * K := by
    rw [hJ, hK, hUX', hXU, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      show ((2 : ℝ) : 𝕜) = (2 : 𝕜) from RCLike.ofReal_ofNat 2,
      show (2 : 𝕜) • CFC.abs X = (2 : 𝕜)⁻¹ • (CFC.abs X + CFC.abs X) +
        (2 : 𝕜)⁻¹ • (CFC.abs X + CFC.abs X) by
          rw [← add_smul, show (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ = 1 by norm_num, one_smul, two_smul]]
    abel
  have hle : (2 : ℝ) • CFC.abs X ≤ Jᴴ * Matrix.fromBlocks A X Xᴴ B * J := by
    rw [Matrix.le_iff, hdiff]
    exact hM.conjTranspose_mul_mul_same K
  have hJMJ_herm : (Jᴴ * Matrix.fromBlocks A X Xᴴ B * J).IsHermitian :=
    isHermitian_conjTranspose_mul_mul J hM.isHermitian
  have h2X_herm : ((2 : ℝ) • CFC.abs X).IsHermitian :=
    isHermitian_real_smul (isHermitian_abs X) 2
  have hmono : h2X_herm.eigenvalues₀ j ≤ hJMJ_herm.eigenvalues₀ j := by
    rw [← eigenvalues₀Ext_eq_eigenvalues₀ h2X_herm j.isLt,
      ← eigenvalues₀Ext_eq_eigenvalues₀ hJMJ_herm j.isLt]
    exact eigenvalues₀Ext_mono h2X_herm hJMJ_herm hle j.val
  have hsmul : h2X_herm.eigenvalues₀ j = 2 * (isHermitian_abs X).eigenvalues₀ j := by
    rw [← eigenvalues₀Ext_eq_eigenvalues₀ h2X_herm j.isLt,
      ← eigenvalues₀Ext_eq_eigenvalues₀ (isHermitian_abs X) j.isLt]
    exact eigenvalues₀Ext_smul_of_nonneg (CFC.abs X) (by norm_num) j.val
  have hinter := Interlaces.conjTranspose_mul_mul hM.isHermitian hJJ
  have hup := hinter.eigenvaluesInc_le j.rev
  rw [hJMJ_herm.eigenvaluesInc_rev_eq_eigenvalues₀, IsHermitian.eigenvaluesInc_def] at hup
  have hcast :
      (⟨j.rev.val + (Fintype.card (n ⊕ n) - Fintype.card n), by
        have := j.rev.isLt; rw [Fintype.card_sum]; omega⟩ :
        Fin (Fintype.card (n ⊕ n))).rev = Fin.castLE (by simp [Fintype.card_sum]) j := by
    ext; simp only [Fin.val_rev, Fin.val_castLE, Fintype.card_sum]; have := j.isLt; omega
  rw [hcast] at hup
  exact hsmul ▸ hmono.trans hup

/-- Zero-extended form of Tao's block eigenvalue inequality: if `M = [[A, X], [Xᴴ, B]]` is
positive semidefinite, then `2 * eigenvalues₀Ext (CFC.abs X) j ≤ eigenvalues₀Ext M j` for all
`j : ℕ`. -/
theorem PosSemidef.two_mul_eigenvalues₀Ext_abs_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : ℕ) :
    2 * eigenvalues₀Ext (CFC.abs X) j ≤ eigenvalues₀Ext (Matrix.fromBlocks A X Xᴴ B) j := by
  rcases lt_or_ge j (Fintype.card n) with hj | hj
  · have hjM : j < Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
    rw [eigenvalues₀Ext_eq_eigenvalues₀ (isHermitian_abs X) hj,
      eigenvalues₀Ext_eq_eigenvalues₀ hM.isHermitian hjM]
    exact hM.two_mul_eigenvalues₀_abs_le ⟨j, hj⟩
  · rw [eigenvalues₀Ext_of_le (CFC.abs X) hj, mul_zero]
    exact eigenvalues₀Ext_nonneg_of_posSemidef hM j

end TaoBlock

/-! ### Weyl Multiplicative and Horn Prefix-Product Inequalities -/

section HornMultiplicative

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanLin_sqrt_sq_eq_re_inner {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    (x : EuclideanSpace 𝕜 n) :
    ‖(CFC.sqrt M).toEuclideanLin x‖ ^ 2 = RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  have hsqrtH : (CFC.sqrt M).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hcomp : (CFC.sqrt M).toEuclideanLin ∘ₗ (CFC.sqrt M).toEuclideanLin = M.toEuclideanLin := by
    rw [← toLpLin_mul_same, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hinn : ⟪(CFC.sqrt M).toEuclideanLin x, (CFC.sqrt M).toEuclideanLin x⟫_𝕜 =
      ⟪M.toEuclideanLin x, x⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hsqrtH.eq,
      ← LinearMap.comp_apply, hcomp]
  rw [hinn]

/-- **Multiplicative Weyl inequality**: if `H, A, B` are positive semidefinite,
`W ∈ unitaryGroup n 𝕜`, and `H ≤ CFC.sqrt A * W * CFC.sqrt B`, then for all `j, k : ℕ`,
`eigenvalues₀Ext H (j + k) ^ 2 ≤ eigenvalues₀Ext A j * eigenvalues₀Ext B k`. -/
theorem PosSemidef.eigenvalues₀Ext_sq_le_of_le_sqrt_mul_unitary_mul_sqrt {H A B W : Matrix n n 𝕜}
    (hH : H.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef) (hW : W ∈ unitaryGroup n 𝕜)
    (hle : H ≤ CFC.sqrt A * W * CFC.sqrt B) (j k : ℕ) :
    eigenvalues₀Ext H (j + k) ^ 2 ≤ eigenvalues₀Ext A j * eigenvalues₀Ext B k := by
  rcases lt_or_ge (j + k) (Fintype.card n) with hjk | hjk
  · have hj : j < Fintype.card n := by omega
    have hk : k < Fintype.card n := by omega
    rw [eigenvalues₀Ext_eq_eigenvalues₀ hH.isHermitian hjk,
      eigenvalues₀Ext_eq_eigenvalues₀ hA.isHermitian hj,
      eigenvalues₀Ext_eq_eigenvalues₀ hB.isHermitian hk]
    have hH_sym := isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
    have hA_sym := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    have hB_sym := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    let U_H := (hH_sym.eigenvectorBasis finrank_euclideanSpace).spanIndices
      ↑(Finset.Iic (⟨j + k, hjk⟩ : Fin (Fintype.card n)))
    let V_A := (hA_sym.eigenvectorBasis finrank_euclideanSpace).spanIndices
      ↑(Finset.Ici (⟨j, hj⟩ : Fin (Fintype.card n)))
    let V_B := (hB_sym.eigenvectorBasis finrank_euclideanSpace).spanIndices
      ↑(Finset.Ici (⟨k, hk⟩ : Fin (Fintype.card n)))
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.inf_inf_ne_bot_of_finrank_lt (U := U_H) (V := V_A) (W := V_B) (by
        simp only [U_H, V_A, V_B, OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.card_Ici,
          finrank_euclideanSpace]
        omega))
    obtain ⟨⟨hxH, hxA⟩, hxB⟩ := hx
    have hH_low : hH.isHermitian.eigenvalues₀ ⟨j + k, hjk⟩ * ‖x‖ ^ 2 ≤
        RCLike.re ⟪H.toEuclideanLin x, x⟫_𝕜 :=
      hH_sym.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
        (fun _ hi ↦ hH.isHermitian.eigenvalues₀_antitone (by simpa using hi)) hxH
    have hA_up : ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 ≤
        hA.isHermitian.eigenvalues₀ ⟨j, hj⟩ * ‖x‖ ^ 2 := by
      rw [norm_toEuclideanLin_sqrt_sq_eq_re_inner hA x]
      exact hA_sym.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
        (fun _ hi ↦ hA.isHermitian.eigenvalues₀_antitone (by simpa using hi)) hxA
    have hB_up : ‖(CFC.sqrt B).toEuclideanLin x‖ ^ 2 ≤
        hB.isHermitian.eigenvalues₀ ⟨k, hk⟩ * ‖x‖ ^ 2 := by
      rw [norm_toEuclideanLin_sqrt_sq_eq_re_inner hB x]
      exact hB_sym.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
        (fun _ hi ↦ hB.isHermitian.eigenvalues₀_antitone (by simpa using hi)) hxB
    have hHC : RCLike.re ⟪H.toEuclideanLin x, x⟫_𝕜 ≤
        RCLike.re ⟪(CFC.sqrt A * W * CFC.sqrt B).toEuclideanLin x, x⟫_𝕜 :=
      re_inner_toEuclideanLin_le_of_le hle x
    have hW_norm : ‖(W * CFC.sqrt B).toEuclideanLin x‖ = ‖(CFC.sqrt B).toEuclideanLin x‖ := by
      have hcomp : (W * CFC.sqrt B).toEuclideanLin =
          W.toEuclideanLin ∘ₗ (CFC.sqrt B).toEuclideanLin :=
        toLpLin_mul_same (p := 2) W (CFC.sqrt B)
      have hact : W.toEuclideanLin ((CFC.sqrt B).toEuclideanLin x) =
          UnitaryGroup.toLinearIsometryEquiv ⟨W, hW⟩ ((CFC.sqrt B).toEuclideanLin x) := by
        rw [UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
      rw [hcomp, LinearMap.comp_apply, hact, LinearIsometryEquiv.norm_map]
    have hCS : RCLike.re ⟪(CFC.sqrt A * W * CFC.sqrt B).toEuclideanLin x, x⟫_𝕜 ≤
        ‖(CFC.sqrt B).toEuclideanLin x‖ * ‖(CFC.sqrt A).toEuclideanLin x‖ := by
      have hsqrtA : (CFC.sqrt A).IsHermitian :=
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
      have hcomp : (CFC.sqrt A * (W * CFC.sqrt B)).toEuclideanLin =
          (CFC.sqrt A).toEuclideanLin ∘ₗ (W * CFC.sqrt B).toEuclideanLin :=
        toLpLin_mul_same (p := 2) (CFC.sqrt A) (W * CFC.sqrt B)
      have heq : ⟪(CFC.sqrt A * W * CFC.sqrt B).toEuclideanLin x, x⟫_𝕜 =
          ⟪(W * CFC.sqrt B).toEuclideanLin x, (CFC.sqrt A).toEuclideanLin x⟫_𝕜 := by
        rw [Matrix.mul_assoc, hcomp, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right,
          ← toEuclideanLin_conjTranspose_eq_adjoint, hsqrtA.eq]
      rw [heq, ← hW_norm]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hmain := hH_low.trans (hHC.trans hCS)
    have hnn_lhs : 0 ≤ hH.isHermitian.eigenvalues₀ ⟨j + k, hjk⟩ * ‖x‖ ^ 2 :=
      mul_nonneg (hH.eigenvalues₀_nonneg _) (sq_nonneg _)
    have hsq_le :
        (hH.isHermitian.eigenvalues₀ ⟨j + k, hjk⟩) ^ 2 * (‖x‖ ^ 2) ^ 2 ≤
          (hA.isHermitian.eigenvalues₀ ⟨j, hj⟩ * hB.isHermitian.eigenvalues₀ ⟨k, hk⟩) *
            (‖x‖ ^ 2) ^ 2 := by
      calc (hH.isHermitian.eigenvalues₀ ⟨j + k, hjk⟩) ^ 2 * (‖x‖ ^ 2) ^ 2
          = (hH.isHermitian.eigenvalues₀ ⟨j + k, hjk⟩ * ‖x‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖(CFC.sqrt B).toEuclideanLin x‖ * ‖(CFC.sqrt A).toEuclideanLin x‖) ^ 2 :=
            pow_le_pow_left₀ hnn_lhs hmain 2
        _ = ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 * ‖(CFC.sqrt B).toEuclideanLin x‖ ^ 2 := by ring
        _ ≤ (hA.isHermitian.eigenvalues₀ ⟨j, hj⟩ * ‖x‖ ^ 2) *
              (hB.isHermitian.eigenvalues₀ ⟨k, hk⟩ * ‖x‖ ^ 2) :=
            mul_le_mul hA_up hB_up (sq_nonneg _)
              (mul_nonneg (hA.eigenvalues₀_nonneg _) (sq_nonneg _))
        _ = (hA.isHermitian.eigenvalues₀ ⟨j, hj⟩ * hB.isHermitian.eigenvalues₀ ⟨k, hk⟩) *
              (‖x‖ ^ 2) ^ 2 := by ring
    exact le_of_mul_le_mul_right hsq_le (by positivity)
  · rw [eigenvalues₀Ext_of_le H hjk, zero_pow two_ne_zero]
    exact mul_nonneg (eigenvalues₀Ext_nonneg_of_posSemidef hA j)
      (eigenvalues₀Ext_nonneg_of_posSemidef hB k)

/-- **Horn prefix-product inequality**: if `H, A, B` are positive semidefinite,
`W ∈ unitaryGroup n 𝕜`, and `H ≤ CFC.sqrt A * W * CFC.sqrt B`, then for all `k : ℕ`,
`(∏ j < k, λ_j(H))² ≤ (∏ j < k, λ_j(A)) * (∏ j < k, λ_j(B))`. -/
theorem PosSemidef.prod_eigenvalues₀_sq_le_of_le_sqrt_mul_unitary_mul_sqrt
    {H A B W : Matrix n n 𝕜} (hH : H.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hW : W ∈ unitaryGroup n 𝕜) (hle : H ≤ CFC.sqrt A * W * CFC.sqrt B) (k : ℕ) :
    (∏ j : Fin (Fintype.card n) with j.val < k, hH.isHermitian.eigenvalues₀ j) ^ 2 ≤
      (∏ j : Fin (Fintype.card n) with j.val < k, hA.isHermitian.eigenvalues₀ j) *
        (∏ j : Fin (Fintype.card n) with j.val < k, hB.isHermitian.eigenvalues₀ j) := by
  let C : Matrix n n 𝕜 := CFC.sqrt A * W * CFC.sqrt B
  have hC : C.PosSemidef := by
    have hsub : (C - H).PosSemidef := Matrix.le_iff.mp hle
    simpa only [sub_add_cancel] using hsub.add hH
  have hHC_prod :
      (∏ j : Fin (Fintype.card n) with j.val < k, hH.isHermitian.eigenvalues₀ j) ≤
        ∏ j : Fin (Fintype.card n) with j.val < k, hC.isHermitian.eigenvalues₀ j := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ hH.eigenvalues₀_nonneg j) fun j _ ↦ ?_
    rw [← eigenvalues₀Ext_eq_eigenvalues₀ hH.isHermitian j.isLt,
      ← eigenvalues₀Ext_eq_eigenvalues₀ hC.isHermitian j.isLt]
    exact eigenvalues₀Ext_mono hH.isHermitian hC.isHermitian hle j.val
  set k' : ℕ := min k (Fintype.card n)
  have hk' : k' ≤ Fintype.card n := min_le_right k (Fintype.card n)
  have hprod_sv : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef),
      (∏ j : Fin (Fintype.card n) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
        ∏ j ∈ Finset.range k', M.toEuclideanLin.singularValues j := fun {M} hM ↦ by
    refine Finset.prod_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hj).2 j.isLt))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk'⟩,
        by simp [lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _)], rfl⟩)
      (fun j _ ↦ (singularValues_toEuclideanLin_of_posSemidef hM j).symm)
  have hS_comp : toEuclideanCLM (𝕜 := 𝕜) C =
      toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) ∘L toEuclideanCLM (𝕜 := 𝕜) (W * CFC.sqrt B) := by
    ext x
    simp only [C, Matrix.mul_assoc, ContinuousLinearMap.comp_apply, toEuclideanCLM_apply]
    have hmul : (CFC.sqrt A * (W * CFC.sqrt B)).toEuclideanLin =
        (CFC.sqrt A).toEuclideanLin ∘ₗ (W * CFC.sqrt B).toEuclideanLin :=
      toLpLin_mul_same (p := 2) (CFC.sqrt A) (W * CFC.sqrt B)
    rw [hmul, LinearMap.comp_apply]
  have hhorn := ContinuousLinearMap.prod_singularValue_comp_le
    (toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A)) (toEuclideanCLM (𝕜 := 𝕜) (W * CFC.sqrt B)) k'
  rw [← hS_comp] at hhorn
  have hhorn_real :
      ∏ j ∈ Finset.range k', (C.toEuclideanLin).singularValues j ≤
        ∏ j ∈ Finset.range k',
          ((CFC.sqrt A).toEuclideanLin.singularValues j *
            (W * CFC.sqrt B).toEuclideanLin.singularValues j) := by
    have hhorn' :
        ∏ j ∈ Finset.range k', ((toEuclideanCLM (𝕜 := 𝕜) C).singularValue j : ℝ) ≤
          ∏ j ∈ Finset.range k',
            (((toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A)).singularValue j : ℝ) *
              ((toEuclideanCLM (𝕜 := 𝕜) (W * CFC.sqrt B)).singularValue j : ℝ)) := by
      exact_mod_cast hhorn
    simpa only [ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      coe_toEuclideanCLM_eq_toEuclideanLin] using hhorn'
  have hW_sv : (W * CFC.sqrt B).toEuclideanLin.singularValues =
      (CFC.sqrt B).toEuclideanLin.singularValues :=
    singularValues_toEuclideanLin_unitary_mul (CFC.sqrt B) ⟨W, hW⟩
  have hsqrt_sv : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef) {j : ℕ} (hj : j ∈ Finset.range k'),
      (CFC.sqrt M).toEuclideanLin.singularValues j =
        (hM.isHermitian.eigenvalues₀ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk'⟩) ^
          ((1 : ℝ) / 2) := fun {M} hM {j} hj ↦ by
    have hj_lt : j < Fintype.card n := lt_of_lt_of_le (Finset.mem_range.mp hj) hk'
    have hMsqrt : (CFC.sqrt M).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    rw [singularValues_toEuclideanLin_of_posSemidef hMsqrt ⟨j, hj_lt⟩,
      ← eigenvalues₀Ext_eq_eigenvalues₀ hMsqrt.isHermitian hj_lt, CFC.sqrt_eq_rpow (a := M),
      eigenvalues₀Ext_rpow hM (by norm_num : (0 : ℝ) < 1 / 2),
      eigenvalues₀Ext_eq_eigenvalues₀ hM.isHermitian hj_lt]
  have hsq :
      (∏ j : Fin (Fintype.card n) with j.val < k, hH.isHermitian.eigenvalues₀ j) ^ 2 ≤
        (∏ j ∈ Finset.range k',
          ((CFC.sqrt A).toEuclideanLin.singularValues j *
            (CFC.sqrt B).toEuclideanLin.singularValues j)) ^ 2 := by
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ hH.eigenvalues₀_nonneg j) ?_ 2
    refine hHC_prod.trans ?_
    rw [hprod_sv hC, ← hW_sv]
    exact hhorn_real
  refine hsq.trans_eq ?_
  rw [← Finset.prod_pow, hprod_sv hA, hprod_sv hB, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < Fintype.card n := lt_of_lt_of_le (Finset.mem_range.mp hj) hk'
  rw [hsqrt_sv hA hj, hsqrt_sv hB hj, mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (hA.eigenvalues₀_nonneg _), Real.sq_sqrt (hB.eigenvalues₀_nonneg _),
    singularValues_toEuclideanLin_of_posSemidef hA ⟨j, hj_lt⟩,
    singularValues_toEuclideanLin_of_posSemidef hB ⟨j, hj_lt⟩]

/-- **Multiplicative Weyl inequality for the matrix geometric mean**: if `H, A, B` are positive
semidefinite and `H ≤ posSemidefGeometricMean A B`, then for all `j, k : ℕ`,
`eigenvalues₀Ext H (j + k) ^ 2 ≤ eigenvalues₀Ext A j * eigenvalues₀Ext B k`. -/
theorem PosSemidef.eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean {H A B : Matrix n n 𝕜}
    (hH : H.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hle : H ≤ posSemidefGeometricMean A B) (j k : ℕ) :
    eigenvalues₀Ext H (j + k) ^ 2 ≤ eigenvalues₀Ext A j * eigenvalues₀Ext B k := by
  obtain ⟨W, hW, hW_eq⟩ := hA.exists_unitary_posSemidefGeometricMean_eq hB
  exact hH.eigenvalues₀Ext_sq_le_of_le_sqrt_mul_unitary_mul_sqrt hA hB hW (hW_eq ▸ hle) j k

/-- **Horn prefix-product inequality for the matrix geometric mean**: if `H, A, B` are positive
semidefinite and `H ≤ posSemidefGeometricMean A B`, then for all `k : ℕ`,
`(∏ j < k, λ_j(H))² ≤ (∏ j < k, λ_j(A)) * (∏ j < k, λ_j(B))`. -/
theorem PosSemidef.prod_eigenvalues₀_sq_le_of_le_posSemidefGeometricMean {H A B : Matrix n n 𝕜}
    (hH : H.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hle : H ≤ posSemidefGeometricMean A B) (k : ℕ) :
    (∏ j : Fin (Fintype.card n) with j.val < k, hH.isHermitian.eigenvalues₀ j) ^ 2 ≤
      (∏ j : Fin (Fintype.card n) with j.val < k, hA.isHermitian.eigenvalues₀ j) *
        (∏ j : Fin (Fintype.card n) with j.val < k, hB.isHermitian.eigenvalues₀ j) := by
  obtain ⟨W, hW, hW_eq⟩ := hA.exists_unitary_posSemidefGeometricMean_eq hB
  exact hH.prod_eigenvalues₀_sq_le_of_le_sqrt_mul_unitary_mul_sqrt hA hB hW (hW_eq ▸ hle) k

end HornMultiplicative

/-! ### Bhatia–Davis Norm Schwarz Inequality -/

section BhatiaDavisSchwarz

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma singularValues_rpow_eq_eigenvalues₀ {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {α : ℝ} (hα : 0 < α) (j : Fin (Fintype.card n)) :
    (M ^ α).toEuclideanLin.singularValues j = hM.isHermitian.eigenvalues₀ j ^ α := by
  have hMα : (M ^ α).PosSemidef := posSemidef_rpow M α
  rw [singularValues_toEuclideanLin_of_posSemidef hMα j,
    ← eigenvalues₀Ext_eq_eigenvalues₀ hMα.isHermitian j.isLt, eigenvalues₀Ext_rpow hM hα j.val,
    eigenvalues₀Ext_eq_eigenvalues₀ hM.isHermitian j.isLt]

private lemma kyFanSum_rpow_eq_prefixSum {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (M ^ α).toEuclideanLin.kyFanSum k =
      TauCeti.prefixSum k fun j : Fin (Fintype.card n) ↦ hM.isHermitian.eigenvalues₀ j ^ α := by
  rw [LinearMap.kyFanSum_def, TauCeti.prefixSum_def]
  rcases le_or_gt k (Fintype.card n) with hk | hk
  · refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_range.mp hj)
      (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
      (fun b hb ↦ ⟨b.val, Finset.mem_range.mpr (Finset.mem_filter.mp hb).2, Fin.eta b b.isLt⟩)
      (fun j hj ↦ singularValues_rpow_eq_eigenvalues₀ hM hα
        ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩)
  · have hfilter :
        (Finset.univ.filter fun j : Fin (Fintype.card n) ↦ j.val < k) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt.trans hk
    have hsub :
        (∑ i ∈ Finset.range (Fintype.card n), (M ^ α).toEuclideanLin.singularValues i) =
          ∑ i ∈ Finset.range k, (M ^ α).toEuclideanLin.singularValues i := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr hk.le) fun i _ hi ↦ ?_
      have him : Fintype.card n ≤ i := by
        simpa only [Finset.mem_range, not_lt] using hi
      exact (M ^ α).toEuclideanLin.singularValues_of_finrank_le
        (by rw [finrank_euclideanSpace]; exact him)
    rw [hfilter, ← hsub,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (M ^ α).toEuclideanLin.singularValues i)]
    exact Finset.sum_congr rfl fun j _ ↦ singularValues_rpow_eq_eigenvalues₀ hM hα j

private lemma sqrt_mul_le_half_weighted {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) :
    Real.sqrt (u * v) ≤ (1 / 2 : ℝ) * (t * u + t⁻¹ * v) := by
  have h2 := two_mul_le_add_sq (Real.sqrt (t * u)) (Real.sqrt (t⁻¹ * v))
  rw [Real.sq_sqrt (mul_nonneg ht.le hu), Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) hv),
    mul_assoc 2, ← Real.sqrt_mul (mul_nonneg ht.le hu),
    show (t * u) * (t⁻¹ * v) = (t * t⁻¹) * (u * v) by ring,
    mul_inv_cancel₀ ht.ne', one_mul] at h2
  linarith

private lemma sq_le_mul_of_forall_pos_le_half_weighted {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ t : ℝ, 0 < t → u ≤ (1 / 2 : ℝ) * (t * v + t⁻¹ * w)) :
    u ^ 2 ≤ v * w := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simpa using mul_nonneg hv hw
  have hzero {b : ℝ} (hb : 0 ≤ b)
      (hbnd : ∀ t : ℝ, 0 < t → u ≤ (1 / 2 : ℝ) * (t⁻¹ * b)) : False := by
    have h0 := hbnd ((b + 1) / u) (by positivity)
    have hdiv : b / (b + 1) ≤ 1 := div_le_one_of_le₀ (lt_add_one b).le (by positivity)
    have hlt : u / (b + 1) * b ≤ u := by
      calc u / (b + 1) * b = (b / (b + 1)) * u := by ring
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right hdiv hu_pos.le
        _ = u := one_mul u
    rw [inv_div] at h0; linarith
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · exact False.elim (hzero hw fun t ht ↦ by simpa using h t ht)
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · exact False.elim (hzero hv fun t ht ↦ by
      simpa [mul_comm, inv_inv] using h t⁻¹ (inv_pos.mpr ht))
  have hmul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      (Real.sqrt b / Real.sqrt a) * a = Real.sqrt a * Real.sqrt b := by
    rw [show (Real.sqrt b / Real.sqrt a) * a =
      (Real.sqrt b / Real.sqrt a) * (Real.sqrt a * Real.sqrt a) by rw [Real.mul_self_sqrt ha.le]]
    field_simp [(Real.sqrt_pos.mpr ha).ne']
  have h0 := h (Real.sqrt w / Real.sqrt v)
    (div_pos (Real.sqrt_pos.mpr hw_pos) (Real.sqrt_pos.mpr hv_pos))
  rw [hmul hv_pos hw_pos, inv_div, mul_comm (Real.sqrt v) (Real.sqrt w), hmul hw_pos hv_pos] at h0
  calc u ^ 2 ≤ (Real.sqrt v * Real.sqrt w) ^ 2 := pow_le_pow_left₀ hu (by linarith) 2
    _ = v * w := by rw [mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hw_pos.le]

/-- **Bhatia–Davis norm Schwarz inequality**: if `H, A, B` are positive semidefinite,
`W ∈ unitaryGroup n 𝕜`, and `H ≤ CFC.sqrt A * W * CFC.sqrt B`, then for every `α > 0` and every
unitarily invariant seminorm `N` on `EuclideanSpace 𝕜 n`,
`(N (H ^ α).toEuclideanLin) ^ 2 ≤ N (A ^ α).toEuclideanLin * N (B ^ α).toEuclideanLin`. -/
theorem PosSemidef.seminorm_rpow_sq_le_of_le_sqrt_mul_unitary_mul_sqrt
    {H A B W : Matrix n n 𝕜} (hH : H.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hW : W ∈ unitaryGroup n 𝕜) (hle : H ≤ CFC.sqrt A * W * CFC.sqrt B)
    {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    (N (H ^ α).toEuclideanLin) ^ 2 ≤
      N (A ^ α).toEuclideanLin * N (B ^ α).toEuclideanLin := by
  let d : Fin (Fintype.card n) → ℝ :=
    fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i)
  have hd_anti : Antitone d := fun i j hij ↦
    Real.sqrt_le_sqrt (mul_le_mul (hA.isHermitian.eigenvalues₀_antitone hij)
      (hB.isHermitian.eigenvalues₀_antitone hij) (hB.eigenvalues₀_nonneg j)
      (hA.eigenvalues₀_nonneg i))
  have hd_nonneg : 0 ≤ d := fun i ↦ Real.sqrt_nonneg _
  have hlog : TauCeti.IsLogMajorizedBy hH.isHermitian.eigenvalues₀ d := by
    refine TauCeti.isLogMajorizedBy_iff.mpr
      ⟨hH.isHermitian.eigenvalues₀_antitone, hd_anti, hH.eigenvalues₀_nonneg, hd_nonneg,
        fun k ↦ ?_⟩
    have hsq := hH.prod_eigenvalues₀_sq_le_of_le_sqrt_mul_unitary_mul_sqrt hA hB hW hle k
    have hd_sq :
        (∏ j : Fin (Fintype.card n) with j.val < k, d j) ^ 2 =
          (∏ j : Fin (Fintype.card n) with j.val < k, hA.isHermitian.eigenvalues₀ j) *
            (∏ j : Fin (Fintype.card n) with j.val < k, hB.isHermitian.eigenvalues₀ j) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦
        Real.sq_sqrt (mul_nonneg (hA.eigenvalues₀_nonneg j) (hB.eigenvalues₀_nonneg j))
    exact (sq_le_sq₀ (Finset.prod_nonneg fun j _ ↦ hH.eigenvalues₀_nonneg j)
      (Finset.prod_nonneg fun j _ ↦ hd_nonneg j)).mp (hd_sq ▸ hsq)
  let E := EuclideanSpace 𝕜 n
  let p : ℕ := min (Module.finrank 𝕜 E) (Module.finrank 𝕜 E)
  let e : Fin p ≃ Fin (Fintype.card n) := finCongr (by simp [p, E, finrank_euclideanSpace])
  let sH : Fin p → ℝ := fun i ↦ (H ^ α).toEuclideanLin.singularValues i
  let sA : Fin p → ℝ := fun i ↦ (A ^ α).toEuclideanLin.singularValues i
  let sB : Fin p → ℝ := fun i ↦ (B ^ α).toEuclideanLin.singularValues i
  have hs_eq : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef) (i : Fin p),
      (M ^ α).toEuclideanLin.singularValues i = hM.isHermitian.eigenvalues₀ (e i) ^ α :=
    fun hM i ↦ by simpa [e] using singularValues_rpow_eq_eigenvalues₀ hM hα (e i)
  have hpref_e : ∀ {g : Fin p → ℝ} {f : Fin (Fintype.card n) → ℝ},
      (∀ i : Fin p, g i = f (e i)) → ∀ k : ℕ,
        TauCeti.prefixSum k g = TauCeti.prefixSum k f := fun hgf k ↦ by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    exact Finset.sum_bij (fun i _ ↦ e i)
      (fun i hi ↦ by simpa [e] using hi) (fun _ _ _ _ h ↦ e.injective h)
      (fun b hb ↦ ⟨e.symm b, by simpa [e] using hb, e.apply_symm_apply b⟩) fun i _ ↦ hgf i
  refine sq_le_mul_of_forall_pos_le_half_weighted (apply_nonneg N _) (apply_nonneg N _)
    (apply_nonneg N _) fun t ht ↦ ?_
  let y : Fin p → ℝ := (t / 2 : ℝ) • sA + (t⁻¹ / 2 : ℝ) • sB
  have hpref_y (k : ℕ) : TauCeti.prefixSum k sH ≤ TauCeti.prefixSum k y := by
    have hpt (i : Fin (Fintype.card n)) :
        d i ^ α ≤ (t / 2 : ℝ) * hA.isHermitian.eigenvalues₀ i ^ α +
          (t⁻¹ / 2 : ℝ) * hB.isHermitian.eigenvalues₀ i ^ α := by
      have ha0 := hA.eigenvalues₀_nonneg i
      have hb0 := hB.eigenvalues₀_nonneg i
      have hd_eq : d i ^ α =
          Real.sqrt (hA.isHermitian.eigenvalues₀ i ^ α * hB.isHermitian.eigenvalues₀ i ^ α) := by
        rw [show d i = (hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i) ^
              ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
          ← Real.rpow_mul (mul_nonneg ha0 hb0), mul_comm ((1 : ℝ) / 2) α,
          Real.rpow_mul (mul_nonneg ha0 hb0), Real.mul_rpow ha0 hb0, Real.sqrt_eq_rpow]
      have hgm := sqrt_mul_le_half_weighted (Real.rpow_nonneg ha0 α) (Real.rpow_nonneg hb0 α) ht
      linarith
    rw [hpref_e (f := fun j ↦ hH.isHermitian.eigenvalues₀ j ^ α) (hs_eq hH) k,
      hpref_e (f := fun j ↦ (t / 2 : ℝ) * hA.isHermitian.eigenvalues₀ j ^ α +
        (t⁻¹ / 2 : ℝ) * hB.isHermitian.eigenvalues₀ j ^ α)
        (fun i ↦ by dsimp [y, sA, sB]; rw [hs_eq hA i, hs_eq hB i]) k]
    refine (hlog.prefixSum_rpow_le hα k).trans ?_
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    exact Finset.sum_le_sum fun i _ ↦ hpt i
  have hgauge := N.isSymmetricGauge_gauge.apply_le_of_prefixSum_le
    (fun _ _ hij ↦ (H ^ α).toEuclideanLin.singularValues_antitone hij)
    (fun i ↦ (H ^ α).toEuclideanLin.singularValues_nonneg i) hpref_y
  rw [N.map_eq_gauge_singularValues (H ^ α).toEuclideanLin,
    N.map_eq_gauge_singularValues (A ^ α).toEuclideanLin,
    N.map_eq_gauge_singularValues (B ^ α).toEuclideanLin]
  change N.gauge sH ≤ (1 / 2 : ℝ) * (t * N.gauge sA + t⁻¹ * N.gauge sB)
  calc N.gauge sH ≤ N.gauge y := hgauge
    _ ≤ N.gauge ((t / 2 : ℝ) • sA) + N.gauge ((t⁻¹ / 2 : ℝ) • sB) := map_add_le_add N.gauge _ _
    _ = ‖(t / 2 : ℝ)‖ * N.gauge sA + ‖(t⁻¹ / 2 : ℝ)‖ * N.gauge sB := by
        rw [map_smul_eq_mul N.gauge, map_smul_eq_mul N.gauge]
    _ = (1 / 2 : ℝ) * (t * N.gauge sA + t⁻¹ * N.gauge sB) := by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; ring

/-- **Bhatia–Davis norm Schwarz inequality for the matrix geometric mean**: if `H, A, B` are
positive semidefinite and `H ≤ posSemidefGeometricMean A B`, then for every `α > 0` and every
unitarily invariant seminorm `N` on `EuclideanSpace 𝕜 n`,
`(N (H ^ α).toEuclideanLin) ^ 2 ≤ N (A ^ α).toEuclideanLin * N (B ^ α).toEuclideanLin`. -/
theorem PosSemidef.seminorm_rpow_sq_le_of_le_posSemidefGeometricMean {H A B : Matrix n n 𝕜}
    (hH : H.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hle : H ≤ posSemidefGeometricMean A B) {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    (N (H ^ α).toEuclideanLin) ^ 2 ≤
      N (A ^ α).toEuclideanLin * N (B ^ α).toEuclideanLin := by
  obtain ⟨W, hW, hW_eq⟩ := hA.exists_unitary_posSemidefGeometricMean_eq hB
  exact hH.seminorm_rpow_sq_le_of_le_sqrt_mul_unitary_mul_sqrt hA hB hW (hW_eq ▸ hle) hα N

end BhatiaDavisSchwarz

/-! ### Weak Log-Majorization Seminorm Criterion and Normalized Trace Limit -/

section SeminormCriterionAndTraceLimit

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma tendsto_powerMean_nhdsGT_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    Tendsto (fun α : ℝ ↦ ((s.card : ℝ)⁻¹ * ∑ i ∈ s, c i ^ α) ^ (1 / α)) (𝓝[>] 0)
      (𝓝 ((∏ i ∈ s, c i) ^ (1 / (s.card : ℝ)))) := by
  classical
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  by_cases hpos : ∀ i ∈ s, 0 < c i
  · let g : ℝ → ℝ := fun α ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, c i ^ α
    have hg_pos (α : ℝ) : 0 < g α := mul_pos (inv_pos.mpr hs_pos)
      (Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hpos i hi) α) hs)
    have hg_zero : g 0 = 1 := by simp [g, inv_mul_cancel₀ hs_pos.ne']
    have hderiv_term (i : ι) (hi : i ∈ s) :
        HasDerivAt (fun α : ℝ ↦ c i ^ α) (Real.log (c i)) 0 := by
      have hfun : (fun α : ℝ ↦ c i ^ α) = fun α : ℝ ↦ Real.exp (Real.log (c i) * α) :=
        funext fun α ↦ Real.rpow_def_of_pos (hpos i hi) α
      rw [hfun]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (c i))).exp
    have hg_deriv : HasDerivAt g ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (c i)) 0 :=
      (HasDerivAt.fun_sum fun i hi ↦ hderiv_term i hi).const_mul (s.card : ℝ)⁻¹
    have hlog_deriv :
        HasDerivAt (fun α : ℝ ↦ Real.log (g α))
          ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (c i)) 0 := by
      simpa [hg_zero] using hg_deriv.log (by rw [hg_zero]; exact one_ne_zero)
    have hlog_lim :
        Tendsto (fun α : ℝ ↦ Real.log (g α) * (1 / α)) (𝓝[>] 0)
          (𝓝 ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (c i))) := by
      refine hlog_deriv.tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α _; simp [hg_zero, mul_comm, div_eq_mul_inv]
    have hrhs : Real.exp ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (c i)) =
        (∏ i ∈ s, c i) ^ (1 / (s.card : ℝ)) := by
      rw [← Real.log_prod fun i hi ↦ (hpos i hi).ne', mul_comm, ← one_div,
        ← Real.rpow_def_of_pos (Finset.prod_pos hpos)]
    refine (hrhs ▸ (Real.continuous_exp.tendsto _).comp hlog_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    exact (Real.rpow_def_of_pos (hg_pos α) (1 / α)).symm
  · push Not at hpos
    obtain ⟨i₀, hi₀, hci₀⟩ := hpos
    have hci₀_eq : c i₀ = 0 := le_antisymm hci₀ (hc i₀ hi₀)
    rw [Finset.prod_eq_zero hi₀ hci₀_eq, Real.zero_rpow (one_div_pos.mpr hs_pos).ne']
    let M : ℝ := max (s.sup' hs c) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let q : ℝ := (s.card - 1 : ℕ) / (s.card : ℝ)
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt_one : q < 1 :=
      (div_lt_one hs_pos).mpr (by exact_mod_cast Nat.sub_lt hs.card_pos zero_lt_one)
    have hlim_q : Tendsto (fun α : ℝ ↦ q ^ (1 / α) * M) (𝓝[>] 0) (𝓝 0) := by
      rcases eq_or_lt_of_le hq_nonneg with hq0 | _
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        rw [← hq0, Real.zero_rpow (one_div_pos.mpr hα).ne', zero_mul]
      · have hinv : Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[>] 0) atTop := by
          simpa only [one_div] using tendsto_inv_nhdsGT_zero
        simpa using ((tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq_lt_one).comp
          hinv).mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_q ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with α _
      exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hs_pos.le)
        (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hc i hi) α)) _
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hsum_le : ∑ i ∈ s, c i ^ α ≤ ((s.card - 1 : ℕ) : ℝ) * M ^ α := by
        rw [← Finset.add_sum_erase s (fun i ↦ c i ^ α) hi₀, hci₀_eq, Real.zero_rpow hα.ne',
          zero_add]
        calc ∑ i ∈ s.erase i₀, c i ^ α
            ≤ ∑ _i ∈ s.erase i₀, M ^ α := Finset.sum_le_sum fun i hi ↦
              Real.rpow_le_rpow (hc i (Finset.mem_of_mem_erase hi))
                ((Finset.le_sup' c (Finset.mem_of_mem_erase hi)).trans (le_max_left _ _)) hα.le
          _ = ((s.card - 1 : ℕ) : ℝ) * M ^ α := by simp [Finset.card_erase_of_mem hi₀]
      have hbase_le : (s.card : ℝ)⁻¹ * ∑ i ∈ s, c i ^ α ≤ q * M ^ α :=
        (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hs_pos.le)).trans_eq (by
          simp only [q, div_eq_mul_inv]; ring)
      calc ((s.card : ℝ)⁻¹ * ∑ i ∈ s, c i ^ α) ^ (1 / α)
          ≤ (q * M ^ α) ^ (1 / α) := Real.rpow_le_rpow
            (mul_nonneg (inv_nonneg.mpr hs_pos.le)
              (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hc i hi) α))
            hbase_le (one_div_pos.mpr hα).le
        _ = q ^ (1 / α) * M := by
            rw [Real.mul_rpow hq_nonneg (Real.rpow_nonneg hM_pos.le α),
              ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- **Unitarily invariant seminorm criterion for weak log-majorization**:
`X` is weakly log-majorized by `Y` if and only if both are positive semidefinite and
`N (X ^ α).toEuclideanLin ≤ N (Y ^ α).toEuclideanLin` for every `α > 0` and every unitarily
invariant seminorm `N` on `EuclideanSpace 𝕜 n`. -/
theorem isWeaklyLogMajorizedBy_iff_forall_seminorm_rpow_le {X Y : Matrix n n 𝕜} :
    IsWeaklyLogMajorizedBy X Y ↔
      X.PosSemidef ∧ Y.PosSemidef ∧
        ∀ (α : ℝ), 0 < α →
          ∀ N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n),
            N (X ^ α).toEuclideanLin ≤ N (Y ^ α).toEuclideanLin := by
  constructor
  · intro h
    refine ⟨h.posSemidef_left, h.posSemidef_right, fun α hα N ↦ ?_⟩
    refine N.map_le_of_kyFanSum_le fun k ↦ ?_
    rw [kyFanSum_rpow_eq_prefixSum h.posSemidef_left hα k,
      kyFanSum_rpow_eq_prefixSum h.posSemidef_right hα k]
    exact h.eigenvalues₀_isLogMajorizedBy.prefixSum_rpow_le hα k
  · rintro ⟨hX, hY, hN⟩
    refine ⟨hX, hY, TauCeti.isLogMajorizedBy_iff.mpr
      ⟨hX.isHermitian.eigenvalues₀_antitone, hY.isHermitian.eigenvalues₀_antitone,
        hX.eigenvalues₀_nonneg, hY.eigenvalues₀_nonneg, fun k ↦ ?_⟩⟩
    let k' : ℕ := min k (Fintype.card n)
    have hfilter_eq :
        (Finset.univ.filter fun j : Fin (Fintype.card n) ↦ j.val < k) =
          Finset.univ.filter fun j : Fin (Fintype.card n) ↦ j.val < k' := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k', lt_min_iff]
      exact ⟨fun hj ↦ ⟨hj, j.isLt⟩, fun hj ↦ hj.1⟩
    rw [hfilter_eq]
    rcases Nat.eq_zero_or_pos k' with hk'0 | hk'_pos
    · simp [hk'0]
    · let s : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun j ↦ j.val < k'
      have hs_card : s.card = k' := by
        rw [Fin.card_filter_val_lt, min_eq_right (min_le_right k (Fintype.card n))]
      have hs_ne : s.Nonempty := Finset.card_pos.mp (hs_card ▸ hk'_pos)
      have hle_ev :
          ∀ᶠ α : ℝ in 𝓝[>] 0,
            ((s.card : ℝ)⁻¹ * ∑ j ∈ s, hX.isHermitian.eigenvalues₀ j ^ α) ^ (1 / α) ≤
              ((s.card : ℝ)⁻¹ * ∑ j ∈ s, hY.isHermitian.eigenvalues₀ j ^ α) ^ (1 / α) := by
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        have hky := hN α hα (TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜
          (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n) k')
        rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply,
          TauCeti.UnitarilyInvariantSeminorm.kyFan_apply,
          kyFanSum_rpow_eq_prefixSum hX hα k', kyFanSum_rpow_eq_prefixSum hY hα k',
          TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hky
        exact Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
            Real.rpow_nonneg (hX.eigenvalues₀_nonneg j) α))
          (mul_le_mul_of_nonneg_left hky (by positivity)) (one_div_pos.mpr hα).le
      have hprod_rpow := le_of_tendsto_of_tendsto
        (tendsto_powerMean_nhdsGT_zero hs_ne fun j _ ↦ hX.eigenvalues₀_nonneg j)
        (tendsto_powerMean_nhdsGT_zero hs_ne fun j _ ↦ hY.eigenvalues₀_nonneg j) hle_ev
      have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (hs_card ▸ hk'_pos)
      have hrhs := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg
          fun j _ ↦ hX.eigenvalues₀_nonneg j) _) hprod_rpow hsc_pos.le
      rwa [← Real.rpow_mul (Finset.prod_nonneg fun j _ ↦ hX.eigenvalues₀_nonneg j),
        ← Real.rpow_mul (Finset.prod_nonneg fun j _ ↦ hY.eigenvalues₀_nonneg j),
        one_div_mul_cancel hsc_pos.ne', Real.rpow_one, Real.rpow_one] at hrhs

/-- **Normalized trace limit to determinant**: for a positive semidefinite matrix `X` on a nonempty
index type `n`, `((Fintype.card n)⁻¹ * RCLike.re (X ^ α).trace) ^ (1 / α)` converges to
`(RCLike.re X.det) ^ (1 / Fintype.card n)` as `α → 0⁺`. -/
theorem PosSemidef.tendsto_normalized_trace_rpow_det [Nonempty n] {X : Matrix n n 𝕜}
    (hX : X.PosSemidef) :
    Tendsto (fun α : ℝ ↦ ((Fintype.card n : ℝ)⁻¹ * RCLike.re (X ^ α).trace) ^ (1 / α))
      (𝓝[>] 0) (𝓝 ((RCLike.re X.det) ^ (1 / (Fintype.card n : ℝ)))) := by
  have hdet : RCLike.re X.det = ∏ i : n, hX.isHermitian.eigenvalues i := by
    rw [hX.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  have htr (α : ℝ) : RCLike.re (X ^ α).trace = ∑ i : n, hX.isHermitian.eigenvalues i ^ α := by
    rw [CFC.rpow_eq_cfc_real hX.nonneg, hX.isHermitian.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]
  rw [hdet]
  simpa only [Finset.card_univ, htr] using
    tendsto_powerMean_nhdsGT_zero Finset.univ_nonempty (fun i _ ↦ hX.eigenvalues_nonneg i)

end SeminormCriterionAndTraceLimit

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isWeaklyLogMajorizedBy_fin_two_of_norm_det {A B : Matrix (Fin 2) (Fin 2) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hnorm : ‖A‖ ≤ ‖B‖) (hdet : RCLike.re A.det ≤ RCLike.re B.det) :
    IsWeaklyLogMajorizedBy A B := by
  refine ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
      hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg, fun k ↦ ?_⟩⟩
  have hprod_one (M : Matrix (Fin 2) (Fin 2) 𝕜) (hM : M.PosSemidef) :
      (∏ j : Fin (Fintype.card (Fin 2)) with j.val < 1, hM.isHermitian.eigenvalues₀ j) =
        ‖M‖ := by
    rw [hM.l2_opNorm_eq_eigenvalues₀_zero]
    exact Finset.prod_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 2)))
      (fun j hj hne ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact absurd (Fin.ext (Nat.lt_one_iff.mp hj)) hne)
      (fun hnot ↦ absurd (by simp) hnot)
  have hprod_full (M : Matrix (Fin 2) (Fin 2) 𝕜) (hM : M.PosSemidef) :
      (∏ j : Fin (Fintype.card (Fin 2)), hM.isHermitian.eigenvalues₀ j) = RCLike.re M.det := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _
      fun i ↦ (hM.isHermitian.eigenvalues_apply_equivOfCardEq i).symm
  have hfilt (m : ℕ) (hm : 2 ≤ m) :
      (Finset.univ.filter fun j : Fin (Fintype.card (Fin 2)) ↦ j.val < m) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ by have := j.isLt; simp at this; omega
  rcases k with _ | _ | k
  · simp
  · rw [hprod_one A hA, hprod_one B hB]; exact hnorm
  · rw [hfilt (k + 2) (by omega), hprod_full A hA, hprod_full B hB]
    exact hdet

private lemma l2_opNorm_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ‖diagonal ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)]‖ = a := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [abs_of_nonneg, ha, hb, hba]
  · simpa [abs_of_nonneg ha] using norm_le_pi_norm ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)] 0

private lemma posSemidef_diagonal_ofReal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)]).PosSemidef :=
  PosSemidef.diagonal fun i ↦
    RCLike.nonneg_iff.mpr ⟨by fin_cases i <;> simp [ha, hb], by fin_cases i <;> simp⟩

/-- Non-vacuity and separation witness for weak log-majorization on `Fin 2`:
`diag(1, 1) ≺_{wlog} diag(2, 1)` holds while `¬ IsLogMajorizedBy (diag(1, 1)) (diag(2, 1))`
(since determinants differ: `1 ≠ 2`), and `diag(1, 0)` is not weakly log-majorized by
`diag(1/2, 1/2)` despite equal trace. -/
theorem exists_isWeaklyLogMajorizedBy_not_isLogMajorizedBy_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 1]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 1]
    let C : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
    let D : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 / 2 : 𝕜), (1 / 2 : 𝕜)]
    IsWeaklyLogMajorizedBy A B ∧ ¬ IsLogMajorizedBy A B ∧
      RCLike.re C.trace = RCLike.re D.trace ∧ ¬ IsWeaklyLogMajorizedBy C D := by
  intro A B C D
  have hA_eq : A = diagonal ![((1 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_eq : B = diagonal ![((2 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, RCLike.ofReal_ofNat]
  have hC_eq : C = diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hD_eq : D = diagonal ![((1 / 2 : ℝ) : 𝕜), ((1 / 2 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> push_cast <;> simp [D]
  have hA : A.PosSemidef := hA_eq ▸ posSemidef_diagonal_ofReal_fin_two zero_le_one zero_le_one
  have hB : B.PosSemidef := hB_eq ▸ posSemidef_diagonal_ofReal_fin_two (by norm_num) zero_le_one
  have hC : C.PosSemidef := hC_eq ▸ posSemidef_diagonal_ofReal_fin_two zero_le_one le_rfl
  have hD : D.PosSemidef := hD_eq ▸ posSemidef_diagonal_ofReal_fin_two (by norm_num) (by norm_num)
  have hnA : ‖A‖ = 1 := by
    rw [hA_eq]; exact l2_opNorm_diagonal_fin_two (𝕜 := 𝕜) zero_le_one zero_le_one le_rfl
  have hnB : ‖B‖ = 2 := by
    rw [hB_eq]; exact l2_opNorm_diagonal_fin_two (𝕜 := 𝕜) (by norm_num) zero_le_one (by norm_num)
  have hnC : ‖C‖ = 1 := by
    rw [hC_eq]; exact l2_opNorm_diagonal_fin_two (𝕜 := 𝕜) zero_le_one le_rfl zero_le_one
  have hnD : ‖D‖ = 1 / 2 := by
    rw [hD_eq]; exact l2_opNorm_diagonal_fin_two (𝕜 := 𝕜) (by norm_num) (by norm_num) le_rfl
  have hdetA : RCLike.re A.det = 1 := by simp [A, det_diagonal, Fin.prod_univ_two]
  have hdetB : RCLike.re B.det = 2 := by simp [B, det_diagonal, Fin.prod_univ_two]
  have hAB : IsWeaklyLogMajorizedBy A B :=
    isWeaklyLogMajorizedBy_fin_two_of_norm_det hA hB (by linarith [hnA, hnB])
      (by linarith [hdetA, hdetB])
  have hnotLog : ¬ IsLogMajorizedBy A B := fun h ↦ by
    have hdet := congrArg RCLike.re h.det_eq
    linarith [hdetA, hdetB]
  have htr : RCLike.re C.trace = RCLike.re D.trace := by
    simp only [C, D, trace, diag, Fin.sum_univ_two, diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, RCLike.one_re, add_zero]
    rw [show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.ofReal_re]
    norm_num
  have hnotWLog : ¬ IsWeaklyLogMajorizedBy C D := fun h ↦ by
    have hle := l2_opNorm_le_of_isWeaklyLogMajorizedBy h
    linarith [hnC, hnD]
  exact ⟨hAB, hnotLog, htr, hnotWLog⟩

/-- Concrete rank-one `Fin 2` equality witness for Tao's block eigenvalue inequality:
`M = [[E₀₀, E₀₁], [E₁₀, E₁₁]]` is positive semidefinite and satisfies
`2 * eigenvalues₀Ext (CFC.abs E₀₁) 0 = eigenvalues₀Ext M 0 = 2`. -/
theorem exists_tao_block_equality_fin_two :
    let E00 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 0 1
    let E01 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 1 1
    let E10 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 1 0 1
    let E11 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 1 1 1
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := Matrix.fromBlocks E00 E01 E10 E11
    M.PosSemidef ∧
      2 * eigenvalues₀Ext (CFC.abs E01) 0 = eigenvalues₀Ext M 0 ∧
        eigenvalues₀Ext M 0 = 2 := by
  intro E00 E01 E10 E11 M
  let v : Matrix (Fin 2 ⊕ Fin 2) Unit 𝕜 := Matrix.of fun i _ ↦ Sum.elim ![1, 0] ![0, 1] i
  have hM_fac : M = v * vᴴ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M, E00, E01, E10, E11, v, Matrix.mul_apply, Matrix.single]
  have hM_psd : M.PosSemidef := hM_fac ▸ posSemidef_self_mul_conjTranspose v
  have hE10 : E10 = E01ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E10, E01, Matrix.single]
  have hM_eq : M = Matrix.fromBlocks E00 E01 E01ᴴ E11 := by rw [← hE10]
  have hE01_sq : (diagonal ![0, (1 : 𝕜)]) * (diagonal ![0, (1 : 𝕜)]) = E01ᴴ * E01 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  have hdiag_psd : (diagonal ![0, (1 : 𝕜)] : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have habs_eq : CFC.abs E01 = diagonal ![0, (1 : 𝕜)] :=
    (hdiag_psd.eq_abs_of_mul_self_eq hE01_sq).symm
  have habs_eig : eigenvalues₀Ext (CFC.abs E01) 0 = 1 := by
    rw [eigenvalues₀Ext_eq_eigenvalues₀ (isHermitian_abs E01)
        (by decide : 0 < Fintype.card (Fin 2)),
      ← (posSemidef_abs E01).l2_opNorm_eq_eigenvalues₀_zero, habs_eq, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm ![0, (1 : 𝕜)] 1)
  have hlow : 2 ≤ eigenvalues₀Ext M 0 := by
    have htao := (hM_eq ▸ hM_psd).two_mul_eigenvalues₀Ext_abs_le 0
    rw [← hM_eq, habs_eig, mul_one] at htao
    exact htao
  have hup : eigenvalues₀Ext M 0 ≤ 2 := by
    rw [eigenvalues₀Ext_eq_eigenvalues₀ hM_psd.isHermitian
      (by decide : 0 < Fintype.card (Fin 2 ⊕ Fin 2))]
    have hle_sum :
        hM_psd.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ≤
          ∑ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)), hM_psd.isHermitian.eigenvalues₀ i :=
      Finset.single_le_sum (fun i _ ↦ hM_psd.eigenvalues₀_nonneg i) (Finset.mem_univ _)
    have htr :
        ∑ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)), hM_psd.isHermitian.eigenvalues₀ i =
          RCLike.re M.trace := by
      rw [hM_psd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp only [RCLike.ofReal_re]
      exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _
        fun i ↦ (hM_psd.isHermitian.eigenvalues_apply_equivOfCardEq i).symm
    have hMtr : RCLike.re M.trace = 2 := by
      simp only [M, E00, E11, Matrix.trace, Matrix.fromBlocks, Matrix.diag, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.of_apply]
      norm_num
    linarith
  have hMeig : eigenvalues₀Ext M 0 = 2 := le_antisymm hup hlow
  exact ⟨hM_psd, by rw [habs_eig, hMeig]; norm_num, hMeig⟩

end Witnesses

end Matrix
