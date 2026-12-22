/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.SymmetricFactorization.JordanFactors

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Real Jordan Normal Form Theorem

This module defines real Jordan block specifications (`PaperLib.Matrix.RealJordanBlock`),
flattened real Jordan normal matrices (`PaperLib.Matrix.realJordanMatrix`), and proves the
**Real Jordan Normal Form Theorem** (`PaperLib.Matrix.exists_isSimilar_realJordanMatrix`) for
arbitrary real square matrices:

1. **Real Jordan block specifications (`PaperLib.Matrix.RealJordanBlock`)**: an inductive
   specification with constructors `real (size : ℕ) (eigenvalue : ℝ)` and
   `complexPair (halfSize : ℕ) (re im : ℝ)`, together with `@[simp]` dimension (`dim`), matrix
   realization (`toMatrix`), symmetric Hankel factors (`leftFactor`, `rightFactor`), properness
   predicate (`IsProper`), symmetry of both factors, the factorization
   `s.leftFactor * s.rightFactor = s.toMatrix`, and invertibility of both factors whenever
   `s.toMatrix` is a unit and `s.IsProper`.
2. **Flattened real Jordan matrices (`PaperLib.Matrix.realJordanMatrix`)**: block-diagonal assembly
   via `Matrix.sigmaBlockDiag`, entrywise and blockwise evaluation lemmas, single-block (`p = 1`)
   reduction, block-permutation similarity, and symmetric two-factor decomposition.
3. **Existence of the real Jordan normal form
   (`PaperLib.Matrix.exists_isSimilar_realJordanMatrix`)**: complexifying
   `B : Matrix (Fin n) (Fin n) ℝ` via `Complex.ofRealHom`, using entrywise complex conjugation
   symmetry `v ∈ maxGenEigenspace f_ℂ μ ↔ star v ∈ maxGenEigenspace f_ℂ (star μ)` to group
   generalized eigenspaces into real eigenvalues `lam : ℝ` and upper-half-plane pairs
   `μ = a + b * I` (`0 < b`), extracting real Jordan bases on each invariant subspace via
   `Module.End.exists_jordanChainBasis`, and assembling the global similarity transformation.

## Main definitions

* `PaperLib.Matrix.RealJordanBlock`, `PaperLib.Matrix.RealJordanBlock.dim`,
  `PaperLib.Matrix.RealJordanBlock.toMatrix`, `PaperLib.Matrix.RealJordanBlock.leftFactor`,
  `PaperLib.Matrix.RealJordanBlock.rightFactor`, `PaperLib.Matrix.RealJordanBlock.IsProper`.
* `PaperLib.Matrix.realJordanMatrix`: flattened block-diagonal real Jordan normal matrix.

## Main results

* `PaperLib.Matrix.RealJordanBlock.isSymm_leftFactor`,
  `PaperLib.Matrix.RealJordanBlock.isSymm_rightFactor`,
  `PaperLib.Matrix.RealJordanBlock.leftFactor_mul_rightFactor`,
  `PaperLib.Matrix.RealJordanBlock.isUnit_factors_of_isUnit`.
* `PaperLib.Matrix.realJordanMatrix_def`, `PaperLib.Matrix.realJordanMatrix_apply`,
  `PaperLib.Matrix.realJordanMatrix_apply_same`, `PaperLib.Matrix.realJordanMatrix_apply_ne`,
  `PaperLib.Matrix.realJordanMatrix_fin_one`,
  `PaperLib.Matrix.upperJordanBlock_eq_realJordanMatrix`,
  `PaperLib.Matrix.realComplexJordanBlock_eq_realJordanMatrix`,
  `PaperLib.Matrix.isSimilar_realJordanMatrix_equiv`,
  `PaperLib.Matrix.exists_isSymm_mul_isSymm_realJordanMatrix`.
* `PaperLib.Matrix.exists_isSimilar_realJordanMatrix`,
  `PaperLib.Matrix.exists_isSymm_mul_isSymm_of_realJordan`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 3.4 (DOI `10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`).
* I. Gohberg, P. Lancaster, and L. Rodman, *Indefinite Linear Algebra and Applications*,
  Birkhäuser, 2005, Chapter 12 (DOI `10.1007/b137517`).
* Andy Wathen, *On complex eigenvalues of a real nonsymmetric matrix*, arXiv:2503.18501 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix (IsSimilar IsSymm isSimilar_sigmaBlockDiag_equiv isUnit_reversal sigmaBlockDiag
  sigmaBlockDiag_apply sigmaBlockDiag_apply_ne sigmaBlockDiag_apply_same sigmaBlockDiag_fin_one
  sigmaBlockDiag_mul sigmaBlockDiag_one transpose_apply transpose_mul transpose_transpose
  upperJordanBlock upperJordanBlock_apply)

/-! ### 1. Real Jordan block specifications and symmetric factor API -/

section RealJordanBlock

/-- Specification of an elementary block in a real Jordan normal form: either a real upper
Jordan block `real r μ` of size `r × r` with real eigenvalue `μ`, or a real complex-conjugate
Jordan block `complexPair l a b` of size `(2 * l) × (2 * l)` corresponding to `a ± b * I`. -/
inductive RealJordanBlock : Type
  /-- A real `size × size` upper Jordan block with real eigenvalue `eigenvalue`. -/
  | real (size : ℕ) (eigenvalue : ℝ)
  /-- A `(2 * halfSize) × (2 * halfSize)` real block for the complex conjugate pair
  `re ± im * I`. -/
  | complexPair (halfSize : ℕ) (re im : ℝ)

namespace RealJordanBlock

/-- Dimension of the square matrix specified by `s : PaperLib.Matrix.RealJordanBlock`. -/
@[expose, simp]
def dim : RealJordanBlock → ℕ
  | .real r _ => r
  | .complexPair l _ _ => 2 * l

/-- Real matrix realization of `s : PaperLib.Matrix.RealJordanBlock`. -/
@[expose, simp]
def toMatrix : (s : RealJordanBlock) → Matrix (Fin s.dim) (Fin s.dim) ℝ
  | .real r μ => _root_.Matrix.upperJordanBlock r μ
  | .complexPair l a b => realComplexJordanBlock l a b

/-- Left symmetric reversal factor `PaperLib.Matrix.reversal s.dim ℝ` of `s`. -/
@[expose, simp]
def leftFactor (s : RealJordanBlock) : Matrix (Fin s.dim) (Fin s.dim) ℝ :=
  reversal s.dim ℝ

/-- Right symmetric Hankel factor of `s`: `PaperLib.Matrix.symJordanFactor r μ` for `real r μ` and
`PaperLib.Matrix.symComplexJordanFactor l a b` for `complexPair l a b`. -/
@[expose, simp]
def rightFactor : (s : RealJordanBlock) → Matrix (Fin s.dim) (Fin s.dim) ℝ
  | .real r μ => symJordanFactor r μ
  | .complexPair l a b => symComplexJordanFactor l a b

/-- Canonical properness predicate for `s : PaperLib.Matrix.RealJordanBlock`: positive block size
`0 < r` for real blocks, and `0 < l ∧ 0 < b` (positive half-size and positive imaginary part)
for complex-conjugate pair blocks. -/
@[expose, simp]
def IsProper : RealJordanBlock → Prop
  | .real r _ => 0 < r
  | .complexPair l _ b => 0 < l ∧ 0 < b

/-- The left factor `s.leftFactor` is symmetric. -/
theorem isSymm_leftFactor (s : RealJordanBlock) : s.leftFactor.IsSymm :=
  isSymm_reversal s.dim ℝ

/-- The right factor `s.rightFactor` is symmetric. -/
theorem isSymm_rightFactor : ∀ s : RealJordanBlock, s.rightFactor.IsSymm
  | .real r μ => isSymm_symJordanFactor r μ
  | .complexPair l a b => isSymm_symComplexJordanFactor l a b

/-- Symmetric factorization `s.leftFactor * s.rightFactor = s.toMatrix`. -/
theorem leftFactor_mul_rightFactor :
    ∀ s : RealJordanBlock, s.leftFactor * s.rightFactor = s.toMatrix
  | .real r μ => reversal_mul_symJordanFactor r μ
  | .complexPair l a b => reversal_mul_symComplexJordanFactor l a b

/-- If `s.toMatrix` is invertible and `s.IsProper`, then both `s.leftFactor` and
`s.rightFactor` are invertible. -/
theorem isUnit_factors_of_isUnit {s : RealJordanBlock} (hunit : IsUnit s.toMatrix)
    (hproper : s.IsProper) : IsUnit s.leftFactor ∧ IsUnit s.rightFactor := by
  refine ⟨isUnit_reversal, ?_⟩
  cases s with
  | real r μ =>
    have hdet : IsUnit (upperJordanBlock r μ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [det_upperJordanBlock, isUnit_pow_iff hproper.ne'] at hdet
    exact isUnit_symJordanFactor r hdet
  | complexPair l a b =>
    have hpos : 0 < a ^ 2 + b ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos hproper.2)
    exact isUnit_symComplexJordanFactor l (isUnit_iff_ne_zero.mpr hpos.ne')

end RealJordanBlock

end RealJordanBlock

/-! ### 2. Flattened real Jordan normal matrices -/

section RealJordanMatrix

/-- The flattened real Jordan normal matrix with block specifications `specs : Fin p →
PaperLib.Matrix.RealJordanBlock`, assembled via `Matrix.sigmaBlockDiag`. -/
def realJordanMatrix {p n : ℕ} (specs : Fin p → RealJordanBlock)
    (hsum : ∑ k, (specs k).dim = n) : Matrix (Fin n) (Fin n) ℝ :=
  sigmaBlockDiag (fun k ↦ (specs k).dim) hsum (fun k ↦ (specs k).toMatrix)

/-- Definitional expansion of `PaperLib.Matrix.realJordanMatrix`. -/
theorem realJordanMatrix_def {p n : ℕ} (specs : Fin p → RealJordanBlock)
    (hsum : ∑ k, (specs k).dim = n) :
    realJordanMatrix specs hsum =
      sigmaBlockDiag (fun k ↦ (specs k).dim) hsum (fun k ↦ (specs k).toMatrix) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.realJordanMatrix`. -/
theorem realJordanMatrix_apply {p n : ℕ} (specs : Fin p → RealJordanBlock)
    (hsum : ∑ k, (specs k).dim = n) (a b : Fin n) :
    realJordanMatrix specs hsum a b =
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      if h : (e.symm a).1 = (e.symm b).1 then
        (specs (e.symm a).1).toMatrix
          (e.symm a).2 (Fin.cast (congrArg (fun k ↦ (specs k).dim) h.symm) (e.symm b).2)
      else 0 := by
  exact sigmaBlockDiag_apply (fun k ↦ (specs k).dim) hsum (fun k ↦ (specs k).toMatrix) a b

/-- Evaluating `PaperLib.Matrix.realJordanMatrix` within block `k` recovers
`(specs k).toMatrix i j`. -/
theorem realJordanMatrix_apply_same {p n : ℕ} (specs : Fin p → RealJordanBlock)
    (hsum : ∑ k, (specs k).dim = n) (k : Fin p) (i j : Fin (specs k).dim) :
    realJordanMatrix specs hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) =
      (specs k).toMatrix i j := by
  exact sigmaBlockDiag_apply_same (fun k ↦ (specs k).dim) hsum (fun k ↦ (specs k).toMatrix) k i j

/-- Evaluating `PaperLib.Matrix.realJordanMatrix` across distinct blocks `k₁ ≠ k₂` yields `0`. -/
theorem realJordanMatrix_apply_ne {p n : ℕ} (specs : Fin p → RealJordanBlock)
    (hsum : ∑ k, (specs k).dim = n) {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂)
    (i : Fin (specs k₁).dim) (j : Fin (specs k₂).dim) :
    realJordanMatrix specs hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j⟩)) =
      0 := by
  exact sigmaBlockDiag_apply_ne (fun k ↦ (specs k).dim) hsum (fun k ↦ (specs k).toMatrix) hk i j

/-- Single-block (`p = 1`) reduction of `PaperLib.Matrix.realJordanMatrix` to a reindex of
`(specs 0).toMatrix`. -/
@[simp]
theorem realJordanMatrix_fin_one {n : ℕ} (specs : Fin 1 → RealJordanBlock)
    (hsum : ∑ k, (specs k).dim = n) :
    let h0 : (specs 0).dim = n := by simpa using hsum
    realJordanMatrix specs hsum =
      (specs 0).toMatrix.reindex (finCongr h0) (finCongr h0) := by
  exact sigmaBlockDiag_fin_one (fun k ↦ (specs k).dim) hsum (fun k ↦ (specs k).toMatrix)

/-- Every single upper Jordan block `Matrix.upperJordanBlock r μ` equals a one-block
`PaperLib.Matrix.realJordanMatrix`. -/
theorem upperJordanBlock_eq_realJordanMatrix (r : ℕ) (μ : ℝ) :
    upperJordanBlock r μ =
      realJordanMatrix ![RealJordanBlock.real r μ] (by simp) := by
  have hsum : ∑ k : Fin 1, (![RealJordanBlock.real r μ] k).dim = r := by simp
  change upperJordanBlock r μ = realJordanMatrix ![RealJordanBlock.real r μ] hsum
  rw [realJordanMatrix_fin_one]
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- Every single real complex-Jordan block `PaperLib.Matrix.realComplexJordanBlock l a b` equals a
one-block `PaperLib.Matrix.realJordanMatrix`. -/
theorem realComplexJordanBlock_eq_realJordanMatrix (l : ℕ) (a b : ℝ) :
    realComplexJordanBlock l a b =
      realJordanMatrix ![RealJordanBlock.complexPair l a b] (by simp) := by
  have hsum : ∑ k : Fin 1, (![RealJordanBlock.complexPair l a b] k).dim = 2 * l := by
    simp
  change realComplexJordanBlock l a b =
    realJordanMatrix ![RealJordanBlock.complexPair l a b] hsum
  rw [realJordanMatrix_fin_one]
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

private theorem toMatrix_reindex_of_eq {s₁ s₂ : RealJordanBlock} (h : s₂ = s₁) :
    s₁.toMatrix.reindex (finCongr (congrArg RealJordanBlock.dim h).symm)
        (finCongr (congrArg RealJordanBlock.dim h).symm) =
      s₂.toMatrix := by
  subst h
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- Permuting the block specifications of a `PaperLib.Matrix.realJordanMatrix` along an equivalence
`e : Fin p₁ ≃ Fin p₂` yields a similar matrix. -/
theorem isSimilar_realJordanMatrix_equiv {p₁ p₂ n : ℕ}
    {specs₁ : Fin p₁ → RealJordanBlock} {specs₂ : Fin p₂ → RealJordanBlock}
    (hsum₁ : ∑ i, (specs₁ i).dim = n) (hsum₂ : ∑ j, (specs₂ j).dim = n)
    (e : Fin p₁ ≃ Fin p₂) (hspec : ∀ i, specs₂ (e i) = specs₁ i) :
    IsSimilar (realJordanMatrix specs₁ hsum₁) (realJordanMatrix specs₂ hsum₂) :=
  isSimilar_sigmaBlockDiag_equiv hsum₁ hsum₂ _ _ e
    (fun i ↦ congrArg RealJordanBlock.dim (hspec i))
    (fun i ↦ toMatrix_reindex_of_eq (hspec i))

private theorem isSymm_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ} (hB : ∀ i, (B i).IsSymm) :
    (sigmaBlockDiag r hsum B).IsSymm := by
  ext a b
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  rw [transpose_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) =
      sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩))
    rw [sigmaBlockDiag_apply_same, sigmaBlockDiag_apply_same, (hB k₁).apply i₂ i₁]
  · change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) =
      sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
    rw [sigmaBlockDiag_apply_ne r hsum B (Ne.symm hk), sigmaBlockDiag_apply_ne r hsum B hk]

/-- Every `PaperLib.Matrix.realJordanMatrix` factors as a product `L * S` of two real symmetric
matrices `L` and `S`, with `L` invertible. -/
theorem exists_isSymm_mul_isSymm_realJordanMatrix {p n : ℕ}
    (specs : Fin p → RealJordanBlock) (hsum : ∑ k, (specs k).dim = n) :
    ∃ L S : Matrix (Fin n) (Fin n) ℝ,
      L.IsSymm ∧ S.IsSymm ∧ IsUnit L ∧ L * S = realJordanMatrix specs hsum := by
  let r : Fin p → ℕ := fun k ↦ (specs k).dim
  let L := sigmaBlockDiag r hsum (fun k ↦ (specs k).leftFactor)
  let S := sigmaBlockDiag r hsum (fun k ↦ (specs k).rightFactor)
  refine ⟨L, S, isSymm_sigmaBlockDiag r hsum fun k ↦ (specs k).isSymm_leftFactor,
    isSymm_sigmaBlockDiag r hsum fun k ↦ (specs k).isSymm_rightFactor, ?_, ?_⟩
  · let Linv := sigmaBlockDiag r hsum (fun k ↦ (specs k).leftFactor)
    have hmul : L * Linv = 1 := by
      dsimp only [L, Linv]
      rw [← sigmaBlockDiag_mul]
      have h1 : (fun k ↦ (specs k).leftFactor * (specs k).leftFactor) = 1 := by
        funext k
        exact reversal_mul_self (specs k).dim ℝ
      rw [h1, sigmaBlockDiag_one]
    exact ⟨⟨L, Linv, hmul, hmul⟩, rfl⟩
  · dsimp only [L, S]
    rw [← sigmaBlockDiag_mul, realJordanMatrix_def]
    exact congrArg (sigmaBlockDiag r hsum)
      (funext fun k ↦ (specs k).leftFactor_mul_rightFactor)

end RealJordanMatrix

/-! ### 3. Complexification, conjugation symmetry, and real generalized eigenspaces -/

section Complexification

private def ofRealVec (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun x i := Complex.ofRealHom (x i)
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp [Complex.real_smul]

private def reVec (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := (v i).re
  map_add' _ _ := rfl
  map_smul' c v := by
    ext i
    simp

private def imVec (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := (v i).im
  map_add' _ _ := rfl
  map_smul' c v := by
    ext i
    simp

@[simp]
private theorem reVec_ofRealVec {n : ℕ} (x : Fin n → ℝ) : reVec n (ofRealVec n x) = x := by
  ext i
  simp [reVec, ofRealVec]

@[simp]
private theorem imVec_ofRealVec {n : ℕ} (x : Fin n → ℝ) : imVec n (ofRealVec n x) = 0 := by
  ext i
  simp [imVec, ofRealVec]

private theorem ofRealVec_injective (n : ℕ) : Function.Injective (ofRealVec n) := by
  intro x y h
  have h' := congrArg (reVec n) h
  simpa using h'

private theorem reVec_star {n : ℕ} (v : Fin n → ℂ) : reVec n (star v) = reVec n v :=
  rfl

private theorem reVec_smul_complex {n : ℕ} (γ : ℂ) (v : Fin n → ℂ) :
    reVec n (γ • v) = γ.re • reVec n v + γ.im • (-imVec n v) := by
  ext i
  simp [reVec, imVec]
  ring

private theorem ofRealVec_reVec_eq {n : ℕ} (v : Fin n → ℂ) :
    ofRealVec n (reVec n v) = (1 / 2 : ℂ) • (v + star v) := by
  ext i
  apply Complex.ext
  · simp [ofRealVec, reVec]
    ring
  · simp [ofRealVec, reVec]

private theorem ofRealVec_neg_imVec_eq {n : ℕ} (v : Fin n → ℂ) :
    ofRealVec n (-imVec n v) = ((1 / 2 : ℂ) * Complex.I) • (v - star v) := by
  ext i
  apply Complex.ext
  · simp [ofRealVec, imVec]
    ring
  · simp [ofRealVec, imVec]

private def toComplexMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  B.map Complex.ofRealHom

private theorem mulVecLin_map_ofReal {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (toComplexMatrix B).mulVecLin (ofRealVec n x) = ofRealVec n (B.mulVecLin x) := by
  ext i
  simp [toComplexMatrix, Matrix.mulVec, dotProduct, ofRealVec]

private theorem mulVecLin_map_ofReal_star {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℂ) :
    (toComplexMatrix B).mulVecLin (star v) = star ((toComplexMatrix B).mulVecLin v) := by
  ext i
  simp only [toComplexMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.star_apply, Complex.ofRealHom_eq_coe]
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]

private theorem sub_smul_pow_ofRealVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (k : ℕ) (x : Fin n → ℝ) :
    (((toComplexMatrix B).mulVecLin - (lam : ℂ) • (1 : Module.End ℂ (Fin n → ℂ))) ^ k)
        (ofRealVec n x) =
      ofRealVec n (((B.mulVecLin - lam • (1 : Module.End ℝ (Fin n → ℝ))) ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      mulVecLin_map_ofReal, map_sub, map_smul]
    rfl

private theorem sub_smul_pow_star {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ)
    (k : ℕ) (v : Fin n → ℂ) :
    (((toComplexMatrix B).mulVecLin - μ • (1 : Module.End ℂ (Fin n → ℂ))) ^ k) (star v) =
      star ((((toComplexMatrix B).mulVecLin -
        star μ • (1 : Module.End ℂ (Fin n → ℂ))) ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      mulVecLin_map_ofReal_star, star_sub, star_smul, star_star]

private theorem mem_maxGenEigenspace_star {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℂ) (v : Fin n → ℂ) :
    star v ∈ Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin (star μ) ↔
      v ∈ Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin μ := by
  simp only [Module.End.mem_maxGenEigenspace, sub_smul_pow_star, star_star, star_eq_zero]

private theorem ofRealVec_mem_maxGenEigenspace_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (x : Fin n → ℝ) :
    ofRealVec n x ∈ Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin (lam : ℂ) ↔
      x ∈ Module.End.maxGenEigenspace (B.mulVecLin : Module.End ℝ (Fin n → ℝ)) lam := by
  simp only [Module.End.mem_maxGenEigenspace, sub_smul_pow_ofRealVec]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · exact ofRealVec_injective n (hk.trans (map_zero (ofRealVec n)).symm)
  · rw [hk, map_zero]

private theorem reVec_mem_maxGenEigenspace_of_real {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) {v : Fin n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin (lam : ℂ)) :
    reVec n v ∈ Module.End.maxGenEigenspace (B.mulVecLin : Module.End ℝ (Fin n → ℝ)) lam := by
  rw [← ofRealVec_mem_maxGenEigenspace_iff, ofRealVec_reVec_eq]
  have hstar : star v ∈ Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin (lam : ℂ) := by
    simpa [Complex.star_def] using (mem_maxGenEigenspace_star B (lam : ℂ) v).mpr hv
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv hstar)

private abbrev RealEigenIndex : Type := ℝ ⊕ {μ : ℂ // 0 < μ.im}

private noncomputable def realBlockSubspace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    RealEigenIndex → Submodule ℝ (Fin n → ℝ)
  | .inl lam => Module.End.maxGenEigenspace (B.mulVecLin : Module.End ℝ (Fin n → ℝ)) lam
  | .inr ⟨μ, _⟩ =>
    Submodule.comap (ofRealVec n)
      (Submodule.restrictScalars ℝ
        (Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin μ ⊔
          Module.End.maxGenEigenspace (toComplexMatrix B).mulVecLin (star μ)))

private theorem iSup_realBlockSubspace_eq_top {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ⨆ ω : RealEigenIndex, realBlockSubspace B ω = ⊤ := by
  classical
  let f_ℂ : Module.End ℂ (Fin n → ℂ) := (toComplexMatrix B).mulVecLin
  let S : Submodule ℝ (Fin n → ℝ) := ⨆ ω : RealEigenIndex, realBlockSubspace B ω
  rw [eq_top_iff]
  intro x _
  have htop : (⊤ : Submodule ℂ (Fin n → ℂ)) = ⨆ μ : ℂ, f_ℂ.maxGenEigenspace μ :=
    (Module.End.iSup_maxGenEigenspace_eq_top f_ℂ).symm
  have hxℂ : ofRealVec n x ∈ ⨆ μ : ℂ, f_ℂ.maxGenEigenspace μ := htop ▸ Submodule.mem_top
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hxℂ
  have hx_eq : x = ∑ μ ∈ g.support, reVec n (g μ) := by
    have hre := congrArg (reVec n) hsum
    rw [reVec_ofRealVec] at hre
    rw [← hre, Finsupp.sum, map_sum]
  rw [hx_eq]
  refine Submodule.sum_mem S fun μ _ ↦ ?_
  have hmem : g μ ∈ f_ℂ.maxGenEigenspace μ := hg μ
  rcases lt_trichotomy μ.im 0 with him_neg | him_zero | him_pos
  · let ν : ℂ := star μ
    have hν_pos : 0 < ν.im := by simp [ν, him_neg]
    have hstar : star (g μ) ∈ f_ℂ.maxGenEigenspace ν :=
      (mem_maxGenEigenspace_star B μ (g μ)).mpr hmem
    have hre_mem : reVec n (g μ) ∈ realBlockSubspace B (.inr ⟨ν, hν_pos⟩) := by
      dsimp only [realBlockSubspace]
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ofRealVec_reVec_eq]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.mem_sup_right (by simpa [ν] using hmem)
      · exact Submodule.mem_sup_left hstar
    exact Submodule.mem_iSup_of_mem (.inr ⟨ν, hν_pos⟩) hre_mem
  · have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him_zero
    rw [hμ_eq] at hmem ⊢
    exact Submodule.mem_iSup_of_mem (.inl μ.re) (reVec_mem_maxGenEigenspace_of_real B μ.re hmem)
  · have hstar : star (g μ) ∈ f_ℂ.maxGenEigenspace (star μ) :=
      (mem_maxGenEigenspace_star B μ (g μ)).mpr hmem
    have hre_mem : reVec n (g μ) ∈ realBlockSubspace B (.inr ⟨μ, him_pos⟩) := by
      dsimp only [realBlockSubspace]
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ofRealVec_reVec_eq]
      exact Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right hstar))
    exact Submodule.mem_iSup_of_mem (.inr ⟨μ, him_pos⟩) hre_mem

private noncomputable def eigFinset : RealEigenIndex → Finset ℂ
  | .inl lam => {(lam : ℂ)}
  | .inr ⟨μ, _⟩ => {μ, star μ}

private theorem pairwise_disjoint_eigFinset :
    Pairwise fun ω₁ ω₂ ↦ Disjoint (eigFinset ω₁) (eigFinset ω₂) := by
  intro ω₁ ω₂ hne
  rcases ω₁ with lam₁ | ⟨μ₁, h₁⟩ <;> rcases ω₂ with lam₂ | ⟨μ₂, h₂⟩
  · simp only [eigFinset, Finset.disjoint_singleton]
    exact fun h ↦ hne (congrArg Sum.inl (Complex.ofReal_injective h))
  · simp only [eigFinset, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> have him := congrArg Complex.im h <;> simp at him <;>
      linarith
  · simp only [eigFinset, Finset.disjoint_singleton_right, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> have him := congrArg Complex.im h <;> simp at him <;>
      linarith
  · rw [Finset.disjoint_left]
    intro ν hν₁ hν₂
    simp only [eigFinset, Finset.mem_insert, Finset.mem_singleton] at hν₁ hν₂
    rcases hν₁ with rfl | rfl <;> rcases hν₂ with h | h
    · exact hne (congrArg Sum.inr (Subtype.ext h))
    · have him := congrArg Complex.im h; simp at him; linarith
    · have him := congrArg Complex.im h; simp at him; linarith
    · exact hne (congrArg Sum.inr (Subtype.ext (star_injective h)))

private theorem iSupIndep_realBlockSubspace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    iSupIndep (realBlockSubspace B) := by
  classical
  let f_ℂ : Module.End ℂ (Fin n → ℂ) := (toComplexMatrix B).mulVecLin
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s x hx hx0
  have hpiece :
      ∀ ω : RealEigenIndex, ∃ piece : ℂ → (Fin n → ℂ),
        ω ∈ s →
          (∀ ν ∈ eigFinset ω, piece ν ∈ f_ℂ.maxGenEigenspace ν) ∧
          ∑ ν ∈ eigFinset ω, piece ν = ofRealVec n (x ω) := by
    intro ω
    by_cases hω : ω ∈ s
    · have hxω := hx ω hω
      rcases ω with lam | ⟨μ, hμ⟩
      · refine ⟨fun _ ↦ ofRealVec n (x (.inl lam)), fun _ ↦ ⟨fun ν hν ↦ ?_, ?_⟩⟩
        · rw [eigFinset, Finset.mem_singleton] at hν
          subst hν
          exact (ofRealVec_mem_maxGenEigenspace_iff B lam (x (.inl lam))).mpr hxω
        · simp [eigFinset]
      · dsimp only [realBlockSubspace] at hxω
        rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_sup] at hxω
        obtain ⟨p, hp, q, hq, hpq⟩ := hxω
        have hne_star : μ ≠ star μ := by
          intro h; have him := congrArg Complex.im h; simp at him; linarith
        refine ⟨fun ν ↦ if ν = μ then p else q, fun _ ↦ ⟨fun ν hν ↦ ?_, ?_⟩⟩
        · rw [eigFinset, Finset.mem_insert, Finset.mem_singleton] at hν
          dsimp only
          rcases hν with rfl | rfl
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_star.symm]; exact hq
        · rw [eigFinset, Finset.sum_pair hne_star, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne_star.symm, hpq]
    · exact ⟨0, fun h ↦ absurd h hω⟩
  choose piece hpiece_mem hpiece_sum using hpiece
  let T : Finset ℂ := s.biUnion eigFinset
  let W : ℂ → (Fin n → ℂ) := fun ν ↦ ∑ ω ∈ s, if ν ∈ eigFinset ω then piece ω ν else 0
  have hW_mem : ∀ ν ∈ T, W ν ∈ f_ℂ.maxGenEigenspace ν := by
    intro ν _
    refine Submodule.sum_mem _ fun ω hω ↦ ?_
    split_ifs with hν
    · exact hpiece_mem ω hω ν hν
    · exact Submodule.zero_mem _
  have hW_sum : ∑ ν ∈ T, W ν = 0 := by
    rw [Finset.sum_comm]
    calc
      ∑ ω ∈ s, ∑ ν ∈ T, (if ν ∈ eigFinset ω then piece ω ν else 0)
        = ∑ ω ∈ s, ∑ ν ∈ eigFinset ω, piece ω ν := by
          refine Finset.sum_congr rfl fun ω hω ↦ ?_
          rw [← Finset.sum_filter]
          have hfilt : T.filter (fun ν ↦ ν ∈ eigFinset ω) = eigFinset ω := by
            ext ν
            simp only [Finset.mem_filter, T, Finset.mem_biUnion, and_iff_right_iff_imp]
            exact fun hν ↦ ⟨ω, hω, hν⟩
          rw [hfilt]
      _ = ∑ ω ∈ s, ofRealVec n (x ω) :=
          Finset.sum_congr rfl fun ω hω ↦ hpiece_sum ω hω
      _ = ofRealVec n (∑ ω ∈ s, x ω) := (map_sum (ofRealVec n) x s).symm
      _ = 0 := by rw [hx0, map_zero]
  have hW_zero :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero f_ℂ.maxGenEigenspace).mp
      (Module.End.independent_maxGenEigenspace f_ℂ) T W hW_mem hW_sum
  intro ω hω
  apply ofRealVec_injective n
  rw [map_zero, ← hpiece_sum ω hω]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  have h0 := hW_zero ν (Finset.mem_biUnion.mpr ⟨ω, hω, hν⟩)
  dsimp only [W] at h0
  rw [Finset.sum_eq_single ω] at h0
  · simpa [hν] using h0
  · intro ω' _ hne
    have hnot : ν ∉ eigFinset ω' :=
      Finset.disjoint_left.mp (pairwise_disjoint_eigFinset (Ne.symm hne)) hν
    simp [hnot]
  · exact fun hnot ↦ False.elim (hnot hω)

end Complexification

/-! ### 4. Real Jordan bases on real and complex-conjugate generalized eigenspaces -/

section SubspaceBases

private theorem sum_realComplexJordanBlock_smul {n l : ℕ} (a b : ℝ)
    (v : Fin (2 * l) → (Fin n → ℝ)) (j : Fin (2 * l)) :
    (∑ i : Fin (2 * l), realComplexJordanBlock l a b i j • v i) =
      a • v j +
      (if hj0 : (j : ℕ) % 2 = 0 then b • v ⟨(j : ℕ) + 1, by omega⟩ else 0) +
      (if hj1 : (j : ℕ) % 2 = 1 then (-b) • v ⟨(j : ℕ) - 1, by omega⟩ else 0) +
      (if hj2 : 2 ≤ (j : ℕ) then v ⟨(j : ℕ) - 2, by omega⟩ else 0) := by
  have hent (i : Fin (2 * l)) :
      realComplexJordanBlock l a b i j • v i =
        (if i = j then a • v i else 0) +
        (if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then b • v i else 0) +
        (if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then (-b) • v i else 0) +
        (if (j : ℕ) = (i : ℕ) + 2 then v i else 0) := by
    rw [realComplexJordanBlock_apply]
    split_ifs <;> first | omega | simp
  simp_rw [hent, Finset.sum_add_distrib]
  congr 3
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
  · by_cases hj0 : (j : ℕ) % 2 = 0
    · split_ifs
      let i₀ : Fin (2 * l) := ⟨(j : ℕ) + 1, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀, hj0]
      · intro i _ hi
        have hne : ¬ ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1) :=
          fun h ↦ hi (Fin.ext h.2)
        simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
    · split_ifs
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hj0]
  · by_cases hj1 : (j : ℕ) % 2 = 1
    · split_ifs
      let i₀ : Fin (2 * l) := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · have hcond : (i₀ : ℕ) % 2 = 0 ∧ (j : ℕ) = (i₀ : ℕ) + 1 := by
          dsimp [i₀]; omega
        simp [hcond]
      · intro i _ hi
        have hne : ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) :=
          fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
        simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
    · split_ifs
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) := by omega
        simp [hne]
  · by_cases hj2 : 2 ≤ (j : ℕ)
    · split_ifs
      let i₀ : Fin (2 * l) := ⟨(j : ℕ) - 2, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · have hcond : (j : ℕ) = (i₀ : ℕ) + 2 := by dsimp [i₀]; omega
        simp [hcond]
      · intro i _ hi
        have hne : (j : ℕ) ≠ (i : ℕ) + 2 :=
          fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
        simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
    · split_ifs
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : (j : ℕ) ≠ (i : ℕ) + 2 := by omega
        simp [hne]

private def pairToTwoMulEquiv (l : ℕ) : Fin l × Fin 2 ≃ Fin (2 * l) where
  toFun p := ⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
  invFun j := ⟨⟨(j : ℕ) / 2, by omega⟩, ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩⟩
  left_inv p := by
    rcases p with ⟨k, s⟩
    fin_cases s <;> ext <;> simp
    omega
  right_inv j := by
    ext
    simp
    omega

@[simp]
private theorem pairToTwoMulEquiv_apply (l : ℕ) (k : Fin l) (s : Fin 2) :
    (pairToTwoMulEquiv l (k, s) : ℕ) = 2 * (k : ℕ) + (s : ℕ) :=
  rfl

private theorem exists_realJordanBasis_real {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) :
    ∃ (m : ℕ) (spec : Fin m → RealJordanBlock)
      (b : Module.Basis (Σ i : Fin m, Fin (spec i).dim) ℝ (realBlockSubspace B (.inl lam))),
      (∀ i, (spec i).IsProper) ∧
      (∀ i j,
        B.mulVecLin (b ⟨i, j⟩ : Fin n → ℝ) =
          ∑ j' : Fin (spec i).dim, (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ)) := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := B.mulVecLin
  have hmap :
      Set.MapsTo (f - algebraMap ℝ (Module.End ℝ (Fin n → ℝ)) lam)
        (f.maxGenEigenspace lam) (f.maxGenEigenspace lam) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f lam) lam
  have hnil :
      IsNilpotent ((f - algebraMap ℝ (Module.End ℝ (Fin n → ℝ)) lam).restrict hmap) :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f lam hmap
  obtain ⟨ι, instFintype, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hnil
  let m : ℕ := Fintype.card ι
  let eι : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let spec : Fin m → RealJordanBlock := fun i ↦ RealJordanBlock.real (c.len (eι i)) lam
  let e_b : (Σ idx : ι, Fin (c.len idx)) ≃ (Σ i : Fin m, Fin (spec i).dim) :=
    (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm).trans
      (Equiv.sigmaCongr eι.symm fun idx ↦ finCongr (by simp [spec, eι.apply_symm_apply]))
  let b : Module.Basis (Σ i : Fin m, Fin (spec i).dim) ℝ (realBlockSubspace B (.inl lam)) :=
    c.basis.reindex e_b
  refine ⟨m, spec, b, fun i ↦ c.len_pos (eι i), fun i j ↦ ?_⟩
  let idx := eι i
  let f_lam := (f - algebraMap ℝ (Module.End ℝ (Fin n → ℝ)) lam).restrict hmap
  have hb_val (k : ℕ) (hk : k < c.len idx) :
      (b ⟨i, ⟨k, hk⟩⟩ : Fin n → ℝ) =
        ((c.basis ⟨idx, Fin.rev ⟨k, hk⟩⟩ : f.maxGenEigenspace lam) : Fin n → ℝ) := by
    have hsymm : e_b.symm ⟨i, ⟨k, hk⟩⟩ = ⟨idx, Fin.rev ⟨k, hk⟩⟩ := by
      refine e_b.symm_apply_eq.mpr ?_
      dsimp only [e_b]
      rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongr,
        Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]
      refine Sigma.ext (by simp [idx]) ?_
      refine (Fin.heq_ext_iff (by simp [idx, spec])).mpr ?_
      change k = ((Fin.rev (Fin.rev ⟨k, hk⟩) : Fin (c.len idx)) : ℕ)
      rw [Fin.rev_rev, Fin.val_mk]
    have hreindex : (c.basis.reindex e_b) ⟨i, ⟨k, hk⟩⟩ = c.basis (e_b.symm ⟨i, ⟨k, hk⟩⟩) :=
      Module.Basis.reindex_apply c.basis e_b ⟨i, ⟨k, hk⟩⟩
    have hval :
        ((c.basis.reindex e_b) ⟨i, ⟨k, hk⟩⟩ : Fin n → ℝ) =
          ((c.basis ⟨idx, Fin.rev ⟨k, hk⟩⟩ : f.maxGenEigenspace lam) : Fin n → ℝ) := by
      rw [hreindex, hsymm]
    exact hval
  let x : f.maxGenEigenspace lam := c.basis ⟨idx, Fin.rev j⟩
  have hx_eq : f (x : Fin n → ℝ) = lam • (x : Fin n → ℝ) + (f_lam x : Fin n → ℝ) := by
    have hx_sub : (f_lam x : Fin n → ℝ) = f (x : Fin n → ℝ) - lam • (x : Fin n → ℝ) := by
      change (f - algebraMap ℝ (Module.End ℝ (Fin n → ℝ)) lam) (x : Fin n → ℝ) = _
      simp [Module.algebraMap_end_apply]
    rw [hx_sub, add_sub_cancel]
  have happ := c.apply_basis idx (Fin.rev j)
  change f_lam x = _ at happ
  have hact :
      f (b ⟨i, j⟩ : Fin n → ℝ) =
        lam • (b ⟨i, j⟩ : Fin n → ℝ) +
          if hj : 0 < (j : ℕ) then
            (b ⟨i, ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩⟩ : Fin n → ℝ)
          else 0 := by
    have hbj : (b ⟨i, j⟩ : Fin n → ℝ) = (x : Fin n → ℝ) := hb_val (j : ℕ) j.isLt
    rw [hbj, hx_eq, happ]
    congr 1
    have hjlt : (j : ℕ) < c.len idx := j.isLt
    have hj_rev : ((Fin.rev j : Fin (spec i).dim) : ℕ) = c.len idx - ((j : ℕ) + 1) :=
      Fin.val_rev j
    split_ifs with hlt hj
    · rw [hb_val ((j : ℕ) - 1) (by omega)]
      have h1 :
          (⟨((Fin.rev j : Fin (spec i).dim) : ℕ) + 1, hlt⟩ : Fin (c.len idx)) =
            Fin.rev ⟨(j : ℕ) - 1, by omega⟩ := by
        refine Fin.ext ?_
        have hb_rev : ((Fin.rev (⟨(j : ℕ) - 1, by omega⟩ : Fin (c.len idx)) :
            Fin (c.len idx)) : ℕ) = c.len idx - (((j : ℕ) - 1) + 1) := Fin.val_rev _
        change ((Fin.rev j : Fin (spec i).dim) : ℕ) + 1 =
          ((Fin.rev (⟨(j : ℕ) - 1, by omega⟩ : Fin (c.len idx)) : Fin (c.len idx)) : ℕ)
        omega
      exact congrArg
        (fun z : Fin (c.len idx) ↦ ((c.basis ⟨idx, z⟩ : f.maxGenEigenspace lam) : Fin n → ℝ))
        h1
    · change ((Fin.rev j : Fin (spec i).dim) : ℕ) + 1 < c.len idx at hlt; omega
    · change ¬ (((Fin.rev j : Fin (spec i).dim) : ℕ) + 1 < c.len idx) at hlt; omega
    · rfl
  change f (b ⟨i, j⟩ : Fin n → ℝ) =
    ∑ j' : Fin (spec i).dim, (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ)
  rw [hact]
  have hsum_eq :
      (∑ j' : Fin (spec i).dim, (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ)) =
        lam • (b ⟨i, j⟩ : Fin n → ℝ) +
          if hj : 0 < (j : ℕ) then
            (b ⟨i, ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩⟩ : Fin n → ℝ)
          else 0 := by
    have hent (j' : Fin (spec i).dim) :
        (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ) =
          (if j' = j then lam • (b ⟨i, j'⟩ : Fin n → ℝ) else 0) +
          (if (j : ℕ) = (j' : ℕ) + 1 then (b ⟨i, j'⟩ : Fin n → ℝ) else 0) := by
      have hmat_entry : (spec i).toMatrix j' j = upperJordanBlock (spec i).dim lam j' j := rfl
      rw [hmat_entry, upperJordanBlock_apply]
      by_cases heq : j' = j
      · subst heq
        have hne : ¬ ((j' : ℕ) = (j' : ℕ) + 1) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h heq, zero_add]
        by_cases hsucc : (j : ℕ) = (j' : ℕ) + 1
        · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hsucc h, one_smul]
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hsucc, zero_smul]
    simp_rw [hent, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · intro j' _ hj'; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj'
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
    · by_cases hj : 0 < (j : ℕ)
      · split_ifs
        let j₀ : Fin (spec i).dim := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
        rw [Finset.sum_eq_single j₀]
        · have hcond : (j : ℕ) = (j₀ : ℕ) + 1 := by dsimp [j₀]; omega
          exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
        · intro j' _ hj'
          exact ite_eq_right_iff.mpr fun h ↦
            absurd h (fun h' ↦ hj' (Fin.ext (by dsimp [j₀]; omega)))
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀))
      · split_ifs
        exact Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  exact hsum_eq.symm

private theorem eq_zero_of_add_mul_I_div_two_eq_zero {a b : ℝ}
    (h : ((a : ℂ) + (b : ℂ) * Complex.I) / 2 = 0) : a = 0 ∧ b = 0 := by
  have h1 : (a : ℂ) + (b : ℂ) * Complex.I = 0 := by
    calc
      (a : ℂ) + (b : ℂ) * Complex.I = (((a : ℂ) + (b : ℂ) * Complex.I) / 2) * 2 := by ring
      _ = 0 * 2 := by rw [h]
      _ = 0 := zero_mul 2
  exact ⟨by simpa using congrArg Complex.re h1, by simpa using congrArg Complex.im h1⟩

private theorem exists_realJordanBasis_complexPair {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℂ) (hμ : 0 < μ.im) :
    ∃ (m : ℕ) (spec : Fin m → RealJordanBlock)
      (b : Module.Basis (Σ i : Fin m, Fin (spec i).dim) ℝ (realBlockSubspace B (.inr ⟨μ, hμ⟩))),
      (∀ i, (spec i).IsProper) ∧
      (∀ i j,
        B.mulVecLin (b ⟨i, j⟩ : Fin n → ℝ) =
          ∑ j' : Fin (spec i).dim, (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ)) := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := B.mulVecLin
  let B_ℂ : Matrix (Fin n) (Fin n) ℂ := toComplexMatrix B
  let f_ℂ : Module.End ℂ (Fin n → ℂ) := B_ℂ.mulVecLin
  let V_μ : Submodule ℂ (Fin n → ℂ) := f_ℂ.maxGenEigenspace μ
  have hmap : Set.MapsTo (f_ℂ - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ) V_μ V_μ :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f_ℂ μ) μ
  have hnil :
      IsNilpotent ((f_ℂ - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ).restrict hmap) :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f_ℂ μ hmap
  obtain ⟨ι, instFintype, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hnil
  let m : ℕ := Fintype.card ι
  let eι : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let l : Fin m → ℕ := fun i ↦ c.len (eι i)
  let a : ℝ := μ.re
  let b_im : ℝ := μ.im
  let spec : Fin m → RealJordanBlock :=
    fun i ↦ RealJordanBlock.complexPair (l i) a b_im
  let e_z : (Σ idx : ι, Fin (c.len idx)) ≃ (Σ i : Fin m, Fin (l i)) :=
    (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm).trans
      (Equiv.sigmaCongr eι.symm fun idx ↦ finCongr (by simp [l, eι.apply_symm_apply]))
  let zBasis : Module.Basis (Σ i : Fin m, Fin (l i)) ℂ V_μ := c.basis.reindex e_z
  let z (i : Fin m) (k : Fin (l i)) : Fin n → ℂ := (zBasis ⟨i, k⟩ : Fin n → ℂ)
  have hz_mem (i : Fin m) (k : Fin (l i)) : z i k ∈ V_μ := (zBasis ⟨i, k⟩).property
  have hz_act (i : Fin m) (k : Fin (l i)) :
      f_ℂ (z i k) = μ • z i k +
        if hk : 0 < (k : ℕ) then z i ⟨(k : ℕ) - 1, by omega⟩ else 0 := by
    let idx := eι i
    let f_μ := (f_ℂ - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ).restrict hmap
    have hz_eq (q : Fin (l i)) : z i q = ((c.basis ⟨idx, Fin.rev q⟩ : V_μ) : Fin n → ℂ) := by
      dsimp only [z, zBasis]
      rw [Module.Basis.reindex_apply]
      have hsymm : e_z.symm ⟨i, q⟩ = ⟨idx, Fin.rev q⟩ := by
        refine e_z.symm_apply_eq.mpr ?_
        dsimp only [e_z]
        rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongr,
          Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]
        refine Sigma.ext (by simp [idx]) ?_
        refine (Fin.heq_ext_iff (by simp [idx, l])).mpr ?_
        change (q : ℕ) = ((Fin.rev (Fin.rev q) : Fin (c.len idx)) : ℕ)
        rw [Fin.rev_rev]
      rw [hsymm]
    rw [hz_eq k]
    let w : V_μ := c.basis ⟨idx, Fin.rev k⟩
    have hw_eq : f_ℂ (w : Fin n → ℂ) = μ • (w : Fin n → ℂ) + (f_μ w : Fin n → ℂ) := by
      have hw_sub : (f_μ w : Fin n → ℂ) = f_ℂ (w : Fin n → ℂ) - μ • (w : Fin n → ℂ) := by
        change (f_ℂ - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) μ) (w : Fin n → ℂ) = _
        simp [Module.algebraMap_end_apply]
      rw [hw_sub, add_sub_cancel]
    change f_ℂ (w : Fin n → ℂ) = μ • (w : Fin n → ℂ) + _
    rw [hw_eq]
    congr 1
    have happ := c.apply_basis idx (Fin.rev k)
    change f_μ w = _ at happ
    rw [happ]
    have hklt : (k : ℕ) < l i := k.isLt
    have hlen : c.len idx = l i := rfl
    have hk_rev : ((Fin.rev k : Fin (l i)) : ℕ) = c.len idx - ((k : ℕ) + 1) := by
      rw [Fin.val_rev, hlen]
    split_ifs with hlt hk
    · rw [hz_eq ⟨(k : ℕ) - 1, by omega⟩]
      have h1 :
          (⟨((Fin.rev k : Fin (c.len idx)) : ℕ) + 1, hlt⟩ : Fin (c.len idx)) =
            Fin.rev ⟨(k : ℕ) - 1, by omega⟩ := by
        refine Fin.ext ?_
        have ha : ((Fin.rev k : Fin (c.len idx)) : ℕ) = c.len idx - ((k : ℕ) + 1) := hk_rev
        have hb : ((Fin.rev (⟨(k : ℕ) - 1, by omega⟩ : Fin (c.len idx)) :
            Fin (c.len idx)) : ℕ) = c.len idx - (((k : ℕ) - 1) + 1) := Fin.val_rev _
        change ((Fin.rev k : Fin (c.len idx)) : ℕ) + 1 =
          ((Fin.rev (⟨(k : ℕ) - 1, by omega⟩ : Fin (c.len idx)) : Fin (c.len idx)) : ℕ)
        omega
      exact congrArg (fun q : Fin (c.len idx) ↦ ((c.basis ⟨idx, q⟩ : V_μ) : Fin n → ℂ)) h1
    · have hk_rev' : ((Fin.rev k : Fin (c.len idx)) : ℕ) = c.len idx - ((k : ℕ) + 1) := hk_rev
      rw [hk_rev'] at hlt; omega
    · have hk_rev' : ((Fin.rev k : Fin (c.len idx)) : ℕ) = c.len idx - ((k : ℕ) + 1) := hk_rev
      rw [hk_rev'] at hlt; omega
    · rfl
  let x (i : Fin m) (k : Fin (l i)) : Fin n → ℝ := reVec n (z i k)
  let y (i : Fin m) (k : Fin (l i)) : Fin n → ℝ := -imVec n (z i k)
  let W_real : Submodule ℝ (Fin n → ℝ) := realBlockSubspace B (.inr ⟨μ, hμ⟩)
  have hx_mem (i : Fin m) (k : Fin (l i)) : x i k ∈ W_real := by
    dsimp only [W_real, realBlockSubspace]
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ofRealVec_reVec_eq]
    have hstar : star (z i k) ∈ f_ℂ.maxGenEigenspace (star μ) :=
      (mem_maxGenEigenspace_star B μ (z i k)).mpr (hz_mem i k)
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.mem_sup_left (hz_mem i k)) (Submodule.mem_sup_right hstar))
  have hy_mem (i : Fin m) (k : Fin (l i)) : y i k ∈ W_real := by
    dsimp only [W_real, realBlockSubspace]
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ofRealVec_neg_imVec_eq]
    have hstar : star (z i k) ∈ f_ℂ.maxGenEigenspace (star μ) :=
      (mem_maxGenEigenspace_star B μ (z i k)).mpr (hz_mem i k)
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.mem_sup_left (hz_mem i k)) (Submodule.mem_sup_right hstar))
  have hre_f (v : Fin n → ℂ) : reVec n (f_ℂ v) = f (reVec n v) := by
    ext q; simp [f_ℂ, f, B_ℂ, toComplexMatrix, reVec, Matrix.mulVec, dotProduct]
  have him_f (v : Fin n → ℂ) : imVec n (f_ℂ v) = f (imVec n v) := by
    ext q; simp [f_ℂ, f, B_ℂ, toComplexMatrix, imVec, Matrix.mulVec, dotProduct]
  have hx_act (i : Fin m) (k : Fin (l i)) :
      f (x i k) = a • x i k + b_im • y i k +
        if hk : 0 < (k : ℕ) then x i ⟨(k : ℕ) - 1, by omega⟩ else 0 := by
    have h1 := congrArg (reVec n) (hz_act i k)
    rw [hre_f, map_add, reVec_smul_complex] at h1
    rw [h1]; congr 1; split_ifs <;> rfl
  have hy_act (i : Fin m) (k : Fin (l i)) :
      f (y i k) = (-b_im) • x i k + a • y i k +
        if hk : 0 < (k : ℕ) then y i ⟨(k : ℕ) - 1, by omega⟩ else 0 := by
    have h1 := congrArg (fun v ↦ -imVec n v) (hz_act i k)
    rw [him_f, ← map_neg f (imVec n (z i k))] at h1
    have hneg_add (u w : Fin n → ℂ) : -(imVec n (u + w)) = -imVec n u + -imVec n w := by
      rw [map_add, neg_add]
    rw [h1, hneg_add]
    congr 1
    · ext q; simp [x, y, imVec, reVec, a, b_im]
    · split_ifs
      · rfl
      · simp
  let u (i : Fin m) (j : Fin (2 * l i)) : Fin n → ℝ :=
    if (j : ℕ) % 2 = 0 then x i ⟨(j : ℕ) / 2, by omega⟩ else y i ⟨(j : ℕ) / 2, by omega⟩
  have hu_mem (i : Fin m) (j : Fin (2 * l i)) : u i j ∈ W_real := by
    dsimp only [u]; split_ifs
    · exact hx_mem i _
    · exact hy_mem i _
  let u_pair (i : Fin m) (p : Fin (l i) × Fin 2) : Fin n → ℝ :=
    if p.2 = 0 then x i p.1 else y i p.1
  have hu_pair_eq (i : Fin m) (p : Fin (l i) × Fin 2) :
      u i (pairToTwoMulEquiv (l i) p) = u_pair i p := by
    rcases p with ⟨k, s⟩
    fin_cases s
    · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      rw [h0]
      dsimp only [u, u_pair]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hmod : (pairToTwoMulEquiv (l i) (k, 0) : ℕ) % 2 = 0 := by
        rw [pairToTwoMulEquiv_apply]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
      congr 1; refine Fin.ext ?_
      rw [Fin.val_mk, pairToTwoMulEquiv_apply, Fin.val_zero, add_zero,
        Nat.mul_div_cancel_left (k : ℕ) (by decide)]
    · have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [h1]
      dsimp only [u, u_pair]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hmod : ¬ ((pairToTwoMulEquiv (l i) (k, 1) : ℕ) % 2 = 0) := by
        rw [pairToTwoMulEquiv_apply]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
      congr 1; refine Fin.ext ?_
      rw [Fin.val_mk, pairToTwoMulEquiv_apply, Fin.val_one, Nat.mul_add_div (by decide)]
      norm_num
  have hpair_ind :
      LinearIndependent ℝ (fun q : Σ i : Fin m, Fin (l i) × Fin 2 ↦ u_pair q.1 q.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_xy :
        ∑ i : Fin m, ∑ k : Fin (l i), (c ⟨i, k, 0⟩ • x i k + c ⟨i, k, 1⟩ • y i k) = 0 := by
      rw [← hc, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two]; dsimp only [u_pair]; simp
    have hsum_ofReal := congrArg (ofRealVec n) hsum_xy
    rw [map_zero, map_sum] at hsum_ofReal
    simp_rw [map_sum, map_add, map_smul] at hsum_ofReal
    dsimp only [x, y] at hsum_ofReal
    simp_rw [ofRealVec_reVec_eq, ofRealVec_neg_imVec_eq] at hsum_ofReal
    obtain ⟨S₁, hS₁_def⟩ :
        ∃ S : Fin n → ℂ,
          S = ∑ i : Fin m, ∑ k : Fin (l i),
            (((c ⟨i, k, 0⟩ : ℂ) + (c ⟨i, k, 1⟩ : ℂ) * Complex.I) / 2) • z i k := ⟨_, rfl⟩
    obtain ⟨S₂, hS₂_def⟩ :
        ∃ S : Fin n → ℂ,
          S = ∑ i : Fin m, ∑ k : Fin (l i),
            (((c ⟨i, k, 0⟩ : ℂ) - (c ⟨i, k, 1⟩ : ℂ) * Complex.I) / 2) • star (z i k) := ⟨_, rfl⟩
    have hS₁₂ : S₁ + S₂ = 0 := by
      rw [hS₁_def, hS₂_def, ← hsum_ofReal, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext q
      simp only [Pi.add_apply, Pi.sub_apply, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul]
      ring
    have hS₁_mem : S₁ ∈ f_ℂ.maxGenEigenspace μ := by
      rw [hS₁_def]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (hz_mem i k)
    have hS₂_mem : S₂ ∈ f_ℂ.maxGenEigenspace (star μ) := by
      rw [hS₂_def]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ ((mem_maxGenEigenspace_star B μ (z i k)).mpr (hz_mem i k))
    have hne_star : μ ≠ star μ := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    have hS₁_zero : S₁ = 0 :=
      (Submodule.disjoint_def.mp (Module.End.disjoint_genEigenspace f_ℂ hne_star ⊤ ⊤)) S₁
        hS₁_mem ((eq_neg_of_add_eq_zero_left hS₁₂) ▸ Submodule.neg_mem _ hS₂_mem)
    have hz_ind :
        LinearIndependent ℂ (fun q : Σ i : Fin m, Fin (l i) ↦ (zBasis q : Fin n → ℂ)) :=
      zBasis.linearIndependent.map' V_μ.subtype (Submodule.ker_subtype V_μ)
    have hS₁_sigma :
        (∑ q : Σ i : Fin m, Fin (l i),
          (((c ⟨q.1, q.2, 0⟩ : ℂ) + (c ⟨q.1, q.2, 1⟩ : ℂ) * Complex.I) / 2) •
            (zBasis q : Fin n → ℂ)) = 0 := by
      rw [← hS₁_zero, hS₁_def]
      exact Fintype.sum_sigma (fun q : Σ i : Fin m, Fin (l i) ↦
        (((c ⟨q.1, q.2, 0⟩ : ℂ) + (c ⟨q.1, q.2, 1⟩ : ℂ) * Complex.I) / 2) •
          (zBasis q : Fin n → ℂ))
    have hcoeff := (Fintype.linearIndependent_iff.mp hz_ind) _ hS₁_sigma
    intro q
    rcases q with ⟨i, k, s⟩
    obtain ⟨hc0, hc1⟩ := eq_zero_of_add_mul_I_div_two_eq_zero (hcoeff ⟨i, k⟩)
    fin_cases s
    · exact hc0
    · exact hc1
  let e_sigma : (Σ i : Fin m, Fin (l i) × Fin 2) ≃ (Σ i : Fin m, Fin (2 * l i)) :=
    Equiv.sigmaCongrRight fun i ↦ pairToTwoMulEquiv (l i)
  have hu_ind_ambient :
      LinearIndependent ℝ (fun q : Σ i : Fin m, Fin (2 * l i) ↦ u q.1 q.2) := by
    have hcomp :
        (fun q : Σ i : Fin m, Fin (2 * l i) ↦ u q.1 q.2) ∘ e_sigma =
          (fun q : Σ i : Fin m, Fin (l i) × Fin 2 ↦ u_pair q.1 q.2) :=
      funext fun q ↦ hu_pair_eq q.1 q.2
    exact (linearIndependent_equiv e_sigma).mp (hcomp ▸ hpair_ind)
  let b_vec : (Σ i : Fin m, Fin (spec i).dim) → W_real := fun q ↦ ⟨u q.1 q.2, hu_mem q.1 q.2⟩
  have hb_ind : LinearIndependent ℝ b_vec := LinearIndependent.of_comp W_real.subtype hu_ind_ambient
  have hb_span : ⊤ ≤ Submodule.span ℝ (Set.range b_vec) := by
    intro w _
    have hw_sub : w.val ∈ W_real := w.property
    dsimp only [W_real, realBlockSubspace] at hw_sub
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_sup] at hw_sub
    obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := hw_sub
    have hv₂_star : star v₂ ∈ V_μ := by
      have h := (mem_maxGenEigenspace_star B (star μ) v₂).mpr hv₂
      rw [star_star] at h
      exact h
    have hv_sum : v₁ + star v₂ ∈ V_μ := Submodule.add_mem V_μ hv₁ hv₂_star
    have hw_re : w.val = reVec n (v₁ + star v₂) := by
      have hre := congrArg (reVec n) hv₁₂
      rw [reVec_ofRealVec, map_add] at hre
      rw [map_add, reVec_star]; exact hre.symm
    have hexp :
        v₁ + star v₂ = ∑ q : Σ i : Fin m, Fin (l i),
          zBasis.repr ⟨v₁ + star v₂, hv_sum⟩ q • (zBasis q : Fin n → ℂ) := by
      have h := congrArg Subtype.val (zBasis.sum_repr ⟨v₁ + star v₂, hv_sum⟩)
      rw [Submodule.coe_sum] at h; exact h.symm
    let γ : (Σ i : Fin m, Fin (l i)) → ℂ := fun q ↦ zBasis.repr ⟨v₁ + star v₂, hv_sum⟩ q
    have hw_comb :
        w.val = ∑ q : Σ i : Fin m, Fin (l i), ((γ q).re • x q.1 q.2 + (γ q).im • y q.1 q.2) := by
      rw [hw_re, hexp, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ reVec_smul_complex (γ q) (zBasis q : Fin n → ℂ)
    have h_in_ambient :
        w.val ∈ Submodule.span ℝ (Set.range (fun q : Σ i : Fin m, Fin (2 * l i) ↦ u q.1 q.2)) := by
      rw [hw_comb]
      refine Submodule.sum_mem _ fun q _ ↦ Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨q.1, pairToTwoMulEquiv (l q.1) ⟨q.2, 0⟩⟩, hu_pair_eq q.1 ⟨q.2, 0⟩⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨q.1, pairToTwoMulEquiv (l q.1) ⟨q.2, 1⟩⟩, hu_pair_eq q.1 ⟨q.2, 1⟩⟩)
    have hmap_span :
        w.val ∈ Submodule.map W_real.subtype (Submodule.span ℝ (Set.range b_vec)) := by
      rw [Submodule.map_span, ← Set.range_comp]; exact h_in_ambient
    rw [Submodule.mem_map] at hmap_span
    obtain ⟨w', hw', hww'⟩ := hmap_span
    exact Subtype.ext hww' ▸ hw'
  let b : Module.Basis (Σ i : Fin m, Fin (spec i).dim) ℝ W_real :=
    Module.Basis.mk hb_ind hb_span
  refine ⟨m, spec, b, fun i ↦ ⟨c.len_pos (eι i), hμ⟩, fun i j ↦ ?_⟩
  dsimp only [spec, RealJordanBlock.dim] at j ⊢
  have hb_eq (q : Fin (2 * l i)) : (b ⟨i, q⟩ : Fin n → ℝ) = u i q := by
    dsimp only [b]
    rw [Module.Basis.mk_apply]
  change f (b ⟨i, j⟩ : Fin n → ℝ) =
    ∑ j' : Fin (2 * l i), realComplexJordanBlock (l i) a b_im j' j • (b ⟨i, j'⟩ : Fin n → ℝ)
  simp_rw [hb_eq]
  rw [sum_realComplexJordanBlock_smul a b_im (u i) j]
  rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hj0 | hj1
  · let k : Fin (l i) := ⟨(j : ℕ) / 2, by omega⟩
    have huj : u i j = x i k := by simp [u, hj0, k]
    have huj1 (hlt : (j : ℕ) + 1 < 2 * l i) : u i ⟨(j : ℕ) + 1, hlt⟩ = y i k := by
      dsimp only [u]; split_ifs with h
      · exfalso; omega
      · congr 1; ext; dsimp [k]; omega
    rw [huj, hx_act i k]
    split_ifs with h1 h2 h3 h4 h5
    all_goals try exact False.elim (by dsimp [k] at *; omega)
    · have huj2 (hlt : (j : ℕ) - 2 < 2 * l i) :
          u i ⟨(j : ℕ) - 2, hlt⟩ = x i ⟨(k : ℕ) - 1, by omega⟩ := by
        dsimp only [u]; split_ifs with h
        · congr 1; ext; dsimp [k]; omega
        · exfalso; omega
      rw [huj1, huj2]; module
    · rw [huj1]; module
  · let k : Fin (l i) := ⟨(j : ℕ) / 2, by omega⟩
    have huj : u i j = y i k := by
      have hj0_ne : (j : ℕ) % 2 ≠ 0 := by omega
      simp [u, hj0_ne, k]
    have huj1 (hlt : (j : ℕ) - 1 < 2 * l i) : u i ⟨(j : ℕ) - 1, hlt⟩ = x i k := by
      dsimp only [u]; split_ifs with h
      · congr 1; ext; dsimp [k]; omega
      · exfalso; omega
    rw [huj, hy_act i k]
    split_ifs with h1 h2 h3 h4 h5
    all_goals try exact False.elim (by dsimp [k] at *; omega)
    · have huj2 (hlt : (j : ℕ) - 2 < 2 * l i) :
          u i ⟨(j : ℕ) - 2, hlt⟩ = y i ⟨(k : ℕ) - 1, by omega⟩ := by
        dsimp only [u]; split_ifs with h
        · exfalso; omega
        · congr 1; ext; dsimp [k]; omega
      rw [huj1, huj2]; module
    · rw [huj1]; module

private theorem exists_realJordanBasis_subspace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ω : RealEigenIndex) :
    ∃ (m : ℕ) (spec : Fin m → RealJordanBlock)
      (b : Module.Basis (Σ i : Fin m, Fin (spec i).dim) ℝ (realBlockSubspace B ω)),
      (∀ i, (spec i).IsProper) ∧
      (∀ i j,
        B.mulVecLin (b ⟨i, j⟩ : Fin n → ℝ) =
          ∑ j' : Fin (spec i).dim, (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ)) := by
  rcases ω with lam | ⟨μ, hμ⟩
  · exact exists_realJordanBasis_real B lam
  · exact exists_realJordanBasis_complexPair B μ hμ

end SubspaceBases

/-! ### 5. Existence of the real Jordan normal form -/

section Existence

private theorem sigmaFinsuppAddEquivDFinsupp_invFun_apply {ι : Type*} {η : ι → Type*}
    {N : Type*} [AddZeroClass N] (f : Π₀ i, η i →₀ N) (s : Σ i, η i) :
    (sigmaFinsuppAddEquivDFinsupp.invFun f : (Σ i, η i) →₀ N) s = f s.1 s.2 :=
  rfl

/-- **Real Jordan Normal Form Theorem.** Every real `n × n` square matrix `B` is similar over
`ℝ` to a `PaperLib.Matrix.realJordanMatrix` with proper block specifications (`0 < r` for real
Jordan blocks and `0 < l ∧ 0 < b` for real complex-conjugate Jordan blocks). -/
theorem exists_isSimilar_realJordanMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (p : ℕ) (specs : Fin p → RealJordanBlock) (hsum : ∑ k, (specs k).dim = n),
      (∀ k, (specs k).IsProper) ∧ IsSimilar B (realJordanMatrix specs hsum) := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := B.mulVecLin
  have hindep : iSupIndep (realBlockSubspace B) := iSupIndep_realBlockSubspace B
  have hfin : {ω : RealEigenIndex | realBlockSubspace B ω ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hindep
  let F : Finset RealEigenIndex := hfin.toFinset
  let W : F → Submodule ℝ (Fin n → ℝ) := fun ω ↦ realBlockSubspace B ω.val
  have hW_indep : iSupIndep W := hindep.comp Subtype.coe_injective
  have hW_top : ⨆ ω : F, W ω = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : Submodule ℝ (Fin n → ℝ)) = ⨆ ω : RealEigenIndex, realBlockSubspace B ω :=
        (iSup_realBlockSubspace_eq_top B).symm
      _ ≤ ⨆ ω : F, W ω := by
        refine iSup_le fun ω ↦ ?_
        by_cases hbot : realBlockSubspace B ω = ⊥
        · rw [hbot]; exact bot_le
        · exact le_iSup W ⟨ω, hfin.mem_toFinset.mpr hbot⟩
  let hsub : ∀ ω : F,
      ∃ (m : ℕ) (spec : Fin m → RealJordanBlock)
        (b : Module.Basis (Σ i : Fin m, Fin (spec i).dim) ℝ (W ω)),
        (∀ i, (spec i).IsProper) ∧
        (∀ i j,
          f (b ⟨i, j⟩ : Fin n → ℝ) =
            ∑ j' : Fin (spec i).dim, (spec i).toMatrix j' j • (b ⟨i, j'⟩ : Fin n → ℝ)) :=
    fun ω ↦ exists_realJordanBasis_subspace B ω.val
  let m : F → ℕ := fun ω ↦ (hsub ω).choose
  let spec_ω : ∀ ω : F, Fin (m ω) → RealJordanBlock := fun ω ↦ (hsub ω).choose_spec.choose
  let b_ω : ∀ ω : F, Module.Basis (Σ i : Fin (m ω), Fin (spec_ω ω i).dim) ℝ (W ω) :=
    fun ω ↦ (hsub ω).choose_spec.choose_spec.choose
  have hproper_ω (ω : F) (i : Fin (m ω)) : (spec_ω ω i).IsProper :=
    (hsub ω).choose_spec.choose_spec.choose_spec.1 i
  have hact_ω (ω : F) (i : Fin (m ω)) (j : Fin (spec_ω ω i).dim) :
      f (b_ω ω ⟨i, j⟩ : Fin n → ℝ) =
        ∑ j' : Fin (spec_ω ω i).dim,
          (spec_ω ω i).toMatrix j' j • (b_ω ω ⟨i, j'⟩ : Fin n → ℝ) :=
    (hsub ω).choose_spec.choose_spec.choose_spec.2 i j
  let Ω := Σ ω : F, Fin (m ω)
  let p : ℕ := Fintype.card Ω
  let eΩ : Fin p ≃ Ω := (Fintype.equivFin Ω).symm
  let specs : Fin p → RealJordanBlock := fun k ↦ spec_ω (eΩ k).1 (eΩ k).2
  have hproper (k : Fin p) : (specs k).IsProper := hproper_ω (eΩ k).1 (eΩ k).2
  let e_sum : (Π₀ ω : F, W ω) ≃ₗ[ℝ] (Fin n → ℝ) := hW_indep.linearEquiv hW_top
  let b₀ : Module.Basis (Σ ω : F, Σ i : Fin (m ω), Fin (spec_ω ω i).dim) ℝ (Fin n → ℝ) :=
    (DFinsupp.basis b_ω).map e_sum
  let e_assoc :
      (Σ ω : F, Σ i : Fin (m ω), Fin (spec_ω ω i).dim) ≃
        (Σ x : Ω, Fin (spec_ω x.1 x.2).dim) :=
    (Equiv.sigmaAssoc (fun ω i ↦ Fin (spec_ω ω i).dim)).symm
  let e_perm : (Σ k : Fin p, Fin (specs k).dim) ≃ (Σ x : Ω, Fin (spec_ω x.1 x.2).dim) :=
    @Equiv.sigmaCongrLeft (Fin p) Ω (fun x : Ω ↦ Fin (spec_ω x.1 x.2).dim) eΩ
  let e_blk :
      (Σ ω : F, Σ i : Fin (m ω), Fin (spec_ω ω i).dim) ≃ (Σ k : Fin p, Fin (specs k).dim) :=
    e_assoc.trans e_perm.symm
  let b₁ : Module.Basis (Σ k : Fin p, Fin (specs k).dim) ℝ (Fin n → ℝ) := b₀.reindex e_blk
  have hsum : ∑ k : Fin p, (specs k).dim = n := by
    have hcard := Module.finrank_eq_card_basis b₁
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at hcard
    simp_rw [Fintype.card_fin] at hcard; exact hcard.symm
  let e_idx : (Σ k : Fin p, Fin (specs k).dim) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := b₁.reindex e_idx
  have hDF (ω : F) (x : Σ i : Fin (m ω), Fin (spec_ω ω i).dim) :
      DFinsupp.basis b_ω ⟨ω, x⟩ = DFinsupp.single ω (b_ω ω x) := by
    refine Module.Basis.apply_eq_iff.mpr ?_
    ext ⟨ω', y⟩
    change (sigmaFinsuppAddEquivDFinsupp.invFun
        (DFinsupp.mapRange (fun i ↦ ↑(b_ω i).repr) (fun i ↦ map_zero _)
          (DFinsupp.single ω (b_ω ω x)))) ⟨ω', y⟩ =
      (Finsupp.single (⟨ω, x⟩ : Σ ω : F, Σ i : Fin (m ω), Fin (spec_ω ω i).dim) (1 : ℝ)) ⟨ω', y⟩
    rw [sigmaFinsuppAddEquivDFinsupp_invFun_apply, DFinsupp.mapRange_apply]
    by_cases h : ω = ω'
    · subst h
      rw [DFinsupp.single_eq_same, (b_ω ω).repr_self, Finsupp.single_apply_left sigma_mk_injective]
    · rw [DFinsupp.single_eq_of_ne (Ne.symm h), map_zero, FunLike.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_of_ne (fun heq ↦ h (congrArg Sigma.fst heq).symm)]
  have hb_eq (k : Fin p) (j : Fin (specs k).dim) :
      b (e_idx ⟨k, j⟩) = (b_ω (eΩ k).1 ⟨(eΩ k).2, j⟩ : Fin n → ℝ) := by
    dsimp only [b, b₁, b₀]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.reindex_apply, Module.Basis.map_apply]
    have hsymm : e_blk.symm ⟨k, j⟩ = ⟨(eΩ k).1, ⟨(eΩ k).2, j⟩⟩ := by
      dsimp only [e_blk]; rw [Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
    rw [hsymm, hDF]; dsimp only [e_sum]
    rw [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_single]; rfl
  have hf_act (k : Fin p) (j : Fin (specs k).dim) :
      f (b (e_idx ⟨k, j⟩)) =
        ∑ j' : Fin (specs k).dim, (specs k).toMatrix j' j • b (e_idx ⟨k, j'⟩) := by
    rw [hb_eq k j, hact_ω (eΩ k).1 (eΩ k).2 j]
    exact Finset.sum_congr rfl fun j' _ ↦
      congrArg ((specs k).toMatrix j' j • ·) (hb_eq k j').symm
  have hmat : LinearMap.toMatrix b b f = realJordanMatrix specs hsum := by
    ext x y
    obtain ⟨⟨k₁, j₁⟩, rfl⟩ := e_idx.surjective x
    obtain ⟨⟨k₂, j₂⟩, rfl⟩ := e_idx.surjective y
    rw [LinearMap.toMatrix_apply, hf_act k₂ j₂, map_sum,
      ← FunLike.evalLinearMap_apply ℝ _ (e_idx ⟨k₁, j₁⟩), map_sum]
    simp only [FunLike.evalLinearMap_apply, map_smul, b.repr_self, smul_eq_mul]
    by_cases hk : k₁ = k₂
    · subst hk
      change ∑ j' : Fin (specs k₁).dim,
          (specs k₁).toMatrix j' j₂ * Finsupp.single (e_idx ⟨k₁, j'⟩) (1 : ℝ) (e_idx ⟨k₁, j₁⟩) =
        realJordanMatrix specs hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₂⟩))
      rw [realJordanMatrix_apply_same, Finset.sum_eq_single j₁]
      · simp
      · intro j' _ hj'
        have hne : e_idx ⟨k₁, j'⟩ ≠ e_idx ⟨k₁, j₁⟩ := fun h ↦
          hj' (eq_of_heq (Sigma.mk.inj_iff.mp (e_idx.injective h :
            (⟨k₁, j'⟩ : Σ k : Fin p, Fin (specs k).dim) = ⟨k₁, j₁⟩)).2)
        rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j₁))
    · change ∑ j' : Fin (specs k₂).dim,
          (specs k₂).toMatrix j' j₂ * Finsupp.single (e_idx ⟨k₂, j'⟩) (1 : ℝ) (e_idx ⟨k₁, j₁⟩) =
        realJordanMatrix specs hsum (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j₂⟩))
      rw [realJordanMatrix_apply_ne specs hsum hk]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne : e_idx ⟨k₂, j'⟩ ≠ e_idx ⟨k₁, j₁⟩ :=
        fun h ↦ Ne.symm hk (congrArg Sigma.fst (e_idx.injective h))
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := b.equiv (Pi.basisFun ℝ (Fin n)) (Equiv.refl _)
  have he_conj : e.conj f = (realJordanMatrix specs hsum).mulVecLin := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    rw [LinearEquiv.conj_apply_apply]
    have he_symm : e.symm (Pi.basisFun ℝ (Fin n) j) = b j := by
      dsimp only [e]; rw [Module.Basis.equiv_symm, Module.Basis.equiv_apply]; rfl
    rw [he_symm]
    have hrepr := LinearMap.toMatrix_mulVec_repr b b f (b j)
    rw [hmat, b.repr_self] at hrepr
    have hmul_b : f (b j) = ∑ i, realJordanMatrix specs hsum i j • b i := by
      rw [← b.sum_repr (f (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hrepr, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Finsupp.single_eq_of_ne hl]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
    rw [hmul_b, map_sum]; simp_rw [map_smul]
    have he_b (i : Fin n) : e (b i) = Pi.basisFun ℝ (Fin n) i := by
      dsimp only [e]; rw [Module.Basis.equiv_apply]; rfl
    simp_rw [he_b]; ext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  exact ⟨p, specs, hsum, hproper, IsSimilar.linearEquiv_conj.mpr ⟨e, he_conj⟩⟩

/-- **Symmetric two-factor decomposition.** Every real `n × n` matrix `B` factors as a product
`S₁ * S₂` of two real symmetric matrices `S₁` and `S₂`. -/
theorem exists_isSymm_mul_isSymm_of_realJordan {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) ℝ, S₁.IsSymm ∧ S₂.IsSymm ∧ S₁ * S₂ = B := by
  obtain ⟨p, specs, hsum, _, ⟨P, hP⟩⟩ := exists_isSimilar_realJordanMatrix B
  obtain ⟨L, S, hL, hS, _, hLS⟩ := exists_isSymm_mul_isSymm_realJordanMatrix specs hsum
  refine ⟨P.inv * L * P.invᵀ, P.valᵀ * S * P.val, ?_, ?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hL.eq, mul_assoc]
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, mul_assoc]
  · calc
      P.inv * L * P.invᵀ * (P.valᵀ * S * P.val)
        = P.inv * L * (P.invᵀ * P.valᵀ) * S * P.val := by simp only [mul_assoc]
      _ = P.inv * L * (P.val * P.inv)ᵀ * S * P.val := by rw [← transpose_mul]
      _ = P.inv * (L * S) * P.val := by simp [mul_assoc]
      _ = P.inv * (P.val * B * P.inv) * P.val := by rw [hLS, hP]
      _ = B := by simp [mul_assoc]

end Existence

/-! ### 6. Concrete Fin 4 witness -/

section Witness

/-- Concrete `Fin 4` witness verifying that `PaperLib.Matrix.realComplexJordanBlock 2 a b` (for
`0 < b`) is a proper `PaperLib.Matrix.realJordanMatrix` with `p = 1` block. -/
private theorem exists_isSimilar_realJordanMatrix_fin_four_witness (a b : ℝ) (hb : 0 < b) :
    ∃ (p : ℕ) (specs : Fin p → RealJordanBlock) (hsum : ∑ k, (specs k).dim = 4),
      (∀ k, (specs k).IsProper) ∧
        realComplexJordanBlock 2 a b = realJordanMatrix specs hsum ∧
        _root_.Matrix.IsSimilar (realComplexJordanBlock 2 a b) (realJordanMatrix specs hsum) := by
  let specs : Fin 1 → RealJordanBlock := ![RealJordanBlock.complexPair 2 a b]
  have hsum : ∑ k, (specs k).dim = 4 := by simp [specs]
  have heq : realComplexJordanBlock 2 a b = realJordanMatrix specs hsum :=
    realComplexJordanBlock_eq_realJordanMatrix 2 a b
  refine ⟨1, specs, hsum, fun k ↦ ?_, heq, ?_⟩
  · fin_cases k
    exact ⟨by decide, hb⟩
  · rw [heq]

end Witness

end PaperLib.Matrix
