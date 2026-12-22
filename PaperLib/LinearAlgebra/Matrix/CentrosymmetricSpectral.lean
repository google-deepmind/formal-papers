/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Parity Projections, Weaver Eigenbases, and Square Roots of Centrosymmetric Matrices

This module develops the parity-adapted spectral theory of centrosymmetric matrices:

1. **Parity projections and invariant subspaces**: over any ring `K` with `Invertible (2 : K)`,
   the symmetric and skew-symmetric parity projectors `Matrix.parityProjPos` and
   `Matrix.parityProjNeg` partition vectors into `Matrix.revSymmSubmodule` and
   `Matrix.revSkewSymmSubmodule` (and into orthogonal complements
   `Matrix.revSymmEuclideanSubmodule` and `Matrix.revSkewSymmEuclideanSubmodule` in
   `EuclideanSpace ℝ (Fin n)`), commuting with centrosymmetric matrices and intertwining
   skew-centrosymmetric matrices.
2. **Weaver's orthonormal eigenbasis theorem**: every real symmetric centrosymmetric matrix
   admits an orthonormal eigenbasis whose vectors are each symmetric (`Matrix.IsRevSymmVec`) or
   skew-symmetric (`Matrix.IsRevSkewSymmVec`), together with the corresponding orthogonal
   diagonalization `A = Q * diagonal lam * Qᵀ`.
3. **One-dimensional eigenspaces and repeated-eigenvalue counterexamples**: every eigenvector in a
   one-dimensional eigenspace of a centrosymmetric matrix over a field has definite parity,
   whereas repeated eigenvalues permit mixed-parity eigenvectors even for non-scalar positive
   definite matrices (`diagonal ![1, 2, 1]`).
4. **Centrosymmetry of matrix square roots and inverse square roots**: for every real symmetric
   centrosymmetric positive semidefinite matrix `A`, `CFC.sqrt A` is centrosymmetric (and when
   `A.PosDef`, both `CFC.sqrt A` and `hA.invSqrt` are symmetric, positive definite, and
   centrosymmetric).

## Main declarations

* `Matrix.parityProjPos`, `Matrix.parityProjNeg`, `Matrix.parityProjPos_add_parityProjNeg`,
  `Matrix.parityProjPos_sub_parityProjNeg`, `Matrix.parityProjPos_mul_self`,
  `Matrix.parityProjNeg_mul_self`, `Matrix.parityProjPos_mul_parityProjNeg`,
  `Matrix.parityProjNeg_mul_parityProjPos`: algebraic parity projectors `P₊ = (1/2)(1 + J)` and
  `P₋ = (1/2)(1 - J)`.
* `Matrix.revSymmSubmodule`, `Matrix.revSkewSymmSubmodule`,
  `Matrix.revSymmEuclideanSubmodule`, `Matrix.revSkewSymmEuclideanSubmodule`: submodules of
  symmetric and skew-symmetric vectors, their orthogonal direct-sum decomposition, and invariance
  under centrosymmetric matrices.
* `Matrix.IsCentrosymmetric.exists_orthonormalBasis_eigenvector_parity`,
  `Matrix.IsCentrosymmetric.exists_orthogonal_diagonal_parity`: Weaver's parity-adapted
  orthonormal eigenbasis and orthogonal diagonalization theorem.
* `Matrix.IsCentrosymmetric.mem_revSymm_or_revSkewSymm_of_finrank_eigenspace_eq_one`,
  `Matrix.exists_posDef_centrosymmetric_eigenvector_not_parity_fin_two`,
  `Matrix.exists_nonscalar_posDef_centrosymmetric_eigenvector_not_parity_fin_three`: simple
  eigenspace parity and sharpness counterexamples at repeated eigenvalues.
* `Matrix.IsCentrosymmetric.cfc_sqrt`, `Matrix.PosDef.cfc_sqrt_posDef`,
  `Matrix.IsCentrosymmetric.invSqrt`: centrosymmetry of the positive semidefinite square root
  and positive definite inverse square root.

## Literature references

* J. R. Weaver, *Centrosymmetric (cross-symmetric) matrices, their basic properties, eigenvalues,
  and eigenvectors*, Amer. Math. Monthly 92 (1985), 711–717, Theorem 11.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013, §7.2.

## References

* Cleonice F. Bracciali, Glalco S. Costa, Teresa E. Pérez, *Centrosymmetric and reverse matrices
  in bivariate orthogonal polynomials*, arXiv:2310.08239 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (reversal reversal_transpose reversal_mul_self)

/-! ### 1. Parity projections and invariant parity subspaces -/

section ParityProjections

variable (n : ℕ) (K : Type*)

/-- The symmetric (even) parity projection matrix `(1 / 2) • (1 + PaperLib.Matrix.reversal n K)`
over any ring with `Invertible (2 : K)`. -/
def parityProjPos [Ring K] [Invertible (2 : K)] : Matrix (Fin n) (Fin n) K :=
  ⅟(2 : K) • (1 + reversal n K)

/-- The skew-symmetric (odd) parity projection matrix
`(1 / 2) • (1 - PaperLib.Matrix.reversal n K)` over any ring with `Invertible (2 : K)`. -/
def parityProjNeg [Ring K] [Invertible (2 : K)] : Matrix (Fin n) (Fin n) K :=
  ⅟(2 : K) • (1 - reversal n K)

/-- Definitional expansion of `Matrix.parityProjPos`. -/
theorem parityProjPos_def [Ring K] [Invertible (2 : K)] :
    parityProjPos n K = ⅟(2 : K) • (1 + reversal n K) := by
  rfl

/-- Definitional expansion of `Matrix.parityProjNeg`. -/
theorem parityProjNeg_def [Ring K] [Invertible (2 : K)] :
    parityProjNeg n K = ⅟(2 : K) • (1 - reversal n K) := by
  rfl

/-- Entrywise evaluation of `Matrix.parityProjPos`. -/
@[simp]
theorem parityProjPos_apply [Ring K] [Invertible (2 : K)] (i j : Fin n) :
    parityProjPos n K i j =
      ⅟(2 : K) * ((1 : Matrix (Fin n) (Fin n) K) i j + reversal n K i j) := by
  rfl

/-- Entrywise evaluation of `Matrix.parityProjNeg`. -/
@[simp]
theorem parityProjNeg_apply [Ring K] [Invertible (2 : K)] (i j : Fin n) :
    parityProjNeg n K i j =
      ⅟(2 : K) * ((1 : Matrix (Fin n) (Fin n) K) i j - reversal n K i j) := by
  rfl

variable {n K}

private lemma invOf_two_smul_add_smul [Ring K] [Invertible (2 : K)] {M : Type*} [AddCommGroup M]
    [Module K M] (x : M) : ⅟(2 : K) • x + ⅟(2 : K) • x = x := by
  rw [← add_smul, ← two_smul K, smul_eq_mul, mul_invOf_self, one_smul]

private lemma invOf_two_smul_two [Ring K] [Invertible (2 : K)] {M : Type*} [AddCommGroup M]
    [Module K M] (x : M) : ⅟(2 : K) • (2 • x) = x := by
  rw [two_nsmul, smul_add, invOf_two_smul_add_smul]

private lemma invOf_two_mul_invOf_two_two [Ring K] [Invertible (2 : K)]
    (A : Matrix (Fin n) (Fin n) K) :
    ⅟(2 : K) • (⅟(2 : K) • (A + A)) = ⅟(2 : K) • A := by
  rw [← two_nsmul, invOf_two_smul_two]

/-- `Matrix.parityProjPos` and `Matrix.parityProjNeg` sum to the identity matrix. -/
@[simp]
theorem parityProjPos_add_parityProjNeg [Ring K] [Invertible (2 : K)] :
    parityProjPos n K + parityProjNeg n K = 1 := by
  rw [parityProjPos_def, parityProjNeg_def, ← smul_add, add_add_sub_cancel, ← two_nsmul,
    invOf_two_smul_two]

/-- `Matrix.parityProjPos - Matrix.parityProjNeg` recovers `PaperLib.Matrix.reversal n K`. -/
@[simp]
theorem parityProjPos_sub_parityProjNeg [Ring K] [Invertible (2 : K)] :
    parityProjPos n K - parityProjNeg n K = reversal n K := by
  rw [parityProjPos_def, parityProjNeg_def, ← smul_sub, add_sub_sub_cancel, ← two_nsmul,
    invOf_two_smul_two]

/-- `Matrix.parityProjPos` is symmetric. -/
@[simp]
theorem parityProjPos_transpose [Ring K] [Invertible (2 : K)] :
    (parityProjPos n K)ᵀ = parityProjPos n K := by
  rw [parityProjPos_def, transpose_smul, transpose_add, transpose_one, reversal_transpose]

/-- `Matrix.parityProjNeg` is symmetric. -/
@[simp]
theorem parityProjNeg_transpose [Ring K] [Invertible (2 : K)] :
    (parityProjNeg n K)ᵀ = parityProjNeg n K := by
  rw [parityProjNeg_def, transpose_smul, transpose_sub, transpose_one, reversal_transpose]

/-- `Matrix.parityProjPos` is idempotent. -/
@[simp]
theorem parityProjPos_mul_self [CommRing K] [Invertible (2 : K)] :
    parityProjPos n K * parityProjPos n K = parityProjPos n K := by
  rw [parityProjPos_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, reversal_mul_self]
  have h :
      (1 + reversal n K + (reversal n K + 1)) = (1 + reversal n K) + (1 + reversal n K) := by
    abel
  rw [h, invOf_two_mul_invOf_two_two]

/-- `Matrix.parityProjNeg` is idempotent. -/
@[simp]
theorem parityProjNeg_mul_self [CommRing K] [Invertible (2 : K)] :
    parityProjNeg n K * parityProjNeg n K = parityProjNeg n K := by
  rw [parityProjNeg_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, reversal_mul_self]
  have h :
      (1 - reversal n K - (reversal n K - 1)) = (1 - reversal n K) + (1 - reversal n K) := by
    abel
  rw [h, invOf_two_mul_invOf_two_two]

/-- `Matrix.parityProjPos` and `Matrix.parityProjNeg` are mutually orthogonal (`P₊ * P₋ = 0`). -/
@[simp]
theorem parityProjPos_mul_parityProjNeg [CommRing K] [Invertible (2 : K)] :
    parityProjPos n K * parityProjNeg n K = 0 := by
  rw [parityProjPos_def, parityProjNeg_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    reversal_mul_self]
  have h : (1 - reversal n K + (reversal n K - 1)) = 0 := by abel
  rw [h, smul_zero, smul_zero]

/-- `Matrix.parityProjNeg` and `Matrix.parityProjPos` are mutually orthogonal (`P₋ * P₊ = 0`). -/
@[simp]
theorem parityProjNeg_mul_parityProjPos [CommRing K] [Invertible (2 : K)] :
    parityProjNeg n K * parityProjPos n K = 0 := by
  rw [parityProjPos_def, parityProjNeg_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    reversal_mul_self]
  have h : (1 + reversal n K - (reversal n K + 1)) = 0 := by abel
  rw [h, smul_zero, smul_zero]

/-- `PaperLib.Matrix.reversal` fixes `Matrix.parityProjPos` on the left. -/
@[simp]
theorem reversal_mul_parityProjPos [CommRing K] [Invertible (2 : K)] :
    reversal n K * parityProjPos n K = parityProjPos n K := by
  rw [parityProjPos_def, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, reversal_mul_self,
    add_comm]

/-- `PaperLib.Matrix.reversal` negates `Matrix.parityProjNeg` on the left. -/
@[simp]
theorem reversal_mul_parityProjNeg [CommRing K] [Invertible (2 : K)] :
    reversal n K * parityProjNeg n K = -parityProjNeg n K := by
  rw [parityProjNeg_def, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, reversal_mul_self,
    ← neg_sub, smul_neg]

/-- A centrosymmetric matrix commutes with `Matrix.parityProjPos`. -/
theorem IsCentrosymmetric.mul_parityProjPos [CommRing K] [Invertible (2 : K)]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsCentrosymmetric) :
    A * parityProjPos n K = parityProjPos n K * A := by
  have hcomm := (isCentrosymmetric_iff_mul_reversal A).mp hA
  rw [parityProjPos_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, hcomm]

/-- A centrosymmetric matrix commutes with `Matrix.parityProjNeg`. -/
theorem IsCentrosymmetric.mul_parityProjNeg [CommRing K] [Invertible (2 : K)]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsCentrosymmetric) :
    A * parityProjNeg n K = parityProjNeg n K * A := by
  have hcomm := (isCentrosymmetric_iff_mul_reversal A).mp hA
  rw [parityProjNeg_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hcomm]

/-- A skew-centrosymmetric matrix intertwines `Matrix.parityProjPos` and `Matrix.parityProjNeg`. -/
theorem IsSkewCentrosymmetric.mul_parityProjPos [CommRing K] [Invertible (2 : K)]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSkewCentrosymmetric) :
    A * parityProjPos n K = parityProjNeg n K * A := by
  have hanti := (isSkewCentrosymmetric_iff_reversal_mul_eq_neg_mul_reversal A).mp hA
  have hAR : A * reversal n K = -(reversal n K * A) := by
    rw [hanti, neg_neg]
  rw [parityProjPos_def, parityProjNeg_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hAR, sub_eq_add_neg]

/-- A skew-centrosymmetric matrix intertwines `Matrix.parityProjNeg` and `Matrix.parityProjPos`. -/
theorem IsSkewCentrosymmetric.mul_parityProjNeg [CommRing K] [Invertible (2 : K)]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSkewCentrosymmetric) :
    A * parityProjNeg n K = parityProjPos n K * A := by
  have hanti := (isSkewCentrosymmetric_iff_reversal_mul_eq_neg_mul_reversal A).mp hA
  have hAR : A * reversal n K = -(reversal n K * A) := by
    rw [hanti, neg_neg]
  rw [parityProjNeg_def, parityProjPos_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hAR, sub_neg_eq_add]

end ParityProjections

/-! ### 2. Parity submodules and Euclidean orthogonal decomposition -/

section ParitySubmodules

variable (n : ℕ) (K : Type*)

/-- The `K`-submodule of symmetric vectors (`Matrix.IsRevSymmVec v`) in `Fin n → K`. -/
def revSymmSubmodule [CommSemiring K] : Submodule K (Fin n → K) where
  carrier := {v | IsRevSymmVec v}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isRevSymmVec_def]
    rfl
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, isRevSymmVec_iff_apply] at hu hv ⊢
    intro i
    simp [hu i, hv i]
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq, isRevSymmVec_iff_apply] at hv ⊢
    intro i
    simp [hv i]

/-- Membership in `Matrix.revSymmSubmodule` is `Matrix.IsRevSymmVec`. -/
@[simp]
theorem mem_revSymmSubmodule [CommSemiring K] {v : Fin n → K} :
    v ∈ revSymmSubmodule n K ↔ IsRevSymmVec v := by
  rfl

/-- The `K`-submodule of skew-symmetric vectors (`Matrix.IsRevSkewSymmVec v`) in `Fin n → K`. -/
def revSkewSymmSubmodule [CommRing K] : Submodule K (Fin n → K) where
  carrier := {v | IsRevSkewSymmVec v}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isRevSkewSymmVec_iff_apply]
    intro i
    simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, isRevSkewSymmVec_iff_apply] at hu hv ⊢
    intro i
    simp only [Pi.add_apply, hu i, hv i]
    abel
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq, isRevSkewSymmVec_iff_apply] at hv ⊢
    intro i
    simp [hv i]

/-- Membership in `Matrix.revSkewSymmSubmodule` is `Matrix.IsRevSkewSymmVec`. -/
@[simp]
theorem mem_revSkewSymmSubmodule [CommRing K] {v : Fin n → K} :
    v ∈ revSkewSymmSubmodule n K ↔ IsRevSkewSymmVec v := by
  rfl

variable {n K}

/-- Projecting any vector by `Matrix.parityProjPos` yields a symmetric vector. -/
theorem parityProjPos_mulVec_mem [CommRing K] [Invertible (2 : K)] (v : Fin n → K) :
    parityProjPos n K *ᵥ v ∈ revSymmSubmodule n K := by
  rw [mem_revSymmSubmodule, isRevSymmVec_iff_reversal_mulVec, mulVec_mulVec,
    reversal_mul_parityProjPos]

/-- Projecting any vector by `Matrix.parityProjNeg` yields a skew-symmetric vector. -/
theorem parityProjNeg_mulVec_mem [CommRing K] [Invertible (2 : K)] (v : Fin n → K) :
    parityProjNeg n K *ᵥ v ∈ revSkewSymmSubmodule n K := by
  rw [mem_revSkewSymmSubmodule, isRevSkewSymmVec_iff_reversal_mulVec, mulVec_mulVec,
    reversal_mul_parityProjNeg, neg_mulVec]

/-- Every vector decomposes as `P₊ *ᵥ v + P₋ *ᵥ v`. -/
theorem parityProjPos_mulVec_add_parityProjNeg_mulVec [Ring K] [Invertible (2 : K)]
    (v : Fin n → K) :
    parityProjPos n K *ᵥ v + parityProjNeg n K *ᵥ v = v := by
  rw [← add_mulVec, parityProjPos_add_parityProjNeg, one_mulVec]

/-- Symmetric and skew-symmetric subspaces have trivial intersection when `2` is invertible. -/
theorem revSymmSubmodule_inf_revSkewSymmSubmodule [CommRing K] [Invertible (2 : K)] :
    revSymmSubmodule n K ⊓ revSkewSymmSubmodule n K = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rcases hv with ⟨hpos, hneg⟩
  change v ∈ revSymmSubmodule n K at hpos
  change v ∈ revSkewSymmSubmodule n K at hneg
  rw [mem_revSymmSubmodule, isRevSymmVec_iff_reversal_mulVec] at hpos
  rw [mem_revSkewSymmSubmodule, isRevSkewSymmVec_iff_reversal_mulVec] at hneg
  have hvneg : v = -v := hpos.symm.trans hneg
  have h2v : (2 : ℕ) • v = 0 := by
    rw [two_nsmul]
    calc
      v + v = v + (-v) := by nth_rw 2 [hvneg]
      _ = 0 := add_neg_cancel v
  rw [Submodule.mem_bot]
  have hinv := congrArg (fun x ↦ ⅟(2 : K) • x) h2v
  rw [invOf_two_smul_two, smul_zero] at hinv
  exact hinv

/-- Symmetric and skew-symmetric subspaces span `Fin n → K` when `2` is invertible. -/
theorem revSymmSubmodule_sup_revSkewSymmSubmodule [CommRing K] [Invertible (2 : K)] :
    revSymmSubmodule n K ⊔ revSkewSymmSubmodule n K = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← parityProjPos_mulVec_add_parityProjNeg_mulVec v]
  exact Submodule.add_mem_sup (parityProjPos_mulVec_mem v) (parityProjNeg_mulVec_mem v)

/-- The symmetric vector subspace inside `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def revSymmEuclideanSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (revSymmSubmodule n ℝ).comap (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

/-- Membership in `Matrix.revSymmEuclideanSubmodule` means `Matrix.IsRevSymmVec` of coordinates. -/
@[simp]
theorem mem_revSymmEuclideanSubmodule {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ revSymmEuclideanSubmodule n ↔ IsRevSymmVec v.ofLp := by
  rfl

/-- The skew-symmetric vector subspace inside `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def revSkewSymmEuclideanSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (revSkewSymmSubmodule n ℝ).comap (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

/-- Membership in `Matrix.revSkewSymmEuclideanSubmodule` means `Matrix.IsRevSkewSymmVec` of
coordinates. -/
@[simp]
theorem mem_revSkewSymmEuclideanSubmodule {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ revSkewSymmEuclideanSubmodule n ↔ IsRevSkewSymmVec v.ofLp := by
  rfl

/-- Every symmetric vector is orthogonal to every skew-symmetric vector in
`EuclideanSpace ℝ (Fin n)`. -/
theorem inner_eq_zero_of_mem_revSymm_of_mem_revSkewSymm {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ revSymmEuclideanSubmodule n)
    (hw : w ∈ revSkewSymmEuclideanSubmodule n) :
    inner ℝ u w = 0 := by
  rw [mem_revSymmEuclideanSubmodule, isRevSymmVec_iff_apply] at hu
  rw [mem_revSkewSymmEuclideanSubmodule, isRevSkewSymmVec_iff_apply] at hw
  have hsum : inner ℝ u w = -inner ℝ u w := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc
      ∑ i : Fin n, w.ofLp i * u.ofLp i = ∑ i : Fin n, w.ofLp i.rev * u.ofLp i.rev :=
        (Equiv.sum_comp Fin.revPerm fun i ↦ w.ofLp i * u.ofLp i).symm
      _ = ∑ i : Fin n, (-w.ofLp i) * u.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hw i, hu i]
      _ = -∑ i : Fin n, w.ofLp i * u.ofLp i := by simp [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The Euclidean symmetric and skew-symmetric subspaces have trivial intersection. -/
theorem revSymmEuclideanSubmodule_inf_revSkewSymmEuclideanSubmodule (n : ℕ) :
    revSymmEuclideanSubmodule n ⊓ revSkewSymmEuclideanSubmodule n = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hzero : inner ℝ v v = 0 :=
    inner_eq_zero_of_mem_revSymm_of_mem_revSkewSymm hv.1 hv.2
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp hzero

/-- The Euclidean symmetric and skew-symmetric subspaces span `EuclideanSpace ℝ (Fin n)`. -/
theorem revSymmEuclideanSubmodule_sup_revSkewSymmEuclideanSubmodule (n : ℕ) :
    revSymmEuclideanSubmodule n ⊔ revSkewSymmEuclideanSubmodule n = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let vp : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (parityProjPos n ℝ *ᵥ v.ofLp)
  let vm : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (parityProjNeg n ℝ *ᵥ v.ofLp)
  have hvp : vp ∈ revSymmEuclideanSubmodule n := by
    rw [mem_revSymmEuclideanSubmodule]
    exact parityProjPos_mulVec_mem v.ofLp
  have hvm : vm ∈ revSkewSymmEuclideanSubmodule n := by
    rw [mem_revSkewSymmEuclideanSubmodule]
    exact parityProjNeg_mulVec_mem v.ofLp
  have hv_eq : v = vp + vm := by
    ext i
    have hsum := congrFun (parityProjPos_mulVec_add_parityProjNeg_mulVec v.ofLp) i
    simpa [vp, vm] using hsum.symm
  rw [hv_eq]
  exact Submodule.add_mem_sup hvp hvm

/-- Dimensions of `revSymmEuclideanSubmodule n` and `revSkewSymmEuclideanSubmodule n` sum to `n`. -/
theorem finrank_revSymm_add_finrank_revSkewSymm (n : ℕ) :
    Module.finrank ℝ (revSymmEuclideanSubmodule n) +
      Module.finrank ℝ (revSkewSymmEuclideanSubmodule n) = n := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (revSymmEuclideanSubmodule n) (revSkewSymmEuclideanSubmodule n)
  rw [revSymmEuclideanSubmodule_sup_revSkewSymmEuclideanSubmodule,
    revSymmEuclideanSubmodule_inf_revSkewSymmEuclideanSubmodule,
    finrank_top, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h
  exact h.symm

/-- A real centrosymmetric matrix preserves `Matrix.revSymmEuclideanSubmodule`. -/
theorem IsCentrosymmetric.toEuclideanLin_mem_revSymm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsCentrosymmetric)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ revSymmEuclideanSubmodule n) :
    Matrix.toEuclideanLin A v ∈ revSymmEuclideanSubmodule n := by
  rw [mem_revSymmEuclideanSubmodule] at hv ⊢
  simpa [Matrix.toLpLin_apply] using hA.mulVec_symm hv

/-- A real centrosymmetric matrix preserves `Matrix.revSkewSymmEuclideanSubmodule`. -/
theorem IsCentrosymmetric.toEuclideanLin_mem_revSkewSymm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsCentrosymmetric)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ revSkewSymmEuclideanSubmodule n) :
    Matrix.toEuclideanLin A v ∈ revSkewSymmEuclideanSubmodule n := by
  rw [mem_revSkewSymmEuclideanSubmodule] at hv ⊢
  simpa [Matrix.toLpLin_apply] using hA.mulVec_skewSymm hv

end ParitySubmodules

/-! ### 3. Weaver's parity-adapted orthonormal eigenbasis theorem -/

section WeaverEigenbasis

private noncomputable def parityConcatBasis {n p q : ℕ} (hpq : p + q = n)
    (Vp Vm : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (bp : OrthonormalBasis (Fin p) ℝ Vp) (bm : OrthonormalBasis (Fin q) ℝ Vm)
    (hortho : ∀ i j,
      inner ℝ (bp i : EuclideanSpace ℝ (Fin n)) (bm j : EuclideanSpace ℝ (Fin n)) = 0)
    (hsup : Vp ⊔ Vm = ⊤) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    match finSumFinEquiv.symm (finCongr hpq.symm k) with
    | Sum.inl i => (bp i : EuclideanSpace ℝ (Fin n))
    | Sum.inr j => (bm j : EuclideanSpace ℝ (Fin n))
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨fun k ↦ ?_, fun {k₁ k₂} hne ↦ ?_⟩
    · simp only [v]
      cases hk : finSumFinEquiv.symm (finCongr hpq.symm k) with
      | inl i => exact (Submodule.norm_coe (bp i)).trans (bp.orthonormal.1 i)
      | inr j => exact (Submodule.norm_coe (bm j)).trans (bm.orthonormal.1 j)
    · simp only [v]
      cases hk1 : finSumFinEquiv.symm (finCongr hpq.symm k₁) with
      | inl i₁ =>
        cases hk2 : finSumFinEquiv.symm (finCongr hpq.symm k₂) with
        | inl i₂ =>
          have hi : i₁ ≠ i₂ := by
            rintro rfl
            apply hne
            apply (finCongr hpq.symm).injective
            apply finSumFinEquiv.symm.injective
            rw [hk1, hk2]
          simpa using bp.orthonormal.2 hi
        | inr j₂ => exact hortho i₁ j₂
      | inr j₁ =>
        cases hk2 : finSumFinEquiv.symm (finCongr hpq.symm k₂) with
        | inl i₂ =>
          rw [real_inner_comm]
          exact hortho i₂ j₁
        | inr j₂ =>
          have hj : j₁ ≠ j₂ := by
            rintro rfl
            apply hne
            apply (finCongr hpq.symm).injective
            apply finSumFinEquiv.symm.injective
            rw [hk1, hk2]
          simpa using bm.orthonormal.2 hj
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have h1 : ∀ i, (bp i : EuclideanSpace ℝ (Fin n)) ∈ Set.range v := fun i ↦
      ⟨(finCongr hpq.symm).symm (finSumFinEquiv (Sum.inl i)), by simp [v]⟩
    have h2 : ∀ j, (bm j : EuclideanSpace ℝ (Fin n)) ∈ Set.range v := fun j ↦
      ⟨(finCongr hpq.symm).symm (finSumFinEquiv (Sum.inr j)), by simp [v]⟩
    have hVp_le : Vp ≤ Submodule.span ℝ (Set.range v) := by
      intro x hx
      let x' : Vp := ⟨x, hx⟩
      have hx_eq : x' = ∑ i : Fin p, (bp.repr x').ofLp i • bp i := (bp.sum_repr x').symm
      have hval :
          x = ∑ i : Fin p, (bp.repr x').ofLp i • (bp i : EuclideanSpace ℝ (Fin n)) := by
        simpa [x'] using congrArg Subtype.val hx_eq
      rw [hval]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (h1 i))
    have hVm_le : Vm ≤ Submodule.span ℝ (Set.range v) := by
      intro x hx
      let x' : Vm := ⟨x, hx⟩
      have hx_eq : x' = ∑ j : Fin q, (bm.repr x').ofLp j • bm j := (bm.sum_repr x').symm
      have hval :
          x = ∑ j : Fin q, (bm.repr x').ofLp j • (bm j : EuclideanSpace ℝ (Fin n)) := by
        simpa [x'] using congrArg Subtype.val hx_eq
      rw [hval]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (h2 j))
    rw [← hsup]
    exact sup_le hVp_le hVm_le
  OrthonormalBasis.mk hv_ortho hv_span

/-- **Weaver's parity-adapted orthonormal eigenbasis theorem**: every real symmetric
centrosymmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` admits an orthonormal eigenbasis of
`EuclideanSpace ℝ (Fin n)` in which every eigenvector is either symmetric (`IsRevSymmVec`) or
skew-symmetric (`IsRevSkewSymmVec`). -/
theorem IsCentrosymmetric.exists_orthonormalBasis_eigenvector_parity {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hCentro : A.IsCentrosymmetric) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      (∀ k : Fin n, A *ᵥ (b k).ofLp = lam k • (b k).ofLp) ∧
        ∀ k : Fin n, IsRevSymmVec (b k).ofLp ∨ IsRevSkewSymmVec (b k).ofLp := by
  let Vp := revSymmEuclideanSubmodule n
  let Vm := revSkewSymmEuclideanSubmodule n
  let p := Module.finrank ℝ Vp
  let q := Module.finrank ℝ Vm
  have hpq : p + q = n := finrank_revSymm_add_finrank_revSkewSymm n
  have hAsymm : (Matrix.toEuclideanLin A).IsSymmetric := by
    rw [isSymmetric_toEuclideanLin_iff]
    exact hSymm
  have hVp_inv : ∀ v ∈ Vp, Matrix.toEuclideanLin A v ∈ Vp := fun v hv ↦
    hCentro.toEuclideanLin_mem_revSymm hv
  have hVm_inv : ∀ v ∈ Vm, Matrix.toEuclideanLin A v ∈ Vm := fun v hv ↦
    hCentro.toEuclideanLin_mem_revSkewSymm hv
  let Tp : Module.End ℝ Vp := (Matrix.toEuclideanLin A).restrict hVp_inv
  let Tm : Module.End ℝ Vm := (Matrix.toEuclideanLin A).restrict hVm_inv
  have hTp : Tp.IsSymmetric := hAsymm.restrict_invariant hVp_inv
  have hTm : Tm.IsSymmetric := hAsymm.restrict_invariant hVm_inv
  let bp : OrthonormalBasis (Fin p) ℝ Vp := hTp.eigenvectorBasis rfl
  let bm : OrthonormalBasis (Fin q) ℝ Vm := hTm.eigenvectorBasis rfl
  let b := parityConcatBasis hpq Vp Vm bp bm
    (fun i j ↦ inner_eq_zero_of_mem_revSymm_of_mem_revSkewSymm (bp i).property (bm j).property)
    (revSymmEuclideanSubmodule_sup_revSkewSymmEuclideanSubmodule n)
  let lam : Fin n → ℝ := fun k ↦
    match finSumFinEquiv.symm (finCongr hpq.symm k) with
    | Sum.inl i => hTp.eigenvalues rfl i
    | Sum.inr j => hTm.eigenvalues rfl j
  refine ⟨b, lam, ?_, ?_⟩
  · intro k
    have hb_def : b k =
        match finSumFinEquiv.symm (finCongr hpq.symm k) with
        | Sum.inl i => (bp i : EuclideanSpace ℝ (Fin n))
        | Sum.inr j => (bm j : EuclideanSpace ℝ (Fin n)) := by
      simp [b, parityConcatBasis]
    rw [hb_def]
    cases hk : finSumFinEquiv.symm (finCongr hpq.symm k) with
    | inl i =>
      have hlam : lam k = hTp.eigenvalues rfl i := by
        dsimp only [lam]
        rw [hk]
      have heig : Tp (bp i) = (hTp.eigenvalues rfl i) • bp i := hTp.apply_eigenvectorBasis rfl i
      have hval := congrArg Subtype.val heig
      change Matrix.toEuclideanLin A (bp i : EuclideanSpace ℝ (Fin n)) =
        (hTp.eigenvalues rfl i) • (bp i : EuclideanSpace ℝ (Fin n)) at hval
      rw [hlam]
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hval
    | inr j =>
      have hlam : lam k = hTm.eigenvalues rfl j := by
        dsimp only [lam]
        rw [hk]
      have heig : Tm (bm j) = (hTm.eigenvalues rfl j) • bm j := hTm.apply_eigenvectorBasis rfl j
      have hval := congrArg Subtype.val heig
      change Matrix.toEuclideanLin A (bm j : EuclideanSpace ℝ (Fin n)) =
        (hTm.eigenvalues rfl j) • (bm j : EuclideanSpace ℝ (Fin n)) at hval
      rw [hlam]
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hval
  · intro k
    have hb_def : b k =
        match finSumFinEquiv.symm (finCongr hpq.symm k) with
        | Sum.inl i => (bp i : EuclideanSpace ℝ (Fin n))
        | Sum.inr j => (bm j : EuclideanSpace ℝ (Fin n)) := by
      simp [b, parityConcatBasis]
    rw [hb_def]
    cases hk : finSumFinEquiv.symm (finCongr hpq.symm k) with
    | inl i =>
      exact Or.inl ((mem_revSymmEuclideanSubmodule).mp (bp i).property)
    | inr j =>
      exact Or.inr ((mem_revSkewSymmEuclideanSubmodule).mp (bm j).property)

/-- Orthogonal matrix diagonalization form of Weaver's theorem: every real symmetric
centrosymmetric matrix factors as `Q * diagonal lam * Qᵀ` with `Q` orthogonal and every column of
`Q` symmetric or skew-symmetric. -/
theorem IsCentrosymmetric.exists_orthogonal_diagonal_parity {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hCentro : A.IsCentrosymmetric) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * diagonal lam * Qᵀ ∧
        ∀ k : Fin n, IsRevSymmVec (fun i ↦ Q i k) ∨ IsRevSkewSymmVec (fun i ↦ Q i k) := by
  obtain ⟨b, lam, heig, hpar⟩ := hCentro.exists_orthonormalBasis_eigenvector_parity hSymm
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (b k).ofLp i
  have hQ_T_mul : Qᵀ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hortho := (orthonormal_iff_ite.mp b.orthonormal) j k
    simpa [Q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, eq_comm] using
      hortho
  have hQ_mul_T : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_T_mul
  have hAQ : A * Q = Q * diagonal lam := by
    ext i k
    have hmulVec : (A *ᵥ (b k).ofLp) i = lam k * (b k).ofLp i := by
      simpa using congrFun (heig k) i
    calc
      (A * Q) i k = ∑ r : Fin n, A i r * Q r k := Matrix.mul_apply
      _ = (A *ᵥ (b k).ofLp) i := rfl
      _ = lam k * (b k).ofLp i := hmulVec
      _ = (Q * diagonal lam) i k := by
        simp [Q, Matrix.mul_diagonal, mul_comm]
  have hfac : A = Q * diagonal lam * Qᵀ := by
    calc
      A = A * (Q * Qᵀ) := by rw [hQ_mul_T, Matrix.mul_one]
      _ = (A * Q) * Qᵀ := by rw [Matrix.mul_assoc]
      _ = Q * diagonal lam * Qᵀ := by rw [hAQ]
  refine ⟨Q, lam, hQ_T_mul, hQ_mul_T, hfac, fun k ↦ ?_⟩
  simpa [Q] using hpar k

end WeaverEigenbasis

/-! ### 4. Simple-eigenspace parity and repeated-eigenvalue counterexamples -/

section SimpleEigenspaceAndCounterexamples

/-- Every eigenvector in a one-dimensional eigenspace of a centrosymmetric matrix over a field is
either symmetric or skew-symmetric. -/
theorem IsCentrosymmetric.mem_revSymm_or_revSkewSymm_of_finrank_eigenspace_eq_one {n : ℕ}
    {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} (hCentro : A.IsCentrosymmetric)
    {μ : K} (hdim : Module.finrank K (Module.End.eigenspace (Matrix.toLin' A) μ) = 1)
    {v : Fin n → K} (hv : A *ᵥ v = μ • v) :
    IsRevSymmVec v ∨ IsRevSkewSymmVec v := by
  classical
  by_cases hv0 : v = 0
  · subst hv0
    exact Or.inl ((isRevSymmVec_def _).mpr rfl)
  have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' A) μ := by
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply'] using hv
  have hJv_mem : (reversal n K *ᵥ v) ∈ Module.End.eigenspace (Matrix.toLin' A) μ := by
    rw [Module.End.mem_eigenspace_iff]
    change A *ᵥ (reversal n K *ᵥ v) = μ • (reversal n K *ᵥ v)
    calc
      A *ᵥ (reversal n K *ᵥ v) = (A * reversal n K) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (reversal n K * A) *ᵥ v := by
        rw [(isCentrosymmetric_iff_mul_reversal A).mp hCentro]
      _ = reversal n K *ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = reversal n K *ᵥ (μ • v) := by rw [hv]
      _ = μ • (reversal n K *ᵥ v) := by rw [Matrix.mulVec_smul]
  have hspan : Submodule.span K ({v} : Set (Fin n → K)) =
      Module.End.eigenspace (Matrix.toLin' A) μ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    · rw [finrank_span_singleton hv0, hdim]
  have hJv_span : (reversal n K *ᵥ v) ∈ Submodule.span K ({v} : Set (Fin n → K)) := by
    rwa [hspan]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hJv_span
  have hc_rev : reversal n K *ᵥ v = c • v := hc.symm
  have hv_sq : v = (c * c) • v := by
    calc
      v = (reversal n K * reversal n K) *ᵥ v := by rw [reversal_mul_self, one_mulVec]
      _ = reversal n K *ᵥ (reversal n K *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = reversal n K *ᵥ (c • v) := by rw [hc_rev]
      _ = c • (reversal n K *ᵥ v) := by rw [Matrix.mulVec_smul]
      _ = c • (c • v) := by rw [hc_rev]
      _ = (c * c) • v := by rw [smul_smul]
  have hdiff : (c * c - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hv_sq, sub_self]
  have hc2 : c * c = 1 := by
    rcases smul_eq_zero.mp hdiff with hcz | h0
    · exact sub_eq_zero.mp hcz
    · exact absurd h0 hv0
  have hc1 : c = 1 ∨ c = -1 := by
    rw [← sq] at hc2
    exact sq_eq_one_iff.mp hc2
  rcases hc1 with rfl | rfl
  · refine Or.inl ?_
    rw [isRevSymmVec_iff_reversal_mulVec, hc_rev, one_smul]
  · refine Or.inr ?_
    rw [isRevSkewSymmVec_iff_reversal_mulVec, hc_rev, neg_one_smul]

/-- Counterexample showing `2 × 2` scalar positive definite centrosymmetric `1` admits a nonzero
eigenvector that is neither symmetric nor skew-symmetric. -/
theorem exists_posDef_centrosymmetric_eigenvector_not_parity_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (μ : ℝ),
      A.IsSymm ∧ A.IsCentrosymmetric ∧ A.PosDef ∧ v ≠ 0 ∧ A *ᵥ v = μ • v ∧
        ¬ IsRevSymmVec v ∧ ¬ IsRevSkewSymmVec v := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let v : Fin 2 → ℝ := ![1, 0]
  refine ⟨A, v, 1, Matrix.isSymm_one, isCentrosymmetric_one, Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · intro hv0
    have h0 := congrFun hv0 0
    simp [v] at h0
  · simp [A]
  · intro hs
    have h0 := (isRevSymmVec_iff_apply v).mp hs 0
    simp [v] at h0
  · intro hs
    have h0 := (isRevSkewSymmVec_iff_apply v).mp hs 0
    simp [v] at h0

/-- Counterexample showing a non-scalar `3 × 3` symmetric centrosymmetric positive definite matrix
`diagonal ![1, 2, 1]` admits a nonzero eigenvector `![1, 0, 2]` for eigenvalue `1` that is neither
symmetric nor skew-symmetric. -/
theorem exists_nonscalar_posDef_centrosymmetric_eigenvector_not_parity_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (μ : ℝ),
      A.IsSymm ∧ A.IsCentrosymmetric ∧ A.PosDef ∧ (∀ c : ℝ, A ≠ c • 1) ∧
        v ≠ 0 ∧ A *ᵥ v = μ • v ∧ ¬ IsRevSymmVec v ∧ ¬ IsRevSkewSymmVec v := by
  let d : Fin 3 → ℝ := ![1, 2, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let v : Fin 3 → ℝ := ![1, 0, 2]
  have hd_rev : d ∘ Fin.rev = d := by
    ext i
    fin_cases i <;> rfl
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal d
  have hA_centro : A.IsCentrosymmetric :=
    (isCentrosymmetric_diagonal_iff d).mpr ((isRevSymmVec_def d).mpr hd_rev)
  have hA_pos : A.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num [d]
  refine ⟨A, v, 1, hA_symm, hA_centro, hA_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [A, d] at h00 h11
    linarith
  · intro hv0
    have h0 := congrFun hv0 0
    simp [v] at h0
  · ext i
    fin_cases i <;> simp [A, d, v, Matrix.mulVec_diagonal]
  · intro hs
    have h0 := (isRevSymmVec_iff_apply v).mp hs 0
    norm_num [v] at h0
  · intro hs
    have h0 := (isRevSkewSymmVec_iff_apply v).mp hs 0
    norm_num [v] at h0

end SimpleEigenspaceAndCounterexamples

/-! ### 5. Centrosymmetry of matrix square roots and inverse square roots -/

section SquareRoot

open scoped MatrixOrder

/-- The continuous-functional-calculus square root `CFC.sqrt A` of a real positive definite
matrix `A` is positive definite. -/
theorem PosDef.cfc_sqrt_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    (hA.isStrictlyPositive.isUnit_cfcSqrt A)

/-- The unique symmetric positive semidefinite square root `CFC.sqrt A` of a real symmetric
centrosymmetric positive semidefinite matrix `A` is centrosymmetric. -/
theorem IsCentrosymmetric.cfc_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsd : A.PosSemidef) (hAc : A.IsCentrosymmetric) :
    (CFC.sqrt A).IsCentrosymmetric := by
  classical
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hS_sd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSrev_sd : S.rectReverse.PosSemidef := by
    have hunit : IsUnit (reversal n ℝ) :=
      ⟨⟨reversal n ℝ, reversal n ℝ, reversal_mul_self n ℝ, reversal_mul_self n ℝ⟩, rfl⟩
    have hstar : star (reversal n ℝ) = reversal n ℝ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        reversal_transpose]
    have hconj := (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := S) hunit).mpr hS_sd
    rw [hstar, ← rectReverse_eq_reversal_mul_mul_reversal] at hconj
    exact hconj
  have hsq : S.rectReverse * S.rectReverse = A := by
    rw [← rectReverse_mul, CFC.sqrt_mul_sqrt_self A hAsd.nonneg,
      (isCentrosymmetric_iff_rectReverse_eq A).mp hAc]
  rw [isCentrosymmetric_iff_rectReverse_eq]
  exact ((CFC.sqrt_eq_iff A S.rectReverse hAsd.nonneg hSrev_sd.nonneg).mpr hsq).symm

/-- The inverse square root `hA.invSqrt` of a real centrosymmetric positive definite matrix `A`
is centrosymmetric. -/
theorem IsCentrosymmetric.invSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hAc : A.IsCentrosymmetric) :
    hA.invSqrt.IsCentrosymmetric := by
  classical
  rw [Matrix.PosDef.invSqrt_def]
  exact (hAc.cfc_sqrt hA.posSemidef).inv

end SquareRoot

end Matrix
