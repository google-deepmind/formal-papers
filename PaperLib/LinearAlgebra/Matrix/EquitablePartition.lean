/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Equitable Partitions, Quotient Spectra, Shifted Block-Equitable Matrices, and Bordered Adjugates

Reusable matrix-spectral and bordered determinant theory extending
`PaperLib.Combinatorics.WeightedSpectrum.Equitable`,
`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`, and
`PaperLib.Combinatorics.SpectralGraph.SpectralRadius`:

1. **Dependent sigma-type block matrices (`Matrix.fromSigmaBlocks`)**: heterogeneous block
   assembly on `Σ i : k, β i` with entrywise, algebraic, transpose, and symmetry APIs.
2. **Equitable partitions and quotient spectra (`Matrix.IsEquitablePartition`)**: constant
   cell-row-sum partitions `π : n → k`, quotient characteristic polynomial divisibility
   `M.charpoly ∣ A.charpoly` over any field, real symmetrization `symmetrizedEquitableQuotient`,
   real splitting of `M.charpoly`, and Perron–Frobenius largest-eigenvalue equality for
   nonnegative real Hermitian matrices.
3. **Shifted block-equitable matrices (`Matrix.shiftedBlockEquitableMatrix`)**: block-equitable
   real matrices with block-constant diagonal shifts `d : ι → ℝ`, their quotient
   `shiftedBlockEquitableQuotient`, full characteristic polynomial and root-multiset
   factorizations, and real splitting when the inter-block matrix is symmetric.
4. **Symmetric bordered adjugate and Schur determinant identities**: unconditional commutative-ring
   bordered adjugate determinant identities on `ι ⊕ m` (`[Unique ι]`) and their two-block-diagonal
   and invertible-block Schur specializations.
5. **Non-vacuity and sharpness witnesses**: active witnesses on `Fin 2` and `Fin 3`, plus a
   sharpness counterexample showing surjectivity (nonempty blocks) cannot be dropped.

## Main declarations

- `Matrix.fromSigmaBlocks`, `Matrix.isSymm_fromSigmaBlocks_iff` (with `_def`, `_apply`, `_zero`,
  `_add`, `_smul`, `_neg`, `_transpose`).
- `Matrix.IsEquitablePartition`, `Matrix.isEquitablePartition_fromSigmaBlocks`,
  `Matrix.IsEquitablePartition.mulVec_comp`, `Matrix.IsEquitablePartition.charpoly_dvd`,
  `Matrix.IsEquitablePartition.isRoot_charpoly`,
  `Matrix.IsEquitablePartition.setOf_isRoot_charpoly_subset`,
  `Matrix.IsEquitablePartition.roots_charpoly_le`, `Matrix.symmetrizedEquitableQuotient`,
  `Matrix.IsEquitablePartition.isSymm_symmetrizedEquitableQuotient`,
  `Matrix.IsEquitablePartition.isHermitian_symmetrizedEquitableQuotient`,
  `Matrix.charpoly_symmetrizedEquitableQuotient`, `Matrix.IsEquitablePartition.splits_charpoly`,
  `Matrix.IsEquitablePartition.isGreatest_isRoot_charpoly_maxEigenvalue`,
  `Matrix.IsEquitablePartition.csSup_isRoot_charpoly_eq_maxEigenvalue`,
  `Matrix.IsEquitablePartition.maxEigenvalue_symmetrizedEquitableQuotient`.
- `Matrix.shiftedBlockEquitableMatrix`, `Matrix.shiftedBlockEquitableQuotient`,
  `Matrix.shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix`,
  `Matrix.isSymm_shiftedBlockEquitableMatrix`, `Matrix.isHermitian_shiftedBlockEquitableMatrix`,
  `Matrix.isEquitablePartition_shiftedBlockEquitableMatrix`,
  `Matrix.charpoly_shiftedBlockEquitableMatrix`,
  `Matrix.roots_charpoly_shiftedBlockEquitableMatrix`,
  `Matrix.splits_charpoly_shiftedBlockEquitableQuotient`.
- `Matrix.det_fromBlocks_replicateRow_replicateCol_self`,
  `Matrix.det_fromBlocks_replicateRow_replicateCol_self_of_isUnit_det`,
  `Matrix.det_fromBlocks_replicateRow_replicateCol_self_of_isUnit`,
  `Matrix.det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self`,
  `Matrix.det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self_of_isUnit_det`,
  `Matrix.det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self_of_isUnit`.
- `Matrix.exists_equitablePartition_maxEigenvalue_witness`,
  `Matrix.exists_charpoly_shiftedBlockEquitableMatrix_witness`,
  `Matrix.exists_empty_block_not_isRoot_charpoly`.

## References

* Mohsen Alinejad, Sanaz Fulad, *Equitable partitions for Ramanajun graphs*, arXiv:2107.11563
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Matrix

/-! ### 1. Block Matrices on Dependent Sigma Types -/

section FromSigmaBlocks

variable {k R : Type*} {β : k → Type*}

/-- Assemble blocks `B i j : Matrix (β i) (β j) R` into a matrix on `Σ i : k, β i`. -/
def fromSigmaBlocks (B : ∀ i j : k, Matrix (β i) (β j) R) :
    Matrix (Σ i : k, β i) (Σ i : k, β i) R := Matrix.of fun u v ↦ B u.1 v.1 u.2 v.2

/-- Definitional unfolding of `Matrix.fromSigmaBlocks`. -/
theorem fromSigmaBlocks_def (B : ∀ i j : k, Matrix (β i) (β j) R) :
    fromSigmaBlocks B = Matrix.of fun u v ↦ B u.1 v.1 u.2 v.2 := rfl

@[simp, grind =]
theorem fromSigmaBlocks_apply (B : ∀ i j : k, Matrix (β i) (β j) R) (i j : k) (x : β i) (y : β j) :
    fromSigmaBlocks B ⟨i, x⟩ ⟨j, y⟩ = B i j x y := rfl

@[simp]
theorem fromSigmaBlocks_zero [Zero R] :
    fromSigmaBlocks (0 : ∀ i j : k, Matrix (β i) (β j) R) = 0 := by ext ⟨i, x⟩ ⟨j, y⟩; rfl

@[simp]
theorem fromSigmaBlocks_add [Add R] (B₁ B₂ : ∀ i j : k, Matrix (β i) (β j) R) :
    fromSigmaBlocks (B₁ + B₂) = fromSigmaBlocks B₁ + fromSigmaBlocks B₂ := by
  ext ⟨i, x⟩ ⟨j, y⟩; rfl

@[simp]
theorem fromSigmaBlocks_smul {S : Type*} [SMul S R] (c : S)
    (B : ∀ i j : k, Matrix (β i) (β j) R) :
    fromSigmaBlocks (c • B) = c • fromSigmaBlocks B := by ext ⟨i, x⟩ ⟨j, y⟩; rfl

@[simp]
theorem fromSigmaBlocks_neg [Neg R] (B : ∀ i j : k, Matrix (β i) (β j) R) :
    fromSigmaBlocks (-B) = -fromSigmaBlocks B := by ext ⟨i, x⟩ ⟨j, y⟩; rfl

@[simp]
theorem fromSigmaBlocks_transpose (B : ∀ i j : k, Matrix (β i) (β j) R) :
    (fromSigmaBlocks B)ᵀ = fromSigmaBlocks fun i j ↦ (B j i)ᵀ := by ext ⟨i, x⟩ ⟨j, y⟩; rfl

/-- A sigma-block matrix is symmetric iff `(B j i)ᵀ = B i j` for all blocks `i, j`. -/
theorem isSymm_fromSigmaBlocks_iff (B : ∀ i j : k, Matrix (β i) (β j) R) :
    (fromSigmaBlocks B).IsSymm ↔ ∀ i j : k, (B j i)ᵀ = B i j :=
  ⟨fun h i j ↦ ext fun x y ↦ congrFun (congrFun h ⟨i, x⟩) ⟨j, y⟩,
    fun h ↦ ext fun ⟨i, x⟩ ⟨j, y⟩ ↦ congrFun (congrFun (h i j) x) y⟩

end FromSigmaBlocks

/-! ### 2. Equitable Partitions, Quotient Spectra, and Perron–Frobenius Eigenvalues -/

section EquitablePartitionBasic

/-- A partition `π : n → k` of `n` is **equitable** for `A : Matrix n n R` with quotient matrix
`M : Matrix k k R` if for every row `i : n` and cell `b : k`, `∑_{π j = b} A i j = M (π i) b`. -/
def IsEquitablePartition {n k R : Type*} [Fintype n] [DecidableEq k] [AddCommMonoid R]
    (π : n → k) (M : Matrix k k R) (A : Matrix n n R) : Prop :=
  ∀ (i : n) (b : k), ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j = M (π i) b

/-- Definitional unfolding of `Matrix.IsEquitablePartition`. -/
theorem isEquitablePartition_def {n k R : Type*} [Fintype n] [DecidableEq k] [AddCommMonoid R]
    (π : n → k) (M : Matrix k k R) (A : Matrix n n R) :
    IsEquitablePartition π M A ↔
      ∀ (i : n) (b : k), ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j = M (π i) b := Iff.rfl

@[simp, grind =]
theorem isEquitablePartition_iff {n k R : Type*} [Fintype n] [DecidableEq k] [AddCommMonoid R]
    (π : n → k) (M : Matrix k k R) (A : Matrix n n R) :
    IsEquitablePartition π M A ↔
      ∀ (i : n) (b : k), ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j = M (π i) b := Iff.rfl

/-- If every block `B i j` of `fromSigmaBlocks B` has constant row sum `M i j`, then `Sigma.fst`
is an equitable partition of `fromSigmaBlocks B` with quotient matrix `M`. -/
theorem isEquitablePartition_fromSigmaBlocks {k R : Type*} {β : k → Type*}
    [Fintype k] [DecidableEq k] [∀ i, Fintype (β i)] [AddCommMonoid R]
    {B : ∀ i j : k, Matrix (β i) (β j) R} {M : Matrix k k R}
    (hrow : ∀ (i : k) (x : β i) (j : k), ∑ y : β j, B i j x y = M i j) :
    IsEquitablePartition Sigma.fst M (fromSigmaBlocks B) := by
  intro ⟨i, x⟩ b
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp [hrow i x b]
  · intro j _ hjb; simp [hjb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Lifting a vector `v : k → R` along an equitable partition `π : n → k` intertwines `M` and
`A`: `A *ᵥ (v ∘ π) = (M *ᵥ v) ∘ π`. -/
theorem IsEquitablePartition.mulVec_comp {n k R : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] [Semiring R]
    {π : n → k} {M : Matrix k k R} {A : Matrix n n R}
    (h : IsEquitablePartition π M A) (v : k → R) :
    A *ᵥ (v ∘ π) = (M *ᵥ v) ∘ π := by
  ext i
  simp only [mulVec, dotProduct, Function.comp_apply]
  calc
    ∑ j : n, A i j * v (π j)
        = ∑ b : k, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j * v (π j) :=
          (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset k))
            (fun j _ ↦ Finset.mem_univ (π j)) _).symm
    _ = ∑ b : k, (∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) * v b :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ b : k, M (π i) b * v b := Finset.sum_congr rfl fun b _ ↦ by rw [h i b]

end EquitablePartitionBasic

section EquitablePartitionCharpoly

variable {n k K : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Field K]

/-- **Quotient characteristic polynomial divisibility**: over any field `K`, if `π : n → k` is
surjective and equitable for `A` with quotient matrix `M`, then `M.charpoly ∣ A.charpoly`. -/
theorem IsEquitablePartition.charpoly_dvd {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k K} {A : Matrix n n K} (h : IsEquitablePartition π M A) :
    M.charpoly ∣ A.charpoly := by
  let lift : (k → K) →ₗ[K] (n → K) :=
    { toFun := fun v ↦ v ∘ π, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hlift_inj : Function.Injective lift := fun v₁ v₂ hv ↦
    funext fun b ↦ let ⟨i, hi⟩ := hπ b; hi ▸ congrFun hv i
  let S : Submodule K (n → K) := LinearMap.range lift
  have hS : ∀ x ∈ S, A.mulVecLin x ∈ S := by
    rintro x ⟨v, rfl⟩; exact ⟨M *ᵥ v, by simpa [lift] using (h.mulVec_comp v).symm⟩
  let e : (k → K) ≃ₗ[K] S := LinearEquiv.ofInjective lift hlift_inj
  have hconj : e.conj M.mulVecLin = A.mulVecLin.restrict hS := by
    apply LinearMap.ext; rintro ⟨x, v, rfl⟩; apply Subtype.ext
    have hsymm : e.symm ⟨lift v, ⟨v, rfl⟩⟩ = v := e.symm_apply_apply v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrict_apply, mulVecLin_apply, hsymm]
    exact (h.mulVec_comp v).symm
  have hdvd := LinearMap.charpoly_restrict_dvd A.mulVecLin S hS
  rwa [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_mulVecLin, charpoly_mulVecLin] at hdvd

/-- Every characteristic root of an equitable quotient matrix `M` under a surjective partition `π`
is a characteristic root of `A`. -/
theorem IsEquitablePartition.isRoot_charpoly {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k K} {A : Matrix n n K} (h : IsEquitablePartition π M A)
    {μ : K} (hμ : M.charpoly.IsRoot μ) : A.charpoly.IsRoot μ := by
  obtain ⟨q, hq⟩ := h.charpoly_dvd hπ
  rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hμ.eq_zero, zero_mul]

/-- Set-level spectrum inclusion `{μ | M.charpoly.IsRoot μ} ⊆ {μ | A.charpoly.IsRoot μ}` for an
equitable quotient matrix `M` under a surjective partition `π`. -/
theorem IsEquitablePartition.setOf_isRoot_charpoly_subset {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k K} {A : Matrix n n K} (h : IsEquitablePartition π M A) :
    {μ : K | M.charpoly.IsRoot μ} ⊆ {μ : K | A.charpoly.IsRoot μ} :=
  fun _ hμ ↦ h.isRoot_charpoly hπ hμ

/-- Multiset-level spectrum inclusion `M.charpoly.roots ≤ A.charpoly.roots` for an equitable
quotient matrix `M` under a surjective partition `π`. -/
theorem IsEquitablePartition.roots_charpoly_le {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k K} {A : Matrix n n K} (h : IsEquitablePartition π M A) :
    M.charpoly.roots ≤ A.charpoly.roots :=
  Polynomial.roots.le_of_dvd A.charpoly_monic.ne_zero (h.charpoly_dvd hπ)

end EquitablePartitionCharpoly

section SymmetrizedQuotient

variable {n k : Type*} [Fintype n] [DecidableEq k]

/-- The **symmetrized equitable quotient matrix** `D^{1/2} M D^{-1/2}` associated with a partition
`π : n → k` and quotient matrix `M : Matrix k k ℝ`, where `D_a = |(π⁻¹ a)|`. -/
noncomputable def symmetrizedEquitableQuotient (π : n → k) (M : Matrix k k ℝ) : Matrix k k ℝ :=
  Matrix.of fun a b ↦
    Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ) * M a b /
      Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ)

/-- Definitional unfolding of `Matrix.symmetrizedEquitableQuotient`. -/
theorem symmetrizedEquitableQuotient_def (π : n → k) (M : Matrix k k ℝ) :
    symmetrizedEquitableQuotient π M =
      Matrix.of fun a b ↦
        Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ) * M a b /
          Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ) := rfl

@[simp, grind =]
theorem symmetrizedEquitableQuotient_apply (π : n → k) (M : Matrix k k ℝ) (a b : k) :
    symmetrizedEquitableQuotient π M a b =
      Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ) * M a b /
        Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ) := rfl

private lemma card_fiber_mul_quotient_eq {π : n → k} {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) (a b : k) :
    ((Finset.univ.filter (fun i : n ↦ π i = a)).card : ℝ) * M a b =
      ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ) * M b a := by
  have hsum : ∀ x y : k,
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = x),
          ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = y), A i j =
        ((Finset.univ.filter (fun i : n ↦ π i = x)).card : ℝ) * M x y := fun x y ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [h i y, (Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← hsum a b, Finset.sum_comm (f := fun i j ↦ A i j),
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hA.isSymm.apply j i, hsum b a]

/-- For a real Hermitian matrix `A` with equitable partition `π` and quotient `M`,
`symmetrizedEquitableQuotient π M` is symmetric (without assuming `π` surjective). -/
theorem IsEquitablePartition.isSymm_symmetrizedEquitableQuotient
    {π : n → k} {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) :
    (symmetrizedEquitableQuotient π M).IsSymm := by
  ext a b; simp only [transpose_apply, symmetrizedEquitableQuotient_apply]
  set ca : ℝ := ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ)
  set cb : ℝ := ((Finset.univ.filter (fun j : n ↦ π j = b)).card : ℝ)
  have hbal : ca * M a b = cb * M b a := card_fiber_mul_quotient_eq h hA a b
  by_cases ha0 : ca = 0
  · simp [ha0]
  · by_cases hb0 : cb = 0
    · simp [hb0]
    · have hsa : Real.sqrt ca ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha0))).ne'
      have hsb : Real.sqrt cb ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hb0))).ne'
      rw [div_eq_div_iff hsa hsb, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _),
        mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), hbal]

/-- For a real Hermitian matrix `A` with equitable partition `π` and quotient `M`,
`symmetrizedEquitableQuotient π M` is Hermitian. -/
theorem IsEquitablePartition.isHermitian_symmetrizedEquitableQuotient
    {π : n → k} {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) :
    (symmetrizedEquitableQuotient π M).IsHermitian :=
  isHermitian_iff_isSymm.mpr (h.isSymm_symmetrizedEquitableQuotient hA)

/-- When `π : n → k` is surjective, `symmetrizedEquitableQuotient π M` is similar to `M` and hence
has the same characteristic polynomial as `M`. -/
theorem charpoly_symmetrizedEquitableQuotient [Fintype k] {π : n → k}
    (hπ : Function.Surjective π) (M : Matrix k k ℝ) :
    (symmetrizedEquitableQuotient π M).charpoly = M.charpoly := by
  let d : k → ℝ := fun a ↦ Real.sqrt ((Finset.univ.filter (fun j : n ↦ π j = a)).card : ℝ)
  have hd_pos : ∀ a : k, 0 < d a := fun a ↦ let ⟨i, hi⟩ := hπ a
    Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <|
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hsim : symmetrizedEquitableQuotient π M = diagonal d * M * diagonal (fun a ↦ (d a)⁻¹) :=
    ext fun a b ↦ by
      simp only [symmetrizedEquitableQuotient_apply, diagonal_mul, mul_diagonal, d, div_eq_mul_inv]
  have hinv : diagonal (fun a ↦ (d a)⁻¹) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal,
      show (fun a : k ↦ (d a)⁻¹ * d a) = fun _ ↦ (1 : ℝ) from
        funext fun a ↦ inv_mul_cancel₀ (hd_pos a).ne', diagonal_one]
  rw [hsim, charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- If `π : n → k` is a surjective equitable partition of a real Hermitian matrix `A` with quotient
matrix `M`, then `M.charpoly` splits completely over `ℝ`. -/
theorem IsEquitablePartition.splits_charpoly [Fintype k] {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) :
    M.charpoly.Splits := by
  rw [← charpoly_symmetrizedEquitableQuotient hπ M]
  exact (h.isHermitian_symmetrizedEquitableQuotient hA).splits_charpoly

private lemma isGreatest_isRoot_charpoly_maxEigenvalue_symm {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {B : Matrix I I ℝ} (hB : B.IsSymm) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} hB.maxEigenvalue := by
  let hH := isHermitian_iff_isSymm.mpr hB
  have hset : {μ : ℝ | B.charpoly.IsRoot μ} = Set.range hH.eigenvalues := by
    ext μ
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hH.charpoly_eq, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero, Set.mem_range]
    exact exists_congr fun _ ↦ eq_comm
  have hcongr : hB.maxEigenvalue = sSup (Set.range hH.eigenvalues) := by
    rw [IsSymm.maxEigenvalue_def]
    have hd : Classical.decEq I = ‹DecidableEq I› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
    cases hd; rfl
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hgreat : IsGreatest (Set.range hH.eigenvalues) (hH.eigenvalues i₀) :=
    ⟨⟨i₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi₀ i (Finset.mem_univ i)⟩
  rw [hset, hcongr, hgreat.csSup_eq]; exact hgreat

/-- **Perron–Frobenius equitable largest-eigenvalue theorem**: for an entrywise nonnegative real
Hermitian matrix `A` on a nonempty finite index type `n` with surjective equitable partition
`π : n → k` and quotient matrix `M`, `hA.isSymm.maxEigenvalue` is the greatest real root of
`M.charpoly`. -/
theorem IsEquitablePartition.isGreatest_isRoot_charpoly_maxEigenvalue [Nonempty n] [Fintype k]
    {π : n → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) (hA_nn : ∀ i j, 0 ≤ A i j) :
    IsGreatest {μ : ℝ | M.charpoly.IsRoot μ} hA.isSymm.maxEigenvalue := by
  classical
  have hAsymm : A.IsSymm := hA.isSymm
  obtain ⟨r, hr0, hρ, v, hv_nn, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA_nn
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ hv_nn i
  have hrmax : r = hAsymm.maxEigenvalue := by
    have hspec : A.realSpectralRadius = r := by
      rw [realSpectralRadius_def]
      change (spectralRadius ℂ (A.map (↑) : Matrix n n ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [← hspec, hAsymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hA_nn]
  let w : k → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = a), v i
  have hw_ne : w ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hpos : 0 < v i₀ := lt_of_le_of_ne (hv0 i₀) (show v i₀ ≠ 0 from hi₀).symm
    have hmem : i₀ ∈ Finset.univ.filter (fun i : n ↦ π i = π i₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
    exact Function.ne_iff.mpr ⟨π i₀,
      (lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ ↦ hv0 i) hmem)).ne'⟩
  have hMTw : Mᵀ *ᵥ w = r • w := by
    ext b
    simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, w]
    calc
      ∑ a : k, M a b * ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = a), v i
          = ∑ a : k, ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = a), M (π i) b * v i :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : n, M (π i) b * v i :=
            Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset k))
              (fun i _ ↦ Finset.mem_univ (π i)) _
      _ = ∑ i : n, (∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), A i j) * v i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [h i b]
      _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), ∑ i : n, A j i * v i := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm (f := fun i j ↦ A i j * v i)]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [hAsymm.apply j i]
      _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), r * v j :=
            Finset.sum_congr rfl fun j _ ↦ by
              simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hAv j
      _ = r * ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), v j := by rw [Finset.mul_sum]
  have hr_root : M.charpoly.IsRoot r := by
    rw [← charpoly_transpose, ← mem_spectrum_iff_isRoot_charpoly]
    exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hMTw⟩
  exact ⟨hrmax ▸ hr_root, fun μ hμ ↦
    (isGreatest_isRoot_charpoly_maxEigenvalue_symm hAsymm).2 (h.isRoot_charpoly hπ hμ)⟩

/-- Supremum form of `IsEquitablePartition.isGreatest_isRoot_charpoly_maxEigenvalue`. -/
theorem IsEquitablePartition.csSup_isRoot_charpoly_eq_maxEigenvalue [Nonempty n] [Fintype k]
    {π : n → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) (hA_nn : ∀ i j, 0 ≤ A i j) :
    sSup {μ : ℝ | M.charpoly.IsRoot μ} = hA.isSymm.maxEigenvalue :=
  (h.isGreatest_isRoot_charpoly_maxEigenvalue hπ hA hA_nn).csSup_eq

/-- For an entrywise nonnegative real Hermitian matrix `A` on a nonempty finite index type `n` with
surjective equitable partition `π : n → k` and quotient matrix `M`, the largest eigenvalue of
`symmetrizedEquitableQuotient π M` equals `hA.isSymm.maxEigenvalue`. -/
theorem IsEquitablePartition.maxEigenvalue_symmetrizedEquitableQuotient [Nonempty n] [Fintype k]
    {π : n → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π M A) (hA : A.IsHermitian) (hA_nn : ∀ i j, 0 ≤ A i j) :
    (h.isSymm_symmetrizedEquitableQuotient hA).maxEigenvalue = hA.isSymm.maxEigenvalue := by
  have : Nonempty k := Nonempty.map π ‹Nonempty n›
  have hgreatS := isGreatest_isRoot_charpoly_maxEigenvalue_symm
    (h.isSymm_symmetrizedEquitableQuotient hA)
  rw [charpoly_symmetrizedEquitableQuotient hπ M] at hgreatS
  exact hgreatS.unique (h.isGreatest_isRoot_charpoly_maxEigenvalue hπ hA hA_nn)

end SymmetrizedQuotient

/-! ### 3. Shifted Block-Equitable Matrices -/

section ShiftedBlockEquitable

variable {ι : Type*} [DecidableEq ι]

/-- The **shifted block-equitable real matrix** on `Σ i : ι, Fin (p i)` with diagonal entries
`d i`, off-diagonal intra-block entries `c i`, and inter-block entries `b i j` (`i ≠ j`). -/
def shiftedBlockEquitableMatrix (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    Matrix (Σ i : ι, Fin (p i)) (Σ i : ι, Fin (p i)) ℝ :=
  Matrix.of fun u v ↦ if u = v then d u.1 else if u.1 = v.1 then c u.1 else b u.1 v.1

/-- Definitional unfolding of `Matrix.shiftedBlockEquitableMatrix`. -/
theorem shiftedBlockEquitableMatrix_def (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    shiftedBlockEquitableMatrix p d c b =
      Matrix.of fun u v ↦ if u = v then d u.1 else if u.1 = v.1 then c u.1 else b u.1 v.1 := rfl

@[simp, grind =]
theorem shiftedBlockEquitableMatrix_apply (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ)
    (u v : Σ i : ι, Fin (p i)) :
    shiftedBlockEquitableMatrix p d c b u v =
      if u = v then d u.1 else if u.1 = v.1 then c u.1 else b u.1 v.1 := rfl

/-- Decomposition of `shiftedBlockEquitableMatrix` as a block-constant diagonal shift plus
`blockEquitableMatrix`. -/
theorem shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix
    (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    shiftedBlockEquitableMatrix p d c b =
      diagonal (fun u : Σ i : ι, Fin (p i) ↦ d u.1) + blockEquitableMatrix p c b := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- The **shifted block-equitable quotient matrix** `diagonal d + blockEquitableQuotient p c b`. -/
def shiftedBlockEquitableQuotient (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal d + blockEquitableQuotient p c b

/-- Definitional unfolding of `Matrix.shiftedBlockEquitableQuotient`. -/
theorem shiftedBlockEquitableQuotient_def (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    shiftedBlockEquitableQuotient p d c b = diagonal d + blockEquitableQuotient p c b := rfl

@[simp, grind =]
theorem shiftedBlockEquitableQuotient_apply (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ)
    (i j : ι) :
    shiftedBlockEquitableQuotient p d c b i j =
      if i = j then d i + ((p i - 1 : ℕ) : ℝ) * c i else (p j : ℝ) * b i j := by
  by_cases hij : i = j
  · subst hij; simp [shiftedBlockEquitableQuotient_def]
  · simp [shiftedBlockEquitableQuotient_def, hij]

/-- If `b` is symmetric, then `shiftedBlockEquitableMatrix p d c b` is symmetric. -/
theorem isSymm_shiftedBlockEquitableMatrix (p : ι → ℕ) (d c : ι → ℝ) {b : Matrix ι ι ℝ}
    (hb : b.IsSymm) : (shiftedBlockEquitableMatrix p d c b).IsSymm := by
  rw [shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix]
  exact (isSymm_diagonal _).add (isSymm_blockEquitableMatrix p c hb)

/-- If `b` is symmetric, then `shiftedBlockEquitableMatrix p d c b` is Hermitian. -/
theorem isHermitian_shiftedBlockEquitableMatrix (p : ι → ℕ) (d c : ι → ℝ) {b : Matrix ι ι ℝ}
    (hb : b.IsSymm) : (shiftedBlockEquitableMatrix p d c b).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_shiftedBlockEquitableMatrix p d c hb)

/-- The block projection `Sigma.fst` is an equitable partition of
`shiftedBlockEquitableMatrix p d c b` with quotient `shiftedBlockEquitableQuotient p d c b`. -/
theorem isEquitablePartition_shiftedBlockEquitableMatrix [Fintype ι]
    (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    IsEquitablePartition Sigma.fst (shiftedBlockEquitableQuotient p d c b)
      (shiftedBlockEquitableMatrix p d c b) := by
  intro ⟨i, a⟩ j
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp only [↓reduceIte, shiftedBlockEquitableMatrix_apply, shiftedBlockEquitableQuotient_apply]
    by_cases hij : i = j
    · subst hij
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
      have hterm :
          ∑ a' ∈ Finset.univ.erase a,
              (if (⟨i, a⟩ : Σ k, Fin (p k)) = ⟨i, a'⟩ then d i else c i) =
            ∑ _a' ∈ Finset.univ.erase a, c i :=
        Finset.sum_congr rfl fun a' ha' ↦ by
          have hne : (⟨i, a⟩ : Σ k, Fin (p k)) ≠ ⟨i, a'⟩ := fun h ↦
            (Finset.mem_erase.mp ha').1.symm (eq_of_heq (Sigma.mk.inj h).2)
          simp [hne]
      simp only [↓reduceIte, hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]
    · have hterm :
          ∑ a' : Fin (p j),
              (if (⟨i, a⟩ : Σ k, Fin (p k)) = ⟨j, a'⟩ then d i
                else if i = j then c i else b i j) =
            ∑ _a' : Fin (p j), b i j :=
        Finset.sum_congr rfl fun a' _ ↦ by
          have hne : (⟨i, a⟩ : Σ k, Fin (p k)) ≠ ⟨j, a'⟩ := fun h ↦ hij (congrArg Sigma.fst h)
          simp [hne, hij]
      rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [hij]
  · intro j' _ hj'; simp [hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma mulVec_shifted_of_const [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (d c : ι → ℝ) (b : Matrix ι ι ℝ) {x : (Σ i : ι, Fin (p i)) → ℝ}
    (hx : x ∈ blockConstSubspace p) (i : ι) (a : Fin (p i)) :
    (shiftedBlockEquitableMatrix p d c b *ᵥ x) ⟨i, a⟩ =
      (shiftedBlockEquitableQuotient p d c b *ᵥ fun j ↦ x ⟨j, ⟨0, hp j⟩⟩) i := by
  rw [shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix, add_mulVec, Pi.add_apply,
    mulVec_diagonal, hx i a ⟨0, hp i⟩,
    mulVec_blockEquitableMatrix_of_mem_blockConstSubspace p hp c b hx i a,
    shiftedBlockEquitableQuotient_def, add_mulVec, Pi.add_apply, mulVec_diagonal]

private lemma mulVec_shifted_of_zeroSum [Fintype ι] (p : ι → ℕ) (d c : ι → ℝ) (b : Matrix ι ι ℝ)
    {x : (Σ i : ι, Fin (p i)) → ℝ} (hx : x ∈ blockZeroSumSubspace p) (i : ι) (a : Fin (p i)) :
    (shiftedBlockEquitableMatrix p d c b *ᵥ x) ⟨i, a⟩ = (d i - c i) * x ⟨i, a⟩ := by
  rw [shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix, add_mulVec, Pi.add_apply,
    mulVec_diagonal, mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace p c b hx i a]; ring

/-- **Shifted block-equitable characteristic polynomial factorization**: when `∀ i, 1 ≤ p i`,
`(shiftedBlockEquitableMatrix p d c b).charpoly` equals
`(shiftedBlockEquitableQuotient p d c b).charpoly * ∏ i, (X - C (d i - c i)) ^ (p i - 1)`. -/
theorem charpoly_shiftedBlockEquitableMatrix [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    (shiftedBlockEquitableMatrix p d c b).charpoly =
      (shiftedBlockEquitableQuotient p d c b).charpoly *
        ∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1) := by
  let M := shiftedBlockEquitableMatrix p d c b
  let Q := shiftedBlockEquitableQuotient p d c b
  have hConstInv : ∀ x ∈ blockConstSubspace p, M.mulVecLin x ∈ blockConstSubspace p :=
    fun x hx i a a' ↦ by simp only [M, mulVecLin_apply, mulVec_shifted_of_const p hp d c b hx]
  have hZeroInv : ∀ x ∈ blockZeroSumSubspace p, M.mulVecLin x ∈ blockZeroSumSubspace p :=
    fun x hx i ↦ by
      have hcongr :
          ∑ a : Fin (p i), (M *ᵥ x) ⟨i, a⟩ = ∑ a : Fin (p i), (d i - c i) * x ⟨i, a⟩ :=
        Finset.sum_congr rfl fun a _ ↦ mulVec_shifted_of_zeroSum p d c b hx i a
      simp only [mulVecLin_apply, hcongr, ← Finset.mul_sum, hx i, mul_zero]
  have hfactor :
      M.charpoly =
        (M.mulVecLin.restrict hConstInv).charpoly * (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (isCompl_blockConstSubspace_blockZeroSumSubspace p hp) hConstInv hZeroInv
  have hConstCharpoly : (M.mulVecLin.restrict hConstInv).charpoly = Q.charpoly := by
    have hconj : (blockConstEquiv p hp).conj Q.mulVecLin = M.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        blockConstEquiv_apply, mulVecLin_apply, LinearMap.restrict_apply]
      exact (mulVec_shifted_of_const p hp d c b x.property i a).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_mulVecLin]
  let D : Matrix (Σ i : ι, Fin (p i - 1)) (Σ i : ι, Fin (p i - 1)) ℝ :=
    diagonal fun u ↦ d u.1 - c u.1
  have hZeroCharpoly :
      (M.mulVecLin.restrict hZeroInv).charpoly =
        ∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1) := by
    have hconj :
        (blockZeroSumEquiv p hp).symm.conj (M.mulVecLin.restrict hZeroInv) = D.mulVecLin := by
      apply LinearMap.ext; intro y; ext ⟨i, k⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_symm, blockZeroSumEquiv_symm_apply, LinearMap.restrict_apply,
        mulVecLin_apply, D, mulVec_diagonal]
      rw [mulVec_shifted_of_zeroSum p d c b (blockZeroSumEquiv p hp y).property i
          ⟨k.val + 1, by have := k.isLt; have := hp i; omega⟩,
        blockZeroSumEquiv_apply_of_ne_zero p hp y i (Nat.succ_ne_zero k.val)]
      simp
    rw [← LinearMap.charpoly_eq_of_conj (blockZeroSumEquiv p hp).symm, hconj, charpoly_mulVecLin,
      charpoly_diagonal, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Finset.prod_const]
  rw [hfactor, hConstCharpoly, hZeroCharpoly]

/-- Root-multiset decomposition of `shiftedBlockEquitableMatrix p d c b` (`∀ i, 1 ≤ p i`). -/
theorem roots_charpoly_shiftedBlockEquitableMatrix [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    (shiftedBlockEquitableMatrix p d c b).charpoly.roots =
      (shiftedBlockEquitableQuotient p d c b).charpoly.roots +
        ∑ i : ι, Multiset.replicate (p i - 1) (d i - c i) := by
  have hprod_monic :
      (∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1)).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C (d i - c i)).pow (p i - 1)
  have hmul_ne := mul_ne_zero (charpoly_monic (shiftedBlockEquitableQuotient p d c b)).ne_zero
    hprod_monic.ne_zero
  rw [charpoly_shiftedBlockEquitableMatrix p hp d c b, Polynomial.roots_mul hmul_ne]
  congr 1
  have hne : ∀ i ∈ (Finset.univ : Finset ι),
      (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1) ≠ 0 := fun i _ ↦
    ((Polynomial.monic_X_sub_C (d i - c i)).pow (p i - 1)).ne_zero
  rw [Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr hne)]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]; rfl

/-- When `∀ i, 1 ≤ p i` and `b.IsSymm`, `(shiftedBlockEquitableQuotient p d c b).charpoly` splits
over `ℝ`. -/
theorem splits_charpoly_shiftedBlockEquitableQuotient [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (d c : ι → ℝ) {b : Matrix ι ι ℝ} (hb : b.IsSymm) :
    (shiftedBlockEquitableQuotient p d c b).charpoly.Splits :=
  (isEquitablePartition_shiftedBlockEquitableMatrix p d c b).splits_charpoly
    (fun i ↦ ⟨⟨i, ⟨0, hp i⟩⟩, rfl⟩) (isHermitian_shiftedBlockEquitableMatrix p d c hb)

end ShiftedBlockEquitable

/-! ### 4. Symmetric Bordered Adjugate and Schur Determinant Identities -/

section BorderedAdjugateSchur

variable {ι m n R : Type*} [Unique ι] [Fintype m] [DecidableEq m] [CommRing R]

private lemma isLeftRegular_det_map_C_add_X_smul_one {p : Type*} [Fintype p] [DecidableEq p]
    (B : Matrix p p R) :
    IsLeftRegular (B.map Polynomial.C + (Polynomial.X : R[X]) • (1 : Matrix p p R[X])).det := by
  have hEq : B.map Polynomial.C + (Polynomial.X : R[X]) • (1 : Matrix p p R[X]) = (-B).charmatrix :=
    ext fun i j ↦ by by_cases hij : i = j <;> simp [charmatrix, hij, add_comm]
  rw [hEq]; exact (Matrix.charpoly_monic (-B)).isRegular.left

private lemma evalRingHom_zero_mapMatrix_shiftX {p : Type*} [Fintype p] [DecidableEq p]
    (B : Matrix p p R) :
    (Polynomial.evalRingHom 0).mapMatrix
        (B.map Polynomial.C + (Polynomial.X : R[X]) • (1 : Matrix p p R[X])) = B :=
  ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]

private lemma det_fromBlocks_replicateRow_replicateCol_self_of_isLeftRegular
    (a : R) (x : m → R) (B : Matrix m m R) (hreg : IsLeftRegular B.det) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
      a * B.det - x ⬝ᵥ (B.adjugate *ᵥ x) := by
  let M := fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B
  let Rmat : Matrix (ι ⊕ m) (ι ⊕ m) R :=
    fromBlocks (B.det • (1 : Matrix ι ι R)) 0 (-(B.adjugate * replicateCol ι x)) B.adjugate
  have h11 :
      (of fun _ _ : ι ↦ a) * (B.det • (1 : Matrix ι ι R)) +
          replicateRow ι x * (-(B.adjugate * replicateCol ι x)) =
        of fun _ _ : ι ↦ a * B.det - x ⬝ᵥ (B.adjugate *ᵥ x) :=
    ext fun i j ↦ by
      rw [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        of_apply, of_apply, Matrix.mul_neg, Matrix.neg_apply, ← replicateCol_mulVec,
        replicateRow_mul_replicateCol_apply, mul_comm B.det a, sub_eq_add_neg]
  have h21 :
      replicateCol ι x * (B.det • (1 : Matrix ι ι R)) +
          B * (-(B.adjugate * replicateCol ι x)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, add_neg_cancel]
  have hmul :
      M * Rmat =
        fromBlocks (of fun _ _ : ι ↦ a * B.det - x ⬝ᵥ (B.adjugate *ᵥ x))
          (replicateRow ι x * B.adjugate) 0 (B.det • (1 : Matrix m m R)) := by
    dsimp only [M, Rmat]; rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, zero_add, h11, h21, mul_adjugate]
  have hdet_mul := congrArg Matrix.det hmul
  rw [det_mul, det_fromBlocks_zero₂₁, det_unique (of fun _ _ : ι ↦ _), of_apply, det_smul,
    det_one, mul_one] at hdet_mul
  have hdet_R : Rmat.det = B.det * B.det ^ (Fintype.card m - 1) := by
    dsimp only [Rmat]
    rw [det_fromBlocks_zero₁₂, det_smul, det_one, mul_one, Fintype.card_unique, pow_one,
      det_adjugate]
  rw [hdet_R] at hdet_mul
  rcases Nat.eq_zero_or_pos (Fintype.card m) with h0 | hpos
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp h0
    have hM_eq : M = fromBlocks (of fun _ _ : ι ↦ a) 0 0 B := ext fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;>
        first | rfl | exact isEmptyElim i | exact isEmptyElim j
    change M.det = _
    rw [hM_eq, det_fromBlocks_zero₂₁, det_unique (of fun _ _ : ι ↦ a), of_apply]; simp [dotProduct]
  · have hpow : B.det * B.det ^ (Fintype.card m - 1) = B.det ^ Fintype.card m := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hpow] at hdet_mul
    exact (hreg.pow (Fintype.card m)) (by simpa only [mul_comm] using hdet_mul)

/-- **Unconditional symmetric bordered adjugate determinant identity** over any commutative ring:
`(fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
  a * B.det - x ⬝ᵥ (B.adjugate *ᵥ x)`. -/
theorem det_fromBlocks_replicateRow_replicateCol_self (a : R) (x : m → R) (B : Matrix m m R) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
      a * B.det - x ⬝ᵥ (B.adjugate *ᵥ x) := by
  let ap : R[X] := Polynomial.C a
  let xp : m → R[X] := fun i ↦ Polynomial.C (x i)
  let Bt : Matrix m m R[X] := B.map Polynomial.C + (Polynomial.X : R[X]) • 1
  have hpoly := det_fromBlocks_replicateRow_replicateCol_self_of_isLeftRegular (ι := ι) ap xp Bt
    (isLeftRegular_det_map_C_add_X_smul_one B)
  have heval := congrArg (Polynomial.eval 0) hpoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, map_sub, map_mul, RingHom.map_det] at heval
  have hB : (Polynomial.evalRingHom 0).mapMatrix Bt = B := evalRingHom_zero_mapMatrix_shiftX B
  have hadj : (Polynomial.evalRingHom 0).mapMatrix Bt.adjugate = B.adjugate := by
    rw [RingHom.map_adjugate, hB]
  have hLHS :
      (Polynomial.evalRingHom 0).mapMatrix
          (fromBlocks (of fun _ _ : ι ↦ ap) (replicateRow ι xp) (replicateCol ι xp) Bt) =
        fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B := by
    ext (i | i) (j | j)
    · simp [ap]
    · simp [xp]
    · simp [xp]
    · simpa [RingHom.mapMatrix_apply] using congrFun (congrFun hB i) j
  have hdot :
      Polynomial.evalRingHom 0 (xp ⬝ᵥ (Bt.adjugate *ᵥ xp)) = x ⬝ᵥ (B.adjugate *ᵥ x) := by
    simp only [dotProduct, mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (by simp [xp]) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun hadj i) j
    simp only [RingHom.mapMatrix_apply, map_apply] at hij; simp [xp, hij]
  have ha0 : Polynomial.evalRingHom 0 ap = a := by simp [ap]
  rwa [hLHS, ha0, hB, hdot] at heval

/-- **Symmetric bordered Schur determinant identity** (unit determinant): when `IsUnit B.det`,
`(fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
  B.det * (a - x ⬝ᵥ (B⁻¹ *ᵥ x))`. -/
theorem det_fromBlocks_replicateRow_replicateCol_self_of_isUnit_det
    (a : R) (x : m → R) {B : Matrix m m R} (hB : IsUnit B.det) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
      B.det * (a - x ⬝ᵥ (B⁻¹ *ᵥ x)) := by
  let _ : Invertible B := invertibleOfIsUnitDet B hB
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_unique (_ : Matrix ι ι R)]
  congr 1
  rw [Matrix.sub_apply, of_apply, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply]

/-- **Symmetric bordered Schur determinant identity** (unit matrix): when `IsUnit B`,
`(fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
  B.det * (a - x ⬝ᵥ (B⁻¹ *ᵥ x))`. -/
theorem det_fromBlocks_replicateRow_replicateCol_self_of_isUnit
    (a : R) (x : m → R) {B : Matrix m m R} (hB : IsUnit B) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι x) (replicateCol ι x) B).det =
      B.det * (a - x ⬝ᵥ (B⁻¹ *ᵥ x)) :=
  det_fromBlocks_replicateRow_replicateCol_self_of_isUnit_det a x ((isUnit_iff_isUnit_det B).mp hB)

private lemma adjugate_fromBlocks_zero_of_isLeftRegular [Fintype n] [DecidableEq n]
    (X : Matrix m m R) (Y : Matrix n n R)
    (hX : IsLeftRegular X.det) (hY : IsLeftRegular Y.det) :
    (fromBlocks X 0 0 Y).adjugate = fromBlocks (Y.det • X.adjugate) 0 0 (X.det • Y.adjugate) := by
  have hmul :
      fromBlocks X 0 0 Y * (fromBlocks X 0 0 Y).adjugate =
        fromBlocks X 0 0 Y * fromBlocks (Y.det • X.adjugate) 0 0 (X.det • Y.adjugate) := by
    rw [mul_adjugate, fromBlocks_multiply, det_fromBlocks_zero₂₁, ← fromBlocks_one, fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, mul_adjugate,
      smul_smul, mul_comm Y.det X.det, smul_zero]
  have hreg : IsLeftRegular (fromBlocks X 0 0 Y).det := by
    rw [det_fromBlocks_zero₂₁]; exact hX.mul hY
  have hleft := congrArg ((fromBlocks X 0 0 Y).adjugate * ·) hmul
  simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hleft
  exact ext fun i j ↦ hreg (congrFun (congrFun hleft i) j)

private lemma adjugate_fromBlocks_zero [Fintype n] [DecidableEq n]
    (X : Matrix m m R) (Y : Matrix n n R) :
    (fromBlocks X 0 0 Y).adjugate = fromBlocks (Y.det • X.adjugate) 0 0 (X.det • Y.adjugate) := by
  let Xt : Matrix m m R[X] := X.map Polynomial.C + (Polynomial.X : R[X]) • 1
  let Yt : Matrix n n R[X] := Y.map Polynomial.C + (Polynomial.X : R[X]) • 1
  have hX0 : (Polynomial.evalRingHom 0).mapMatrix Xt = X := evalRingHom_zero_mapMatrix_shiftX X
  have hY0 : (Polynomial.evalRingHom 0).mapMatrix Yt = Y := evalRingHom_zero_mapMatrix_shiftX Y
  have hmap := congrArg (Polynomial.evalRingHom 0).mapMatrix <|
    adjugate_fromBlocks_zero_of_isLeftRegular Xt Yt
      (isLeftRegular_det_map_C_add_X_smul_one X) (isLeftRegular_det_map_C_add_X_smul_one Y)
  have hLHS :
      (Polynomial.evalRingHom 0).mapMatrix (fromBlocks Xt 0 0 Yt).adjugate =
        (fromBlocks X 0 0 Y).adjugate := by
    rw [RingHom.map_adjugate]; congr 1
    ext (i | i) (j | j) <;>
      simp [RingHom.mapMatrix_apply,
        show ∀ i j, Polynomial.eval 0 (Xt i j) = X i j from fun i j ↦ congrFun (congrFun hX0 i) j,
        show ∀ i j, Polynomial.eval 0 (Yt i j) = Y i j from fun i j ↦ congrFun (congrFun hY0 i) j]
  have hRHS :
      (Polynomial.evalRingHom 0).mapMatrix
          (fromBlocks (Yt.det • Xt.adjugate) 0 0 (Xt.det • Yt.adjugate)) =
        fromBlocks (Y.det • X.adjugate) 0 0 (X.det • Y.adjugate) := by
    have hXadj : (Polynomial.evalRingHom 0).mapMatrix Xt.adjugate = X.adjugate := by
      rw [RingHom.map_adjugate, hX0]
    have hYadj : (Polynomial.evalRingHom 0).mapMatrix Yt.adjugate = Y.adjugate := by
      rw [RingHom.map_adjugate, hY0]
    have hXdet : Polynomial.evalRingHom 0 Xt.det = X.det := by rw [RingHom.map_det, hX0]
    have hYdet : Polynomial.evalRingHom 0 Yt.det = Y.det := by rw [RingHom.map_det, hY0]
    ext (i | i) (j | j)
    · have hij : Polynomial.evalRingHom 0 (Xt.adjugate i j) = X.adjugate i j :=
        congrFun (congrFun hXadj i) j
      simp only [RingHom.mapMatrix_apply, map_apply, fromBlocks_apply₁₁, Matrix.smul_apply,
        smul_eq_mul, map_mul, hYdet, hij]
    · simp
    · simp
    · have hij : Polynomial.evalRingHom 0 (Yt.adjugate i j) = Y.adjugate i j :=
        congrFun (congrFun hYadj i) j
      simp only [RingHom.mapMatrix_apply, map_apply, fromBlocks_apply₂₂, Matrix.smul_apply,
        smul_eq_mul, map_mul, hXdet, hij]
  rwa [hLHS, hRHS] at hmap

/-- **Unconditional two-block-diagonal symmetric bordered adjugate determinant identity** over any
commutative ring `R`. -/
theorem det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self [Fintype n] [DecidableEq n]
    (a : R) (ν : m → R) (ρ : n → R) (X : Matrix m m R) (Y : Matrix n n R) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι (Sum.elim ν ρ))
      (replicateCol ι (Sum.elim ν ρ)) (fromBlocks X 0 0 Y)).det =
      a * X.det * Y.det - (ν ⬝ᵥ (X.adjugate *ᵥ ν)) * Y.det - X.det * (ρ ⬝ᵥ (Y.adjugate *ᵥ ρ)) := by
  rw [det_fromBlocks_replicateRow_replicateCol_self, det_fromBlocks_zero₂₁,
    adjugate_fromBlocks_zero, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- **Two-block-diagonal symmetric bordered Schur determinant identity** (unit determinants). -/
theorem det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self_of_isUnit_det
    [Fintype n] [DecidableEq n] (a : R) (ν : m → R) (ρ : n → R)
    {X : Matrix m m R} {Y : Matrix n n R} (hX : IsUnit X.det) (hY : IsUnit Y.det) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι (Sum.elim ν ρ))
      (replicateCol ι (Sum.elim ν ρ)) (fromBlocks X 0 0 Y)).det =
      X.det * Y.det * (a - ν ⬝ᵥ (X⁻¹ *ᵥ ν) - ρ ⬝ᵥ (Y⁻¹ *ᵥ ρ)) := by
  have hdetXY : IsUnit (fromBlocks X 0 0 Y).det := by rw [det_fromBlocks_zero₂₁]; exact hX.mul hY
  have hinvXY : (fromBlocks X 0 0 Y)⁻¹ = fromBlocks X⁻¹ 0 0 Y⁻¹ := inv_eq_right_inv <| by
    rw [fromBlocks_multiply]; simp [mul_nonsing_inv _ hX, mul_nonsing_inv _ hY, fromBlocks_one]
  rw [det_fromBlocks_replicateRow_replicateCol_self_of_isUnit_det a (Sum.elim ν ρ) hdetXY,
    det_fromBlocks_zero₂₁, hinvXY, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]; ring

/-- **Two-block-diagonal symmetric bordered Schur determinant identity** (unit matrices). -/
theorem det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self_of_isUnit
    [Fintype n] [DecidableEq n] (a : R) (ν : m → R) (ρ : n → R)
    {X : Matrix m m R} {Y : Matrix n n R} (hX : IsUnit X) (hY : IsUnit Y) :
    (fromBlocks (of fun _ _ : ι ↦ a) (replicateRow ι (Sum.elim ν ρ))
      (replicateCol ι (Sum.elim ν ρ)) (fromBlocks X 0 0 Y)).det =
      X.det * Y.det * (a - ν ⬝ᵥ (X⁻¹ *ᵥ ν) - ρ ⬝ᵥ (Y⁻¹ *ᵥ ρ)) :=
  det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self_of_isUnit_det a ν ρ
    ((isUnit_iff_isUnit_det X).mp hX) ((isUnit_iff_isUnit_det Y).mp hY)

end BorderedAdjugateSchur

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active witness on `Fin 3` (`K_{1,2}` adjacency matrix) with surjective equitable partition
`π : Fin 3 → Fin 2` and `sSup {μ | M.charpoly.IsRoot μ} = hA.isSymm.maxEigenvalue = √2`. -/
theorem exists_equitablePartition_maxEigenvalue_witness :
    ∃ (π : Fin 3 → Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
      (hA : A.IsHermitian),
      Function.Surjective π ∧ IsEquitablePartition π M A ∧ (∀ i j, 0 ≤ A i j) ∧
        sSup {μ : ℝ | M.charpoly.IsRoot μ} = hA.isSymm.maxEigenvalue ∧
        hA.isSymm.maxEigenvalue = Real.sqrt 2 := by
  let π : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then 0 else 2) else (if b = 0 then 1 else 0)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 1 else 0
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hπ : Function.Surjective π := fun | 0 => ⟨0, rfl⟩ | 1 => ⟨1, rfl⟩
  have hEq : IsEquitablePartition π M A := fun i b ↦ by
    fin_cases i <;> fin_cases b <;>
      simp [π, M, A, Fin.sum_univ_three, Finset.sum_filter]; norm_num
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ by simp only [A, of_apply]; split_ifs <;> norm_num
  have hcpM : M.charpoly = Polynomial.X ^ 2 - Polynomial.C 2 := by
    rw [charpoly, det_fin_two]; simp [charmatrix, M]; ring
  have hmax : hA.isSymm.maxEigenvalue = Real.sqrt 2 := by
    rw [← hEq.csSup_isRoot_charpoly_eq_maxEigenvalue hπ hA hA_nn, hcpM]
    refine IsGreatest.csSup_eq ⟨?_, fun μ hμ ↦ ?_⟩
    · simp [Polynomial.IsRoot.def, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hμ
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨π, M, A, hA, hπ, hEq, hA_nn,
    hEq.csSup_isRoot_charpoly_eq_maxEigenvalue hπ hA hA_nn, hmax⟩

/-- Active witness on `Fin 2` (`p = ![1, 2]`, `d = ![1, 2]`, `c = ![0, 1]`) demonstrating
`charpoly_shiftedBlockEquitableMatrix`. -/
theorem exists_charpoly_shiftedBlockEquitableMatrix_witness :
    ∃ (p : Fin 2 → ℕ) (d c : Fin 2 → ℝ) (b : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, 1 ≤ p i) ∧ b.IsSymm ∧
        (shiftedBlockEquitableMatrix p d c b).charpoly =
          (shiftedBlockEquitableQuotient p d c b).charpoly * (Polynomial.X - Polynomial.C 1) := by
  let p : Fin 2 → ℕ := ![1, 2]
  let d : Fin 2 → ℝ := ![1, 2]
  let c : Fin 2 → ℝ := ![0, 1]
  let b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hp : ∀ i, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  have hb : b.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [b]
  refine ⟨p, d, c, b, hp, hb, ?_⟩
  rw [charpoly_shiftedBlockEquitableMatrix p hp d c b, Fin.prod_univ_two]
  simp only [p, d, c, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self, pow_zero, one_mul,
    Nat.reduceSub, pow_one]; norm_num

/-- Sharpness counterexample: dropping surjectivity (allowing empty block `β 1 = Fin 0`) breaks
quotient eigenvalue inclusion (`1` is a root of `M.charpoly` but not of
`(fromSigmaBlocks B).charpoly`). -/
theorem exists_empty_block_not_isRoot_charpoly :
    ∃ (β : Fin 2 → Type) (_ : ∀ i, Fintype (β i)) (_ : ∀ i, DecidableEq (β i))
      (B : ∀ i j : Fin 2, Matrix (β i) (β j) ℝ) (_ : (fromSigmaBlocks B).IsSymm)
      (M : Matrix (Fin 2) (Fin 2) ℝ)
      (_ : IsEquitablePartition Sigma.fst M (fromSigmaBlocks B))
      (μ : ℝ) (_ : M.charpoly.IsRoot μ),
      ¬ (fromSigmaBlocks B).charpoly.IsRoot μ := by
  let β : Fin 2 → Type := fun | 0 => Fin 1 | 1 => Fin 0
  let instF : ∀ i, Fintype (β i) := fun | 0 => inferInstance | 1 => inferInstance
  let instD : ∀ i, DecidableEq (β i) := fun | 0 => inferInstance | 1 => inferInstance
  let B : ∀ i j : Fin 2, Matrix (β i) (β j) ℝ := 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  have hsymm : (fromSigmaBlocks B).IsSymm := (isSymm_fromSigmaBlocks_iff B).mpr fun _ _ ↦ rfl
  have hEq : IsEquitablePartition Sigma.fst M (fromSigmaBlocks B) :=
    isEquitablePartition_fromSigmaBlocks fun i x j ↦ by
      fin_cases i
      · fin_cases j <;> simp [B, M]
      · exact Fin.elim0 x
  have hrootM : M.charpoly.IsRoot 1 := by
    rw [charpoly_diagonal, Fin.prod_univ_two]; simp [Polynomial.IsRoot.def]
  have hnot : ¬ (fromSigmaBlocks B).charpoly.IsRoot 1 := by
    have huniq : Unique (Σ i : Fin 2, β i) :=
      { default := ⟨0, 0⟩
        uniq := fun ⟨i, x⟩ ↦ by
          fin_cases i
          · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim x 0))
          · exact Fin.elim0 x }
    rw [show fromSigmaBlocks B = 0 from fromSigmaBlocks_zero, charpoly_zero, Fintype.card_unique,
      pow_one]; simp [Polynomial.IsRoot.def]
  exact ⟨β, instF, instD, B, hsymm, M, hEq, 1, hrootM, hnot⟩

end Witnesses

end Matrix
