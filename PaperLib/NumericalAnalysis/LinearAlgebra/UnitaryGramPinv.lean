/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

/-!
# Truncated Singular Values, Gram Inversion, and Unitary Pseudoinverses

Numerical linear algebra results extending
`PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD`,
`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, and
`PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD` inside `namespace PaperLib.Matrix`.
The truncated-SVD, positive-definite Gram inversion, and unitary pseudoinverse equivariance
results hold over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), while the coordinate least-squares bridge
(`isLeastSquaresSol_mulVec_pinv` through `existsUnique_isLeastSquaresSol_mulVec`) is over `ℝ`.

1. **Truncated singular-value diagonal and `Matrix.truncatedSVD` bridge** (over `[RCLike 𝕜]`):
   `PaperLib.Matrix.truncSingularValues` together with basic diagonal/Hermitian properties,
   full-rank recovery
   `PaperLib.Matrix.IsUnitaryFullSVD.submatrix_min_mul_truncSingularValues_mul_conjTranspose`, and
   the spectral-gap / tail-zero agreement theorem
   `PaperLib.Matrix.IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose`.
2. **Positive-definite square Gram inversion via `Matrix.IsUnitaryFullSVD`** (over `[RCLike 𝕜]`):
   `PaperLib.Matrix.IsUnitaryFullSVD.singularValues_pos_of_posDef_mul_conjTranspose`,
   `PaperLib.Matrix.IsUnitaryFullSVD.isUnit_truncSingularValues_sq`,
   `PaperLib.Matrix.IsUnitaryFullSVD.inv_truncSingularValues_sq`, and
   `PaperLib.Matrix.IsUnitaryFullSVD.inv_mul_conjTranspose_eq`.
3. **Unitary Moore–Penrose pseudoinverse equivariance (`[RCLike 𝕜]`) and coordinate least squares
   (`ℝ`)**:
   `PaperLib.Matrix.IsUnitaryCols.pinv_mul`,
   `PaperLib.Matrix.pinv_mul_of_mul_conjTranspose_eq_one`,
   `PaperLib.Matrix.pinv_of_mem_unitaryGroup`,
   `PaperLib.Matrix.isLeastSquaresSol_mulVec_pinv`,
   `PaperLib.Matrix.norm_toLp_pinv_mulVec_le`,
   `PaperLib.Matrix.pinv_mulVec_eq_of_isLeastSquaresSol_minNorm`, and
   `PaperLib.Matrix.existsUnique_isLeastSquaresSol_mulVec`.

## Main definitions

- `PaperLib.Matrix.truncSingularValues`: leading `r × r` diagonal matrix of the first `r` singular
  values of `W`.

## Main results

- `PaperLib.Matrix.truncSingularValues_self`,
  `PaperLib.Matrix.IsUnitaryFullSVD.submatrix_min_mul_truncSingularValues_mul_conjTranspose`,
  `PaperLib.Matrix.IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose`:
  leading-column submatrix SVD bridge to `Matrix.truncatedSVD`.
- `PaperLib.Matrix.IsUnitaryFullSVD.singularValues_pos_of_posDef_mul_conjTranspose`,
  `PaperLib.Matrix.IsUnitaryFullSVD.isUnit_truncSingularValues_sq`,
  `PaperLib.Matrix.IsUnitaryFullSVD.inv_truncSingularValues_sq`,
  `PaperLib.Matrix.IsUnitaryFullSVD.inv_mul_conjTranspose_eq`: positive-definite square Gram
  inversion via full unitary SVD.
- `PaperLib.Matrix.IsUnitaryCols.pinv_mul`,
  `PaperLib.Matrix.pinv_mul_of_mul_conjTranspose_eq_one`,
  `PaperLib.Matrix.pinv_of_mem_unitaryGroup`: left and right unitary equivariance of `Matrix.pinv`.
- `PaperLib.Matrix.isLeastSquaresSol_mulVec_pinv`,
  `PaperLib.Matrix.norm_toLp_pinv_mulVec_le`,
  `PaperLib.Matrix.pinv_mulVec_eq_of_isLeastSquaresSol_minNorm`,
  `PaperLib.Matrix.existsUnique_isLeastSquaresSol_mulVec`: real coordinate minimum-norm
  least-squares optimality of `A.pinv *ᵥ b`.

## References

- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `ISBN 978-1-4214-0794-4`, `doi:10.56021/9781421407944`.
- Å. Björck, *Numerical Methods for Least Squares Problems*, Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, 1996, `doi:10.1137/1.9781611971484`.
- C. L. Lawson and R. J. Hanson, *Solving Least Squares Problems*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 1995, `doi:10.1137/1.9781611971217`.
* Emma Hart, Bas Peters, Julianne Chung, Matthias Chung, *Latent Space Inference via Paired
  Autoencoders*, arXiv:2601.11397 (2026) (source licensed under CC BY 4.0).

## Tags

singular value decomposition, truncated SVD, Gram matrix, Moore–Penrose pseudoinverse, least squares
-/

public section

open Matrix Unitary
open scoped Matrix ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Truncated singular-value diagonal and `Matrix.truncatedSVD` bridge -/

section TruncSingularValues

/-- Leading `r × r` diagonal matrix of the first `r` singular values of `W`. -/
@[expose] noncomputable def truncSingularValues {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ}
    (W : Matrix (Fin q) (Fin n) 𝕜) (r : ℕ) : Matrix (Fin r) (Fin r) 𝕜 :=
  diagonal fun i : Fin r ↦ ((toEuclideanLin W).singularValues i : 𝕜)

/-- Definitional formula for `PaperLib.Matrix.truncSingularValues`. -/
theorem truncSingularValues_def {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ}
    (W : Matrix (Fin q) (Fin n) 𝕜) (r : ℕ) :
    truncSingularValues W r =
      diagonal fun i : Fin r ↦ ((toEuclideanLin W).singularValues i : 𝕜) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.truncSingularValues`. -/
@[simp, grind =]
theorem truncSingularValues_apply {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ}
    (W : Matrix (Fin q) (Fin n) 𝕜) (r : ℕ) (i j : Fin r) :
    truncSingularValues W r i j =
      if i = j then ((toEuclideanLin W).singularValues i : 𝕜) else 0 := by
  rw [truncSingularValues_def, diagonal_apply]

/-- For `r = 0`, `PaperLib.Matrix.truncSingularValues W 0` is the empty `0 × 0` matrix `0`. -/
@[simp, grind =]
theorem truncSingularValues_zero_right {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ}
    (W : Matrix (Fin q) (Fin n) 𝕜) :
    truncSingularValues W 0 = 0 :=
  Subsingleton.elim _ _

/-- The truncated singular-value matrix of the zero matrix is `0`. -/
@[simp, grind =]
theorem truncSingularValues_zero_left {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ} (r : ℕ) :
    truncSingularValues (0 : Matrix (Fin q) (Fin n) 𝕜) r = 0 := by
  ext i j
  simp

/-- `PaperLib.Matrix.truncSingularValues W r` is Hermitian (indeed real diagonal). -/
theorem isHermitian_truncSingularValues {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ}
    (W : Matrix (Fin q) (Fin n) 𝕜) (r : ℕ) :
    (truncSingularValues W r).IsHermitian := by
  rw [IsHermitian, truncSingularValues_def, diagonal_conjTranspose]
  congr 1
  funext i
  simp

/-- For square `W : Matrix (Fin n) (Fin n) 𝕜`, `truncSingularValues W n` coincides with
`rectDiagMatrix (fun k ↦ ((toEuclideanLin W).singularValues k : 𝕜))`. -/
theorem truncSingularValues_self {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) 𝕜) :
    truncSingularValues W n =
      rectDiagMatrix (fun k : Fin (min n n) ↦ ((toEuclideanLin W).singularValues k : 𝕜)) := by
  ext i j
  simp only [truncSingularValues_apply, rectDiagMatrix_apply, Fin.val_inj]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma submatrix_mul_truncSingularValues_mul_conjTranspose_apply
    {𝕜 : Type*} [RCLike 𝕜] {q n r : ℕ} (W : Matrix (Fin q) (Fin n) 𝕜)
    (U : Matrix (Fin q) (Fin q) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜)
    (hu : r ≤ q) (hv : r ≤ n) (i : Fin q) (j : Fin n) :
    (U.submatrix id (Fin.castLE hu) * truncSingularValues W r *
      (V.submatrix id (Fin.castLE hv))ᴴ) i j =
      ∑ k : Fin r, U i (Fin.castLE hu k) * ((toEuclideanLin W).singularValues k : 𝕜) *
        star (V j (Fin.castLE hv k)) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp
  · intro a _ ha
    simp [ha]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma mul_rectDiagMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ}
    (U : Matrix (Fin q) (Fin q) 𝕜) (σ : Fin (min q n) → ℝ) (i : Fin q) (b : Fin n) :
    (U * rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i b =
      if h : (b : ℕ) < min q n then
        U i ⟨b.val, lt_of_lt_of_le h (min_le_left q n)⟩ * (σ ⟨b.val, h⟩ : 𝕜)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : (b : ℕ) < min q n
  · have hbq : (b : ℕ) < q := lt_of_lt_of_le hb (min_le_left q n)
    rw [dite_eq_left hb, Finset.sum_eq_single ⟨b.val, hbq⟩]
    · simp [rectDiagMatrix_apply]
    · intro a _ ha
      have hne : (a : ℕ) ≠ b := fun h ↦ ha (Fin.ext h)
      simp [rectDiagMatrix_apply, hne]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  · rw [dite_eq_right hb]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hab : (a : ℕ) = b
    · exact absurd (lt_min (hab ▸ a.isLt) b.isLt) hb
    · simp [rectDiagMatrix_apply, hab]

private lemma sum_fin_ite_lt {α : Type*} [AddCommMonoid α] {r N : ℕ} (hr : r ≤ N)
    (f : Fin r → α) :
    (∑ b : Fin N, if h : (b : ℕ) < r then f ⟨b.val, h⟩ else 0) = ∑ k : Fin r, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hr hab]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  · intro b _ hb
    have hbr : ¬ (b : ℕ) < r := fun hlt ↦
      hb (Finset.mem_image.mpr ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hbr]

private lemma IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose_eq_self
    {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ} {W : Matrix (Fin q) (Fin n) 𝕜}
    {U : unitaryGroup (Fin q) 𝕜} {σ : Fin (min q n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hW : IsUnitaryFullSVD W U σ V) {r : ℕ} (hr : r ≤ min q n)
    (htail : ∀ k : ℕ, r ≤ k → k < min q n → (toEuclideanLin W).singularValues k = 0) :
    (U : Matrix (Fin q) (Fin q) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_left _ _))) *
      truncSingularValues W r *
      ((V : Matrix (Fin n) (Fin n) 𝕜).submatrix id
        (Fin.castLE (hr.trans (min_le_right _ _))))ᴴ = W := by
  have hσ_eq := singularValues_eq_of_isUnitaryFullSVD hW
  obtain ⟨_, _, hEq⟩ := (isUnitaryFullSVD_def W U σ V).mp hW
  have hu : r ≤ q := hr.trans (min_le_left q n)
  have hv : r ≤ n := hr.trans (min_le_right q n)
  ext i j
  rw [submatrix_mul_truncSingularValues_mul_conjTranspose_apply]
  conv_rhs => rw [hEq, Matrix.mul_apply]
  have hterm : ∀ b : Fin n,
      ((U : Matrix (Fin q) (Fin q) 𝕜) * rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i b *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ b j =
        if h : (b : ℕ) < r then
          (U : Matrix (Fin q) (Fin q) 𝕜) i (Fin.castLE hu ⟨b.val, h⟩) *
            ((toEuclideanLin W).singularValues b : 𝕜) *
            star ((V : Matrix (Fin n) (Fin n) 𝕜) j (Fin.castLE hv ⟨b.val, h⟩))
        else 0 := fun b ↦ by
    rw [mul_rectDiagMatrix_apply]
    by_cases hbr : (b : ℕ) < r
    · have hbmin : (b : ℕ) < min q n := lt_of_lt_of_le hbr hr
      simp [hbr, hbmin, hσ_eq ⟨b.val, hbmin⟩]
    · rw [dite_eq_right hbr]
      split_ifs with hbmin
      · have hσ0 : σ ⟨b.val, hbmin⟩ = 0 := by
          simpa only [hσ_eq ⟨b.val, hbmin⟩] using htail b (not_lt.mp hbr) hbmin
        simp [hσ0]
      · simp
  simp_rw [hterm]
  exact (sum_fin_ite_lt hv _).symm

private lemma truncatedSVD_eq_self_of_tail_zero
    {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ} (W : Matrix (Fin q) (Fin n) 𝕜) {r : ℕ}
    (htail : ∀ k : ℕ, r ≤ k → k < min q n → (toEuclideanLin W).singularValues k = 0) :
    W.truncatedSVD r = W := by
  classical
  refine toEuclideanLin.injective ?_
  let L := toEuclideanLin W
  let v := L.rightSingularBasis
  let Vsub := v.spanIndices {i | (i : ℕ) < r}
  rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
  refine v.toBasis.ext fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  by_cases hi : (i : ℕ) < r
  · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi)]
  · have horth : v i ∈ Vsubᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
    rw [(Submodule.starProjection_apply_eq_zero_iff Vsub).mpr horth]
    have hσ0 : L.singularValues i = 0 := by
      by_cases hiq : (i : ℕ) < q
      · exact htail i (not_lt.mp hi) (lt_min hiq (by simpa using i.isLt))
      · exact L.singularValues_of_finrank_le_right (by simpa using not_lt.mp hiq)
    symm
    rw [L.apply_rightSingularBasis i, hσ0]
    simp

/-- Full-rank truncation `r = min q n` of any full unitary SVD recovers `W`. -/
theorem IsUnitaryFullSVD.submatrix_min_mul_truncSingularValues_mul_conjTranspose
    {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ} {W : Matrix (Fin q) (Fin n) 𝕜}
    {U : unitaryGroup (Fin q) 𝕜} {σ : Fin (min q n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hW : IsUnitaryFullSVD W U σ V) :
    (U : Matrix (Fin q) (Fin q) 𝕜).submatrix id (Fin.castLE (min_le_left q n)) *
      truncSingularValues W (min q n) *
      ((V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE (min_le_right q n)))ᴴ = W :=
  IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose_eq_self hW le_rfl
    fun _ h₁ h₂ ↦ absurd (h₁.trans_lt h₂) (lt_irrefl _)

/-- **Truncated SVD bridge to `Matrix.truncatedSVD`.** For any full unitary SVD
`IsUnitaryFullSVD W U σ V` and `r ≤ min q n` at a boundary index (`r = 0` or `r = min q n`),
across a strict singular-value gap `σ_r(W) < σ_{r - 1}(W)`, or at a zero tail `σ_r(W) = 0`, the
leading `r`-column SVD product coincides with `W.truncatedSVD r`. -/
theorem IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose
    {𝕜 : Type*} [RCLike 𝕜] {q n : ℕ} {W : Matrix (Fin q) (Fin n) 𝕜}
    {U : unitaryGroup (Fin q) 𝕜} {σ : Fin (min q n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hW : IsUnitaryFullSVD W U σ V) {r : ℕ} (hr : r ≤ min q n)
    (hgap : r = 0 ∨ r = min q n ∨
      (toEuclideanLin W).singularValues r < (toEuclideanLin W).singularValues (r - 1) ∨
      (toEuclideanLin W).singularValues r = 0) :
    (U : Matrix (Fin q) (Fin q) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_left _ _))) *
      truncSingularValues W r *
      ((V : Matrix (Fin n) (Fin n) 𝕜).submatrix id
        (Fin.castLE (hr.trans (min_le_right _ _))))ᴴ = W.truncatedSVD r := by
  rcases hgap with rfl | rfl | hlt | hzero
  · -- Step 1: Handle the rank-`0` boundary case.
    rw [truncatedSVD_zero, truncSingularValues_zero_right, Matrix.mul_zero, Matrix.zero_mul]
  · -- Step 2: Handle the full inner-dimension boundary `r = min q n`.
    rw [IsUnitaryFullSVD.submatrix_min_mul_truncSingularValues_mul_conjTranspose hW,
      truncatedSVD_eq_self_of_tail_zero W fun _ h₁ h₂ ↦ absurd (h₁.trans_lt h₂) (lt_irrefl _)]
  · -- Step 3: Across a strict gap `σ_r < σ_{r - 1}`, match both sides with `W.truncSvdTol tol`.
    set tol : ℝ :=
      ((toEuclideanLin W).singularValues (r - 1) + (toEuclideanLin W).singularValues r) / 2
    have hr1 : 1 ≤ r := by
      by_contra! hr0
      have hr' : r = 0 := by omega
      subst hr'
      exact (lt_irrefl _) hlt
    have hlo : ∀ i : ℕ, i < r → tol ≤ (toEuclideanLin W).singularValues i := fun i hi ↦ by
      have hle : i ≤ r - 1 := by omega
      have hant := (toEuclideanLin W).singularValues_antitone hle
      dsimp only [tol]
      linarith
    have hhi : (toEuclideanLin W).singularValues r < tol := by
      dsimp only [tol]
      linarith
    rw [← truncSvdTol_eq_truncatedSVD W hlo hhi]
    set m : ℕ := min q n
    set U₀ : Matrix (Fin q) (Fin m) 𝕜 :=
      (U : Matrix (Fin q) (Fin q) 𝕜).submatrix id (Fin.castLE (min_le_left q n))
    set V₀ : Matrix (Fin n) (Fin m) 𝕜 :=
      (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE (min_le_right q n))
    set σ₀ : Fin m → ℝ := fun k ↦ (toEuclideanLin W).singularValues k
    have hW₀ : W = U₀ * diagonal (fun k ↦ (σ₀ k : 𝕜)) * V₀ᴴ := by
      simpa [U₀, V₀, σ₀, truncSingularValues_def] using
        (IsUnitaryFullSVD.submatrix_min_mul_truncSingularValues_mul_conjTranspose hW).symm
    have hU₀ : U₀ᴴ * U₀ = 1 :=
      isUnitaryCols_iff.mp
        (isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup U.prop (min_le_left q n))
    have hV₀ : V₀ᴴ * V₀ = 1 :=
      isUnitaryCols_iff.mp
        (isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup V.prop (min_le_right q n))
    rw [truncSvdTol_eq_of_svd hW₀ hU₀ hV₀ (fun k ↦ (toEuclideanLin W).singularValues_nonneg k) tol]
    ext i j
    rw [submatrix_mul_truncSingularValues_mul_conjTranspose_apply, Matrix.mul_apply]
    have hcond : ∀ k : Fin m, (0 < σ₀ k ∧ tol ≤ σ₀ k) ↔ (k : ℕ) < r := fun k ↦ by
      constructor
      · rintro ⟨_, htol⟩
        by_contra! hkr
        have hle := (toEuclideanLin W).singularValues_antitone hkr
        linarith
      · intro hkr
        have htol := hlo k hkr
        have hpos : 0 < tol := lt_of_le_of_lt ((toEuclideanLin W).singularValues_nonneg r) hhi
        exact ⟨lt_of_lt_of_le hpos htol, htol⟩
    have hterm : ∀ k : Fin m,
        ((U₀ * diagonal (fun x ↦ if 0 < σ₀ x ∧ tol ≤ σ₀ x then (σ₀ x : 𝕜) else 0)) i k) *
          V₀ᴴ k j =
        if h : (k : ℕ) < r then
          (U : Matrix (Fin q) (Fin q) 𝕜) i
              (Fin.castLE (hr.trans (min_le_left _ _)) ⟨k.val, h⟩) *
            ((toEuclideanLin W).singularValues k : 𝕜) *
            star ((V : Matrix (Fin n) (Fin n) 𝕜) j
              (Fin.castLE (hr.trans (min_le_right _ _)) ⟨k.val, h⟩))
        else 0 := fun k ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp only [diagonal_apply, ↓reduceIte, hcond]
        split_ifs with hkr
        · simp only [U₀, V₀, σ₀, submatrix_apply, id_eq, conjTranspose_apply, Fin.castLE_mk]
          rfl
        · simp
      · intro a _ ha
        simp [ha]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    simp_rw [hterm]
    exact (sum_fin_ite_lt hr _).symm
  · -- Step 4: On a zero tail `σ_r = 0`, both the submatrix product and `W.truncatedSVD r`
    -- equal `W`.
    have htail : ∀ k : ℕ, r ≤ k → k < min q n → (toEuclideanLin W).singularValues k = 0 :=
      fun k hrk _ ↦ le_antisymm ((toEuclideanLin W).singularValues_antitone hrk |>.trans hzero.le)
        ((toEuclideanLin W).singularValues_nonneg k)
    rw [IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose_eq_self hW hr htail,
      truncatedSVD_eq_self_of_tail_zero W htail]

end TruncSingularValues

/-! ### 2. Positive-definite square Gram inversion via `Matrix.IsUnitaryFullSVD` -/

section SquareGram

private lemma truncSingularValues_sq_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) 𝕜) (r : ℕ) :
    truncSingularValues L r ^ 2 =
      diagonal (fun i : Fin r ↦ (((toEuclideanLin L).singularValues i ^ 2 : ℝ) : 𝕜)) := by
  rw [sq, truncSingularValues_def, diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  rw [sq]

private lemma mul_conjTranspose_eq_of_isUnitaryFullSVD {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) 𝕜} {U : unitaryGroup (Fin n) 𝕜}
    {σ : Fin (min n n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hL : IsUnitaryFullSVD L U σ V) :
    L * Lᴴ = (U : Matrix (Fin n) (Fin n) 𝕜) * truncSingularValues L n ^ 2 *
      (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hσ_eq := singularValues_eq_of_isUnitaryFullSVD hL
  have hUU : (U : Matrix (Fin n) (Fin n) 𝕜) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp U.prop]
  have hSS : rectDiagMatrix (fun i ↦ (σ i : 𝕜)) * (rectDiagMatrix (fun i ↦ (σ i : 𝕜)))ᴴ =
      truncSingularValues L n ^ 2 := by
    rw [rectDiagMatrix_mul_conjTranspose, truncSingularValues_sq_eq]
    congr 1
    funext i
    simp only [min_self, i.isLt, ↓reduceDIte, RCLike.star_def, RCLike.conj_ofReal, ← sq,
      RCLike.ofReal_pow, hσ_eq ⟨i, by simp⟩]
  have hGram := mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hL
  rw [hSS] at hGram
  calc L * Lᴴ
      = ((L * Lᴴ) * (U : Matrix (Fin n) (Fin n) 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    _ = (U : Matrix (Fin n) (Fin n) 𝕜) * truncSingularValues L n ^ 2 *
          (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          rw [hGram]

/-- If `L : Matrix (Fin n) (Fin n) 𝕜` admits a full unitary SVD `IsUnitaryFullSVD L U σ V` and
`(L * Lᴴ).PosDef`, then every singular value `(toEuclideanLin L).singularValues i` is strictly
positive. -/
theorem IsUnitaryFullSVD.singularValues_pos_of_posDef_mul_conjTranspose
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {L : Matrix (Fin n) (Fin n) 𝕜}
    {U : unitaryGroup (Fin n) 𝕜} {σ : Fin (min n n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hL : IsUnitaryFullSVD L U σ V) (hPD : (L * Lᴴ).PosDef) :
    ∀ i : Fin n, 0 < (toEuclideanLin L).singularValues i := by
  have hUU' : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp U.prop]
  have hD : truncSingularValues L n ^ 2 =
      (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (L * Lᴴ) * (U : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [mul_conjTranspose_eq_of_isUnitaryFullSVD hL]
    symm
    calc (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
          ((U : Matrix (Fin n) (Fin n) 𝕜) * truncSingularValues L n ^ 2 *
            (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) * (U : Matrix (Fin n) (Fin n) 𝕜)
        = ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)) *
            truncSingularValues L n ^ 2 *
            ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)) := by
            simp only [Matrix.mul_assoc]
      _ = truncSingularValues L n ^ 2 := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have hinj : Function.Injective (U : Matrix (Fin n) (Fin n) 𝕜).mulVec := fun x y hxy ↦ by
    have hmul : ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ x =
        ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ y := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
    simpa only [hUU', one_mulVec] using hmul
  have hDPD : (truncSingularValues L n ^ 2).PosDef := hD ▸ hPD.conjTranspose_mul_mul_same hinj
  rw [truncSingularValues_sq_eq] at hDPD
  intro i
  have hposK : (0 : 𝕜) < (((toEuclideanLin L).singularValues i ^ 2 : ℝ) : 𝕜) :=
    posDef_diagonal_iff.mp hDPD i
  have hposR : 0 < (toEuclideanLin L).singularValues i ^ 2 := RCLike.ofReal_pos.mp hposK
  exact lt_of_le_of_ne ((toEuclideanLin L).singularValues_nonneg i) fun h0 ↦ by
    simp [← h0] at hposR

/-- Under `(L * Lᴴ).PosDef` and `hr : r ≤ n`, `truncSingularValues L r ^ 2` is a unit. -/
theorem IsUnitaryFullSVD.isUnit_truncSingularValues_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) 𝕜}
    {U : unitaryGroup (Fin n) 𝕜} {σ : Fin (min n n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hL : IsUnitaryFullSVD L U σ V) (hPD : (L * Lᴴ).PosDef) {r : ℕ} (hr : r ≤ n) :
    IsUnit (truncSingularValues L r ^ 2) := by
  have hpos := IsUnitaryFullSVD.singularValues_pos_of_posDef_mul_conjTranspose hL hPD
  rw [truncSingularValues_sq_eq, isUnit_diagonal, Pi.isUnit_iff]
  intro i
  have hi : 0 < (toEuclideanLin L).singularValues (Fin.castLE hr i) :=
    hpos ⟨i, lt_of_lt_of_le i.isLt hr⟩
  exact Ne.isUnit (by exact_mod_cast (sq_pos_of_pos hi).ne')

/-- Under `(L * Lᴴ).PosDef` and `hr : r ≤ n`, `(truncSingularValues L r ^ 2)⁻¹` equals
`diagonal (fun i : Fin r ↦ ((((toEuclideanLin L).singularValues i ^ 2)⁻¹ : ℝ) : 𝕜))`. -/
theorem IsUnitaryFullSVD.inv_truncSingularValues_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) 𝕜}
    {U : unitaryGroup (Fin n) 𝕜} {σ : Fin (min n n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hL : IsUnitaryFullSVD L U σ V) (hPD : (L * Lᴴ).PosDef) {r : ℕ} (hr : r ≤ n) :
    (truncSingularValues L r ^ 2)⁻¹ =
      diagonal (fun i : Fin r ↦ ((((toEuclideanLin L).singularValues i ^ 2)⁻¹ : ℝ) : 𝕜)) := by
  have hpos := IsUnitaryFullSVD.singularValues_pos_of_posDef_mul_conjTranspose hL hPD
  refine Matrix.inv_eq_right_inv ?_
  rw [truncSingularValues_sq_eq, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, one_apply_eq]
    have hne : (((toEuclideanLin L).singularValues i ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (hpos ⟨i, lt_of_lt_of_le i.isLt hr⟩)).ne'
    have hinv :
        ((((toEuclideanLin L).singularValues i ^ 2)⁻¹ : ℝ) : 𝕜) =
          (((toEuclideanLin L).singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ := by
      push_cast; rfl
    rw [hinv]
    exact mul_inv_cancel₀ hne
  · simp [hij]

/-- Under `(L * Lᴴ).PosDef`, `(L * Lᴴ)⁻¹` equals
`U * diagonal (fun i ↦ ((((toEuclideanLin L).singularValues i ^ 2)⁻¹ : ℝ) : 𝕜)) * Uᴴ`. -/
theorem IsUnitaryFullSVD.inv_mul_conjTranspose_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {L : Matrix (Fin n) (Fin n) 𝕜}
    {U : unitaryGroup (Fin n) 𝕜} {σ : Fin (min n n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hL : IsUnitaryFullSVD L U σ V) (hPD : (L * Lᴴ).PosDef) :
    (L * Lᴴ)⁻¹ =
      (U : Matrix (Fin n) (Fin n) 𝕜) *
        diagonal (fun i : Fin n ↦ ((((toEuclideanLin L).singularValues i ^ 2)⁻¹ : ℝ) : 𝕜)) *
        (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hUU : (U : Matrix (Fin n) (Fin n) 𝕜) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp U.prop]
  have hUU' : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp U.prop]
  have hdet : IsUnit (truncSingularValues L n ^ 2).det :=
    (isUnit_iff_isUnit_det _).mp (IsUnitaryFullSVD.isUnit_truncSingularValues_sq hL hPD le_rfl)
  rw [← IsUnitaryFullSVD.inv_truncSingularValues_sq hL hPD le_rfl]
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_conjTranspose_eq_of_isUnitaryFullSVD hL]
  calc ((U : Matrix (Fin n) (Fin n) 𝕜) * truncSingularValues L n ^ 2 *
          (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
        ((U : Matrix (Fin n) (Fin n) 𝕜) * (truncSingularValues L n ^ 2)⁻¹ *
          (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)
      = (U : Matrix (Fin n) (Fin n) 𝕜) *
          (truncSingularValues L n ^ 2 * ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            (U : Matrix (Fin n) (Fin n) 𝕜)) * (truncSingularValues L n ^ 2)⁻¹) *
          (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin n) (Fin n) 𝕜) *
          (truncSingularValues L n ^ 2 * (truncSingularValues L n ^ 2)⁻¹) *
          (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rw [hUU', Matrix.mul_one]
    _ = (U : Matrix (Fin n) (Fin n) 𝕜) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = 1 := hUU

end SquareGram

/-! ### 3. Unitary Moore–Penrose equivariance and coordinate least-squares bridges -/

section UnitaryPinv

/-- **Left unitary-column equivariance of Moore–Penrose pseudoinverse.** For `Q : Matrix m k 𝕜`
with `Q.IsUnitaryCols` and any `B : Matrix k p 𝕜`, `(Q * B).pinv = B.pinv * Qᴴ`. -/
theorem IsUnitaryCols.pinv_mul {𝕜 m k p : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype p] [DecidableEq k]
    {Q : Matrix m k 𝕜} (hQ : Q.IsUnitaryCols) (B : Matrix k p 𝕜) :
    (Q * B).pinv = B.pinv * Qᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (Q * B) * (B.pinv * Qᴴ) * (Q * B)
        = Q * (B * B.pinv) * (Qᴴ * Q) * B := by simp only [Matrix.mul_assoc]
      _ = Q * (B * B.pinv * B) := by
          rw [isUnitaryCols_iff.mp hQ, Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * B := by rw [mul_pinv_mul_self]
  · calc (B.pinv * Qᴴ) * (Q * B) * (B.pinv * Qᴴ)
        = B.pinv * (Qᴴ * Q) * B * B.pinv * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = (B.pinv * B * B.pinv) * Qᴴ := by
          rw [isUnitaryCols_iff.mp hQ, Matrix.mul_one]
      _ = B.pinv * Qᴴ := by rw [pinv_mul_self_mul_pinv]
  · have hmul : (Q * B) * (B.pinv * Qᴴ) = Q * (B * B.pinv) * Qᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hmul]
    exact isHermitian_mul_mul_conjTranspose Q (isHermitian_mul_pinv B)
  · have hmul : (B.pinv * Qᴴ) * (Q * B) = B.pinv * B := by
      calc (B.pinv * Qᴴ) * (Q * B) = B.pinv * (Qᴴ * Q) * B := by simp only [Matrix.mul_assoc]
        _ = B.pinv * B := by rw [isUnitaryCols_iff.mp hQ, Matrix.mul_one]
    rw [hmul]
    exact isHermitian_pinv_mul B

/-- **Right unitary-row equivariance of Moore–Penrose pseudoinverse.** For `R : Matrix k n 𝕜`
with `R * Rᴴ = 1` and any `B : Matrix m k 𝕜`, `(B * R).pinv = Rᴴ * B.pinv`. -/
theorem pinv_mul_of_mul_conjTranspose_eq_one {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    {R : Matrix k n 𝕜} (hR : R * Rᴴ = 1) (B : Matrix m k 𝕜) :
    (B * R).pinv = Rᴴ * B.pinv := by
  have hR' : Rᴴ.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_conjTranspose, hR]
  have hpinv : (B * R).pinvᴴ = (Rᴴ * Bᴴ).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul]
  rw [← conjTranspose_conjTranspose (B * R).pinv, hpinv, IsUnitaryCols.pinv_mul hR' Bᴴ,
    conjTranspose_mul, conjTranspose_conjTranspose, pinv_conjTranspose,
    conjTranspose_conjTranspose]

/-- For a square unitary matrix `U ∈ unitaryGroup m 𝕜`, `U.pinv = Uᴴ`. -/
theorem pinv_of_mem_unitaryGroup {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) :
    U.pinv = Uᴴ := by
  simpa only [Matrix.mul_one, pinv_one, Matrix.one_mul] using
    IsUnitaryCols.pinv_mul (IsUnitaryCols.of_mem_unitaryGroup hU) (1 : Matrix m m 𝕜)

private lemma toEuclideanLin_toLp_sub {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b = WithLp.toLp 2 (A *ᵥ x - b) := by
  ext i
  simp [toEuclideanLin, toLpLin_apply]

private lemma toEuclideanLin_pinv_toLp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    A.pinv.toEuclideanLin (WithLp.toLp 2 b) = WithLp.toLp 2 (A.pinv *ᵥ b) := by
  ext i
  simp [toEuclideanLin, toLpLin_apply]

private lemma isLeastSquaresSol_toLp_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x) ↔
      ∀ y : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ y - b)‖ := by
  constructor
  · intro hx y
    have hy := hx (WithLp.toLp 2 y)
    rwa [toEuclideanLin_toLp_sub, toEuclideanLin_toLp_sub] at hy
  · intro hx y
    have hy := hx y.ofLp
    rwa [← toEuclideanLin_toLp_sub, ← toEuclideanLin_toLp_sub] at hy

/-- For `A : Matrix m n ℝ` and `b : m → ℝ`, `A.pinv *ᵥ b` minimizes the Euclidean residual
`‖WithLp.toLp 2 (A *ᵥ x - b)‖` over all `x : n → ℝ`. -/
theorem isLeastSquaresSol_mulVec_pinv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ (A.pinv *ᵥ b) - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ y - b)‖ := by
  classical
  have h := isLeastSquaresSol_pinv A (WithLp.toLp 2 b) (WithLp.toLp 2 y)
  rwa [toEuclideanLin_pinv_toLp, toEuclideanLin_toLp_sub, toEuclideanLin_toLp_sub] at h

/-- `A.pinv *ᵥ b` has minimum Euclidean norm among coordinate residual minimizers of `(A, b)`. -/
theorem norm_toLp_pinv_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {y : n → ℝ}
    (hy : ∀ z : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ y - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ z - b)‖) :
    ‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 y‖ := by
  classical
  have hsol : A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 y) :=
    (isLeastSquaresSol_toLp_iff A b y).mpr hy
  simpa only [toEuclideanLin_pinv_toLp] using norm_pinv_toEuclideanLin_le hsol

/-- Any coordinate residual minimizer of minimum Euclidean norm equals `A.pinv *ᵥ b`. -/
theorem pinv_mulVec_eq_of_isLeastSquaresSol_minNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {x : n → ℝ}
    (hx_sol : ∀ y : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ y - b)‖)
    (hx_min : ∀ y : n → ℝ,
      (∀ z : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ y - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ z - b)‖) →
      ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 y‖) :
    x = A.pinv *ᵥ b := by
  classical
  have hx' : A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x) :=
    (isLeastSquaresSol_toLp_iff A b x).mpr hx_sol
  have hnorm : ‖WithLp.toLp 2 x‖ = ‖A.pinv.toEuclideanLin (WithLp.toLp 2 b)‖ :=
    le_antisymm
      (toEuclideanLin_pinv_toLp A b ▸ hx_min (A.pinv *ᵥ b) (isLeastSquaresSol_mulVec_pinv A b))
      (toEuclideanLin_pinv_toLp A b ▸ norm_toLp_pinv_mulVec_le A b hx_sol)
  have heq : WithLp.toLp 2 x = A.pinv.toEuclideanLin (WithLp.toLp 2 b) :=
    (norm_eq_norm_pinv_iff_eq hx').mp hnorm
  simpa only [toEuclideanLin_pinv_toLp] using congrArg WithLp.ofLp heq

/-- **Unique minimum-norm least-squares characterization in coordinate form.** For every
`A : Matrix m n ℝ` and `b : m → ℝ`, `A.pinv *ᵥ b` is the unique vector `x : n → ℝ` minimizing
`‖WithLp.toLp 2 (A *ᵥ x - b)‖` of minimum Euclidean norm `‖WithLp.toLp 2 x‖`. -/
theorem existsUnique_isLeastSquaresSol_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    ∃! x : n → ℝ,
      (∀ y : n → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ y - b)‖) ∧
        (∀ y : n → ℝ,
          (∀ z : n → ℝ,
            ‖WithLp.toLp 2 (A *ᵥ y - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ z - b)‖) →
          ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 y‖) := by
  refine ⟨A.pinv *ᵥ b,
    ⟨isLeastSquaresSol_mulVec_pinv A b, fun y hy ↦ norm_toLp_pinv_mulVec_le A b hy⟩, ?_⟩
  rintro x ⟨hx_sol, hx_min⟩
  exact pinv_mulVec_eq_of_isLeastSquaresSol_minNorm A b hx_sol hx_min

end UnitaryPinv

/-! ### 4. Concrete rectangular SVD and unitary-column pseudoinverse examples -/

section Examples

-- Concrete `Fin 2 × Fin 3` rectangular SVD check: a non-diagonal matrix with distinct singular
-- values `10` and `5`, non-identity unitary factors, and rank-`1` submatrix truncation agreeing
-- with `W.truncatedSVD 1`.
example :
    ∃ (W : Matrix (Fin 2) (Fin 3) ℝ) (U : unitaryGroup (Fin 2) ℝ)
      (σ : Fin (min 2 3) → ℝ) (V : unitaryGroup (Fin 3) ℝ),
      W 0 2 ≠ 0 ∧ W 1 0 ≠ 0 ∧
      IsUnitaryFullSVD W U σ V ∧
      (toEuclideanLin W).singularValues 0 = 10 ∧
      (toEuclideanLin W).singularValues 1 = 5 ∧
      (U : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (Fin.castLE (by decide)) *
        truncSingularValues W 1 *
        ((V : Matrix (Fin 3) (Fin 3) ℝ).submatrix id (Fin.castLE (by decide)))ᴴ =
        W.truncatedSVD 1 := by
  let W : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![
    ![6, 0, -4],
    ![8, 0, 3]]
  let Umat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![3 / 5, -(4 / 5)],
    ![4 / 5, 3 / 5]]
  let Vmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![1, 0, 0],
    ![0, 0, 1],
    ![0, 1, 0]]
  have hU : Umat ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Umat] <;> norm_num
  have hV : Vmat ∈ unitaryGroup (Fin 3) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Vmat]
  let U : unitaryGroup (Fin 2) ℝ := ⟨Umat, hU⟩
  let V : unitaryGroup (Fin 3) ℝ := ⟨Vmat, hV⟩
  let σ : Fin (min 2 3) → ℝ := fun i ↦ if i.val = 0 then 10 else 5
  have hSVD : IsUnitaryFullSVD W U σ V := by
    refine (isUnitaryFullSVD_def W U σ V).mpr ⟨fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ]
    · fin_cases a <;> fin_cases b <;> simp [σ] at hab ⊢
      norm_num
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [W, U, V, Umat, Vmat, σ] <;> norm_num
  have hσ0 : (toEuclideanLin W).singularValues 0 = 10 := by
    simpa [σ] using (singularValues_eq_of_isUnitaryFullSVD hSVD ⟨0, by decide⟩).symm
  have hσ1 : (toEuclideanLin W).singularValues 1 = 5 := by
    simpa [σ] using (singularValues_eq_of_isUnitaryFullSVD hSVD ⟨1, by decide⟩).symm
  have hgap : (toEuclideanLin W).singularValues 1 < (toEuclideanLin W).singularValues 0 := by
    rw [hσ0, hσ1]
    norm_num
  have hw02 : W 0 2 ≠ 0 := by simp [W]
  have hw10 : W 1 0 ≠ 0 := by simp [W]
  exact ⟨W, U, σ, V, hw02, hw10, hSVD, hσ0, hσ1,
    IsUnitaryFullSVD.submatrix_mul_truncSingularValues_mul_conjTranspose hSVD (by decide)
      (Or.inr (Or.inr (Or.inl hgap)))⟩

-- Concrete unitary-column pseudoinverse equivariance check on `Fin 3 × Fin 2` and a singular
-- rank-`1` `Fin 2 × Fin 2` matrix.
example :
    ∃ (Q : Matrix (Fin 3) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
      Q.IsUnitaryCols ∧ (Q * B).pinv = B.pinv * Qᴴ ∧
        (Q * B).pinv = Matrix.of ![
          ![3 / 10, 4 / 10, 0],
          ![0, 0, 0]] := by
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![
    ![3 / 5, 0],
    ![4 / 5, 0],
    ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![2, 0],
    ![0, 0]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![2⁻¹, 0],
    ![0, 0]]
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    (fin_cases i <;> fin_cases j <;> simp [Q])
    norm_num
  have hBpinv : B.pinv = G := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [B, G]
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [B, G]
    · rw [IsHermitian]
      ext i j
      rw [conjTranspose_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [B, G]
    · rw [IsHermitian]
      ext i j
      rw [conjTranspose_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [B, G]
  refine ⟨Q, B, hQ, IsUnitaryCols.pinv_mul hQ B, ?_⟩
  rw [IsUnitaryCols.pinv_mul hQ B, hBpinv]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  (fin_cases i <;> fin_cases j <;> simp [G, Q]) <;> norm_num

end Examples

end PaperLib.Matrix
