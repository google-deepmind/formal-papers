module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Submatrix Singular Value Interlacing, Truncation Monotonicity, and Positive-Semidefinite Spectra

Singular value interlacing and low-rank residual monotonicity for submatrices over `RCLike`
scalars (with real specializations on `Matrix.singularValue` and `Matrix.spectralNorm`), together
with singular-value and eigenvalue coincidence for Hermitian positive-semidefinite and
positive-definite matrices under standard Lean axioms.

## Main declarations

* `Matrix.submatrixColIsometry`, `Matrix.adjoint_submatrixColIsometry_apply`,
  `Matrix.norm_adjoint_submatrixColIsometry_le`, `Matrix.toEuclideanLin_submatrix`: isometric
  coordinate zero-extension, adjoint coordinate restriction, and submatrix operator factorization.
* `Matrix.singularValues_submatrix_le`, `Matrix.le_singularValues_submatrix`,
  `Matrix.singularValue_submatrix_le`, `Matrix.le_singularValue_submatrix`,
  `Matrix.spectralNorm_submatrix_le`: Thompson's two-sided submatrix singular value interlacing
  and spectral-norm monotonicity.
* `Matrix.l2_opNorm_sub_truncatedSVD_submatrix_le`,
  `Matrix.spectralNorm_sub_truncatedSVD_submatrix_le`,
  `Matrix.frobenius_norm_sub_truncatedSVD_submatrix_le`: spectral and Frobenius monotonicity of
  rank-`p` truncated-SVD residuals on submatrices.
* `Matrix.PosSemidef.singularValues_eq_eigenvalues₀`,
  `Matrix.PosDef.singularValues_inv_eq_inv_eigenvalues₀`,
  `Matrix.PosDef.singularValues_zero_eq_eigenvalues₀`,
  `Matrix.PosDef.singularValues_zero_inv_eq_inv_eigenvalues₀` (and real counterparts): coincidence
  of singular values with ordered eigenvalues and reciprocal eigenvalues.
* `Matrix.singularValue_submatrix_diag_fin_two_eq`,
  `Matrix.singularValue_submatrix_ones_fin_two_strict`,
  `Matrix.lt_singularValue_submatrix_duplicate_col`: sharpness and column-duplication witnesses.

## References

* R. C. Thompson, *Principal submatrices IX: Interlacing inequalities for singular values of
  submatrices*, Linear Algebra and its Applications 5 (1972), 1–12.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 7.3.9 and Corollary 7.3.5.
* Guannan Hu, Sarah L. Dance, *Efficient computation of matrix-vector products with full
  observation weighting matrices in data assimilation*, arXiv:2109.02091 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Module (finrank)
open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Coordinate Zero-Extension Isometry and Submatrix Factorization -/

section SubmatrixFactorization

variable {𝕜 m n α β : Type*} [RCLike 𝕜]

/-- Isometric zero-extension `EuclideanSpace 𝕜 β →ₗᵢ[𝕜] EuclideanSpace 𝕜 n` along an injective
index map `c : β → n`, placing `x b` in coordinate `c b` and `0` outside `Set.range c`. -/
noncomputable def submatrixColIsometry [Fintype β] [Fintype n] {c : β → n}
    (hc : Function.Injective c) : EuclideanSpace 𝕜 β →ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
  LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 ⟨c, hc⟩

/-- Definitional expansion of `Matrix.submatrixColIsometry`. -/
theorem submatrixColIsometry_def [Fintype β] [Fintype n] {c : β → n}
    (hc : Function.Injective c) :
    submatrixColIsometry (𝕜 := 𝕜) hc = LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 ⟨c, hc⟩ := by rfl

@[simp]
theorem submatrixColIsometry_apply_self [Fintype β] [Fintype n] {c : β → n}
    (hc : Function.Injective c) (x : EuclideanSpace 𝕜 β) (b : β) :
    submatrixColIsometry hc x (c b) = x b :=
  LinearIsometry.piLpExtendByZero_apply_apply ⟨c, hc⟩ x b

/-- Coordinates outside `Set.range c` vanish under `Matrix.submatrixColIsometry`. -/
theorem submatrixColIsometry_apply_eq_zero [Fintype β] [Fintype n] {c : β → n}
    (hc : Function.Injective c) (x : EuclideanSpace 𝕜 β) {j : n} (hj : j ∉ Set.range c) :
    submatrixColIsometry hc x j = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero (f := ⟨c, hc⟩) hj x

/-- The Hilbert-space adjoint of `Matrix.submatrixColIsometry hr` restricts coordinates along `r`:
`(submatrixColIsometry hr).toLinearMap.adjoint y a = y (r a)`. -/
@[simp, grind =]
theorem adjoint_submatrixColIsometry_apply [Fintype α] [Fintype m] {r : α → m}
    (hr : Function.Injective r) (y : EuclideanSpace 𝕜 m) (a : α) :
    (submatrixColIsometry hr).toLinearMap.adjoint y a = y (r a) := by
  suffices h : (submatrixColIsometry hr).toLinearMap.adjoint y =
      WithLp.toLp 2 (fun b ↦ y (r b)) from congrArg (fun v : EuclideanSpace 𝕜 α ↦ v a) h
  refine ext_inner_right 𝕜 fun z ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, LinearIsometry.coe_toLinearMap,
    submatrixColIsometry_def]
  conv_lhs => enter [2, i]; rw [mul_comm]
  rw [LinearIsometry.sum_mul_piLpExtendByZero ⟨r, hr⟩ z (fun i ↦ starRingEnd 𝕜 (y i))]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]

/-- The Hilbert-space adjoint of `Matrix.submatrixColIsometry` is a contraction. -/
theorem norm_adjoint_submatrixColIsometry_le [Fintype α] [Fintype m] {r : α → m}
    (hr : Function.Injective r) (y : EuclideanSpace 𝕜 m) :
    ‖(submatrixColIsometry hr).toLinearMap.adjoint y‖ ≤ ‖y‖ := by
  set w := (submatrixColIsometry hr).toLinearMap.adjoint y
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
  · linarith [norm_nonneg y]
  · have hsq : ‖w‖ * ‖w‖ ≤ ‖y‖ * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = RCLike.re ⟪(submatrixColIsometry hr).toLinearMap.adjoint y, w⟫_𝕜 := by
              rw [show (submatrixColIsometry hr).toLinearMap.adjoint y = w from rfl,
                inner_self_eq_norm_sq, sq]
        _ = RCLike.re ⟪y, (submatrixColIsometry hr).toLinearMap w⟫_𝕜 := by
              rw [LinearMap.adjoint_inner_left]
        _ ≤ ‖y‖ * ‖(submatrixColIsometry hr).toLinearMap w‖ := re_inner_le_norm _ _
        _ = ‖y‖ * ‖w‖ := by simp
    exact le_of_mul_le_mul_right hsq hwpos

/-- **Submatrix Euclidean operator factorization**: for injective row and column maps `r : α → m`
and `c : β → n`, `toEuclideanLin (A.submatrix r c)` factors through `submatrixColIsometry`. -/
theorem toEuclideanLin_submatrix [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix m n 𝕜)
    {r : α → m} {c : β → n} (hr : Function.Injective r) (hc : Function.Injective c) :
    toEuclideanLin (A.submatrix r c) =
      (submatrixColIsometry hr).toLinearMap.adjoint ∘ₗ
        toEuclideanLin A ∘ₗ (submatrixColIsometry hc).toLinearMap := by
  refine LinearMap.ext fun x ↦ PiLp.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, adjoint_submatrixColIsometry_apply]
  simp only [toLpLin_apply, submatrix_apply, mulVec, dotProduct, LinearIsometry.coe_toLinearMap,
    submatrixColIsometry_def]
  simpa only [Function.Embedding.coeFn_mk] using
    (LinearIsometry.sum_mul_piLpExtendByZero ⟨c, hc⟩ x (A (r a))).symm

theorem toEuclideanLin_submatrix_apply [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix m n 𝕜)
    {r : α → m} {c : β → n} (hr : Function.Injective r) (hc : Function.Injective c)
    (x : EuclideanSpace 𝕜 β) :
    toEuclideanLin (A.submatrix r c) x =
      (submatrixColIsometry hr).toLinearMap.adjoint
        (toEuclideanLin A (submatrixColIsometry hc x)) := by
  rw [toEuclideanLin_submatrix A hr hc]; rfl

end SubmatrixFactorization

/-! ### 2. Thompson Two-Sided Submatrix Singular Value Interlacing -/

section ThompsonInterlacing

private theorem singularValues_comp_submatrixColIsometry_le {𝕜 m n β : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype β] (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m)
    {c : β → n} (hc : Function.Injective c) (i : ℕ) :
    (T ∘ₗ (submatrixColIsometry hc).toLinearMap).singularValues i ≤ T.singularValues i := by
  rw [← LinearMap.singularValues_adjoint, LinearMap.adjoint_comp,
    ← LinearMap.singularValues_adjoint T]
  simpa only [one_mul] using LinearMap.singularValues_comp_le (c := 1)
    (submatrixColIsometry hc).toLinearMap.adjoint T.adjoint
    (fun y ↦ by simpa only [one_mul] using norm_adjoint_submatrixColIsometry_le hc y) i

private theorem le_singularValues_comp_submatrixColIsometry {𝕜 m n β : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype β] (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m)
    {c : β → n} (hc : Function.Injective c) (i : ℕ) :
    T.singularValues (i + (Fintype.card n - Fintype.card β)) ≤
      (T ∘ₗ (submatrixColIsometry hc).toLinearMap).singularValues i := by
  set W := submatrixColIsometry (𝕜 := 𝕜) hc
  have hE : finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hG : finrank 𝕜 (EuclideanSpace 𝕜 β) = Fintype.card β := finrank_euclideanSpace
  have hKN : Fintype.card β ≤ Fintype.card n := Fintype.card_le_of_injective c hc
  rcases lt_or_ge i (Fintype.card β) with hi | hi
  · have hiN : i + (Fintype.card n - Fintype.card β) < Fintype.card n := by omega
    have hinter := T.isSymmetric_adjoint_comp_self.eigenvalues_le_eigenvalues_of_isometry'
      (T ∘ₗ W.toLinearMap).isSymmetric_adjoint_comp_self hE hG W
      (fun x ↦ by simp [LinearMap.adjoint_inner_left]) hKN ⟨i, hi⟩
    have hidx : Fin.cast (Nat.add_sub_of_le hKN)
        ((⟨i, hi⟩ : Fin (Fintype.card β)).addNat (Fintype.card n - Fintype.card β)) =
        ⟨i + (Fintype.card n - Fintype.card β), hiN⟩ := Fin.ext (by simp)
    rw [hidx, ← T.sq_singularValues_of_lt hE hiN,
      ← (T ∘ₗ W.toLinearMap).sq_singularValues_of_lt hG hi] at hinter
    exact (sq_le_sq₀ (T.singularValues_nonneg _)
      ((T ∘ₗ W.toLinearMap).singularValues_nonneg _)).mp hinter
  · rw [T.singularValues_of_finrank_le (by omega)]
    exact (T ∘ₗ W.toLinearMap).singularValues_nonneg i

variable {𝕜 m n α β : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [DecidableEq β]

/-- **Thompson's submatrix singular value interlacing, upper bound**: for injective row and column
maps `r : α → m` and `c : β → n` and every index `i : ℕ`, `σ_i(A.submatrix r c) ≤ σ_i(A)`. -/
theorem singularValues_submatrix_le (A : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (i : ℕ) :
    (toEuclideanLin (A.submatrix r c)).singularValues i ≤
      (toEuclideanLin A).singularValues i := by
  rw [toEuclideanLin_submatrix A hr hc]
  have hleft := LinearMap.singularValues_comp_le (c := 1)
    (submatrixColIsometry hr).toLinearMap.adjoint
    (toEuclideanLin A ∘ₗ (submatrixColIsometry hc).toLinearMap)
    (fun y ↦ by simpa only [one_mul] using norm_adjoint_submatrixColIsometry_le hr y) i
  rw [one_mul] at hleft
  exact hleft.trans (singularValues_comp_submatrixColIsometry_le (toEuclideanLin A) hc i)

/-- **Thompson's submatrix singular value interlacing, lower bound**: for injective row and column
maps `r : α → m` and `c : β → n` and every index `i : ℕ`,
`σ_{i + (|m| - |α|) + (|n| - |β|)}(A) ≤ σ_i(A.submatrix r c)`. -/
theorem le_singularValues_submatrix (A : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (i : ℕ) :
    (toEuclideanLin A).singularValues
        (i + (Fintype.card m - Fintype.card α) + (Fintype.card n - Fintype.card β)) ≤
      (toEuclideanLin (A.submatrix r c)).singularValues i := by
  let B := toEuclideanLin A ∘ₗ (submatrixColIsometry hc).toLinearMap
  have hcol := le_singularValues_comp_submatrixColIsometry (toEuclideanLin A) hc
    (i + (Fintype.card m - Fintype.card α))
  have hadj : ((submatrixColIsometry hr).toLinearMap.adjoint ∘ₗ B).adjoint =
      B.adjoint ∘ₗ (submatrixColIsometry hr).toLinearMap := by
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  have hrow : B.singularValues (i + (Fintype.card m - Fintype.card α)) ≤
      (toEuclideanLin (A.submatrix r c)).singularValues i := by
    rw [toEuclideanLin_submatrix A hr hc]
    change B.singularValues (i + (Fintype.card m - Fintype.card α)) ≤
      ((submatrixColIsometry hr).toLinearMap.adjoint ∘ₗ B).singularValues i
    rw [← LinearMap.singularValues_adjoint B,
      ← LinearMap.singularValues_adjoint ((submatrixColIsometry hr).toLinearMap.adjoint ∘ₗ B),
      hadj]
    exact le_singularValues_comp_submatrixColIsometry B.adjoint hr i
  exact hcol.trans hrow

/-- Real `Matrix.singularValue` upper interlacing bound for submatrices along injective maps. -/
theorem singularValue_submatrix_le (A : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (i : ℕ) :
    (A.submatrix r c).singularValue i ≤ A.singularValue i :=
  singularValues_submatrix_le A hr hc i

/-- Real `Matrix.singularValue` lower interlacing bound for submatrices along injective maps. -/
theorem le_singularValue_submatrix (A : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (i : ℕ) :
    A.singularValue
        (i + (Fintype.card m - Fintype.card α) + (Fintype.card n - Fintype.card β)) ≤
      (A.submatrix r c).singularValue i :=
  le_singularValues_submatrix A hr hc i

/-- Real `Matrix.spectralNorm` monotonicity for submatrices along injective index maps. -/
theorem spectralNorm_submatrix_le (A : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    spectralNorm (A.submatrix r c) ≤ spectralNorm A := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm]
  exact singularValue_submatrix_le A hr hc 0

end ThompsonInterlacing

/-! ### 3. Eckart–Young Truncation Residual and Frobenius Monotonicity -/

section EckartYoungSubmatrix

variable {𝕜 m n α β : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [DecidableEq β]

open scoped Matrix.Norms.L2Operator in
/-- **Spectral rank-`p` SVD residual monotonicity**: for injective maps `r : α → m` and
`c : β → n`, the Euclidean spectral error of rank-`p` SVD truncation on `A.submatrix r c` is at
most that on `A`. -/
theorem l2_opNorm_sub_truncatedSVD_submatrix_le (A : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (p : ℕ) :
    ‖A.submatrix r c - (A.submatrix r c).truncatedSVD p‖ ≤ ‖A - A.truncatedSVD p‖ := by
  rw [l2_opNorm_sub_truncatedSVD, l2_opNorm_sub_truncatedSVD]
  exact singularValues_submatrix_le A hr hc p

/-- Real `Matrix.spectralNorm` monotonicity for the rank-`p` truncated-SVD residual. -/
theorem spectralNorm_sub_truncatedSVD_submatrix_le (A : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (p : ℕ) :
    spectralNorm (A.submatrix r c - (A.submatrix r c).truncatedSVD p) ≤
      spectralNorm (A - A.truncatedSVD p) := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralNorm_eq_l2OpNorm] using l2_opNorm_sub_truncatedSVD_submatrix_le A hr hc p

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius rank-`p` SVD residual monotonicity**: for injective maps `r : α → m` and
`c : β → n`, the Frobenius error of rank-`p` SVD truncation on `A.submatrix r c` is at most that
on `A`. -/
theorem frobenius_norm_sub_truncatedSVD_submatrix_le (A : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (p : ℕ) :
    ‖A.submatrix r c - (A.submatrix r c).truncatedSVD p‖ ≤ ‖A - A.truncatedSVD p‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq, frobenius_norm_sub_truncatedSVD_sq]
  have hle : min (Fintype.card β) (Fintype.card α) ≤ min (Fintype.card n) (Fintype.card m) :=
    min_le_min (Fintype.card_le_of_injective c hc) (Fintype.card_le_of_injective r hr)
  let s := Finset.univ.filter (fun j : Fin (min (Fintype.card β) (Fintype.card α)) ↦ p ≤ (j : ℕ))
  let f : Fin (min (Fintype.card n) (Fintype.card m)) → ℝ :=
    fun j ↦ ((toEuclideanLin A).singularValues j) ^ 2
  calc ∑ j ∈ s, ((toEuclideanLin (A.submatrix r c)).singularValues j) ^ 2
      ≤ ∑ j ∈ s, f (Fin.castLEEmb hle j) :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
          ((toEuclideanLin (A.submatrix r c)).singularValues_nonneg _)
          (singularValues_submatrix_le A hr hc j) 2
    _ = ∑ j ∈ s.map (Fin.castLEEmb hle), f j := (Finset.sum_map s (Fin.castLEEmb hle) f).symm
    _ ≤ ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ p ≤ (j : ℕ)), f j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ sq_nonneg _
        rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
        simpa [s] using (Finset.mem_filter.mp hj).2

end EckartYoungSubmatrix

/-! ### 4. Hermitian Positive-Semidefinite and Positive-Definite Singular Values -/

section PosSemidefSingularValues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian positive-semidefinite matrix `A : Matrix n n 𝕜`, the ordered singular values
coincide index-by-index with the nonincreasing eigenvalues `hA.isHermitian.eigenvalues₀`. -/
theorem PosSemidef.singularValues_eq_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (i : Fin (Fintype.card n)) :
    (toEuclideanLin A).singularValues i = hA.isHermitian.eigenvalues₀ i := by
  rw [hA.isHermitian.eigenvalues₀_eq_eigenvalues]
  exact ((isPositive_toEuclideanLin_iff.mpr hA).eigenvalues_eq_singularValues
    finrank_euclideanSpace i).symm

/-- Real `Matrix.singularValue` coincidence with `eigenvalues₀` for positive-semidefinite
matrices. -/
theorem PosSemidef.singularValue_eq_eigenvalues₀ {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card n)) : A.singularValue i = hA.isHermitian.eigenvalues₀ i :=
  hA.singularValues_eq_eigenvalues₀ i

/-- For Hermitian positive-definite `A : Matrix n n 𝕜`, the `i`-th singular value of `A⁻¹` equals
`(hA.isHermitian.eigenvalues₀ i.rev)⁻¹`. -/
theorem PosDef.singularValues_inv_eq_inv_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.PosDef)
    (i : Fin (Fintype.card n)) :
    (toEuclideanLin A⁻¹).singularValues i = (hA.isHermitian.eigenvalues₀ i.rev)⁻¹ := by
  set T := toEuclideanLin A; set S := toEuclideanLin A⁻¹
  have hn : finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hSym : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set w := (hSym.eigenvectorBasis hn).reindex Fin.revPerm
  have hpos : ∀ j : Fin (Fintype.card n), 0 < hA.isHermitian.eigenvalues₀ j :=
    hA.isHermitian.posDef_iff_eigenvalues₀_pos.mp hA
  have hadjS : S.adjoint = S := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.inv.eq]
  have hwS : ∀ j : Fin (Fintype.card n),
      S (w j) = (((hA.isHermitian.eigenvalues₀ j.rev)⁻¹ : ℝ) : 𝕜) • w j := fun j ↦ by
    have heig : T (w j) = (hA.isHermitian.eigenvalues₀ j.rev : 𝕜) • w j := by
      simpa only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        IsHermitian.eigenvalues₀] using hSym.apply_eigenvectorBasis hn j.rev
    have hid : S (T (w j)) = w j := by
      apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ (w j).ofLp) = (w j).ofLp
      rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
    have hmul : (hA.isHermitian.eigenvalues₀ j.rev : 𝕜) • S (w j) = w j := by
      simpa only [heig, map_smul] using hid
    have hne : (hA.isHermitian.eigenvalues₀ j.rev : 𝕜) ≠ 0 := by exact_mod_cast (hpos j.rev).ne'
    calc S (w j) = (hA.isHermitian.eigenvalues₀ j.rev : 𝕜)⁻¹ •
            ((hA.isHermitian.eigenvalues₀ j.rev : 𝕜) • S (w j)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (((hA.isHermitian.eigenvalues₀ j.rev)⁻¹ : ℝ) : 𝕜) • w j := by
            rw [hmul, RCLike.ofReal_inv]
  have hwGram : ∀ j : Fin (Fintype.card n),
      (S.adjoint ∘ₗ S) (w j) = (((hA.isHermitian.eigenvalues₀ j.rev)⁻¹ ^ 2 : ℝ) : 𝕜) • w j :=
    fun j ↦ by
      rw [LinearMap.comp_apply, hadjS, hwS j, map_smul, hwS j, smul_smul, ← RCLike.ofReal_mul, sq]
  have hanti : Antitone (fun j : Fin (Fintype.card n) ↦
      (hA.isHermitian.eigenvalues₀ j.rev)⁻¹ ^ 2) := fun j k hjk ↦
    pow_le_pow_left₀ (inv_nonneg.mpr (hpos k.rev).le)
      (inv_anti₀ (hpos j.rev) (hA.isHermitian.eigenvalues₀_antitone (Fin.rev_anti hjk))) 2
  have hsq := S.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti hwGram i
  exact (sq_eq_sq₀ (S.singularValues_nonneg _) (inv_nonneg.mpr (hpos i.rev).le)).mp hsq

/-- Real `Matrix.singularValue` formula for the inverse of a positive-definite matrix. -/
theorem PosDef.singularValue_inv_eq_inv_eigenvalues₀ {A : Matrix n n ℝ} (hA : A.PosDef)
    (i : Fin (Fintype.card n)) : A⁻¹.singularValue i = (hA.isHermitian.eigenvalues₀ i.rev)⁻¹ :=
  hA.singularValues_inv_eq_inv_eigenvalues₀ i

/-- On a nonempty index type, the largest singular value of a positive-definite matrix `A` equals
its largest eigenvalue `hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem PosDef.singularValues_zero_eq_eigenvalues₀ [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosDef) :
    (toEuclideanLin A).singularValues 0 = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hA.posSemidef.singularValues_eq_eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- On a nonempty index type, the largest singular value of `A⁻¹` for a positive-definite matrix
`A` equals the reciprocal of the smallest eigenvalue of `A`. -/
theorem PosDef.singularValues_zero_inv_eq_inv_eigenvalues₀ [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosDef) :
    (toEuclideanLin A⁻¹).singularValues 0 =
      (hA.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ := by
  have h := hA.singularValues_inv_eq_inv_eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hrev : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := Fin.ext (by simp)
  simpa only [hrev] using h

/-- Real `Matrix.singularValue` top singular value of a positive-definite matrix. -/
theorem PosDef.singularValue_zero_eq_eigenvalues₀ [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosDef) : A.singularValue 0 = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hA.singularValues_zero_eq_eigenvalues₀

/-- Real `Matrix.singularValue` top singular value of `A⁻¹` for a positive-definite matrix `A`. -/
theorem PosDef.singularValue_zero_inv_eq_inv_eigenvalues₀ [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosDef) :
    A⁻¹.singularValue 0 =
      (hA.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ :=
  hA.singularValues_zero_inv_eq_inv_eigenvalues₀

end PosSemidefSingularValues

/-! ### 5. Sharpness and Non-Injectivity Benchmarks -/

section Benchmarks

private theorem singularValue_diagonal_fin {k : ℕ} (d : Fin k → ℝ)
    (hd : Antitone (fun i : Fin k ↦ ‖d i‖)) (i : Fin k) :
    (diagonal d).singularValue i = |d i| := by
  rw [singularValue_def, toEuclideanLin_eq_toLin_orthonormal]
  simpa only [Real.norm_eq_abs, Equiv.refl_apply] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℝ) d
      (Equiv.refl (Fin k)) hd i

private theorem singularValue_zero_fin_one_row {k : ℕ} (B : Matrix (Fin 1) (Fin k) ℝ) :
    B.singularValue 0 = ‖Bᵀ.toEuclideanLin (EuclideanSpace.single 0 1)‖ := by
  rw [← singularValue_transpose, singularValue_def]
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  rw [Bᵀ.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one h1 hu, Finsupp.single_eq_same]

/-- **Attainment of Thompson's upper and lower bounds on `diagonal ![3, 1]`**:
for `D = diagonal (![3, 1] : Fin 2 → ℝ)`, `σ_0(D) = 3` and `σ_1(D) = 1`; the top row submatrix
attains the upper bound `σ_0 = 3`, and the bottom row submatrix attains the `1`-shift lower bound
`σ_0 = 1 = σ_{0 + (2 - 1) + (2 - 2)}(D)`. -/
theorem singularValue_submatrix_diag_fin_two_eq :
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    D.singularValue 0 = 3 ∧ D.singularValue 1 = 1 ∧
      (D.submatrix (fun _ : Fin 1 ↦ 0) id).singularValue 0 = D.singularValue 0 ∧
      (D.submatrix (fun _ : Fin 1 ↦ 1) id).singularValue 0 =
        D.singularValue (0 + (Fintype.card (Fin 2) - Fintype.card (Fin 1)) +
          (Fintype.card (Fin 2) - Fintype.card (Fin 2))) := by
  intro D
  have hanti : Antitone (fun i : Fin 2 ↦ ‖(![(3 : ℝ), 1] : Fin 2 → ℝ) i‖) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hD0 : D.singularValue 0 = 3 := by
    simpa [D] using singularValue_diagonal_fin (![3, 1] : Fin 2 → ℝ) hanti 0
  have hD1 : D.singularValue 1 = 1 := by
    simpa [D] using singularValue_diagonal_fin (![3, 1] : Fin 2 → ℝ) hanti 1
  have htop : (D.submatrix (fun _ : Fin 1 ↦ 0) id).singularValue 0 = 3 := by
    rw [singularValue_zero_fin_one_row]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [D, toLpLin_apply]
  have hbot : (D.submatrix (fun _ : Fin 1 ↦ 1) id).singularValue 0 = 1 := by
    rw [singularValue_zero_fin_one_row]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [D, toLpLin_apply]
  exact ⟨hD0, hD1, htop.trans hD0.symm, by simpa [hD1] using hbot⟩

/-- **Strict two-sided Thompson separation on the `2 × 2` all-ones matrix**:
for `J = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)` and `r₀ = fun _ : Fin 1 ↦ (0 : Fin 2)`,
`0 = σ_2(J) < 1 = σ_0(J.submatrix r₀ r₀) < 2 = σ_0(J)`. -/
theorem singularValue_submatrix_ones_fin_two_strict :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let r₀ : Fin 1 → Fin 2 := fun _ ↦ 0
    J.singularValue 2 = 0 ∧ (J.submatrix r₀ r₀).singularValue 0 = 1 ∧ J.singularValue 0 = 2 ∧
      J.singularValue (0 + (Fintype.card (Fin 2) - Fintype.card (Fin 1)) +
          (Fintype.card (Fin 2) - Fintype.card (Fin 1))) <
        (J.submatrix r₀ r₀).singularValue 0 ∧
      (J.submatrix r₀ r₀).singularValue 0 < J.singularValue 0 := by
  intro J r₀
  have hJ2 : J.singularValue 2 = 0 := J.toEuclideanLin.singularValues_of_finrank_le (by simp)
  have hsub : (J.submatrix r₀ r₀).singularValue 0 = 1 := by
    rw [singularValue_zero_fin_one_row]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [J, r₀, toLpLin_apply]
  have hJ0 : J.singularValue 0 = 2 := by
    rw [singularValue_zero_eq_spectralNorm]
    refine le_antisymm ((spectralNorm_le_iff (by positivity)).mpr fun x ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [J, toLpLin_apply, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_two, one_mul,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 - x 1)]
    · set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      have hu_norm : ‖u‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
      have hJu_norm : ‖J.toEuclideanLin u‖ ^ 2 = 8 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [J, u, toLpLin_apply, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      have hbound := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm J u) 2
      rw [mul_pow, hJu_norm, hu_norm] at hbound
      exact (sq_le_sq₀ (by positivity) (spectralNorm_nonneg J)).mp (by linarith)
  refine ⟨hJ2, hsub, hJ0, ?_, by linarith⟩
  simp only [Fintype.card_fin]
  change J.singularValue 2 < (J.submatrix r₀ r₀).singularValue 0
  linarith

/-- **Necessity of column injectivity**: duplicating the single column of the `1 × 1` identity
matrix via the non-injective map `fun _ : Fin 2 ↦ 0` strictly increases the largest singular value
from `1` to `√2`. -/
theorem lt_singularValue_submatrix_duplicate_col :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    A.singularValue 0 = 1 ∧
      (A.submatrix id (fun _ : Fin 2 ↦ 0)).singularValue 0 = Real.sqrt 2 ∧
      A.singularValue 0 < (A.submatrix id (fun _ : Fin 2 ↦ 0)).singularValue 0 := by
  intro A
  have hA0 : A.singularValue 0 = 1 := by
    rw [singularValue_zero_fin_one_row]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [A, toLpLin_apply]
  have hdup : (A.submatrix id (fun _ : Fin 2 ↦ 0)).singularValue 0 = Real.sqrt 2 := by
    rw [singularValue_zero_fin_one_row]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [A, toLpLin_apply, submatrix_apply, transpose_apply, Matrix.of_apply, mulVec,
      dotProduct, Fin.sum_univ_one]
    norm_num [PiLp.single_apply]
  exact ⟨hA0, hdup, by rw [hA0, hdup]; exact Real.lt_sqrt_of_sq_lt (by norm_num)⟩

end Benchmarks

end Matrix
