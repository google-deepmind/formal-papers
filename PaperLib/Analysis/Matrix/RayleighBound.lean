module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rayleigh Quotient Sandwiches, Gram Norm Bounds, and Congruence Eigenvalue Estimates

For finite real symmetric (`Matrix.IsHermitian`) and positive-semidefinite (`Matrix.PosSemidef`)
matrices indexed by a nonempty `Fintype` `ι` of cardinality `n = Fintype.card ι`, this module
establishes two-sided Rayleigh quotient sandwiches, Euclidean norm bounds for rectangular Gram
operators `Mᵀ * M` and positive-semidefinite operators `B`, trace upper bounds on the largest
eigenvalue, diagonal and congruence lower bounds on the smallest eigenvalue, and criteria for
positive definiteness, invertibility, and full matrix rank from positivity of the smallest
eigenvalue.

All statements are formulated directly in terms of Mathlib's decreasingly sorted eigenvalue list
`Matrix.IsHermitian.eigenvalues₀ : Fin (Fintype.card ι) → ℝ`, where index `⟨0, Fintype.card_pos⟩`
selects the largest eigenvalue `λ_max` and index
`⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩` selects the smallest eigenvalue
`λ_min`.

## Main declarations

- **Rayleigh quotient sandwich**:
  `Matrix.IsHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin`,
  `Matrix.IsHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq`,
  `Matrix.IsHermitian.rayleigh_sandwich_toEuclideanLin`.
- **Euclidean norm sandwich for `Mᵀ * M` (rectangular Gram operators)**:
  `Matrix.posSemidef_transpose_mul_self`,
  `Matrix.sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin`,
  `Matrix.norm_toEuclideanLin_le_sqrt_eigenvalues₀_zero_mul_norm`,
  `Matrix.norm_toEuclideanLin_sandwich_of_posSemidef_transpose_mul_self`.
- **Euclidean norm sandwich and trace bound for PSD matrices**:
  `Matrix.PosSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin`,
  `Matrix.PosSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm`,
  `Matrix.PosSemidef.norm_toEuclideanLin_sandwich`,
  `Matrix.PosSemidef.eigenvalues₀_zero_le_trace`.
- **Diagonal and congruence eigenvalue bounds**:
  `Matrix.le_eigenvalues₀_last_diagonal`,
  `Matrix.eigenvalues₀_zero_diagonal_le`,
  `Matrix.PosSemidef.diagonal_mul_mul_diagonal`,
  `Matrix.PosSemidef.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal`,
  `Matrix.PosSemidef.eigenvalues₀_last_div_sup'_sq_le_diagonal_inv_mul_mul`.
- **Positive smallest eigenvalue, positive definiteness, invertibility, and full rank**:
  `Matrix.IsHermitian.posDef_of_eigenvalues₀_last_pos`,
  `Matrix.PosSemidef.posDef_of_eigenvalues₀_last_pos`,
  `Matrix.PosSemidef.isUnit_of_eigenvalues₀_last_pos`,
  `Matrix.PosSemidef.rank_eq_card_of_eigenvalues₀_last_pos`,
  `Matrix.rank_eq_card_of_eigenvalues₀_last_transpose_mul_self_pos`.
- **Non-vacuity and sharpness witnesses**:
  `Matrix.rayleighBound_diag_two_five_attainment`,
  `Matrix.rayleighBound_diag_indefinite_counterexample`.

## References

* Wanting Lu, Heping Wang, *Approximation and quadrature by weighted least squares polynomials
  on the sphere*, arXiv:2101.03658 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Rayleigh Quotient Sandwich for Real Symmetric Matrices -/

section RayleighSandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma eigenvalues₀_last_le_all {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hB.eigenvalues₀ k :=
  hB.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)

private lemma eigenvalues₀_le_zero_all {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ k ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hB.eigenvalues₀_antitone (Fin.zero_le k)

/-- **Lower Rayleigh quotient bound**: for a real symmetric (`IsHermitian`) matrix `B` on a nonempty
finite index type `ι` and any `x : EuclideanSpace ℝ ι`, the quadratic form `⟪x, B x⟫_ℝ` is bounded
below by `λ_min(B) * ‖x‖ ^ 2`. -/
theorem IsHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x : EuclideanSpace ℝ ι) :
    hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖x‖ ^ 2 ≤
      ⟪x, B.toEuclideanLin x⟫_ℝ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hdiag : ⟪x, B.toEuclideanLin x⟫_ℝ =
      ∑ k : Fin (Fintype.card ι), hB.eigenvalues₀ k * ‖b.repr x k‖ ^ 2 := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, IsHermitian.eigenvalues₀] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  rw [hdiag, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues₀_last_le_all hB k) (sq_nonneg _)

/-- **Upper Rayleigh quotient bound**: for a real symmetric (`IsHermitian`) matrix `B` on a nonempty
finite index type `ι` and any `x : EuclideanSpace ℝ ι`, the quadratic form `⟪x, B x⟫_ℝ` is bounded
above by `λ_max(B) * ‖x‖ ^ 2`. -/
theorem IsHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ⟪x, B.toEuclideanLin x⟫_ℝ ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖x‖ ^ 2 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hdiag : ⟪x, B.toEuclideanLin x⟫_ℝ =
      ∑ k : Fin (Fintype.card ι), hB.eigenvalues₀ k * ‖b.repr x k‖ ^ 2 := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, IsHermitian.eigenvalues₀] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  rw [hdiag, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues₀_le_zero_all hB k) (sq_nonneg _)

/-- **Two-sided Rayleigh quotient sandwich**: for a real symmetric (`IsHermitian`) matrix `B` on a
nonempty finite index type `ι` and any `x : EuclideanSpace ℝ ι`,
`λ_min(B) * ‖x‖ ^ 2 ≤ ⟪x, B x⟫_ℝ ≤ λ_max(B) * ‖x‖ ^ 2`. -/
theorem IsHermitian.rayleigh_sandwich_toEuclideanLin
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x : EuclideanSpace ℝ ι) :
    hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖x‖ ^ 2 ≤
        ⟪x, B.toEuclideanLin x⟫_ℝ ∧
      ⟪x, B.toEuclideanLin x⟫_ℝ ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖x‖ ^ 2 :=
  ⟨hB.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x,
    hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x⟩

end RayleighSandwich

/-! ### 2. Euclidean Norm Sandwich for Rectangular Gram Matrices `Mᵀ * M` -/

section GramNormSandwich

/-- For any real rectangular matrix `M : Matrix κ ι ℝ`, its Gram matrix `Mᵀ * M` is positive
semidefinite. -/
theorem posSemidef_transpose_mul_self {κ ι : Type*} [Fintype κ] [Finite ι] (M : Matrix κ ι ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma norm_toEuclideanLin_sq_eq_inner_transpose_mul_self
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (M : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖ ^ 2 = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial] using M.inner_toEuclideanLin_toEuclideanLin 1 x

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Lower Euclidean norm bound via `Mᵀ * M`**: for a real rectangular matrix `M : Matrix κ ι ℝ`
with nonempty column index type `ι` and `hMtM : (Mᵀ * M).PosSemidef`,
`√(λ_min(Mᵀ * M)) * ‖x‖ ≤ ‖M x‖`. -/
theorem sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin
    {M : Matrix κ ι ℝ} (hMtM : (Mᵀ * M).PosSemidef) (x : EuclideanSpace ℝ ι) :
    Real.sqrt (hMtM.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) * ‖x‖ ≤
      ‖M.toEuclideanLin x‖ := by
  set lam := hMtM.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam : 0 ≤ lam := hMtM.eigenvalues₀_nonneg _
  have hsq : (Real.sqrt lam * ‖x‖) ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam, norm_toEuclideanLin_sq_eq_inner_transpose_mul_self]
    exact hMtM.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- **Upper Euclidean norm bound via `Mᵀ * M`**: for a real rectangular matrix `M : Matrix κ ι ℝ`
with nonempty column index type `ι` and `hMtM : (Mᵀ * M).PosSemidef`,
`‖M x‖ ≤ √(λ_max(Mᵀ * M)) * ‖x‖`. -/
theorem norm_toEuclideanLin_le_sqrt_eigenvalues₀_zero_mul_norm
    {M : Matrix κ ι ℝ} (hMtM : (Mᵀ * M).PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖ ≤
      Real.sqrt (hMtM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) * ‖x‖ := by
  set lam := hMtM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hlam : 0 ≤ lam := hMtM.eigenvalues₀_nonneg _
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt lam * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam, norm_toEuclideanLin_sq_eq_inner_transpose_mul_self]
    exact hMtM.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq

/-- **Two-sided Euclidean norm sandwich for `Mᵀ * M`**: for a real rectangular matrix
`M : Matrix κ ι ℝ` with nonempty column index type `ι` and `hMtM : (Mᵀ * M).PosSemidef`,
`√(λ_min(Mᵀ * M)) * ‖x‖ ≤ ‖M x‖ ≤ √(λ_max(Mᵀ * M)) * ‖x‖`. -/
theorem norm_toEuclideanLin_sandwich_of_posSemidef_transpose_mul_self
    {M : Matrix κ ι ℝ} (hMtM : (Mᵀ * M).PosSemidef) (x : EuclideanSpace ℝ ι) :
    Real.sqrt (hMtM.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) * ‖x‖ ≤
        ‖M.toEuclideanLin x‖ ∧
      ‖M.toEuclideanLin x‖ ≤
        Real.sqrt (hMtM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) * ‖x‖ :=
  ⟨sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin hMtM x,
    norm_toEuclideanLin_le_sqrt_eigenvalues₀_zero_mul_norm hMtM x⟩

end GramNormSandwich

/-! ### 3. Euclidean Norm Sandwich and Trace Upper Bound for PSD Matrices -/

section PSDNormAndTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Lower Euclidean norm bound for PSD matrices**: if `B : Matrix ι ι ℝ` is positive semidefinite
on a nonempty finite index type `ι`, then `λ_min(B) * ‖x‖ ≤ ‖B x‖` for every
`x : EuclideanSpace ℝ ι`. -/
theorem PosSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (x : EuclideanSpace ℝ ι) :
    hB.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        ‖x‖ ≤ ‖B.toEuclideanLin x‖ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set lamMin := hB.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hnormB : ‖B.toEuclideanLin x‖ ^ 2 =
      ∑ k : Fin (Fintype.card ι), (hB.isHermitian.eigenvalues₀ k) ^ 2 * ‖b.repr x k‖ ^ 2 := by
    have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis B.toEuclideanLin b
      (hT.apply_eigenvectorBasis finrank_euclideanSpace) x
    simpa only [RCLike.norm_ofReal, sq_abs, IsHermitian.eigenvalues₀] using h
  have hsq : (lamMin * ‖x‖) ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [mul_pow, ← hparseval, Finset.mul_sum, hnormB]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (hB.eigenvalues₀_nonneg _) (eigenvalues₀_last_le_all hB.isHermitian k) 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- **Upper Euclidean norm bound for PSD matrices**: if `B : Matrix ι ι ℝ` is positive semidefinite
on a nonempty finite index type `ι`, then `‖B x‖ ≤ λ_max(B) * ‖x‖` for every
`x : EuclideanSpace ℝ ι`. -/
theorem PosSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖B.toEuclideanLin x‖ ≤ hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖x‖ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set lamMax := hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hnormB : ‖B.toEuclideanLin x‖ ^ 2 =
      ∑ k : Fin (Fintype.card ι), (hB.isHermitian.eigenvalues₀ k) ^ 2 * ‖b.repr x k‖ ^ 2 := by
    have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis B.toEuclideanLin b
      (hT.apply_eigenvectorBasis finrank_euclideanSpace) x
    simpa only [RCLike.norm_ofReal, sq_abs, IsHermitian.eigenvalues₀] using h
  have hsq : ‖B.toEuclideanLin x‖ ^ 2 ≤ (lamMax * ‖x‖) ^ 2 := by
    rw [mul_pow, ← hparseval, Finset.mul_sum, hnormB]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (hB.eigenvalues₀_nonneg _) (eigenvalues₀_le_zero_all hB.isHermitian k) 2
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (hB.eigenvalues₀_nonneg _) (norm_nonneg _)) hsq

/-- **Two-sided Euclidean norm sandwich for PSD matrices**: if `B : Matrix ι ι ℝ` is positive
semidefinite on a nonempty finite index type `ι`, then
`λ_min(B) * ‖x‖ ≤ ‖B x‖ ≤ λ_max(B) * ‖x‖`. -/
theorem PosSemidef.norm_toEuclideanLin_sandwich
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (x : EuclideanSpace ℝ ι) :
    hB.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
          ‖x‖ ≤ ‖B.toEuclideanLin x‖ ∧
      ‖B.toEuclideanLin x‖ ≤ hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖x‖ :=
  ⟨hB.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin x,
    hB.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x⟩

/-- **Maximum eigenvalue bounded by trace**: for any positive-semidefinite matrix `B : Matrix ι ι ℝ`
on a nonempty finite index type `ι`, `λ_max(B) ≤ B.trace`. -/
theorem PosSemidef.eigenvalues₀_zero_le_trace {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ B.trace := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have htr : B.trace = ∑ i : ι, hB.isHermitian.eigenvalues i := by
    simpa using hB.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, ← e.sum_comp]
  have hmem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)) ∈ Finset.univ := Finset.mem_univ _
  calc hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      = hB.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) :=
        (hB.isHermitian.eigenvalues_apply_equivOfCardEq _).symm
    _ ≤ ∑ k : Fin (Fintype.card ι), hB.isHermitian.eigenvalues (e k) :=
        Finset.single_le_sum (fun k _ ↦ hB.eigenvalues_nonneg (e k)) hmem

end PSDNormAndTrace

/-! ### 4. Diagonal Eigenvalue Bounds and Congruence Lower Bounds -/

section DiagonalAndCongruence

/-- Diagonal congruence `diagonal d * B * diagonal d` preserves positive semidefiniteness. -/
theorem PosSemidef.diagonal_mul_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (d : ι → ℝ) :
    (diagonal d * B * diagonal d).PosSemidef := by
  have hsym : (diagonal d)ᴴ = diagonal d := isHermitian_diagonal d
  simpa only [hsym] using hB.conjTranspose_mul_mul_same (diagonal d)

private lemma exists_unit_inner_toEuclideanLin_eq_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (k : Fin (Fintype.card ι)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨b k, b.orthonormal.1 k, ?_⟩
  have heig : B.toEuclideanLin (b k) = hB.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Diagonal matrix minimum eigenvalue lower bound**: for `d : ι → ℝ` and `c : ℝ`, if
`∀ i, c ≤ d i`, then `c ≤ λ_min(diagonal d)`. -/
theorem le_eigenvalues₀_last_diagonal {d : ι → ℝ} {c : ℝ} (hd : ∀ i, c ≤ d i) :
    c ≤ (isHermitian_diagonal d).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_toEuclideanLin_eq_eigenvalues₀
    (isHermitian_diagonal d) ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hquad : ⟪u, (diagonal d).toEuclideanLin u⟫_ℝ = ∑ i, ‖u i‖ ^ 2 * d i := by
    rw [real_inner_comm]
    exact re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d u
  have hnorm : ∑ i, ‖u i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
  calc c = ∑ i, ‖u i‖ ^ 2 * c := by rw [← Finset.sum_mul, hnorm, one_mul]
    _ ≤ ∑ i, ‖u i‖ ^ 2 * d i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
    _ = (isHermitian_diagonal d).eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        rw [← hquad, hu_eq]

/-- **Diagonal matrix maximum eigenvalue upper bound**: for `d : ι → ℝ` and `C : ℝ`, if
`∀ i, d i ≤ C`, then `λ_max(diagonal d) ≤ C`. -/
theorem eigenvalues₀_zero_diagonal_le {d : ι → ℝ} {C : ℝ} (hd : ∀ i, d i ≤ C) :
    (isHermitian_diagonal d).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ C := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_toEuclideanLin_eq_eigenvalues₀
    (isHermitian_diagonal d) ⟨0, Fintype.card_pos⟩
  have hquad : ⟪u, (diagonal d).toEuclideanLin u⟫_ℝ = ∑ i, ‖u i‖ ^ 2 * d i := by
    rw [real_inner_comm]
    exact re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d u
  have hnorm : ∑ i, ‖u i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
  calc (isHermitian_diagonal d).eigenvalues₀ ⟨0, Fintype.card_pos⟩
      = ∑ i, ‖u i‖ ^ 2 * d i := by rw [← hu_eq, hquad]
    _ ≤ ∑ i, ‖u i‖ ^ 2 * C :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
    _ = C := by rw [← Finset.sum_mul, hnorm, one_mul]

/-- **General diagonal congruence lower bound on `λ_min`**: if `B : Matrix ι ι ℝ` is positive
semidefinite on a nonempty finite index type `ι`, `d : ι → ℝ`, and `0 ≤ c` satisfies
`∀ i, c ≤ |d i|`, then `c ^ 2 * λ_min(B) ≤ λ_min(diagonal d * B * diagonal d)`. -/
theorem PosSemidef.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {d : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, c ≤ |d i|)
    (hC : (diagonal d * B * diagonal d).PosSemidef := hB.diagonal_mul_mul_diagonal d) :
    c ^ 2 * hB.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hC.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set idx : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨u, hu_norm, hu_eq⟩ :=
    exists_unit_inner_toEuclideanLin_eq_eigenvalues₀ hC.isHermitian idx
  have hD_sym : (diagonal d)ᴴ = diagonal d := isHermitian_diagonal d
  have hcongr : ⟪u, (diagonal d * B * diagonal d).toEuclideanLin u⟫_ℝ =
      ⟪(diagonal d).toEuclideanLin u, B.toEuclideanLin ((diagonal d).toEuclideanLin u)⟫_ℝ := by
    have h := (diagonal d).inner_toEuclideanLin_toEuclideanLin B u
    rwa [hD_sym, eq_comm] at h
  have hD_norm : c ^ 2 * ‖u‖ ^ 2 ≤ ‖(diagonal d).toEuclideanLin u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ((diagonal d).toEuclideanLin u) i = d i * u i := by
      simpa [toEuclideanLin, toLpLin_apply] using mulVec_diagonal d u.ofLp i
    rw [hcoord, norm_mul, mul_pow, Real.norm_eq_abs (d i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hd i) 2) (sq_nonneg _)
  have hlam_nn : 0 ≤ hB.isHermitian.eigenvalues₀ idx := hB.eigenvalues₀_nonneg idx
  calc c ^ 2 * hB.isHermitian.eigenvalues₀ idx
      = hB.isHermitian.eigenvalues₀ idx * (c ^ 2 * ‖u‖ ^ 2) := by rw [hu_norm, one_pow]; ring
    _ ≤ hB.isHermitian.eigenvalues₀ idx * ‖(diagonal d).toEuclideanLin u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hD_norm hlam_nn
    _ ≤ ⟪(diagonal d).toEuclideanLin u, B.toEuclideanLin ((diagonal d).toEuclideanLin u)⟫_ℝ :=
        hB.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _
    _ = hC.isHermitian.eigenvalues₀ idx := by rw [← hcongr, hu_eq]

/-- **Inverse-weight congruence lower bound on `λ_min`**: if `B : Matrix ι ι ℝ` is positive
semidefinite on a nonempty finite index type `ι`, `w : ι → ℝ` satisfies `∀ i, 0 < w i`, and
`D = diagonal (fun i ↦ (w i)⁻¹)`, then for `hC : (D * B * D).PosSemidef`,
`λ_min(B) / max_i (w i ^ 2) ≤ λ_min(D * B * D)`. -/
theorem PosSemidef.eigenvalues₀_last_div_sup'_sq_le_diagonal_inv_mul_mul
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hC : (diagonal (fun i ↦ (w i)⁻¹) * B * diagonal (fun i ↦ (w i)⁻¹)).PosSemidef :=
      hB.diagonal_mul_mul_diagonal (fun i ↦ (w i)⁻¹)) :
    hB.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w i) ^ 2) ≤
      hC.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set W := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w i) ^ 2)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hW_pos : 0 < W :=
    lt_of_lt_of_le (sq_pos_of_pos (hw i₀))
      (Finset.le_sup' (fun i ↦ (w i) ^ 2) (Finset.mem_univ i₀))
  set c : ℝ := (Real.sqrt W)⁻¹
  have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg W)
  have hc_le : ∀ i, c ≤ |(w i)⁻¹| := fun i ↦ by
    rw [abs_of_pos (inv_pos.mpr (hw i))]
    have hwi_le : w i ≤ Real.sqrt W := by
      rw [← Real.sqrt_sq (hw i).le]
      exact Real.sqrt_le_sqrt (Finset.le_sup' (fun j ↦ (w j) ^ 2) (Finset.mem_univ i))
    exact inv_anti₀ (hw i) hwi_le
  have hc_sq : c ^ 2 = W⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hW_pos.le]
  calc hB.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ / W
      = c ^ 2 * hB.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        rw [hc_sq, div_eq_inv_mul]
    _ ≤ hC.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
        hB.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal hc_nonneg hc_le hC

end DiagonalAndCongruence

/-! ### 5. Positive Smallest Eigenvalue: PosDef, Invertibility, and Full Rank -/

section PosDefAndFullRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- If the smallest eigenvalue `λ_min(B)` of a real symmetric (`IsHermitian`) matrix `B` is strictly
positive, then `B` is positive definite. -/
theorem IsHermitian.posDef_of_eigenvalues₀_last_pos {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hpos : 0 < hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    B.PosDef := by
  rw [hB.posDef_iff_eigenvalues_pos]
  intro i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← e.apply_symm_apply i, hB.eigenvalues_apply_equivOfCardEq]
  exact hpos.trans_le (eigenvalues₀_last_le_all hB (e.symm i))

/-- If `B : Matrix ι ι ℝ` is positive semidefinite and `0 < λ_min(B)`, then `B.PosDef`. -/
theorem PosSemidef.posDef_of_eigenvalues₀_last_pos {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hpos : 0 < hB.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    B.PosDef :=
  hB.isHermitian.posDef_of_eigenvalues₀_last_pos hpos

/-- If `B : Matrix ι ι ℝ` is positive semidefinite and `0 < λ_min(B)`, then `B` is invertible
(`IsUnit B`). -/
theorem PosSemidef.isUnit_of_eigenvalues₀_last_pos {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hpos : 0 < hB.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    IsUnit B :=
  (hB.posDef_of_eigenvalues₀_last_pos hpos).isUnit

/-- If `B : Matrix ι ι ℝ` is positive semidefinite and `0 < λ_min(B)`, then `B` has full rank
`B.rank = Fintype.card ι`. -/
theorem PosSemidef.rank_eq_card_of_eigenvalues₀_last_pos {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hpos : 0 < hB.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    B.rank = Fintype.card ι := by
  classical
  rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  have hall : ∀ k : Fin (Fintype.card ι), hB.isHermitian.eigenvalues₀ k ≠ 0 := fun k ↦
    (hpos.trans_le (eigenvalues₀_last_le_all hB.isHermitian k)).ne'
  rw [Fintype.card_of_subtype Finset.univ (fun k ↦ by simp [hall k])]
  simp

/-- If `M : Matrix κ ι ℝ` satisfies `0 < λ_min(Mᵀ * M)`, then `M` has full column rank
`M.rank = Fintype.card ι`. -/
theorem rank_eq_card_of_eigenvalues₀_last_transpose_mul_self_pos
    {κ : Type*} [Fintype κ] {M : Matrix κ ι ℝ}
    (hMtM : (Mᵀ * M).PosSemidef := posSemidef_transpose_mul_self M)
    (hpos : 0 < hMtM.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    M.rank = Fintype.card ι := by
  rw [← rank_transpose_mul_self M]
  exact hMtM.rank_eq_card_of_eigenvalues₀_last_pos hpos

end PosDefAndFullRank

/-! ### 6. Non-Vacuity Attainment and Indefinite Sharpness Witnesses -/

section Witnesses

private lemma eigenvalues₀_diagonal_fin_two_of_le {a b : ℝ} (hab : a ≤ b) :
    (isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = b ∧
      (isHermitian_diagonal ![a, b]).eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = a := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![a, b]
  have hH : D.IsHermitian := isHermitian_diagonal ![a, b]
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hDe₀ : D.toEuclideanLin e₀ = a • e₀ := by
    ext j; fin_cases j <;> simp [D, e₀, toEuclideanLin, toLpLin_apply]
  have hDe₁ : D.toEuclideanLin e₁ = b • e₁ := by
    ext j; fin_cases j <;> simp [D, e₁, toEuclideanLin, toLpLin_apply]
  have h0_le : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ b :=
    eigenvalues₀_zero_diagonal_le (fun i ↦ by fin_cases i <;> simp [hab])
  have hb_le : b ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hup := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₁
    rw [hDe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm] at hup
    linarith
  have ha_le : a ≤ hH.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    le_eigenvalues₀_last_diagonal (fun i ↦ by fin_cases i <;> simp [hab])
  have h1_le : hH.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ a := by
    have hlo := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₀
    rw [hDe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm] at hlo
    linarith
  exact ⟨le_antisymm h0_le hb_le, le_antisymm h1_le ha_le⟩

/-- **Attainment witness on `Fin 2`**: the positive-definite `2 × 2` diagonal matrix
`B = diagonal ![2, 5]` has `λ_max(B) = 5`, `λ_min(B) = 2`, `B.trace = 7`, `B.rank = 2`, and attains
both sides of the Rayleigh quotient and PSD Euclidean norm sandwiches on the standard basis vectors
`e₀` and `e₁`. -/
theorem rayleighBound_diag_two_five_attainment :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ∃ hB : B.PosSemidef,
      B.PosDef ∧ B.rank = 2 ∧ B.trace = 7 ∧
      hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 5 ∧
      hB.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ∧
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧
      ⟪e₀, B.toEuclideanLin e₀⟫_ℝ = 2 ∧ ⟪e₁, B.toEuclideanLin e₁⟫_ℝ = 5 ∧
      ‖B.toEuclideanLin e₀‖ = 2 ∧ ‖B.toEuclideanLin e₁‖ = 5 := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hB : B.PosSemidef := PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨hmax, hmin⟩ := eigenvalues₀_diagonal_fin_two_of_le (show (2 : ℝ) ≤ 5 by norm_num)
  have hmax' : hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 5 := hmax
  have hmin' : hB.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 := hmin
  have hpd : B.PosDef := hB.posDef_of_eigenvalues₀_last_pos (by rw [hmin']; norm_num)
  have hrank : B.rank = 2 := by
    simpa using hB.rank_eq_card_of_eigenvalues₀_last_pos (by rw [hmin']; norm_num)
  have htr : B.trace = 7 := by simp [B]; norm_num
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hBe₀ : B.toEuclideanLin e₀ = (2 : ℝ) • e₀ := by
    ext j; fin_cases j <;> simp [B, e₀, toEuclideanLin, toLpLin_apply]
  have hBe₁ : B.toEuclideanLin e₁ = (5 : ℝ) • e₁ := by
    ext j; fin_cases j <;> simp [B, e₁, toEuclideanLin, toLpLin_apply]
  refine ⟨hB, hpd, hrank, htr, hmax', hmin', he₀_norm, he₁_norm, ?_, ?_, ?_, ?_⟩
  · rw [hBe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  · rw [hBe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm]; norm_num
  · rw [hBe₀, norm_smul, he₀_norm]; norm_num
  · rw [hBe₁, norm_smul, he₁_norm]; norm_num

/-- **Indefinite sharpness counterexample on `Fin 2`**: the real symmetric matrix
`A = diagonal ![-3, 1]` is not positive semidefinite, has `λ_max(A) = 1` and `λ_min(A) = -3`, and
satisfies `‖A e₀‖ = 3 > 1 = λ_max(A) * ‖e₀‖`, showing that `PosSemidef` cannot be dropped from
`PosSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm`. -/
theorem rayleighBound_diag_indefinite_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-3 : ℝ), 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∃ hA : A.IsHermitian,
      ¬ A.PosSemidef ∧
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 ∧
      hA.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -3 ∧
      ‖e₀‖ = 1 ∧ ‖A.toEuclideanLin e₀‖ = 3 ∧
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖e₀‖ < ‖A.toEuclideanLin e₀‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-3 : ℝ), 1]
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hA : A.IsHermitian := isHermitian_diagonal ![(-3 : ℝ), 1]
  obtain ⟨hmax, hmin⟩ := eigenvalues₀_diagonal_fin_two_of_le (show (-3 : ℝ) ≤ 1 by norm_num)
  have hnot_psd : ¬ A.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.eigenvalues₀_nonneg
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have heq : hpsd.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -3 := hmin
    linarith
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hAe₀ : A.toEuclideanLin e₀ = (-3 : ℝ) • e₀ := by
    ext j; fin_cases j <;> simp [A, e₀, toEuclideanLin, toLpLin_apply]
  have hAe₀_norm : ‖A.toEuclideanLin e₀‖ = 3 := by
    rw [hAe₀, norm_smul, he₀_norm]; norm_num
  exact ⟨hA, hnot_psd, hmax, hmin, he₀_norm, hAe₀_norm, by rw [hmax, he₀_norm, hAe₀_norm]; norm_num⟩

end Witnesses

end Matrix
