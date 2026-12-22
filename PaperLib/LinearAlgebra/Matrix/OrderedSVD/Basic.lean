module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Ordered Singular Value Decomposition for Rectangular Matrices

This module develops an ordered singular value interface for rectangular matrices
`A : Matrix (Fin m) (Fin n) 𝕜` over an arbitrary `RCLike` scalar field `𝕜` (such as `ℝ` or `ℂ`),
bridging `Mathlib.Analysis.InnerProductSpace.SingularValues` and `TauCeti` singular-value and
unitarily invariant norm APIs into concrete `Fin (min m n)`-indexed matrix statements.

## Main definitions

* `Matrix.OrderedSVD.singVal`: the ordered singular values `σ_0 ≥ σ_1 ≥ ⋯ ≥ σ_{min m n - 1} ≥ 0`
  of `A : Matrix (Fin m) (Fin n) 𝕜`.
* `Matrix.OrderedSVD.rectDiag`: the `m × n` rectangular diagonal matrix with diagonal entries
  indexed by `Fin (min m n)`.
* `Matrix.OrderedSVD.spectralOpNorm`: the spectral (largest singular value / `ℓ²` operator) norm.
* `Matrix.OrderedSVD.nuclearNorm`: the nuclear (trace / Schatten `1`) norm.
* `Matrix.OrderedSVD.schattenNorm`: the Schatten `p`-norm `(∑ k, σ_k(A) ^ p) ^ (1 / p)`.

## Main results

* `Matrix.OrderedSVD.exists_svd_factorization` and
  `Matrix.OrderedSVD.singVal_eq_of_svd_factorization`: full rectangular singular value
  decomposition `A = U * rectDiag m n σ * Vᴴ` with unitary `U, V` and uniqueness of the ordered
  nonnegative diagonal.
* `Matrix.OrderedSVD.singVal_eq_sSup_sInf` and `Matrix.OrderedSVD.singVal_eq_sInf_sSup`:
  Courant–Fischer max-min and min-max variational characterizations of `singVal A k`.
* `Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm`,
  `Matrix.OrderedSVD.nuclearNorm_eq_tauCeti_nuclear`,
  `Matrix.OrderedSVD.schattenNorm_eq_tauCeti_schatten`,
  `Matrix.OrderedSVD.sum_sq_singVal_eq_re_trace_conjTranspose_mul`, and
  `Matrix.OrderedSVD.schattenNorm_two_eq_frobenius_norm`: norm bridges and trace/Frobenius
  identities.

## Source correspondence

* `def:la-matrix-ordered-svd-singval`: `Matrix.OrderedSVD.singVal`,
  `Matrix.OrderedSVD.singVal_def`
* `prop:la-matrix-ordered-svd-basic`: `Matrix.OrderedSVD.singVal_nonneg`,
  `Matrix.OrderedSVD.singVal_antitone`, `Matrix.OrderedSVD.singVal_zero`,
  `Matrix.OrderedSVD.singVal_eq_zero_iff_all`, `Matrix.OrderedSVD.singVal_smul`,
  `Matrix.OrderedSVD.singVal_neg`, `Matrix.OrderedSVD.singVal_conjTranspose`,
  `Matrix.OrderedSVD.singVal_transpose`, `Matrix.OrderedSVD.singVal_unitary_mul`,
  `Matrix.OrderedSVD.singVal_mul_unitary`,
  `Matrix.OrderedSVD.singVal_unitary_mul_mul_unitary`
* `prop:la-matrix-ordered-svd-rank`: `Matrix.OrderedSVD.singVal_pos_iff_lt_rank`,
  `Matrix.OrderedSVD.singVal_eq_zero_iff_rank_le`,
  `Matrix.OrderedSVD.rank_eq_card_pos_singVal`
* `def:la-matrix-ordered-svd-rectdiag`: `Matrix.OrderedSVD.rectDiag`,
  `Matrix.OrderedSVD.rectDiag_def`, `Matrix.OrderedSVD.rectDiag_apply`,
  `Matrix.OrderedSVD.rectDiag_apply_of_eq`, `Matrix.OrderedSVD.rectDiag_apply_of_ne`,
  `Matrix.OrderedSVD.rectDiag_conjTranspose`, `Matrix.OrderedSVD.rectDiag_transpose`
* `thm:la-matrix-ordered-svd-factorization`: `Matrix.OrderedSVD.singVal_rectDiag`,
  `Matrix.OrderedSVD.exists_svd_factorization`,
  `Matrix.OrderedSVD.singVal_eq_of_svd_factorization`
* `thm:la-matrix-ordered-svd-courant-fischer-maxmin`:
  `Matrix.OrderedSVD.exists_submodule_forall_unit_singVal_le`,
  `Matrix.OrderedSVD.exists_unit_vector_norm_apply_le_singVal`,
  `Matrix.OrderedSVD.singVal_eq_sSup_sInf`
* `thm:la-matrix-ordered-svd-courant-fischer-minmax`:
  `Matrix.OrderedSVD.exists_submodule_forall_unit_norm_apply_le_singVal`,
  `Matrix.OrderedSVD.exists_unit_vector_singVal_le_norm_apply`,
  `Matrix.OrderedSVD.singVal_eq_sInf_sSup`
* `def:la-matrix-ordered-svd-spectral`: `Matrix.OrderedSVD.spectralOpNorm`,
  `Matrix.OrderedSVD.spectralOpNorm_def`
* `prop:la-matrix-ordered-svd-spectral`: `Matrix.OrderedSVD.spectralOpNorm_nonneg`,
  `Matrix.OrderedSVD.spectralOpNorm_zero`, `Matrix.OrderedSVD.spectralOpNorm_eq_zero_iff`,
  `Matrix.OrderedSVD.spectralOpNorm_neg`, `Matrix.OrderedSVD.spectralOpNorm_smul`,
  `Matrix.OrderedSVD.spectralOpNorm_conjTranspose`,
  `Matrix.OrderedSVD.spectralOpNorm_transpose`,
  `Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul`,
  `Matrix.OrderedSVD.singVal_le_spectralOpNorm`,
  `Matrix.OrderedSVD.spectralOpNorm_eq_singVal_zero`,
  `Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin`,
  `Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm`, `Matrix.OrderedSVD.spectralOpNorm_add_le`,
  `Matrix.OrderedSVD.spectralOpNorm_mul_le`,
  `Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary`
* `def:la-matrix-ordered-svd-nuclear`: `Matrix.OrderedSVD.nuclearNorm`,
  `Matrix.OrderedSVD.nuclearNorm_def`
* `prop:la-matrix-ordered-svd-nuclear`: `Matrix.OrderedSVD.nuclearNorm_nonneg`,
  `Matrix.OrderedSVD.nuclearNorm_zero`, `Matrix.OrderedSVD.nuclearNorm_eq_zero_iff`,
  `Matrix.OrderedSVD.nuclearNorm_smul`, `Matrix.OrderedSVD.nuclearNorm_neg`,
  `Matrix.OrderedSVD.nuclearNorm_eq_tauCeti_nuclear`,
  `Matrix.OrderedSVD.nuclearNorm_add_le`, `Matrix.OrderedSVD.nuclearNorm_conjTranspose`,
  `Matrix.OrderedSVD.nuclearNorm_transpose`,
  `Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary`,
  `Matrix.OrderedSVD.spectralOpNorm_le_nuclearNorm`
* `def:la-matrix-ordered-svd-schatten`: `Matrix.OrderedSVD.schattenNorm`,
  `Matrix.OrderedSVD.schattenNorm_def`
* `thm:la-matrix-ordered-svd-schatten`: `Matrix.OrderedSVD.schattenNorm_nonneg`,
  `Matrix.OrderedSVD.schattenNorm_zero`, `Matrix.OrderedSVD.schattenNorm_eq_zero_iff`,
  `Matrix.OrderedSVD.schattenNorm_one`, `Matrix.OrderedSVD.schattenNorm_two_sq`,
  `Matrix.OrderedSVD.sum_sq_singVal_eq_re_trace_conjTranspose_mul`,
  `Matrix.OrderedSVD.sum_sq_singVal_eq_frobenius_norm_sq`,
  `Matrix.OrderedSVD.schattenNorm_two_eq_frobenius_norm`,
  `Matrix.OrderedSVD.schattenNorm_eq_tauCeti_schatten`,
  `Matrix.OrderedSVD.schattenNorm_add_le`, `Matrix.OrderedSVD.schattenNorm_smul`,
  `Matrix.OrderedSVD.schattenNorm_conjTranspose`,
  `Matrix.OrderedSVD.schattenNorm_transpose`,
  `Matrix.OrderedSVD.schattenNorm_unitary_mul_mul_unitary`
* `ex:la-matrix-ordered-svd-witnesses`: private concrete real and complex non-vacuity witnesses

All results are proved unconditionally under standard Lean axioms.

## References

* Konrad Kułakowski, Ryszard Smarzewski, *Efficient tensor bases for pairwise comparisons*,
  arXiv:2608.25923 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix.OrderedSVD

open scoped ComplexOrder ENNReal Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n l : ℕ}

/-! ### Section 1: Ordered singular values -/

/-- The `k`-th ordered singular value of a rectangular `m × n` matrix `A` over `𝕜`, indexed by
`Fin (min m n)` in nonincreasing order. -/
noncomputable def singVal (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues k

/-- Unfolding identity for `singVal`. -/
theorem singVal_def (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal A k = (Matrix.toEuclideanLin A).singularValues k := by rfl

private theorem singularValues_toEuclideanLin_eq_zero_of_min_le
    (A : Matrix (Fin m) (Fin n) 𝕜) {i : ℕ} (hi : min m n ≤ i) :
    (Matrix.toEuclideanLin A).singularValues i = 0 := by
  rcases min_le_iff.mp hi with h | h
  · exact LinearMap.singularValues_of_finrank_le_right (Matrix.toEuclideanLin A) (by simpa using h)
  · exact LinearMap.singularValues_of_finrank_le (Matrix.toEuclideanLin A) (by simpa using h)

private theorem singularValues_toEuclideanLin_eq_iff (A B : Matrix (Fin m) (Fin n) 𝕜) :
    (Matrix.toEuclideanLin A).singularValues = (Matrix.toEuclideanLin B).singularValues ↔
      singVal A = singVal B := by
  refine ⟨fun h ↦ by ext k; simp only [singVal_def, h], fun h ↦ ?_⟩
  ext i
  by_cases hi : i < min m n
  · exact congrFun h ⟨i, hi⟩
  · rw [singularValues_toEuclideanLin_eq_zero_of_min_le A (Nat.le_of_not_lt hi),
      singularValues_toEuclideanLin_eq_zero_of_min_le B (Nat.le_of_not_lt hi)]

/-- Every singular value is nonnegative. -/
theorem singVal_nonneg (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) : 0 ≤ singVal A k :=
  LinearMap.singularValues_nonneg (Matrix.toEuclideanLin A) k

/-- The ordered singular values are nonincreasing. -/
theorem singVal_antitone (A : Matrix (Fin m) (Fin n) 𝕜) : Antitone (singVal A) :=
  fun _ _ h ↦ LinearMap.singularValues_antitone (Matrix.toEuclideanLin A) h

/-- All singular values of the zero matrix vanish. -/
@[simp]
theorem singVal_zero (k : Fin (min m n)) : singVal (0 : Matrix (Fin m) (Fin n) 𝕜) k = 0 := by
  simp [singVal_def]

/-- A matrix is zero if and only if all of its ordered singular values vanish. -/
theorem singVal_eq_zero_iff_all (A : Matrix (Fin m) (Fin n) 𝕜) :
    (∀ k, singVal A k = 0) ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl k; exact singVal_zero k⟩
  have h0 : (Matrix.toEuclideanLin A).singularValues = 0 := by
    ext i
    by_cases hi : i < min m n
    · exact h ⟨i, hi⟩
    · exact singularValues_toEuclideanLin_eq_zero_of_min_le A (Nat.le_of_not_lt hi)
  exact (Matrix.toEuclideanLin.map_eq_zero_iff).mp
    ((LinearMap.singularValues_eq_zero_iff (Matrix.toEuclideanLin A)).mp h0)

/-- Scaling a matrix scales its singular values by the norm of the scalar. -/
theorem singVal_smul (c : 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal (c • A) k = ‖c‖ * singVal A k := by
  simp only [singVal_def, map_smul, LinearMap.singularValues_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]

/-- Negating a matrix preserves its singular values. -/
@[simp]
theorem singVal_neg (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal (-A) k = singVal A k := by simpa using singVal_smul (-1 : 𝕜) A k

/-- Conjugate transposition preserves ordered singular values. -/
theorem singVal_conjTranspose (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min n m)) :
    singVal Aᴴ k = singVal A (Fin.cast (Nat.min_comm n m) k) := by
  simp only [singVal_def, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint, Fin.val_cast]

/-- Left multiplication by a unitary matrix preserves ordered singular values. -/
theorem singVal_unitary_mul (A : Matrix (Fin m) (Fin n) 𝕜) (U : Matrix.unitaryGroup (Fin m) 𝕜)
    (k : Fin (min m n)) :
    singVal ((U : Matrix (Fin m) (Fin m) 𝕜) * A) k = singVal A k := by
  simp only [singVal_def, Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves ordered singular values. -/
theorem singVal_mul_unitary (A : Matrix (Fin m) (Fin n) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜)
    (k : Fin (min m n)) :
    singVal (A * (V : Matrix (Fin n) (Fin n) 𝕜)) k = singVal A k := by
  simp only [singVal_def, Matrix.singularValues_toEuclideanLin_mul_unitary]

/-- Two-sided multiplication by unitary matrices preserves the ordered singular value vector. -/
theorem singVal_unitary_mul_mul_unitary (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜) :
    singVal ((U : Matrix (Fin m) (Fin m) 𝕜) * A * (V : Matrix (Fin n) (Fin n) 𝕜)) = singVal A := by
  ext k; rw [singVal_mul_unitary, singVal_unitary_mul]

/-- The `k`-th singular value is strictly positive if and only if `k < A.rank`. -/
theorem singVal_pos_iff_lt_rank (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    0 < singVal A k ↔ (k : ℕ) < A.rank := by
  rw [singVal_def, Matrix.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.singularValues_pos_iff_lt_finrank_range]

/-- The `k`-th singular value vanishes if and only if `A.rank ≤ k`. -/
theorem singVal_eq_zero_iff_rank_le (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal A k = 0 ↔ A.rank ≤ (k : ℕ) := by
  rw [singVal_def, Matrix.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.singularValues_eq_zero_iff_le_finrank_range]

private theorem rank_le_min (A : Matrix (Fin m) (Fin n) 𝕜) : A.rank ≤ min m n := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, le_min_iff]
  exact ⟨by simpa using Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin A)),
    by simpa using LinearMap.finrank_range_le (Matrix.toEuclideanLin A)⟩

/-- The rank of `A` equals the number of strictly positive ordered singular values. -/
theorem rank_eq_card_pos_singVal (A : Matrix (Fin m) (Fin n) 𝕜) :
    A.rank = (Finset.univ.filter fun k : Fin (min m n) ↦ 0 < singVal A k).card := by
  have hle : A.rank ≤ min m n := rank_le_min A
  rw [← Finset.card_range A.rank]
  symm
  refine Finset.card_bij (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_range.mpr
      ((singVal_pos_iff_lt_rank A k).mp (Finset.mem_filter.mp hk).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hle⟩,
      by simp [singVal_pos_iff_lt_rank, Finset.mem_range.mp hi], rfl⟩)

/-! ### Section 2: Rectangular diagonal matrices and full SVD factorization -/

/-- The `m × n` rectangular diagonal matrix with diagonal entries `d : Fin (min m n) → 𝕜`. -/
def rectDiag (m n : ℕ) (d : Fin (min m n) → 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0

/-- Unfolding identity for `rectDiag`. -/
theorem rectDiag_def (m n : ℕ) (d : Fin (min m n) → 𝕜) :
    rectDiag m n d = Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := by rfl

/-- Entry evaluation for `rectDiag`. -/
@[simp, grind =]
theorem rectDiag_apply (m n : ℕ) (d : Fin (min m n) → 𝕜) (i : Fin m) (j : Fin n) :
    rectDiag m n d i j =
      if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := by rfl

/-- Diagonal entry evaluation for `rectDiag` when `(i : ℕ) = (j : ℕ)`. -/
theorem rectDiag_apply_of_eq (m n : ℕ) (d : Fin (min m n) → 𝕜) {i : Fin m} {j : Fin n}
    (h : (i : ℕ) = (j : ℕ)) :
    rectDiag m n d i j = d ⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ := by simp [rectDiag_apply, h]

/-- Off-diagonal entry evaluation for `rectDiag` when `(i : ℕ) ≠ (j : ℕ)`. -/
theorem rectDiag_apply_of_ne (m n : ℕ) (d : Fin (min m n) → 𝕜) {i : Fin m} {j : Fin n}
    (h : (i : ℕ) ≠ (j : ℕ)) :
    rectDiag m n d i j = 0 := by simp [rectDiag_apply, h]

/-- Conjugate transpose of a rectangular diagonal matrix. -/
theorem rectDiag_conjTranspose (m n : ℕ) (d : Fin (min m n) → 𝕜) :
    (rectDiag m n d)ᴴ = rectDiag n m fun k ↦ star (d (Fin.cast (Nat.min_comm n m) k)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rectDiag_apply]
  split_ifs with h1 h2 h2
  · congr 2; exact Fin.ext h1
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Transpose of a rectangular diagonal matrix. -/
theorem rectDiag_transpose (m n : ℕ) (d : Fin (min m n) → 𝕜) :
    (rectDiag m n d)ᵀ = rectDiag n m fun k ↦ d (Fin.cast (Nat.min_comm n m) k) := by
  ext i j
  simp only [Matrix.transpose_apply, rectDiag_apply]
  split_ifs with h1 h2 h2
  · congr 1; exact Fin.ext h1
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private theorem conjTranspose_rectDiag_mul_rectDiag (m n : ℕ) (d : Fin (min m n) → ℝ) :
    (rectDiag m n fun i ↦ (d i : 𝕜))ᴴ * (rectDiag m n fun i ↦ (d i : 𝕜)) =
      Matrix.diagonal fun j : Fin n ↦
        if h : (j : ℕ) < min m n then ((d ⟨j, h⟩ ^ 2 : ℝ) : 𝕜) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rectDiag_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi : (i : ℕ) < min m n
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, lt_of_lt_of_le hi (Nat.min_le_left m n)⟩]
      · simp [sq]
      · intro k _ hki
        have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hi (Nat.lt_min.mpr ⟨h ▸ k.isLt, i.isLt⟩)
      simp [hne]
  · simp only [hij, ↓reduceIte]
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) = (i : ℕ)
    · simp only [hki, hij', ↓reduceDIte, mul_zero]
    · simp only [hki, ↓reduceDIte, star_zero, zero_mul]

/-- The ordered singular values of a nonnegative nonincreasing real rectangular diagonal matrix
recover its diagonal entries. -/
theorem singVal_rectDiag (m n : ℕ) (d : Fin (min m n) → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hanti : Antitone d) (k : Fin (min m n)) :
    singVal (rectDiag m n fun i ↦ (d i : 𝕜)) k = d k := by
  let D : Matrix (Fin m) (Fin n) 𝕜 := rectDiag m n fun i ↦ (d i : 𝕜)
  let μ : Fin n → ℝ := fun j ↦ if h : (j : ℕ) < min m n then d ⟨j, h⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := by
    intro a b hab
    simp only [μ]
    by_cases ha : (a : ℕ) < min m n
    · by_cases hb : (b : ℕ) < min m n
      · simp only [ha, hb, ↓reduceDIte]
        have hdb : 0 ≤ d ⟨b, hb⟩ := hd ⟨b, hb⟩
        have hba : d ⟨b, hb⟩ ≤ d ⟨a, ha⟩ := hanti hab
        nlinarith
      · simp only [ha, hb, ↓reduceDIte]
        exact sq_nonneg _
    · have hb : ¬ (b : ℕ) < min m n := fun h ↦ ha (lt_of_le_of_lt hab h)
      simp only [ha, hb, ↓reduceDIte, le_refl]
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  have he : ∀ j : Fin n,
      (LinearMap.adjoint (Matrix.toEuclideanLin D) ∘ₗ Matrix.toEuclideanLin D) (e j) =
        (μ j : 𝕜) • e j := by
    intro j
    have hcomp :
        LinearMap.adjoint (Matrix.toEuclideanLin D) ∘ₗ Matrix.toEuclideanLin D =
          Matrix.toEuclideanLin (Dᴴ * D) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext x i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, conjTranspose_rectDiag_mul_rectDiag]
    have hdiag :
        (Matrix.diagonal fun j : Fin n ↦
          if h : (j : ℕ) < min m n then ((d ⟨j, h⟩ ^ 2 : ℝ) : 𝕜) else 0) =
          Matrix.diagonal (fun j : Fin n ↦ (μ j : 𝕜)) := by
      congr 1
      ext j
      simp only [μ]
      split_ifs <;> simp
    rw [hdiag, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e (fun j ↦ (μ j : 𝕜)) j
  let k' : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩
  have hsq :=
    LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (Matrix.toEuclideanLin D) e hμ_anti he k'
  have hμk : μ k' = d k ^ 2 := by
    simp only [μ, k', k.isLt, ↓reduceDIte]
  have hval : singVal D k ^ 2 = d k ^ 2 := by
    simpa [singVal_def, k', hμk] using hsq
  have hnn1 : 0 ≤ singVal D k := singVal_nonneg D k
  have hnn2 : 0 ≤ d k := hd k
  nlinarith

/-- Full rectangular singular value decomposition: every `m × n` matrix `A` factors as
`A = U * rectDiag m n (fun k ↦ (singVal A k : 𝕜)) * Vᴴ` with unitary matrices `U` and `V`. -/
theorem exists_svd_factorization (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜),
      A = (U : Matrix (Fin m) (Fin m) 𝕜) *
        rectDiag m n (fun k ↦ (singVal A k : 𝕜)) * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  let D : Matrix (Fin m) (Fin n) 𝕜 := rectDiag m n fun k ↦ (singVal A k : 𝕜)
  have hsing : singVal D = singVal A := by
    ext k
    exact singVal_rectDiag m n (singVal A) (singVal_nonneg A) (singVal_antitone A) k
  have hlin : (Matrix.toEuclideanLin D).singularValues = (Matrix.toEuclideanLin A).singularValues :=
    (singularValues_toEuclideanLin_eq_iff D A).mpr hsing
  obtain ⟨U, W, hUW⟩ :=
    (Matrix.exists_unitary_mul_mul_unitary_iff_singularValues_eq D A).mpr hlin
  refine ⟨U, star W, ?_⟩
  have hW : ((star W : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      (W : Matrix (Fin n) (Fin n) 𝕜) := by
    change ((W : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᴴ = _
    exact Matrix.conjTranspose_conjTranspose _
  rw [hW]
  exact hUW

/-- Uniqueness of ordered singular values in any unitary singular value factorization. -/
theorem singVal_eq_of_svd_factorization (A : Matrix (Fin m) (Fin n) 𝕜)
    (d : Fin (min m n) → ℝ) (hd : ∀ k, 0 ≤ d k) (hanti : Antitone d)
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜)
    (h : A = (U : Matrix (Fin m) (Fin m) 𝕜) * rectDiag m n (fun k ↦ (d k : 𝕜)) *
      (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ) :
    singVal A = d := by
  have hstar : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ = ((star V : Matrix.unitaryGroup (Fin n) 𝕜) :
      Matrix (Fin n) (Fin n) 𝕜) := rfl
  rw [h, hstar, singVal_unitary_mul_mul_unitary]
  ext k
  exact singVal_rectDiag m n d hd hanti k

private theorem map_star_mem_unitaryGroup {p : ℕ} (U : Matrix.unitaryGroup (Fin p) 𝕜) :
    (U : Matrix (Fin p) (Fin p) 𝕜).map star ∈ Matrix.unitaryGroup (Fin p) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  have hconj : ((U : Matrix (Fin p) (Fin p) 𝕜).map star)ᴴ =
      (U : Matrix (Fin p) (Fin p) 𝕜)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmul : (U : Matrix (Fin p) (Fin p) 𝕜).map star * (U : Matrix (Fin p) (Fin p) 𝕜)ᵀ =
      ((U : Matrix (Fin p) (Fin p) 𝕜) * (U : Matrix (Fin p) (Fin p) 𝕜)ᴴ).map star := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, mul_comm]
  rw [hconj, hmul, hU]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Transposition preserves ordered singular values over both `ℝ` and `ℂ`. -/
theorem singVal_transpose (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min n m)) :
    singVal Aᵀ k = singVal A (Fin.cast (Nat.min_comm n m) k) := by
  obtain ⟨U, V, hUV⟩ := exists_svd_factorization A
  let V' : Matrix.unitaryGroup (Fin n) 𝕜 :=
    ⟨(V : Matrix (Fin n) (Fin n) 𝕜).map star, map_star_mem_unitaryGroup V⟩
  let U' : Matrix.unitaryGroup (Fin m) 𝕜 :=
    ⟨(U : Matrix (Fin m) (Fin m) 𝕜).map star, map_star_mem_unitaryGroup U⟩
  have hV' : ((V : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᵀ = (V' : Matrix (Fin n) (Fin n) 𝕜) := by
    ext i j
    simp [V', Matrix.conjTranspose_apply]
  have hU' : (U : Matrix (Fin m) (Fin m) 𝕜)ᵀ = (U' : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
    ext i j
    simp [U', Matrix.conjTranspose_apply]
  have hT : Aᵀ = (V' : Matrix (Fin n) (Fin n) 𝕜) *
      rectDiag n m (fun j ↦ (singVal A (Fin.cast (Nat.min_comm n m) j) : 𝕜)) *
      (U' : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
    conv_lhs => rw [hUV]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hV', hU', rectDiag_transpose, Matrix.mul_assoc]
  have hanti : Antitone fun j : Fin (min n m) ↦ singVal A (Fin.cast (Nat.min_comm n m) j) :=
    fun _ _ h ↦ singVal_antitone A h
  exact congrFun
    (singVal_eq_of_svd_factorization Aᵀ
      (fun j ↦ singVal A (Fin.cast (Nat.min_comm n m) j))
      (fun j ↦ singVal_nonneg A _) hanti V' U' hT) k

/-! ### Section 3: Courant–Fischer variational characterizations -/

private theorem re_inner_adjoint_comp_self (A : Matrix (Fin m) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re (inner 𝕜
      ((LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A) x) x) =
      ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]

/-- Max-min lower bound witness: there exists a `(k + 1)`-dimensional subspace on whose unit sphere
`‖A x‖ ≥ singVal A k`. -/
theorem exists_submodule_forall_unit_singVal_le (A : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      Module.finrank 𝕜 W = (k : ℕ) + 1 ∧
        ∀ x ∈ W, ‖x‖ = 1 → singVal A k ≤ ‖Matrix.toEuclideanLin A x‖ := by
  let T := Matrix.toEuclideanLin A
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by simp
  let k' : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩
  obtain ⟨W, hW_rank, hW⟩ :=
    T.isSymmetric_adjoint_comp_self.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k'
  refine ⟨W, hW_rank, fun x hx hnorm ↦ ?_⟩
  have hsq : singVal A k ^ 2 ≤ ‖T x‖ ^ 2 := by
    have h1 := hW x hx hnorm
    rw [re_inner_adjoint_comp_self] at h1
    have h2 : singVal A k ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues hn k' := by
      simpa [singVal_def, k'] using LinearMap.sq_singularValues_fin T hn k'
    linarith
  have hnn : 0 ≤ singVal A k := singVal_nonneg A k
  nlinarith [norm_nonneg (T x)]

/-- Max-min upper bound witness: every `(k + 1)`-dimensional subspace contains a unit vector `x`
with `‖A x‖ ≤ singVal A k`. -/
theorem exists_unit_vector_norm_apply_le_singVal (A : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hW : Module.finrank 𝕜 W = (k : ℕ) + 1) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin A x‖ ≤ singVal A k := by
  let T := Matrix.toEuclideanLin A
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by simp
  let k' : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩
  obtain ⟨x, hxW, hnorm, hxle⟩ :=
    T.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue hn k' W hW
  refine ⟨x, hxW, hnorm, ?_⟩
  rw [re_inner_adjoint_comp_self] at hxle
  have h2 : singVal A k ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues hn k' := by
    simpa [singVal_def, k'] using LinearMap.sq_singularValues_fin T hn k'
  have hnn : 0 ≤ singVal A k := singVal_nonneg A k
  nlinarith [norm_nonneg (T x)]

/-- Courant–Fischer max-min characterization of ordered singular values. -/
theorem singVal_eq_sSup_sInf (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal A k =
      sSup { sInf { ‖Matrix.toEuclideanLin A x‖ |
        (x : EuclideanSpace 𝕜 (Fin n)) (_ : x ∈ W) (_ : ‖x‖ = 1) } |
        (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) (_ : Module.finrank 𝕜 W = (k : ℕ) + 1) } := by
  let S : Set ℝ :=
    { sInf { ‖Matrix.toEuclideanLin A x‖ |
      (x : EuclideanSpace 𝕜 (Fin n)) (_ : x ∈ W) (_ : ‖x‖ = 1) } |
      (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) (_ : Module.finrank 𝕜 W = (k : ℕ) + 1) }
  have hgreat : IsGreatest S (singVal A k) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨W₀, hW₀_rank, hW₀_le⟩ := exists_submodule_forall_unit_singVal_le A k
      obtain ⟨x₀, hx₀W, hx₀norm, hx₀_le⟩ :=
        exists_unit_vector_norm_apply_le_singVal A k W₀ hW₀_rank
      refine ⟨W₀, hW₀_rank, ?_⟩
      let S₀ : Set ℝ :=
        { ‖Matrix.toEuclideanLin A x‖ |
          (x : EuclideanSpace 𝕜 (Fin n)) (_ : x ∈ W₀) (_ : ‖x‖ = 1) }
      have hne : S₀.Nonempty := ⟨‖Matrix.toEuclideanLin A x₀‖, x₀, hx₀W, hx₀norm, rfl⟩
      have hbdd : BddBelow S₀ := ⟨0, by rintro _ ⟨x, -, -, rfl⟩; exact norm_nonneg _⟩
      apply le_antisymm
      · exact le_trans (csInf_le hbdd ⟨x₀, hx₀W, hx₀norm, rfl⟩) hx₀_le
      · exact le_csInf hne (by rintro _ ⟨x, hxW, hxn, rfl⟩; exact hW₀_le x hxW hxn)
    · rintro _ ⟨W, hW_rank, rfl⟩
      obtain ⟨x, hxW, hxn, hxle⟩ := exists_unit_vector_norm_apply_le_singVal A k W hW_rank
      have hbdd : BddBelow { ‖Matrix.toEuclideanLin A y‖ |
          (y : EuclideanSpace 𝕜 (Fin n)) (_ : y ∈ W) (_ : ‖y‖ = 1) } :=
        ⟨0, by rintro _ ⟨y, -, -, rfl⟩; exact norm_nonneg _⟩
      exact le_trans (csInf_le hbdd ⟨x, hxW, hxn, rfl⟩) hxle
  exact hgreat.csSup_eq.symm

private theorem card_fin_filter_ge {p : ℕ} (k : ℕ) :
    (Finset.univ.filter fun i : Fin p ↦ k ≤ (i : ℕ)).card = p - k := by
  rw [← Nat.card_Ico k p]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, by simp [(Finset.mem_Ico.mp hj).1], rfl⟩)

private theorem card_fin_filter_le {p : ℕ} (k : ℕ) (hk : k < p) :
    (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) ≤ k).card = k + 1 := by
  rw [← Finset.card_range (k + 1)]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk⟩,
      by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)], rfl⟩)

/-- Min-max upper bound witness: there exists a subspace of dimension `n - k` on whose unit sphere
`‖A x‖ ≤ singVal A k`. -/
theorem exists_submodule_forall_unit_norm_apply_le_singVal (A : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      Module.finrank 𝕜 W = n - (k : ℕ) ∧
        ∀ x ∈ W, ‖x‖ = 1 → ‖Matrix.toEuclideanLin A x‖ ≤ singVal A k := by
  let T := Matrix.toEuclideanLin A
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by simp
  let s : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) :=
    Finset.univ.filter fun i ↦ (k : ℕ) ≤ (i : ℕ)
  refine ⟨T.rightSingularBasis.spanIndices (s : Set _), ?_, ?_⟩
  · rw [OrthonormalBasis.finrank_spanIndices, card_fin_filter_ge (k : ℕ), hn]
  · intro x hx hnorm
    have hx' : x ∈ T.rightSingularBasis.spanIndices {i | (k : ℕ) ≤ (i : ℕ)} := by
      simpa [s] using hx
    simpa [singVal_def, hnorm] using
      LinearMap.norm_apply_le_singularValues_mul_norm (A := T) (n := (k : ℕ)) hx'

/-- Min-max lower bound witness: every subspace of dimension `n - k` contains a unit vector `x`
with `singVal A k ≤ ‖A x‖`. -/
theorem exists_unit_vector_singVal_le_norm_apply (A : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hW : Module.finrank 𝕜 W = n - (k : ℕ)) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ singVal A k ≤ ‖Matrix.toEuclideanLin A x‖ := by
  let T := Matrix.toEuclideanLin A
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by simp
  have hkn : (k : ℕ) < n := lt_of_lt_of_le k.isLt (Nat.min_le_right m n)
  let s : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) :=
    Finset.univ.filter fun i ↦ (i : ℕ) ≤ (k : ℕ)
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := T.rightSingularBasis.spanIndices (s : Set _)
  have hV_rank : Module.finrank 𝕜 V = (k : ℕ) + 1 := by
    rw [OrthonormalBasis.finrank_spanIndices, card_fin_filter_le (k : ℕ) (by rw [hn]; exact hkn)]
  have hsup : Module.finrank 𝕜 (V ⊔ W : Submodule 𝕜 _) ≤ n := by
    simpa [hn] using Submodule.finrank_le (V ⊔ W)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinf_pos : 0 < Module.finrank 𝕜 (V ⊓ W : Submodule 𝕜 _) := by omega
  have hnt : Nontrivial (V ⊓ W : Submodule 𝕜 _) := Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨y, hyVW⟩, hyne⟩ := exists_ne (0 : (V ⊓ W : Submodule 𝕜 _))
  have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hyne (Subtype.ext h)
  let x : EuclideanSpace 𝕜 (Fin n) := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
  have hxV : x ∈ V := V.smul_mem _ hyVW.1
  have hxnorm : ‖x‖ = 1 := by
    simp only [x, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    exact inv_mul_cancel₀ hynorm
  refine ⟨x, W.smul_mem _ hyVW.2, hxnorm, ?_⟩
  have hxV' : x ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ (k : ℕ)} := by
    simpa [V, s] using hxV
  simpa [singVal_def, hxnorm] using
    LinearMap.singularValues_mul_norm_le_norm_apply (A := T) (n := (k : ℕ)) hxV'

/-- Courant–Fischer min-max characterization of ordered singular values. -/
theorem singVal_eq_sInf_sSup (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal A k =
      sInf { sSup { ‖Matrix.toEuclideanLin A x‖ |
        (x : EuclideanSpace 𝕜 (Fin n)) (_ : x ∈ W) (_ : ‖x‖ = 1) } |
        (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) (_ : Module.finrank 𝕜 W = n - (k : ℕ)) } := by
  let S : Set ℝ :=
    { sSup { ‖Matrix.toEuclideanLin A x‖ |
      (x : EuclideanSpace 𝕜 (Fin n)) (_ : x ∈ W) (_ : ‖x‖ = 1) } |
      (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) (_ : Module.finrank 𝕜 W = n - (k : ℕ)) }
  have hbdd_of : ∀ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      BddAbove { ‖Matrix.toEuclideanLin A x‖ |
        (x : EuclideanSpace 𝕜 (Fin n)) (_ : x ∈ W) (_ : ‖x‖ = 1) } := fun W ↦
    ⟨‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖, by
      rintro _ ⟨x, -, hxn, rfl⟩
      simpa [hxn] using ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin A).toContinuousLinearMap x⟩
  have hleast : IsLeast S (singVal A k) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨W₀, hW₀_rank, hW₀_le⟩ := exists_submodule_forall_unit_norm_apply_le_singVal A k
      obtain ⟨x₀, hx₀W, hx₀norm, hx₀_ge⟩ :=
        exists_unit_vector_singVal_le_norm_apply A k W₀ hW₀_rank
      refine ⟨W₀, hW₀_rank, le_antisymm ?_ ?_⟩
      · exact csSup_le ⟨_, x₀, hx₀W, hx₀norm, rfl⟩
          (by rintro _ ⟨x, hxW, hxn, rfl⟩; exact hW₀_le x hxW hxn)
      · exact le_trans hx₀_ge (le_csSup (hbdd_of W₀) ⟨x₀, hx₀W, hx₀norm, rfl⟩)
    · rintro _ ⟨W, hW_rank, rfl⟩
      obtain ⟨x, hxW, hxn, hxge⟩ := exists_unit_vector_singVal_le_norm_apply A k W hW_rank
      exact le_trans hxge (le_csSup (hbdd_of W) ⟨x, hxW, hxn, rfl⟩)
  exact hleast.csInf_eq.symm

/-! ### Section 4: Spectral, nuclear, and Schatten norms -/

private theorem sum_fin_min_singularValues (A : Matrix (Fin m) (Fin n) 𝕜) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    ∑ k : Fin (min m n), f (singVal A k) =
      (Matrix.toEuclideanLin A).singularValues.sum fun _ s ↦ f s := by
  have hsub : (Matrix.toEuclideanLin A).singularValues.support ⊆ Finset.range (min m n) := by
    rw [LinearMap.support_singularValues, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Finset.range_mono (rank_le_min A)
  rw [Finsupp.sum]
  symm
  rw [Finset.sum_subset hsub]
  · simp_rw [singVal_def]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ f ((Matrix.toEuclideanLin A).singularValues i))
      (min m n)).symm
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, hf]

/-- The spectral (`ℓ²`-operator) norm of `A`, defined as its largest singular value (or `0` when
`min m n = 0`). -/
noncomputable def spectralOpNorm (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  if h : 0 < min m n then singVal A ⟨0, h⟩ else 0

/-- Unfolding identity for `spectralOpNorm`. -/
theorem spectralOpNorm_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm A = if h : 0 < min m n then singVal A ⟨0, h⟩ else 0 := by rfl

/-- When `0 < min m n`, the spectral norm equals the largest singular value. -/
theorem spectralOpNorm_eq_singVal_zero (A : Matrix (Fin m) (Fin n) 𝕜) (h : 0 < min m n) :
    spectralOpNorm A = singVal A ⟨0, h⟩ := by simp [spectralOpNorm_def, h]

/-- The spectral norm equals the operator norm of `Matrix.toEuclideanLin A`. -/
theorem spectralOpNorm_eq_opNorm_toEuclideanLin (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, spectralOpNorm_def]
  split_ifs with h
  · rfl
  · exact (singularValues_toEuclideanLin_eq_zero_of_min_le A (Nat.le_of_not_lt h)).symm

open scoped Matrix.Norms.L2Operator in
/-- The spectral norm coincides with Mathlib's scoped `ℓ²`-operator matrix norm. -/
theorem spectralOpNorm_eq_l2OpNorm (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm A = ‖A‖ := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin, Matrix.l2_opNorm_def]; rfl

/-- The spectral norm is nonnegative. -/
theorem spectralOpNorm_nonneg (A : Matrix (Fin m) (Fin n) 𝕜) : 0 ≤ spectralOpNorm A := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]; exact norm_nonneg _

/-- The spectral norm of the zero matrix is zero. -/
@[simp]
theorem spectralOpNorm_zero : spectralOpNorm (0 : Matrix (Fin m) (Fin n) 𝕜) = 0 := by
  simp [spectralOpNorm_def]

/-- The spectral norm vanishes if and only if the matrix is zero. -/
theorem spectralOpNorm_eq_zero_iff (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm A = 0 ↔ A = 0 := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin, norm_eq_zero]
  refine ⟨fun h ↦ (Matrix.toEuclideanLin.map_eq_zero_iff).mp
    (LinearMap.ext fun x ↦ DFunLike.congr_fun h x), ?_⟩
  rintro rfl; ext x; simp

/-- Negation preserves the spectral norm. -/
@[simp]
theorem spectralOpNorm_neg (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm (-A) = spectralOpNorm A := by simp [spectralOpNorm_def]

/-- Scaling a matrix scales its spectral norm by the norm of the scalar. -/
theorem spectralOpNorm_smul (c : 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm (c • A) = ‖c‖ * spectralOpNorm A := by
  simp only [spectralOpNorm_def]
  split_ifs with h
  · exact singVal_smul c A ⟨0, h⟩
  · simp

/-- Triangle inequality for the spectral norm. -/
theorem spectralOpNorm_add_le (A B : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm (A + B) ≤ spectralOpNorm A + spectralOpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralOpNorm_eq_l2OpNorm] using norm_add_le A B

/-- Submultiplicativity of the spectral norm. -/
theorem spectralOpNorm_mul_le (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin l) 𝕜) :
    spectralOpNorm (A * B) ≤ spectralOpNorm A * spectralOpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralOpNorm_eq_l2OpNorm] using Matrix.l2_opNorm_mul A B

/-- Conjugate transposition preserves the spectral norm. -/
theorem spectralOpNorm_conjTranspose (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm Aᴴ = spectralOpNorm A := by
  simp only [spectralOpNorm_def]
  by_cases h : 0 < min n m
  · have h' : 0 < min m n := by rwa [Nat.min_comm]
    simp only [h, h', ↓reduceDIte, singVal_conjTranspose]; rfl
  · have h' : ¬ 0 < min m n := by rwa [Nat.min_comm]
    simp only [h, h', ↓reduceDIte]

/-- Transposition preserves the spectral norm. -/
theorem spectralOpNorm_transpose (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm Aᵀ = spectralOpNorm A := by
  simp only [spectralOpNorm_def]
  by_cases h : 0 < min n m
  · have h' : 0 < min m n := by rwa [Nat.min_comm]
    simp only [h, h', ↓reduceDIte, singVal_transpose]; rfl
  · have h' : ¬ 0 < min m n := by rwa [Nat.min_comm]
    simp only [h, h', ↓reduceDIte]

/-- Two-sided unitary invariance of the spectral norm. -/
theorem spectralOpNorm_unitary_mul_mul_unitary (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜) :
    spectralOpNorm ((U : Matrix (Fin m) (Fin m) 𝕜) * A * (V : Matrix (Fin n) (Fin n) 𝕜)) =
      spectralOpNorm A := by
  simp only [spectralOpNorm_def, singVal_unitary_mul_mul_unitary]

/-- Operator bound `‖A x‖ ≤ spectralOpNorm A * ‖x‖`. -/
theorem norm_toEuclideanLin_le_spectralOpNorm_mul (A : Matrix (Fin m) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ spectralOpNorm A * ‖x‖ := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap x

/-- Every singular value is bounded above by the spectral norm. -/
theorem singVal_le_spectralOpNorm (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin (min m n)) :
    singVal A k ≤ spectralOpNorm A := by
  rw [spectralOpNorm_eq_singVal_zero A (Nat.zero_lt_of_lt k.isLt)]
  exact singVal_antitone A (Nat.zero_le k.val)

/-- The nuclear (trace) norm of `A`, defined as the sum of its ordered singular values. -/
noncomputable def nuclearNorm (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ k : Fin (min m n), singVal A k

/-- Unfolding identity for `nuclearNorm`. -/
theorem nuclearNorm_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm A = ∑ k : Fin (min m n), singVal A k := by rfl

/-- The nuclear norm coincides with `TauCeti.UnitarilyInvariantSeminorm.nuclear`. -/
theorem nuclearNorm_eq_tauCeti_nuclear (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm A =
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜
        (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m)) (Matrix.toEuclideanLin A) := by
  rw [nuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
  exact sum_fin_min_singularValues A id rfl

/-- The nuclear norm is nonnegative. -/
theorem nuclearNorm_nonneg (A : Matrix (Fin m) (Fin n) 𝕜) : 0 ≤ nuclearNorm A :=
  Finset.sum_nonneg fun k _ ↦ singVal_nonneg A k

/-- The nuclear norm of the zero matrix is zero. -/
@[simp]
theorem nuclearNorm_zero : nuclearNorm (0 : Matrix (Fin m) (Fin n) 𝕜) = 0 := by
  simp [nuclearNorm_def]

/-- The nuclear norm vanishes if and only if the matrix is zero. -/
theorem nuclearNorm_eq_zero_iff (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm A = 0 ↔ A = 0 := by
  rw [nuclearNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ singVal_nonneg A k)]
  simpa using singVal_eq_zero_iff_all A

/-- Scaling a matrix scales its nuclear norm by the norm of the scalar. -/
theorem nuclearNorm_smul (c : 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm (c • A) = ‖c‖ * nuclearNorm A := by
  simp only [nuclearNorm_def, singVal_smul, Finset.mul_sum]

/-- Negation preserves the nuclear norm. -/
@[simp]
theorem nuclearNorm_neg (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm (-A) = nuclearNorm A := by simp [nuclearNorm_def]

/-- Triangle inequality for the nuclear norm. -/
theorem nuclearNorm_add_le (A B : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  simp only [nuclearNorm_eq_tauCeti_nuclear, map_add]; exact map_add_le_add _ _ _

/-- Conjugate transposition preserves the nuclear norm. -/
theorem nuclearNorm_conjTranspose (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm Aᴴ = nuclearNorm A := by
  simp only [nuclearNorm_def]
  exact Fintype.sum_equiv (finCongr (Nat.min_comm n m)) _ _ (singVal_conjTranspose A)

/-- Transposition preserves the nuclear norm. -/
theorem nuclearNorm_transpose (A : Matrix (Fin m) (Fin n) 𝕜) :
    nuclearNorm Aᵀ = nuclearNorm A := by
  simp only [nuclearNorm_def]
  exact Fintype.sum_equiv (finCongr (Nat.min_comm n m)) _ _ (singVal_transpose A)

/-- Two-sided unitary invariance of the nuclear norm. -/
theorem nuclearNorm_unitary_mul_mul_unitary (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜) :
    nuclearNorm ((U : Matrix (Fin m) (Fin m) 𝕜) * A * (V : Matrix (Fin n) (Fin n) 𝕜)) =
      nuclearNorm A := by
  simp only [nuclearNorm_def, singVal_unitary_mul_mul_unitary]

/-- The spectral norm is bounded above by the nuclear norm. -/
theorem spectralOpNorm_le_nuclearNorm (A : Matrix (Fin m) (Fin n) 𝕜) :
    spectralOpNorm A ≤ nuclearNorm A := by
  rw [spectralOpNorm_def, nuclearNorm_def]
  split_ifs with h
  · exact Finset.single_le_sum (fun k _ ↦ singVal_nonneg A k)
      (Finset.mem_univ (⟨0, h⟩ : Fin (min m n)))
  · exact Finset.sum_nonneg fun k _ ↦ singVal_nonneg A k

/-- The Schatten `p`-norm of `A`, defined via the `p`-th power sum of its ordered singular
values. -/
noncomputable def schattenNorm (p : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  (∑ k : Fin (min m n), (singVal A k) ^ p) ^ (1 / p)

/-- Unfolding identity for `schattenNorm`. -/
theorem schattenNorm_def (p : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p A = (∑ k : Fin (min m n), (singVal A k) ^ p) ^ (1 / p) := by rfl

/-- The Schatten `p`-norm is always nonnegative. -/
theorem schattenNorm_nonneg (p : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    0 ≤ schattenNorm p A :=
  Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (singVal_nonneg A k) p) _

/-- For `0 < p`, the Schatten `p`-norm of the zero matrix is zero. -/
theorem schattenNorm_zero {p : ℝ} (hp : 0 < p) :
    schattenNorm p (0 : Matrix (Fin m) (Fin n) 𝕜) = 0 := by
  simp [schattenNorm_def, Real.zero_rpow (ne_of_gt hp),
    Real.zero_rpow (inv_ne_zero (ne_of_gt hp))]

/-- For `0 < p`, the Schatten `p`-norm vanishes if and only if the matrix is zero. -/
theorem schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p A = 0 ↔ A = 0 := by
  rw [schattenNorm_def,
    Real.rpow_eq_zero (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (singVal_nonneg A k) p)
      (one_div_ne_zero (ne_of_gt hp)),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Real.rpow_nonneg (singVal_nonneg A k) p)]
  rw [← singVal_eq_zero_iff_all]
  constructor
  · intro h k
    exact (Real.rpow_eq_zero (singVal_nonneg A k) (ne_of_gt hp)).mp (h k (Finset.mem_univ k))
  · intro h k _
    rw [h k, Real.zero_rpow (ne_of_gt hp)]

/-- The Schatten `1`-norm coincides with the nuclear norm. -/
theorem schattenNorm_one (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm 1 A = nuclearNorm A := by
  simp [schattenNorm_def, nuclearNorm_def]

/-- The squared Schatten `2`-norm equals the sum of squared singular values. -/
theorem schattenNorm_two_sq (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm 2 A ^ 2 = ∑ k : Fin (min m n), singVal A k ^ 2 := by
  have hsum : 0 ≤ ∑ k : Fin (min m n), singVal A k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [schattenNorm_def]
  have hrpow : ∀ k : Fin (min m n), singVal A k ^ (2 : ℝ) = singVal A k ^ (2 : ℕ) :=
    fun k ↦ Real.rpow_two (singVal A k)
  simp_rw [hrpow]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hsum]

/-- The sum of squared singular values equals `RCLike.re (Aᴴ * A).trace`. -/
theorem sum_sq_singVal_eq_re_trace_conjTranspose_mul (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∑ k : Fin (min m n), singVal A k ^ 2 = RCLike.re (Aᴴ * A).trace := by
  rw [sum_fin_min_singularValues A (fun s ↦ s ^ 2) (by norm_num)]
  have htr := LinearMap.trace_adjoint_comp_self_eq_sum_sq_singularValues (Matrix.toEuclideanLin A)
  have hcomp :
      LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
        Matrix.toEuclideanLin (Aᴴ * A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq] at htr
  have hre := congrArg RCLike.re htr
  rw [RCLike.ofReal_re] at hre
  exact hre.symm

open scoped Matrix.Norms.Frobenius in
/-- The sum of squared singular values equals the squared Frobenius norm. -/
theorem sum_sq_singVal_eq_frobenius_norm_sq (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∑ k : Fin (min m n), singVal A k ^ 2 = ‖A‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  have hmat : LinearMap.toMatrix e.toBasis f.toBasis (Matrix.toEuclideanLin A) = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin e.toBasis f.toBasis A
  have hfrob := LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin A) e f
  rw [hmat] at hfrob
  rw [hfrob, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    LinearMap.sum_fin_singularValues (Matrix.toEuclideanLin A) (fun s ↦ s ^ 2) (by norm_num)]
  exact sum_fin_min_singularValues A (fun s ↦ s ^ 2) (by norm_num)

open scoped Matrix.Norms.Frobenius in
/-- The Schatten `2`-norm coincides with Mathlib's Frobenius matrix norm. -/
theorem schattenNorm_two_eq_frobenius_norm (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm 2 A = ‖A‖ := by
  have hsq : schattenNorm 2 A ^ 2 = ‖A‖ ^ 2 := by
    rw [schattenNorm_two_sq, sum_sq_singVal_eq_frobenius_norm_sq]
  have h1 : 0 ≤ schattenNorm 2 A := schattenNorm_nonneg 2 A
  have h2 : 0 ≤ ‖A‖ := norm_nonneg A
  nlinarith

/-- Bridge between `schattenNorm` and `TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
theorem schattenNorm_eq_tauCeti_schatten (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p.toReal A =
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜
        (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m)) p (Matrix.toEuclideanLin A) := by
  have h1 : (1 : ℝ) ≤ p.toReal := by
    have hle : (1 : ℝ≥0∞) ≤ p := Fact.out
    simpa using ENNReal.toReal_mono hp hle
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one h1
  rw [schattenNorm_def, TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp]
  congr 1
  exact sum_fin_min_singularValues A (fun s ↦ s ^ p.toReal) (Real.zero_rpow (ne_of_gt hp_pos))

/-- Triangle inequality for the Schatten `p`-norm (`1 ≤ p`). -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_ge : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
  have hq_ne : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal (le_trans zero_le_one hp)
  have hA := schattenNorm_eq_tauCeti_schatten q hq_ne A
  have hB := schattenNorm_eq_tauCeti_schatten q hq_ne B
  have hAB := schattenNorm_eq_tauCeti_schatten q hq_ne (A + B)
  rw [hq_real] at hA hB hAB
  rw [hA, hB, hAB, map_add]
  exact map_add_le_add _ _ _

/-- Positive homogeneity of the Schatten `p`-norm (`0 < p`). -/
theorem schattenNorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  rw [schattenNorm_def, schattenNorm_def]
  have hsum :
      ∑ k : Fin (min m n), singVal (c • A) k ^ p =
        ‖c‖ ^ p * ∑ k : Fin (min m n), singVal A k ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [singVal_smul, Real.mul_rpow (norm_nonneg c) (singVal_nonneg A k)]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (singVal_nonneg A k) p),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel (ne_of_gt hp), Real.rpow_one]

/-- Conjugate transposition preserves the Schatten `p`-norm. -/
theorem schattenNorm_conjTranspose (p : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p Aᴴ = schattenNorm p A := by
  simp only [schattenNorm_def]
  congr 1
  refine Fintype.sum_equiv (finCongr (Nat.min_comm n m)) _ _ fun k ↦ ?_
  rw [singVal_conjTranspose]
  rfl

/-- Transposition preserves the Schatten `p`-norm. -/
theorem schattenNorm_transpose (p : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    schattenNorm p Aᵀ = schattenNorm p A := by
  simp only [schattenNorm_def]
  congr 1
  refine Fintype.sum_equiv (finCongr (Nat.min_comm n m)) _ _ fun k ↦ ?_
  rw [singVal_transpose]
  rfl

/-- Two-sided unitary invariance of the Schatten `p`-norm. -/
theorem schattenNorm_unitary_mul_mul_unitary (p : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜)
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜) :
    schattenNorm p ((U : Matrix (Fin m) (Fin m) 𝕜) * A * (V : Matrix (Fin n) (Fin n) 𝕜)) =
      schattenNorm p A := by
  simp only [schattenNorm_def, singVal_unitary_mul_mul_unitary]

/-! ### Section 5: Concrete non-vacuity witnesses -/

/-- A concrete `2 × 3` real matrix with ordered singular values `3` and `2`. -/
private def realRectWitness : Matrix (Fin 2) (Fin 3) ℝ :=
  !![(3 : ℝ), 0, 0; 0, 2, 0]

/-- Non-vacuity witness on a non-square `2 × 3` real matrix: singular values `3, 2`,
spectral norm `3`, nuclear norm `5`, Schatten `2`-norm `√13`, and rank `2`. -/
private theorem realRectWitness_spec :
    singVal realRectWitness ⟨0, by decide⟩ = 3 ∧
      singVal realRectWitness ⟨1, by decide⟩ = 2 ∧
      spectralOpNorm realRectWitness = 3 ∧
      nuclearNorm realRectWitness = 5 ∧
      schattenNorm 2 realRectWitness = √13 ∧
      realRectWitness.rank = 2 := by
  have hEq : realRectWitness = rectDiag 2 3 fun k ↦ (![(3 : ℝ), 2] k : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realRectWitness, rectDiag_apply]
  have hanti : Antitone (![(3 : ℝ), 2]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hnn : ∀ k : Fin 2, 0 ≤ (![(3 : ℝ), 2]) k := fun k ↦ by fin_cases k <;> norm_num
  have h0 : singVal realRectWitness ⟨0, by decide⟩ = 3 := by
    rw [hEq]; exact singVal_rectDiag (𝕜 := ℝ) 2 3 (![(3 : ℝ), 2]) hnn hanti ⟨0, by decide⟩
  have h1 : singVal realRectWitness ⟨1, by decide⟩ = 2 := by
    rw [hEq]; exact singVal_rectDiag (𝕜 := ℝ) 2 3 (![(3 : ℝ), 2]) hnn hanti ⟨1, by decide⟩
  have hspec : spectralOpNorm realRectWitness = 3 := by
    rw [spectralOpNorm_eq_singVal_zero _ (by decide)]; exact h0
  have hsum_eq : ∀ f : Fin (min 2 3) → ℝ,
      ∑ k : Fin (min 2 3), f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦
    Fin.sum_univ_two (f := f)
  have hnuc : nuclearNorm realRectWitness = 5 := by
    rw [nuclearNorm_def, hsum_eq, h0, h1]; norm_num
  have hsch : schattenNorm 2 realRectWitness = √13 := by
    have hsq : schattenNorm 2 realRectWitness ^ 2 = 13 := by
      rw [schattenNorm_two_sq, hsum_eq, h0, h1]; norm_num
    nlinarith [schattenNorm_nonneg 2 realRectWitness, Real.sqrt_nonneg 13,
      Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
  have hrank : realRectWitness.rank = 2 := by
    rw [rank_eq_card_pos_singVal]
    have hfilt :
        (Finset.univ.filter fun k : Fin (min 2 3) ↦ 0 < singVal realRectWitness k) =
          Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases k
      · change 0 < singVal realRectWitness ⟨0, by decide⟩; linarith
      · change 0 < singVal realRectWitness ⟨1, by decide⟩; linarith
    rw [hfilt]; decide
  exact ⟨h0, h1, hspec, hnuc, hsch, hrank⟩

/-- A concrete `2 × 2` complex matrix with non-real unitary phase factors and ordered singular
values `4` and `1`. -/
private def complexPhaseWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * 4, 0; 0, -Complex.I]

/-- Non-vacuity witness on a complex matrix with non-real unitary phase factors: singular values
`4, 1`, spectral norm `4`, nuclear norm `5`, Schatten `2`-norm `√17`, and rank `2`. -/
private theorem complexPhaseWitness_spec :
    singVal complexPhaseWitness ⟨0, by decide⟩ = 4 ∧
      singVal complexPhaseWitness ⟨1, by decide⟩ = 1 ∧
      spectralOpNorm complexPhaseWitness = 4 ∧
      nuclearNorm complexPhaseWitness = 5 ∧
      schattenNorm 2 complexPhaseWitness = √17 ∧
      complexPhaseWitness.rank = 2 := by
  let Umat : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  have hUmem : Umat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Umat, Matrix.mul_apply, Fin.sum_univ_two]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Umat, hUmem⟩
  have hfac : complexPhaseWitness =
      (U : Matrix (Fin 2) (Fin 2) ℂ) *
        rectDiag 2 2 (fun k ↦ ((![(4 : ℝ), 1] k : ℝ) : ℂ)) *
        ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [complexPhaseWitness, U, Umat, rectDiag_apply]
  have hanti : Antitone (![(4 : ℝ), 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hnn : ∀ k : Fin 2, 0 ≤ (![(4 : ℝ), 1]) k := fun k ↦ by fin_cases k <;> norm_num
  have hsing := singVal_eq_of_svd_factorization complexPhaseWitness (![(4 : ℝ), 1]) hnn hanti
    U 1 hfac
  have h0 : singVal complexPhaseWitness ⟨0, by decide⟩ = 4 := by
    simpa using congrFun hsing ⟨0, by decide⟩
  have h1 : singVal complexPhaseWitness ⟨1, by decide⟩ = 1 := by
    simpa using congrFun hsing ⟨1, by decide⟩
  have hspec : spectralOpNorm complexPhaseWitness = 4 := by
    rw [spectralOpNorm_eq_singVal_zero _ (by decide)]; exact h0
  have hsum_eq : ∀ f : Fin (min 2 2) → ℝ,
      ∑ k : Fin (min 2 2), f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦
    Fin.sum_univ_two (f := f)
  have hnuc : nuclearNorm complexPhaseWitness = 5 := by
    rw [nuclearNorm_def, hsum_eq, h0, h1]; norm_num
  have hsch : schattenNorm 2 complexPhaseWitness = √17 := by
    have hsq : schattenNorm 2 complexPhaseWitness ^ 2 = 17 := by
      rw [schattenNorm_two_sq, hsum_eq, h0, h1]; norm_num
    nlinarith [schattenNorm_nonneg 2 complexPhaseWitness, Real.sqrt_nonneg 17,
      Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
  have hrank : complexPhaseWitness.rank = 2 := by
    rw [rank_eq_card_pos_singVal]
    have hfilt :
        (Finset.univ.filter fun k : Fin (min 2 2) ↦ 0 < singVal complexPhaseWitness k) =
          Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases k
      · change 0 < singVal complexPhaseWitness ⟨0, by decide⟩; linarith
      · change 0 < singVal complexPhaseWitness ⟨1, by decide⟩; linarith
    rw [hfilt]; decide
  exact ⟨h0, h1, hspec, hnuc, hsch, hrank⟩

end Matrix.OrderedSVD
