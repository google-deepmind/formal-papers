module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermitian Spectral Pseudo-Determinant, Regularized Limit, and Congruence Factorization

This module develops the spectral pseudo-determinant `Matrix.spectralPseudoDet` for Hermitian
matrices over any `[RCLike 𝕜]` field (`ℝ` or `ℂ`), defined as the product of nonzero eigenvalues
counted with multiplicity (with empty product `1`, and extended by `0` off Hermitian matrices).

## Main declarations

* Definition & basic API: `Matrix.spectralPseudoDet`, `Matrix.spectralPseudoDet_def`,
  `Matrix.IsHermitian.spectralPseudoDet_eq`,
  `Matrix.IsHermitian.spectralPseudoDet_eq_multiset_prod`,
  `Matrix.IsHermitian.spectralPseudoDet_ne_zero`, `Matrix.PosSemidef.spectralPseudoDet_pos`,
  `Matrix.spectralPseudoDet_zero`, `Matrix.spectralPseudoDet_one`,
  `Matrix.spectralPseudoDet_diagonal`, `Matrix.IsHermitian.spectralPseudoDet_eq_det_of_det_ne_zero`,
  `Matrix.PosDef.spectralPseudoDet_eq_det`, `Matrix.IsHermitian.spectralPseudoDet_smul`,
  `Matrix.spectralPseudoDet_conjTranspose`, `Matrix.spectralPseudoDet_transpose`,
  `Matrix.IsHermitian.spectralPseudoDet_conj_unitary`,
  `Matrix.spectralPseudoDet_conjTranspose_mul_self`,
  `Matrix.IsHermitian.spectralPseudoDet_kronecker_one`.
* Regularized limit: `Matrix.IsHermitian.det_add_smul_one`,
  `Matrix.IsHermitian.tendsto_det_add_smul_one_div`,
  `Matrix.IsHermitian.tendsto_det_add_smul_one_div_real`.
* Rank-revealing & congruence factorization:
  `Matrix.PosSemidef.posDef_conjTranspose_mul_mul_of_range_eq`,
  `Matrix.PosSemidef.spectralPseudoDet_eq_re_det_conjTranspose_mul_mul`,
  `Matrix.PosSemidef.exists_orthonormal_factor`,
  `Matrix.PosSemidef.spectralPseudoDet_mul_mul_conjTranspose_eq_det_mul_spectralPseudoDet`,
  `Matrix.PosSemidef.spectralPseudoDet_mul_mul_transpose_eq_det_mul_spectralPseudoDet`,
  `Matrix.PosSemidef.det_mul_mul_transpose_eq_sq_det_mul_spectralPseudoDet`.
* Cauchy interlacing & Minkowski superadditivity:
  `Matrix.PosSemidef.spectralPseudoDet_submatrix_le`,
  `Matrix.PosSemidef.spectralPseudoDet_rpow_add_spectralPseudoDet_rpow_le`,
  `Matrix.PosSemidef.spectralPseudoDet_rpow_linear_combo_ge`.
* Sharpness & non-vacuity witnesses: `Matrix.spectralPseudoDet_diagonal_two_zero_fin_two`,
  `Matrix.spectralPseudoDet_vecMulVec_one_one_fin_two`,
  `Matrix.exists_spectralPseudoDet_mul_ne_fin_two`,
  `Matrix.exists_spectralPseudoDet_submatrix_gt_of_rank_lt_fin_two`,
  `Matrix.exists_not_spectralPseudoDet_rpow_add_le_of_range_ne_fin_two`,
  `Matrix.exists_spectralPseudoDet_congruence_fin_three`.

## References

* Ernesto Araya, Hemant Tyagi, *Matching correlated VAR time series*, arXiv:2511.18553 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker MatrixOrder Polynomial

namespace Matrix

/-! ### 1. Definition and Basic API -/

section DefinitionAndBasic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Spectral pseudo-determinant of a matrix `A : Matrix n n 𝕜`: for Hermitian `A`, the product of
its nonzero real eigenvalues counted with multiplicity (equal to `1` when `A = 0`); for
non-Hermitian `A`, `0`. -/
@[expose] def spectralPseudoDet (A : Matrix n n 𝕜) : ℝ :=
  let _ : DecidableEq n := Classical.decEq n
  @dite ℝ A.IsHermitian (Classical.propDecidable _)
    (fun hA ↦ ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), hA.eigenvalues i)
    (fun _ ↦ 0)

/-- Definitional expansion of `Matrix.spectralPseudoDet`. -/
theorem spectralPseudoDet_def (A : Matrix n n 𝕜) :
    A.spectralPseudoDet =
      let _ : DecidableEq n := Classical.decEq n
      @dite ℝ A.IsHermitian (Classical.propDecidable _)
        (fun hA ↦ ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), hA.eigenvalues i)
        (fun _ ↦ 0) := rfl

/-- When `A` is Hermitian, `A.spectralPseudoDet` is the product of its nonzero eigenvalues
`hA.eigenvalues` counted with multiplicity. -/
theorem IsHermitian.spectralPseudoDet_eq [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.spectralPseudoDet =
      ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), hA.eigenvalues i := by
  rw [spectralPseudoDet_def, dite_eq_left_of_eq_true (eq_true hA)]
  cases Subsingleton.elim ‹DecidableEq n› (Classical.decEq n)
  rfl

/-- A non-Hermitian matrix has pseudo-determinant `0`. -/
@[simp, grind =]
theorem spectralPseudoDet_of_not_isHermitian {A : Matrix n n 𝕜} (hA : ¬ A.IsHermitian) :
    A.spectralPseudoDet = 0 := by
  rw [spectralPseudoDet_def, dite_eq_right_of_eq_false (eq_false hA)]

/-- For Hermitian `A`, `A.spectralPseudoDet` equals
`∏ i, if hA.eigenvalues i = 0 then 1 else hA.eigenvalues i`. -/
theorem IsHermitian.spectralPseudoDet_eq_prod_ite [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    A.spectralPseudoDet = ∏ i : n, if hA.eigenvalues i = 0 then 1 else hA.eigenvalues i := by
  rw [hA.spectralPseudoDet_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i ↦ hA.eigenvalues i = 0)]
  have hzero : ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = 0),
      (if hA.eigenvalues i = 0 then (1 : ℝ) else hA.eigenvalues i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
  rw [hzero, one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]

/-- For Hermitian `A`, `A.spectralPseudoDet` equals the product of its nonzero sorted eigenvalues
`hA.eigenvalues₀`. -/
theorem IsHermitian.spectralPseudoDet_eq_prod_eigenvalues₀ [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    A.spectralPseudoDet =
      ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues₀ i ≠ 0), hA.eigenvalues₀ i := by
  rw [hA.spectralPseudoDet_eq]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine Finset.prod_bij (fun j _ ↦ e.symm j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun i hi ↦ ⟨e i, ?_, e.symm_apply_apply i⟩) (fun j _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [← hA.eigenvalues_apply_equivOfCardEq (e.symm j), Equiv.apply_symm_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [IsHermitian.eigenvalues, e] using hi
  · simp [IsHermitian.eigenvalues, e]

/-- Multiset product formula for the pseudo-determinant of a Hermitian matrix. -/
theorem IsHermitian.spectralPseudoDet_eq_multiset_prod [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    A.spectralPseudoDet = ((Finset.univ.val.map hA.eigenvalues).filter (· ≠ 0)).prod := by
  rw [hA.spectralPseudoDet_eq, Multiset.filter_map, Finset.prod_eq_multiset_prod]
  rfl

private lemma multiset_map_eigenvalues_eq_of_charpoly {m : Type*} [Fintype m] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {d : m → ℝ}
    (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have hroots : A.charpoly.roots = Multiset.map (RCLike.ofReal ∘ d) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp [Function.comp]
  have hmap := congrArg (Multiset.map (RCLike.re (K := 𝕜)))
    (hA.roots_charpoly_eq_eigenvalues.symm.trans hroots)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using hmap

/-- Every Hermitian matrix has nonzero spectral pseudo-determinant. -/
theorem IsHermitian.spectralPseudoDet_ne_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.spectralPseudoDet ≠ 0 := by
  classical
  rw [hA.spectralPseudoDet_eq]
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- Every positive-semidefinite matrix has strictly positive spectral pseudo-determinant. -/
theorem PosSemidef.spectralPseudoDet_pos {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 < A.spectralPseudoDet := by
  classical
  rw [hA.isHermitian.spectralPseudoDet_eq]
  exact Finset.prod_pos fun i hi ↦
    (hA.eigenvalues_nonneg i).lt_of_ne' (Finset.mem_filter.mp hi).2

/-- Every positive-semidefinite matrix has nonnegative spectral pseudo-determinant. -/
theorem PosSemidef.spectralPseudoDet_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ A.spectralPseudoDet :=
  hA.spectralPseudoDet_pos.le

/-- The pseudo-determinant of the zero matrix is `1`. -/
@[simp, grind =]
theorem spectralPseudoDet_zero : (0 : Matrix n n 𝕜).spectralPseudoDet = 1 := by
  classical
  have hZ : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  rw [hZ.spectralPseudoDet_eq]
  have hempty : Finset.univ.filter (fun i : n ↦ hZ.eigenvalues i ≠ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _; simp [hZ.eigenvalues_eq_zero_iff.mpr rfl]
  rw [hempty, Finset.prod_empty]

/-- The pseudo-determinant of the identity matrix is `1`. -/
@[simp, grind =]
theorem spectralPseudoDet_one [DecidableEq n] : (1 : Matrix n n 𝕜).spectralPseudoDet = 1 := by
  have hI : (1 : Matrix n n 𝕜).IsHermitian := isHermitian_one
  rw [hI.spectralPseudoDet_eq]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [hI.eigenvalues_eq, one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    hI.eigenvectorBasis.inner_eq_one i, RCLike.one_re]

/-- Pseudo-determinant of a real-valued diagonal matrix cast into `𝕜`. -/
theorem spectralPseudoDet_diagonal_ofReal [DecidableEq n] (d : n → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).spectralPseudoDet =
      ∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i := by
  have hD : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hmult := multiset_map_eigenvalues_eq_of_charpoly hD (charpoly_diagonal _)
  rw [hD.spectralPseudoDet_eq_multiset_prod, hmult, Multiset.filter_map,
    Finset.prod_eq_multiset_prod]
  rfl

/-- Pseudo-determinant of a real diagonal matrix. -/
@[simp, grind =]
theorem spectralPseudoDet_diagonal [DecidableEq n] (d : n → ℝ) :
    (diagonal d).spectralPseudoDet = ∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i := by
  simpa using spectralPseudoDet_diagonal_ofReal (𝕜 := ℝ) d

/-- If `A.charpoly = X ^ k * B.charpoly` for Hermitian matrices `A` and `B` (possibly of different
sizes), then `A.spectralPseudoDet = B.spectralPseudoDet`. -/
theorem IsHermitian.spectralPseudoDet_eq_of_charpoly_eq_X_pow_mul {m : Type*} [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n 𝕜} {B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ}
    (h : A.charpoly = Polynomial.X ^ k * B.charpoly) :
    A.spectralPseudoDet = B.spectralPseudoDet := by
  rw [hA.spectralPseudoDet_eq_multiset_prod, hB.spectralPseudoDet_eq_multiset_prod,
    hA.map_eigenvalues_of_charpoly_eq_X_pow_mul hB h, Multiset.filter_add]
  have hrep : (Multiset.replicate k (0 : ℝ)).filter (· ≠ 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    simpa using Multiset.eq_of_mem_replicate ha
  rw [hrep, zero_add]

/-- Two Hermitian matrices with the same characteristic polynomial have the same
pseudo-determinant. -/
theorem IsHermitian.spectralPseudoDet_eq_of_charpoly_eq {m : Type*} [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n 𝕜} {B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    A.spectralPseudoDet = B.spectralPseudoDet :=
  hA.spectralPseudoDet_eq_of_charpoly_eq_X_pow_mul hB (k := 0) (by simpa using h)

/-- For nonsingular Hermitian `A` (`A.det ≠ 0`), `(A.spectralPseudoDet : 𝕜) = A.det`. -/
theorem IsHermitian.coe_spectralPseudoDet_eq_det_of_det_ne_zero [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hdet : A.det ≠ 0) : (A.spectralPseudoDet : 𝕜) = A.det := by
  rw [hA.spectralPseudoDet_eq, hA.det_eq_prod_eigenvalues]
  have hne : ∀ i : n, hA.eigenvalues i ≠ 0 := fun i hi ↦ hdet <| by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [Finset.filter_true_of_mem fun i _ ↦ hne i, RCLike.ofReal_prod]

/-- For nonsingular Hermitian `A` (`A.det ≠ 0`), `A.spectralPseudoDet = RCLike.re A.det`. -/
theorem IsHermitian.spectralPseudoDet_eq_re_det_of_det_ne_zero [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hdet : A.det ≠ 0) : A.spectralPseudoDet = RCLike.re A.det := by
  rw [← hA.coe_spectralPseudoDet_eq_det_of_det_ne_zero hdet, RCLike.ofReal_re]

/-- When a real symmetric matrix `A` is nonsingular (`A.det ≠ 0`), `A.spectralPseudoDet = A.det`. -/
theorem IsHermitian.spectralPseudoDet_eq_det_of_det_ne_zero [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (hdet : A.det ≠ 0) : A.spectralPseudoDet = A.det :=
  hA.coe_spectralPseudoDet_eq_det_of_det_ne_zero hdet

/-- For a positive-definite matrix `A : Matrix n n 𝕜`, `(A.spectralPseudoDet : 𝕜) = A.det`. -/
theorem PosDef.coe_spectralPseudoDet_eq_det [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (A.spectralPseudoDet : 𝕜) = A.det :=
  hA.isHermitian.coe_spectralPseudoDet_eq_det_of_det_ne_zero hA.det_pos.ne'

/-- For a positive-definite matrix `A : Matrix n n 𝕜`, `A.spectralPseudoDet = RCLike.re A.det`. -/
theorem PosDef.spectralPseudoDet_eq_re_det [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A.spectralPseudoDet = RCLike.re A.det :=
  hA.isHermitian.spectralPseudoDet_eq_re_det_of_det_ne_zero hA.det_pos.ne'

/-- For a real positive-definite matrix `A`, `A.spectralPseudoDet = A.det`. -/
theorem PosDef.spectralPseudoDet_eq_det [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    A.spectralPseudoDet = A.det :=
  hA.isHermitian.spectralPseudoDet_eq_det_of_det_ne_zero hA.det_pos.ne'

/-- Scaling a Hermitian matrix by a nonzero real scalar `c` scales its pseudo-determinant by
`c ^ A.rank`. -/
theorem IsHermitian.spectralPseudoDet_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : c ≠ 0) :
    (c • A).spectralPseudoDet = c ^ A.rank * A.spectralPseudoDet := by
  classical
  have hcA : (c • A).IsHermitian := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hA.smul (by simp [IsSelfAdjoint])
  have hchar : (c • A).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C ((c * hA.eigenvalues i : ℝ) : 𝕜)) := by
    have hsm : c • A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ ((c * hA.eigenvalues i : ℝ) : 𝕜)) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
      have hdiag : c • diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → 𝕜) =
          diagonal (fun i ↦ ((c * hA.eigenvalues i : ℝ) : 𝕜)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, diagonal_apply_eq, Function.comp_apply]
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, RCLike.ofReal_mul]
        · simp [hij]
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag, Matrix.star_eq_conjTranspose]
    have hunit : (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
        (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hsm, charpoly_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul, charpoly_diagonal]
  have hmult : Multiset.map hcA.eigenvalues Finset.univ.val =
      Multiset.map (fun x ↦ c * x) (Multiset.map hA.eigenvalues Finset.univ.val) := by
    simpa [Multiset.map_map, Function.comp_def] using
      multiset_map_eigenvalues_eq_of_charpoly hcA hchar
  rw [hcA.spectralPseudoDet_eq_multiset_prod, hmult, hA.spectralPseudoDet_eq_multiset_prod]
  have hfilt : (Multiset.map (fun x : ℝ ↦ c * x)
        (Multiset.map hA.eigenvalues Finset.univ.val)).filter (· ≠ 0) =
      Multiset.map (fun x : ℝ ↦ c * x)
        ((Multiset.map hA.eigenvalues Finset.univ.val).filter (· ≠ 0)) := by
    rw [Multiset.filter_map]; congr 1; ext x; simp [hc]
  have hprod_const : (Multiset.map (fun _ : ℝ ↦ c)
      ((Multiset.map hA.eigenvalues Finset.univ.val).filter (· ≠ 0))).prod = c ^ A.rank := by
    rw [Multiset.map_const', Multiset.prod_replicate, hA.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hfilt, Multiset.prod_map_mul, hprod_const, Multiset.map_id']

/-- Conjugate-transposing a matrix preserves its pseudo-determinant. -/
@[simp, grind =]
theorem spectralPseudoDet_conjTranspose (A : Matrix n n 𝕜) :
    Aᴴ.spectralPseudoDet = A.spectralPseudoDet := by
  by_cases hA : A.IsHermitian
  · rw [hA.eq]
  · have hAH : ¬ Aᴴ.IsHermitian := fun h ↦ hA <| by
      simpa [IsHermitian, conjTranspose_conjTranspose] using h.symm
    rw [spectralPseudoDet_of_not_isHermitian hA, spectralPseudoDet_of_not_isHermitian hAH]

/-- Transposing a matrix preserves its pseudo-determinant. -/
@[simp, grind =]
theorem spectralPseudoDet_transpose (A : Matrix n n 𝕜) :
    Aᵀ.spectralPseudoDet = A.spectralPseudoDet := by
  classical
  by_cases hA : A.IsHermitian
  · exact hA.transpose.spectralPseudoDet_eq_of_charpoly_eq hA (charpoly_transpose A)
  · have hAT : ¬ Aᵀ.IsHermitian := fun h ↦ hA (by simpa using h.transpose)
    rw [spectralPseudoDet_of_not_isHermitian hA, spectralPseudoDet_of_not_isHermitian hAT]

/-- Embedding a real symmetric matrix into `Matrix n n 𝕜` preserves its pseudo-determinant. -/
theorem IsHermitian.spectralPseudoDet_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A.map (algebraMap ℝ 𝕜)).spectralPseudoDet = A.spectralPseudoDet := by
  classical
  have hAK : (A.map (algebraMap ℝ 𝕜)).IsHermitian := by
    ext i j
    simpa [RCLike.algebraMap_eq_ofReal] using
      congrArg (RCLike.ofReal (K := 𝕜)) (congrFun₂ hA.eq i j)
  have hchar : (A.map (algebraMap ℝ 𝕜)).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i : 𝕜)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [RCLike.algebraMap_eq_ofReal]
  have hmult := multiset_map_eigenvalues_eq_of_charpoly hAK hchar
  rw [hAK.spectralPseudoDet_eq_multiset_prod, hmult, hA.spectralPseudoDet_eq_multiset_prod]

/-- Reindexing rows and columns by a common equivalence preserves `spectralPseudoDet`. -/
@[simp, grind =]
theorem spectralPseudoDet_submatrix_equiv {m : Type*} [Fintype m] (A : Matrix n n 𝕜) (e : m ≃ n) :
    (A.submatrix e e).spectralPseudoDet = A.spectralPseudoDet := by
  classical
  by_cases hA : A.IsHermitian
  · exact (hA.submatrix e).spectralPseudoDet_eq_of_charpoly_eq hA
      (by simpa [reindex_apply] using charpoly_reindex e.symm A)
  · have hAe : ¬ (A.submatrix e e).IsHermitian := fun h ↦ hA <| by
      simpa using h.submatrix e.symm
    rw [spectralPseudoDet_of_not_isHermitian hA, spectralPseudoDet_of_not_isHermitian hAe]

/-- Reindexing via `Matrix.reindex` preserves `spectralPseudoDet`. -/
theorem spectralPseudoDet_reindex {m : Type*} [Fintype m] (A : Matrix n n 𝕜) (e : n ≃ m) :
    (A.reindex e e).spectralPseudoDet = A.spectralPseudoDet :=
  spectralPseudoDet_submatrix_equiv A e.symm

/-- Unitary conjugation preserves the pseudo-determinant of a Hermitian matrix. -/
theorem IsHermitian.spectralPseudoDet_conj_unitary [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian)
    (U : unitaryGroup n 𝕜) :
    ((U : Matrix n n 𝕜) * A * star (U : Matrix n n 𝕜)).spectralPseudoDet = A.spectralPseudoDet := by
  have hU : ((U : Matrix n n 𝕜) * A * star (U : Matrix n n 𝕜)).IsHermitian :=
    isHermitian_mul_mul_conjTranspose _ hA
  refine hU.spectralPseudoDet_eq_of_charpoly_eq hA ?_
  rw [charpoly_mul_comm, ← Matrix.mul_assoc,
    show star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 from Unitary.coe_star_mul_self U,
    Matrix.one_mul]

/-- The pseudo-determinant of a block-diagonal Hermitian matrix `Matrix.fromBlocks A 0 0 B` is
`A.spectralPseudoDet * B.spectralPseudoDet`. -/
theorem IsHermitian.spectralPseudoDet_fromBlocks_zero {m : Type*} [Fintype m]
    {A : Matrix n n 𝕜} {B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (Matrix.fromBlocks A 0 0 B).spectralPseudoDet = A.spectralPseudoDet * B.spectralPseudoDet := by
  classical
  have hAB : (Matrix.fromBlocks A 0 0 B).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA (by simp) hB
  have hchar : (Matrix.fromBlocks A 0 0 B).charpoly =
      ∏ ij : n ⊕ m,
        (Polynomial.X - Polynomial.C ((Sum.elim hA.eigenvalues hB.eigenvalues ij : ℝ) : 𝕜)) := by
    rw [charpoly_fromBlocks_zero₁₂, hA.charpoly_eq, hB.charpoly_eq, Fintype.prod_sum_type]
    congr 1
  have hmult := multiset_map_eigenvalues_eq_of_charpoly hAB hchar
  have hsum : Multiset.map (Sum.elim hA.eigenvalues hB.eigenvalues) Finset.univ.val =
      Multiset.map hA.eigenvalues Finset.univ.val +
        Multiset.map hB.eigenvalues Finset.univ.val := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]; rfl
  rw [hsum] at hmult
  rw [hAB.spectralPseudoDet_eq_multiset_prod, hmult, Multiset.filter_add, Multiset.prod_add,
    hA.spectralPseudoDet_eq_multiset_prod, hB.spectralPseudoDet_eq_multiset_prod]

/-- For `A : Matrix m n 𝕜`, `(Aᴴ * A).spectralPseudoDet = (A * Aᴴ).spectralPseudoDet`. -/
theorem spectralPseudoDet_conjTranspose_mul_self {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    (Aᴴ * A).spectralPseudoDet = (A * Aᴴ).spectralPseudoDet := by
  classical
  rw [(isHermitian_conjTranspose_mul_self A).spectralPseudoDet_eq_multiset_prod,
    (isHermitian_mul_conjTranspose_self A).spectralPseudoDet_eq_multiset_prod,
    filter_map_eigenvalues_conjTranspose_mul_self A]

/-- Symmetric form of `spectralPseudoDet_conjTranspose_mul_self`:
`(A * Aᴴ).spectralPseudoDet = (Aᴴ * A).spectralPseudoDet`. -/
theorem spectralPseudoDet_mul_conjTranspose_self {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    (A * Aᴴ).spectralPseudoDet = (Aᴴ * A).spectralPseudoDet :=
  (spectralPseudoDet_conjTranspose_mul_self A).symm

/-- For any real rectangular matrix `A : Matrix m n ℝ`,
`(Aᵀ * A).spectralPseudoDet = (A * Aᵀ).spectralPseudoDet`. -/
theorem spectralPseudoDet_transpose_mul_self {m : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (Aᵀ * A).spectralPseudoDet = (A * Aᵀ).spectralPseudoDet := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    spectralPseudoDet_conjTranspose_mul_self A

/-- Symmetric form of `spectralPseudoDet_transpose_mul_self`:
`(A * Aᵀ).spectralPseudoDet = (Aᵀ * A).spectralPseudoDet`. -/
theorem spectralPseudoDet_mul_transpose_self {m : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (A * Aᵀ).spectralPseudoDet = (Aᵀ * A).spectralPseudoDet :=
  (spectralPseudoDet_transpose_mul_self A).symm

/-- For a nonzero vector `v : n → ℝ`, the rank-one outer product `vecMulVec v v` has
pseudo-determinant `v ⬝ᵥ v`. -/
theorem spectralPseudoDet_vecMulVec_self {v : n → ℝ} (hv : v ≠ 0) :
    (vecMulVec v v).spectralPseudoDet = v ⬝ᵥ v := by
  classical
  have hvv : vecMulVec v v = replicateCol Unit v * (replicateCol Unit v)ᵀ := by
    ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
  have hgram : (replicateCol Unit v)ᵀ * replicateCol Unit v =
      diagonal (fun _ : Unit ↦ v ⬝ᵥ v) := by
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, dotProduct]
  have hne : v ⬝ᵥ v ≠ 0 := by rwa [ne_eq, dotProduct_self_eq_zero]
  rw [hvv, spectralPseudoDet_mul_transpose_self, hgram, spectralPseudoDet_diagonal]
  simp [hne]

/-- Tensoring a Hermitian matrix `A` by `1 : Matrix m m 𝕜` raises its pseudo-determinant to the
power `Fintype.card m`. -/
theorem IsHermitian.spectralPseudoDet_kronecker_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A ⊗ₖ (1 : Matrix m m 𝕜)).spectralPseudoDet = A.spectralPseudoDet ^ Fintype.card m := by
  classical
  have hK : (A ⊗ₖ (1 : Matrix m m 𝕜)).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hA.eq, conjTranspose_one]
  have heq : (A ⊗ₖ (1 : Matrix m m 𝕜)) = blockDiagonal (fun _ : m ↦ A) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l <;> simp [blockDiagonal_apply, hkl]
  have hchar_block : (blockDiagonal (fun _ : m ↦ A)).charpoly = A.charpoly ^ Fintype.card m := by
    have hcm : (blockDiagonal (fun _ : m ↦ A)).charmatrix =
        blockDiagonal (fun _ : m ↦ A.charmatrix) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases hkl : k = l
      · subst hkl; simp [charmatrix, diagonal, blockDiagonal_apply]
      · simp [charmatrix, diagonal, blockDiagonal_apply, hkl]
    rw [Matrix.charpoly, hcm, det_blockDiagonal, Finset.prod_const, Finset.card_univ]; rfl
  have hchar : (A ⊗ₖ (1 : Matrix m m 𝕜)).charpoly =
      ∏ ij : n × m, (Polynomial.X - Polynomial.C (hA.eigenvalues ij.1 : 𝕜)) := by
    calc (A ⊗ₖ (1 : Matrix m m 𝕜)).charpoly
        = (blockDiagonal (fun _ : m ↦ A)).charpoly := by rw [heq]
      _ = A.charpoly ^ Fintype.card m := hchar_block
      _ = ∏ ij : n × m, (Polynomial.X - Polynomial.C (hA.eigenvalues ij.1 : 𝕜)) := by
          rw [hA.charpoly_eq, ← Finset.prod_pow, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [Finset.prod_const, Finset.card_univ]
  have hmult := multiset_map_eigenvalues_eq_of_charpoly hK hchar
  rw [hK.spectralPseudoDet_eq_multiset_prod, hmult, Multiset.filter_map, ← Finset.filter_val,
    ← Finset.prod_eq_multiset_prod]
  have hfilt : Finset.univ.filter (fun ij : n × m ↦ hA.eigenvalues ij.1 ≠ 0) =
      (Finset.univ.filter (fun i : n ↦ hA.eigenvalues i ≠ 0)) ×ˢ (Finset.univ : Finset m) := by
    ext ⟨i, j⟩; simp
  have hprod : (∏ ij ∈ Finset.univ.filter (fun ij : n × m ↦ hA.eigenvalues ij.1 ≠ 0),
      hA.eigenvalues ij.1) =
      ∏ i ∈ Finset.univ.filter (fun i : n ↦ hA.eigenvalues i ≠ 0),
        hA.eigenvalues i ^ Fintype.card m := by
    rw [hfilt, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ by simp only [Finset.prod_const, Finset.card_univ]
  change (∏ ij ∈ Finset.univ.filter (fun ij : n × m ↦ hA.eigenvalues ij.1 ≠ 0),
      hA.eigenvalues ij.1) = A.spectralPseudoDet ^ Fintype.card m
  simpa only [Finset.prod_pow, ← hA.spectralPseudoDet_eq] using hprod

end DefinitionAndBasic

/-! ### 2. Regularized Limit Representation -/

section RegularizedLimit

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `A` of rank `r` and any scalar `ε : 𝕜`,
`det (A + ε • 1) = ε ^ (card n - r) * ∏ λᵢ ≠ 0, (λᵢ + ε)`. -/
theorem IsHermitian.det_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (ε : 𝕜) :
    (A + ε • (1 : Matrix n n 𝕜)).det =
      ε ^ (Fintype.card n - A.rank) *
        ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), ((hA.eigenvalues i : 𝕜) + ε) := by
  have h1 : (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A + ε • (1 : Matrix n n 𝕜) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ (hA.eigenvalues i : 𝕜) + ε) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    calc (hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          star (hA.eigenvectorUnitary : Matrix n n 𝕜) + ε • (1 : Matrix n n 𝕜)
        = (hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ +
            (hA.eigenvectorUnitary : Matrix n n 𝕜) * (ε • (1 : Matrix n n 𝕜)) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1, Matrix.star_eq_conjTranspose]
      _ = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
            (diagonal (RCLike.ofReal ∘ hA.eigenvalues) + ε • (1 : Matrix n n 𝕜)) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = _ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet_u : ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ).det = 1 := by rw [h1, det_one]
  rw [hspec, det_mul, det_mul, mul_right_comm, ← det_mul, hdet_u, one_mul, det_diagonal,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ hA.eigenvalues i = 0)]
  congr 1
  have hzero : ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = 0),
      ((hA.eigenvalues i : 𝕜) + ε) =
      ∏ _i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = 0), ε :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
  rw [hzero, Finset.prod_const]
  congr 1
  have hsplit := Finset.univ.card_filter_add_card_filter_not (fun i : n ↦ hA.eigenvalues i = 0)
  have hcard_ne : (Finset.univ.filter (fun i : n ↦ ¬ hA.eigenvalues i = 0)).card = A.rank := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [Finset.card_univ, hcard_ne] at hsplit
  omega

/-- Regularized limit representation of `Matrix.spectralPseudoDet` over `𝕜 \ {0}`:
`(A + ε • 1).det / ε ^ (card n - A.rank) → A.spectralPseudoDet` as `ε → 0` (`ε ≠ 0`). -/
theorem IsHermitian.tendsto_det_add_smul_one_div {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Tendsto (fun ε : 𝕜 ↦ (A + ε • (1 : Matrix n n 𝕜)).det / ε ^ (Fintype.card n - A.rank))
      (𝓝[≠] (0 : 𝕜)) (𝓝 (A.spectralPseudoDet : 𝕜)) := by
  have hev : (fun ε : 𝕜 ↦ (A + ε • (1 : Matrix n n 𝕜)).det / ε ^ (Fintype.card n - A.rank))
      =ᶠ[𝓝[≠] (0 : 𝕜)]
      fun ε : 𝕜 ↦ ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0),
        ((hA.eigenvalues i : 𝕜) + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    rw [hA.det_add_smul_one ε, mul_div_cancel_left₀ _ (pow_ne_zero _ hε)]
  refine Tendsto.congr' hev.symm ?_
  have hcont : Continuous fun ε : 𝕜 ↦
      ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), ((hA.eigenvalues i : 𝕜) + ε) :=
    continuous_finsetProd _ fun _ _ ↦ continuous_const.add continuous_id
  have htend : Tendsto (fun ε : 𝕜 ↦
      ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), ((hA.eigenvalues i : 𝕜) + ε))
      (𝓝[≠] (0 : 𝕜))
      (𝓝 (∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0),
        ((hA.eigenvalues i : 𝕜) + 0))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [add_zero, ← RCLike.ofReal_prod, ← hA.spectralPseudoDet_eq] using htend

/-- Real-parameter regularized limit representation of `Matrix.spectralPseudoDet`:
as `ε : ℝ → 0` (`ε ≠ 0`), `(A + ε • 1).det / (ε : 𝕜) ^ (card n - A.rank) → A.spectralPseudoDet`. -/
theorem IsHermitian.tendsto_det_add_smul_one_div_real {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Tendsto
      (fun ε : ℝ ↦ (A + ε • (1 : Matrix n n 𝕜)).det / (ε : 𝕜) ^ (Fintype.card n - A.rank))
      (𝓝[≠] (0 : ℝ)) (𝓝 (A.spectralPseudoDet : 𝕜)) := by
  have hcomp : Tendsto (RCLike.ofReal : ℝ → 𝕜) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : 𝕜)) :=
    Tendsto.inf (by simpa only [RCLike.ofReal_zero] using RCLike.continuous_ofReal.tendsto 0) <|
      tendsto_principal_principal.2 fun x (hx : x ≠ 0) ↦ by simpa using hx
  have h := hA.tendsto_det_add_smul_one_div.comp hcomp
  simpa only [Function.comp_def, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using h

end RegularizedLimit

/-! ### 3. Rank-Revealing Subspace Factorization -/

section SubspaceFactorization

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Isometric extension invariance**: if `B : Matrix m m 𝕜` is Hermitian and
`Q : Matrix n m 𝕜` has orthonormal columns (`Qᴴ * Q = 1`), then
`(Q * B * Qᴴ).spectralPseudoDet = B.spectralPseudoDet`. -/
theorem IsHermitian.spectralPseudoDet_mul_mul_conjTranspose_eq_of_conjTranspose_mul_self
    [DecidableEq m]
    {B : Matrix m m 𝕜} (hB : B.IsHermitian) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1) :
    (Q * B * Qᴴ).spectralPseudoDet = B.spectralPseudoDet := by
  classical
  have hcard : Fintype.card m ≤ Fintype.card n := by
    calc Fintype.card m = (1 : Matrix m m 𝕜).rank := (rank_one (R := 𝕜) (n := m)).symm
      _ = (Qᴴ * Q).rank := by rw [hQ]
      _ ≤ Q.rank := rank_mul_le_right Qᴴ Q
      _ ≤ Fintype.card n := Q.rank_le_card_height
  have hQBQ : (Q * B * Qᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose Q hB
  refine hQBQ.spectralPseudoDet_eq_of_charpoly_eq_X_pow_mul hB
    (k := Fintype.card n - Fintype.card m) ?_
  calc (Q * B * Qᴴ).charpoly = (Q * (B * Qᴴ)).charpoly := by rw [Matrix.mul_assoc]
    _ = Polynomial.X ^ (Fintype.card n - Fintype.card m) * ((B * Qᴴ) * Q).charpoly :=
        charpoly_mul_comm_of_le Q (B * Qᴴ) hcard
    _ = Polynomial.X ^ (Fintype.card n - Fintype.card m) * B.charpoly := by
        rw [Matrix.mul_assoc B Qᴴ Q, hQ, Matrix.mul_one]

/-- Real isometric extension invariance: if `B : Matrix m m ℝ` is symmetric and `Q : Matrix n m ℝ`
satisfies `Qᵀ * Q = 1`, then `(Q * B * Qᵀ).spectralPseudoDet = B.spectralPseudoDet`. -/
theorem IsHermitian.spectralPseudoDet_mul_mul_transpose_eq_of_transpose_mul_self [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) {Q : Matrix n m ℝ} (hQ : Qᵀ * Q = 1) :
    (Q * B * Qᵀ).spectralPseudoDet = B.spectralPseudoDet := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hB.spectralPseudoDet_mul_mul_conjTranspose_eq_of_conjTranspose_mul_self hQ

/-- If `B : Matrix m m 𝕜` is positive definite and `Q : Matrix n m 𝕜` satisfies `Qᴴ * Q = 1`,
then `(Q * B * Qᴴ).spectralPseudoDet = RCLike.re B.det` and `0 < (Q * B * Qᴴ).spectralPseudoDet`. -/
theorem PosDef.spectralPseudoDet_mul_mul_conjTranspose_eq_re_det [DecidableEq m] {B : Matrix m m 𝕜}
    (hB : B.PosDef) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1) :
    (Q * B * Qᴴ).spectralPseudoDet = RCLike.re B.det ∧ 0 < (Q * B * Qᴴ).spectralPseudoDet := by
  rw [hB.isHermitian.spectralPseudoDet_mul_mul_conjTranspose_eq_of_conjTranspose_mul_self hQ,
    hB.spectralPseudoDet_eq_re_det]
  exact ⟨rfl, hB.posSemidef.spectralPseudoDet_pos.trans_eq hB.spectralPseudoDet_eq_re_det⟩

/-- Real specialization: if `B : Matrix m m ℝ` is positive definite and `Qᵀ * Q = 1`, then
`(Q * B * Qᵀ).spectralPseudoDet = B.det` and `0 < (Q * B * Qᵀ).spectralPseudoDet`. -/
theorem PosDef.spectralPseudoDet_mul_mul_transpose_eq_det [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.PosDef) {Q : Matrix n m ℝ} (hQ : Qᵀ * Q = 1) :
    (Q * B * Qᵀ).spectralPseudoDet = B.det ∧ 0 < (Q * B * Qᵀ).spectralPseudoDet := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hB.spectralPseudoDet_mul_mul_conjTranspose_eq_re_det hQ

private lemma mulVec_injective_of_conjTranspose_mul_self [DecidableEq m] {Q : Matrix n m 𝕜}
    (hQ : Qᴴ * Q = 1) : Function.Injective Q.mulVec := by
  intro x y hxy
  have h : (Qᴴ * Q) *ᵥ x = (Qᴴ * Q) *ᵥ y := by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [hQ, one_mulVec] using h

private lemma rank_eq_card_of_conjTranspose_mul_self [DecidableEq m] {Q : Matrix n m 𝕜}
    (hQ : Qᴴ * Q = 1) : Q.rank = Fintype.card m := by
  rw [← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj (mulVec_injective_of_conjTranspose_mul_self hQ),
    Module.finrank_fintype_fun_eq_card]

/-- If `Q : Matrix n m 𝕜` has orthonormal columns (`Qᴴ * Q = 1`) and `A : Matrix n n 𝕜` is
Hermitian with `range A ≤ range Q`, then `Q * Qᴴ * A = A`, `A * Q * Qᴴ = A`, and
`A = Q * (Qᴴ * A * Q) * Qᴴ`. -/
theorem IsHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le [DecidableEq m]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range A.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    (Q * Qᴴ) * A = A ∧ A * (Q * Qᴴ) = A ∧ A = Q * (Qᴴ * A * Q) * Qᴴ := by
  classical
  have hleft : (Q * Qᴴ) * A = A := by
    ext i j
    obtain ⟨z, hz⟩ := hrange ⟨Pi.single j 1, rfl⟩
    change Q *ᵥ z = A *ᵥ Pi.single j 1 at hz
    have hmul : (Q * Qᴴ * A) *ᵥ Pi.single j 1 = A *ᵥ Pi.single j 1 := by
      calc (Q * Qᴴ * A) *ᵥ Pi.single j 1
          = (Q * Qᴴ) *ᵥ (A *ᵥ Pi.single j 1) := by rw [← mulVec_mulVec]
        _ = (Q * Qᴴ) *ᵥ (Q *ᵥ z) := by rw [hz]
        _ = (Q * (Qᴴ * Q)) *ᵥ z := by rw [mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ z := by rw [hQ, Matrix.mul_one]
        _ = A *ᵥ Pi.single j 1 := hz
    simpa [mulVec_single_one] using congrFun hmul i
  have hright : A * (Q * Qᴴ) = A := by
    have hconj := congrArg Matrix.conjTranspose hleft
    simpa [conjTranspose_mul, hA.eq, Matrix.mul_assoc] using hconj
  refine ⟨hleft, hright, ?_⟩
  calc A = (Q * Qᴴ) * A := hleft.symm
    _ = (Q * Qᴴ) * (A * (Q * Qᴴ)) := by rw [hright]
    _ = Q * (Qᴴ * A * Q) * Qᴴ := by simp only [Matrix.mul_assoc]

/-- For a Hermitian matrix `A` and an isometric-column matrix `Q` (`Qᴴ * Q = 1`),
`range Q = range A` is equivalent to `ker Qᴴ = ker A`. -/
theorem IsHermitian.range_mulVecLin_eq_iff_ker_conjTranspose_eq [DecidableEq m]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1) :
    LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin ↔
      LinearMap.ker Qᴴ.mulVecLin = LinearMap.ker A.mulVecLin := by
  classical
  constructor
  · intro hrange
    obtain ⟨-, -, hfac⟩ :=
      hA.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrange.ge
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      conv_lhs => rw [hfac]
      simp only [Matrix.mul_assoc, ← mulVec_mulVec, hx, mulVec_zero]
    · intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      have hortho : star (Qᴴ *ᵥ x) ⬝ᵥ (Qᴴ *ᵥ x) = 0 := by
        obtain ⟨w, hw⟩ : Q *ᵥ (Qᴴ *ᵥ x) ∈ LinearMap.range A.mulVecLin := by
          rw [← hrange]; exact ⟨Qᴴ *ᵥ x, rfl⟩
        change A *ᵥ w = Q *ᵥ (Qᴴ *ᵥ x) at hw
        calc star (Qᴴ *ᵥ x) ⬝ᵥ (Qᴴ *ᵥ x)
            = (star x ᵥ* Q) ⬝ᵥ (Qᴴ *ᵥ x) := by rw [star_mulVec, conjTranspose_conjTranspose]
          _ = star x ⬝ᵥ (Q *ᵥ (Qᴴ *ᵥ x)) := (dotProduct_mulVec _ _ _).symm
          _ = star x ⬝ᵥ (A *ᵥ w) := by rw [hw]
          _ = (star x ᵥ* A) ⬝ᵥ w := dotProduct_mulVec _ _ _
          _ = star (Aᴴ *ᵥ x) ⬝ᵥ w := by rw [star_mulVec, conjTranspose_conjTranspose]
          _ = star (A *ᵥ x) ⬝ᵥ w := by rw [hA.eq]
          _ = 0 := by rw [hx, star_zero, zero_dotProduct]
      exact dotProduct_star_self_eq_zero.mp hortho
  · intro hker
    have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      let y := A *ᵥ w
      let z := y - Q *ᵥ (Qᴴ *ᵥ y)
      have hz_ker : z ∈ LinearMap.ker Qᴴ.mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        dsimp only [z]
        rw [mulVec_sub]; nth_rw 2 [mulVec_mulVec]; rw [hQ, one_mulVec, sub_self]
      have hz_A : A *ᵥ z = 0 := by
        rw [hker, LinearMap.mem_ker, mulVecLin_apply] at hz_ker; exact hz_ker
      have hzz : star z ⬝ᵥ z = 0 := by
        have hzy : star y ⬝ᵥ z = 0 := by
          calc star y ⬝ᵥ z = (star w ᵥ* Aᴴ) ⬝ᵥ z := by simp only [y, star_mulVec]
            _ = star w ⬝ᵥ (A *ᵥ z) := by rw [hA.eq]; exact (dotProduct_mulVec _ _ _).symm
            _ = 0 := by rw [hz_A, dotProduct_zero]
        have hzQ : star (Q *ᵥ (Qᴴ *ᵥ y)) ⬝ᵥ z = 0 := by
          have h0 : Qᴴ *ᵥ z = 0 := by simpa [LinearMap.mem_ker, mulVecLin_apply] using hz_ker
          calc star (Q *ᵥ (Qᴴ *ᵥ y)) ⬝ᵥ z
              = (star (Qᴴ *ᵥ y) ᵥ* Qᴴ) ⬝ᵥ z := by rw [star_mulVec]
            _ = star (Qᴴ *ᵥ y) ⬝ᵥ (Qᴴ *ᵥ z) := (dotProduct_mulVec _ _ _).symm
            _ = 0 := by rw [h0, dotProduct_zero]
        simp only [z, star_sub, sub_dotProduct, hzy, hzQ, sub_zero]
      exact ⟨Qᴴ *ᵥ y, by
        simpa [mulVecLin_apply] using (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hzz)).symm⟩
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    have hk1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hk2 := LinearMap.finrank_range_add_finrank_ker Qᴴ.mulVecLin
    rw [hker] at hk2
    have hrank : Qᴴ.rank = Q.rank := Q.rank_conjTranspose_of_field
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at hrank; omega

/-- If `A` is positive semidefinite and `Q` has orthonormal columns inside `range A`, then
`Qᴴ * A * Q` is positive definite. -/
theorem PosSemidef.posDef_conjTranspose_mul_mul_of_range_le [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    (Qᴴ * A * Q).PosDef := by
  classical
  have hpsd : (Qᴴ * A * Q).PosSemidef := hA.conjTranspose_mul_mul_same Q
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  refine (hpsd.dotProduct_mulVec_nonneg x).lt_of_ne' fun h0 ↦ hx ?_
  have hAq : star (Q *ᵥ x) ⬝ᵥ (A *ᵥ (Q *ᵥ x)) = 0 := by
    calc star (Q *ᵥ x) ⬝ᵥ (A *ᵥ (Q *ᵥ x))
        = (star x ᵥ* Qᴴ) ⬝ᵥ (A *ᵥ (Q *ᵥ x)) := by rw [star_mulVec]
      _ = star x ⬝ᵥ (Qᴴ *ᵥ (A *ᵥ (Q *ᵥ x))) := (dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ ((Qᴴ * A * Q) *ᵥ x) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := h0
  have hker : A *ᵥ (Q *ᵥ x) = 0 := hA.dotProduct_mulVec_zero_iff.mp hAq
  obtain ⟨w, hw⟩ := hrange ⟨x, rfl⟩
  change A *ᵥ w = Q *ᵥ x at hw
  have hQxx : star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by
    calc star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
        = star (A *ᵥ w) ⬝ᵥ (Q *ᵥ x) := by rw [hw]
      _ = (star w ᵥ* Aᴴ) ⬝ᵥ (Q *ᵥ x) := by rw [star_mulVec]
      _ = star w ⬝ᵥ (A *ᵥ (Q *ᵥ x)) := by
          rw [hA.isHermitian.eq]; exact (dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [hker, dotProduct_zero]
  exact mulVec_injective_of_conjTranspose_mul_self hQ
    ((dotProduct_star_self_eq_zero.mp hQxx).trans (mulVec_zero Q).symm)

/-- If `A` is positive semidefinite and `Q` has orthonormal columns spanning `range A`, then
`Qᴴ * A * Q` is positive definite. -/
theorem PosSemidef.posDef_conjTranspose_mul_mul_of_range_eq [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin) :
    (Qᴴ * A * Q).PosDef :=
  PosSemidef.posDef_conjTranspose_mul_mul_of_range_le hA hQ hrange.le

/-- **Subspace factorization of the pseudo-determinant**: for `A` positive semidefinite and `Q`
with orthonormal columns spanning `range A`, `(Qᴴ * A * Q).PosDef`,
`A.spectralPseudoDet = RCLike.re (Qᴴ * A * Q).det`, and `0 < A.spectralPseudoDet`. -/
theorem PosSemidef.spectralPseudoDet_eq_re_det_conjTranspose_mul_mul [DecidableEq m]
    {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin) :
    (Qᴴ * A * Q).PosDef ∧ A.spectralPseudoDet = RCLike.re (Qᴴ * A * Q).det ∧
      0 < A.spectralPseudoDet := by
  classical
  have hpd := PosSemidef.posDef_conjTranspose_mul_mul_of_range_eq hA hQ hrange
  obtain ⟨-, -, hfac⟩ :=
    hA.isHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrange.ge
  have hpdet : A.spectralPseudoDet = RCLike.re (Qᴴ * A * Q).det := by
    conv_lhs => rw [hfac]
    exact (hpd.spectralPseudoDet_mul_mul_conjTranspose_eq_re_det hQ).1
  exact ⟨hpd, hpdet, hA.spectralPseudoDet_pos⟩

/-- Real specialization of `PosSemidef.spectralPseudoDet_eq_re_det_conjTranspose_mul_mul`. -/
theorem PosSemidef.spectralPseudoDet_eq_det_transpose_mul_mul [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {Q : Matrix n m ℝ} (hQ : Qᵀ * Q = 1)
    (hrange : LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin) :
    (Qᵀ * A * Q).PosDef ∧ A.spectralPseudoDet = (Qᵀ * A * Q).det ∧ 0 < A.spectralPseudoDet := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    PosSemidef.spectralPseudoDet_eq_re_det_conjTranspose_mul_mul hA hQ hrange

/-- Factorization form: if `A : Matrix n n ℝ` is positive semidefinite, `Qᵀ * Q = 1`,
`Fintype.card m = A.rank`, and `A = Q * S * Qᵀ`, then `S = Qᵀ * A * Q`, `S.PosDef`,
`LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin`, and `A.spectralPseudoDet = S.det`. -/
theorem PosSemidef.spectralPseudoDet_eq_det_of_eq_mul_mul_transpose [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {Q : Matrix n m ℝ} (hQ : Qᵀ * Q = 1)
    (hcard : Fintype.card m = A.rank) {S : Matrix m m ℝ} (hAS : A = Q * S * Qᵀ) :
    S = Qᵀ * A * Q ∧ S.PosDef ∧ LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin ∧
      A.spectralPseudoDet = S.det := by
  classical
  have hS : S = Qᵀ * A * Q := by
    calc S = (Qᵀ * Q) * S * (Qᵀ * Q) := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * A * Q := by rw [hAS]; simp only [Matrix.mul_assoc]
  have hrange : LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin := by
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [hAS, Matrix.mul_assoc, Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
    · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        rank_eq_card_of_conjTranspose_mul_self (𝕜 := ℝ) hQ, hcard]
  obtain ⟨hpd, hdet, _⟩ := PosSemidef.spectralPseudoDet_eq_det_transpose_mul_mul hA hQ hrange
  rw [← hS] at hpd hdet; exact ⟨hS, hpd, hrange, hdet⟩

/-- Existence of a rank-revealing orthonormal-column basis for any positive-semidefinite matrix
`A : Matrix n n 𝕜`. -/
theorem PosSemidef.exists_orthonormal_factor {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ Q : Matrix n (Fin A.rank) 𝕜,
      Qᴴ * Q = 1 ∧
      LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin ∧
      (Qᴴ * A * Q).PosDef ∧
      A = Q * (Qᴴ * A * Q) * Qᴴ ∧
      A.spectralPseudoDet = RCLike.re (Qᴴ * A * Q).det := by
  classical
  let s : Finset n := Finset.univ.filter (fun i ↦ hA.isHermitian.eigenvalues i ≠ 0)
  have hs : s.card = A.rank := by
    rw [hA.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let e : Fin A.rank ≃ s := (Finset.equivFinOfCardEq hs).symm
  let U : Matrix n n 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Q : Matrix n (Fin A.rank) 𝕜 := U.submatrix id (fun j ↦ (e j).val)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hQ : Qᴴ * Q = 1 := by
    ext a b
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, Subtype.val_inj, e.injective.eq_iff] using
      congrFun₂ hU (e a).val (e b).val
  have hrange : LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin := by
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rintro _ ⟨v, rfl⟩
      have hspec := hA.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      let w : n → 𝕜 := Uᴴ *ᵥ v
      refine ⟨fun j ↦ (hA.isHermitian.eigenvalues (e j).val : 𝕜) * w (e j).val, ?_⟩
      change Q *ᵥ _ = A *ᵥ v
      have hUx : U *ᵥ (fun i ↦ if i ∈ s then (hA.isHermitian.eigenvalues i : 𝕜) * w i else 0) =
          A *ᵥ v := by
        conv_rhs => rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec]
        congr 1; ext i; rw [mulVec_diagonal]
        by_cases hi : i ∈ s
        · simp only [w, U, Matrix.star_eq_conjTranspose, hi, ↓reduceIte, Function.comp_apply]
        · have hi0 : hA.isHermitian.eigenvalues i = 0 := by simpa [s, Finset.mem_filter] using hi
          simp [hi, hi0]
      rw [← hUx]; ext row
      simp only [Q, mulVec, dotProduct, submatrix_apply, id_eq]; simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter (p := fun i ↦ i ∈ s) (s := Finset.univ)]
      exact Finset.sum_bij (fun j _ ↦ (e j).val)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e j).property⟩)
        (fun _ _ _ _ hab ↦ e.injective (Subtype.ext hab))
        (fun i hi ↦ ⟨e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        rank_eq_card_of_conjTranspose_mul_self (𝕜 := 𝕜) hQ, Fintype.card_fin]
  obtain ⟨-, -, hfac⟩ :=
    hA.isHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrange.ge
  obtain ⟨hpd, hpdet, -⟩ :=
    PosSemidef.spectralPseudoDet_eq_re_det_conjTranspose_mul_mul hA hQ hrange
  exact ⟨Q, hQ, hrange, hpd, hfac, hpdet⟩

/-- Real specialization of `PosSemidef.exists_orthonormal_factor`. -/
theorem PosSemidef.exists_orthonormal_factor_real {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∃ Q : Matrix n (Fin A.rank) ℝ,
      Qᵀ * Q = 1 ∧ LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin ∧
      (Qᵀ * A * Q).PosDef ∧ A = Q * (Qᵀ * A * Q) * Qᵀ ∧ A.spectralPseudoDet = (Qᵀ * A * Q).det := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hA.exists_orthonormal_factor

end SubspaceFactorization

/-! ### 4. Congruence Factorization for Semidefinite Products -/

section CongruenceFactorization

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- A positive-semidefinite matrix is positive definite if and only if its rank equals its size. -/
theorem PosSemidef.posDef_iff_rank_eq_card {M : Matrix m m 𝕜} (hM : M.PosSemidef) :
    M.PosDef ↔ M.rank = Fintype.card m := by
  classical
  refine ⟨fun h ↦ rank_of_isUnit M h.isUnit, fun hrank ↦ ?_⟩
  rw [hM.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype, ← Finset.card_univ] at hrank
  have huniv : Finset.univ.filter (fun i : m ↦ hM.isHermitian.eigenvalues i ≠ 0) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hrank.ge
  refine hM.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  have hi : i ∈ Finset.univ.filter (fun i : m ↦ hM.isHermitian.eigenvalues i ≠ 0) :=
    huniv.symm ▸ Finset.mem_univ i
  exact (hM.eigenvalues_nonneg i).lt_of_ne' (Finset.mem_filter.mp hi).2

/-- Rank preservation under a rank-revealing orthonormal basis: if `Z` is positive semidefinite
and `Q` has orthonormal columns spanning `range Z`, then `(W * Z).rank = (W * Q).rank`. -/
theorem PosSemidef.rank_mul_eq_rank_mul_of_range_eq [DecidableEq m] {q' : Type*}
    {Z : Matrix n n 𝕜} (hZ : Z.PosSemidef) {Q : Matrix n m 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin) (W : Matrix q' n 𝕜) :
    (W * Z).rank = (W * Q).rank := by
  classical
  obtain ⟨-, -, hfac⟩ :=
    hZ.isHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrange.ge
  have hS : (Qᴴ * Z * Q).PosDef := PosSemidef.posDef_conjTranspose_mul_mul_of_range_eq hZ hQ hrange
  refine le_antisymm ?_ ?_
  · calc (W * Z).rank = (W * (Q * (Qᴴ * Z * Q) * Qᴴ)).rank := by conv_lhs => rw [hfac]
      _ = ((W * Q) * ((Qᴴ * Z * Q) * Qᴴ)).rank := by simp only [Matrix.mul_assoc]
      _ ≤ (W * Q).rank := rank_mul_le_left _ _
  · calc (W * Q).rank = ((W * Q) * (Qᴴ * Z * Q)).rank :=
          (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)).symm
      _ = (W * (Q * (Qᴴ * Z * Q) * Qᴴ) * Q).rank := by
          simp only [Matrix.mul_assoc, hQ, Matrix.mul_one]
      _ = (W * Z * Q).rank := by rw [← hfac]
      _ ≤ (W * Z).rank := rank_mul_le_left _ _

/-- Equivalence `(W * Z).rank = Z.rank ↔ ker (W * Z) = ker Z`. -/
theorem PosSemidef.rank_mul_eq_rank_iff_ker_eq {q' : Type*} {Z : Matrix n n 𝕜} (_hZ : Z.PosSemidef)
    (W : Matrix q' n 𝕜) :
    (W * Z).rank = Z.rank ↔ LinearMap.ker (W * Z).mulVecLin = LinearMap.ker Z.mulVecLin := by
  have hker_le : LinearMap.ker Z.mulVecLin ≤ LinearMap.ker (W * Z).mulVecLin := by
    intro x hx; rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [← mulVec_mulVec, hx, mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (W * Z).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at h1 h2
  refine ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_le hker_le (by omega)).symm,
    fun h ↦ by rw [h] at h2; omega⟩

/-- Equivalence `(W * Z).rank = Z.rank ↔ range (Z * Wᵀ) = range Z` for real symmetric `Z`. -/
theorem PosSemidef.rank_mul_eq_rank_iff_range_mul_transpose_eq {q' : Type*} [Fintype q']
    {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) (W : Matrix q' n ℝ) :
    (W * Z).rank = Z.rank ↔
      LinearMap.range (Z * Wᵀ).mulVecLin = LinearMap.range Z.mulVecLin := by
  have hle : LinearMap.range (Z * Wᵀ).mulVecLin ≤ LinearMap.range Z.mulVecLin := by
    rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have hsym : (W * Z)ᵀ = Z * Wᵀ := by rw [transpose_mul, hZ.isHermitian.isSymm.eq]
  rw [← rank_transpose (W * Z), hsym]
  exact ⟨fun h ↦ Submodule.eq_of_le_of_finrank_le hle
      (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, h]),
    fun h ↦ by rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, h]⟩

private lemma mul_conjTranspose_mul_mul_conjTranspose_of_range_le {mA mB : Type*}
    [Fintype mA] [Fintype mB] [DecidableEq mB]
    {QA : Matrix n mA 𝕜} {QB : Matrix n mB 𝕜} (hQB : QBᴴ * QB = 1)
    (hle : LinearMap.range QA.mulVecLin ≤ LinearMap.range QB.mulVecLin) :
    (QB * QBᴴ) * (QA * QAᴴ) = QA * QAᴴ := by
  classical
  ext i j
  have hmem : (QA * QAᴴ) *ᵥ Pi.single j 1 ∈ LinearMap.range QB.mulVecLin :=
    hle (by rw [← mulVec_mulVec]; exact ⟨QAᴴ *ᵥ Pi.single j 1, rfl⟩)
  obtain ⟨z, hz⟩ := hmem
  change QB *ᵥ z = (QA * QAᴴ) *ᵥ Pi.single j 1 at hz
  have hmul : ((QB * QBᴴ) * (QA * QAᴴ)) *ᵥ Pi.single j 1 = (QA * QAᴴ) *ᵥ Pi.single j 1 := by
    calc ((QB * QBᴴ) * (QA * QAᴴ)) *ᵥ Pi.single j 1
        = (QB * QBᴴ) *ᵥ (QB *ᵥ z) := by rw [← mulVec_mulVec, hz]
      _ = (QB * (QBᴴ * QB)) *ᵥ z := by rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = (QA * QAᴴ) *ᵥ Pi.single j 1 := by rw [hQB, Matrix.mul_one, hz]
  simpa [mulVec_single_one] using congrFun hmul i

/-- The orthogonal range projector `Q * Qᴴ` depends only on `LinearMap.range Q.mulVecLin`. -/
theorem mul_conjTranspose_eq_of_range_eq {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {Q₁ : Matrix n m₁ 𝕜} {Q₂ : Matrix n m₂ 𝕜}
    (hQ₁ : Q₁ᴴ * Q₁ = 1) (hQ₂ : Q₂ᴴ * Q₂ = 1)
    (hrange : LinearMap.range Q₁.mulVecLin = LinearMap.range Q₂.mulVecLin) :
    Q₁ * Q₁ᴴ = Q₂ * Q₂ᴴ := by
  have h12 := mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ₂ hrange.le
  have h21 : (Q₁ * Q₁ᴴ) * (Q₂ * Q₂ᴴ) = Q₁ * Q₁ᴴ := by
    simpa [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose h12
  exact h21.symm.trans (mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ₁ hrange.ge)

/-- Real specialization of `mul_conjTranspose_eq_of_range_eq`. -/
theorem mul_transpose_eq_of_range_eq {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {Q₁ : Matrix n m₁ ℝ} {Q₂ : Matrix n m₂ ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hrange : LinearMap.range Q₁.mulVecLin = LinearMap.range Q₂.mulVecLin) :
    Q₁ * Q₁ᵀ = Q₂ * Q₂ᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    mul_conjTranspose_eq_of_range_eq hQ₁ hQ₂ hrange

/-- **Congruence factorization of `spectralPseudoDet` (general rectangular `W` over `𝕜`)**:
If `Z : Matrix n n 𝕜` is positive semidefinite, `Q : Matrix n m 𝕜` has orthonormal columns
spanning `range Z`, and `(W * Z).rank = Z.rank`, then `(W * Q)ᴴ * (W * Q)` is positive definite and
`(W * Z * Wᴴ).spectralPseudoDet = RCLike.re ((W * Q)ᴴ * (W * Q)).det * Z.spectralPseudoDet =
(W * (Q * Qᴴ) * Wᴴ).spectralPseudoDet * Z.spectralPseudoDet`. -/
theorem PosSemidef.spectralPseudoDet_mul_mul_conjTranspose_eq_det_mul_spectralPseudoDet
    [DecidableEq m]
    {q' : Type*} [Fintype q'] {Z : Matrix n n 𝕜} (hZ : Z.PosSemidef) {Q : Matrix n m 𝕜}
    (hQ : Qᴴ * Q = 1) (hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin)
    {W : Matrix q' n 𝕜} (hrank : (W * Z).rank = Z.rank) :
    ((W * Q)ᴴ * (W * Q)).PosDef ∧
      (W * Z * Wᴴ).spectralPseudoDet = RCLike.re ((W * Q)ᴴ * (W * Q)).det * Z.spectralPseudoDet ∧
      (W * Z * Wᴴ).spectralPseudoDet =
        (W * (Q * Qᴴ) * Wᴴ).spectralPseudoDet * Z.spectralPseudoDet := by
  classical
  obtain ⟨hS, hpdetZ, -⟩ :=
    PosSemidef.spectralPseudoDet_eq_re_det_conjTranspose_mul_mul hZ hQ hrange
  obtain ⟨-, -, hfac⟩ :=
    hZ.isHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrange.ge
  set S : Matrix m m 𝕜 := Qᴴ * Z * Q
  have hmZ : Fintype.card m = Z.rank := by
    rw [← rank_eq_card_of_conjTranspose_mul_self (𝕜 := 𝕜) hQ, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin, hrange]
  have hG_rank : ((W * Q)ᴴ * (W * Q)).rank = Fintype.card m := by
    rw [rank_conjTranspose_mul_self, ← PosSemidef.rank_mul_eq_rank_mul_of_range_eq hZ hQ hrange W,
      hrank, hmZ]
  have hG_pd : ((W * Q)ᴴ * (W * Q)).PosDef :=
    (posSemidef_conjTranspose_mul_self (W * Q)).posDef_iff_rank_eq_card.mpr hG_rank
  let R : Matrix m m 𝕜 := CFC.sqrt S
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  let B : Matrix q' m 𝕜 := W * Q * R
  have hBBH : B * Bᴴ = W * Z * Wᴴ := by
    calc B * Bᴴ = W * Q * (R * R) * Qᴴ * Wᴴ := by
          simp only [B, conjTranspose_mul, hR_herm.eq, Matrix.mul_assoc]
      _ = W * Z * Wᴴ := by rw [hR_sq]; simp only [Matrix.mul_assoc, ← hfac]
  have hBHB : Bᴴ * B = R * ((W * Q)ᴴ * (W * Q)) * R := by
    simp only [B, conjTranspose_mul, hR_herm.eq, Matrix.mul_assoc]
  have hBHB_pd : (Bᴴ * B).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (posSemidef_conjTranspose_mul_self B).isHermitian fun x hx ↦ ?_
    have hRx : R *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 : (((hR_unit.unit⁻¹ : (Matrix m m 𝕜)ˣ) : Matrix m m 𝕜) *
          (hR_unit.unit : Matrix m m 𝕜)) *ᵥ x = 0 := by
        simp only [hR_unit.unit_spec, ← mulVec_mulVec, h0, mulVec_zero]
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h1
    calc 0 < star (R *ᵥ x) ⬝ᵥ ((W * Q)ᴴ * (W * Q)) *ᵥ (R *ᵥ x) := hG_pd.dotProduct_mulVec_pos hRx
      _ = (star x ᵥ* Rᴴ) ⬝ᵥ ((W * Q)ᴴ * (W * Q)) *ᵥ (R *ᵥ x) := by rw [star_mulVec]
      _ = star x ⬝ᵥ (Bᴴ * B) *ᵥ x := by
          rw [hR_herm.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hBHB, Matrix.mul_assoc]
  have hdetBHB :
      RCLike.re (Bᴴ * B).det = RCLike.re ((W * Q)ᴴ * (W * Q)).det * Z.spectralPseudoDet := by
    have hdet_eq : (Bᴴ * B).det = ((W * Q)ᴴ * (W * Q)).det * S.det := by
      rw [hBHB, det_mul, det_mul, mul_right_comm, ← det_mul, hR_sq, mul_comm]
    have hre : (RCLike.re (Bᴴ * B).det : 𝕜) =
        ((RCLike.re ((W * Q)ᴴ * (W * Q)).det * Z.spectralPseudoDet : ℝ) : 𝕜) := by
      rw [← hBHB_pd.spectralPseudoDet_eq_re_det, hBHB_pd.coe_spectralPseudoDet_eq_det, hdet_eq,
        ← hG_pd.coe_spectralPseudoDet_eq_det, hG_pd.spectralPseudoDet_eq_re_det,
        ← hS.coe_spectralPseudoDet_eq_det, hS.spectralPseudoDet_eq_re_det]
      push_cast; rw [← hpdetZ]
    exact RCLike.ofReal_injective hre
  have hpdet1 : (W * Z * Wᴴ).spectralPseudoDet =
      RCLike.re ((W * Q)ᴴ * (W * Q)).det * Z.spectralPseudoDet := by
    rw [← hBBH, spectralPseudoDet_mul_conjTranspose_self, hBHB_pd.spectralPseudoDet_eq_re_det,
      hdetBHB]
  have hpdet2 : (W * Z * Wᴴ).spectralPseudoDet =
      (W * (Q * Qᴴ) * Wᴴ).spectralPseudoDet * Z.spectralPseudoDet := by
    have hP : W * (Q * Qᴴ) * Wᴴ = (W * Q) * (W * Q)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hpdet1, hP, spectralPseudoDet_mul_conjTranspose_self, hG_pd.spectralPseudoDet_eq_re_det]
  exact ⟨hG_pd, hpdet1, hpdet2⟩

/-- Real specialization of
`PosSemidef.spectralPseudoDet_mul_mul_conjTranspose_eq_det_mul_spectralPseudoDet`. -/
theorem PosSemidef.spectralPseudoDet_mul_mul_transpose_eq_det_mul_spectralPseudoDet [DecidableEq m]
    {q' : Type*} [Fintype q'] {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) {Q : Matrix n m ℝ}
    (hQ : Qᵀ * Q = 1) (hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin)
    {W : Matrix q' n ℝ} (hrank : (W * Z).rank = Z.rank) :
    ((W * Q)ᵀ * (W * Q)).PosDef ∧
      (W * Z * Wᵀ).spectralPseudoDet = ((W * Q)ᵀ * (W * Q)).det * Z.spectralPseudoDet ∧
      (W * Z * Wᵀ).spectralPseudoDet =
        (W * (Q * Qᵀ) * Wᵀ).spectralPseudoDet * Z.spectralPseudoDet := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hZ.spectralPseudoDet_mul_mul_conjTranspose_eq_det_mul_spectralPseudoDet hQ hrange hrank

/-- Special case where `W * Q` has orthonormal columns (`(W * Q)ᵀ * (W * Q) = 1`):
`(W * Z * Wᵀ).spectralPseudoDet = Z.spectralPseudoDet`. -/
theorem PosSemidef.spectralPseudoDet_mul_mul_transpose_eq_of_orthonormal [DecidableEq m]
    {q' : Type*} [Fintype q'] {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) {Q : Matrix n m ℝ}
    (hQ : Qᵀ * Q = 1) (hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin)
    {W : Matrix q' n ℝ} (hWQ : (W * Q)ᵀ * (W * Q) = 1) :
    (W * Z * Wᵀ).spectralPseudoDet = Z.spectralPseudoDet := by
  classical
  have hmZ : Fintype.card m = Z.rank := by
    rw [← rank_eq_card_of_conjTranspose_mul_self (𝕜 := ℝ) hQ, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin, hrange]
  have hWQr : (W * Q).rank = Fintype.card m :=
    rank_eq_card_of_conjTranspose_mul_self (𝕜 := ℝ)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hWQ)
  have hrank : (W * Z).rank = Z.rank := by
    rw [PosSemidef.rank_mul_eq_rank_mul_of_range_eq hZ hQ hrange W, hWQr, hmZ]
  have h :=
    (hZ.spectralPseudoDet_mul_mul_transpose_eq_det_mul_spectralPseudoDet hQ hrange hrank).2.1
  rwa [hWQ, det_one, one_mul] at h

/-- When `Fintype.card q' = Z.rank` and `(W * Z).rank = Z.rank`, both `W * Z * Wᵀ` and
`W * (Q * Qᵀ) * Wᵀ` are positive definite in `Matrix q' q' ℝ` and
`(W * Z * Wᵀ).det = (W * (Q * Qᵀ) * Wᵀ).det * Z.spectralPseudoDet`. -/
theorem PosSemidef.posDef_mul_mul_transpose_of_rank_eq [DecidableEq m] {q' : Type*} [Fintype q']
    [DecidableEq q'] {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) {Q : Matrix n m ℝ}
    (hQ : Qᵀ * Q = 1) (hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin)
    {W : Matrix q' n ℝ} (hq : Fintype.card q' = Z.rank) (hrank : (W * Z).rank = Z.rank) :
    (W * Z * Wᵀ).PosDef ∧
      (W * (Q * Qᵀ) * Wᵀ).PosDef ∧
      (W * Z * Wᵀ).spectralPseudoDet = (W * Z * Wᵀ).det ∧
      (W * Z * Wᵀ).det = (W * (Q * Qᵀ) * Wᵀ).det * Z.spectralPseudoDet ∧
      (W * Z * Wᵀ).det = (W * (Q * Qᵀ) * Wᵀ).spectralPseudoDet * Z.spectralPseudoDet := by
  classical
  obtain ⟨hS, -, -⟩ := PosSemidef.spectralPseudoDet_eq_det_transpose_mul_mul hZ hQ hrange
  obtain ⟨-, -, hfac⟩ :=
    hZ.isHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrange.ge
  have hfacR : Z = Q * (Qᵀ * Z * Q) * Qᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hfac
  have hWQr : (W * Q).rank = Fintype.card q' := by
    rw [← PosSemidef.rank_mul_eq_rank_mul_of_range_eq hZ hQ hrange W, hrank, hq]
  have hP_eq : W * (Q * Qᵀ) * Wᵀ = (W * Q) * (W * Q)ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have hP_pd : (W * (Q * Qᵀ) * Wᵀ).PosDef := by
    rw [hP_eq]
    have hpsd : ((W * Q) * (W * Q)ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (W * Q)
    exact hpsd.posDef_iff_rank_eq_card.mpr (by rw [rank_self_mul_transpose, hWQr])
  let R : Matrix m m ℝ := CFC.sqrt (Qᵀ * Z * Q)
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hR_sq : R * R = Qᵀ * Z * Q := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt _
  have hWZW_eq : W * Z * Wᵀ = (W * Q * R) * (W * Q * R)ᵀ := by
    conv_lhs => rw [hfacR]
    simp only [← hR_sq, transpose_mul, hR_herm.isSymm.eq, Matrix.mul_assoc]
  have hWZW_pd : (W * Z * Wᵀ).PosDef := by
    rw [hWZW_eq]
    have hpsd : ((W * Q * R) * (W * Q * R)ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (W * Q * R)
    exact hpsd.posDef_iff_rank_eq_card.mpr (by
      rw [rank_self_mul_transpose, rank_mul_eq_left_of_isUnit_det R (W * Q)
        ((isUnit_iff_isUnit_det _).mp hR_unit), hWQr])
  have hmain := hZ.spectralPseudoDet_mul_mul_transpose_eq_det_mul_spectralPseudoDet hQ hrange hrank
  refine ⟨hWZW_pd, hP_pd, hWZW_pd.spectralPseudoDet_eq_det, ?_, ?_⟩
  · rw [← hWZW_pd.spectralPseudoDet_eq_det, ← hP_pd.spectralPseudoDet_eq_det, hmain.2.2]
  · rw [← hWZW_pd.spectralPseudoDet_eq_det, hmain.2.2]

/-- Square-image congruence (`W : Matrix m n ℝ` matching `Q : Matrix n m ℝ` with
`(W * Z).rank = Z.rank`): `(W * Z * Wᵀ).PosDef` and
`(W * Z * Wᵀ).det = (W * Q).det ^ 2 * Z.spectralPseudoDet`. -/
theorem PosSemidef.det_mul_mul_transpose_eq_sq_det_mul_spectralPseudoDet [DecidableEq m]
    {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) {Q : Matrix n m ℝ} (hQ : Qᵀ * Q = 1)
    (hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin)
    {W : Matrix m n ℝ} (hrank : (W * Z).rank = Z.rank) :
    (W * Z * Wᵀ).PosDef ∧
      (W * Z * Wᵀ).spectralPseudoDet = (W * Z * Wᵀ).det ∧
      (W * Z * Wᵀ).det = (W * Q).det ^ 2 * Z.spectralPseudoDet ∧
      (W * Z * Wᵀ).det = (W * (Q * Qᵀ) * Wᵀ).det * Z.spectralPseudoDet := by
  have hmZ : Fintype.card m = Z.rank := by
    rw [← rank_eq_card_of_conjTranspose_mul_self (𝕜 := ℝ) hQ, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin, hrange]
  obtain ⟨hpd, -, hpdet, hdetP, -⟩ :=
    hZ.posDef_mul_mul_transpose_of_rank_eq hQ hrange hmZ hrank
  have hdet_sq : (W * (Q * Qᵀ) * Wᵀ).det = (W * Q).det ^ 2 := by
    rw [show W * (Q * Qᵀ) * Wᵀ = (W * Q) * (W * Q)ᵀ by simp only [transpose_mul, Matrix.mul_assoc],
      det_mul, det_transpose, sq]
  exact ⟨hpd, hpdet, hdet_sq ▸ hdetP, hdetP⟩

end CongruenceFactorization

/-! ### 5. Cauchy Interlacing Comparison -/

section CauchyInterlacing

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- For PSD `A`, `A.spectralPseudoDet` equals the product of the first `A.rank` sorted
eigenvalues `hA.isHermitian.eigenvalues₀`. -/
theorem PosSemidef.spectralPseudoDet_eq_prod_eigenvalues₀_lt_rank [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    A.spectralPseudoDet =
      ∏ i : Fin A.rank, hA.isHermitian.eigenvalues₀ (Fin.castLE A.rank_le_card_height i) := by
  rw [hA.isHermitian.spectralPseudoDet_eq_prod_eigenvalues₀]
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ hA.isHermitian.eigenvalues₀ i ≠ 0)
      = Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hA.eigenvalues₀_pos_iff i]
    exact ⟨fun hne ↦ (hA.eigenvalues₀_nonneg i).lt_of_ne' hne, ne_of_gt⟩
  rw [hfilt]
  refine (Finset.prod_bij (fun i _ ↦ Fin.castLE A.rank_le_card_height i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective A.rank_le_card_height h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- For a positive-semidefinite matrix `A` and a principal submatrix `B = A.submatrix f f` of
equal rank `B.rank = A.rank`, every positive sorted eigenvalue of `B` is at most the
corresponding sorted eigenvalue of `A`. -/
theorem PosSemidef.eigenvalues₀_submatrix_le_of_rank_eq [DecidableEq m] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (f : m ↪ n)
    (hrank : (A.submatrix f f).rank = A.rank) (i : Fin A.rank) :
    (hA.submatrix f).isHermitian.eigenvalues₀
        (Fin.castLE (hrank ▸ (A.submatrix f f).rank_le_card_height) i) ≤
      hA.isHermitian.eigenvalues₀ (Fin.castLE A.rank_le_card_height i) := by
  have hinter := hA.isHermitian.eigenvalues₀_submatrix_le f
    (Fin.castLE (hrank ▸ (A.submatrix f f).rank_le_card_height) i)
  convert hinter using 2; rw [Fin.ext_iff]; rfl

/-- **Cauchy interlacing for `Matrix.spectralPseudoDet`**: if `A` is PSD and `B = A.submatrix f f`
is a principal submatrix of equal rank (`B.rank = A.rank`), then
`B.spectralPseudoDet ≤ A.spectralPseudoDet`. -/
theorem PosSemidef.spectralPseudoDet_submatrix_le {A : Matrix n n 𝕜} (hA : A.PosSemidef) (f : m ↪ n)
    (hrank : (A.submatrix f f).rank = A.rank) :
    (A.submatrix f f).spectralPseudoDet ≤ A.spectralPseudoDet := by
  classical
  have hB : (A.submatrix f f).PosSemidef := hA.submatrix f
  rw [hB.spectralPseudoDet_eq_prod_eigenvalues₀_lt_rank,
    hA.spectralPseudoDet_eq_prod_eigenvalues₀_lt_rank]
  have hprod : ∏ i : Fin (A.submatrix f f).rank,
        hB.isHermitian.eigenvalues₀ (Fin.castLE (A.submatrix f f).rank_le_card_height i) =
      ∏ i : Fin A.rank,
        hB.isHermitian.eigenvalues₀
          (Fin.castLE (hrank ▸ (A.submatrix f f).rank_le_card_height) i) :=
    Finset.prod_bij (fun i _ ↦ Fin.cast hrank i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective hrank h)
      (fun j _ ↦ ⟨Fin.cast hrank.symm j, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  rw [hprod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hB.eigenvalues₀_nonneg _) fun i _ ↦
    hA.eigenvalues₀_submatrix_le_of_rank_eq f hrank i

end CauchyInterlacing

/-! ### 6. Minkowski-Type Superadditivity on Equal-Image Pairs -/

section MinkowskiSuperadditivity

variable {n : Type*} [Fintype n]

/-- **Minkowski superadditivity for `spectralPseudoDet` (general nonnegative combination)**: if
`A, B : Matrix n n ℝ` are positive semidefinite with common image `range A = range B` of
dimension `r = A.rank ≥ 1`, then for all `a ≥ 0` and `b ≥ 0`,
`a * A.spectralPseudoDet ^ (r : ℝ)⁻¹ + b * B.spectralPseudoDet ^ (r : ℝ)⁻¹ ≤
(a • A + b • B).spectralPseudoDet ^ (r : ℝ)⁻¹`. -/
theorem PosSemidef.spectralPseudoDet_rpow_linear_combo_ge {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hr : 1 ≤ A.rank)
    (him : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * A.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ + b * B.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ ≤
      (a • A + b • B).spectralPseudoDet ^ (A.rank : ℝ)⁻¹ := by
  classical
  have hrpos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Q, hQ, hrangeA, -, hfacA, -⟩ := hA.exists_orthonormal_factor_real
  have hrangeB : LinearMap.range Q.mulVecLin = LinearMap.range B.mulVecLin := hrangeA.trans him
  obtain ⟨hSA, hdetA, -⟩ := PosSemidef.spectralPseudoDet_eq_det_transpose_mul_mul hA hQ hrangeA
  obtain ⟨hSB, hdetB, -⟩ := PosSemidef.spectralPseudoDet_eq_det_transpose_mul_mul hB hQ hrangeB
  obtain ⟨-, -, hfacB⟩ :=
    hB.isHermitian.eq_mul_conjTranspose_mul_mul_conjTranspose_of_range_le hQ hrangeB.ge
  have hfacB' : B = Q * (Qᵀ * B * Q) * Qᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hfacB
  set SA : Matrix (Fin A.rank) (Fin A.rank) ℝ := Qᵀ * A * Q
  set SB : Matrix (Fin A.rank) (Fin A.rank) ℝ := Qᵀ * B * Q
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [zero_smul, add_zero, spectralPseudoDet_zero]
    · have hcomb : (0 : ℝ) • A + b • B = Q * (b • SB) * Qᵀ := by
        rw [zero_smul, zero_add]; conv_lhs => rw [hfacB']
        simp only [Matrix.smul_mul, Matrix.mul_smul]
      have hpdet_comb : ((0 : ℝ) • A + b • B).spectralPseudoDet = (b • SB).det := by
        rw [hcomb]; exact ((hSB.smul hb_pos).spectralPseudoDet_mul_mul_transpose_eq_det hQ).1
      rw [hpdet_comb, det_smul, Fintype.card_fin, hdetB, zero_mul, zero_add,
        Real.mul_rpow (pow_nonneg hb_pos.le _) hSB.det_pos.le,
        ← Real.rpow_natCast b A.rank, ← Real.rpow_mul hb_pos.le,
        mul_inv_cancel₀ hrpos.ne', Real.rpow_one]
  · have : Nonempty (Fin A.rank) := ⟨⟨0, by omega⟩⟩
    have hmink := Matrix.PosSemidef.det_rpow_add_det_rpow_le (hSA.posSemidef.smul ha_pos.le)
      (hSB.posSemidef.smul hb)
    simp only [Fintype.card_fin] at hmink
    have hcomb : a • A + b • B = Q * (a • SA + b • SB) * Qᵀ := by
      conv_lhs => rw [hfacA, hfacB']
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
    have hpdet_comb : (a • A + b • B).spectralPseudoDet = (a • SA + b • SB).det := by
      rw [hcomb]
      exact (((hSA.smul ha_pos).add_posSemidef
        (hSB.posSemidef.smul hb)).spectralPseudoDet_mul_mul_transpose_eq_det hQ).1
    have htermA : (a • SA).det ^ (A.rank : ℝ)⁻¹ = a * A.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ := by
      rw [det_smul, Fintype.card_fin, hdetA,
        Real.mul_rpow (pow_nonneg ha_pos.le _) hSA.det_pos.le, ← Real.rpow_natCast a A.rank,
        ← Real.rpow_mul ha_pos.le, mul_inv_cancel₀ hrpos.ne', Real.rpow_one]
    have htermB : (b • SB).det ^ (A.rank : ℝ)⁻¹ = b * B.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ := by
      rw [det_smul, Fintype.card_fin, hdetB,
        Real.mul_rpow (pow_nonneg hb _) hSB.det_pos.le, ← Real.rpow_natCast b A.rank,
        ← Real.rpow_mul hb, mul_inv_cancel₀ hrpos.ne', Real.rpow_one]
    rw [hpdet_comb, ← htermA, ← htermB]
    simpa only [one_div] using hmink

/-- **Minkowski superadditivity for `spectralPseudoDet`**: if `A, B : Matrix n n ℝ` are positive
semidefinite with common image `range A = range B` of dimension `r = A.rank ≥ 1`, then
`A.spectralPseudoDet ^ (r : ℝ)⁻¹ + B.spectralPseudoDet ^ (r : ℝ)⁻¹ ≤
(A + B).spectralPseudoDet ^ (r : ℝ)⁻¹`. -/
theorem PosSemidef.spectralPseudoDet_rpow_add_spectralPseudoDet_rpow_le {A B : Matrix n n ℝ}
    (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hr : 1 ≤ A.rank)
    (him : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) :
    A.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ + B.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ ≤
      (A + B).spectralPseudoDet ^ (A.rank : ℝ)⁻¹ := by
  simpa only [one_smul, one_mul] using
    hA.spectralPseudoDet_rpow_linear_combo_ge hB hr him zero_le_one zero_le_one

end MinkowskiSuperadditivity

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma rank_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b = 0) :
    (diagonal (![a, b] : Fin 2 → ℝ)).rank = 1 := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℝ) i ≠ 0) = {0} := by
    ext i; fin_cases i <;> simp [ha, hb]
  rw [hfilt, Finset.card_singleton]

private lemma spectralPseudoDet_diagonal_fin_two_zero {a b : ℝ} (ha : a ≠ 0) (hb : b = 0) :
    (diagonal (![a, b] : Fin 2 → ℝ)).spectralPseudoDet = a := by
  rw [spectralPseudoDet_diagonal]
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℝ) i ≠ 0) = {0} := by
    ext i; fin_cases i <;> simp [ha, hb]
  rw [hfilt, Finset.prod_singleton]; rfl

/-- Witness on `Fin 2`: `diagonal ![2, 0]` is positive semidefinite of rank `1` with
`spectralPseudoDet = 2`. -/
theorem spectralPseudoDet_diagonal_two_zero_fin_two :
    (diagonal (![2, 0] : Fin 2 → ℝ)).PosSemidef ∧
      (diagonal (![2, 0] : Fin 2 → ℝ)).rank = 1 ∧
      (diagonal (![2, 0] : Fin 2 → ℝ)).spectralPseudoDet = 2 :=
  ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    rank_diagonal_fin_two (by norm_num) rfl,
    spectralPseudoDet_diagonal_fin_two_zero (by norm_num) rfl⟩

/-- Non-diagonal rank-one witness on `Fin 2`: `vecMulVec ![1, 1] ![1, 1]` is positive semidefinite
with `spectralPseudoDet = 2`. -/
theorem spectralPseudoDet_vecMulVec_one_one_fin_two :
    (vecMulVec (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)).PosSemidef ∧
      (vecMulVec (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)).spectralPseudoDet = 2 := by
  let v : Fin 2 → ℝ := ![1, 1]
  have hpsd : (vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  have hv0 : v ≠ 0 := fun h ↦ by have := congrFun h 0; simp [v] at this
  have hpdet : (vecMulVec v v).spectralPseudoDet = 2 := by
    rw [spectralPseudoDet_vecMulVec_self hv0]; simp [v, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hpsd, hpdet⟩

/-- Sharpness witness on `Fin 2`:
`(A * B).spectralPseudoDet = A.spectralPseudoDet * B.spectralPseudoDet` fails on singular PSD
matrices (`A = diag(2, 0)`, `B = diag(0, 3)`). -/
theorem exists_spectralPseudoDet_mul_ne_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ (A * B).PosSemidef ∧
        (A * B).spectralPseudoDet ≠ A.spectralPseudoDet * B.spectralPseudoDet := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 3]
  have hAB : A * B = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBp : B.spectralPseudoDet = 3 := by
    rw [spectralPseudoDet_diagonal, show Finset.univ.filter
      (fun i : Fin 2 ↦ (![0, 3] : Fin 2 → ℝ) i ≠ 0) =
      {1} by ext i; fin_cases i <;> simp, Finset.prod_singleton]; norm_num
  refine ⟨A, B, PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, hAB ▸ PosSemidef.zero, ?_⟩
  rw [hAB, spectralPseudoDet_zero, spectralPseudoDet_diagonal_two_zero_fin_two.2.2, hBp]; norm_num

/-- Sharpness witness on `Fin 2`: `B.spectralPseudoDet ≤ A.spectralPseudoDet` fails when
`B.rank < A.rank` (`A = diag(1, 1/2)`, `B = A[{0}, {0}] = [1]`). -/
theorem exists_spectralPseudoDet_submatrix_gt_of_rank_lt_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 1 ↪ Fin 2),
      A.PosSemidef ∧ (A.submatrix f f).rank < A.rank ∧
        A.spectralPseudoDet < (A.submatrix f f).spectralPseudoDet := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 2]
  let f : Fin 1 ↪ Fin 2 := ⟨Fin.castSucc, Fin.castSucc_injective 1⟩
  have hB_eq : A.submatrix f f = diagonal (![1] : Fin 1 → ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, f]
  have hfilt2 : Finset.univ.filter (fun i : Fin 2 ↦ (![1, 1 / 2] : Fin 2 → ℝ) i ≠ 0) =
      Finset.univ := by ext i; fin_cases i <;> simp
  have hfilt1 : Finset.univ.filter (fun i : Fin 1 ↦ (![1] : Fin 1 → ℝ) i ≠ 0) =
      Finset.univ := by ext i; fin_cases i; simp
  refine ⟨A, f, PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [hB_eq, Matrix.rank_diagonal, Matrix.rank_diagonal, Fintype.card_subtype,
      Fintype.card_subtype, hfilt1, hfilt2, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; norm_num
  · rw [hB_eq, spectralPseudoDet_diagonal, spectralPseudoDet_diagonal, hfilt1, hfilt2,
      Fin.prod_univ_one, Fin.prod_univ_two]; norm_num

/-- Sharpness witness on `Fin 2`: Minkowski superadditivity fails without the equal-image
hypothesis (`A = diag(1, 0)`, `B = diag(0, 1)`, `r = 1`). -/
theorem exists_not_spectralPseudoDet_rpow_add_le_of_range_ne_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.rank = 1 ∧ B.rank = 1 ∧
        LinearMap.range A.mulVecLin ≠ LinearMap.range B.mulVecLin ∧
        (A + B).spectralPseudoDet ^ (A.rank : ℝ)⁻¹ <
          A.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ + B.spectralPseudoDet ^ (A.rank : ℝ)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  have hArank : A.rank = 1 := rank_diagonal_fin_two one_ne_zero rfl
  have hBrank : B.rank = 1 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype, show Finset.univ.filter
      (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i ≠ 0) = {1} by ext i; fin_cases i <;> simp,
      Finset.card_singleton]
  have him : LinearMap.range A.mulVecLin ≠ LinearMap.range B.mulVecLin := by
    intro heq
    obtain ⟨v, hv⟩ := show (Pi.single 0 1 : Fin 2 → ℝ) ∈ LinearMap.range B.mulVecLin by
      rw [← heq]; exact ⟨Pi.single 0 1, by ext i; fin_cases i <;> simp [A, mulVec, dotProduct]⟩
    have h0 := congrFun hv 0; simp [B, mulVec, dotProduct] at h0
  have hadd : A + B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hBp : B.spectralPseudoDet = 1 := by
    rw [spectralPseudoDet_diagonal, show Finset.univ.filter
      (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i ≠ 0) =
      {1} by ext i; fin_cases i <;> simp, Finset.prod_singleton]; norm_num
  refine ⟨A, B, PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, hArank, hBrank, him, ?_⟩
  rw [hadd, spectralPseudoDet_one, spectralPseudoDet_diagonal_fin_two_zero one_ne_zero rfl,
    hBp, hArank]; norm_num

/-- Positive congruence witness on `Fin 3` / `Fin 2 × Fin 3`:
`Z = diag(2, 3, 0)`, `Q = [e₀, e₁]`, and `W = [[1, 1, 0], [0, 2, 1]]` satisfy `Z.PosSemidef`,
`Z.rank = 2`, `(W * Z).rank = 2`, `(W * Z * Wᵀ).PosDef`, and
`(W * Z * Wᵀ).spectralPseudoDet = (W * Q).det ^ 2 * Z.spectralPseudoDet =
(W * (Q * Qᵀ) * Wᵀ).spectralPseudoDet * Z.spectralPseudoDet = 24`. -/
theorem exists_spectralPseudoDet_congruence_fin_three :
    ∃ (Z : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 2) ℝ)
      (W : Matrix (Fin 2) (Fin 3) ℝ),
      Z.PosSemidef ∧ Qᵀ * Q = 1 ∧ LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin ∧
        Z.rank = 2 ∧ (W * Z).rank = 2 ∧ (W * Z * Wᵀ).PosDef ∧
        (W * Z * Wᵀ).spectralPseudoDet = 24 ∧
        (W * Q).det ^ 2 * Z.spectralPseudoDet = 24 ∧
        (W * (Q * Qᵀ) * Wᵀ).spectralPseudoDet * Z.spectralPseudoDet = 24 := by
  let Z : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, 3, 0]
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let W : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 2 then 0 else 1) else (if j = 0 then 0 else if j = 1 then 2 else 1)
  have hZ : Z.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hfilt3 : Finset.univ.filter (fun i : Fin 3 ↦ (![2, 3, 0] : Fin 3 → ℝ) i ≠ 0) =
      {0, 1} := by ext i; fin_cases i <;> simp
  have hZ_rank : Z.rank = 2 := by rw [Matrix.rank_diagonal, Fintype.card_subtype, hfilt3]; decide
  have hrange : LinearMap.range Q.mulVecLin = LinearMap.range Z.mulVecLin := by
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun j ↦ (if j = 0 then 2 * v 0 else 3 * v 1), ?_⟩
      ext i; fin_cases i <;> simp [Z, Q, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    · have hQ_rank : Q.rank = 2 :=
        (rank_eq_card_of_conjTranspose_mul_self (𝕜 := ℝ) hQ).trans (Fintype.card_fin 2)
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hQ_rank, hZ_rank]
  have hWQ : W * Q = Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then 0 else 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hWQ_det : (W * Q).det = 2 := by rw [hWQ, det_fin_two]; norm_num
  have hWQ_ne : (W * Q).det ≠ 0 := by rw [hWQ_det]; norm_num
  have hWQ_rank : (W * Q).rank = 2 :=
    (rank_of_det_ne_zero hWQ_ne).trans (Fintype.card_fin 2)
  have hWZ_rank : (W * Z).rank = 2 :=
    (hZ.rank_mul_eq_rank_mul_of_range_eq hQ hrange W).trans hWQ_rank
  have hZp : Z.spectralPseudoDet = 6 := by
    rw [spectralPseudoDet_diagonal, hfilt3, Finset.prod_pair (by decide)]; norm_num
  obtain ⟨hpd, hpdet, hsq, _⟩ := hZ.det_mul_mul_transpose_eq_sq_det_mul_spectralPseudoDet hQ hrange
    (hWZ_rank.trans hZ_rank.symm)
  have hmain := (hZ.spectralPseudoDet_mul_mul_transpose_eq_det_mul_spectralPseudoDet hQ hrange
    (hWZ_rank.trans hZ_rank.symm)).2.2
  have h1 : (W * Z * Wᵀ).spectralPseudoDet = 24 := by rw [hpdet, hsq, hWQ_det, hZp]; norm_num
  exact ⟨Z, Q, W, hZ, hQ, hrange, hZ_rank, hWZ_rank, hpd, h1, by rw [hWQ_det, hZp]; norm_num,
    by rw [← hmain, h1]⟩

end Witnesses

end Matrix
