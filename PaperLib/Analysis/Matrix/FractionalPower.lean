/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralFunction
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Fractional Powers of Real Symmetric Positive Semidefinite Matrices

Spectral fractional powers $A^s$ ($s \in \mathbb{R}$) of real symmetric matrices with $0^s := 0$
for every $s \in \mathbb{R}$ (so $A^0$ is the orthogonal projection onto $\mathrm{range}(A)$),
projection shift identities $A^s = (A + P)^s - P$, $C^0$/$C^k$ regularity on positive definite and
fixed-kernel families, and spectral variance and $L^2$-to-$L^1$ diagonal dominance inequalities.

## Main declarations

- `Matrix.posSemidefRpow`, `Matrix.posSemidefRpow_def`, `Matrix.isHermitian_posSemidefRpow`,
  `Matrix.isSymm_posSemidefRpow`, `Matrix.IsHermitian.posSemidefRpow_eq`,
  `Matrix.posSemidefRpow_mulVec_eigenvectorBasis`, `Matrix.posSemidefRpow_apply`,
  `Matrix.dotProduct_posSemidefRpow_mulVec`.
- `Matrix.posSemidefRpow_eq_rpow_of_posDef`, `Matrix.posSemidefRpow_posSemidef`,
  `Matrix.posSemidefRpow_posDef`, `Matrix.posSemidefRpow_mul_posSemidefRpow`,
  `Matrix.posSemidefRpow_one`, `Matrix.posSemidefRpow_zero`,
  `Matrix.toEuclideanLin_posSemidefRpow_zero`, `Matrix.posSemidefRpow_zero_of_posDef`,
  `Matrix.posSemidefRpow_zero_mulVec_of_ortho_ker`, `Matrix.posSemidefRpow_mulVec_eq_zero_iff`,
  `Matrix.rank_posSemidefRpow`,
  `Matrix.exists_pos_le_dotProduct_posSemidefRpow_mulVec_of_ortho_ker`.
- `Matrix.posSemidefRpow_add_proj_eq`, `Matrix.posDef_add_proj`, `Matrix.constProj`,
  `Matrix.constProj_def`, `Matrix.constProj_apply`, `Matrix.isSymm_constProj`,
  `Matrix.constProj_mul_constProj`, `Matrix.constProj_mulVec`,
  `Matrix.mul_constProj_eq_zero_of_mulVec_one`, `Matrix.posDef_add_constProj`,
  `Matrix.posSemidefRpow_add_constProj_eq`.
- `Matrix.continuousOn_posSemidefRpow_posDef`, `Matrix.contDiffOn_posSemidefRpow_posDef`,
  `Matrix.contDiffOn_posSemidefRpow_selfAdjoint_posDef`,
  `Matrix.hasFDerivAt_posSemidefRpow_of_posDef`, `Matrix.contDiffOn_posSemidefRpow_comp_posDef`,
  `Matrix.continuousOn_posSemidefRpow_of_fixedKernelProj`,
  `Matrix.contDiffOn_posSemidefRpow_of_fixedKernelProj`,
  `Matrix.continuousOn_posSemidefRpow_of_ker_const`,
  `Matrix.contDiffOn_posSemidefRpow_of_ker_const`,
  `Matrix.contDiffOn_posSemidefRpow_apply_of_posDef`,
  `Matrix.contDiffOn_posSemidefRpow_apply_of_fixedKernelProj`,
  `Matrix.contDiffOn_posSemidefRpow_apply_of_ker_const`,
  `Matrix.contDiffOn_posSemidefRpow_mulVec_of_posDef`,
  `Matrix.contDiffOn_posSemidefRpow_mulVec_of_fixedKernelProj`,
  `Matrix.contDiffOn_posSemidefRpow_mulVec_of_ker_const`.
- `Matrix.spectralVarianceConst`, `Matrix.spectralVarianceConst_def`,
  `Matrix.spectralVarianceConst_pos`, `Matrix.sum_offDiag_sq_posSemidefRpow_div_sq_diag_le`,
  `Matrix.abs_posSemidefRpow_apply_le_of_diag_dominance`,
  `Matrix.sum_offDiag_abs_posSemidefRpow_le_of_diag_dominance`,
  `Matrix.mul_sum_offDiag_abs_le_diag_posSemidefRpow`,
  `Matrix.mulVec_apply_pos_of_diag_dominance`.
- `Matrix.exists_singular_posSemidefRpow_witness`, `Matrix.exists_posDef_posSemidefRpow_witness`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace MatrixOrder

namespace Matrix

/-! ### Private Scalar Helpers -/

private lemma zeroRpow_nonneg {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    0 ≤ (if x = 0 then (0 : ℝ) else x ^ s) := by
  split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg hx s]

private lemma zeroRpow_pos {x : ℝ} (hx : 0 < x) (s : ℝ) :
    0 < (if x = 0 then (0 : ℝ) else x ^ s) := by simp [hx.ne', Real.rpow_pos_of_pos hx s]

private lemma zeroRpow_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    (if x = 0 then (0 : ℝ) else x ^ s) = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hne; exact (zeroRpow_pos (lt_of_le_of_ne hx (Ne.symm hne)) s).ne' h,
    fun h ↦ by simp [h]⟩

private lemma zeroRpow_add {x : ℝ} (hx : 0 ≤ x) (s t : ℝ) :
    (if x = 0 then (0 : ℝ) else x ^ (s + t)) =
      (if x = 0 then (0 : ℝ) else x ^ s) * (if x = 0 then (0 : ℝ) else x ^ t) := by
  rcases eq_or_lt_of_le hx with rfl | hpos <;> [simp; simp [hpos.ne', Real.rpow_add hpos]]

private lemma rpow_le_max_of_mem_Icc {a₃ a₄ x : ℝ} (ha₃ : 0 < a₃) (hx : x ∈ Set.Icc a₃ a₄)
    (p : ℝ) : x ^ p ≤ max (a₃ ^ p) (a₄ ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (lt_of_lt_of_le ha₃ hx.1).le hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha₃ hx.1 hp).trans (le_max_left _ _)

private lemma min_le_rpow_of_mem_Icc {a₃ a₄ x : ℝ} (ha₃ : 0 < a₃) (hx : x ∈ Set.Icc a₃ a₄)
    (p : ℝ) : min (a₃ ^ p) (a₄ ^ p) ≤ x ^ p := by
  rcases le_total 0 p with hp | hp
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha₃.le hx.1 hp)
  · exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha₃ hx.1) hx.2 hp)

private lemma abs_rpow_sub_rpow_le {a₃ a₄ u v : ℝ} (ha₃ : 0 < a₃) (hu : u ∈ Set.Icc a₃ a₄)
    (hv : v ∈ Set.Icc a₃ a₄) (s : ℝ) :
    |u ^ s - v ^ s| ≤ |s| * max (a₃ ^ (s - 1)) (a₄ ^ (s - 1)) * |u - v| := by
  have hderiv : ∀ x ∈ Set.Icc a₃ a₄,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ s) (s * x ^ (s - 1)) (Set.Icc a₃ a₄) x := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha₃ hx.1).ne')).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc a₃ a₄,
      ‖s * x ^ (s - 1)‖ ≤ |s| * max (a₃ ^ (s - 1)) (a₄ ^ (s - 1)) := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha₃ hx.1) _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc ha₃ hx (s - 1)) (abs_nonneg s)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a₃ a₄).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hv hu

private lemma sum_sq_mul_div_sq_sum_sub_one_eq {ι : Type*} [Fintype ι] {a w : ι → ℝ}
    (hw : ∑ j, w j = 1) (ha : ∑ j, a j * w j ≠ 0) :
    (∑ j, a j ^ 2 * w j) / (∑ j, a j * w j) ^ 2 - 1 =
      (∑ j, ∑ k, (a j - a k) ^ 2 * w j * w k) / (2 * (∑ j, a j * w j) ^ 2) := by
  have hlag : 2 * ((∑ j, a j ^ 2 * w j) * (∑ j, w j) - (∑ j, a j * w j) ^ 2) =
      ∑ j, ∑ k, (a j - a k) ^ 2 * w j * w k := by
    simp_rw [show ∀ j k, (a j - a k) ^ 2 * w j * w k =
      (a j ^ 2 * w j) * w k + w j * (a k ^ 2 * w k) - 2 * ((a j * w j) * (a k * w k)) by
        intro _ _; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hw, mul_one] at hlag; rw [div_sub_one (pow_ne_zero 2 ha), ← hlag]; ring

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (S : Finset ι) {b : ι → ℝ}
    (hb : ∀ j ∈ S, 0 ≤ b j) : ∑ j ∈ S, b j ^ 2 ≤ (∑ j ∈ S, b j) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ b a := hb a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ j ∈ s, b j := Finset.sum_nonneg fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have ih' := ih fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    nlinarith

/-! ### Section 1: Spectral Fractional Power and Algebraic Properties -/

section Basic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The spectral fractional power $A^s$ ($s \in \mathbb{R}$) of a real matrix `A`, defined via the
real continuous functional calculus with the zero convention $0^s := 0$ for every $s \in \mathbb{R}$
(including $s = 0$, so that `posSemidefRpow 0 A` is the orthogonal projection onto
$\mathrm{range}(A)$ for symmetric `A`). For non-symmetric `A`, it takes the value `0`. -/
def posSemidefRpow (s : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun x : ℝ ↦ if x = 0 then 0 else x ^ s) A

@[simp]
theorem posSemidefRpow_def (s : ℝ) (A : Matrix ι ι ℝ) :
    posSemidefRpow s A = cfc (fun x : ℝ ↦ if x = 0 then 0 else x ^ s) A := rfl

/-- For every real matrix `A` and exponent `s`, `posSemidefRpow s A` is Hermitian. -/
theorem isHermitian_posSemidefRpow (s : ℝ) (A : Matrix ι ι ℝ) :
    (posSemidefRpow s A).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ A)

/-- For every real matrix `A` and exponent `s`, `posSemidefRpow s A` is symmetric. -/
theorem isSymm_posSemidefRpow (s : ℝ) (A : Matrix ι ι ℝ) :
    (posSemidefRpow s A).IsSymm :=
  (isHermitian_posSemidefRpow s A).isSymm

/-- For every exponent `s : ℝ` (including `s = 0`), `posSemidefRpow s 0 = 0`. -/
theorem posSemidefRpow_zero_matrix (s : ℝ) :
    posSemidefRpow s (0 : Matrix ι ι ℝ) = 0 := by simp [posSemidefRpow_def]

/-- For every exponent `s : ℝ`, `posSemidefRpow s 1 = 1`. -/
theorem posSemidefRpow_one_matrix (s : ℝ) :
    posSemidefRpow s (1 : Matrix ι ι ℝ) = 1 := by simp [posSemidefRpow_def]

/-- Spectral decomposition of `posSemidefRpow s A` for a Hermitian (symmetric) real matrix `A`. -/
theorem IsHermitian.posSemidefRpow_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (s : ℝ) :
    posSemidefRpow s A =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i ↦ if hA.eigenvalues i = 0 then 0 else hA.eigenvalues i ^ s) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℝ) := by
  rw [posSemidefRpow_def, hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl

/-- Action of `posSemidefRpow s A` on the orthonormal eigenvector basis of a symmetric real
matrix `A`. -/
theorem posSemidefRpow_mulVec_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (s : ℝ) (i : ι) :
    posSemidefRpow s A *ᵥ (hA.eigenvectorBasis i : ι → ℝ) =
      (if hA.eigenvalues i = 0 then 0 else hA.eigenvalues i ^ s) •
        (hA.eigenvectorBasis i : ι → ℝ) := by
  rw [hA.posSemidefRpow_eq s, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    hA.star_eigenvectorUnitary_mulVec i, diagonal_mulVec_single, mul_one, mulVec_single,
    hA.eigenvectorUnitary_col_eq i]
  ext j; simp [mul_comm]

/-- Entrywise spectral expansion of `posSemidefRpow s A` for a symmetric real matrix `A`. -/
theorem posSemidefRpow_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (s : ℝ) (i j : ι) :
    posSemidefRpow s A i j =
      ∑ k, (if hA.eigenvalues k = 0 then 0 else hA.eigenvalues k ^ s) *
        hA.eigenvectorUnitary i k * hA.eigenvectorUnitary j k := by
  rw [hA.posSemidefRpow_eq s, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_apply]
  ring

/-- Spectral quadratic form expansion of `posSemidefRpow s A` for a symmetric real matrix `A`:
$x^T A^s x = \sum_i \lambda_i^s ((U^* x)_i)^2$. -/
theorem dotProduct_posSemidefRpow_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (s : ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (posSemidefRpow s A *ᵥ x) =
      ∑ i, (if hA.eigenvalues i = 0 then 0 else hA.eigenvalues i ^ s) *
        ((star (hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i) ^ 2 := by
  rw [hA.posSemidefRpow_eq s]
  set U : Matrix ι ι ℝ := ↑hA.eigenvectorUnitary
  set d : ι → ℝ := fun i ↦ if hA.eigenvalues i = 0 then 0 else hA.eigenvalues i ^ s
  have hvec : x ᵥ* U = star U *ᵥ x := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← vecMul_transpose,
      transpose_transpose]
  calc x ⬝ᵥ ((U * diagonal d * star U) *ᵥ x)
      = (star U *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (star U *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hvec, ← mulVec_mulVec]
    _ = ∑ i, d i * ((star U *ᵥ x) i) ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, sq]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On positive definite real matrices, `posSemidefRpow s A` agrees with the Mathlib/TauCeti
continuous-functional-calculus power `A ^ s`. -/
theorem posSemidefRpow_eq_rpow_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) (s : ℝ) :
    posSemidefRpow s A = A ^ s := by
  rw [posSemidefRpow_def, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg]
  refine cfc_congr fun x hx ↦ ?_
  have hx_pos : 0 < x := (isStrictlyPositive_iff_posDef.mpr hA).spectrum_pos hx
  simp [hx_pos.ne']

/-- If `A` is positive semidefinite, then `posSemidefRpow s A` is positive semidefinite for every
`s : ℝ`. -/
theorem posSemidefRpow_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ℝ) :
    (posSemidefRpow s A).PosSemidef := by
  rw [hA.isHermitian.posSemidefRpow_eq s,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]
  exact PosSemidef.diagonal fun i ↦ zeroRpow_nonneg (hA.eigenvalues_nonneg i) s

/-- If `A` is positive definite, then `posSemidefRpow s A` is positive definite for every
`s : ℝ`. -/
theorem posSemidefRpow_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) (s : ℝ) :
    (posSemidefRpow s A).PosDef := by
  rw [hA.isHermitian.posSemidefRpow_eq s,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe]
  exact PosDef.diagonal fun i ↦ zeroRpow_pos (hA.eigenvalues_pos i) s

/-- Semigroup law for fractional powers of positive semidefinite real matrices:
`posSemidefRpow s A * posSemidefRpow t A = posSemidefRpow (s + t) A` for all `s, t : ℝ`. -/
theorem posSemidefRpow_mul_posSemidefRpow {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s t : ℝ) :
    posSemidefRpow s A * posSemidefRpow t A = posSemidefRpow (s + t) A := by
  rw [posSemidefRpow_def, posSemidefRpow_def, posSemidefRpow_def,
    ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun _ hx ↦ (zeroRpow_add (spectrum_nonneg_of_nonneg hA.nonneg hx) s t).symm

/-- For any symmetric (Hermitian) real matrix `A`, `posSemidefRpow 1 A = A`. -/
theorem posSemidefRpow_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posSemidefRpow 1 A = A := by
  rw [posSemidefRpow_def]
  have hcongr : cfc (fun x : ℝ ↦ if x = 0 then 0 else x ^ (1 : ℝ)) A = cfc (fun x : ℝ ↦ x) A :=
    cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
  rw [hcongr, cfc_id' ℝ A hA.isSelfAdjoint]

/-- For any real matrix `A`, `posSemidefRpow 0 A` is the spectral indicator of `{0}ᶜ` (the
orthogonal projection onto $\mathrm{range}(A)$ when `A` is symmetric). -/
theorem posSemidefRpow_zero (A : Matrix ι ι ℝ) :
    posSemidefRpow 0 A = cfc (({(0 : ℝ)}ᶜ : Set ℝ).indicator 1) A := by
  rw [posSemidefRpow_def]
  exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]

/-- For a symmetric real matrix `A`, `posSemidefRpow 0 A` represents the orthogonal projection onto
`LinearMap.range A.toEuclideanLin`. -/
theorem toEuclideanLin_posSemidefRpow_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (posSemidefRpow 0 A).toEuclideanLin = (LinearMap.range A.toEuclideanLin).starProjection := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hP_herm : (posSemidefRpow 0 A).IsHermitian := isHermitian_posSemidefRpow 0 A
  have hP_idem : posSemidefRpow 0 A * posSemidefRpow 0 A = posSemidefRpow 0 A := by
    rw [posSemidefRpow_def, ← cfc_mul _ _ A (hcont _) (hcont _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
  have hP_mul_A : posSemidefRpow 0 A * A = A := by
    rw [posSemidefRpow_def, hA.cfc_mul]
    have hcongr : cfc (fun x : ℝ ↦ (if x = 0 then 0 else x ^ (0 : ℝ)) * x) A =
        cfc (fun x : ℝ ↦ x) A := cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
    rw [hcongr, cfc_id' ℝ A hA.isSelfAdjoint]
  have hP_eq_A_mul : posSemidefRpow 0 A = A * cfc (fun x : ℝ ↦ x⁻¹) A := by
    rw [posSemidefRpow_def, hA.mul_cfc]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx, mul_inv_cancel₀]
  have hproj : (posSemidefRpow 0 A).toEuclideanLin.IsSymmetricProjection :=
    ⟨by change (posSemidefRpow 0 A).toEuclideanLin ∘ₗ (posSemidefRpow 0 A).toEuclideanLin = _
        rw [← toLpLin_mul_same, hP_idem], isSymmetric_toEuclideanLin_iff.mpr hP_herm⟩
  have hrange : LinearMap.range (posSemidefRpow 0 A).toEuclideanLin =
      LinearMap.range A.toEuclideanLin := by
    refine le_antisymm
      (by rw [hP_eq_A_mul, toLpLin_mul_same]; exact LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨A.toEuclideanLin x, ?_⟩
    change ((posSemidefRpow 0 A).toEuclideanLin ∘ₗ A.toEuclideanLin) x = _
    rw [← toLpLin_mul_same, hP_mul_A]
  exact hproj.ext (Submodule.isSymmetricProjection_starProjection _) (by simpa using hrange)

/-- For a positive definite real matrix `A`, `posSemidefRpow 0 A = 1`. -/
theorem posSemidefRpow_zero_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    posSemidefRpow 0 A = 1 := by
  rw [posSemidefRpow_eq_rpow_of_posDef hA 0, CFC.rpow_zero (ha := hA.posSemidef.nonneg)]

private lemma star_eigenvectorUnitary_mulVec_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ι → ℝ) (i : ι) :
    (star (hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i = ⇑(hA.eigenvectorBasis i) ⬝ᵥ x := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  change (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ i ⬝ᵥ x = ⇑(hA.eigenvectorBasis i) ⬝ᵥ x
  rw [hA.eigenvectorUnitary_transpose_apply i]

private lemma eig_diag_mulVec_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (d x : ι → ℝ) :
    ((hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d *
        star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ x = 0 ↔
      ∀ i, d i * (star (hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i = 0 := by
  set U : Matrix ι ι ℝ := ↑hA.eigenvectorUnitary
  have hSU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  constructor
  · intro hx i
    have hx' : diagonal d *ᵥ (star U *ᵥ x) = 0 := by
      have h1 := congrArg (star U *ᵥ ·) hx
      rw [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSU,
        one_mul, ← mulVec_mulVec] at h1
      exact h1
    simpa [mulVec_diagonal] using congrFun hx' i
  · intro h
    have hx' : diagonal d *ᵥ (star U *ᵥ x) = 0 := by ext i; simpa [mulVec_diagonal] using h i
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hx', mulVec_zero]

/-- For a symmetric real matrix `A` and any vector `x` orthogonal to $\ker(A)$,
`posSemidefRpow 0 A *ᵥ x = x`. -/
theorem posSemidefRpow_zero_mulVec_of_ortho_ker {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {x : ι → ℝ} (hx : ∀ v, A *ᵥ v = 0 → v ⬝ᵥ x = 0) :
    posSemidefRpow 0 A *ᵥ x = x := by
  rw [hA.posSemidefRpow_eq 0]
  set U : Matrix ι ι ℝ := ↑hA.eigenvectorUnitary
  have hdiag : diagonal
      (fun i ↦ if hA.eigenvalues i = 0 then (0 : ℝ) else hA.eigenvalues i ^ (0 : ℝ))
      *ᵥ (star U *ᵥ x) = star U *ᵥ x := by
    ext i; rw [mulVec_diagonal]
    by_cases hi : hA.eigenvalues i = 0
    · have hcoord : (star U *ᵥ x) i = 0 := by
        rw [star_eigenvectorUnitary_mulVec_apply]
        exact hx _ (by rw [hA.mulVec_eigenvectorBasis i, hi, zero_smul])
      simp [hi, hcoord]
    · simp [hi]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hdiag, mulVec_mulVec,
    Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop, one_mulVec]

/-- Kernel preservation: for a positive semidefinite real matrix `A` and any `s : ℝ`,
`posSemidefRpow s A *ᵥ x = 0 ↔ A *ᵥ x = 0`. -/
theorem posSemidefRpow_mulVec_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ℝ)
    (x : ι → ℝ) :
    posSemidefRpow s A *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  conv_rhs => rw [← posSemidefRpow_one hA.isHermitian]
  rw [hA.isHermitian.posSemidefRpow_eq s, hA.isHermitian.posSemidefRpow_eq 1,
    eig_diag_mulVec_eq_zero_iff, eig_diag_mulVec_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mul_eq_zero, mul_eq_zero, zeroRpow_eq_zero_iff (hA.eigenvalues_nonneg i) s,
    zeroRpow_eq_zero_iff (hA.eigenvalues_nonneg i) 1]

/-- Rank preservation: for a positive semidefinite real matrix `A` and any `s : ℝ`,
`(posSemidefRpow s A).rank = A.rank`. -/
theorem rank_posSemidefRpow {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ℝ) :
    (posSemidefRpow s A).rank = A.rank := by
  have hdiag : (posSemidefRpow s A).rank =
      (diagonal (fun i ↦ if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else
        hA.isHermitian.eigenvalues i ^ s)).rank := by
    conv_lhs => rw [hA.isHermitian.posSemidefRpow_eq s, ← Unitary.coe_star]
    simp [-isUnit_iff_ne_zero, -Unitary.coe_star, rank_diagonal]
  rw [hdiag, hA.isHermitian.rank_eq_rank_diagonal, rank_diagonal, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦
    (zeroRpow_eq_zero_iff (hA.eigenvalues_nonneg i) s).not)

/-- Rayleigh lower bound on $(\ker A)^\perp$: for any positive semidefinite real matrix `A` and
exponent `s : ℝ`, there exists `μ > 0` such that `μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (posSemidefRpow s A *ᵥ x)`
for all `x` orthogonal to $\ker(A)$. -/
theorem exists_pos_le_dotProduct_posSemidefRpow_mulVec_of_ortho_ker {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (s : ℝ) :
    ∃ μ > 0, ∀ x : ι → ℝ, (∀ v, A *ᵥ v = 0 → v ⬝ᵥ x = 0) →
      μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (posSemidefRpow s A *ᵥ x) := by
  have hparseval (x : ι → ℝ) :
      x ⬝ᵥ x = ∑ i, ((star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i) ^ 2 := by
    set U : Matrix ι ι ℝ := ↑hA.isHermitian.eigenvectorUnitary
    have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.prop
    have hvec : x ᵥ* U = star U *ᵥ x := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← vecMul_transpose,
        transpose_transpose]
    calc x ⬝ᵥ x = x ⬝ᵥ ((U * star U) *ᵥ x) := by rw [hU, one_mulVec]
      _ = (star U *ᵥ x) ⬝ᵥ (star U *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec, hvec]
      _ = ∑ i, ((star U *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
  let S := Finset.univ.filter fun i : ι ↦ hA.isHermitian.eigenvalues i ≠ 0
  have hbound_of {μ : ℝ} (hμ : ∀ i, hA.isHermitian.eigenvalues i ≠ 0 →
      μ ≤ if hA.isHermitian.eigenvalues i = 0 then 0 else hA.isHermitian.eigenvalues i ^ s)
      (x : ι → ℝ) (hx : ∀ v, A *ᵥ v = 0 → v ⬝ᵥ x = 0) :
      μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (posSemidefRpow s A *ᵥ x) := by
    rw [hparseval x, dotProduct_posSemidefRpow_mulVec hA.isHermitian s x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : hA.isHermitian.eigenvalues i = 0
    · have hcoord : (star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i = 0 := by
        rw [star_eigenvectorUnitary_mulVec_apply]
        exact hx _ (by rw [hA.isHermitian.mulVec_eigenvectorBasis i, hi, zero_smul])
      simp [hcoord]
    · exact mul_le_mul_of_nonneg_right (hμ i hi) (sq_nonneg _)
  by_cases hS : S.Nonempty
  · let μ := S.inf' hS fun i ↦
      if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else hA.isHermitian.eigenvalues i ^ s
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      exact fun i hi ↦ zeroRpow_pos
        (lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Finset.mem_filter.mp hi).2.symm) s
    exact ⟨μ, hμ_pos, fun x hx ↦ hbound_of (fun i hi ↦
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) x hx⟩
  · refine ⟨1, zero_lt_one, fun x hx ↦ hbound_of (fun i hi ↦ ?_) x hx⟩
    exfalso; rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact Finset.notMem_empty i (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-! ### Section 2: Orthogonal Projection Shift Identity and Constant Projection -/

/-- **Orthogonal projection shift identity.** If `A` is symmetric and `P` is a symmetric idempotent
(`Pᵀ = P`, `P * P = P`) satisfying `A * P = 0`, then for every real exponent `s : ℝ`,
`posSemidefRpow s A = posSemidefRpow s (A + P) - P`. -/
theorem posSemidefRpow_add_proj_eq {A P : Matrix ι ι ℝ} (hA : A.IsSymm) (hP_symm : P.IsSymm)
    (hP_idem : P * P = P) (hAP : A * P = 0) (s : ℝ) :
    posSemidefRpow s A = posSemidefRpow s (A + P) - P := by
  have hPA : P * A = 0 := by
    have h := congrArg Matrix.transpose hAP
    rwa [transpose_mul, transpose_zero, hA.eq, hP_symm.eq] at h
  have hA_h : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hAP_h : (A + P).IsHermitian := hA_h.add (isHermitian_iff_isSymm.mpr hP_symm)
  have hint1 : (A + P) * (1 - P) = (1 - P) * A := by
    rw [add_mul, mul_sub, mul_sub, mul_one, mul_one, hAP, hP_idem, sub_zero, sub_self, add_zero,
      sub_mul, one_mul, hPA, sub_zero]
  have hint2 : (A + P) * P = P * 1 := by rw [add_mul, hAP, zero_add, hP_idem, mul_one]
  have hint3 : A * P = P * 0 := by rw [hAP, mul_zero]
  have hcfc1 : posSemidefRpow s (A + P) * (1 - P) = (1 - P) * posSemidefRpow s A := by
    simpa only [posSemidefRpow_def] using hAP_h.cfc_mul_eq_mul_cfc hA_h hint1 _
  have hcfc2 : posSemidefRpow s (A + P) * P = P := by
    have h := hAP_h.cfc_mul_eq_mul_cfc isHermitian_one hint2
      (fun x : ℝ ↦ if x = 0 then 0 else x ^ s)
    rwa [← posSemidefRpow_def, ← posSemidefRpow_def, posSemidefRpow_one_matrix, mul_one] at h
  have hcfc3 : posSemidefRpow s A * P = 0 := by
    have h := hA_h.cfc_mul_eq_mul_cfc isHermitian_zero hint3
      (fun x : ℝ ↦ if x = 0 then 0 else x ^ s)
    rwa [← posSemidefRpow_def, ← posSemidefRpow_def, posSemidefRpow_zero_matrix, mul_zero] at h
  have hcfc3' : P * posSemidefRpow s A = 0 := by
    have h := congrArg Matrix.transpose hcfc3
    rwa [transpose_mul, transpose_zero, (isSymm_posSemidefRpow s A).eq, hP_symm.eq] at h
  calc posSemidefRpow s A
      = (1 - P) * posSemidefRpow s A := by rw [sub_mul, one_mul, hcfc3', sub_zero]
    _ = posSemidefRpow s (A + P) * (1 - P) := hcfc1.symm
    _ = posSemidefRpow s (A + P) - P := by rw [mul_sub, mul_one, hcfc2]

end Basic

section ConstProj
variable {ι : Type*} [Fintype ι]
/-- If `A` is positive semidefinite, `P` is a symmetric idempotent with `A * P = 0`, and `A` is
strictly positive definite on $\ker(P)$, then `A + P` is positive definite. -/
theorem posDef_add_proj {A P : Matrix ι ι ℝ} (hA : A.PosSemidef) (hP_symm : P.IsSymm)
    (hP_idem : P * P = P) (hAP : A * P = 0)
    (hpos : ∀ v : ι → ℝ, P *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) :
    (A + P).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨hA.isHermitian.add (isHermitian_iff_isSymm.mpr hP_symm), fun x hx ↦ ?_⟩
  rw [star_trivial]
  let c : ι → ℝ := P *ᵥ x; let v : ι → ℝ := x - c
  have hPv : P *ᵥ v = 0 := by simp only [v, c, mulVec_sub, mulVec_mulVec, hP_idem, sub_self]
  have hAc : A *ᵥ c = 0 := by simp only [c, mulVec_mulVec, hAP, zero_mulVec]
  have hPc : P *ᵥ c = c := by simp only [c, mulVec_mulVec, hP_idem]
  have hv_dot_c : v ⬝ᵥ c = 0 := by
    conv_lhs => rw [← hPc]
    rw [dotProduct_mulVec, ← hP_symm.eq, vecMul_transpose, hPv, zero_dotProduct]
  have hc_dot_Av : c ⬝ᵥ (A *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← hA.isHermitian.isSymm.eq, vecMul_transpose, hAc, zero_dotProduct]
  have hsplit : x = v + c := by simp [v]
  have hquad : x ⬝ᵥ ((A + P) *ᵥ x) = v ⬝ᵥ (A *ᵥ v) + c ⬝ᵥ c := by
    conv_lhs => rw [hsplit]
    rw [add_mulVec, mulVec_add, mulVec_add, hAc, add_zero, hPv, zero_add, hPc, add_dotProduct,
      dotProduct_add, dotProduct_add, hv_dot_c, hc_dot_Av]
    ring
  rw [hquad]
  have hc_nonneg : 0 ≤ c ⬝ᵥ c := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  by_cases hv0 : v = 0
  · have hc_ne : c ≠ 0 := fun hc0 ↦ hx (by rw [hsplit, hv0, hc0, add_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_ne
    rw [hv0, zero_dotProduct, zero_add]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (c j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  · exact add_pos_of_pos_of_nonneg (hpos v hPv hv0) hc_nonneg

variable (ι) in
/-- The orthogonal projection matrix $P_{\mathbf{1}} = \frac{1}{|\iota|} \mathbf{1}\mathbf{1}^T$
onto the subspace of constant vectors in $\mathbb{R}^\iota$. -/
def constProj : Matrix ι ι ℝ :=
  (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)

theorem constProj_def :
    constProj ι = (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem constProj_apply (i j : ι) :
    constProj ι i j = 1 / (Fintype.card ι : ℝ) := by simp [constProj]

/-- `constProj ι` is symmetric. -/
theorem isSymm_constProj : (constProj ι).IsSymm := by ext i j; simp

/-- `constProj ι` is Hermitian. -/
theorem isHermitian_constProj : (constProj ι).IsHermitian :=
  isHermitian_iff_isSymm.mpr isSymm_constProj

/-- `constProj ι` is idempotent whenever `ι` is nonempty. -/
theorem constProj_mul_constProj [Nonempty ι] :
    constProj ι * constProj ι = constProj ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [Matrix.mul_apply, constProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Action of `constProj ι` on a vector `v : ι → ℝ`: every coordinate becomes the arithmetic mean
`(∑ j, v j) / (Fintype.card ι : ℝ)`. -/
theorem constProj_mulVec (v : ι → ℝ) (i : ι) :
    (constProj ι *ᵥ v) i = (∑ j, v j) / (Fintype.card ι : ℝ) := by
  simp [mulVec, dotProduct, constProj_apply, ← Finset.mul_sum, div_eq_inv_mul]

/-- If `A` annihilates the all-ones vector, then `A * constProj ι = 0`. -/
theorem mul_constProj_eq_zero_of_mulVec_one {A : Matrix ι ι ℝ}
    (h1 : A *ᵥ (fun _ ↦ 1) = 0) : A * constProj ι = 0 := by
  ext i j
  have hi : ∑ k, A i k = 0 := by simpa [mulVec, dotProduct] using congrFun h1 i
  simp [Matrix.mul_apply, ← Finset.sum_mul, hi]

/-- If `ι` is nonempty, `A` is positive semidefinite with `A *ᵥ 1 = 0`, and `A` is strictly
positive definite on the zero-sum hyperplane $\mathbf{1}^\perp$, then `A + constProj ι` is
positive definite. -/
theorem posDef_add_constProj [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (h1 : A *ᵥ (fun _ ↦ 1) = 0)
    (hpos : ∀ v : ι → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) :
    (A + constProj ι).PosDef := by
  refine posDef_add_proj hA isSymm_constProj constProj_mul_constProj
    (mul_constProj_eq_zero_of_mulVec_one h1) fun v hv hv0 ↦ hpos v ?_ hv0
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmean := congrFun hv i₀
  rw [constProj_mulVec, Pi.zero_apply, div_eq_zero_iff] at hmean
  exact hmean.resolve_right hcard

/-- Constant-vector specialization of `Matrix.posSemidefRpow_add_proj_eq`: if `ι` is nonempty and
`A` is symmetric with `A *ᵥ 1 = 0`, then for every `s : ℝ`,
`posSemidefRpow s A = posSemidefRpow s (A + constProj ι) - constProj ι`. -/
theorem posSemidefRpow_add_constProj_eq [Nonempty ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (h1 : A *ᵥ (fun _ ↦ 1) = 0) (s : ℝ) :
    posSemidefRpow s A = posSemidefRpow s (A + constProj ι) - constProj ι :=
  posSemidefRpow_add_proj_eq hA isSymm_constProj constProj_mul_constProj
    (mul_constProj_eq_zero_of_mulVec_one h1) s

end ConstProj

/-! ### Section 3: Regularity ($C^0$, $C^k$, and Fréchet Calculus) -/

section Regularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- **Higher-order smoothness of `posSemidefRpow s` on positive definite matrices.** For every
`s : ℝ` and `k : ℕ∞ω` (including `k = 1`, `∞`, `ω`), `A ↦ posSemidefRpow s A` is `C^k` on the
cone `{A : Matrix ι ι ℝ | A.PosDef}` with respect to the Euclidean operator norm. -/
theorem contDiffOn_posSemidefRpow_posDef (s : ℝ) {k : ℕ∞ω} :
    open scoped Matrix.Norms.L2Operator in
    ContDiffOn ℝ k (posSemidefRpow s : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (Matrix.contDiffOn_rpow (n := ι) (𝕜 := ℝ) (k := k) s).congr fun A hA ↦
    posSemidefRpow_eq_rpow_of_posDef hA s

/-- **Continuity of `posSemidefRpow s` on positive definite matrices** in the native entrywise
topology on `Matrix ι ι ℝ`. -/
theorem continuousOn_posSemidefRpow_posDef (s : ℝ) :
    ContinuousOn (posSemidefRpow s : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (contDiffOn_posSemidefRpow_posDef (ι := ι) s (k := 1)).continuousOn

/-- **Smoothness of `posSemidefRpow s` on positive definite self-adjoint matrices.** For every
`s : ℝ` and `k : ℕ∞ω`, the restriction `A ↦ posSemidefRpow s (A : Matrix ι ι ℝ)` is `C^k` on
`{A : selfAdjoint (Matrix ι ι ℝ) | (A : Matrix ι ι ℝ).PosDef}`. -/
theorem contDiffOn_posSemidefRpow_selfAdjoint_posDef (s : ℝ) {k : ℕ∞ω} :
    open scoped Matrix.Norms.L2Operator in
    ContDiffOn ℝ k
      (fun A : selfAdjoint (Matrix ι ι ℝ) ↦ posSemidefRpow s (A : Matrix ι ι ℝ))
      {A | (A : Matrix ι ι ℝ).PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (contDiffOn_posSemidefRpow_posDef s (k := k)).comp
    (selfAdjoint.contDiff_subtype_val ℝ).contDiffOn fun _ hA ↦ hA

/-- **Daleckii–Krein Fréchet derivative of `posSemidefRpow s` at a positive definite matrix.**
For any `A : selfAdjoint (Matrix ι ι ℝ)` with `(A : Matrix ι ι ℝ).PosDef` and any `s : ℝ`,
`X ↦ posSemidefRpow s (X : Matrix ι ι ℝ)` has Fréchet derivative
`daleckiiKreinCLM (fun x : ℝ ↦ x ^ s) A` at `A`. -/
theorem hasFDerivAt_posSemidefRpow_of_posDef (s : ℝ) {A : selfAdjoint (Matrix ι ι ℝ)}
    (hA : (A : Matrix ι ι ℝ).PosDef) :
    HasFDerivAt (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ posSemidefRpow s (X : Matrix ι ι ℝ))
      (daleckiiKreinCLM (fun x : ℝ ↦ x ^ s) A) A := by
  have hdiff : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ s) (Set.Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).of_le le_top
  have hspec : spectrum ℝ (A : Matrix ι ι ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦
    (isStrictlyPositive_iff_posDef.mpr hA).spectrum_pos hx
  refine (hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hdiff
    hspec).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hA] with X hX
  rw [posSemidefRpow_eq_rpow_of_posDef hX s, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg,
    spectralFun_def]

/-- Composition regularity on positive definite matrix families: if `L : E → Matrix ι ι ℝ` is `C^k`
on `U` and `L u` is positive definite for all `u ∈ U`, then `u ↦ posSemidefRpow s (L u)` is `C^k`
on `U`. -/
theorem contDiffOn_posSemidefRpow_comp_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Matrix ι ι ℝ} {U : Set E} {k : ℕ∞ω} (s : ℝ)
    (hL : open scoped Matrix.Norms.L2Operator in ContDiffOn ℝ k L U)
    (hpd : ∀ u ∈ U, (L u).PosDef) :
    open scoped Matrix.Norms.L2Operator in
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u)) U := by
  open scoped Matrix.Norms.L2Operator in
  exact (contDiffOn_posSemidefRpow_posDef s (k := k)).comp hL hpd

/-- Continuity of `u ↦ posSemidefRpow s (L u)` for a continuous family of symmetric matrices with
a fixed symmetric kernel projection `P` such that `L u + P` is positive definite on `U`. -/
theorem continuousOn_posSemidefRpow_of_fixedKernelProj {E : Type*} [TopologicalSpace E]
    {L : E → Matrix ι ι ℝ} {U : Set E} {P : Matrix ι ι ℝ} (s : ℝ)
    (hL : ContinuousOn L U) (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hLs : ∀ u ∈ U, (L u).IsSymm) (hLP : ∀ u ∈ U, L u * P = 0)
    (hpd : ∀ u ∈ U, (L u + P).PosDef) :
    ContinuousOn (fun u ↦ posSemidefRpow s (L u)) U :=
  (((continuousOn_posSemidefRpow_posDef s).comp (hL.add continuousOn_const) hpd).sub
    continuousOn_const).congr fun u hu ↦
      posSemidefRpow_add_proj_eq (hLs u hu) hP_symm hP_idem (hLP u hu) s

/-- $C^k$ regularity of `u ↦ posSemidefRpow s (L u)` for a $C^k$ family of symmetric matrices with
a fixed symmetric kernel projection `P` such that `L u + P` is positive definite on `U`. -/
theorem contDiffOn_posSemidefRpow_of_fixedKernelProj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {U : Set E} {P : Matrix ι ι ℝ} {k : ℕ∞ω} (s : ℝ)
    (hL : open scoped Matrix.Norms.L2Operator in ContDiffOn ℝ k L U)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hLs : ∀ u ∈ U, (L u).IsSymm) (hLP : ∀ u ∈ U, L u * P = 0)
    (hpd : ∀ u ∈ U, (L u + P).PosDef) :
    open scoped Matrix.Norms.L2Operator in
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u)) U := by
  open scoped Matrix.Norms.L2Operator in
  exact ((contDiffOn_posSemidefRpow_comp_posDef s (hL.add contDiffOn_const) hpd).sub
    contDiffOn_const).congr fun u hu ↦
      posSemidefRpow_add_proj_eq (hLs u hu) hP_symm hP_idem (hLP u hu) s

/-- Continuity of `u ↦ posSemidefRpow s (L u)` for a continuous family of positive semidefinite
Laplacian-type matrices with `L u *ᵥ 1 = 0` that are strictly positive definite on
$\mathbf{1}^\perp$. -/
theorem continuousOn_posSemidefRpow_of_ker_const [Nonempty ι] {E : Type*} [TopologicalSpace E]
    {L : E → Matrix ι ι ℝ} {U : Set E} (s : ℝ) (hL : ContinuousOn L U)
    (hpsd : ∀ u ∈ U, (L u).PosSemidef) (h1 : ∀ u ∈ U, L u *ᵥ (fun _ ↦ 1) = 0)
    (hpos : ∀ u ∈ U, ∀ v : ι → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ (L u *ᵥ v)) :
    ContinuousOn (fun u ↦ posSemidefRpow s (L u)) U :=
  continuousOn_posSemidefRpow_of_fixedKernelProj s hL isSymm_constProj constProj_mul_constProj
    (fun u hu ↦ (hpsd u hu).isHermitian.isSymm)
    (fun u hu ↦ mul_constProj_eq_zero_of_mulVec_one (h1 u hu))
    (fun u hu ↦ posDef_add_constProj (hpsd u hu) (h1 u hu) (hpos u hu))

/-- $C^k$ regularity of `u ↦ posSemidefRpow s (L u)` for a $C^k$ family of positive semidefinite
Laplacian-type matrices with `L u *ᵥ 1 = 0` that are strictly positive definite on
$\mathbf{1}^\perp$. -/
theorem contDiffOn_posSemidefRpow_of_ker_const [Nonempty ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {U : Set E} {k : ℕ∞ω} (s : ℝ)
    (hL : open scoped Matrix.Norms.L2Operator in ContDiffOn ℝ k L U)
    (hpsd : ∀ u ∈ U, (L u).PosSemidef) (h1 : ∀ u ∈ U, L u *ᵥ (fun _ ↦ 1) = 0)
    (hpos : ∀ u ∈ U, ∀ v : ι → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ (L u *ᵥ v)) :
    open scoped Matrix.Norms.L2Operator in
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u)) U :=
  contDiffOn_posSemidefRpow_of_fixedKernelProj s hL isSymm_constProj constProj_mul_constProj
    (fun u hu ↦ (hpsd u hu).isHermitian.isSymm)
    (fun u hu ↦ mul_constProj_eq_zero_of_mulVec_one (h1 u hu))
    (fun u hu ↦ posDef_add_constProj (hpsd u hu) (h1 u hu) (hpos u hu))

private lemma contDiffOn_matrix_iff_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Matrix ι ι ℝ} {U : Set E} {k : ℕ∞ω} :
    (open scoped Matrix.Norms.L2Operator in ContDiffOn ℝ k L U) ↔
      ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U := by
  open scoped Matrix.Norms.L2Operator in
  let e : Matrix ι ι ℝ ≃L[ℝ] (ι → ι → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun M i j ↦ M i j, invFun := Matrix.of,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨fun hL i j ↦ (contDiffOn_pi.mp ((contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hL)) i)) j,
    fun hent ↦ (e.symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hent i j)).congr fun _ _ ↦ rfl⟩

/-- Norm-free entrywise $C^k$ regularity of `posSemidefRpow s (L u)` on positive definite matrix
families. -/
theorem contDiffOn_posSemidefRpow_apply_of_posDef {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {U : Set E} {k : ℕ∞ω} (s : ℝ)
    (hL : ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U)
    (hpd : ∀ u ∈ U, (L u).PosDef) (i j : ι) :
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u) i j) U :=
  contDiffOn_matrix_iff_entries.mp
    (contDiffOn_posSemidefRpow_comp_posDef s (contDiffOn_matrix_iff_entries.mpr hL) hpd) i j

/-- Norm-free entrywise $C^k$ regularity of `posSemidefRpow s (L u)` for symmetric matrix families
with a fixed symmetric kernel projection `P` such that `L u + P` is positive definite. -/
theorem contDiffOn_posSemidefRpow_apply_of_fixedKernelProj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {U : Set E} {P : Matrix ι ι ℝ} {k : ℕ∞ω} (s : ℝ)
    (hL : ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hLs : ∀ u ∈ U, (L u).IsSymm) (hLP : ∀ u ∈ U, L u * P = 0)
    (hpd : ∀ u ∈ U, (L u + P).PosDef) (i j : ι) :
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u) i j) U :=
  contDiffOn_matrix_iff_entries.mp
    (contDiffOn_posSemidefRpow_of_fixedKernelProj s (contDiffOn_matrix_iff_entries.mpr hL)
      hP_symm hP_idem hLs hLP hpd) i j

/-- Norm-free $C^k$ regularity of the vector field `u ↦ posSemidefRpow s (L u) *ᵥ v u` for a
positive definite matrix family `L` and vector-valued map `v`. -/
theorem contDiffOn_posSemidefRpow_mulVec_of_posDef {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {v : E → ι → ℝ} {U : Set E} {k : ℕ∞ω} (s : ℝ)
    (hL : ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U)
    (hpd : ∀ u ∈ U, (L u).PosDef) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u) *ᵥ v u) U :=
  contDiffOn_pi.mpr fun i ↦ by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦
      (contDiffOn_posSemidefRpow_apply_of_posDef s hL hpd i j).mul ((contDiffOn_pi.mp hv) j)

/-- Norm-free $C^k$ regularity of the vector field `u ↦ posSemidefRpow s (L u) *ᵥ v u` for a
symmetric matrix family `L` with fixed kernel projection `P` such that `L u + P` is positive
definite. -/
theorem contDiffOn_posSemidefRpow_mulVec_of_fixedKernelProj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {v : E → ι → ℝ} {U : Set E} {P : Matrix ι ι ℝ}
    {k : ℕ∞ω} (s : ℝ) (hL : ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hLs : ∀ u ∈ U, (L u).IsSymm) (hLP : ∀ u ∈ U, L u * P = 0)
    (hpd : ∀ u ∈ U, (L u + P).PosDef) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u) *ᵥ v u) U :=
  contDiffOn_pi.mpr fun i ↦ by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦
      (contDiffOn_posSemidefRpow_apply_of_fixedKernelProj s hL hP_symm hP_idem hLs hLP hpd i j).mul
        ((contDiffOn_pi.mp hv) j)

/-- Norm-free entrywise $C^k$ regularity of `posSemidefRpow s (L u)` for positive semidefinite
Laplacian-type matrix families with `L u *ᵥ 1 = 0` that are strictly positive definite on
$\mathbf{1}^\perp$. -/
theorem contDiffOn_posSemidefRpow_apply_of_ker_const [Nonempty ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {U : Set E} {k : ℕ∞ω} (s : ℝ)
    (hL : ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U)
    (hpsd : ∀ u ∈ U, (L u).PosSemidef) (h1 : ∀ u ∈ U, L u *ᵥ (fun _ ↦ 1) = 0)
    (hpos : ∀ u ∈ U, ∀ v : ι → ℝ, ∑ m, v m = 0 → v ≠ 0 → 0 < v ⬝ᵥ (L u *ᵥ v)) (i j : ι) :
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u) i j) U :=
  contDiffOn_matrix_iff_entries.mp
    (contDiffOn_posSemidefRpow_of_ker_const s (contDiffOn_matrix_iff_entries.mpr hL) hpsd h1 hpos)
    i j

/-- Norm-free $C^k$ regularity of `u ↦ posSemidefRpow s (L u) *ᵥ v u` for positive semidefinite
Laplacian-type matrix families with `L u *ᵥ 1 = 0` that are strictly positive definite on
$\mathbf{1}^\perp$. -/
theorem contDiffOn_posSemidefRpow_mulVec_of_ker_const [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E → Matrix ι ι ℝ} {v : E → ι → ℝ} {U : Set E}
    {k : ℕ∞ω} (s : ℝ) (hL : ∀ i j, ContDiffOn ℝ k (fun u ↦ L u i j) U)
    (hpsd : ∀ u ∈ U, (L u).PosSemidef) (h1 : ∀ u ∈ U, L u *ᵥ (fun _ ↦ 1) = 0)
    (hpos : ∀ u ∈ U, ∀ w : ι → ℝ, ∑ m, w m = 0 → w ≠ 0 → 0 < w ⬝ᵥ (L u *ᵥ w))
    (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun u ↦ posSemidefRpow s (L u) *ᵥ v u) U :=
  contDiffOn_posSemidefRpow_mulVec_of_fixedKernelProj s hL isSymm_constProj constProj_mul_constProj
    (fun u hu ↦ (hpsd u hu).isHermitian.isSymm)
    (fun u hu ↦ mul_constProj_eq_zero_of_mulVec_one (h1 u hu))
    (fun u hu ↦ posDef_add_constProj (hpsd u hu) (h1 u hu) (hpos u hu)) hv

end Regularity

/-! ### Section 4: Spectral Variance and $L^2$-to-$L^1$ Diagonal Dominance Inequalities -/

section SpectralInequalities
/-- The strictly positive constant governing the spectral variance ratio between
`posSemidefRpow s A` and `A` when all eigenvalues of `A` lie in `[a₃, a₄] ⊂ (0, ∞)`. Using
`min (a₃ ^ s) (a₄ ^ s)` and `|s| + 1` ensures positivity and validity for every `s : ℝ`
(including `s ≤ 0`). -/
def spectralVarianceConst (s a₃ a₄ : ℝ) : ℝ :=
  ((|s| + 1) * max (a₃ ^ (s - 1)) (a₄ ^ (s - 1)) * a₄ / min (a₃ ^ s) (a₄ ^ s)) ^ 2

theorem spectralVarianceConst_def (s a₃ a₄ : ℝ) :
    spectralVarianceConst s a₃ a₄ =
      ((|s| + 1) * max (a₃ ^ (s - 1)) (a₄ ^ (s - 1)) * a₄ / min (a₃ ^ s) (a₄ ^ s)) ^ 2 := rfl

/-- For `0 < a₃ ≤ a₄` and any `s : ℝ`, `spectralVarianceConst s a₃ a₄ > 0`. -/
theorem spectralVarianceConst_pos {a₃ a₄ : ℝ} (ha₃ : 0 < a₃) (ha₄ : a₃ ≤ a₄) (s : ℝ) :
    0 < spectralVarianceConst s a₃ a₄ := by
  have ha₄_pos : 0 < a₄ := lt_of_lt_of_le ha₃ ha₄
  have hmax : 0 < max (a₃ ^ (s - 1)) (a₄ ^ (s - 1)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos ha₃ (s - 1)) (le_max_left _ _)
  have hmin : 0 < min (a₃ ^ s) (a₄ ^ s) :=
    lt_min (Real.rpow_pos_of_pos ha₃ s) (Real.rpow_pos_of_pos ha₄_pos s)
  exact sq_pos_of_pos (div_pos (mul_pos (mul_pos (by positivity) hmax) ha₄_pos) hmin)

private lemma sum_rpow_two_mul_div_sq_sum_rpow_sub_one_le {ι : Type*} [Fintype ι]
    {a₃ a₄ : ℝ} (ha₃ : 0 < a₃) {lam w : ι → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc a₃ a₄)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (s : ℝ) :
    (∑ j, (lam j ^ s) ^ 2 * w j) / (∑ j, lam j ^ s * w j) ^ 2 - 1 ≤
      spectralVarianceConst s a₃ a₄ *
        ((∑ j, lam j ^ 2 * w j) / (∑ j, lam j * w j) ^ 2 - 1) := by
  have hsum_1_ge : a₃ ≤ ∑ j, lam j * w j :=
    (by rw [← Finset.mul_sum, hw_sum, mul_one] : a₃ = ∑ j, a₃ * w j).trans_le
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlam j).1 (hw_nonneg j))
  have hsum_1_le : ∑ j, lam j * w j ≤ a₄ :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlam j).2 (hw_nonneg j)).trans_eq
      (by rw [← Finset.mul_sum, hw_sum, mul_one])
  have ha₄_pos : 0 < a₄ := lt_of_lt_of_le ha₃ (hsum_1_ge.trans hsum_1_le)
  have hmin_pos : 0 < min (a₃ ^ s) (a₄ ^ s) :=
    lt_min (Real.rpow_pos_of_pos ha₃ s) (Real.rpow_pos_of_pos ha₄_pos s)
  have hsum_s_ge : min (a₃ ^ s) (a₄ ^ s) ≤ ∑ j, lam j ^ s * w j :=
    (by rw [← Finset.mul_sum, hw_sum, mul_one] : min (a₃ ^ s) (a₄ ^ s) = _).trans_le
      (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (min_le_rpow_of_mem_Icc ha₃ (hlam j) s) (hw_nonneg j))
  have hsum_s_pos : 0 < ∑ j, lam j ^ s * w j := lt_of_lt_of_le hmin_pos hsum_s_ge
  have hsum_1_pos : 0 < ∑ j, lam j * w j := lt_of_lt_of_le ha₃ hsum_1_ge
  rw [sum_sq_mul_div_sq_sum_sub_one_eq hw_sum hsum_s_pos.ne',
    sum_sq_mul_div_sq_sum_sub_one_eq hw_sum hsum_1_pos.ne']
  set M := (|s| + 1) * max (a₃ ^ (s - 1)) (a₄ ^ (s - 1))
  have hterm : ∑ j, ∑ k, (lam j ^ s - lam k ^ s) ^ 2 * w j * w k ≤
      M ^ 2 * ∑ j, ∑ k, (lam j - lam k) ^ 2 * w j * w k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmvt : |lam j ^ s - lam k ^ s| ≤ M * |lam j - lam k| :=
      (abs_rpow_sub_rpow_le ha₃ (hlam j) (hlam k) s).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (le_of_lt (lt_of_lt_of_le (Real.rpow_pos_of_pos ha₃ (s - 1)) (le_max_left _ _))))
          (abs_nonneg _)
    have hsq : (lam j ^ s - lam k ^ s) ^ 2 ≤ M ^ 2 * (lam j - lam k) ^ 2 := by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hmvt 2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (hw_nonneg j))
      (hw_nonneg k)).trans_eq (by ring)
  set S := ∑ j, ∑ k, (lam j - lam k) ^ 2 * w j * w k
  have hnum_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nonneg j)) (hw_nonneg k)
  calc (∑ j, ∑ k, (lam j ^ s - lam k ^ s) ^ 2 * w j * w k) / (2 * (∑ j, lam j ^ s * w j) ^ 2)
      ≤ (M ^ 2 * S) / (2 * min (a₃ ^ s) (a₄ ^ s) ^ 2) :=
        div_le_div₀ (mul_nonneg (sq_nonneg M) hnum_nonneg) hterm (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_pos.le hsum_s_ge 2) zero_le_two)
    _ = (M * a₄ / min (a₃ ^ s) (a₄ ^ s)) ^ 2 * (S / (2 * a₄ ^ 2)) := by
        field_simp [ha₄_pos.ne', hmin_pos.ne']
    _ ≤ spectralVarianceConst s a₃ a₄ * (S / (2 * (∑ j, lam j * w j) ^ 2)) := by
        rw [spectralVarianceConst]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum_nonneg (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_1_pos.le hsum_1_le 2) zero_le_two))
          (sq_nonneg _)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma sum_sq_eigenvectorUnitary_row {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    ∑ k, (hA.eigenvectorUnitary i k) ^ 2 = 1 := by
  have hi := congr_arg (fun M : Matrix ι ι ℝ ↦ M i i)
    (Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop)
  simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, sq]
    using hi

private lemma sum_sq_posSemidefRpow_row {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (s : ℝ) (i : ι) :
    ∑ j, (posSemidefRpow s A i j) ^ 2 =
      ∑ k, (if hA.isHermitian.eigenvalues k = 0 then (0 : ℝ) else
        hA.isHermitian.eigenvalues k ^ s) ^ 2 * (hA.isHermitian.eigenvectorUnitary i k) ^ 2 := by
  have hsq : ∑ j, (posSemidefRpow s A i j) ^ 2 = (posSemidefRpow s A * posSemidefRpow s A) i i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(isSymm_posSemidefRpow s A).apply i j, sq]
  rw [hsq, posSemidefRpow_mul_posSemidefRpow hA s s,
    posSemidefRpow_apply hA.isHermitian (s + s) i i]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [zeroRpow_add (hA.eigenvalues_nonneg k) s s]; ring

private lemma sum_erase_sq_div_sq_diag_eq {A : Matrix ι ι ℝ} {i : ι} (hA : A i i ≠ 0) :
    (∑ j ∈ Finset.univ.erase i, (A i j) ^ 2) / (A i i) ^ 2 =
      (∑ j, (A i j) ^ 2) / (A i i) ^ 2 - 1 := by
  rw [div_sub_one (pow_ne_zero 2 hA),
    ← Finset.sum_erase_add Finset.univ (fun j ↦ (A i j) ^ 2) (Finset.mem_univ i),
    add_sub_cancel_right]

/-- **Spectral variance / off-diagonal $L^2$-to-diagonal ratio inequality.** If `A` is positive
definite with all eigenvalues in `[a₃, a₄] ⊂ (0, ∞)`, then for every `s : ℝ` and `i : ι`,
$$\frac{\sum_{j \ne i} ((A^s)_{ij})^2}{((A^s)_{ii})^2} \le
C(s, a_3, a_4) \frac{\sum_{j \ne i} (A_{ij})^2}{(A_{ii})^2}.$$ -/
theorem sum_offDiag_sq_posSemidefRpow_div_sq_diag_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {a₃ a₄ : ℝ} (ha₃ : 0 < a₃)
    (heig : ∀ k, hA.isHermitian.eigenvalues k ∈ Set.Icc a₃ a₄) (s : ℝ) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (posSemidefRpow s A i j) ^ 2) / (posSemidefRpow s A i i) ^ 2 ≤
      spectralVarianceConst s a₃ a₄ *
        ((∑ j ∈ Finset.univ.erase i, (A i j) ^ 2) / (A i i) ^ 2) := by
  rw [sum_erase_sq_div_sq_diag_eq (posSemidefRpow_posDef hA s).diag_pos.ne']
  conv_rhs => rw [sum_erase_sq_div_sq_diag_eq hA.diag_pos.ne', ← posSemidefRpow_one hA.isHermitian]
  rw [sum_sq_posSemidefRpow_row hA.posSemidef s i, posSemidefRpow_apply hA.isHermitian s i i,
    sum_sq_posSemidefRpow_row hA.posSemidef 1 i, posSemidefRpow_apply hA.isHermitian 1 i i]
  have hpos_ne : ∀ k, hA.isHermitian.eigenvalues k ≠ 0 := fun k ↦ (hA.eigenvalues_pos k).ne'
  have hdiag (t : ℝ) : ∑ k, (if hA.isHermitian.eigenvalues k = 0 then (0 : ℝ) else
        hA.isHermitian.eigenvalues k ^ t) * hA.isHermitian.eigenvectorUnitary i k *
        hA.isHermitian.eigenvectorUnitary i k =
      ∑ k, hA.isHermitian.eigenvalues k ^ t * (hA.isHermitian.eigenvectorUnitary i k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [hpos_ne k, ↓reduceIte]; ring
  have hrow (t : ℝ) : ∑ k, (if hA.isHermitian.eigenvalues k = 0 then (0 : ℝ) else
        hA.isHermitian.eigenvalues k ^ t) ^ 2 * (hA.isHermitian.eigenvectorUnitary i k) ^ 2 =
      ∑ k, (hA.isHermitian.eigenvalues k ^ t) ^ 2 * (hA.isHermitian.eigenvectorUnitary i k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [hpos_ne k]
  rw [hdiag s, hdiag 1, hrow s, hrow 1]
  simp only [Real.rpow_one]
  exact sum_rpow_two_mul_div_sq_sum_rpow_sub_one_le ha₃ heig (fun _ ↦ sq_nonneg _)
    (sum_sq_eigenvectorUnitary_row hA.isHermitian i) s

private lemma offDiag_sq_posSemidefRpow_le_of_diag_dominance {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {a₃ a₄ M : ℝ} (ha₃ : 0 < a₃)
    (heig : ∀ k, hA.isHermitian.eigenvalues k ∈ Set.Icc a₃ a₄) (hM : 0 < M) {i : ι}
    (hdom : M * (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i) (s : ℝ) :
    ∑ j ∈ Finset.univ.erase i, (posSemidefRpow s A i j) ^ 2 ≤
      spectralVarianceConst s a₃ a₄ / M ^ 2 * (posSemidefRpow s A i i) ^ 2 := by
  have hC_pos : 0 < spectralVarianceConst s a₃ a₄ :=
    spectralVarianceConst_pos ha₃ ((heig i).1.trans (heig i).2) s
  have hAs_pos : 0 < posSemidefRpow s A i i := (posSemidefRpow_posDef hA s).diag_pos
  have hsum_sq_A : ∑ k ∈ Finset.univ.erase i, (A i k) ^ 2 ≤
      (∑ k ∈ Finset.univ.erase i, |A i k|) ^ 2 := by
    simpa only [sq_abs] using
      sum_sq_le_sq_sum_of_nonneg (Finset.univ.erase i) fun k _ ↦ abs_nonneg (A i k)
  have hratio_A : (∑ k ∈ Finset.univ.erase i, (A i k) ^ 2) / (A i i) ^ 2 ≤ 1 / M ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hA.diag_pos) (sq_pos_of_pos hM), one_mul]
    calc (∑ k ∈ Finset.univ.erase i, (A i k) ^ 2) * M ^ 2
        ≤ (∑ k ∈ Finset.univ.erase i, |A i k|) ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_sq_A (sq_nonneg _)
      _ = (M * ∑ k ∈ Finset.univ.erase i, |A i k|) ^ 2 := by ring
      _ ≤ (A i i) ^ 2 := pow_le_pow_left₀
          (mul_nonneg hM.le (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)) hdom 2
  have hratio_As := (sum_offDiag_sq_posSemidefRpow_div_sq_diag_le hA ha₃ heig s i).trans
    (mul_le_mul_of_nonneg_left hratio_A hC_pos.le)
  rw [div_le_iff₀ (sq_pos_of_pos hAs_pos)] at hratio_As
  exact hratio_As.trans_eq (by ring)

/-- Entrywise off-diagonal bound for `posSemidefRpow s A` under $L^1$ diagonal dominance of `A`:
if $M \sum_{j \ne i} |A_{ij}| \le A_{ii}$ with $M > 0$, then for every $j \ne i$,
$|(A^s)_{ij}| \le \frac{\sqrt{C(s, a_3, a_4)}}{M} (A^s)_{ii}$. -/
theorem abs_posSemidefRpow_apply_le_of_diag_dominance {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {a₃ a₄ M : ℝ} (ha₃ : 0 < a₃)
    (heig : ∀ k, hA.isHermitian.eigenvalues k ∈ Set.Icc a₃ a₄) (hM : 0 < M) {i : ι}
    (hdom : M * (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i) (s : ℝ)
    {j : ι} (hj : j ∈ Finset.univ.erase i) :
    |posSemidefRpow s A i j| ≤
      Real.sqrt (spectralVarianceConst s a₃ a₄) / M * posSemidefRpow s A i i := by
  have hC_pos : 0 < spectralVarianceConst s a₃ a₄ :=
    spectralVarianceConst_pos ha₃ ((heig i).1.trans (heig i).2) s
  have hAs_pos : 0 < posSemidefRpow s A i i := (posSemidefRpow_posDef hA s).diag_pos
  have hsq_bound : (posSemidefRpow s A i j) ^ 2 ≤
      (Real.sqrt (spectralVarianceConst s a₃ a₄) / M * posSemidefRpow s A i i) ^ 2 := by
    refine ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hj).trans
      (offDiag_sq_posSemidefRpow_le_of_diag_dominance hA ha₃ heig hM hdom s)).trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hC_pos.le]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_bound (by positivity))

/-- $L^2$-to-$L^1$ off-diagonal sum bound for `posSemidefRpow s A` via Cauchy–Schwarz: if
$M \sum_{j \ne i} |A_{ij}| \le A_{ii}$ with $M > 0$, then
$$\sum_{j \ne i} |(A^s)_{ij}| \le
\frac{\sqrt{|\iota| \cdot C(s, a_3, a_4)}}{M} (A^s)_{ii}.$$ -/
theorem sum_offDiag_abs_posSemidefRpow_le_of_diag_dominance {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {a₃ a₄ M : ℝ} (ha₃ : 0 < a₃)
    (heig : ∀ k, hA.isHermitian.eigenvalues k ∈ Set.Icc a₃ a₄) (hM : 0 < M) {i : ι}
    (hdom : M * (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i) (s : ℝ) :
    ∑ j ∈ Finset.univ.erase i, |posSemidefRpow s A i j| ≤
      Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) / M *
        posSemidefRpow s A i i := by
  have hC_pos : 0 < spectralVarianceConst s a₃ a₄ :=
    spectralVarianceConst_pos ha₃ ((heig i).1.trans (heig i).2) s
  have hAs_pos : 0 < posSemidefRpow s A i i := (posSemidefRpow_posDef hA s).diag_pos
  have hcs : (∑ j ∈ Finset.univ.erase i, |posSemidefRpow s A i j|) ^ 2 ≤
      ((Finset.univ.erase i).card : ℝ) *
        ∑ j ∈ Finset.univ.erase i, (posSemidefRpow s A i j) ^ 2 := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |posSemidefRpow s A i j|)
  have hsq : (∑ j ∈ Finset.univ.erase i, |posSemidefRpow s A i j|) ^ 2 ≤
      (Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) / M *
        posSemidefRpow s A i i) ^ 2 := by
    calc (∑ j ∈ Finset.univ.erase i, |posSemidefRpow s A i j|) ^ 2
        ≤ ((Finset.univ.erase i).card : ℝ) *
            ∑ j ∈ Finset.univ.erase i, (posSemidefRpow s A i j) ^ 2 := hcs
      _ ≤ (Fintype.card ι : ℝ) *
            (spectralVarianceConst s a₃ a₄ / M ^ 2 * (posSemidefRpow s A i i) ^ 2) :=
          mul_le_mul (Nat.cast_le.mpr Finset.card_erase_le)
            (offDiag_sq_posSemidefRpow_le_of_diag_dominance hA ha₃ heig hM hdom s)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
      _ = (Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) / M *
            posSemidefRpow s A i i) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Unconditional $L^1$ diagonal dominance transfer from `A` to `posSemidefRpow s A`.** For any
target factor `C_tilde > 0`, taking any dominance threshold
`M ≥ max 1 (√(|ι| * spectralVarianceConst s a₃ a₄) * C_tilde)` ensures that
`M * ∑_{j ≠ i} |A i j| ≤ A i i` implies
`C_tilde * ∑_{j ≠ i} |posSemidefRpow s A i j| ≤ posSemidefRpow s A i i`. -/
theorem mul_sum_offDiag_abs_le_diag_posSemidefRpow {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {a₃ a₄ C_tilde M : ℝ} (ha₃ : 0 < a₃)
    (heig : ∀ k, hA.isHermitian.eigenvalues k ∈ Set.Icc a₃ a₄)
    (hC_tilde : 0 < C_tilde) {i : ι} (s : ℝ)
    (hM_ge : max 1 (Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) * C_tilde) ≤ M)
    (hdom : M * (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ A i i) :
    C_tilde * (∑ j ∈ Finset.univ.erase i, |posSemidefRpow s A i j|) ≤ posSemidefRpow s A i i := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hM_ge)
  have hM_bound : Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) * C_tilde ≤ M :=
    (le_max_right _ _).trans hM_ge
  have hAs_pos : 0 < posSemidefRpow s A i i := (posSemidefRpow_posDef hA s).diag_pos
  have hsum := sum_offDiag_abs_posSemidefRpow_le_of_diag_dominance hA ha₃ heig hM_pos hdom s
  calc C_tilde * (∑ j ∈ Finset.univ.erase i, |posSemidefRpow s A i j|)
      ≤ C_tilde * (Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) / M *
          posSemidefRpow s A i i) := mul_le_mul_of_nonneg_left hsum hC_tilde.le
    _ = (Real.sqrt ((Fintype.card ι : ℝ) * spectralVarianceConst s a₃ a₄) * C_tilde / M) *
          posSemidefRpow s A i i := by ring
    _ ≤ 1 * posSemidefRpow s A i i :=
        mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hM_bound) hAs_pos.le
    _ = posSemidefRpow s A i i := one_mul _

/-- Diagonal dominance coordinate sign lemma: if `A i i > 0`, `v i > δ`, `|v j| ≤ M` for all
`j ≠ i`, and `M * ∑_{j ≠ i} |A i j| ≤ δ * A i i`, then `(A *ᵥ v) i > 0`. -/
theorem mulVec_apply_pos_of_diag_dominance {A : Matrix ι ι ℝ} {v : ι → ℝ} {i : ι} {δ M : ℝ}
    (hAii : 0 < A i i) (hvi : δ < v i)
    (hv : ∀ j ∈ Finset.univ.erase i, |v j| ≤ M)
    (hdom : M * (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ δ * A i i) :
    0 < (A *ᵥ v) i := by
  have hsplit : (A *ᵥ v) i = A i i * v i + ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff : -(M * ∑ j ∈ Finset.univ.erase i, |A i j|) ≤
      ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have h1 : -(A i j * v j) ≤ |A i j * v j| := neg_le_abs _
    have h2 : |A i j * v j| ≤ |A i j| * M :=
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hv j hj) (abs_nonneg _))
    linarith
  linarith [show δ * A i i < A i i * v i by rw [mul_comm δ]; exact mul_lt_mul_of_pos_left hvi hAii]

end SpectralInequalities

/-! ### Section 5: Concrete Nontrivial Witnesses on `Fin 2` -/

section Witnesses
/-- Concrete nontrivial singular witness on `Fin 2`: the rank-1 orthogonal projection
$Q_2 = \frac{1}{2}\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ is symmetric and positive
semidefinite, fails to be positive definite, satisfies `Q₂ + constProj (Fin 2) = 1`, and satisfies
`posSemidefRpow s Q₂ = Q₂` for every `s : ℝ` (in particular `posSemidefRpow 0 Q₂ ≠ 1`, confirming
the convention $0^0 = 0$). -/
theorem exists_singular_posSemidefRpow_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef ∧ ¬ A.PosDef ∧
      (A + constProj (Fin 2)).PosDef ∧
      (∀ s : ℝ, posSemidefRpow s A = A) ∧ posSemidefRpow 0 A ≠ 1 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else -1 / 2
  have hQ_symm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_psd : Q.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr hQ_symm, fun x ↦ by
      rw [show star x ⬝ᵥ (Q *ᵥ x) = (x 0 - x 1) ^ 2 / 2 by
        simp [Q, dotProduct, mulVec, Fin.sum_univ_two]; ring]; positivity⟩
  have hQ_not_pd : ¬ Q.PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos (x := fun _ : Fin 2 ↦ (1 : ℝ))
      (fun h ↦ one_ne_zero (congrFun h 0))
    linarith [show star (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ (Q *ᵥ fun _ ↦ 1) = 0 by
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]; norm_num]
  have hQ_one : Q *ᵥ (fun _ ↦ 1) = 0 := by
    ext i; fin_cases i <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hQ_add : Q + constProj (Fin 2) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, constProj_apply] <;> norm_num
  have hQ_rpow (s : ℝ) : posSemidefRpow s Q = Q := by
    rw [posSemidefRpow_add_constProj_eq hQ_symm hQ_one s, hQ_add, posSemidefRpow_one_matrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, constProj_apply] <;> norm_num
  exact ⟨Q, hQ_psd, hQ_not_pd, hQ_add ▸ PosDef.one, hQ_rpow, fun h ↦ by
    have h00 := congrFun (congrFun (hQ_rpow 0 ▸ h) 0) 0; norm_num [Q] at h00⟩

/-- Concrete nontrivial positive definite witness on `Fin 2`: the identity matrix is positive
definite with `posSemidefRpow s 1 = 1` for every `s : ℝ`, and `spectralVarianceConst s 1 2 > 0`
for every `s : ℝ`. -/
theorem exists_posDef_posSemidefRpow_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef ∧
      (∀ s : ℝ, (posSemidefRpow s A).PosDef ∧ posSemidefRpow s A = A) ∧
      (∀ s : ℝ, 0 < spectralVarianceConst s 1 2) :=
  ⟨1, PosDef.one, fun s ↦ ⟨posSemidefRpow_posDef PosDef.one s, posSemidefRpow_one_matrix s⟩,
    fun s ↦ spectralVarianceConst_pos zero_lt_one (by norm_num) s⟩

end Witnesses

end Matrix
