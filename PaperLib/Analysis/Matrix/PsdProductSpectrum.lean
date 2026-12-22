/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectrum, Real Semisimplicity, and Adapted Eigenbasis Contraction for PSD Matrix Products

For finite real positive-semidefinite matrices `A, B : Matrix ι ι ℝ`, the product `A * B` need not
be symmetric, yet it is isospectral to the symmetric positive-semidefinite square-root sandwich
`Matrix.sqrtSandwich A B = CFC.sqrt A * B * CFC.sqrt A` and is diagonalizable over `ℝ` with
nonnegative real eigenvalues bounded above by `‖sqrtSandwich A B‖ ≤ ‖A‖ * ‖B‖`.

## Main declarations

- **Square-root sandwich and spectral reality / sign-definiteness**:
  `Matrix.sqrtSandwich`, `Matrix.isHermitian_sqrtSandwich`, `Matrix.posSemidef_sqrtSandwich`,
  `Matrix.charpoly_mul_eq_charpoly_sqrtSandwich`,
  `Matrix.charpoly_neg_mul_eq_charpoly_neg_sqrtSandwich`,
  `Matrix.splits_charpoly_mul`, `Matrix.splits_charpoly_neg_mul`,
  `Matrix.mem_spectrum_real_mul_iff`, `Matrix.mem_spectrum_real_neg_mul_iff`,
  `Matrix.im_eq_zero_and_re_nonneg_of_mem_spectrum_complex_mul`,
  `Matrix.im_eq_zero_and_re_nonpos_of_mem_spectrum_complex_neg_mul`,
  `Matrix.nonneg_of_mem_spectrum_real_mul`, `Matrix.nonpos_of_mem_spectrum_real_neg_mul`,
  `Matrix.zero_mem_spectrum_neg_mul_of_transpose_mulVec_eq_zero`,
  `Matrix.isGreatest_spectrum_real_neg_mul_zero`,
  `Matrix.l2_opNorm_sqrt_sq`, `Matrix.l2_opNorm_sqrtSandwich_le`,
  `Matrix.neg_l2_opNorm_le_of_mem_spectrum_real_neg_mul`,
  `Matrix.isLeast_spectrum_real_neg_mul`,
  `Matrix.isUnit_one_sub_smul_neg_mul`, `Matrix.isUnit_one_add_smul_mul`.
- **Real semisimplicity and invariant-subspace diagonalizability**:
  `Matrix.mulVec_sq_sub_smul_eq_zero_imp`, `Matrix.isSemisimple_toEuclideanLin_mul`,
  `Matrix.iSup_eigenspace_toEuclideanLin_mul_eq_top`,
  `Matrix.iSup_eigenspace_restrict_mul_eq_top`.
- **Adapted eigenbasis norm and affine-pencil contraction on invariant subspaces**:
  `Matrix.basisL2Norm`, `Matrix.adaptedEigenbasis`, `Matrix.adaptedEigenbasisEig`,
  `Matrix.adaptedEigenbasisNorm`, `Matrix.adaptedEigenbasisNorm_affinePencil_le`,
  `Matrix.exists_adaptedEigenbasisNorm_contraction`,
  `Matrix.norm_pow_restrict_affinePencil_eq_of_mulVec_eq_zero`,
  `Matrix.exists_contraction_factor_lt_one_sub_of_ker_eq_bot`,
  `Matrix.abs_eigenvalue_restrict_affinePencil_lt_one_sub_of_ker_eq_bot`,
  `Matrix.spectralRadius_restrict_affinePencil_lt_one_sub_of_ker_eq_bot`.
- **Non-vacuity and sharpness witnesses**:
  `Matrix.psdProduct_asymmetric_finTwo_witness`,
  `Matrix.psdProduct_invariantSubspace_sharpness_finTwo`,
  `Matrix.psdProduct_invariantSubspace_finThree_witness`.

## References

* Debojjal Bagchi, Stephen D. Boyles, *Spectral analysis of the logit mapping and implications
  for stochastic user equilibrium algorithms*, arXiv:2605.21843 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Square-Root Sandwich, Characteristic Polynomials, and Real / Complex Spectra -/

section SandwichAndSpectrum

/-- The symmetric square-root sandwich `CFC.sqrt A * B * CFC.sqrt A` of `B` by `A`. -/
noncomputable def sqrtSandwich (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt A * B * CFC.sqrt A

/-- Definitional expansion of `Matrix.sqrtSandwich`. -/
theorem sqrtSandwich_def (A B : Matrix ι ι ℝ) :
    sqrtSandwich A B = CFC.sqrt A * B * CFC.sqrt A := rfl

@[simp, grind =]
theorem sqrtSandwich_zero_left (B : Matrix ι ι ℝ) : sqrtSandwich 0 B = 0 := by
  simp [sqrtSandwich]

@[simp, grind =]
theorem sqrtSandwich_zero_right (A : Matrix ι ι ℝ) : sqrtSandwich A 0 = 0 := by
  simp [sqrtSandwich]

@[simp, grind =]
theorem sqrtSandwich_one_left (B : Matrix ι ι ℝ) : sqrtSandwich 1 B = B := by
  simp [sqrtSandwich]

/-- For a positive-semidefinite matrix `A`, `sqrtSandwich A 1 = A`. -/
theorem sqrtSandwich_one_right {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    sqrtSandwich A 1 = A := by
  rw [sqrtSandwich, Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.nonneg]

@[simp, grind =]
theorem sqrtSandwich_neg_right (A B : Matrix ι ι ℝ) :
    sqrtSandwich A (-B) = -sqrtSandwich A B := by
  simp [sqrtSandwich]

/-- Sandwiching a symmetric matrix `B` between two copies of `CFC.sqrt A` yields a symmetric
(`IsHermitian`) matrix. -/
theorem isHermitian_sqrtSandwich (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (sqrtSandwich A B).IsHermitian :=
  isHermitian_sqrt_mul_mul_sqrt A hB

/-- Sandwiching a positive-semidefinite matrix `B` between two copies of `CFC.sqrt A` yields a
positive-semidefinite matrix. -/
theorem posSemidef_sqrtSandwich (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (sqrtSandwich A B).PosSemidef := by
  have hC : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [sqrtSandwich]
  nth_rw 1 [← hC]
  exact hB.conjTranspose_mul_mul_same (CFC.sqrt A)

/-- For positive-semidefinite `A`, `A * B` and `sqrtSandwich A B` have the same characteristic
polynomial. -/
theorem charpoly_mul_eq_charpoly_sqrtSandwich {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (B : Matrix ι ι ℝ) :
    (A * B).charpoly = (sqrtSandwich A B).charpoly := by
  calc
    (A * B).charpoly = ((CFC.sqrt A * CFC.sqrt A) * B).charpoly := by
      rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
    _ = (CFC.sqrt A * (CFC.sqrt A * B)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((CFC.sqrt A * B) * CFC.sqrt A).charpoly :=
      Matrix.charpoly_mul_comm (CFC.sqrt A) (CFC.sqrt A * B)
    _ = (sqrtSandwich A B).charpoly := rfl

/-- For positive-semidefinite `A`, `-(A * B)` and `-(sqrtSandwich A B)` have the same
characteristic polynomial. -/
theorem charpoly_neg_mul_eq_charpoly_neg_sqrtSandwich {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (B : Matrix ι ι ℝ) :
    (-(A * B)).charpoly = (-(sqrtSandwich A B)).charpoly := by
  rw [← Matrix.mul_neg, ← sqrtSandwich_neg_right]
  exact charpoly_mul_eq_charpoly_sqrtSandwich hA (-B)

/-- For positive-semidefinite `A` and symmetric `B`, `(A * B).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_mul {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (A * B).charpoly.Splits := by
  rw [charpoly_mul_eq_charpoly_sqrtSandwich hA B]
  exact (isHermitian_sqrtSandwich A hB).splits_charpoly

/-- For positive-semidefinite `A` and symmetric `B`, `(-(A * B)).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_neg_mul {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (-(A * B)).charpoly.Splits := by
  rw [charpoly_neg_mul_eq_charpoly_neg_sqrtSandwich hA B]
  exact (isHermitian_sqrtSandwich A hB).neg.splits_charpoly

/-- For positive-semidefinite `A`, `A * B` and `sqrtSandwich A B` have the same real spectrum. -/
theorem mem_spectrum_real_mul_iff {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (B : Matrix ι ι ℝ)
    (μ : ℝ) :
    μ ∈ spectrum ℝ (A * B) ↔ μ ∈ spectrum ℝ (sqrtSandwich A B) := by
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    charpoly_mul_eq_charpoly_sqrtSandwich hA B]

/-- For positive-semidefinite `A`, `μ ∈ spectrum ℝ (-(A * B))` if and only if
`-μ ∈ spectrum ℝ (sqrtSandwich A B)`. -/
theorem mem_spectrum_real_neg_mul_iff {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (B : Matrix ι ι ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ (-(A * B)) ↔ -μ ∈ spectrum ℝ (sqrtSandwich A B) := by
  rw [spectrum.mem_iff]
  have h : algebraMap ℝ (Matrix ι ι ℝ) μ - -(A * B) =
      -(algebraMap ℝ (Matrix ι ι ℝ) (-μ) - A * B) := by
    simp [sub_eq_add_neg, add_comm]
  rw [h, IsUnit.neg_iff, ← spectrum.mem_iff]
  exact mem_spectrum_real_mul_iff hA B (-μ)

private lemma roots_map_ofReal_of_splits {p : ℝ[X]} (hp_monic : p.Monic)
    (hp_splits : p.Splits) :
    (p.map Complex.ofRealHom).roots = p.roots.map Complex.ofReal := by
  conv_lhs => rw [hp_splits.eq_prod_roots_of_monic hp_monic]
  simp only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hmap : Multiset.map (fun x : ℝ ↦ X - C (Complex.ofRealHom x)) p.roots =
      Multiset.map (fun a : ℂ ↦ X - C a) (p.roots.map Complex.ofRealHom) :=
    (Multiset.map_map (fun a : ℂ ↦ X - C a) Complex.ofRealHom p.roots).symm
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- Every complex eigenvalue of `(A * B).map Complex.ofReal` is real and nonnegative when `A` and
`B` are positive semidefinite. -/
theorem im_eq_zero_and_re_nonneg_of_mem_spectrum_complex_mul
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((A * B).map Complex.ofReal)) :
    z.im = 0 ∧ 0 ≤ z.re := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot] at hz
  have hcp : ((A * B).map Complex.ofReal).charpoly =
      (sqrtSandwich A B).charpoly.map Complex.ofRealHom := by
    have hmap := Matrix.charpoly_map (A * B) Complex.ofRealHom
    rw [charpoly_mul_eq_charpoly_sqrtSandwich hA B] at hmap
    exact hmap
  rw [hcp] at hz
  set S := sqrtSandwich A B
  have hS : S.PosSemidef := posSemidef_sqrtSandwich A hB
  have hroots : (S.charpoly.map Complex.ofRealHom).roots =
      S.charpoly.roots.map Complex.ofReal :=
    roots_map_ofReal_of_splits S.charpoly_monic hS.isHermitian.splits_charpoly
  have hz_mem : z ∈ (S.charpoly.map Complex.ofRealHom).roots :=
    (Polynomial.mem_roots (S.charpoly_monic.map Complex.ofRealHom).ne_zero).mpr hz
  rw [hroots, Multiset.mem_map] at hz_mem
  obtain ⟨r, hr_mem, rfl⟩ := hz_mem
  have hr_spec : r ∈ spectrum ℝ S :=
    mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots S.charpoly_monic.ne_zero).mp hr_mem)
  rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues] at hr_spec
  obtain ⟨i, rfl⟩ := hr_spec
  exact ⟨Complex.ofReal_im _, hS.eigenvalues_nonneg i⟩

/-- Every complex eigenvalue of `(-(A * B)).map Complex.ofReal` is real and nonpositive when `A`
and `B` are positive semidefinite. -/
theorem im_eq_zero_and_re_nonpos_of_mem_spectrum_complex_neg_mul
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((-(A * B)).map Complex.ofReal)) :
    z.im = 0 ∧ z.re ≤ 0 := by
  have hneg : -z ∈ spectrum ℂ ((A * B).map Complex.ofReal) := by
    rw [spectrum.mem_iff] at hz ⊢
    have hmap : (-(A * B)).map Complex.ofReal = -((A * B).map Complex.ofReal) := by
      ext i j; simp
    have heq : algebraMap ℂ (Matrix ι ι ℂ) z - (-(A * B)).map Complex.ofReal =
        -(algebraMap ℂ (Matrix ι ι ℂ) (-z) - (A * B).map Complex.ofReal) := by
      rw [hmap]; simp [sub_eq_add_neg, add_comm]
    rwa [heq, IsUnit.neg_iff] at hz
  obtain ⟨him, hre⟩ := im_eq_zero_and_re_nonneg_of_mem_spectrum_complex_mul hA hB hneg
  exact ⟨by simpa using neg_eq_zero.mp him, by simpa using hre⟩

/-- Every real eigenvalue of `A * B` is nonnegative when `A` and `B` are positive
semidefinite. -/
theorem nonneg_of_mem_spectrum_real_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (A * B)) : 0 ≤ μ := by
  rw [mem_spectrum_real_mul_iff hA B μ] at hμ
  have hS := posSemidef_sqrtSandwich A hB
  rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact hS.eigenvalues_nonneg i

/-- Every real eigenvalue of `-(A * B)` is nonpositive when `A` and `B` are positive
semidefinite. -/
theorem nonpos_of_mem_spectrum_real_neg_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (-(A * B))) : μ ≤ 0 := by
  rw [mem_spectrum_real_neg_mul_iff hA B μ] at hμ
  have hS := posSemidef_sqrtSandwich A hB
  rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, hi⟩ := hμ
  have hnn : 0 ≤ -μ := hi ▸ hS.eigenvalues_nonneg i
  linarith

/-- If `v ≠ 0` satisfies `Aᵀ *ᵥ v = 0`, then `0` belongs to `spectrum ℝ (-(A * B))`. -/
theorem zero_mem_spectrum_neg_mul_of_transpose_mulVec_eq_zero
    {A : Matrix ι ι ℝ} (B : Matrix ι ι ℝ) {v : ι → ℝ} (hv : v ≠ 0) (hAv : Aᵀ *ᵥ v = 0) :
    (0 : ℝ) ∈ spectrum ℝ (-(A * B)) := by
  rw [spectrum.mem_iff]
  intro hunit
  have hunit' : IsUnit (A * B) := by simpa [sub_eq_add_neg] using hunit
  obtain ⟨U, hU⟩ := hunit'.exists_right_inv
  have hU_mul : A * (B * U) = 1 := by simpa [Matrix.mul_assoc] using hU
  have htr : (B * U)ᵀ * Aᵀ = 1 := by
    have h := congrArg Matrix.transpose hU_mul
    simpa [Matrix.transpose_mul] using h
  have hv0 : v = 0 := by
    calc v = (1 : Matrix ι ι ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((B * U)ᵀ * Aᵀ) *ᵥ v := by rw [htr]
      _ = (B * U)ᵀ *ᵥ (Aᵀ *ᵥ v) := (Matrix.mulVec_mulVec v (B * U)ᵀ Aᵀ).symm
      _ = (B * U)ᵀ *ᵥ 0 := by rw [hAv]
      _ = 0 := Matrix.mulVec_zero _
  exact hv hv0

/-- When `A` and `B` are positive semidefinite and `Aᵀ` has a nonzero kernel vector, `0` is the
greatest element of `spectrum ℝ (-(A * B))`. -/
theorem isGreatest_spectrum_real_neg_mul_zero
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {v : ι → ℝ} (hv : v ≠ 0) (hAv : Aᵀ *ᵥ v = 0) : IsGreatest (spectrum ℝ (-(A * B))) 0 :=
  ⟨zero_mem_spectrum_neg_mul_of_transpose_mulVec_eq_zero B hv hAv,
    fun _ hμ ↦ nonpos_of_mem_spectrum_real_neg_mul hA hB hμ⟩

/-- For positive-semidefinite `A`, `‖CFC.sqrt A‖ ^ 2 = ‖A‖` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_sqrt_sq {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
  have hherm : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hmul : ‖(CFC.sqrt A)ᴴ * CFC.sqrt A‖ = ‖CFC.sqrt A‖ ^ 2 := by
    simpa only [sq] using l2_opNorm_conjTranspose_mul_self (CFC.sqrt A)
  rw [← hmul, hherm, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- For positive-semidefinite `A`, `‖sqrtSandwich A B‖ ≤ ‖A‖ * ‖B‖` in
`Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_sqrtSandwich_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (B : Matrix ι ι ℝ) :
    ‖sqrtSandwich A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [sqrtSandwich]
  calc ‖CFC.sqrt A * B * CFC.sqrt A‖ ≤ ‖CFC.sqrt A * B‖ * ‖CFC.sqrt A‖ := norm_mul_le _ _
    _ ≤ (‖CFC.sqrt A‖ * ‖B‖) * ‖CFC.sqrt A‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖CFC.sqrt A‖ ^ 2 * ‖B‖ := by ring
    _ = ‖A‖ * ‖B‖ := by rw [l2_opNorm_sqrt_sq hA]

private lemma abs_le_l2_opNorm_of_mem_spectrum_real_hermitian
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {μ : ℝ} (hμ : μ ∈ spectrum ℝ S) : |μ| ≤ ‖S‖ := by
  rw [hS.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  rw [hS.l2_opNorm_eq_norm_eigenvalues]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hS.eigenvalues i

/-- For positive-semidefinite `A` and `B`, every `μ ∈ spectrum ℝ (-(A * B))` satisfies
`-(‖A‖ * ‖B‖) ≤ μ`. -/
theorem neg_l2_opNorm_le_of_mem_spectrum_real_neg_mul
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (-(A * B))) : -(‖A‖ * ‖B‖) ≤ μ := by
  rw [mem_spectrum_real_neg_mul_iff hA B μ] at hμ
  have habs := abs_le_l2_opNorm_of_mem_spectrum_real_hermitian
    (isHermitian_sqrtSandwich A hB.isHermitian) hμ
  have hneg : -μ ≤ ‖sqrtSandwich A B‖ := (abs_le.mp habs).2
  have hle : ‖sqrtSandwich A B‖ ≤ ‖A‖ * ‖B‖ := l2_opNorm_sqrtSandwich_le hA B
  linarith

/-- On a nonempty index type `ι`, `-‖sqrtSandwich A B‖` is the least element of
`spectrum ℝ (-(A * B))`. -/
theorem isLeast_spectrum_real_neg_mul [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast (spectrum ℝ (-(A * B))) (-‖sqrtSandwich A B‖) := by
  set S := sqrtSandwich A B
  have hS : S.PosSemidef := posSemidef_sqrtSandwich A hB
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hnorm : ‖S‖ = hS.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
    rw [hS.l2_opNorm_eq_eigenvalues₀_zero]; simp [IsHermitian.eigenvalues, e]
  have hmemS : ‖S‖ ∈ spectrum ℝ S := by
    rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨e ⟨0, Fintype.card_pos⟩, hnorm.symm⟩
  refine ⟨(mem_spectrum_real_neg_mul_iff hA B (-‖S‖)).mpr (by simpa using hmemS), ?_⟩
  intro μ hμ
  rw [mem_spectrum_real_neg_mul_iff hA B μ] at hμ
  have habs := abs_le_l2_opNorm_of_mem_spectrum_real_hermitian hS.isHermitian hμ
  linarith [(abs_le.mp habs).2]

/-- For positive-semidefinite `A` and `B` and any `c ≥ 0`, `1 - c • (-(A * B))` is invertible. -/
theorem isUnit_one_sub_smul_neg_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 - c • (-(A * B))) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hnot : c⁻¹ ∉ spectrum ℝ (-(A * B)) := fun hmem ↦ by
      have hle := nonpos_of_mem_spectrum_real_neg_mul hA hB hmem
      exact absurd hle (not_le_of_gt (inv_pos.mpr hc_pos))
    rw [spectrum.mem_iff, not_not] at hnot
    have hunit_c : IsUnit (algebraMap ℝ (Matrix ι ι ℝ) c) :=
      RingHom.isUnit_map (algebraMap ℝ (Matrix ι ι ℝ)) (Ne.isUnit hc_pos.ne')
    have hmul : IsUnit (algebraMap ℝ (Matrix ι ι ℝ) c *
        (algebraMap ℝ (Matrix ι ι ℝ) c⁻¹ - -(A * B))) := hunit_c.mul hnot
    have heq : algebraMap ℝ (Matrix ι ι ℝ) c *
        (algebraMap ℝ (Matrix ι ι ℝ) c⁻¹ - -(A * B)) = 1 - c • (-(A * B)) := by
      rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
        mul_inv_cancel₀ hc_pos.ne', one_smul]
    rwa [heq] at hmul

/-- For positive-semidefinite `A` and `B` and any `c ≥ 0`, `1 + c • (A * B)` is invertible. -/
theorem isUnit_one_add_smul_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • (A * B)) := by
  simpa [sub_neg_eq_add] using isUnit_one_sub_smul_neg_mul hA hB hc

end SandwichAndSpectrum

/-! ### 2. Real Semisimplicity and Invariant-Subspace Diagonalizability -/

section Semisimplicity

private lemma mulVec_dotProduct_symm {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : Mᵀ = M) (u v : κ → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]

/-- For positive-semidefinite `A` and `B`, every generalized eigenvector of index `2` of `A * B`
is already a genuine eigenvector: `((A * B - μ • 1) ^ 2) *ᵥ v = 0 → (A * B - μ • 1) *ᵥ v = 0`. -/
theorem mulVec_sq_sub_smul_eq_zero_imp {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (μ : ℝ) (v : ι → ℝ)
    (hv : ((A * B - μ • 1) ^ 2) *ᵥ v = 0) :
    (A * B - μ • 1) *ᵥ v = 0 := by
  obtain ⟨C, hCT, hCC⟩ : ∃ C : Matrix ι ι ℝ, Cᵀ = C ∧ C * C = A :=
    ⟨CFC.sqrt A, by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg⟩
  obtain ⟨D, hDT, hDD⟩ : ∃ D : Matrix ι ι ℝ, Dᵀ = D ∧ D * D = B :=
    ⟨CFC.sqrt B, by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self B hB.nonneg⟩
  have hC2 : ∀ z : ι → ℝ, C *ᵥ (C *ᵥ z) = A *ᵥ z := fun z ↦ by rw [Matrix.mulVec_mulVec, hCC]
  have hD2 : ∀ z : ι → ℝ, D *ᵥ (D *ᵥ z) = B *ᵥ z := fun z ↦ by rw [Matrix.mulVec_mulVec, hDD]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp only [zero_smul, sub_zero, sq] at hv ⊢
    have hv' : A *ᵥ (B *ᵥ (A *ᵥ (B *ᵥ v))) = 0 := by
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hv
    set u := D *ᵥ (A *ᵥ (B *ᵥ v))
    have hu0 : u = 0 := by
      rw [← dotProduct_self_eq_zero]
      calc
        u ⬝ᵥ u = (D *ᵥ (A *ᵥ (B *ᵥ v))) ⬝ᵥ (D *ᵥ (A *ᵥ (B *ᵥ v))) := rfl
        _ = (A *ᵥ (B *ᵥ v)) ⬝ᵥ (D *ᵥ (D *ᵥ (A *ᵥ (B *ᵥ v)))) := mulVec_dotProduct_symm hDT _ _
        _ = (C *ᵥ (C *ᵥ (B *ᵥ v))) ⬝ᵥ (B *ᵥ (A *ᵥ (B *ᵥ v))) := by rw [hD2, ← hC2]
        _ = (C *ᵥ (B *ᵥ v)) ⬝ᵥ (C *ᵥ (B *ᵥ (A *ᵥ (B *ᵥ v)))) := mulVec_dotProduct_symm hCT _ _
        _ = (B *ᵥ v) ⬝ᵥ (C *ᵥ (C *ᵥ (B *ᵥ (A *ᵥ (B *ᵥ v))))) := mulVec_dotProduct_symm hCT _ _
        _ = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ (A *ᵥ (B *ᵥ v)))) := by rw [hC2]
        _ = 0 := by rw [hv', dotProduct_zero]
    set y := C *ᵥ (B *ᵥ v)
    have hy0 : y = 0 := by
      rw [← dotProduct_self_eq_zero]
      calc
        y ⬝ᵥ y = (C *ᵥ (B *ᵥ v)) ⬝ᵥ (C *ᵥ (B *ᵥ v)) := rfl
        _ = (B *ᵥ v) ⬝ᵥ (C *ᵥ (C *ᵥ (B *ᵥ v))) := mulVec_dotProduct_symm hCT _ _
        _ = (D *ᵥ (D *ᵥ v)) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by rw [hC2, ← hD2]
        _ = (D *ᵥ v) ⬝ᵥ u := mulVec_dotProduct_symm hDT _ _
        _ = 0 := by rw [hu0, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, ← hC2]
    change C *ᵥ y = 0
    rw [hy0, Matrix.mulVec_zero]
  · set w := (A * B - μ • 1) *ᵥ v
    have hw_eig : (A * B) *ᵥ w = μ • w := by
      have hsub : (A * B - μ • 1) *ᵥ w = 0 := by simpa only [w, sq, Matrix.mulVec_mulVec] using hv
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    have hv_rel : (A * B) *ᵥ v - μ • v = w := by
      simp only [w, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    set N : Matrix ι ι ℝ := D * C * C * D
    have hNT : (N - μ • 1)ᵀ = N - μ • 1 := by
      simp [N, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, hCT, hDT, Matrix.mul_assoc]
    have hN_act : ∀ z : ι → ℝ, N *ᵥ (D *ᵥ z) = D *ᵥ ((A * B) *ᵥ z) := fun z ↦ by
      dsimp only [N]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hD2, hC2, Matrix.mulVec_mulVec z A B]
    have hNv : (N - μ • 1) *ᵥ (D *ᵥ v) = D *ᵥ w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hN_act v, ← Matrix.mulVec_smul,
        ← Matrix.mulVec_sub, hv_rel]
    have hNw : (N - μ • 1) *ᵥ (D *ᵥ w) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hN_act w, hw_eig,
        Matrix.mulVec_smul, sub_self]
    have hDw0 : D *ᵥ w = 0 := by
      rw [← dotProduct_self_eq_zero]
      calc
        (D *ᵥ w) ⬝ᵥ (D *ᵥ w)
          = ((N - μ • 1) *ᵥ (D *ᵥ v)) ⬝ᵥ (D *ᵥ w) := by rw [hNv]
        _ = (D *ᵥ v) ⬝ᵥ ((N - μ • 1) *ᵥ (D *ᵥ w)) := mulVec_dotProduct_symm hNT _ _
        _ = 0 := by rw [hNw, dotProduct_zero]
    have hμw : μ • w = 0 := by
      calc
        μ • w = (A * B) *ᵥ w := hw_eig.symm
        _ = A *ᵥ (D *ᵥ (D *ᵥ w)) := by rw [← Matrix.mulVec_mulVec, ← hD2]
        _ = 0 := by rw [hDw0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact (smul_eq_zero.mp hμw).resolve_left hμ

private noncomputable def toEuclideanLinAlgHom :
    Matrix ι ι ℝ →ₐ[ℝ] Module.End ℝ (EuclideanSpace ℝ ι) where
  toFun := Matrix.toEuclideanLin
  map_one' := by ext1 x; apply WithLp.ofLp_injective 2; simp
  map_mul' _ _ := by ext1 x; apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
  map_zero' := by ext1 x; apply WithLp.ofLp_injective 2; simp
  map_add' _ _ := by ext1 x; apply WithLp.ofLp_injective 2; simp [toLpLin_apply]
  commutes' _ := by ext1 x; apply WithLp.ofLp_injective 2; simp [Algebra.algebraMap_eq_smul_one]

private lemma toEuclideanLin_sq_sub_smul_eq_zero_imp
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (μ : ℝ) (x : EuclideanSpace ℝ ι)
    (hx : (((A * B).toEuclideanLin - μ • (1 : Module.End ℝ (EuclideanSpace ℝ ι))) ^ 2) x = 0) :
    ((A * B).toEuclideanLin - μ • (1 : Module.End ℝ (EuclideanSpace ℝ ι))) x = 0 := by
  have hlin : ∀ y : EuclideanSpace ℝ ι,
      (((A * B).toEuclideanLin - μ • (1 : Module.End ℝ (EuclideanSpace ℝ ι))) y).ofLp =
        (A * B - μ • 1) *ᵥ y.ofLp := fun y ↦ by
    simp [toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]
  apply WithLp.ofLp_injective 2
  rw [hlin x, WithLp.ofLp_zero]
  refine mulVec_sq_sub_smul_eq_zero_imp hA hB μ x.ofLp ?_
  have hx' := congrArg WithLp.ofLp hx
  rw [sq, mul_apply_eq_comp, hlin, hlin, WithLp.ofLp_zero] at hx'
  rw [sq, ← Matrix.mulVec_mulVec]
  exact hx'

private lemma aeval_sub_C_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (μ : ℝ) (x : V) : Polynomial.aeval f (X - C μ) x = (f - μ • 1) x := by
  simp [Algebra.algebraMap_eq_smul_one]

private lemma aeval_prod_toFinset_eq_zero_of_aeval_multiset_prod_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V)
    (hsq : ∀ μ : ℝ, ∀ x : V,
      ((f - μ • (1 : Module.End ℝ V)) ^ 2 : Module.End ℝ V) x = 0 → (f - μ • 1) x = 0) :
    ∀ (m : Multiset ℝ) (x : V),
      Polynomial.aeval f (m.map (fun μ ↦ X - C μ)).prod x = 0 →
      Polynomial.aeval f (∏ μ ∈ m.toFinset, (X - C μ)) x = 0 := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro x hx; simpa using hx
  | cons a m ih =>
      intro x hx
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul,
        mul_apply_eq_comp, aeval_sub_C_apply] at hx
      have hih := ih ((f - a • 1) x) hx
      by_cases ha : a ∈ m
      · rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr ha)]
        have ha' : a ∈ m.toFinset := Multiset.mem_toFinset.mpr ha
        rw [← Finset.mul_prod_erase m.toFinset (fun μ ↦ X - C μ) ha'] at hih ⊢
        set P := ∏ μ ∈ m.toFinset.erase a, (X - C μ)
        have heq1 : (X - C a) ^ 2 * P = (X - C a) * P * (X - C a) := by ring
        have hsq' : ((f - a • (1 : Module.End ℝ V)) ^ 2 : Module.End ℝ V)
            (Polynomial.aeval f P x) = 0 := by
          have h1 : Polynomial.aeval f ((X - C a) ^ 2 * P) x = 0 := by
            rw [heq1, map_mul, mul_apply_eq_comp, aeval_sub_C_apply]
            exact hih
          simpa [sq, Algebra.algebraMap_eq_smul_one, map_mul, mul_apply_eq_comp] using h1
        rw [map_mul, mul_apply_eq_comp, aeval_sub_C_apply]
        exact hsq a _ hsq'
      · have ha' : a ∉ m.toFinset := fun h ↦ ha (Multiset.mem_toFinset.mp h)
        rw [Multiset.toFinset_cons, Finset.prod_insert ha', mul_comm, map_mul,
          mul_apply_eq_comp, aeval_sub_C_apply]
        exact hih

private lemma isCoprime_X_sub_C {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a : ℝ[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have h1 : C ((b - a)⁻¹ * (b - a)) = (1 : ℝ[X]) :=
    by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
  rw [← h1, map_mul, map_sub]; ring

private lemma squarefree_prod_X_sub_C (s : Finset ℝ) :
    Squarefree (∏ μ ∈ s, (X - C μ : ℝ[X])) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (f := fun μ : ℝ ↦ (X - C μ : ℝ[X]))
    (fun _ _ _ _ hne ↦ (isCoprime_X_sub_C hne).isRelPrime)
    (fun μ _ ↦ (Polynomial.irreducible_X_sub_C μ).squarefree)

private lemma aeval_prod_roots_toFinset_toEuclideanLin_mul
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Polynomial.aeval (A * B).toEuclideanLin
      (∏ μ ∈ (A * B).charpoly.roots.toFinset, (X - C μ)) = 0 := by
  ext1 x; rw [LinearMap.zero_apply]
  refine aeval_prod_toFinset_eq_zero_of_aeval_multiset_prod_eq_zero
    (A * B).toEuclideanLin (toEuclideanLin_sq_sub_smul_eq_zero_imp hA hB)
    (A * B).charpoly.roots x ?_
  have hsplit : (A * B).charpoly.Splits := splits_charpoly_mul hA hB.isHermitian
  rw [← hsplit.eq_prod_roots_of_monic (A * B).charpoly_monic]
  have haeval : Polynomial.aeval (A * B).toEuclideanLin (A * B).charpoly = 0 := by
    change Polynomial.aeval (toEuclideanLinAlgHom (A * B)) (A * B).charpoly = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  rw [haeval, LinearMap.zero_apply]

/-- For positive-semidefinite `A` and `B`, `(A * B).toEuclideanLin` is semisimple over `ℝ`. -/
theorem isSemisimple_toEuclideanLin_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : Module.End.IsSemisimple (A * B).toEuclideanLin :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (squarefree_prod_X_sub_C (A * B).charpoly.roots.toFinset)
    (aeval_prod_roots_toFinset_toEuclideanLin_mul hA hB)

private lemma mem_iSup_eigenspace_of_aeval_prod_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) :
    ∀ (s : Finset ℝ) (x : V), Polynomial.aeval f (∏ μ ∈ s, (X - C μ : ℝ[X])) x = 0 →
      x ∈ ⨆ μ ∈ s, Module.End.eigenspace f μ := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro x hx
      rw [Finset.prod_empty, map_one, one_apply_eq_self] at hx
      rw [hx]
      exact Submodule.zero_mem _
  | insert a s ha ih =>
      intro x hx
      rw [Finset.prod_insert ha] at hx
      set P : ℝ[X] := ∏ μ ∈ s, (X - C μ)
      have hcop : IsCoprime (X - C a) P :=
        IsCoprime.prod_right fun μ hμ ↦ isCoprime_X_sub_C (fun h ↦ ha (h ▸ hμ))
      obtain ⟨U, Vp, hUV⟩ := hcop
      have hx_decomp : x =
          Polynomial.aeval f Vp (Polynomial.aeval f P x) +
          Polynomial.aeval f U ((f - a • 1) x) := by
        have h1 : Polynomial.aeval f (U * (X - C a) + Vp * P) x = x := by
          rw [hUV, map_one, one_apply_eq_self]
        rw [map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
          mul_apply_eq_comp, aeval_sub_C_apply, add_comm] at h1
        exact h1.symm
      have hx2 : Polynomial.aeval f U ((f - a • 1) x) ∈ ⨆ μ ∈ s, Module.End.eigenspace f μ := by
        refine ih _ ?_
        have hU : Polynomial.aeval f (U * ((X - C a) * P)) x = 0 := by
          rw [map_mul, mul_apply_eq_comp, hx, map_zero]
        have heq : U * ((X - C a) * P) = P * U * (X - C a) := by ring
        rwa [heq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, aeval_sub_C_apply] at hU
      have hx1 : Polynomial.aeval f Vp (Polynomial.aeval f P x) ∈
          Module.End.eigenspace f a := by
        rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
        have hVp : Polynomial.aeval f (Vp * ((X - C a) * P)) x = 0 := by
          rw [map_mul, mul_apply_eq_comp, hx, map_zero]
        have heq : Vp * ((X - C a) * P) = (X - C a) * Vp * P := by ring
        rw [heq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, aeval_sub_C_apply] at hVp
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using hVp
      rw [Finset.iSup_insert, hx_decomp]
      exact Submodule.add_mem_sup hx1 hx2

/-- For positive-semidefinite `A` and `B`, the real eigenspaces of `(A * B).toEuclideanLin` span
`EuclideanSpace ℝ ι`. -/
theorem iSup_eigenspace_toEuclideanLin_mul_eq_top {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ⨆ μ : ℝ, Module.End.eigenspace (A * B).toEuclideanLin μ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx := mem_iSup_eigenspace_of_aeval_prod_eq_zero (A * B).toEuclideanLin
    (A * B).charpoly.roots.toFinset x
    (by rw [aeval_prod_roots_toFinset_toEuclideanLin_mul hA hB, LinearMap.zero_apply])
  exact iSup₂_le (fun μ _ ↦ le_iSup (Module.End.eigenspace (A * B).toEuclideanLin) μ) hx

/-- For positive-semidefinite `A` and `B` and any `(A * B).toEuclideanLin`-invariant submodule
`W`, the real eigenspaces of the restricted operator `LinearMap.restrict (A * B).toEuclideanLin hW`
span `W`. -/
theorem iSup_eigenspace_restrict_mul_eq_top {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    ⨆ μ : ℝ, Module.End.eigenspace (LinearMap.restrict (A * B).toEuclideanLin hW) μ = ⊤ := by
  have hgen : ⨆ μ : ℝ, Module.End.maxGenEigenspace (A * B).toEuclideanLin μ = ⊤ := by
    rw [eq_top_iff, ← iSup_eigenspace_toEuclideanLin_mul_eq_top hA hB]
    exact iSup_mono fun μ ↦ (Module.End.genEigenspace (A * B).toEuclideanLin μ).mono le_top
  have hres := Module.End.genEigenspace_restrict_eq_top hW hgen
  have hss : Module.End.IsSemisimple (LinearMap.restrict (A * B).toEuclideanLin hW) :=
    (isSemisimple_toEuclideanLin_mul hA hB).restrict hW
  simpa only [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using hres

end Semisimplicity

/-! ### 3. Adapted Eigenbasis Norm and Affine-Pencil Contraction on Invariant Subspaces -/

section AdaptedEigenbasisContraction

/-- The `ℓ²` coordinate norm of `x : W` with respect to a finite basis `b : Module.Basis J ℝ W`. -/
noncomputable def basisL2Norm {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (x : W) : ℝ :=
  ‖(EuclideanSpace.equiv J ℝ).symm (b.repr x)‖

/-- Definitional expansion of `Matrix.basisL2Norm`. -/
theorem basisL2Norm_def {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (x : W) :
    basisL2Norm b x = ‖(EuclideanSpace.equiv J ℝ).symm (b.repr x)‖ := rfl

/-- Squared `Matrix.basisL2Norm` as the sum of squared basis coordinates. -/
theorem basisL2Norm_sq {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (x : W) : basisL2Norm b x ^ 2 = ∑ j : J, b.repr x j ^ 2 := by
  simp [basisL2Norm, EuclideanSpace.norm_sq_eq]

/-- Nonnegativity of `Matrix.basisL2Norm`. -/
theorem basisL2Norm_nonneg {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (x : W) : 0 ≤ basisL2Norm b x := norm_nonneg _

/-- Triangle inequality for `Matrix.basisL2Norm`. -/
theorem basisL2Norm_add_le {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (x y : W) :
    basisL2Norm b (x + y) ≤ basisL2Norm b x + basisL2Norm b y := by
  have hadd : (EuclideanSpace.equiv J ℝ).symm (b.repr (x + y)) =
      (EuclideanSpace.equiv J ℝ).symm (b.repr x) +
        (EuclideanSpace.equiv J ℝ).symm (b.repr y) := by ext j; simp
  rw [basisL2Norm, basisL2Norm, basisL2Norm, hadd]
  exact norm_add_le _ _

/-- Positive homogeneity for `Matrix.basisL2Norm`. -/
theorem basisL2Norm_smul {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (r : ℝ) (x : W) :
    basisL2Norm b (r • x) = |r| * basisL2Norm b x := by
  have hsmul : (EuclideanSpace.equiv J ℝ).symm (b.repr (r • x)) =
      r • (EuclideanSpace.equiv J ℝ).symm (b.repr x) := by ext j; simp
  rw [basisL2Norm, basisL2Norm, hsmul, norm_smul, Real.norm_eq_abs]

/-- Definiteness for `Matrix.basisL2Norm`. -/
theorem basisL2Norm_eq_zero_iff {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (x : W) : basisL2Norm b x = 0 ↔ x = 0 := by
  simp [basisL2Norm]

/-- Equivalence of `Matrix.basisL2Norm b` with the ambient norm on a finite-dimensional real normed
space `W`. -/
theorem exists_norm_equiv_basisL2Norm {W J : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Fintype J] (b : Module.Basis J ℝ W) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : W, c₁ * ‖x‖ ≤ basisL2Norm b x ∧ basisL2Norm b x ≤ c₂ * ‖x‖ := by
  let Φ : W ≃ₗ[ℝ] EuclideanSpace ℝ J :=
    (b.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ J)).trans
      (EuclideanSpace.equiv J ℝ).symm.toLinearEquiv
  let ΦL : W ≃L[ℝ] EuclideanSpace ℝ J := Φ.toContinuousLinearEquiv
  have hΦ : ∀ x : W, basisL2Norm b x = ‖ΦL x‖ := fun _ ↦ rfl
  let c₂ : ℝ := ‖(ΦL : W →L[ℝ] EuclideanSpace ℝ J)‖ + 1
  let c₁ : ℝ := (‖(ΦL.symm : EuclideanSpace ℝ J →L[ℝ] W)‖ + 1)⁻¹
  have hc₂ : 0 < c₂ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hc₁ : 0 < c₁ := inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  refine ⟨c₁, c₂, hc₁, hc₂, fun x ↦ ⟨?_, ?_⟩⟩
  · have hx : ‖x‖ = ‖ΦL.symm (ΦL x)‖ := by simp
    have hbound : ‖ΦL.symm (ΦL x)‖ ≤
        (‖(ΦL.symm : EuclideanSpace ℝ J →L[ℝ] W)‖ + 1) * ‖ΦL x‖ :=
      ((ΦL.symm : EuclideanSpace ℝ J →L[ℝ] W).le_opNorm (ΦL x)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    rw [hΦ, hx]
    exact (inv_mul_le_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)).mpr hbound
  · rw [hΦ]
    exact ((ΦL : W →L[ℝ] EuclideanSpace ℝ J).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

private lemma basisL2Norm_diag_map_le {W J : Type*} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (b : Module.Basis J ℝ W) (f : Module.End ℝ W) (eig : J → ℝ)
    (hf : ∀ j : J, f (b j) = eig j • b j) {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hθ : ∀ j : J, |eig j| ≤ θ) (x : W) : basisL2Norm b (f x) ≤ θ * basisL2Norm b x := by
  have hrepr : ∀ j : J, b.repr (f x) j = eig j * b.repr x j := fun j ↦ by
    classical
    have hsum : ∀ (s : Finset J) (g : J → W),
        b.repr (f (∑ c ∈ s, g c)) j = ∑ c ∈ s, b.repr (f (g c)) j := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, map_add, map_add, add_apply, ih, Finset.sum_insert ha]
    conv_lhs => rw [← b.sum_repr x]
    rw [hsum]
    simp only [map_smul, hf, smul_smul, Module.Basis.repr_self, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun c _ hc ↦ by simp [Finsupp.single_eq_of_ne hc.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, mul_one, mul_comm]
  refine le_of_sq_le_sq ?_ (mul_nonneg hθ_nn (basisL2Norm_nonneg b x))
  rw [mul_pow, basisL2Norm_sq, basisL2Norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hrepr j, mul_pow, ← sq_abs (eig j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hθ j) 2) (sq_nonneg _)

private lemma coe_aeval_restrict {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) {W : Submodule ℝ V} (hW : ∀ x ∈ W, f x ∈ W) :
    ∀ (p : ℝ[X]) (x : W),
      ((Polynomial.aeval (LinearMap.restrict f hW) p x : W) : V) =
        Polynomial.aeval f p (x : V) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      intro x; simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ihp, ihq]
  | monomial n a =>
      intro x
      have hrestrict : ∀ z : W, (((LinearMap.restrict f hW) z : W) : V) = f (z : V) :=
        fun _ ↦ rfl
      have hpow : ∀ (k : ℕ) (y : W),
          (((LinearMap.restrict f hW ^ k) y : W) : V) = (f ^ k) (y : V) := by
        intro k
        induction k with
        | zero => intro y; rfl
        | succ k ihk =>
            intro y
            rw [pow_succ', mul_apply_eq_comp, hrestrict, ihk, pow_succ', mul_apply_eq_comp]
      simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self, SetLike.val_smul, hpow]

/-- On any `(A * B).toEuclideanLin`-invariant submodule `W`, the eigenspaces indexed by the
roots of `(A * B).charpoly` span `W`. -/
theorem iSup_eigenspace_restrict_roots_eq_top {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    ⨆ μ : (A * B).charpoly.roots.toFinset,
      Module.End.eigenspace (LinearMap.restrict (A * B).toEuclideanLin hW) μ.val = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have haeval : Polynomial.aeval (LinearMap.restrict (A * B).toEuclideanLin hW)
      (∏ μ ∈ (A * B).charpoly.roots.toFinset, (X - C μ)) x = 0 := by
    ext1
    rw [coe_aeval_restrict, aeval_prod_roots_toFinset_toEuclideanLin_mul hA hB]
    rfl
  have hx := mem_iSup_eigenspace_of_aeval_prod_eq_zero
    (LinearMap.restrict (A * B).toEuclideanLin hW)
    (A * B).charpoly.roots.toFinset x haeval
  rw [iSup_subtype]
  exact hx

/-- Index type for the constructed real eigenbasis of an `(A * B).toEuclideanLin`-invariant
submodule `W`. -/
noncomputable def adaptedEigenbasisIndex (A B : Matrix ι ι ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    Type :=
  (μ : (A * B).charpoly.roots.toFinset) ×
    Fin (Module.finrank ℝ
      (Module.End.eigenspace (LinearMap.restrict (A * B).toEuclideanLin hW) μ.val))

/-- Finite index instance for `Matrix.adaptedEigenbasisIndex`. -/
noncomputable instance instFintypeAdaptedEigenbasisIndex (A B : Matrix ι ι ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    Fintype (adaptedEigenbasisIndex A B W hW) :=
  inferInstanceAs (Fintype ((μ : (A * B).charpoly.roots.toFinset) ×
    Fin (Module.finrank ℝ
      (Module.End.eigenspace (LinearMap.restrict (A * B).toEuclideanLin hW) μ.val))))

/-- Decidable equality instance for `Matrix.adaptedEigenbasisIndex`. -/
noncomputable instance instDecidableEqAdaptedEigenbasisIndex (A B : Matrix ι ι ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    DecidableEq (adaptedEigenbasisIndex A B W hW) :=
  inferInstanceAs (DecidableEq ((μ : (A * B).charpoly.roots.toFinset) ×
    Fin (Module.finrank ℝ
      (Module.End.eigenspace (LinearMap.restrict (A * B).toEuclideanLin hW) μ.val))))

/-- Constructed real eigenbasis of an `(A * B).toEuclideanLin`-invariant submodule `W`. -/
noncomputable def adaptedEigenbasis {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    Module.Basis (adaptedEigenbasisIndex A B W hW) ℝ W :=
  let T_W : Module.End ℝ W := LinearMap.restrict (A * B).toEuclideanLin hW
  let hIndep : iSupIndep (fun μ : (A * B).charpoly.roots.toFinset ↦
      Module.End.eigenspace T_W μ.val) :=
    (Module.End.eigenspaces_iSupIndep T_W).comp Subtype.coe_injective
  let hSup : ⨆ μ : (A * B).charpoly.roots.toFinset, Module.End.eigenspace T_W μ.val = ⊤ :=
    iSup_eigenspace_restrict_roots_eq_top hA hB hW
  let b : ∀ μ : (A * B).charpoly.roots.toFinset,
      Module.Basis (Fin (Module.finrank ℝ (Module.End.eigenspace T_W μ.val))) ℝ
        (Module.End.eigenspace T_W μ.val) :=
    fun μ ↦ Module.finBasis ℝ (Module.End.eigenspace T_W μ.val)
  (DFinsupp.basis b).map (hIndep.linearEquiv hSup)

/-- Eigenvalue associated with each index `j` of `Matrix.adaptedEigenbasis`. -/
noncomputable def adaptedEigenbasisEig (A B : Matrix ι ι ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (j : adaptedEigenbasisIndex A B W hW) : ℝ :=
  j.1.val

/-- Every vector of `Matrix.adaptedEigenbasis` is an eigenvector of the restricted operator
`LinearMap.restrict (A * B).toEuclideanLin hW`. -/
theorem restrict_mul_adaptedEigenbasis {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (j : adaptedEigenbasisIndex A B W hW) :
    LinearMap.restrict (A * B).toEuclideanLin hW (adaptedEigenbasis hA hB hW j) =
      adaptedEigenbasisEig A B W hW j • adaptedEigenbasis hA hB hW j := by
  rcases j with ⟨μ, k⟩
  let T_W : Module.End ℝ W := LinearMap.restrict (A * B).toEuclideanLin hW
  let b : ∀ ν : (A * B).charpoly.roots.toFinset,
      Module.Basis (Fin (Module.finrank ℝ (Module.End.eigenspace T_W ν.val))) ℝ
        (Module.End.eigenspace T_W ν.val) :=
    fun ν ↦ Module.finBasis ℝ (Module.End.eigenspace T_W ν.val)
  have hsingle : DFinsupp.basis b ⟨μ, k⟩ = DFinsupp.single μ (b μ k) := by
    rw [Module.Basis.apply_eq_iff]
    ext ⟨ν, l⟩
    by_cases h : μ = ν
    · subst h; simp [DFinsupp.basis, Finsupp.single_apply]
    · simp [DFinsupp.basis, h]
  have hvec : adaptedEigenbasis hA hB hW ⟨μ, k⟩ =
      ((b μ k : Module.End.eigenspace T_W μ.val) : W) := by
    change ((DFinsupp.basis b).map _) ⟨μ, k⟩ = _
    rw [Module.Basis.map_apply, hsingle, iSupIndep.linearEquiv_apply,
      DFinsupp.sumAddHom_single]
    rfl
  change T_W (adaptedEigenbasis hA hB hW ⟨μ, k⟩) = _
  rw [hvec]
  exact Module.End.mem_eigenspace_iff.mp (b μ k).property

/-- Every eigenvalue of `Matrix.adaptedEigenbasis` belongs to `spectrum ℝ (A * B)`. -/
theorem adaptedEigenbasisEig_mem_spectrum {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (j : adaptedEigenbasisIndex A B W hW) :
    adaptedEigenbasisEig A B W hW j ∈ spectrum ℝ (A * B) := by
  have heig := restrict_mul_adaptedEigenbasis hA hB hW j
  have hne : adaptedEigenbasis hA hB hW j ≠ 0 := (adaptedEigenbasis hA hB hW).ne_zero j
  have hne' : ((adaptedEigenbasis hA hB hW j : W) : EuclideanSpace ℝ ι) ≠ 0 :=
    fun h ↦ hne (Subtype.ext h)
  have heig' : (A * B).toEuclideanLin (adaptedEigenbasis hA hB hW j : W) =
      adaptedEigenbasisEig A B W hW j • ((adaptedEigenbasis hA hB hW j : W) : EuclideanSpace ℝ ι) :=
    congrArg Subtype.val heig
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨U, hU⟩ := hunit.exists_left_inv
  have hmul : (algebraMap ℝ (Matrix ι ι ℝ) (adaptedEigenbasisEig A B W hW j) - A * B) *ᵥ
      (adaptedEigenbasis hA hB hW j : W).val.ofLp = 0 := by
    have hsub := congrArg WithLp.ofLp heig'
    simp only [toLpLin_apply] at hsub
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    exact funext fun i ↦ (congrFun hsub i).symm
  have hzero : (adaptedEigenbasis hA hB hW j : W).val = 0 := by
    apply WithLp.ofLp_injective 2
    calc
      (adaptedEigenbasis hA hB hW j : W).val.ofLp
        = (1 : Matrix ι ι ℝ) *ᵥ (adaptedEigenbasis hA hB hW j : W).val.ofLp :=
            (Matrix.one_mulVec _).symm
      _ = (U * (algebraMap ℝ (Matrix ι ι ℝ) (adaptedEigenbasisEig A B W hW j) - A * B)) *ᵥ
            (adaptedEigenbasis hA hB hW j : W).val.ofLp := by rw [hU]
      _ = U *ᵥ ((algebraMap ℝ (Matrix ι ι ℝ) (adaptedEigenbasisEig A B W hW j) - A * B) *ᵥ
            (adaptedEigenbasis hA hB hW j : W).val.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hne' hzero

/-- Every eigenvalue of `Matrix.adaptedEigenbasis` is nonnegative. -/
theorem adaptedEigenbasisEig_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (j : adaptedEigenbasisIndex A B W hW) : 0 ≤ adaptedEigenbasisEig A B W hW j :=
  nonneg_of_mem_spectrum_real_mul hA hB (adaptedEigenbasisEig_mem_spectrum hA hB hW j)

/-- Every eigenvalue of `Matrix.adaptedEigenbasis` is bounded above by `‖sqrtSandwich A B‖`. -/
theorem adaptedEigenbasisEig_le_l2_opNorm_sqrtSandwich {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (j : adaptedEigenbasisIndex A B W hW) :
    adaptedEigenbasisEig A B W hW j ≤ ‖sqrtSandwich A B‖ := by
  have hmem : adaptedEigenbasisEig A B W hW j ∈ spectrum ℝ (sqrtSandwich A B) :=
    (mem_spectrum_real_mul_iff hA B _).mp (adaptedEigenbasisEig_mem_spectrum hA hB hW j)
  exact (abs_le.mp (abs_le_l2_opNorm_of_mem_spectrum_real_hermitian
    (isHermitian_sqrtSandwich A hB.isHermitian) hmem)).2

/-- Every eigenvalue of `Matrix.adaptedEigenbasis` is bounded above by `‖A‖ * ‖B‖`. -/
theorem adaptedEigenbasisEig_le_l2_opNorm_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (j : adaptedEigenbasisIndex A B W hW) : adaptedEigenbasisEig A B W hW j ≤ ‖A‖ * ‖B‖ :=
  (adaptedEigenbasisEig_le_l2_opNorm_sqrtSandwich hA hB hW j).trans (l2_opNorm_sqrtSandwich_le hA B)

/-- When the restriction of `(A * B).toEuclideanLin` to `W` has trivial kernel, every eigenvalue
of `Matrix.adaptedEigenbasis` is strictly positive. -/
theorem adaptedEigenbasisEig_pos_of_ker_eq_bot {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (hker : LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥)
    (j : adaptedEigenbasisIndex A B W hW) : 0 < adaptedEigenbasisEig A B W hW j := by
  refine lt_of_le_of_ne (adaptedEigenbasisEig_nonneg hA hB hW j) ?_
  intro h0
  have heig := restrict_mul_adaptedEigenbasis hA hB hW j
  rw [← h0, zero_smul] at heig
  have hmem : adaptedEigenbasis hA hB hW j ∈
      LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) := heig
  rw [hker, Submodule.mem_bot] at hmem
  exact (adaptedEigenbasis hA hB hW).ne_zero j hmem

/-- Adapted eigenbasis norm on an `(A * B).toEuclideanLin`-invariant submodule `W`. -/
noncomputable def adaptedEigenbasisNorm {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (x : W) : ℝ := basisL2Norm (adaptedEigenbasis hA hB hW) x

/-- Definitional expansion of `Matrix.adaptedEigenbasisNorm`. -/
theorem adaptedEigenbasisNorm_def {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (x : W) : adaptedEigenbasisNorm hA hB hW x = basisL2Norm (adaptedEigenbasis hA hB hW) x := rfl

/-- Nonnegativity of `Matrix.adaptedEigenbasisNorm`. -/
theorem adaptedEigenbasisNorm_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (x : W) : 0 ≤ adaptedEigenbasisNorm hA hB hW x := basisL2Norm_nonneg _ x

/-- Triangle inequality for `Matrix.adaptedEigenbasisNorm`. -/
theorem adaptedEigenbasisNorm_add_le {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (x y : W) : adaptedEigenbasisNorm hA hB hW (x + y) ≤
      adaptedEigenbasisNorm hA hB hW x + adaptedEigenbasisNorm hA hB hW y :=
  basisL2Norm_add_le _ x y

/-- Positive homogeneity for `Matrix.adaptedEigenbasisNorm`. -/
theorem adaptedEigenbasisNorm_smul {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (r : ℝ) (x : W) :
    adaptedEigenbasisNorm hA hB hW (r • x) = |r| * adaptedEigenbasisNorm hA hB hW x :=
  basisL2Norm_smul _ r x

/-- Definiteness for `Matrix.adaptedEigenbasisNorm`. -/
theorem adaptedEigenbasisNorm_eq_zero_iff {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (x : W) : adaptedEigenbasisNorm hA hB hW x = 0 ↔ x = 0 := basisL2Norm_eq_zero_iff _ x

/-- Equivalence of `Matrix.adaptedEigenbasisNorm` with the Euclidean norm on `W`. -/
theorem exists_norm_equiv_adaptedEigenbasisNorm {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : W, c₁ * ‖x‖ ≤ adaptedEigenbasisNorm hA hB hW x ∧
        adaptedEigenbasisNorm hA hB hW x ≤ c₂ * ‖x‖ :=
  exists_norm_equiv_basisL2Norm (adaptedEigenbasis hA hB hW)

/-- Any `(A * B).toEuclideanLin`-invariant submodule `W` is also invariant under the affine
pencil `(1 - s) • 1 - s • (A * B).toEuclideanLin` for every `s : ℝ`. -/
theorem submodule_invariant_affinePencil {A B : Matrix ι ι ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) (s : ℝ) :
    ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W := by
  intro x hx
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  exact W.sub_mem (W.smul_mem (1 - s) hx) (W.smul_mem s (hW x hx))

private lemma restrict_affinePencil_adaptedEigenbasis {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (s : ℝ) (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) (j : adaptedEigenbasisIndex A B W hW) :
    LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) hPs (adaptedEigenbasis hA hB hW j) =
      (1 - s - s * adaptedEigenbasisEig A B W hW j) • adaptedEigenbasis hA hB hW j := by
  ext1
  have h1 : (((LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) hPs (adaptedEigenbasis hA hB hW j) : W) :
      EuclideanSpace ℝ ι)) =
      (1 - s) • ((adaptedEigenbasis hA hB hW j : W) : EuclideanSpace ℝ ι) -
        s • (A * B).toEuclideanLin (adaptedEigenbasis hA hB hW j : W) := by
    simp [LinearMap.restrict_apply]
  have h2 : (A * B).toEuclideanLin (adaptedEigenbasis hA hB hW j : W) =
      adaptedEigenbasisEig A B W hW j •
        ((adaptedEigenbasis hA hB hW j : W) : EuclideanSpace ℝ ι) :=
    congrArg Subtype.val (restrict_mul_adaptedEigenbasis hA hB hW j)
  rw [h1, h2]
  simp only [SetLike.val_smul, smul_smul]
  module

/-- General contraction bound in `Matrix.adaptedEigenbasisNorm` for the affine pencil
`(1 - s) • 1 - s • (A * B).toEuclideanLin` on an invariant submodule `W` for any `s ≥ 0`. -/
theorem adaptedEigenbasisNorm_affinePencil_le_max {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    {s : ℝ} (hs : 0 ≤ s) (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) (x : W) :
    adaptedEigenbasisNorm hA hB hW (LinearMap.restrict
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs x) ≤
      max (1 - s) (s * (‖sqrtSandwich A B‖ + 1) - 1) * adaptedEigenbasisNorm hA hB hW x := by
  set θ := max (1 - s) (s * (‖sqrtSandwich A B‖ + 1) - 1)
  have hθ_nn : 0 ≤ θ := by
    have hprod_nn : 0 ≤ s * ‖sqrtSandwich A B‖ := mul_nonneg hs (norm_nonneg _)
    linarith [le_max_left (1 - s) (s * (‖sqrtSandwich A B‖ + 1) - 1),
      le_max_right (1 - s) (s * (‖sqrtSandwich A B‖ + 1) - 1)]
  refine basisL2Norm_diag_map_le (adaptedEigenbasis hA hB hW) _ _
    (restrict_affinePencil_adaptedEigenbasis hA hB hW s hPs) hθ_nn (fun j ↦ ?_) x
  have hμ_nn : 0 ≤ adaptedEigenbasisEig A B W hW j := adaptedEigenbasisEig_nonneg hA hB hW j
  have hμ_le : adaptedEigenbasisEig A B W hW j ≤ ‖sqrtSandwich A B‖ :=
    adaptedEigenbasisEig_le_l2_opNorm_sqrtSandwich hA hB hW j
  have hup : 1 - s - s * adaptedEigenbasisEig A B W hW j ≤ θ :=
    (by linarith [mul_nonneg hs hμ_nn] : 1 - s - s * adaptedEigenbasisEig A B W hW j ≤ 1 - s).trans
      (le_max_left _ _)
  have hlo : -θ ≤ 1 - s - s * adaptedEigenbasisEig A B W hW j := by
    have h1 : s * adaptedEigenbasisEig A B W hW j ≤ s * ‖sqrtSandwich A B‖ :=
      mul_le_mul_of_nonneg_left hμ_le hs
    have h2 : s * (‖sqrtSandwich A B‖ + 1) - 1 ≤ θ := le_max_right _ _
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Contraction with factor `1 - s` in `Matrix.adaptedEigenbasisNorm` whenever `0 ≤ s` and
`s * (2 + ‖sqrtSandwich A B‖) ≤ 2` (in particular for `0 < s < 2 / (2 + ‖sqrtSandwich A B‖)`
and for `0 < s < 2 / (2 + ‖A‖ * ‖B‖)`). -/
theorem adaptedEigenbasisNorm_affinePencil_le {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_bound : s * (2 + ‖sqrtSandwich A B‖) ≤ 2)
    (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) (x : W) :
    adaptedEigenbasisNorm hA hB hW (LinearMap.restrict
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs x) ≤ (1 - s) * adaptedEigenbasisNorm hA hB hW x := by
  have hmax : max (1 - s) (s * (‖sqrtSandwich A B‖ + 1) - 1) = 1 - s := max_eq_left (by linarith)
  have hle := adaptedEigenbasisNorm_affinePencil_le_max hA hB hW hs0 hPs x
  rwa [hmax] at hle

/-- Specialization of `Matrix.adaptedEigenbasisNorm_affinePencil_le` to the explicit operator-norm
stepsize window `0 < s < 2 / (2 + ‖A‖ * ‖B‖)`. -/
theorem adaptedEigenbasisNorm_affinePencil_le_of_mul_norm {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    {s : ℝ} (hs0 : 0 < s) (hs_bound : s < 2 / (2 + ‖A‖ * ‖B‖))
    (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) (x : W) :
    adaptedEigenbasisNorm hA hB hW (LinearMap.restrict
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs x) ≤ (1 - s) * adaptedEigenbasisNorm hA hB hW x := by
  have hpos : 0 < 2 + ‖A‖ * ‖B‖ := by linarith [mul_nonneg (norm_nonneg A) (norm_nonneg B)]
  have h1 : s * (2 + ‖A‖ * ‖B‖) < 2 := (lt_div_iff₀ hpos).mp hs_bound
  have h2 : s * (2 + ‖sqrtSandwich A B‖) ≤ 2 := by
    have hnorm := l2_opNorm_sqrtSandwich_le hA B
    have hmul : s * (2 + ‖sqrtSandwich A B‖) ≤ s * (2 + ‖A‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    linarith
  exact adaptedEigenbasisNorm_affinePencil_le hA hB hW hs0.le h2 hPs x

/-- Existential packaging of the adapted eigenbasis norm `N_W` on an invariant submodule `W`:
`N_W` is a norm equivalent to the Euclidean norm on `W` that contracts by at most `1 - s` for
every `s` with `0 ≤ s` and `s * (2 + ‖sqrtSandwich A B‖) ≤ 2` (and in particular for
`0 < s < 2 / (2 + ‖A‖ * ‖B‖)`). -/
theorem exists_adaptedEigenbasisNorm_contraction {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W) :
    ∃ (N_W : W → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x : W, c₁ * ‖x‖ ≤ N_W x ∧ N_W x ≤ c₂ * ‖x‖) ∧
      (∀ x y : W, N_W (x + y) ≤ N_W x + N_W y) ∧
      (∀ (r : ℝ) (x : W), N_W (r • x) = |r| * N_W x) ∧
      (∀ x : W, N_W x = 0 ↔ x = 0) ∧
      (∀ (s : ℝ), 0 ≤ s → s * (2 + ‖sqrtSandwich A B‖) ≤ 2 →
        ∀ x : W, N_W ⟨(1 - s) • x.val - s • (A * B).toEuclideanLin x.val,
          submodule_invariant_affinePencil hW s x.val x.property⟩ ≤ (1 - s) * N_W x) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := exists_norm_equiv_adaptedEigenbasisNorm hA hB hW
  refine ⟨adaptedEigenbasisNorm hA hB hW, c₁, c₂, hc₁, hc₂, hequiv,
    adaptedEigenbasisNorm_add_le hA hB hW, adaptedEigenbasisNorm_smul hA hB hW,
    adaptedEigenbasisNorm_eq_zero_iff hA hB hW, fun s hs0 hsb x ↦ ?_⟩
  exact adaptedEigenbasisNorm_affinePencil_le hA hB hW hs0 hsb
    (submodule_invariant_affinePencil hW s) x

/-- If `v₀ : W` lies in the kernel of `(A * B).toEuclideanLin`, then the `k`-th iterate of the
restricted affine pencil `(1 - s) • 1 - s • (A * B).toEuclideanLin` scales `v₀` by `(1 - s) ^ k`,
so its Euclidean norm equals `(1 - s) ^ k * ‖v₀‖` whenever `s ≤ 1`. -/
theorem norm_pow_restrict_affinePencil_eq_of_mulVec_eq_zero
    {A B : Matrix ι ι ℝ} {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    {v₀ : W} (hv₀ : (A * B).toEuclideanLin v₀.val = 0) {s : ℝ} (hs : s ≤ 1)
    (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) (k : ℕ) :
    ‖(LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) hPs ^ k) v₀‖ = (1 - s) ^ k * ‖v₀‖ := by
  have hrestrict : ∀ z : W,
      (((LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs) z : W) : EuclideanSpace ℝ ι) =
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) - s • (A * B).toEuclideanLin) z.val :=
    fun _ ↦ rfl
  have hstep : LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) hPs v₀ = (1 - s) • v₀ := by
    ext1
    rw [hrestrict, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.smul_apply, hv₀, smul_zero, sub_zero, SetLike.val_smul]
  have hpow : ∀ m : ℕ, (LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) hPs ^ m) v₀ = (1 - s) ^ m • v₀ := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hstep, smul_smul,
          mul_comm ((1 - s) ^ m), ← pow_succ']
  rw [hpow k, norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hs) k)]

/-- When `LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥` and
`0 < s < 2 / (2 + ‖sqrtSandwich A B‖)`, the restricted affine pencil has a strict contraction
factor `θ < 1 - s` in `Matrix.adaptedEigenbasisNorm`. -/
theorem exists_contraction_factor_lt_one_sub_of_ker_eq_bot
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (hker : LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥)
    {s : ℝ} (hs0 : 0 < s) (hs_bound : s < 2 / (2 + ‖sqrtSandwich A B‖))
    (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 - s ∧
      (∀ x : W, adaptedEigenbasisNorm hA hB hW (LinearMap.restrict
        ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
          s • (A * B).toEuclideanLin) hPs x) ≤ θ * adaptedEigenbasisNorm hA hB hW x) ∧
      (∀ (k : ℕ) (x : W), adaptedEigenbasisNorm hA hB hW ((LinearMap.restrict
        ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
          s • (A * B).toEuclideanLin) hPs ^ k) x) ≤ θ ^ k * adaptedEigenbasisNorm hA hB hW x) := by
  have hM_pos : 0 < 2 + ‖sqrtSandwich A B‖ := by linarith [norm_nonneg (sqrtSandwich A B)]
  have hs_mul : s * (2 + ‖sqrtSandwich A B‖) < 2 := (lt_div_iff₀ hM_pos).mp hs_bound
  have h1s_pos : 0 < 1 - s := by linarith [mul_nonneg hs0.le (norm_nonneg (sqrtSandwich A B))]
  let J := adaptedEigenbasisIndex A B W hW
  let f : J → ℝ := fun j ↦ |1 - s - s * adaptedEigenbasisEig A B W hW j|
  have hf_lt : ∀ j : J, f j < 1 - s := by
    intro j
    have hμ_pos := adaptedEigenbasisEig_pos_of_ker_eq_bot hA hB hW hker j
    have hμ_le := adaptedEigenbasisEig_le_l2_opNorm_sqrtSandwich hA hB hW j
    have hup : 1 - s - s * adaptedEigenbasisEig A B W hW j < 1 - s := by
      linarith [mul_pos hs0 hμ_pos]
    have hlo : -(1 - s) < 1 - s - s * adaptedEigenbasisEig A B W hW j := by
      have h1 : s * adaptedEigenbasisEig A B W hW j ≤ s * ‖sqrtSandwich A B‖ :=
        mul_le_mul_of_nonneg_left hμ_le hs0.le
      linarith
    exact abs_lt.mpr ⟨hlo, hup⟩
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    have : Nonempty J := ⟨j₀⟩
    let θ := Finset.univ.sup' Finset.univ_nonempty f
    have hθ_nn : 0 ≤ θ := (abs_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ j₀))
    have hθ_lt : θ < 1 - s := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hf_lt j
    have hstep : ∀ x : W, adaptedEigenbasisNorm hA hB hW (LinearMap.restrict
        ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
          s • (A * B).toEuclideanLin) hPs x) ≤ θ * adaptedEigenbasisNorm hA hB hW x :=
      basisL2Norm_diag_map_le (adaptedEigenbasis hA hB hW) _ _
        (restrict_affinePencil_adaptedEigenbasis hA hB hW s hPs) hθ_nn
        (fun j ↦ Finset.le_sup' f (Finset.mem_univ j))
    refine ⟨θ, hθ_nn, hθ_lt, hstep, fun k x ↦ ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        calc
          adaptedEigenbasisNorm hA hB hW (LinearMap.restrict _ hPs
              ((LinearMap.restrict _ hPs ^ k) x))
            ≤ θ * adaptedEigenbasisNorm hA hB hW ((LinearMap.restrict _ hPs ^ k) x) := hstep _
          _ ≤ θ * (θ ^ k * adaptedEigenbasisNorm hA hB hW x) :=
                mul_le_mul_of_nonneg_left ih hθ_nn
          _ = θ ^ (k + 1) * adaptedEigenbasisNorm hA hB hW x := by ring
  · have hJ_empty : IsEmpty J := not_nonempty_iff.mp hJ
    have hW_zero : ∀ x : W, x = 0 := fun x ↦ by
      rw [← (adaptedEigenbasis hA hB hW).sum_repr x]; simp
    refine ⟨0, le_rfl, h1s_pos, fun x ↦ ?_, fun k x ↦ ?_⟩
    · rw [hW_zero x, map_zero, (adaptedEigenbasisNorm_eq_zero_iff hA hB hW 0).mpr rfl, mul_zero]
    · rw [hW_zero x, map_zero, (adaptedEigenbasisNorm_eq_zero_iff hA hB hW 0).mpr rfl, mul_zero]

/-- When `LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥` and
`0 < s < 2 / (2 + ‖sqrtSandwich A B‖)`, every real eigenvalue `μ` of the restricted affine pencil
satisfies `|μ| < 1 - s`. -/
theorem abs_eigenvalue_restrict_affinePencil_lt_one_sub_of_ker_eq_bot
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (hker : LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥)
    {s : ℝ} (hs0 : 0 < s) (hs_bound : s < 2 / (2 + ‖sqrtSandwich A B‖))
    (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (LinearMap.restrict
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs)) : |μ| < 1 - s := by
  obtain ⟨θ, _, hθ_lt, hstep, _⟩ :=
    exists_contraction_factor_lt_one_sub_of_ker_eq_bot hA hB hW hker hs0 hs_bound hPs
  have heig : Module.End.HasUnifEigenvalue (LinearMap.restrict
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs) μ 1 :=
    Module.End.hasUnifEigenvalue_iff_mem_spectrum.mpr hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasUnifEigenvector
  rw [Module.End.mem_genEigenspace_one] at hv_mem
  have hnorm_pos : 0 < adaptedEigenbasisNorm hA hB hW v :=
    lt_of_le_of_ne (adaptedEigenbasisNorm_nonneg hA hB hW v)
      (fun h ↦ hv_ne ((adaptedEigenbasisNorm_eq_zero_iff hA hB hW v).mp h.symm))
  have hle : |μ| * adaptedEigenbasisNorm hA hB hW v ≤ θ * adaptedEigenbasisNorm hA hB hW v := by
    calc
      |μ| * adaptedEigenbasisNorm hA hB hW v
        = adaptedEigenbasisNorm hA hB hW (μ • v) := (adaptedEigenbasisNorm_smul hA hB hW μ v).symm
      _ = adaptedEigenbasisNorm hA hB hW (LinearMap.restrict _ hPs v) := by rw [hv_mem]
      _ ≤ θ * adaptedEigenbasisNorm hA hB hW v := hstep v
  exact (le_of_mul_le_mul_right hle hnorm_pos).trans_lt hθ_lt

/-- When `LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥` and
`0 < s < 2 / (2 + ‖sqrtSandwich A B‖)`, the spectral radius of the restricted affine pencil
(as a continuous linear endomorphism of `W`) is strictly less than `ENNReal.ofReal (1 - s)`. -/
theorem spectralRadius_restrict_affinePencil_lt_one_sub_of_ker_eq_bot
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} (hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W)
    (hker : LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥)
    {s : ℝ} (hs0 : 0 < s) (hs_bound : s < 2 / (2 + ‖sqrtSandwich A B‖))
    (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
      s • (A * B).toEuclideanLin) x ∈ W) :
    spectralRadius ℝ (LinearMap.toContinuousLinearMap (LinearMap.restrict
      ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
        s • (A * B).toEuclideanLin) hPs)) < ENNReal.ofReal (1 - s) := by
  have hM_pos : 0 < 2 + ‖sqrtSandwich A B‖ := by linarith [norm_nonneg (sqrtSandwich A B)]
  have hs_mul : s * (2 + ‖sqrtSandwich A B‖) < 2 := (lt_div_iff₀ hM_pos).mp hs_bound
  have h1s_pos : 0 < 1 - s := by linarith [mul_nonneg hs0.le (norm_nonneg (sqrtSandwich A B))]
  set P_W := LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ ι)) -
    s • (A * B).toEuclideanLin) hPs
  set P_CLM := LinearMap.toContinuousLinearMap P_W
  have hspec_eq : spectrum ℝ P_CLM = spectrum ℝ P_W := ContinuousLinearMap.spectrum_eq
  by_cases hne : (spectrum ℝ P_CLM).Nonempty
  · let r : ℝ≥0 := ⟨1 - s, h1s_pos.le⟩
    have hr_coe : (r : ℝ≥0∞) = ENNReal.ofReal (1 - s) :=
      (ENNReal.ofReal_eq_coe_nnreal h1s_pos.le).symm
    rw [← hr_coe]
    refine spectralRadius_lt_of_forall_lt_of_nonempty hne fun μ hμ ↦ ?_
    rw [hspec_eq] at hμ
    have habs := abs_eigenvalue_restrict_affinePencil_lt_one_sub_of_ker_eq_bot
      hA hB hW hker hs0 hs_bound hPs hμ
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
    exact habs
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hrad : spectralRadius ℝ P_CLM = 0 := by simp [spectralRadius_eq_of_unital, hne]
    rw [hrad]
    exact ENNReal.ofReal_pos.mpr h1s_pos

end AdaptedEigenbasisContraction

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Submodule `{(x₀, x₁) | x₀ + x₁ = 0} ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def antiDiagSubmoduleFin2 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 + x 1 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    rw [← mul_add, hx, mul_zero]

/-- Submodule `{(x₀, x₁, x₂) | x₀ + x₁ = 0 ∧ x₂ = 0} ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def antiDiagSubmoduleFin3 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 + x 1 = 0 ∧ x 2 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨by rw [← mul_add, hx.1, mul_zero], by simp [hx.2]⟩

private lemma fin_posSemidef_of_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : Mᵀ = M) (hquad : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨hsymm, fun v ↦ by simpa only [star_trivial] using hquad v⟩

private lemma ker_eq_bot_and_pencil_of_eig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hW_act : ∀ x ∈ W, M.toEuclideanLin x = (3 : ℝ) • x)
    (hW : ∀ x ∈ W, M.toEuclideanLin x ∈ W) :
    LinearMap.ker (LinearMap.restrict M.toEuclideanLin hW) = ⊥ ∧
      (∀ (s : ℝ), 0 < s → s < 2 / 5 →
        ∀ (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) -
          s • M.toEuclideanLin) x ∈ W) (x : W),
          ‖LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) -
            s • M.toEuclideanLin) hPs x‖ = |1 - 4 * s| * ‖x‖ ∧ |1 - 4 * s| < 1 - s) := by
  refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, fun s hs0 hs_lt hPs x ↦ ?_⟩
  · have hval : (M.toEuclideanLin x.val : EuclideanSpace ℝ (Fin n)) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    rw [hW_act x.val x.property] at hval
    exact Subtype.ext ((smul_eq_zero.mp hval).resolve_left (by norm_num))
  · have hact : LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) -
        s • M.toEuclideanLin) hPs x = (1 - 4 * s) • x := by
      ext1; simp only [LinearMap.restrict_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, SetLike.val_smul]
      rw [hW_act x.val x.property, smul_smul]; module
    rw [hact, norm_smul, Real.norm_eq_abs]
    exact ⟨rfl, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Non-vacuity witness on `Fin 2`**: the positive-semidefinite matrices
`A = !![1, 0; 0, 0]` and `B = !![2, 1; 1, 1]` have an asymmetric product `A * B = !![2, 1; 0, 0]`,
symmetric square-root sandwich `sqrtSandwich A B = !![2, 0; 0, 0]`, real spectrum `{0, 2}`,
`IsGreatest (spectrum ℝ (-(A * B))) 0`, and `IsLeast (spectrum ℝ (-(A * B))) (-2)`. -/
theorem psdProduct_asymmetric_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    A.PosSemidef ∧ B.PosSemidef ∧ (A * B)ᵀ ≠ A * B ∧
      sqrtSandwich A B = !![2, 0; 0, 0] ∧
      (0 : ℝ) ∈ spectrum ℝ (A * B) ∧ (2 : ℝ) ∈ spectrum ℝ (A * B) ∧
      (∀ μ ∈ spectrum ℝ (A * B), μ = 0 ∨ μ = 2) ∧
      IsGreatest (spectrum ℝ (-(A * B))) 0 ∧
      IsLeast (spectrum ℝ (-(A * B))) (-2) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
  have hA : A.PosSemidef :=
    fin_posSemidef_of_quad A (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0)]
  have hB : B.PosSemidef :=
    fin_posSemidef_of_quad B (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  have hasymm : (A * B)ᵀ ≠ A * B := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hsqrtA : CFC.sqrt A = A := (CFC.sqrt_eq_iff A A hA.nonneg hA.nonneg).mpr
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])
  have hsand : sqrtSandwich A B = !![2, 0; 0, 0] := by
    rw [sqrtSandwich, hsqrtA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hcp : (A * B).charpoly = X * (X - C 2) := by
    have hAB : A * B = !![2, 1; 0, 0] :=
      by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hAB, Matrix.charpoly_fin_two]; simp [Matrix.trace, Matrix.det_fin_two]; ring
  have hspec_iff : ∀ μ : ℝ, μ ∈ spectrum ℝ (A * B) ↔ μ = 0 ∨ μ = 2 := fun μ ↦ by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcp]; simp [sub_eq_zero]
  have hgreat : IsGreatest (spectrum ℝ (-(A * B))) 0 :=
    isGreatest_spectrum_real_neg_mul_zero hA hB (v := (![0, 1] : Fin 2 → ℝ))
      (fun h ↦ by have h1 := congrFun h 1; simp at h1)
      (by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two])
  have hleast : IsLeast (spectrum ℝ (-(A * B))) (-2) := by
    refine ⟨(mem_spectrum_real_neg_mul_iff hA B (-2)).mpr ?_, fun μ hμ ↦ ?_⟩
    · rw [neg_neg, ← mem_spectrum_real_mul_iff hA B 2]; exact (hspec_iff 2).mpr (Or.inr rfl)
    · rw [mem_spectrum_real_neg_mul_iff hA B μ, ← mem_spectrum_real_mul_iff hA B (-μ),
        hspec_iff] at hμ
      rcases hμ with h | h <;> linarith
  exact ⟨hA, hB, hasymm, hsand, (hspec_iff 0).mpr (Or.inl rfl), (hspec_iff 2).mpr (Or.inr rfl),
    fun μ hμ ↦ (hspec_iff μ).mp hμ, hgreat, hleast⟩

/-- **Invariant-subspace sharpness witness on `Fin 2`**: for `A = !![1, -1; -1, 1]` and
`B = !![2, 0; 0, 1]`, the product `A * B = !![2, -1; -2, 1]` is asymmetric with
`‖sqrtSandwich A B‖ = 3`. On the ambient space, `v₀ = (1, 2) ≠ 0` lies in `ker (A * B)` and
attains `(1 - s) ^ k * ‖v₀‖`. On `antiDiagSubmoduleFin2 = {x | x 0 + x 1 = 0}`, the restricted
kernel is trivial (`ker = ⊥`), and for `0 < s < 2 / 5 = 2 / (2 + ‖sqrtSandwich A B‖)` the
restricted affine pencil acts as `(1 - 4 * s) • id` with strict contraction factor
`|1 - 4 * s| < 1 - s`, while at `s = 2 / 5` equality `|1 - 4 * s| = 1 - s` holds. -/
theorem psdProduct_invariantSubspace_sharpness_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let W := antiDiagSubmoduleFin2
    ∃ hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W,
      A.PosSemidef ∧ B.PosSemidef ∧ (A * B)ᵀ ≠ A * B ∧ ‖sqrtSandwich A B‖ = 3 ∧
      (∃ v₀ : EuclideanSpace ℝ (Fin 2), v₀ ≠ 0 ∧ (A * B).toEuclideanLin v₀ = 0 ∧
        ∀ (s : ℝ), s ≤ 1 → ∀ k : ℕ,
          ‖(((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) -
            s • (A * B).toEuclideanLin) ^ k) v₀‖ = (1 - s) ^ k * ‖v₀‖) ∧
      LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥ ∧
      (∀ (s : ℝ), 0 < s → s < 2 / (2 + ‖sqrtSandwich A B‖) →
        ∀ (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) -
          s • (A * B).toEuclideanLin) x ∈ W) (x : W),
          ‖LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) -
            s • (A * B).toEuclideanLin) hPs x‖ = |1 - 4 * s| * ‖x‖ ∧ |1 - 4 * s| < 1 - s) ∧
      |1 - 4 * (2 / 5 : ℝ)| = 1 - (2 / 5 : ℝ) := by
  dsimp only; let W := antiDiagSubmoduleFin2
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  have hA : A.PosSemidef :=
    fin_posSemidef_of_quad A (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0 - v 1)]
  have hB : B.PosSemidef :=
    fin_posSemidef_of_quad B (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hAB : A * B = !![2, -1; -2, 1] :=
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hasymm : (A * B)ᵀ ≠ A * B :=
    fun h ↦ by have h01 := congrFun (congrFun h 0) 1; rw [hAB] at h01; simp at h01
  have hC_psd : ((Real.sqrt 2)⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  have hsqrtA : CFC.sqrt A = (Real.sqrt 2)⁻¹ • A := by
    rw [CFC.sqrt_eq_iff A ((Real.sqrt 2)⁻¹ • A) hA.nonneg hC_psd.nonneg, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hsand : sqrtSandwich A B = !![(3 : ℝ) / 2, -(3 / 2); -(3 / 2), 3 / 2] := by
    rw [sqrtSandwich, hsqrtA, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt zero_le_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  have hsand_norm : ‖sqrtSandwich A B‖ = 3 := by
    have hS := posSemidef_sqrtSandwich A hB
    have hcpS : (sqrtSandwich A B).charpoly = X * (X - C 3) :=
      by rw [hsand, Matrix.charpoly_fin_two]; simp [Matrix.trace, Matrix.det_fin_two]; ring
    apply le_antisymm
    · rw [hS.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have hmem : hS.isHermitian.eigenvalues i ∈ spectrum ℝ (sqrtSandwich A B) :=
        hS.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ⟨i, rfl⟩
      rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcpS] at hmem
      simp only [eval_mul, eval_X, eval_sub, eval_C, mul_eq_zero, sub_eq_zero] at hmem
      rcases hmem with h | h <;> rw [h, Real.norm_eq_abs] <;> norm_num
    · have h3 : (3 : ℝ) ∈ spectrum ℝ (sqrtSandwich A B) :=
        by rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcpS]; simp
      linarith [(abs_le.mp (abs_le_l2_opNorm_of_mem_spectrum_real_hermitian hS.isHermitian h3)).2]
  have hW_act : ∀ x ∈ W, (A * B).toEuclideanLin x = (3 : ℝ) • x := fun x hx ↦ by
    change x 0 + x 1 = 0 at hx
    ext i; fin_cases i <;> · simp [toLpLin_apply, dotProduct, Fin.sum_univ_two, hAB]; linarith
  have hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W :=
    fun x hx ↦ by rw [hW_act x hx]; exact W.smul_mem 3 hx
  obtain ⟨hker, hpencil⟩ := ker_eq_bot_and_pencil_of_eig hW_act hW
  refine ⟨hW, hA, hB, hasymm, hsand_norm, ?_, hker,
    fun s hs0 hsb ↦ hpencil s hs0 (by rw [hsand_norm] at hsb; linarith), by norm_num⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hv₀_ne : v₀ ≠ 0 :=
    fun h ↦ by have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [v₀] at h0
  have hv₀_ker : (A * B).toEuclideanLin v₀ = 0 :=
    by ext i; fin_cases i <;> simp [v₀, toLpLin_apply, hAB]
  refine ⟨v₀, hv₀_ne, hv₀_ker, fun s hs k ↦ ?_⟩
  have hpow : ∀ m : ℕ, (((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) -
      s • (A * B).toEuclideanLin) ^ m) v₀ = (1 - s) ^ m • v₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, LinearMap.smul_apply, hv₀_ker, smul_zero, sub_zero, smul_smul,
          mul_comm ((1 - s) ^ m), ← pow_succ']
  rw [hpow k, norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hs) k)]

/-- **Invariant-subspace witness on `Fin 3`**: for
`A = !![1, -1, 0; -1, 1, 0; 0, 0, 0]` and `B = !![2, 0, 0; 0, 1, 0; 0, 0, 3]`, `A` and `B` are
positive semidefinite, `A * B = !![2, -1, 0; -2, 1, 0; 0, 0, 0]` is asymmetric, and on
`antiDiagSubmoduleFin3 = {x | x 0 + x 1 = 0 ∧ x 2 = 0}` we have `ker (A * B)|_W = ⊥` and
strict contraction `|1 - 4 * s| < 1 - s` for `0 < s < 2 / 5`. -/
theorem psdProduct_invariantSubspace_finThree_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; -1, 1, 0; 0, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 1, 0; 0, 0, 3]
    let W := antiDiagSubmoduleFin3
    ∃ hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W,
      A.PosSemidef ∧ B.PosSemidef ∧ (A * B)ᵀ ≠ A * B ∧
      LinearMap.ker (LinearMap.restrict (A * B).toEuclideanLin hW) = ⊥ ∧
      (∀ (s : ℝ), 0 < s → s < 2 / 5 →
        ∀ (hPs : ∀ x ∈ W, ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) -
          s • (A * B).toEuclideanLin) x ∈ W) (x : W),
          ‖LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) -
            s • (A * B).toEuclideanLin) hPs x‖ = |1 - 4 * s| * ‖x‖ ∧ |1 - 4 * s| < 1 - s) := by
  dsimp only; let W := antiDiagSubmoduleFin3
  set A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; -1, 1, 0; 0, 0, 0]
  set B : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 1, 0; 0, 0, 3]
  have hA : A.PosSemidef := fin_posSemidef_of_quad A
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fun v ↦ by simp [A, dotProduct, mulVec, Fin.sum_univ_three]; nlinarith [sq_nonneg (v 0 - v 1)]
  have hB : B.PosSemidef := fin_posSemidef_of_quad B
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ by
      simp [B, dotProduct, mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hAB : A * B = !![2, -1, 0; -2, 1, 0; 0, 0, 0] :=
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hasymm : (A * B)ᵀ ≠ A * B :=
    fun h ↦ by have h01 := congrFun (congrFun h 0) 1; rw [hAB] at h01; simp at h01
  have hW_act : ∀ x ∈ W, (A * B).toEuclideanLin x = (3 : ℝ) • x := fun x ⟨hx01, hx2⟩ ↦ by
    ext i; fin_cases i <;> · simp [toLpLin_apply, dotProduct, Fin.sum_univ_three, hAB]; linarith
  have hW : ∀ x ∈ W, (A * B).toEuclideanLin x ∈ W :=
    fun x hx ↦ by rw [hW_act x hx]; exact W.smul_mem 3 hx
  exact ⟨hW, hA, hB, hasymm, ker_eq_bot_and_pencil_of_eig hW_act hW⟩

end Witnesses

end Matrix
