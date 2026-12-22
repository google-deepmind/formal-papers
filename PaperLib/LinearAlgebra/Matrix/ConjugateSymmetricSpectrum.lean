/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ConjugateSymmetric
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Symmetry and Isolated Gershgorin Reality for Conjugate-Permutation-Invariant Matrices

Characteristic-polynomial self-conjugacy, root-multiplicity invariance, eigenvector conjugation,
Gershgorin disc symmetry, and isolated-disc real-spectrum and diagonalizability criteria for
conjugate-permutation-invariant matrices and matrices with star-self-conjugate characteristic
polynomials.

## References

* Brian L Burrows, *Solutions of time-dependent Schrodinger equations for model non-Hermitian
  quantum mechanical systems*, arXiv:2412.07457 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Polynomial

/-! ### 1. Characteristic Polynomial, Root Multiplicity, and Eigenvectors -/

section CharpolyAndEigenvectors

variable {ι R K : Type*}

/-- Under `IsConjPermInvariant σ A`, entrywise star-conjugation equals `(σ, σ)`-reindexing. -/
theorem IsConjPermInvariant.map_starRingEnd_eq_submatrix [CommSemiring R] [StarRing R]
    {σ : ι ≃ ι} {A : Matrix ι ι R} (hA : IsConjPermInvariant σ A) :
    A.map (starRingEnd R) = A.submatrix σ σ := by
  ext i j
  simp [starRingEnd_apply, hA i j]

/-- The characteristic polynomial of a conjugate-permutation-invariant matrix is
star-self-conjugate. -/
theorem IsConjPermInvariant.charpoly_map_starRingEnd [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] {σ : ι ≃ ι} {A : Matrix ι ι R} (hA : IsConjPermInvariant σ A) :
    A.charpoly.map (starRingEnd R) = A.charpoly := by
  rw [← Matrix.charpoly_map, hA.map_starRingEnd_eq_submatrix]
  exact Matrix.charpoly_reindex σ.symm A

/-- A conjugate-permutation-invariant matrix has self-adjoint trace. -/
theorem IsConjPermInvariant.isSelfAdjoint_trace [Fintype ι] [CommSemiring R] [StarRing R]
    {σ : ι ≃ ι} {A : Matrix ι ι R} (hA : IsConjPermInvariant σ A) :
    IsSelfAdjoint A.trace := by
  change star (∑ i, A i i) = ∑ i, A i i
  rw [star_sum]
  calc
    ∑ i, star (A i i) = ∑ i, A (σ i) (σ i) := Finset.sum_congr rfl fun i _ ↦ hA i i
    _ = ∑ i, A i i := Equiv.sum_comp σ (fun i ↦ A i i)

/-- A conjugate-permutation-invariant matrix has self-adjoint determinant. -/
theorem IsConjPermInvariant.isSelfAdjoint_det [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] {σ : ι ≃ ι} {A : Matrix ι ι R} (hA : IsConjPermInvariant σ A) :
    IsSelfAdjoint A.det := by
  have hmap : (starRingEnd R).mapMatrix A = A.submatrix σ σ := hA.map_starRingEnd_eq_submatrix
  rw [isSelfAdjoint_iff, ← starRingEnd_apply, RingHom.map_det, hmap]
  exact Matrix.det_reindex_self σ.symm A

/-- For `IsConjPermInvariant σ A`, `star μ` is a root of `A.charpoly` iff `μ` is. -/
theorem IsConjPermInvariant.isRoot_charpoly_star_iff [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] {σ : ι ≃ ι} {A : Matrix ι ι R}
    (hA : IsConjPermInvariant σ A) (μ : R) :
    A.charpoly.IsRoot (star μ) ↔ A.charpoly.IsRoot μ := by
  have heval : A.charpoly.eval (star μ) = star (A.charpoly.eval μ) := by
    conv_lhs => rw [← hA.charpoly_map_starRingEnd]
    simpa only [starRingEnd_apply] using
      Polynomial.eval_map_apply (starRingEnd R) μ (p := A.charpoly)
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, heval, star_eq_zero]

/-- Over a star field `K`, `A.charpoly` has equal root multiplicities at `star μ` and `μ`. -/
theorem IsConjPermInvariant.rootMultiplicity_charpoly_star [Fintype ι] [DecidableEq ι]
    [Field K] [StarRing K] {σ : ι ≃ ι} {A : Matrix ι ι K}
    (hA : IsConjPermInvariant σ A) (μ : K) :
    A.charpoly.rootMultiplicity (star μ) = A.charpoly.rootMultiplicity μ := by
  conv_lhs => rw [← hA.charpoly_map_starRingEnd, ← starRingEnd_apply]
  exact (Polynomial.eq_rootMultiplicity_map (RingHom.injective (starRingEnd K)) μ).symm

private lemma mulVec_star_comp_of_isConjPermInvariant [Fintype ι] [CommSemiring R] [StarRing R]
    {σ : ι ≃ ι} {A : Matrix ι ι R} (hA : IsConjPermInvariant σ A)
    {v : ι → R} {μ : R} (hv0 : v ≠ 0) (hv : A *ᵥ v = μ • v) :
    (fun i ↦ star (v (σ i))) ≠ 0 ∧
      A *ᵥ (fun i ↦ star (v (σ i))) = (star μ) • (fun i ↦ star (v (σ i))) := by
  refine ⟨fun hw ↦ ?_, funext fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have hwi := congrFun hw (σ.symm i)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, star_eq_zero] at hwi
    exact hi hwi
  · have hEntry : ∀ j, A i j = star (A (σ i) (σ j)) := fun j ↦ by
      rw [← hA i j, star_star]
    calc
      (A *ᵥ fun k ↦ star (v (σ k))) i
          = ∑ j, A i j * star (v (σ j)) := rfl
      _ = ∑ j, star (A (σ i) (σ j)) * star (v (σ j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hEntry j]
      _ = ∑ j, star (A (σ i) (σ j) * v (σ j)) :=
        Finset.sum_congr rfl fun j _ ↦ (star_mul' _ _).symm
      _ = star (∑ j, A (σ i) (σ j) * v (σ j)) := by rw [← star_sum]
      _ = star (∑ k, A (σ i) k * v k) := by
        rw [Equiv.sum_comp σ (fun k ↦ A (σ i) k * v k)]
      _ = star ((A *ᵥ v) (σ i)) := rfl
      _ = star (μ * v (σ i)) := by rw [hv]; rfl
      _ = star μ * star (v (σ i)) := star_mul' _ _
      _ = ((star μ) • fun k ↦ star (v (σ k))) i := rfl

/-- Over any commutative star semiring, `star μ` has a nonzero eigenvector `star ∘ v ∘ σ` iff
`μ` has a nonzero eigenvector `v` (without assuming `IsUnit`). -/
theorem IsConjPermInvariant.exists_eigenvector_star_iff [Fintype ι] [CommSemiring R] [StarRing R]
    {σ : ι ≃ ι} {A : Matrix ι ι R} (hA : IsConjPermInvariant σ A) (μ : R) :
    (∃ v ≠ 0, A *ᵥ v = (star μ) • v) ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ ?_, fun ⟨v, hv0, hv⟩ ↦ ?_⟩
  · have h := mulVec_star_comp_of_isConjPermInvariant hA hv0 hv
    rw [star_star] at h
    exact ⟨_, h.1, h.2⟩
  · exact ⟨_, (mulVec_star_comp_of_isConjPermInvariant hA hv0 hv).1,
      (mulVec_star_comp_of_isConjPermInvariant hA hv0 hv).2⟩

/-- Over a star field `K` (in particular `ℂ`), `star μ` is an eigenvalue of `Matrix.toLin' A`
if and only if `μ` is an eigenvalue of `Matrix.toLin' A`. -/
theorem IsConjPermInvariant.hasEigenvalue_star_iff [Fintype ι] [DecidableEq ι]
    [Field K] [StarRing K] {σ : ι ≃ ι} {A : Matrix ι ι K}
    (hA : IsConjPermInvariant σ A) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (star μ) ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have hiff : ∀ ν : K, Module.End.HasEigenvalue (Matrix.toLin' A) ν ↔
      ∃ v ≠ 0, A *ᵥ v = ν • v := fun ν ↦ by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine exists_congr fun v ↦ ?_
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply, and_comm]
  rw [hiff (star μ), hiff μ]
  exact hA.exists_eigenvector_star_iff μ

end CharpolyAndEigenvectors

/-! ### 2. Gershgorin Disc Symmetry and Diagonal Reality -/

section GershgorinSymmetry

/-- At any fixed point `σ i = i` of `IsConjPermInvariant σ A`, `A i i` has zero imaginary part. -/
theorem IsConjPermInvariant.im_diag_eq_zero_of_fixed {ι : Type*} {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i) :
    (A i i).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def, hi] using hA i i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `IsConjPermInvariant σ A`, row `σ i` and row `i` have equal off-diagonal `ℓ₁` sums. -/
theorem IsConjPermInvariant.offDiagRowSum_apply {σ : ι ≃ ι} {A : Matrix ι ι ℂ}
    (hA : IsConjPermInvariant σ A) (i : ι) :
    A.offDiagRowSum (σ i) = A.offDiagRowSum i := by
  calc
    A.offDiagRowSum (σ i) = (A.submatrix σ σ).offDiagRowSum i :=
      (offDiagRowSum_submatrix_equiv A σ i).symm
    _ = (A.map (starRingEnd ℂ)).offDiagRowSum i := by
      rw [hA.map_starRingEnd_eq_submatrix]
    _ = A.offDiagRowSum i := by
      rw [offDiagRowSum_def, offDiagRowSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.map_apply, starRingEnd_apply, norm_star]

/-- Under `IsConjPermInvariant σ A`, column `σ i` and column `i` have equal off-diagonal `ℓ₁`
sums. -/
theorem IsConjPermInvariant.offDiagColSum_apply {σ : ι ≃ ι} {A : Matrix ι ι ℂ}
    (hA : IsConjPermInvariant σ A) (i : ι) :
    A.offDiagColSum (σ i) = A.offDiagColSum i :=
  hA.transpose.offDiagRowSum_apply i

/-- Under `IsConjPermInvariant σ A`, `star μ ∈ A.gershgorinDisc (σ i)` iff
`μ ∈ A.gershgorinDisc i`. -/
theorem IsConjPermInvariant.mem_gershgorinDisc_star_iff {σ : ι ≃ ι} {A : Matrix ι ι ℂ}
    (hA : IsConjPermInvariant σ A) (i : ι) (μ : ℂ) :
    star μ ∈ A.gershgorinDisc (σ i) ↔ μ ∈ A.gershgorinDisc i := by
  rw [mem_gershgorinDisc_iff, mem_gershgorinDisc_iff, hA.offDiagRowSum_apply i, ← hA i i,
    ← star_sub, norm_star]

/-- Under `IsConjPermInvariant σ A`, `star μ ∈ A.gershgorinColDisc (σ i)` iff
`μ ∈ A.gershgorinColDisc i`. -/
theorem IsConjPermInvariant.mem_gershgorinColDisc_star_iff {σ : ι ≃ ι} {A : Matrix ι ι ℂ}
    (hA : IsConjPermInvariant σ A) (i : ι) (μ : ℂ) :
    star μ ∈ A.gershgorinColDisc (σ i) ↔ μ ∈ A.gershgorinColDisc i :=
  hA.transpose.mem_gershgorinDisc_star_iff i μ

/-- When `(A i i).im = 0`, `A.gershgorinDisc i` is invariant under complex conjugation. -/
theorem mem_gershgorinDisc_star_iff_of_im_eq_zero {A : Matrix ι ι ℂ} {i : ι}
    (hdiag : (A i i).im = 0) (μ : ℂ) :
    star μ ∈ A.gershgorinDisc i ↔ μ ∈ A.gershgorinDisc i := by
  have hstar : star (A i i) = A i i := Complex.conj_eq_iff_im.mpr hdiag
  rw [mem_gershgorinDisc_iff, mem_gershgorinDisc_iff]
  conv_lhs => rw [← hstar, ← star_sub, norm_star]

/-- When `(A i i).im = 0`, `A.gershgorinColDisc i` is invariant under complex conjugation. -/
theorem mem_gershgorinColDisc_star_iff_of_im_eq_zero {A : Matrix ι ι ℂ} {i : ι}
    (hdiag : (A i i).im = 0) (μ : ℂ) :
    star μ ∈ A.gershgorinColDisc i ↔ μ ∈ A.gershgorinColDisc i :=
  mem_gershgorinDisc_star_iff_of_im_eq_zero (A := Aᵀ) hdiag μ

/-- At a fixed point `σ i = i`, `A.gershgorinDisc i` is invariant under complex conjugation. -/
theorem IsConjPermInvariant.mem_gershgorinDisc_star_iff_of_fixed {σ : ι ≃ ι} {A : Matrix ι ι ℂ}
    (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i) (μ : ℂ) :
    star μ ∈ A.gershgorinDisc i ↔ μ ∈ A.gershgorinDisc i :=
  mem_gershgorinDisc_star_iff_of_im_eq_zero (hA.im_diag_eq_zero_of_fixed hi) μ

/-- At a fixed point `σ i = i`, `A.gershgorinColDisc i` is invariant under complex conjugation. -/
theorem IsConjPermInvariant.mem_gershgorinColDisc_star_iff_of_fixed {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i) (μ : ℂ) :
    star μ ∈ A.gershgorinColDisc i ↔ μ ∈ A.gershgorinColDisc i :=
  mem_gershgorinColDisc_star_iff_of_im_eq_zero (hA.im_diag_eq_zero_of_fixed hi) μ

end GershgorinSymmetry

/-! ### 3. Isolated-Disc Spectral Reality for Self-Conjugate Characteristic Polynomials -/

section IsolatedSelfConjugateCharpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isRoot_star_of_charpoly_map_star {A : Matrix ι ι ℂ}
    (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly) {μ : ℂ}
    (hroot : A.charpoly.IsRoot μ) : A.charpoly.IsRoot (star μ) := by
  have heval : A.charpoly.eval (star μ) = star (A.charpoly.eval μ) := by
    conv_lhs => rw [← hchar]
    simpa only [starRingEnd_apply] using
      Polynomial.eval_map_apply (starRingEnd ℂ) μ (p := A.charpoly)
  rw [Polynomial.IsRoot.def, heval, Polynomial.IsRoot.def.mp hroot, star_zero]

private lemma hasEigenvalue_toLin'_iff_isRoot_charpoly_aux (A : Matrix ι ι ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ A.charpoly.IsRoot μ :=
  Module.End.hasEigenvalue_iff_mem_spectrum.trans
    ((congrArg (μ ∈ ·) A.spectrum_mulVecLin).to_iff.trans A.mem_spectrum_iff_isRoot_charpoly)

/-- If `A.charpoly` is star-self-conjugate, `(A i i).im = 0`, and `A.gershgorinDisc i` is
isolated from every `A.gershgorinDisc j` (`j ≠ i`), any characteristic root `μ` in
`A.gershgorinDisc i` satisfies `μ.im = 0`. -/
theorem im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc {A : Matrix ι ι ℂ} {i : ι}
    (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly) (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint hdisj
  have h1 := huniq μ ⟨hμ, hroot⟩
  have h2 := huniq (star μ) ⟨(mem_gershgorinDisc_star_iff_of_im_eq_zero hdiag μ).mpr hμ,
    isRoot_star_of_charpoly_map_star hchar hroot⟩
  exact Complex.conj_eq_iff_im.mp (h2.trans h1.symm)

/-- Under isolated self-conjugate row Gershgorin hypotheses, `|μ.re - (A i i).re|` is bounded
by `A.offDiagRowSum i`. -/
theorem abs_re_sub_le_offDiagRowSum_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    |μ.re - (A i i).re| ≤ A.offDiagRowSum i := by
  have him := im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
    hchar hdiag hdisj hμ hroot
  have hsub : μ - A i i = ((μ.re - (A i i).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [him, hdiag])
  rw [mem_gershgorinDisc_iff, hsub, Complex.norm_real, Real.norm_eq_abs] at hμ
  exact hμ

/-- Under isolated self-conjugate row Gershgorin hypotheses, `A.gershgorinDisc i` contains a
unique real characteristic root `(x : ℂ)` of `A.charpoly`. -/
theorem existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot (x : ℂ) := by
  obtain ⟨μ, ⟨hμ_disc, hμ_root⟩, hμ_uniq⟩ :=
    existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint hdisj
  have him := im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
    hchar hdiag hdisj hμ_disc hμ_root
  have hre : (μ.re : ℂ) = μ := Complex.ext rfl him.symm
  refine ⟨μ.re, ⟨hre.symm ▸ hμ_disc, hre.symm ▸ hμ_root⟩, fun x hx ↦ ?_⟩
  exact Complex.ofReal_injective ((hμ_uniq (x : ℂ) hx).trans hre.symm)

/-- Under isolated self-conjugate row Gershgorin hypotheses, any eigenvalue `μ` of
`Matrix.toLin' A` in `A.gershgorinDisc i` satisfies `μ.im = 0`. -/
theorem im_eq_zero_of_charpoly_map_star_of_eigenvalue_mem_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinDisc i)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ.im = 0 :=
  im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc hchar hdiag hdisj hμ
    ((hasEigenvalue_toLin'_iff_isRoot_charpoly_aux A μ).mp heig)

/-- Under isolated self-conjugate row Gershgorin hypotheses, `A.gershgorinDisc i` contains a
unique real eigenvalue `(x : ℂ)` of `Matrix.toLin' A`. -/
theorem existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) := by
  simp_rw [hasEigenvalue_toLin'_iff_isRoot_charpoly_aux]
  exact existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinDisc hchar hdiag hdisj

/-- Column-disc counterpart: characteristic root reality in an isolated column Gershgorin disc. -/
theorem im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinColDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinColDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 := by
  rw [← A.charpoly_transpose] at hchar hroot
  exact im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc (A := Aᵀ)
    hchar hdiag hdisj hμ hroot

/-- Column-disc counterpart: real interval bound `|μ.re - (A i i).re| ≤ A.offDiagColSum i`. -/
theorem abs_re_sub_le_offDiagColSum_of_charpoly_map_star_of_mem_disjoint_gershgorinColDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinColDisc i) (hroot : A.charpoly.IsRoot μ) :
    |μ.re - (A i i).re| ≤ A.offDiagColSum i := by
  rw [← A.charpoly_transpose] at hchar hroot
  exact abs_re_sub_le_offDiagRowSum_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc (A := Aᵀ)
    hchar hdiag hdisj hμ hroot

/-- Column-disc counterpart: unique real characteristic root in an isolated column Gershgorin
disc. -/
theorem existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧ A.charpoly.IsRoot (x : ℂ) := by
  simpa only [gershgorinColDisc_def, charpoly_transpose] using
    existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinDisc (A := Aᵀ)
      (by simpa only [charpoly_transpose] using hchar) hdiag hdisj

/-- Column-disc counterpart: eigenvalue reality in an isolated column Gershgorin disc. -/
theorem im_eq_zero_of_charpoly_map_star_of_eigenvalue_mem_disjoint_gershgorinColDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinColDisc i)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ.im = 0 :=
  im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinColDisc hchar hdiag hdisj hμ
    ((hasEigenvalue_toLin'_iff_isRoot_charpoly_aux A μ).mp heig)

/-- Column-disc counterpart: unique real eigenvalue in an isolated column Gershgorin disc. -/
theorem existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    {A : Matrix ι ι ℂ} {i : ι} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) := by
  simp_rw [hasEigenvalue_toLin'_iff_isRoot_charpoly_aux]
  exact existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    hchar hdiag hdisj

end IsolatedSelfConjugateCharpoly

/-! ### 4. Diagonalizability and Full Real Spectrum Under Pairwise Disjoint Discs -/

section PairwiseDisjointSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any complex matrix whose row Gershgorin discs are pairwise disjoint is diagonalizable. -/
theorem isDiagonalizable_of_pairwise_disjoint_gershgorinDisc {A : Matrix ι ι ℂ}
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.IsDiagonalizable :=
  isDiagonalizable_of_squarefree_splits_aeval_eq_zero
    (separable_charpoly_of_pairwise_disjoint_gershgorinDisc hdisj).squarefree
    (IsAlgClosed.splits A.charpoly) (Matrix.aeval_self_charpoly A)

/-- Any complex matrix whose column Gershgorin discs are pairwise disjoint is diagonalizable. -/
theorem isDiagonalizable_of_pairwise_disjoint_gershgorinColDisc {A : Matrix ι ι ℂ}
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    A.IsDiagonalizable :=
  isDiagonalizable_transpose_iff.mp
    (isDiagonalizable_of_pairwise_disjoint_gershgorinDisc (A := Aᵀ) hdisj)

/-- If `A.charpoly` is star-self-conjugate, all diagonal entries of `A` are real, and the row
Gershgorin discs of `A` are pairwise disjoint, then `A` is diagonalizable with `Fintype.card ι`
distinct real eigenvalues. -/
theorem isDiagonalizable_and_real_spectrum_of_charpoly_map_star_of_pairwise_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : ∀ i, (A i i).im = 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.IsDiagonalizable ∧
      (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      A.charpoly.roots.toFinset.card = Fintype.card ι := by
  refine ⟨isDiagonalizable_of_pairwise_disjoint_gershgorinDisc hdisj, fun μ hroot ↦ ?_,
    fun μ heig ↦ ?_, card_roots_toFinset_charpoly_of_pairwise_disjoint_gershgorinDisc hdisj⟩
  · obtain ⟨i, hi⟩ := exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
    exact im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
      hchar (hdiag i) (fun j hj ↦ hdisj hj.symm) hi hroot
  · obtain ⟨i, hi⟩ := exists_mem_gershgorinDisc_of_hasEigenvalue heig
    exact im_eq_zero_of_charpoly_map_star_of_eigenvalue_mem_disjoint_gershgorinDisc
      hchar (hdiag i) (fun j hj ↦ hdisj hj.symm) hi heig

/-- Column-disc counterpart of
`isDiagonalizable_and_real_spectrum_of_charpoly_map_star_of_pairwise_disjoint_gershgorinDisc`. -/
theorem isDiagonalizable_and_real_spectrum_of_charpoly_map_star_of_pairwise_disjoint_colDisc
    {A : Matrix ι ι ℂ} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : ∀ i, (A i i).im = 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    A.IsDiagonalizable ∧
      (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      A.charpoly.roots.toFinset.card = Fintype.card ι := by
  refine ⟨isDiagonalizable_of_pairwise_disjoint_gershgorinColDisc hdisj, fun μ hroot ↦ ?_,
    fun μ heig ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_mem_gershgorinColDisc_of_hasEigenvalue
      ((hasEigenvalue_toLin'_iff_isRoot_charpoly_aux A μ).mpr hroot)
    exact im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinColDisc
      hchar (hdiag i) (fun j hj ↦ hdisj hj.symm) hi hroot
  · obtain ⟨i, hi⟩ := exists_mem_gershgorinColDisc_of_hasEigenvalue heig
    exact im_eq_zero_of_charpoly_map_star_of_eigenvalue_mem_disjoint_gershgorinColDisc
      hchar (hdiag i) (fun j hj ↦ hdisj hj.symm) hi heig
  · rw [← A.charpoly_transpose]
    exact card_roots_toFinset_charpoly_of_pairwise_disjoint_gershgorinDisc (A := Aᵀ) hdisj

/-- Under pairwise disjoint self-conjugate row Gershgorin hypotheses, the eigenvalues of `A`
form an injective family `eig : ι → ℝ` with `(eig i : ℂ) ∈ A.gershgorinDisc i`. -/
theorem exists_injective_real_eigenvalues_of_charpoly_map_star_of_pairwise_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} (hchar : A.charpoly.map (starRingEnd ℂ) = A.charpoly)
    (hdiag : ∀ i, (A i i).im = 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃ eig : ι → ℝ, Function.Injective eig ∧
      (∀ i, (eig i : ℂ) ∈ A.gershgorinDisc i) ∧
      (∀ i, Module.End.HasEigenvalue (Matrix.toLin' A) (eig i : ℂ)) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → ∃! i, μ = (eig i : ℂ)) := by
  have huniq : ∀ i : ι, ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) := fun i ↦
    existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinDisc
      hchar (hdiag i) (fun j hj ↦ hdisj hj.symm)
  choose eig heig_spec heig_uniq using huniq
  have hinj : Function.Injective eig := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (heig_spec i).1 (hij ▸ (heig_spec j).1)
  refine ⟨eig, hinj, fun i ↦ (heig_spec i).1, fun i ↦ (heig_spec i).2, fun μ hμ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_gershgorinDisc_of_hasEigenvalue hμ
  have him := im_eq_zero_of_charpoly_map_star_of_eigenvalue_mem_disjoint_gershgorinDisc
    hchar (hdiag i) (fun j hj ↦ hdisj hj.symm) hi hμ
  have hre : (μ.re : ℂ) = μ := Complex.ext rfl him.symm
  have hxi : μ.re = eig i := heig_uniq i μ.re ⟨hre.symm ▸ hi, hre.symm ▸ hμ⟩
  refine ⟨i, hre.symm.trans (congrArg Complex.ofReal hxi), fun j hj ↦ ?_⟩
  exact hinj (Complex.ofReal_injective
    (hj.symm.trans (hre.symm.trans (congrArg Complex.ofReal hxi))))

end PairwiseDisjointSpectrum

/-! ### 5. Specializations to `IsConjPermInvariant` and `IsWeaklyPseudoHermitianWith` -/

section Specializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isolated row Gershgorin root reality for `IsConjPermInvariant` when `(A i i).im = 0`. -/
theorem IsConjPermInvariant.im_eq_zero_of_mem_disjoint_gershgorinDisc {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 :=
  im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj hμ hroot

/-- Unique real root in an isolated row Gershgorin disc for `IsConjPermInvariant`. -/
theorem IsConjPermInvariant.existsUnique_real_isRoot_of_disjoint_gershgorinDisc {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot (x : ℂ) :=
  existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Unique real eigenvalue in an isolated row Gershgorin disc for `IsConjPermInvariant`. -/
theorem IsConjPermInvariant.existsUnique_real_eigenvalue_of_disjoint_gershgorinDisc {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) :=
  existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- At a fixed point `σ i = i` of `IsConjPermInvariant σ A`, any root in an isolated row
Gershgorin disc is automatically real. -/
theorem IsConjPermInvariant.im_eq_zero_of_fixed_of_mem_disjoint_gershgorinDisc {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 :=
  hA.im_eq_zero_of_mem_disjoint_gershgorinDisc
    (hA.im_diag_eq_zero_of_fixed hi) hdisj hμ hroot

/-- At a fixed point `σ i = i` of `IsConjPermInvariant σ A`, an isolated row Gershgorin disc
contains a unique real characteristic root. -/
theorem IsConjPermInvariant.existsUnique_real_isRoot_of_fixed_of_disjoint_gershgorinDisc
    {σ : ι ≃ ι} {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot (x : ℂ) :=
  hA.existsUnique_real_isRoot_of_disjoint_gershgorinDisc
    (hA.im_diag_eq_zero_of_fixed hi) hdisj

/-- At a fixed point `σ i = i` of `IsConjPermInvariant σ A`, an isolated row Gershgorin disc
contains a unique real eigenvalue. -/
theorem IsConjPermInvariant.existsUnique_real_eigenvalue_of_fixed_of_disjoint_gershgorinDisc
    {σ : ι ≃ ι} {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) :=
  hA.existsUnique_real_eigenvalue_of_disjoint_gershgorinDisc
    (hA.im_diag_eq_zero_of_fixed hi) hdisj

/-- Column-disc isolated root reality for `IsConjPermInvariant` when `(A i i).im = 0`. -/
theorem IsConjPermInvariant.im_eq_zero_of_mem_disjoint_gershgorinColDisc {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinColDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 :=
  im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinColDisc
    hA.charpoly_map_starRingEnd hdiag hdisj hμ hroot

/-- Column-disc unique real root for `IsConjPermInvariant` when `(A i i).im = 0`. -/
theorem IsConjPermInvariant.existsUnique_real_isRoot_of_disjoint_gershgorinColDisc {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧ A.charpoly.IsRoot (x : ℂ) :=
  existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Column-disc unique real eigenvalue for `IsConjPermInvariant` when `(A i i).im = 0`. -/
theorem IsConjPermInvariant.existsUnique_real_eigenvalue_of_disjoint_gershgorinColDisc
    {σ : ι ≃ ι} {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) :=
  existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Column-disc unique real eigenvalue at a fixed point `σ i = i` of `IsConjPermInvariant`. -/
theorem IsConjPermInvariant.existsUnique_real_eigenvalue_of_fixed_of_disjoint_gershgorinColDisc
    {σ : ι ≃ ι} {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {i : ι} (hi : σ i = i)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) :=
  hA.existsUnique_real_eigenvalue_of_disjoint_gershgorinColDisc
    (hA.im_diag_eq_zero_of_fixed hi) hdisj

/-- Pairwise disjoint row Gershgorin discs with real diagonal entries imply diagonalizability and
full real simple spectrum for `IsConjPermInvariant`. -/
theorem IsConjPermInvariant.isDiagonalizable_and_real_spectrum_of_pairwise_disjoint
    {σ : ι ≃ ι} {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A)
    (hdiag : ∀ i, (A i i).im = 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.IsDiagonalizable ∧
      (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      A.charpoly.roots.toFinset.card = Fintype.card ι :=
  isDiagonalizable_and_real_spectrum_of_charpoly_map_star_of_pairwise_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- When every index is fixed by `σ` (`∀ i, σ i = i`) and row Gershgorin discs are pairwise
disjoint, `IsConjPermInvariant σ A` implies diagonalizability and full real simple spectrum. -/
theorem IsConjPermInvariant.isDiagonalizable_and_real_spectrum_of_fixed_of_pairwise_disjoint
    {σ : ι ≃ ι} {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) (hfix : ∀ i, σ i = i)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.IsDiagonalizable ∧
      (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      A.charpoly.roots.toFinset.card = Fintype.card ι :=
  hA.isDiagonalizable_and_real_spectrum_of_pairwise_disjoint
    (fun i ↦ hA.im_diag_eq_zero_of_fixed (hfix i)) hdisj

/-- Isolated row Gershgorin root reality for `IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.im_eq_zero_of_mem_disjoint_gershgorinDisc
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 :=
  im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj hμ hroot

/-- Unique real root in an isolated row Gershgorin disc for `IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.existsUnique_real_isRoot_of_disjoint_gershgorinDisc
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot (x : ℂ) :=
  existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Unique real eigenvalue in an isolated row Gershgorin disc for
`IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.existsUnique_real_eigenvalue_of_disjoint_gershgorinDisc
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) :=
  existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Column-disc isolated root reality for `IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.im_eq_zero_of_mem_disjoint_gershgorinColDisc
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j))
    {μ : ℂ} (hμ : μ ∈ A.gershgorinColDisc i) (hroot : A.charpoly.IsRoot μ) :
    μ.im = 0 :=
  im_eq_zero_of_charpoly_map_star_of_mem_disjoint_gershgorinColDisc
    hA.charpoly_map_starRingEnd hdiag hdisj hμ hroot

/-- Column-disc unique real root for `IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.existsUnique_real_isRoot_of_disjoint_gershgorinColDisc
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧ A.charpoly.IsRoot (x : ℂ) :=
  existsUnique_real_isRoot_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Column-disc unique real eigenvalue for `IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.existsUnique_real_eigenvalue_of_disjoint_gershgorinColDisc
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinColDisc i ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ) :=
  existsUnique_real_eigenvalue_of_charpoly_map_star_of_disjoint_gershgorinColDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Pairwise disjoint row Gershgorin discs with real diagonal entries imply diagonalizability and
full real simple spectrum for `IsWeaklyPseudoHermitianWith`. -/
theorem IsWeaklyPseudoHermitianWith.isDiagonalizable_and_real_spectrum_of_pairwise_disjoint
    {A η : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitianWith A η)
    (hdiag : ∀ i, (A i i).im = 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.IsDiagonalizable ∧
      (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      A.charpoly.roots.toFinset.card = Fintype.card ι :=
  isDiagonalizable_and_real_spectrum_of_charpoly_map_star_of_pairwise_disjoint_gershgorinDisc
    hA.charpoly_map_starRingEnd hdiag hdisj

/-- Unique real root in an isolated row Gershgorin disc for `IsWeaklyPseudoHermitian`. -/
theorem IsWeaklyPseudoHermitian.existsUnique_real_isRoot_of_disjoint_gershgorinDisc
    {A : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitian A) {i : ι}
    (hdiag : (A i i).im = 0)
    (hdisj : ∀ j : ι, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot (x : ℂ) :=
  let ⟨_, hη⟩ := hA
  IsWeaklyPseudoHermitianWith.existsUnique_real_isRoot_of_disjoint_gershgorinDisc hη hdiag hdisj

/-- Pairwise disjoint row Gershgorin discs with real diagonal entries imply diagonalizability and
full real simple spectrum for `IsWeaklyPseudoHermitian`. -/
theorem IsWeaklyPseudoHermitian.isDiagonalizable_and_real_spectrum_of_pairwise_disjoint
    {A : Matrix ι ι ℂ} (hA : PaperLib.Matrix.IsWeaklyPseudoHermitian A)
    (hdiag : ∀ i, (A i i).im = 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.IsDiagonalizable ∧
      (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      A.charpoly.roots.toFinset.card = Fintype.card ι :=
  let ⟨_, hη⟩ := hA
  IsWeaklyPseudoHermitianWith.isDiagonalizable_and_real_spectrum_of_pairwise_disjoint hη
    hdiag hdisj

end Specializations

/-! ### 6. Two-by-Two Non-Hermitian Spectral Classification Witnesses -/

section Witnesses

private lemma offDiagRowSum_fin2_0 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.offDiagRowSum 0 = ‖M 0 1‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖M 0 j‖) (Finset.mem_univ 0)
  rw [Fin.sum_univ_two, ← offDiagRowSum_def] at h
  linarith

private lemma offDiagRowSum_fin2_1 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.offDiagRowSum 1 = ‖M 1 0‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖M 1 j‖) (Finset.mem_univ 1)
  rw [Fin.sum_univ_two, ← offDiagRowSum_def] at h
  linarith

private lemma pairwise_disjoint_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h01 : Disjoint (M.gershgorinDisc 0) (M.gershgorinDisc 1)) :
    Pairwise fun i j ↦ Disjoint (M.gershgorinDisc i) (M.gershgorinDisc j) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h01.symm
  · exact (hij rfl).elim

private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := by
  intro hs
  have h3 : (3 : ℝ) = 0 := by
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs]
    norm_num
  norm_num at h3

private lemma norm_one_sub_I_sub_one_add_I :
    ‖(1 - Complex.I) - (1 + Complex.I)‖ = 2 := by
  have hdiff : (1 - Complex.I) - (1 + Complex.I) = ((-2 : ℝ) : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp
    norm_num
  rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  norm_num

/-- **Witness 1 (overlapping discs, real diagonalizable spectrum)**:
`A = [[1 - I, 2], [2, 1 + I]]` is non-Hermitian and conjugate-permutation-invariant under
`Equiv.swap 0 1` with overlapping discs `closedBall (1 - I) 2` and `closedBall (1 + I) 2`, yet
is diagonalizable with two real eigenvalues `1 ± √3`. -/
theorem conjPermInvariant_overlapping_discs_real_spectrum_witness :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1 - Complex.I, 2], ![2, 1 + Complex.I]]
    IsConjPermInvariant σ A ∧
      ¬ A.IsHermitian ∧
      ¬ Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) ∧
      A.IsDiagonalizable ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) := by
  intro σ A
  have hconj : IsConjPermInvariant σ A := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ, A, sub_eq_add_neg]
  have hnotHerm : ¬ A.IsHermitian := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
    simp [A, Matrix.conjTranspose_apply] at h00
    norm_num at h00
  have hnotDisj : ¬ Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) := by
    rw [disjoint_gershgorinDisc_iff, offDiagRowSum_fin2_0, offDiagRowSum_fin2_1]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_one_sub_I_sub_one_add_I, Complex.norm_ofNat]
    norm_num
  have hchar : ∀ z : ℂ, A.charpoly.eval z = (z - 1) ^ 2 - 3 := fun z ↦ by
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [A]; ring_nf; rw [Complex.I_sq]; ring
  have hdiag : A.IsDiagonalizable := by
    let r1 : ℂ := 1 + (Real.sqrt 3 : ℂ)
    let r2 : ℂ := 1 - (Real.sqrt 3 : ℂ)
    have hr_ne : r1 ≠ r2 := fun heq ↦ sqrt_three_ne_zero <| Complex.ofReal_injective <| by
      have h1 : (2 : ℂ) * (Real.sqrt 3 : ℂ) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    have hcp : A.charpoly = (X - C r1) * (X - C r2) := by
      apply Polynomial.funext
      intro z
      rw [hchar z]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      calc
        (z - 1) ^ 2 - 3 = (z - 1) ^ 2 - (Real.sqrt 3 : ℂ) ^ 2 := by rw [hs3]
        _ = (z - r1) * (z - r2) := by simp only [r1, r2]; ring
    have hcop : IsCoprime (X - C r1) (X - C r2) := by
      refine ⟨C (r2 - r1)⁻¹, C (r1 - r2)⁻¹, ?_⟩
      have hne : r2 - r1 ≠ 0 := sub_ne_zero.mpr hr_ne.symm
      apply Polynomial.funext
      intro z
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one]
      field_simp [hne]
      ring
    have hsep : A.charpoly.Separable := by
      rw [hcp]
      exact (Polynomial.separable_X_sub_C).mul (Polynomial.separable_X_sub_C) hcop
    exact isDiagonalizable_of_squarefree_splits_aeval_eq_zero
      hsep.squarefree (IsAlgClosed.splits A.charpoly) (Matrix.aeval_self_charpoly A)
  have hreal : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0 := by
    intro μ hμ
    rw [hasEigenvalue_toLin'_iff_isRoot_charpoly_aux, Polynomial.IsRoot.def, hchar] at hμ
    have hsq : (μ - 1) ^ 2 = ((3 : ℝ) : ℂ) := sub_eq_zero.mp hμ
    have him2 := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero] at him2
    rcases mul_eq_zero.mp (by linarith : (μ.re - 1) * μ.im = 0) with hre1 | him0
    · have hre2 := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero, hre1, zero_mul, zero_sub] at hre2
      nlinarith [sq_nonneg μ.im]
    · exact him0
  exact ⟨hconj, hnotHerm, hnotDisj, hdiag, hreal⟩

/-- **Witness 2 (disjoint discs, non-real diagonal entries, non-real conjugate pair)**:
`A = [[1 - I, 1/2], [1/2, 1 + I]]` is conjugate-permutation-invariant under `Equiv.swap 0 1`
with pairwise disjoint Gershgorin discs, yet its diagonal entries have nonzero imaginary parts
and its eigenvalues `1 ± I * √3 / 2` form a non-real conjugate pair. -/
theorem conjPermInvariant_disjoint_nonreal_diag_complex_pair_witness :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1 - Complex.I, (1 / 2 : ℂ)], ![(1 / 2 : ℂ), 1 + Complex.I]]
    IsConjPermInvariant σ A ∧
      ¬ A.IsHermitian ∧
      Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) ∧
      (A 0 0).im ≠ 0 ∧
      (A 1 1).im ≠ 0 ∧
      A.IsDiagonalizable ∧
      ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ ∧
        Module.End.HasEigenvalue (Matrix.toLin' A) (star μ) ∧ μ.im ≠ 0 := by
  intro σ A
  have hconj : IsConjPermInvariant σ A := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ, A, sub_eq_add_neg]
  have hnotHerm : ¬ A.IsHermitian := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
    simp [A, Matrix.conjTranspose_apply] at h00
    norm_num at h00
  have hdisj01 : Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) := by
    rw [disjoint_gershgorinDisc_iff, offDiagRowSum_fin2_0, offDiagRowSum_fin2_1]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_div, norm_inv,
      norm_one_sub_I_sub_one_add_I, Complex.norm_ofNat]
    norm_num
  have hdiag :=
    isDiagonalizable_of_pairwise_disjoint_gershgorinDisc (pairwise_disjoint_fin2 hdisj01)
  let μ : ℂ := 1 + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hchar : ∀ z : ℂ, A.charpoly.eval z = (z - 1) ^ 2 + (3 / 4 : ℂ) := fun z ↦ by
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [A]; ring_nf; rw [Complex.I_sq]; ring
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hμ_eig : Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
    rw [hasEigenvalue_toLin'_iff_isRoot_charpoly_aux, Polynomial.IsRoot.def, hchar]
    have hcalc : (μ - 1) ^ 2 = Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2 / 4) := by
      simp only [μ]
      push_cast
      ring
    rw [hcalc, Complex.I_sq, hs3]
    ring
  have him_ne : μ.im ≠ 0 := by
    simp only [μ, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_mul, one_mul]
    intro h
    exact sqrt_three_ne_zero (by linarith)
  exact ⟨hconj, hnotHerm, hdisj01, by simp [A], by simp [A], hdiag, μ, hμ_eig,
    (hconj.hasEigenvalue_star_iff μ).mpr hμ_eig, him_ne⟩

/-- **Witness 3 (weakly pseudo-Hermitian isolated-disc real diagonalizable spectrum)**:
`A = [[0, I], [I, 4]]` is non-Hermitian and weakly pseudo-Hermitian with respect to
`pauliZKreinMetric = diag(1, -1)`; its disjoint Gershgorin discs `closedBall 0 1` and
`closedBall 4 1` force diagonalizability and two distinct real eigenvalues. -/
theorem weaklyPseudoHermitian_isolated_disc_real_spectrum_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, Complex.I], ![Complex.I, 4]]
    PaperLib.Matrix.IsWeaklyPseudoHermitianWith A PaperLib.Matrix.pauliZKreinMetric ∧
      ¬ A.IsHermitian ∧
      Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) ∧
      A.IsDiagonalizable ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      (∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc 0 ∧
        Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ)) ∧
      (∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc 1 ∧
        Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ)) := by
  intro A
  have hpseudo :
      PaperLib.Matrix.IsWeaklyPseudoHermitianWith A PaperLib.Matrix.pauliZKreinMetric := by
    refine ⟨PaperLib.Matrix.isUnit_pauliZKreinMetric, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hnotHerm : ¬ A.IsHermitian := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) h
    simp [A, Matrix.conjTranspose_apply] at h01
    norm_num at h01
  have hdisj01 : Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) := by
    rw [disjoint_gershgorinDisc_iff, offDiagRowSum_fin2_0, offDiagRowSum_fin2_1]
    simp [A]
    norm_num
  have hdiagIm : ∀ i : Fin 2, (A i i).im = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hdisj := pairwise_disjoint_fin2 hdisj01
  have hspec :=
    IsWeaklyPseudoHermitianWith.isDiagonalizable_and_real_spectrum_of_pairwise_disjoint
      hpseudo hdiagIm hdisj
  exact ⟨hpseudo, hnotHerm, hdisj01, hspec.1, hspec.2.2.1,
    IsWeaklyPseudoHermitianWith.existsUnique_real_eigenvalue_of_disjoint_gershgorinDisc
      hpseudo (i := 0) (hdiagIm 0) (fun j hj ↦ hdisj hj.symm),
    IsWeaklyPseudoHermitianWith.existsUnique_real_eigenvalue_of_disjoint_gershgorinDisc
      hpseudo (i := 1) (hdiagIm 1) (fun j hj ↦ hdisj hj.symm)⟩

/-- **Witness 4 (fixed-point conjugate-permutation-invariant isolated-disc real spectrum)**:
`A = [[0, 1], [-1, 4]]` is non-Hermitian and conjugate-permutation-invariant under
`Equiv.refl (Fin 2)`; its disjoint Gershgorin discs `closedBall 0 1` and `closedBall 4 1` force
diagonalizability and two distinct real eigenvalues. -/
theorem conjPermInvariant_fixed_diag_isolated_disc_real_spectrum_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (1 : ℂ)], ![-1, 4]]
    IsConjPermInvariant (Equiv.refl (Fin 2)) A ∧
      ¬ A.IsHermitian ∧
      Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) ∧
      A.IsDiagonalizable ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ.im = 0) ∧
      (∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc 0 ∧
        Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ)) ∧
      (∃! x : ℝ, (x : ℂ) ∈ A.gershgorinDisc 1 ∧
        Module.End.HasEigenvalue (Matrix.toLin' A) (x : ℂ)) := by
  intro A
  have hconj : IsConjPermInvariant (Equiv.refl (Fin 2)) A := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnotHerm : ¬ A.IsHermitian := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) h
    simp [A, Matrix.conjTranspose_apply] at h01
    norm_num at h01
  have hdisj01 : Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) := by
    rw [disjoint_gershgorinDisc_iff, offDiagRowSum_fin2_0, offDiagRowSum_fin2_1]
    simp [A]
    norm_num
  have hdisj := pairwise_disjoint_fin2 hdisj01
  have hspec :=
    hconj.isDiagonalizable_and_real_spectrum_of_fixed_of_pairwise_disjoint (fun _ ↦ rfl) hdisj
  exact ⟨hconj, hnotHerm, hdisj01, hspec.1, hspec.2.2.1,
    hconj.existsUnique_real_eigenvalue_of_fixed_of_disjoint_gershgorinDisc (i := 0) rfl
      (fun j hj ↦ hdisj hj.symm),
    hconj.existsUnique_real_eigenvalue_of_fixed_of_disjoint_gershgorinDisc (i := 1) rfl
      (fun j hj ↦ hdisj hj.symm)⟩

end Witnesses

end Matrix
