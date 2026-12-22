/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Wielandt's Theorem, Entrywise Domination, Ellingham–Zha Bounds, and PSD Spectral Inequalities

Reusable spectral-radius, phase-rigidity, row-sum eigenvalue, and Hermitian/PSD bounds over `ℝ` and
`ℂ` extending `PaperLib.LinearAlgebra.Matrix.HMatrix` and
`PaperLib.LinearAlgebra.Matrix.SmallGain`:

1. **Horn–Johnson Theorem 8.1.18 & entrywise modulus domination**:
   `Matrix.perronRoot_entrywiseAbs_le_of_norm_le`,
   `Matrix.toReal_spectralRadius_le_perronRoot_entrywiseAbs_le`,
   `Matrix.spectralRadius_le_spectralRadius_entrywiseAbs`,
   `Matrix.spectralRadius_entrywiseAbs_le_of_norm_le`,
   `Matrix.spectralRadius_le_spectralRadius_entrywiseAbs_le`,
   `Matrix.spectralRadius_le_spectralRadius_of_im_eq_zero_of_norm_le`,
   `Matrix.norm_le_perronRoot_of_mem_spectrum`, and
   `Matrix.norm_le_perronRoot_of_mulVec_eq_smul`.
2. **Wielandt's Theorem (Horn–Johnson Theorem 8.4.5 / Berman–Plemmons Theorem 2.14)**:
   entrywise-modulus and diagonal-unitary characterizations of `U.entrywiseAbs = 1`, forward
   phase-and-diagonal-unitary rigidity from an eigenvalue or eigenvector of modulus `perronRoot M`
   when `M` is irreducible, the converse spectral inclusion and spectral-radius equality, and full
   iff forms for eigenvalues and spectral radii.
3. **Ellingham–Zha Lemma 2.1 (Row-sum eigenvalue bounds)**: column-sum bracketing for nonnegative
   right eigenvectors of general real matrices and row-sum bracketing for nonnegative eigenvectors
   of real symmetric matrices (`Matrix.IsSymm.inf'_rowSum_le_of_mulVec_eq_smul_of_nonneg`,
   `Matrix.IsSymm.le_sup'_rowSum_of_mulVec_eq_smul_of_nonneg`, and
   `Matrix.IsSymm.mem_Icc_rowSum_of_mulVec_eq_smul_of_nonneg`).
4. **Complex Hermitian & PSD spectral radius and column-norm bounds**: unitary conjugation
   invariance of `spectrum`, `spectralRadius`, and `charpoly` (`Matrix.spectrum_conjStarAlgAut`,
   `Matrix.spectrum_conj_unitary`, `Matrix.spectralRadius_conjStarAlgAut`,
   `Matrix.spectralRadius_conj_unitary`, `Matrix.charpoly_conjStarAlgAut`,
   `Matrix.charpoly_conj_unitary`), Hermitian spectrum and spectral-radius formulas, PSD spectral
   radius attainment, and the PSD column-norm bound
   `Matrix.PosSemidef.sum_sq_norm_le_spectralRadius_mul_re_diag`.
5. **Concrete `Fin 2` non-vacuity and sharpness witnesses**: Wielandt phase-unitary equality
   witness, reducible sharpness counterexample, Ellingham–Zha strict-bracketing and
   nonsymmetric sharpness witnesses, and a singular complex `Fin 2` PSD witness.

## Main declarations

* `Matrix.perronRoot_entrywiseAbs_le_of_norm_le`,
  `Matrix.toReal_spectralRadius_le_perronRoot_entrywiseAbs_le`,
  `Matrix.spectralRadius_le_spectralRadius_entrywiseAbs_le`,
  `Matrix.spectralRadius_le_spectralRadius_of_im_eq_zero_of_norm_le`,
  `Matrix.norm_le_perronRoot_of_mem_spectrum`, `Matrix.norm_le_perronRoot_of_mulVec_eq_smul`.
* `Matrix.entrywiseAbs_eq_one_iff_exists_diagonal_circle`,
  `Matrix.IsIrreducible.entrywiseAbs_eq_of_mulVec_eq_smul_of_norm_eq`,
  `Matrix.IsIrreducible.exists_diagonal_circle_eq_of_mulVec_eq_smul_of_norm_eq`,
  `Matrix.IsIrreducible.exists_diagonal_circle_eq_of_mem_spectrum_of_norm_eq`,
  `Matrix.IsIrreducible.mem_spectrum_of_eq_smul_conj_entrywiseAbs_eq_one`,
  `Matrix.IsIrreducible.mem_spectrum_and_norm_eq_perronRoot_iff`,
  `Matrix.IsIrreducible.mem_spectrum_iff_exists_entrywiseAbs_eq_one_of_norm_eq`,
  `Matrix.IsIrreducible.toReal_spectralRadius_eq_perronRoot_iff`.
* `Matrix.IsSymm.inf'_rowSum_le_of_mulVec_eq_smul_of_nonneg`,
  `Matrix.IsSymm.le_sup'_rowSum_of_mulVec_eq_smul_of_nonneg`,
  `Matrix.IsSymm.mem_Icc_rowSum_of_mulVec_eq_smul_of_nonneg`.
* `Matrix.spectrum_conjStarAlgAut`, `Matrix.spectrum_conj_unitary`,
  `Matrix.spectralRadius_conjStarAlgAut`, `Matrix.spectralRadius_conj_unitary`,
  `Matrix.charpoly_conjStarAlgAut`, `Matrix.charpoly_conj_unitary`,
  `Matrix.IsHermitian.spectrum_eq_image_univ`,
  `Matrix.IsHermitian.toReal_spectralRadius_eq_sup'_abs_eigenvalues`,
  `Matrix.PosSemidef.toReal_spectralRadius_eq_sup'_eigenvalues`,
  `Matrix.PosSemidef.toReal_spectralRadius_mem_spectrum`,
  `Matrix.PosSemidef.sum_sq_norm_le_spectralRadius_mul_re_diag`.
* `Matrix.wielandt_fin_two_witness`, `Matrix.wielandt_reducible_fin_two_sharpness`,
  `Matrix.ellinghamZha_fin_two_witness`, `Matrix.ellinghamZha_nonsymmetric_fin_two_sharpness`,
  `Matrix.posSemidef_singular_fin_two_witness`.

## References

* Aniruddha Samanta, Deepshikha, *Spectral properties of distance Laplacian matrices of complex
  unit gain graphs*, arXiv:2507.21345 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace Matrix

/-! ### 1. Horn–Johnson Theorem 8.1.18 and entrywise modulus domination -/

section EntrywiseDomination

variable {ι : Type*} [Fintype ι]

/-- **Entrywise modulus Perron monotonicity**: if `‖N i j‖ ≤ M i j` entrywise for a complex
matrix `N` and a real matrix `M`, then `perronRoot N.entrywiseAbs ≤ perronRoot M`. -/
theorem perronRoot_entrywiseAbs_le_of_norm_le {R : Type*} [SeminormedAddCommGroup R]
    {N : Matrix ι ι R} {M : Matrix ι ι ℝ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    perronRoot N.entrywiseAbs ≤ perronRoot M :=
  perronRoot_le_of_entrywise_le N.entrywiseAbs_isEntrywiseNonneg fun i j ↦ by
    simpa [entrywiseAbs_apply] using hNM i j

/-- **Horn–Johnson entrywise spectral-radius domination (real chain)**: if `‖N i j‖ ≤ M i j`
entrywise, then `(spectralRadius ℂ N).toReal` is bounded above by `perronRoot N.entrywiseAbs` and
by `perronRoot M`. -/
theorem toReal_spectralRadius_le_perronRoot_entrywiseAbs_le {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    (spectralRadius ℂ N).toReal ≤ perronRoot N.entrywiseAbs ∧
      (spectralRadius ℂ N).toReal ≤ perronRoot M :=
  ⟨toReal_spectralRadius_le_perronRoot_entrywiseAbs N,
    toReal_spectralRadius_le_perronRoot_of_norm_le hNM⟩

/-- The complex spectral radius of `N` is at most that of its entrywise modulus `|N|`. -/
theorem spectralRadius_le_spectralRadius_entrywiseAbs (N : Matrix ι ι ℂ) :
    spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) := by
  calc spectralRadius ℂ N
      ≤ ENNReal.ofReal (perronRoot N.entrywiseAbs) :=
        spectralRadius_le_of_norm_le fun i j ↦ by simp [entrywiseAbs_apply]
    _ = spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) :=
        spectralRadius_map_ofReal_eq_ofReal_perronRoot N.entrywiseAbs

/-- If `‖N i j‖ ≤ M i j` entrywise, then the complex spectral radius of `|N|` is at most that
of `M`. -/
theorem spectralRadius_entrywiseAbs_le_of_norm_le {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤
      spectralRadius ℂ (M.map Complex.ofReal) :=
  calc spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal)
      = ENNReal.ofReal (perronRoot N.entrywiseAbs) :=
        (spectralRadius_map_ofReal_eq_ofReal_perronRoot N.entrywiseAbs).symm
    _ ≤ ENNReal.ofReal (perronRoot M) :=
        ENNReal.ofReal_le_ofReal (perronRoot_entrywiseAbs_le_of_norm_le hNM)
    _ = spectralRadius ℂ (M.map Complex.ofReal) :=
        spectralRadius_map_ofReal_eq_ofReal_perronRoot M

/-- **Horn–Johnson entrywise spectral-radius domination (`ℝ≥0∞` chain)**: if `‖N i j‖ ≤ M i j`
entrywise, then `spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal)` and
`spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤ spectralRadius ℂ (M.map Complex.ofReal)`. -/
theorem spectralRadius_le_spectralRadius_entrywiseAbs_le {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ∧
      spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤
        spectralRadius ℂ (M.map Complex.ofReal) :=
  ⟨spectralRadius_le_spectralRadius_entrywiseAbs N,
    spectralRadius_entrywiseAbs_le_of_norm_le hNM⟩

/-- **Horn–Johnson entrywise spectral-radius domination (complex dominating matrix)**: if
`M : Matrix ι ι ℂ` has real entries (`(M i j).im = 0`) satisfying `‖N i j‖ ≤ (M i j).re`
entrywise, then `spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal)` and
`spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤ spectralRadius ℂ M`. -/
theorem spectralRadius_le_spectralRadius_of_im_eq_zero_of_norm_le {N M : Matrix ι ι ℂ}
    (hNM : ∀ i j, (M i j).im = 0 ∧ ‖N i j‖ ≤ (M i j).re) :
    spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ∧
      spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤ spectralRadius ℂ M := by
  have hM : (M.map Complex.re).map Complex.ofReal = M := by
    ext i j
    exact Complex.ext (by simp) (by simp [(hNM i j).1])
  simpa [hM] using spectralRadius_le_spectralRadius_entrywiseAbs_le (M := M.map Complex.re)
    fun i j ↦ (hNM i j).2

/-- Every element of `spectrum ℂ N` has modulus at most `perronRoot M` whenever `‖N i j‖ ≤ M i j`
entrywise. -/
theorem norm_le_perronRoot_of_mem_spectrum [DecidableEq ι] {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ N) :
    ‖μ‖ ≤ perronRoot M := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ N := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hμ le_rfl
  have hsp : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (perronRoot M) :=
    hle.trans (spectralRadius_le_of_norm_le hNM)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hsp
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg M)).mp hsp

/-- Every element of `spectrum ℂ N` has modulus at most `perronRoot N.entrywiseAbs`. -/
theorem norm_le_perronRoot_entrywiseAbs_of_mem_spectrum [DecidableEq ι] (N : Matrix ι ι ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ N) : ‖μ‖ ≤ perronRoot N.entrywiseAbs :=
  norm_le_perronRoot_of_mem_spectrum (M := N.entrywiseAbs) (fun _ _ ↦ le_rfl) hμ

/-- Every complex eigenvalue of `N` has modulus at most `perronRoot M` whenever `‖N i j‖ ≤ M i j`
entrywise. -/
theorem norm_le_perronRoot_of_mulVec_eq_smul {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0) (hNz : N *ᵥ z = μ • z) :
    ‖μ‖ ≤ perronRoot M := by
  classical
  exact norm_le_perronRoot_of_mem_spectrum hNM
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hNz⟩)

/-- Every complex eigenvalue of `N` has modulus at most `perronRoot N.entrywiseAbs`. -/
theorem norm_le_perronRoot_entrywiseAbs_of_mulVec_eq_smul (N : Matrix ι ι ℂ) {μ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (hNz : N *ᵥ z = μ • z) : ‖μ‖ ≤ perronRoot N.entrywiseAbs :=
  norm_le_perronRoot_of_mulVec_eq_smul (M := N.entrywiseAbs) (fun _ _ ↦ le_rfl) hz hNz

end EntrywiseDomination

/-! ### 2. Diagonal unitaries and Wielandt's Theorem -/

section Wielandt

section DiagUnitary

section Decidable

variable {ι : Type*} [DecidableEq ι]

/-- The entrywise modulus of a diagonal matrix with entries on `Circle` is `1`. -/
theorem entrywiseAbs_diagonal_circle (d : ι → Circle) :
    (diagonal (fun i ↦ (d i : ℂ))).entrywiseAbs = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [entrywiseAbs_apply]
  · simp [entrywiseAbs_apply, hij]

/-- A complex square matrix satisfies `U.entrywiseAbs = 1` if and only if it is diagonal with
diagonal entries lying on `Circle`. -/
theorem entrywiseAbs_eq_one_iff_exists_diagonal_circle (U : Matrix ι ι ℂ) :
    U.entrywiseAbs = 1 ↔ ∃ d : ι → Circle, U = diagonal fun i ↦ (d i : ℂ) := by
  constructor
  · intro hU
    have hnorm : ∀ i, ‖U i i‖ = 1 := fun i ↦ by
      simpa [entrywiseAbs_apply] using congr_fun₂ hU i i
    refine ⟨fun i ↦ ⟨U i i, mem_sphere_zero_iff_norm.mpr (hnorm i)⟩, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hij0 : ‖U i j‖ = 0 := by
        simpa [entrywiseAbs_apply, hij] using congr_fun₂ hU i j
      simp [hij, norm_eq_zero.mp hij0]
  · rintro ⟨d, rfl⟩
    exact entrywiseAbs_diagonal_circle d

end Decidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any diagonal matrix with entries on `Circle` belongs to `Matrix.unitaryGroup ι ℂ`. -/
theorem diagonal_circle_mem_unitaryGroup (d : ι → Circle) :
    diagonal (fun i ↦ (d i : ℂ)) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [RCLike.star_def, ← Circle.coe_inv_eq_conj]
  · simp [hij]

/-- Any complex square matrix with `U.entrywiseAbs = 1` belongs to `Matrix.unitaryGroup ι ℂ`. -/
theorem mem_unitaryGroup_of_entrywiseAbs_eq_one {U : Matrix ι ι ℂ} (hU : U.entrywiseAbs = 1) :
    U ∈ Matrix.unitaryGroup ι ℂ := by
  obtain ⟨d, rfl⟩ := (entrywiseAbs_eq_one_iff_exists_diagonal_circle U).mp hU
  exact diagonal_circle_mem_unitaryGroup d

/-- If `U.entrywiseAbs = 1`, then `U * Uᴴ = 1`. -/
theorem mul_conjTranspose_eq_one_of_entrywiseAbs_eq_one {U : Matrix ι ι ℂ}
    (hU : U.entrywiseAbs = 1) : U * Uᴴ = 1 := by
  have hu := (mem_unitaryGroup_iff.mp (mem_unitaryGroup_of_entrywiseAbs_eq_one hU))
  simpa [star_eq_conjTranspose] using hu

/-- If `U.entrywiseAbs = 1`, then `Uᴴ * U = 1`. -/
theorem conjTranspose_mul_eq_one_of_entrywiseAbs_eq_one {U : Matrix ι ι ℂ}
    (hU : U.entrywiseAbs = 1) : Uᴴ * U = 1 := by
  have hu := (mem_unitaryGroup_iff'.mp (mem_unitaryGroup_of_entrywiseAbs_eq_one hU))
  simpa [star_eq_conjTranspose] using hu

/-- Rotating and diagonal-unitary conjugating a nonnegative real matrix preserves its entrywise
modulus. -/
theorem entrywiseAbs_smul_conj_eq_of_entrywiseAbs_eq_one (c : Circle) {U : Matrix ι ι ℂ}
    (hU : U.entrywiseAbs = 1) {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    ((c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)).entrywiseAbs = M := by
  obtain ⟨d, rfl⟩ := (entrywiseAbs_eq_one_iff_exists_diagonal_circle U).mp hU
  ext i j
  rw [entrywiseAbs_apply, Matrix.smul_apply, smul_eq_mul, diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  simp [Pi.star_apply, Real.norm_of_nonneg (hM i j)]

end DiagUnitary

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma isIrreducible_perronRoot_eigenvector {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) :
    0 < perronRoot M ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = perronRoot M • v := by
  obtain ⟨r, hr, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hr_eq : perronRoot M = r := perronRoot_eq_of_isIrreducible_mulVec hM hr.le hv hMv
  exact ⟨hr_eq ▸ hr, v, hv, hr_eq ▸ hMv⟩

private lemma isIrreducible_mulVec_norm_eq_of_norm_eq {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ} {z : ι → ℂ}
    (hNz : N *ᵥ z = μ • z) (hμ : ‖μ‖ = perronRoot M) :
    M *ᵥ (fun i ↦ ‖z i‖) = perronRoot M • (fun i ↦ ‖z i‖) := by
  obtain ⟨_, v, hv, hMv⟩ := isIrreducible_perronRoot_eigenvector hM
  have hy_ineq : perronRoot M • (fun i ↦ ‖z i‖) ≤ M *ᵥ (fun i ↦ ‖z i‖) := fun i ↦ by
    have hi := congrArg (‖·‖) (congrFun hNz i)
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hμ] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hi, mulVec, dotProduct]
    calc ‖∑ j, N i j * z j‖
        ≤ ∑ j, ‖N i j * z j‖ := norm_sum_le _ _
      _ = ∑ j, ‖N i j‖ * ‖z j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j, M i j * ‖z j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hNM i j) (norm_nonneg _)
  exact hM.mulVec_eq_smul_of_smul_le_mulVec hv hMv hy_ineq

/-- Under the hypotheses of Wielandt's theorem, every eigenvector `z` of `N` belonging to an
eigenvalue `μ` with `‖μ‖ = perronRoot M` has strictly nonzero entries everywhere. -/
theorem IsIrreducible.pos_norm_of_mulVec_eq_smul_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (hNz : N *ᵥ z = μ • z) (hμ : ‖μ‖ = perronRoot M) (i : ι) :
    0 < ‖z i‖ := by
  have hy_nn : (0 : ι → ℝ) ≤ fun j ↦ ‖z j‖ := fun j ↦ norm_nonneg _
  have hy_ne : (fun j ↦ ‖z j‖) ≠ 0 := fun h ↦
    hz (funext fun j ↦ norm_eq_zero.mp (congrFun h j))
  exact hM.pos_of_mulVec_eq_smul hy_nn hy_ne
    (isIrreducible_mulVec_norm_eq_of_norm_eq hM hNM hNz hμ) i

/-- Under the hypotheses of Wielandt's theorem, if `N` has an eigenvalue `μ` with
`‖μ‖ = perronRoot M`, then `N.entrywiseAbs = M`. -/
theorem IsIrreducible.entrywiseAbs_eq_of_mulVec_eq_smul_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (hNz : N *ᵥ z = μ • z) (hμ : ‖μ‖ = perronRoot M) :
    N.entrywiseAbs = M := by
  have hy_pos : ∀ j, 0 < ‖z j‖ := hM.pos_norm_of_mulVec_eq_smul_of_norm_eq hNM hz hNz hμ
  have hMy := isIrreducible_mulVec_norm_eq_of_norm_eq hM hNM hNz hμ
  ext i j
  rw [entrywiseAbs_apply]
  have hi_le : perronRoot M * ‖z i‖ ≤ ∑ k, ‖N i k‖ * ‖z k‖ := by
    have hi := congrArg (‖·‖) (congrFun hNz i)
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hμ] at hi
    rw [← hi, mulVec, dotProduct]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
  have hi_eq : (M *ᵥ fun k ↦ ‖z k‖) i = perronRoot M * ‖z i‖ := congrFun hMy i
  have hdiff_nonpos : ∑ k, (M i k - ‖N i k‖) * ‖z k‖ ≤ 0 := by
    have h1 : ∑ k, (M i k - ‖N i k‖) * ‖z k‖ =
        (M *ᵥ fun k ↦ ‖z k‖) i - ∑ k, ‖N i k‖ * ‖z k‖ := by
      simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hNM i k)) (hy_pos k).le).mp
    (le_antisymm hdiff_nonpos (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hNM i k)) (hy_pos k).le)) j (Finset.mem_univ j)
  have hsub0 : M i j - ‖N i j‖ = 0 := (mul_eq_zero.mp hterm).resolve_right (hy_pos j).ne'
  linarith

variable [DecidableEq ι]

/-- **Wielandt's theorem (forward eigenvector form)**: if `M` is irreducible,
`‖N i j‖ ≤ M i j` entrywise, and `N *ᵥ z = μ • z` for some `z ≠ 0` and
`‖μ‖ = perronRoot M`, then there exists `d : ι → Circle` such that, with
`U := Matrix.diagonal (fun i ↦ (d i : ℂ))`,
`N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ)`. -/
theorem IsIrreducible.exists_diagonal_circle_eq_of_mulVec_eq_smul_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (hNz : N *ᵥ z = μ • z) (hμ : ‖μ‖ = perronRoot M) :
    ∃ d : ι → Circle,
      let U := diagonal (fun i ↦ (d i : ℂ))
      N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ) := by
  have hr_pos : 0 < perronRoot M := perronRoot_pos_of_isIrreducible hM
  have hrC : (perronRoot M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hy_pos : ∀ i, 0 < ‖z i‖ := hM.pos_norm_of_mulVec_eq_smul_of_norm_eq hNM hz hNz hμ
  have hMy : M *ᵥ (fun i ↦ ‖z i‖) = perronRoot M • (fun i ↦ ‖z i‖) :=
    isIrreducible_mulVec_norm_eq_of_norm_eq hM hNM hNz hμ
  let d : ι → Circle := fun i ↦
    ⟨z i / (‖z i‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (hy_pos i).ne'])⟩
  let ζ : Circle :=
    ⟨μ / (perronRoot M : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hμ, div_self hr_pos.ne'])⟩
  let U : Matrix ι ι ℂ := diagonal fun i ↦ (d i : ℂ)
  have hUUH : U * Uᴴ = 1 :=
    mul_conjTranspose_eq_one_of_entrywiseAbs_eq_one (entrywiseAbs_diagonal_circle d)
  have hUHU : Uᴴ * U = 1 :=
    conjTranspose_mul_eq_one_of_entrywiseAbs_eq_one (entrywiseAbs_diagonal_circle d)
  let yℂ : ι → ℂ := fun i ↦ (‖z i‖ : ℂ)
  have hUy : U *ᵥ yℂ = z := by
    ext i
    rw [mulVec_diagonal]
    have hni : (‖z i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy_pos i).ne'
    change (z i / (‖z i‖ : ℂ)) * (‖z i‖ : ℂ) = z i
    exact div_mul_cancel₀ _ hni
  let A : Matrix ι ι ℂ := (ζ : ℂ)⁻¹ • (Uᴴ * N * U)
  have hAy : A *ᵥ yℂ = (perronRoot M : ℂ) • yℂ := by
    calc A *ᵥ yℂ
        = (ζ : ℂ)⁻¹ • (Uᴴ *ᵥ (N *ᵥ (U *ᵥ yℂ))) := by
          dsimp only [A]
          rw [Matrix.smul_mulVec, Matrix.mul_assoc Uᴴ N U, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = (ζ : ℂ)⁻¹ • (Uᴴ *ᵥ (μ • z)) := by rw [hUy, hNz]
      _ = ((ζ : ℂ)⁻¹ * μ) • (Uᴴ *ᵥ (U *ᵥ yℂ)) := by
          rw [Matrix.mulVec_smul, smul_smul, hUy]
      _ = (perronRoot M : ℂ) • yℂ := by
          rw [Matrix.mulVec_mulVec, hUHU, Matrix.one_mulVec]
          congr 1
          have hζμ : (ζ : ℂ) * (perronRoot M : ℂ) = μ := by
            change (μ / (perronRoot M : ℂ)) * (perronRoot M : ℂ) = μ
            exact div_mul_cancel₀ μ hrC
          rw [← hζμ, ← mul_assoc, inv_mul_cancel₀ ζ.coe_ne_zero, one_mul]
  have hA_norm : ∀ i j, ‖A i j‖ ≤ M i j := fun i j ↦ by
    have hUH : Uᴴ = diagonal fun k ↦ star (d k : ℂ) := diagonal_conjTranspose _
    have hAij : A i j = (ζ : ℂ)⁻¹ * (star (d i : ℂ) * N i j * (d j : ℂ)) := by
      simp only [A, U, hUH, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
    rw [hAij, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_mul, norm_mul,
      norm_star, Circle.norm_coe, Circle.norm_coe, one_mul, mul_one]
    exact hNM i j
  have hA_eq : A = M.map Complex.ofReal := by
    have hre_row : ∀ i, ∑ j, (M i j - (A i j).re) * ‖z j‖ = 0 := fun i ↦ by
      have h1 : ((A *ᵥ yℂ) i).re = ((perronRoot M : ℂ) * yℂ i).re :=
        congrArg Complex.re (congrFun hAy i)
      have h2 : ∑ j, (A i j).re * ‖z j‖ = perronRoot M * ‖z i‖ := by
        simpa [mulVec, dotProduct, yℂ, Complex.re_sum] using h1
      have h3 : ∑ j, M i j * ‖z j‖ = perronRoot M * ‖z i‖ := congrFun hMy i
      have h4 : ∑ j, (M i j - (A i j).re) * ‖z j‖ =
          (∑ j, M i j * ‖z j‖) - ∑ j, (A i j).re * ‖z j‖ := by
        simp [sub_mul, Finset.sum_sub_distrib]
      linarith
    ext i j
    have hnn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ (M i k - (A i k).re) * ‖z k‖ := fun k _ ↦
      mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm (A i k)).trans (hA_norm i k)))
        (hy_pos k).le
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hre_row i) j (Finset.mem_univ j)
    have hre : (A i j).re = M i j := by
      have := (mul_eq_zero.mp hterm).resolve_right (hy_pos j).ne'
      linarith
    have him_sq : (A i j).im ^ 2 ≤ 0 := by
      have hnorm_sq : (A i j).re ^ 2 + (A i j).im ^ 2 = ‖A i j‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hsq : ‖A i j‖ ^ 2 ≤ M i j ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA_norm i j) 2
      rw [← hnorm_sq, hre] at hsq
      linarith
    have him : (A i j).im = 0 := sq_eq_zero_iff.mp (le_antisymm him_sq (sq_nonneg _))
    exact Complex.ext (by simp [hre]) (by simp [him])
  refine ⟨d, ?_⟩
  dsimp only
  have hconj : U * A * Uᴴ = (ζ : ℂ)⁻¹ • N := by
    simp only [A, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc U * (Uᴴ * N * U) * Uᴴ
        = (U * Uᴴ) * N * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
  change N = (ζ : ℂ) • (U * M.map Complex.ofReal * Uᴴ)
  rw [← hA_eq, hconj, smul_smul, mul_inv_cancel₀ ζ.coe_ne_zero, one_smul]

/-- **Wielandt's Theorem (forward `Circle` + unitary form)**: if `M` is irreducible,
`‖N i j‖ ≤ M i j` entrywise, and `N *ᵥ z = μ • z` for some `z ≠ 0` and `‖μ‖ = perronRoot M`, then
there exist `c : Circle` and `d : ι → Circle` with `(c : ℂ) * (perronRoot M : ℂ) = μ` such that
`U := Matrix.diagonal (fun i ↦ (d i : ℂ))` satisfies `U ∈ Matrix.unitaryGroup ι ℂ`,
`U.entrywiseAbs = 1`, and `N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)`. -/
theorem IsIrreducible.exists_circle_diagonal_eq_of_mulVec_eq_smul_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (hNz : N *ᵥ z = μ • z) (hμ : ‖μ‖ = perronRoot M) :
    ∃ (c : Circle) (d : ι → Circle),
      (c : ℂ) * (perronRoot M : ℂ) = μ ∧
        let U := diagonal (fun i ↦ (d i : ℂ))
        U ∈ Matrix.unitaryGroup ι ℂ ∧ U.entrywiseAbs = 1 ∧
          N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
  have hr_pos : 0 < perronRoot M := perronRoot_pos_of_isIrreducible hM
  have hrC : (perronRoot M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  obtain ⟨d, hd⟩ := hM.exists_diagonal_circle_eq_of_mulVec_eq_smul_of_norm_eq hNM hz hNz hμ
  refine ⟨⟨μ / (perronRoot M : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hμ, div_self hr_pos.ne'])⟩,
    d, div_mul_cancel₀ μ hrC, diagonal_circle_mem_unitaryGroup d, entrywiseAbs_diagonal_circle d,
    hd⟩

/-- **Wielandt's Theorem (forward spectrum form)**: if `M` is irreducible, `‖N i j‖ ≤ M i j`
entrywise, and `μ ∈ spectrum ℂ N` satisfies `‖μ‖ = perronRoot M`, then there exists
`d : ι → Circle` such that, with `U := Matrix.diagonal (fun i ↦ (d i : ℂ))`,
`N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ)`. -/
theorem IsIrreducible.exists_diagonal_circle_eq_of_mem_spectrum_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    (hμ_spec : μ ∈ spectrum ℂ N) (hμ : ‖μ‖ = perronRoot M) :
    ∃ d : ι → Circle,
      let U := diagonal (fun i ↦ (d i : ℂ))
      N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ) := by
  obtain ⟨z, hz, hNz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  exact hM.exists_diagonal_circle_eq_of_mulVec_eq_smul_of_norm_eq hNM hz hNz hμ

/-- **Wielandt's Theorem (forward spectrum `Circle` + unitary form)** for `μ ∈ spectrum ℂ N` with
`‖μ‖ = perronRoot M`. -/
theorem IsIrreducible.exists_circle_diagonal_eq_of_mem_spectrum_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    (hμ_spec : μ ∈ spectrum ℂ N) (hμ : ‖μ‖ = perronRoot M) :
    ∃ (c : Circle) (d : ι → Circle),
      (c : ℂ) * (perronRoot M : ℂ) = μ ∧
        let U := diagonal (fun i ↦ (d i : ℂ))
        U ∈ Matrix.unitaryGroup ι ℂ ∧ U.entrywiseAbs = 1 ∧
          N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
  obtain ⟨z, hz, hNz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  exact hM.exists_circle_diagonal_eq_of_mulVec_eq_smul_of_norm_eq hNM hz hNz hμ

/-- **Wielandt's Theorem (converse)**: if `M` is irreducible and
`N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)` for some `c : Circle` and diagonal unitary `U`
satisfying `U.entrywiseAbs = 1`, then `(c : ℂ) * (perronRoot M : ℂ) ∈ spectrum ℂ N`,
`‖(c : ℂ) * (perronRoot M : ℂ)‖ = perronRoot M`, and `(spectralRadius ℂ N).toReal = perronRoot M`.
-/
theorem IsIrreducible.mem_spectrum_of_eq_smul_conj_entrywiseAbs_eq_one {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N U : Matrix ι ι ℂ} {c : Circle} (hU : U.entrywiseAbs = 1)
    (hN : N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)) :
    (c : ℂ) * (perronRoot M : ℂ) ∈ spectrum ℂ N ∧
      ‖(c : ℂ) * (perronRoot M : ℂ)‖ = perronRoot M ∧
      (spectralRadius ℂ N).toReal = perronRoot M := by
  obtain ⟨hr_pos, v, hv, hMv⟩ := isIrreducible_perronRoot_eigenvector hM
  let vℂ : ι → ℂ := fun i ↦ (v i : ℂ)
  have hMvℂ : M.map Complex.ofReal *ᵥ vℂ = (perronRoot M : ℂ) • vℂ := by
    ext i
    have hi := congrArg Complex.ofReal (congrFun hMv i)
    simpa [mulVec, dotProduct, vℂ] using hi
  have hUHU : Uᴴ * U = 1 := conjTranspose_mul_eq_one_of_entrywiseAbs_eq_one hU
  let z : ι → ℂ := U *ᵥ vℂ
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : Uᴴ *ᵥ z = vℂ := by dsimp only [z]; rw [mulVec_mulVec, hUHU, one_mulVec]
    rw [hz0, mulVec_zero] at h1
    have hvi : (v i₀ : ℂ) = 0 := congrFun h1 i₀ |>.symm
    exact (hv i₀).ne' (Complex.ofReal_eq_zero.mp hvi)
  have hNz : N *ᵥ z = ((c : ℂ) * (perronRoot M : ℂ)) • z := by
    rw [hN, smul_mulVec]
    calc (c : ℂ) • ((U * M.map Complex.ofReal * Uᴴ) *ᵥ (U *ᵥ vℂ))
        = (c : ℂ) • (U *ᵥ (M.map Complex.ofReal *ᵥ ((Uᴴ * U) *ᵥ vℂ))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (c : ℂ) • (U *ᵥ ((perronRoot M : ℂ) • vℂ)) := by
          rw [hUHU, one_mulVec, hMvℂ]
      _ = ((c : ℂ) * (perronRoot M : ℂ)) • z := by
          rw [Matrix.mulVec_smul, smul_smul]
  have hmem : (c : ℂ) * (perronRoot M : ℂ) ∈ spectrum ℂ N :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, hNz⟩
  have hnorm : ‖(c : ℂ) * (perronRoot M : ℂ)‖ = perronRoot M := by
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hNM : ∀ i j, ‖N i j‖ ≤ M i j := fun i j ↦ by
    rw [hN]
    have h := congr_fun₂ (entrywiseAbs_smul_conj_eq_of_entrywiseAbs_eq_one c hU hM.nonneg) i j
    simpa [entrywiseAbs_apply] using h.le
  have hspec_eq : spectralRadius ℂ N = ENNReal.ofReal (perronRoot M) := by
    refine le_antisymm (spectralRadius_le_of_norm_le hNM) ?_
    rw [spectralRadius_eq_of_unital]
    refine le_iSup₂_of_le ((c : ℂ) * (perronRoot M : ℂ)) hmem ?_
    rw [← ofReal_norm, hnorm]
  exact ⟨hmem, hnorm, by rw [hspec_eq, ENNReal.toReal_ofReal hr_pos.le]⟩

/-- **Berman–Plemmons spectral rigidity (eigenvalue form)**: for irreducible `M` and
`‖N i j‖ ≤ M i j` entrywise, `μ ∈ spectrum ℂ N ∧ ‖μ‖ = perronRoot M` holds if and only if
`‖μ‖ = perronRoot M` and there exists a diagonal unitary matrix `U` with `U.entrywiseAbs = 1` such
that `N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ)`. -/
theorem IsIrreducible.mem_spectrum_and_norm_eq_perronRoot_iff {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) (μ : ℂ) :
    μ ∈ spectrum ℂ N ∧ ‖μ‖ = perronRoot M ↔
      ‖μ‖ = perronRoot M ∧ ∃ U : Matrix ι ι ℂ, U.entrywiseAbs = 1 ∧
        N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ) := by
  constructor
  · rintro ⟨hspec, hnorm⟩
    obtain ⟨d, hd⟩ :=
      hM.exists_diagonal_circle_eq_of_mem_spectrum_of_norm_eq hNM hspec hnorm
    exact ⟨hnorm, diagonal (fun i ↦ (d i : ℂ)), entrywiseAbs_diagonal_circle d, hd⟩
  · rintro ⟨hnorm, U, hU, hN⟩
    have hr_pos : 0 < perronRoot M := perronRoot_pos_of_isIrreducible hM
    have hrC : (perronRoot M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let c : Circle := ⟨μ / (perronRoot M : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hnorm, div_self hr_pos.ne'])⟩
    have hc_mul : (c : ℂ) * (perronRoot M : ℂ) = μ := div_mul_cancel₀ μ hrC
    have hN' : N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := hN
    have hconv := hM.mem_spectrum_of_eq_smul_conj_entrywiseAbs_eq_one hU hN'
    exact ⟨hc_mul ▸ hconv.1, hnorm⟩

/-- **Berman–Plemmons spectral rigidity (fixed-modulus eigenvalue iff)**: when `‖μ‖ = perronRoot M`,
`μ ∈ spectrum ℂ N` if and only if there exists `U : Matrix ι ι ℂ` with `U.entrywiseAbs = 1` such
that `N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ)`. -/
theorem IsIrreducible.mem_spectrum_iff_exists_entrywiseAbs_eq_one_of_norm_eq {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    (hμ : ‖μ‖ = perronRoot M) :
    μ ∈ spectrum ℂ N ↔ ∃ U : Matrix ι ι ℂ, U.entrywiseAbs = 1 ∧
      N = (μ / (perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ) := by
  have h := hM.mem_spectrum_and_norm_eq_perronRoot_iff hNM μ
  simpa [hμ] using h

/-- **Berman–Plemmons spectral rigidity (`Circle` eigenvalue form)**. -/
theorem IsIrreducible.mem_spectrum_and_norm_eq_perronRoot_iff_exists_circle {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) (μ : ℂ) :
    μ ∈ spectrum ℂ N ∧ ‖μ‖ = perronRoot M ↔
      ∃ (c : Circle) (U : Matrix ι ι ℂ), U.entrywiseAbs = 1 ∧
        μ = (c : ℂ) * (perronRoot M : ℂ) ∧ N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
  constructor
  · rintro ⟨hspec, hnorm⟩
    obtain ⟨c, d, hμ_eq, _, hU, hN⟩ :=
      hM.exists_circle_diagonal_eq_of_mem_spectrum_of_norm_eq hNM hspec hnorm
    exact ⟨c, diagonal (fun i ↦ (d i : ℂ)), hU, hμ_eq.symm, hN⟩
  · rintro ⟨c, U, hU, rfl, hN⟩
    have hconv := hM.mem_spectrum_of_eq_smul_conj_entrywiseAbs_eq_one hU hN
    exact ⟨hconv.1, hconv.2.1⟩

/-- **Wielandt's Theorem (spectral-radius equality iff)**: if `M` is irreducible and
`‖N i j‖ ≤ M i j` entrywise, then `(spectralRadius ℂ N).toReal = perronRoot M` if and only if
there exist `c : Circle` and a diagonal unitary `U : Matrix ι ι ℂ` with `U.entrywiseAbs = 1` such
that `N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)`. -/
theorem IsIrreducible.toReal_spectralRadius_eq_perronRoot_iff {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    (spectralRadius ℂ N).toReal = perronRoot M ↔
      ∃ (c : Circle) (U : Matrix ι ι ℂ), U.entrywiseAbs = 1 ∧
        N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
  constructor
  · intro heq
    have hspec_ne : (spectrum ℂ N).Nonempty := by
      have hdeg : 0 < N.charpoly.degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp
          (by rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_pos)
      obtain ⟨μ, hμ⟩ := Complex.exists_root hdeg
      exact ⟨μ, mem_spectrum_iff_isRoot_charpoly.mpr hμ⟩
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    obtain ⟨μ, hμ_spec, hμ_rad⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hspec_ne
    have hμ_norm : ‖μ‖ = perronRoot M := by
      have h1 : (‖μ‖₊ : ℝ≥0∞) = spectralRadius ℂ N := hμ_rad
      have hfin : spectralRadius ℂ N ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (spectralRadius_le_of_norm_le hNM)
      have h2 : ((‖μ‖₊ : ℝ≥0∞)).toReal = (spectralRadius ℂ N).toReal := congrArg ENNReal.toReal h1
      simpa [heq] using h2
    obtain ⟨c, d, _, _, hU, hN⟩ :=
      hM.exists_circle_diagonal_eq_of_mem_spectrum_of_norm_eq hNM hμ_spec hμ_norm
    exact ⟨c, diagonal (fun i ↦ (d i : ℂ)), hU, hN⟩
  · rintro ⟨c, U, hU, hN⟩
    exact (hM.mem_spectrum_of_eq_smul_conj_entrywiseAbs_eq_one hU hN).2.2

end Wielandt

/-! ### 3. Ellingham–Zha Lemma 2.1 (Row-sum eigenvalue bounds) -/

section EllinghamZha

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Column-sum bracketing for a nonzero nonnegative right eigenvector of any real square matrix. -/
theorem inf'_colSum_le_of_mulVec_eq_smul_of_nonneg {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i, A i j) ≤ μ := by
  have hsum_pos : 0 < ∑ j, x j := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun j _ ↦ hx j)
      ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hx j₀) hj₀.symm⟩
  set m := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i, A i j)
  have hm_le : m * ∑ j, x j ≤ μ * ∑ j, x j := by
    calc m * ∑ j, x j
        = ∑ j, m * x j := Finset.mul_sum _ _ _
      _ ≤ ∑ j, (∑ i, A i j) * x j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le (f := fun k ↦ ∑ i, A i k) (Finset.mem_univ j))
            (hx j)
      _ = ∑ j, ∑ i, A i j * x j := Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i, ∑ j, A i j * x j := Finset.sum_comm
      _ = ∑ i, (A *ᵥ x) i := rfl
      _ = ∑ i, μ * x i := Finset.sum_congr rfl fun i _ ↦ by
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAx i
      _ = μ * ∑ j, x j := (Finset.mul_sum _ _ _).symm
  exact le_of_mul_le_mul_right hm_le hsum_pos

/-- Upper column-sum bound for a nonzero nonnegative right eigenvector of any real square matrix.
-/
theorem le_sup'_colSum_of_mulVec_eq_smul_of_nonneg {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    μ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, A i j) := by
  have hsum_pos : 0 < ∑ j, x j := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun j _ ↦ hx j)
      ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hx j₀) hj₀.symm⟩
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, A i j)
  have hle_M : μ * ∑ j, x j ≤ M * ∑ j, x j := by
    calc μ * ∑ j, x j
        = ∑ i, μ * x i := Finset.mul_sum _ _ _
      _ = ∑ i, (A *ᵥ x) i := Finset.sum_congr rfl fun i _ ↦ by
          simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hAx i).symm
      _ = ∑ i, ∑ j, A i j * x j := rfl
      _ = ∑ j, ∑ i, A i j * x j := Finset.sum_comm
      _ = ∑ j, (∑ i, A i j) * x j := Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j, M * x j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun k ↦ ∑ i, A i k) (Finset.mem_univ j))
            (hx j)
      _ = M * ∑ j, x j := (Finset.mul_sum _ _ _).symm
  exact le_of_mul_le_mul_right hle_M hsum_pos

/-- **Ellingham–Zha lower row-sum bound**: if `A : Matrix ι ι ℝ` is symmetric and
`A *ᵥ x = μ • x` for a nonzero nonnegative vector `x`, then the minimum row sum of `A` is at most
`μ`. -/
theorem IsSymm.inf'_rowSum_le_of_mulVec_eq_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) ≤ μ := by
  have hcol : (fun j ↦ ∑ i, A i j) = fun j ↦ ∑ i, A j i := funext fun j ↦
    Finset.sum_congr rfl fun i _ ↦ hA.apply j i
  simpa [hcol] using inf'_colSum_le_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx

/-- **Ellingham–Zha upper row-sum bound**: if `A : Matrix ι ι ℝ` is symmetric and
`A *ᵥ x = μ • x` for a nonzero nonnegative vector `x`, then `μ` is at most the maximum row sum of
`A`. -/
theorem IsSymm.le_sup'_rowSum_of_mulVec_eq_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    μ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) := by
  have hcol : (fun j ↦ ∑ i, A i j) = fun j ↦ ∑ i, A j i := funext fun j ↦
    Finset.sum_congr rfl fun i _ ↦ hA.apply j i
  simpa [hcol] using le_sup'_colSum_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx

/-- **Ellingham–Zha two-sided row-sum bound**: any eigenvalue `μ` of a real symmetric matrix
admitting a nonzero nonnegative eigenvector lies between the minimum and maximum row sums of `A`. -/
theorem IsSymm.mem_Icc_rowSum_of_mulVec_eq_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) ≤ μ ∧
      μ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) :=
  ⟨hA.inf'_rowSum_le_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx,
    hA.le_sup'_rowSum_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx⟩

end EllinghamZha

/-! ### 4. Complex Hermitian and PSD spectral radius and column-norm bounds -/

section HermitianAndPSD

section UnitaryInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary conjugation via `Unitary.conjStarAlgAut` preserves `spectrum`. -/
theorem spectrum_conjStarAlgAut {K : Type*} [CommRing K] [StarRing K]
    (U : Matrix.unitaryGroup ι K) (A : Matrix ι ι K) :
    spectrum K (Unitary.conjStarAlgAut K (Matrix ι ι K) U A) = spectrum K A :=
  Unitary.spectrum_star_right_conjugate

/-- Unitary conjugation `U * A * Uᴴ` preserves `spectrum`. -/
theorem spectrum_conj_unitary {K : Type*} [CommRing K] [StarRing K]
    {U A : Matrix ι ι K} (hU : U ∈ Matrix.unitaryGroup ι K) :
    spectrum K (U * A * Uᴴ) = spectrum K A := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
    Unitary.spectrum_star_right_conjugate (R := K) (a := A) (U := ⟨U, hU⟩)

/-- Unitary conjugation via `Unitary.conjStarAlgAut` preserves `spectralRadius`. -/
theorem spectralRadius_conjStarAlgAut {K : Type*} [NormedField K] [StarRing K]
    (U : Matrix.unitaryGroup ι K) (A : Matrix ι ι K) :
    spectralRadius K (Unitary.conjStarAlgAut K (Matrix ι ι K) U A) = spectralRadius K A := by
  simp only [spectralRadius_eq_of_unital, spectrum_conjStarAlgAut]

/-- Unitary conjugation `U * A * Uᴴ` preserves `spectralRadius`. -/
theorem spectralRadius_conj_unitary {K : Type*} [NormedField K] [StarRing K]
    {U A : Matrix ι ι K} (hU : U ∈ Matrix.unitaryGroup ι K) :
    spectralRadius K (U * A * Uᴴ) = spectralRadius K A := by
  simp only [spectralRadius_eq_of_unital, spectrum_conj_unitary hU]

/-- Unitary conjugation via `Unitary.conjStarAlgAut` preserves `charpoly`. -/
theorem charpoly_conjStarAlgAut {K : Type*} [CommRing K] [StarRing K]
    (U : Matrix.unitaryGroup ι K) (A : Matrix ι ι K) :
    (Unitary.conjStarAlgAut K (Matrix ι ι K) U A).charpoly = A.charpoly := by
  rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Unitary conjugation `U * A * Uᴴ` preserves `charpoly`. -/
theorem charpoly_conj_unitary {K : Type*} [CommRing K] [StarRing K]
    {U A : Matrix ι ι K} (hU : U ∈ Matrix.unitaryGroup ι K) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
    charpoly_conjStarAlgAut ⟨U, hU⟩ A

end UnitaryInvariance

section HermitianSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex spectrum of a complex Hermitian matrix `H` is the image of `Finset.univ` (as
`Set.univ`) under `fun i ↦ (hH.eigenvalues i : ℂ)`. -/
theorem IsHermitian.spectrum_eq_image_univ {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    spectrum ℂ H = (fun i ↦ (hH.eigenvalues i : ℂ)) '' Set.univ := by
  ext x
  simp [hH.spectrum_eq_image_range]

/-- Every eigenvalue of a complex Hermitian matrix has absolute value at most
`(spectralRadius ℂ H).toReal`. -/
theorem IsHermitian.abs_eigenvalues_le_toReal_spectralRadius {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ (spectralRadius ℂ H).toReal := by
  have hmem : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ H := by
    rw [hH.spectrum_eq_image_univ]
    exact ⟨i, Set.mem_univ i, rfl⟩
  have hle : (‖(hH.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ H := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (hH.eigenvalues i : ℂ) hmem le_rfl
  have hfin : spectralRadius ℂ H ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (spectralRadius_le_of_norm_le (L := H.entrywiseAbs) fun _ _ ↦ le_rfl)
  have htoReal := ENNReal.toReal_mono hfin hle
  simpa [Complex.norm_real, Real.norm_eq_abs] using htoReal

/-- For a complex Hermitian matrix `H` on a nonempty index type, `spectralRadius ℂ H` equals
`ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hH.eigenvalues i|))`. -/
theorem IsHermitian.spectralRadius_eq_ofReal_sup'_abs_eigenvalues [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    spectralRadius ℂ H =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hH.eigenvalues i|)) := by
  rw [spectralRadius_eq_of_unital, hH.spectrum_eq_image_univ]
  refine le_antisymm (iSup₂_le ?_) ?_
  · rintro _ ⟨i, -, rfl⟩
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal
      (Finset.le_sup' (f := fun j ↦ |hH.eigenvalues j|) (Finset.mem_univ i))
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |hH.eigenvalues i|)
    refine le_iSup₂_of_le (hH.eigenvalues i₀ : ℂ) ⟨i₀, Set.mem_univ i₀, rfl⟩ ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, hi₀]

/-- For a complex Hermitian matrix `H` on a nonempty index type, `(spectralRadius ℂ H).toReal`
equals the maximum of `|hH.eigenvalues i|`. -/
theorem IsHermitian.toReal_spectralRadius_eq_sup'_abs_eigenvalues [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (spectralRadius ℂ H).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hH.eigenvalues i|) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hH.eigenvalues i|) :=
    (abs_nonneg _).trans (Finset.le_sup' (f := fun i ↦ |hH.eigenvalues i|) (Finset.mem_univ i₀))
  rw [hH.spectralRadius_eq_ofReal_sup'_abs_eigenvalues, ENNReal.toReal_ofReal hnn]

end HermitianSpectral

section PSDSpectral

section Decidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every eigenvalue of a complex positive semidefinite matrix is at most
`(spectralRadius ℂ H).toReal`. -/
theorem PosSemidef.eigenvalues_le_toReal_spectralRadius {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    (i : ι) : hH.isHermitian.eigenvalues i ≤ (spectralRadius ℂ H).toReal :=
  (le_abs_self _).trans (hH.isHermitian.abs_eigenvalues_le_toReal_spectralRadius i)

/-- For a complex positive semidefinite matrix `H` on a nonempty index type,
`(spectralRadius ℂ H).toReal` equals the maximum eigenvalue of `H`. -/
theorem PosSemidef.toReal_spectralRadius_eq_sup'_eigenvalues [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) :
    (spectralRadius ℂ H).toReal =
      Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues := by
  rw [hH.isHermitian.toReal_spectralRadius_eq_sup'_abs_eigenvalues]
  congr 1
  ext i
  exact abs_of_nonneg (hH.eigenvalues_nonneg i)

/-- The spectral radius of a complex positive semidefinite matrix on a nonempty index type belongs
to its spectrum. -/
theorem PosSemidef.toReal_spectralRadius_mem_spectrum [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) : ((spectralRadius ℂ H).toReal : ℂ) ∈ spectrum ℂ H := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.isHermitian.eigenvalues
  rw [hH.toReal_spectralRadius_eq_sup'_eigenvalues, hi₀, hH.isHermitian.spectrum_eq_image_univ]
  exact ⟨i₀, Set.mem_univ i₀, rfl⟩

private lemma re_conjStarAlgAut_diagonal_apply (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ)
    (j : ι) :
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal fun k ↦ (d k : ℂ))) j j).re =
      ∑ k : ι, d k * ‖(U : Matrix ι ι ℂ) j k‖ ^ 2 := by
  have hmul (k : ι) : (U : Matrix ι ι ℂ) j k * (star (U : Matrix ι ι ℂ)) k j =
      ((‖(U : Matrix ι ι ℂ) j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_eq_conjTranspose, conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_left_comm, hmul k]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end Decidable

variable {ι : Type*} [Fintype ι]

/-- **PSD column-norm bound**: for any complex positive semidefinite matrix `H : Matrix ι ι ℂ`
and any column `j : ι`, `∑ i, ‖H i j‖ ^ 2 ≤ (spectralRadius ℂ H).toReal * (H j j).re`. -/
theorem PosSemidef.sum_sq_norm_le_spectralRadius_mul_re_diag {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    (j : ι) : ∑ i : ι, ‖H i j‖ ^ 2 ≤ (spectralRadius ℂ H).toReal * (H j j).re := by
  classical
  let U : Matrix.unitaryGroup ι ℂ := hH.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hH.isHermitian.eigenvalues
  have hspec : H = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal fun k ↦ (d k : ℂ)) :=
    hH.isHermitian.spectral_theorem
  have hdiag_re : (H j j).re = ∑ k : ι, d k * ‖(U : Matrix ι ι ℂ) j k‖ ^ 2 := by
    conv_lhs => rw [hspec]
    exact re_conjStarAlgAut_diagonal_apply U d j
  have hsq_spec :
      H * H = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal fun k ↦ ((d k ^ 2 : ℝ) : ℂ)) := by
    have heq : (diagonal fun k ↦ (d k : ℂ)) * (diagonal fun k ↦ (d k : ℂ)) =
        diagonal fun k ↦ ((d k ^ 2 : ℝ) : ℂ) := by
      rw [diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b <;> simp [hab, sq]
    calc H * H
        = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
            ((diagonal fun k ↦ (d k : ℂ)) * (diagonal fun k ↦ (d k : ℂ))) := by
          conv_lhs => rw [hspec]
          rw [← map_mul]
      _ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal fun k ↦ ((d k ^ 2 : ℝ) : ℂ)) := by
          rw [heq]
  have hcol_sq : ∑ i : ι, ‖H i j‖ ^ 2 = ((H * H) j j).re := by
    have hHH : (H * H) j j = ∑ i : ι, star (H i j) * H i j := by
      calc (H * H) j j = (Hᴴ * H) j j := by nth_rw 1 [← hH.isHermitian.eq]
        _ = ∑ i : ι, Hᴴ j i * H i j := Matrix.mul_apply
        _ = ∑ i : ι, star (H i j) * H i j := by simp [conjTranspose_apply]
    have hterm : ∀ i : ι, star (H i j) * H i j = ((‖H i j‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp_rw [hHH, hterm, Complex.re_sum, Complex.ofReal_re]
  have hsq_re : ((H * H) j j).re = ∑ k : ι, d k ^ 2 * ‖(U : Matrix ι ι ℂ) j k‖ ^ 2 := by
    rw [hsq_spec]
    exact re_conjStarAlgAut_diagonal_apply U (fun k ↦ d k ^ 2) j
  rw [hcol_sq, hsq_re, hdiag_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_nn : 0 ≤ d k := hH.eigenvalues_nonneg k
  have hk_le : d k ≤ (spectralRadius ℂ H).toReal := hH.eigenvalues_le_toReal_spectralRadius k
  have hsq_le : d k ^ 2 ≤ (spectralRadius ℂ H).toReal * d k := by
    calc d k ^ 2 = d k * d k := sq (d k)
      _ ≤ (spectralRadius ℂ H).toReal * d k := mul_le_mul_of_nonneg_right hk_le hk_nn
  calc d k ^ 2 * ‖(U : Matrix ι ι ℂ) j k‖ ^ 2
      ≤ ((spectralRadius ℂ H).toReal * d k) * ‖(U : Matrix ι ι ℂ) j k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    _ = (spectralRadius ℂ H).toReal * (d k * ‖(U : Matrix ι ι ℂ) j k‖ ^ 2) := mul_assoc _ _ _

/-- **PSD row-norm bound**: for any complex positive semidefinite matrix `H : Matrix ι ι ℂ`
and any row `i : ι`, `∑ j, ‖H i j‖ ^ 2 ≤ (spectralRadius ℂ H).toReal * (H i i).re`. -/
theorem PosSemidef.sum_sq_norm_row_le_spectralRadius_mul_re_diag {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) (i : ι) :
    ∑ j : ι, ‖H i j‖ ^ 2 ≤ (spectralRadius ℂ H).toReal * (H i i).re := by
  have hsym : ∀ j : ι, ‖H i j‖ = ‖H j i‖ := fun j ↦ by
    have hij := congr_fun₂ hH.isHermitian.eq i j
    rw [← hij, conjTranspose_apply, norm_star]
  simpa [hsym] using hH.sum_sq_norm_le_spectralRadius_mul_re_diag i

end PSDSpectral

end HermitianAndPSD

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete `Fin 2` Wielandt equality witness**: with `M = ![![1, 1], ![1, 1]]`,
`U = diagonal ![1, Complex.I]`, and `c = Complex.I`, the complex matrix
`N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) = ![![I, 1], ![-1, I]]` satisfies `‖N i j‖ ≤ M i j`,
`2 * I ∈ spectrum ℂ N`, `‖2 * I‖ = perronRoot M = 2`, and `(spectralRadius ℂ N).toReal = 2`. -/
theorem wielandt_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let d : Fin 2 → Circle := ![1, ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩]
    let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (d i : ℂ)
    let c : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    let N : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)
    M.IsIrreducible ∧ perronRoot M = 2 ∧ (∀ i j, ‖N i j‖ ≤ M i j) ∧
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U.entrywiseAbs = 1 ∧
      (2 * Complex.I) ∈ spectrum ℂ N ∧ ‖2 * Complex.I‖ = perronRoot M ∧
      (spectralRadius ℂ N).toReal = perronRoot M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  let d : Fin 2 → Circle := ![1, ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩]
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (d i : ℂ)
  let c : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let N : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)
  have hM_pos : ∀ i j, 0 < M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_irr : M.IsIrreducible := by
    let _ : Quiver (Fin 2) := M.toQuiver
    refine ⟨fun i j ↦ (hM_pos i j).le, fun i j ↦ ?_⟩
    exact ⟨@Quiver.Hom.toPath (Fin 2) M.toQuiver i j (PLift.up (hM_pos i j)), by
      rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
  have hMv : M *ᵥ (fun _ ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext i; fin_cases i <;> simp [M, mulVec, dotProduct] <;> norm_num
  have hperron : perronRoot M = 2 :=
    perronRoot_eq_of_isIrreducible_mulVec hM_irr (by norm_num) (fun _ ↦ zero_lt_one) hMv
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := diagonal_circle_mem_unitaryGroup d
  have hU_abs : U.entrywiseAbs = 1 := entrywiseAbs_diagonal_circle d
  have hNM : ∀ i j, ‖N i j‖ ≤ M i j := fun i j ↦ by
    have h := congr_fun₂
      (entrywiseAbs_smul_conj_eq_of_entrywiseAbs_eq_one c hU_abs hM_irr.nonneg) i j
    simpa [N, entrywiseAbs_apply] using h.le
  have hconv := hM_irr.mem_spectrum_of_eq_smul_conj_entrywiseAbs_eq_one (N := N) hU_abs rfl
  have hμ_eq : (c : ℂ) * (perronRoot M : ℂ) = 2 * Complex.I := by
    rw [hperron]; change Complex.I * (2 : ℂ) = 2 * Complex.I; ring
  rw [hμ_eq] at hconv
  exact ⟨hM_irr, hperron, hNM, hU_mem, hU_abs, hconv.1, hconv.2.1, hconv.2.2⟩

/-- **Sharpness of irreducibility in Wielandt's theorem**: for the reducible identity matrix
`M = 1` and `N = diagonal ![1, -1]`, we have `‖N i j‖ ≤ M i j`, `(1 : ℂ) ∈ spectrum ℂ N`,
`‖(1 : ℂ)‖ = perronRoot M = 1`, and `(spectralRadius ℂ N).toReal = 1`, yet `N` is not of the form
`(c : ℂ) • (U * M.map Complex.ofReal * Uᴴ)` for any `c : Circle` and unitary matrix `U`. -/
theorem wielandt_reducible_fin_two_sharpness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let N : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    M.IsEntrywiseNonneg ∧ ¬ M.IsIrreducible ∧ (∀ i j, ‖N i j‖ ≤ M i j) ∧
      perronRoot M = 1 ∧ (1 : ℂ) ∈ spectrum ℂ N ∧ ‖(1 : ℂ)‖ = perronRoot M ∧
      (spectralRadius ℂ N).toReal = perronRoot M ∧
      ¬ ∃ (c : Circle) (U : Matrix (Fin 2) (Fin 2) ℂ),
        U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦ by
    by_cases hij : i = j <;> simp [M, hij]
  have hM_not_irr : ¬ M.IsIrreducible := fun hIrr ↦ by
    obtain ⟨m, _, hm⟩ := (isIrreducible_iff_exists_pow_pos hM_nn).mp hIrr (0 : Fin 2) (1 : Fin 2)
    have hpow : (M ^ m) 0 1 = 0 := by simp [M]
    linarith
  have hNM : ∀ i j, ‖N i j‖ ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [N, M]
  have hM_map : M.map Complex.ofReal = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [M, Matrix.one_apply, hij]
  have hM_perron : perronRoot M = 1 := by
    rw [perronRoot_def, hM_map, spectralRadius_one, ENNReal.toReal_one]
  have hN_spec : (1 : ℂ) ∈ spectrum ℂ N := by
    rw [spectrum_diagonal]
    exact ⟨0, rfl⟩
  have hN_rad : (spectralRadius ℂ N).toReal = perronRoot M := by
    have hle := toReal_spectralRadius_le_perronRoot_of_norm_le hNM
    have hge : perronRoot M ≤ (spectralRadius ℂ N).toReal := by
      have h1 : (‖(1 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ N := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le (1 : ℂ) hN_spec le_rfl
      have hfin : spectralRadius ℂ N ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (spectralRadius_le_of_norm_le hNM)
      have h2 := ENNReal.toReal_mono hfin h1
      simpa [hM_perron] using h2
    exact le_antisymm hle hge
  have hnot : ¬ ∃ (c : Circle) (U : Matrix (Fin 2) (Fin 2) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
    rintro ⟨c, U, hU, hEq⟩
    have hUUH : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    rw [hM_map, Matrix.mul_one, hUUH] at hEq
    have h00 := congr_fun₂ hEq 0 0
    have h11 := congr_fun₂ hEq 1 1
    simp only [N, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
    have hneg : (1 : ℂ) = -1 := h00.trans h11.symm
    norm_num at hneg
  exact ⟨hM_nn, hM_not_irr, hNM, hM_perron, hN_spec, by rw [norm_one, hM_perron], hN_rad, hnot⟩

/-- **Concrete `Fin 2` Ellingham–Zha witness**: the symmetric indefinite matrix
`A = ![![-1, 2], ![2, 2]]` has row sums `1` and `4`, and nonnegative eigenvector `![1, 2]` with
eigenvalue `3`, strictly satisfying `1 < 3 < 4`. -/
theorem ellinghamZha_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, 2]]
    let x : Fin 2 → ℝ := ![1, 2]
    A.IsSymm ∧ (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ A *ᵥ x = (3 : ℝ) • x ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) = 4 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) ≤ (3 : ℝ) ∧
      (3 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, 2]]
  let x : Fin 2 → ℝ := ![1, 2]
  have hsym : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  have hAx : A *ᵥ x = (3 : ℝ) • x := by
    ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct] <;> norm_num
  have hrow0 : ∑ j, A 0 j = 1 := by simp [A, Fin.sum_univ_two]; norm_num
  have hrow1 : ∑ j, A 1 j = 4 := by simp [A, Fin.sum_univ_two]; norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) = 1 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · exact hrow0 ▸ Finset.inf'_le (f := fun i ↦ ∑ j, A i j) (Finset.mem_univ (0 : Fin 2))
    · fin_cases i <;> dsimp <;> linarith [hrow0, hrow1]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> dsimp <;> linarith [hrow0, hrow1]
    · exact hrow1 ▸ Finset.le_sup' (f := fun i ↦ ∑ j, A i j) (Finset.mem_univ (1 : Fin 2))
  exact ⟨hsym, hx, hx_ne, hAx, hinf, hsup,
    hsym.inf'_rowSum_le_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx,
    hsym.le_sup'_rowSum_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx⟩

/-- **Sharpness of symmetry in the Ellingham–Zha row-sum bound**: the upper-triangular matrix
`A = ![![1, 1], ![0, 2]]` has both row sums equal to `2` and nonnegative eigenvector `![1, 0]` for
eigenvalue `1 < 2`. -/
theorem ellinghamZha_nonsymmetric_fin_two_sharpness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
    let x : Fin 2 → ℝ := ![1, 0]
    ¬ A.IsSymm ∧ (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ A *ᵥ x = (1 : ℝ) • x ∧
      (∀ i, ∑ j, A i j = 2) ∧
      (1 : ℝ) < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
  let x : Fin 2 → ℝ := ![1, 0]
  have hnotSym : ¬ A.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    simp [A] at h01
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  have hAx : A *ᵥ x = (1 : ℝ) • x := by
    ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct]
  have hrows : ∀ i, ∑ j, A i j = 2 := fun i ↦ by
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) = 2 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ (hrows i).ge)
    exact (hrows 0) ▸ Finset.inf'_le (f := fun i ↦ ∑ j, A i j) (Finset.mem_univ (0 : Fin 2))
  exact ⟨hnotSym, hx, hx_ne, hAx, hrows, by linarith⟩

/-- **Concrete singular complex `Fin 2` PSD witness**: the rank-1 matrix
`H = ![![1, 2 * Complex.I], ![-2 * Complex.I, 4]] = Bᴴ * B`
(where `B = ![![1, 2 * Complex.I], ![0, 0]]`) is complex positive semidefinite, singular
(`H.det = 0`, `¬ IsUnit H`), nonzero, has `(spectralRadius ℂ H).toReal = 5`, and attains equality in
`Matrix.PosSemidef.sum_sq_norm_le_spectralRadius_mul_re_diag`. -/
theorem posSemidef_singular_fin_two_witness :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2 * Complex.I], ![-2 * Complex.I, 4]]
    H.PosSemidef ∧ H.det = 0 ∧ H ≠ 0 ∧ ¬ IsUnit H ∧
      (spectralRadius ℂ H).toReal = 5 ∧
      ∀ j : Fin 2, ∑ i : Fin 2, ‖H i j‖ ^ 2 ≤ (spectralRadius ℂ H).toReal * (H j j).re := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2 * Complex.I], ![0, 0]]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2 * Complex.I], ![-2 * Complex.I, 4]]
  have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    apply Complex.ext <;> simp
  have h4 : -(2 * Complex.I * (2 * Complex.I)) = (4 : ℂ) := by
    ring_nf
    norm_num [Complex.I_sq]
  have hHB : H = Bᴴ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, B, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hc2, h4]
  have hPSD : H.PosSemidef := by
    rw [hHB]
    exact posSemidef_conjTranspose_mul_self B
  have hdet : H.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [H]
    ring_nf
    simp [Complex.I_sq]
  have hne : H ≠ 0 := fun h ↦ by simpa [H] using congr_fun₂ h 0 0
  have hnotUnit : ¬ IsUnit H := fun hu ↦ by
    have hdet_u := (Matrix.isUnit_iff_isUnit_det H).mp hu
    rw [hdet] at hdet_u
    exact not_isUnit_zero hdet_u
  have hchar : H.charpoly = Polynomial.X * (Polynomial.X - 5) := by
    rw [Matrix.charpoly_fin_two]
    have htr : H.trace = 5 := by
      simp [H, Matrix.trace, Fin.sum_univ_two]
      norm_num
    rw [htr, hdet]
    simp only [map_zero, add_zero, map_ofNat]
    ring
  have hspec : spectrum ℂ H = {0, 5} := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
      mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hrad : (spectralRadius ℂ H).toReal = 5 := by
    have hsp : spectralRadius ℂ H = 5 := by
      rw [spectralRadius_eq_of_unital, hspec]
      refine le_antisymm (iSup₂_le ?_) ?_
      · rintro μ (rfl | rfl) <;> (rw [← ofReal_norm]; norm_num)
      · exact le_iSup₂_of_le (5 : ℂ) (Set.mem_insert_of_mem _ rfl) (by rw [← ofReal_norm]; norm_num)
    rw [hsp]
    norm_num
  exact ⟨hPSD, hdet, hne, hnotUnit, hrad, hPSD.sum_sq_norm_le_spectralRadius_mul_re_diag⟩

end Witnesses

end Matrix
