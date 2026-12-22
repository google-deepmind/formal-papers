module

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix Spectral Spread, Bendixson's Real-Part Enclosure, and Constantine's Nonnegative Bound

For finite complex and real square matrices, this module develops the Euclidean spectral spread
`Matrix.spectralSpread` and `Matrix.realSpectralSpread` (the metric diameter of the complex
spectrum), Mirsky's extremal-eigenvalue spread formulas and entrywise Lipschitz continuity on the
symmetric cone, Bendixson's real-part enclosure via `Matrix.symmPart`, Constantine's sharp lower
bound `-(card n) / 2 * c` for the smallest eigenvalue and spectral real parts of bounded
nonnegative matrices, Minc's entrywise Perron root monotonicity and the symmetric Rayleigh
entry-sum bound, and `Fin 2` attainment and non-symmetric spread witnesses.

## Main declarations

- **Complex and real spectral spread**: `Matrix.spectralSpread`, `Matrix.spectralSpread_def`,
  `Matrix.norm_sub_le_spectralSpread`, `Matrix.spectralSpread_le_iff`,
  `Matrix.exists_mem_spectrum_norm_sub_eq_spectralSpread`, `Matrix.spectralSpread_smul`,
  `Matrix.spectralSpread_add_smul_one`, `Matrix.spectralSpread_conjTranspose`,
  `Matrix.spectralSpread_reindex`, `Matrix.spectralSpread_submatrix_equiv`,
  `Matrix.spectralSpread_conj_unitary`, `Matrix.realSpectralSpread`,
  `Matrix.realSpectralSpread_def`, `Matrix.realSpectralSpread_smul`,
  `Matrix.realSpectralSpread_add_smul_one`, `Matrix.realSpectralSpread_transpose`,
  `Matrix.realSpectralSpread_reindex`, `Matrix.realSpectralSpread_submatrix_equiv`,
  `Matrix.realSpectralSpread_permMatrix_conj`.
- **Hermitian and symmetric spread & continuity**:
  `Matrix.IsHermitian.spectralSpread_eq_sub_eigenvalues₀`,
  `Matrix.IsSymm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue`,
  `Matrix.IsSymm.abs_realSpectralSpread_sub_le_of_entry_le`,
  `Matrix.lipschitzOnWith_realSpectralSpread_isSymm`,
  `Matrix.continuousOn_realSpectralSpread_isSymm`.
- **Bendixson's enclosure and Constantine's nonnegative lower bound**:
  `Matrix.symmPart` (re-exported from `PaperLib.Analysis.Matrix.DetHyperbolaProjection` with
  `Matrix.symmPart_zero`, `Matrix.symmPart_transpose`, `Matrix.symmPart_add`,
  `Matrix.symmPart_smul`, `Matrix.dotProduct_symmPart_mulVec`),
  `Matrix.re_mem_Icc_minEigenvalue_maxEigenvalue_symmPart`,
  `Matrix.abs_re_sub_re_le_realSpectralSpread_symmPart`,
  `Matrix.IsSymm.neg_card_div_two_mul_le_minEigenvalue`,
  `Matrix.neg_card_div_two_mul_le_re_of_mem_spectrum`,
  `Matrix.neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one`.
- **Minc's Perron root monotonicity and Rayleigh entry-sum bound**:
  `Matrix.perronRoot_mono_of_nonneg`, `Matrix.IsSymm.sum_entries_le_card_mul_maxEigenvalue`,
  `Matrix.IsSymm.perronRoot_eq_maxEigenvalue_of_nonneg`,
  `Matrix.sum_entries_le_card_mul_perronRoot_of_isSymm_nonneg`.
- **Two-dimensional sharpness and non-symmetric witnesses**:
  `Matrix.isSymm_offDiagOne_fin_two`, `Matrix.offDiagOne_fin_two_mem_Icc`,
  `Matrix.minEigenvalue_offDiagOne_fin_two`, `Matrix.maxEigenvalue_offDiagOne_fin_two`,
  `Matrix.perronRoot_offDiagOne_fin_two`, `Matrix.realSpectralSpread_offDiagOne_fin_two`,
  `Matrix.sum_entries_offDiagOne_fin_two`, `Matrix.symmPart_skewOne_fin_two`,
  `Matrix.realSpectralSpread_symmPart_skewOne_fin_two`, `Matrix.spectrum_skewOne_fin_two`,
  `Matrix.realSpectralSpread_skewOne_fin_two`.

## References

* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial Set
open scoped ENNReal Matrix NNReal Pointwise

namespace Matrix

/-! ### 1. Complex and Real Matrix Spectral Spread -/

section ComplexSpectralSpread

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The **spectral spread** `Metric.diam (spectrum ℂ M)` of a complex square matrix `M`, measuring
the Euclidean diameter of its spectrum in `ℂ` (`0` when `n` is empty or `M` has a single
eigenvalue). -/
def spectralSpread (M : Matrix n n ℂ) : ℝ := Metric.diam (spectrum ℂ M)

/-- Definitional expansion of `Matrix.spectralSpread`. -/
theorem spectralSpread_def (M : Matrix n n ℂ) : M.spectralSpread = Metric.diam (spectrum ℂ M) := by
  rfl

/-- The spectral spread of any complex matrix is nonnegative. -/
theorem spectralSpread_nonneg (M : Matrix n n ℂ) : 0 ≤ M.spectralSpread := Metric.diam_nonneg

/-- On an empty index type, the spectral spread of any complex matrix is `0`. -/
@[simp]
theorem spectralSpread_of_isEmpty [IsEmpty n] (M : Matrix n n ℂ) : M.spectralSpread = 0 := by
  rw [spectralSpread_def, spectrum.of_subsingleton, Metric.diam_empty]

/-- For any scalar matrix `scalar n c`, the spectral spread vanishes. -/
theorem spectralSpread_scalar (c : ℂ) : (scalar n c).spectralSpread = 0 := by
  rcases isEmpty_or_nonempty n with hE | hN
  · exact spectralSpread_of_isEmpty _
  · have hspec : spectrum ℂ (scalar n c) = {c} := spectrum.scalar_eq c
    rw [spectralSpread_def, hspec, Metric.diam_singleton]

/-- Constant diagonal matrices have spectral spread `0`. -/
@[simp]
theorem spectralSpread_diagonal_const (c : ℂ) : (diagonal fun _ : n ↦ c).spectralSpread = 0 :=
  spectralSpread_scalar c

/-- On an at-most-one-element index type, the spectral spread of any complex matrix is `0`. -/
@[simp]
theorem spectralSpread_of_subsingleton [Subsingleton n] (M : Matrix n n ℂ) :
    M.spectralSpread = 0 := by
  rcases isEmpty_or_nonempty n with hE | hN
  · exact spectralSpread_of_isEmpty M
  · obtain ⟨i₀⟩ := hN
    have hM : M = scalar n (M i₀ i₀) := by
      ext i j; rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]; simp
    rw [hM, spectralSpread_scalar]

/-- The zero matrix has spectral spread `0`. -/
@[simp]
theorem spectralSpread_zero : (0 : Matrix n n ℂ).spectralSpread = 0 := by
  rw [← map_zero (scalar n), spectralSpread_scalar]

/-- The identity matrix has spectral spread `0`. -/
@[simp]
theorem spectralSpread_one : (1 : Matrix n n ℂ).spectralSpread = 0 := by
  rw [← map_one (scalar n), spectralSpread_scalar]

private lemma spectrum_complex_nonempty [Nonempty n] (M : Matrix n n ℂ) :
    (spectrum ℂ M).Nonempty := by
  have hdeg : 0 < M.charpoly.degree := by
    rw [Polynomial.degree_eq_natDegree (charpoly_monic M).ne_zero, charpoly_natDegree_eq_dim]
    exact Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  exact ⟨z, mem_spectrum_iff_isRoot_charpoly.mpr hz⟩

/-- Pairwise eigenvalue distance bound: any two elements of `spectrum ℂ M` lie at distance at most
`M.spectralSpread`. -/
theorem norm_sub_le_spectralSpread {M : Matrix n n ℂ} {lam lam' : ℂ}
    (h : lam ∈ spectrum ℂ M) (h' : lam' ∈ spectrum ℂ M) :
    ‖lam - lam'‖ ≤ M.spectralSpread := by
  rw [← dist_eq_norm, spectralSpread_def]
  exact Metric.dist_le_diam_of_mem M.finite_spectrum.isBounded h h'

/-- Threshold characterization of `Matrix.spectralSpread` for `0 ≤ c`:
`M.spectralSpread ≤ c ↔ ∀ lam ∈ spectrum ℂ M, ∀ lam' ∈ spectrum ℂ M, ‖lam - lam'‖ ≤ c`. -/
theorem spectralSpread_le_iff {M : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) :
    M.spectralSpread ≤ c ↔
      ∀ lam ∈ spectrum ℂ M, ∀ lam' ∈ spectrum ℂ M, ‖lam - lam'‖ ≤ c := by
  refine ⟨fun hle lam h lam' h' ↦ (norm_sub_le_spectralSpread h h').trans hle, fun h ↦ ?_⟩
  rw [spectralSpread_def]
  exact Metric.diam_le_of_forall_dist_le hc fun lam hlam lam' hlam' ↦ by
    rw [dist_eq_norm]
    exact h lam hlam lam' hlam'

/-- On a nonempty finite index type, the spectral spread of `M : Matrix n n ℂ` is attained by a
pair of eigenvalues in `spectrum ℂ M`. -/
theorem exists_mem_spectrum_norm_sub_eq_spectralSpread [Nonempty n] (M : Matrix n n ℂ) :
    ∃ lam ∈ spectrum ℂ M, ∃ lam' ∈ spectrum ℂ M, ‖lam - lam'‖ = M.spectralSpread := by
  have hne : (spectrum ℂ M).Nonempty := spectrum_complex_nonempty M
  have hK : IsCompact (spectrum ℂ M ×ˢ spectrum ℂ M) :=
    M.finite_spectrum.isCompact.prod M.finite_spectrum.isCompact
  have hcont : Continuous fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨lam, lam'⟩, hmem, hmax⟩ := hK.exists_isMaxOn (hne.prod hne) hcont.continuousOn
  refine ⟨lam, hmem.1, lam', hmem.2, le_antisymm (norm_sub_le_spectralSpread hmem.1 hmem.2) ?_⟩
  rw [spectralSpread_le_iff (norm_nonneg _)]
  intro z hz z' hz'
  exact isMaxOn_iff.mp hmax (z, z') ⟨hz, hz'⟩

private lemma spectralSpread_smul_le (c : ℂ) (M : Matrix n n ℂ) :
    (c • M).spectralSpread ≤ ‖c‖ * M.spectralSpread := by
  rcases isEmpty_or_nonempty n with _ | hN
  · let _ := ‹IsEmpty n›
    simp
  · rw [spectralSpread_le_iff (mul_nonneg (norm_nonneg c) M.spectralSpread_nonneg)]
    intro w hw w' hw'
    rw [spectrum.smul_eq_smul c M (spectrum_complex_nonempty M)] at hw hw'
    rcases hw with ⟨z, hz, rfl⟩
    rcases hw' with ⟨z', hz', rfl⟩
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_spectralSpread hz hz') (norm_nonneg c)

/-- Complex scalar homogeneity of `Matrix.spectralSpread`:
`(c • M).spectralSpread = ‖c‖ * M.spectralSpread`. -/
theorem spectralSpread_smul (c : ℂ) (M : Matrix n n ℂ) :
    (c • M).spectralSpread = ‖c‖ * M.spectralSpread := by
  refine le_antisymm (spectralSpread_smul_le c M) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hinv := spectralSpread_smul_le c⁻¹ (c • M)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Translation invariance of `Matrix.spectralSpread` along scalar multiples of the identity:
`(M + c • 1).spectralSpread = M.spectralSpread`. -/
theorem spectralSpread_add_smul_one (c : ℂ) (M : Matrix n n ℂ) :
    (M + c • 1).spectralSpread = M.spectralSpread := by
  have hspec : spectrum ℂ (M + c • 1) = (c + ·) '' spectrum ℂ M := by
    rw [← Algebra.algebraMap_eq_smul_one, add_comm M, ← spectrum.singleton_add_eq,
      Set.singleton_add]
  rw [spectralSpread_def, spectralSpread_def, hspec, (isometry_add_left c).diam_image]

/-- Conjugate-transpose invariance of `Matrix.spectralSpread`:
`Mᴴ.spectralSpread = M.spectralSpread`. -/
@[simp]
theorem spectralSpread_conjTranspose (M : Matrix n n ℂ) :
    Mᴴ.spectralSpread = M.spectralSpread := by
  have hspec : spectrum ℂ Mᴴ = Complex.conjLIE '' spectrum ℂ M := by
    rw [← star_eq_conjTranspose, spectrum.map_star]
    ext z
    simp only [Set.mem_star, Set.mem_image, Complex.conjLIE_apply, RCLike.star_def]
    exact ⟨fun h ↦ ⟨starRingEnd ℂ z, h, RingHomCompTriple.comp_apply.trans (by simp)⟩,
      fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw⟩
  rw [spectralSpread_def, spectralSpread_def, hspec, Complex.conjLIE.isometry.diam_image]

/-- Reindexing rows and columns by a bijection preserves `Matrix.spectralSpread`. -/
theorem spectralSpread_reindex (e : m ≃ n) (M : Matrix m m ℂ) :
    (reindex e e M).spectralSpread = M.spectralSpread := by
  have hspec : spectrum ℂ (reindex e e M) = spectrum ℂ M :=
    AlgEquiv.spectrum_eq (reindexAlgEquiv ℂ ℂ e) M
  rw [spectralSpread_def, spectralSpread_def, hspec]

/-- Principal reindexing `M.submatrix e e` along a bijection `e : m ≃ n` preserves
`Matrix.spectralSpread`. -/
theorem spectralSpread_submatrix_equiv (e : m ≃ n) (M : Matrix n n ℂ) :
    (M.submatrix e e).spectralSpread = M.spectralSpread :=
  spectralSpread_reindex e.symm M

/-- Unitary conjugation preserves `Matrix.spectralSpread`:
`(star U * M * U).spectralSpread = M.spectralSpread` for `U ∈ unitaryGroup n ℂ`. -/
theorem spectralSpread_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (M : Matrix n n ℂ) :
    (star U * M * U).spectralSpread = M.spectralSpread := by
  let u : (Matrix n n ℂ)ˣ := Unitary.toUnits ⟨U, hU⟩
  have hu : star U * M * U = (↑u⁻¹ : Matrix n n ℂ) * M * (u : Matrix n n ℂ) := rfl
  rw [spectralSpread_def, spectralSpread_def, hu, spectrum.units_conjugate']

end ComplexSpectralSpread

section RealSpectralSpread

private lemma map_ofReal_zero {n : Type*} : (0 : Matrix n n ℝ).map Complex.ofReal = 0 := by
  ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_smul {n : Type*} (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_add_smul_one {n : Type*} [DecidableEq n] (c : ℝ) (A : Matrix n n ℝ) :
    (A + c • 1).map Complex.ofReal = A.map Complex.ofReal + (c : ℂ) • 1 := by
  ext i j; by_cases h : i = j <;> simp [h]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The **real-matrix spectral spread** `(A.map Complex.ofReal).spectralSpread` of a real square
matrix `A`, defined as the Euclidean diameter in `ℂ` of the complex spectrum of `A`. -/
def realSpectralSpread (A : Matrix n n ℝ) : ℝ :=
  (A.map Complex.ofReal).spectralSpread

/-- Definitional expansion of `Matrix.realSpectralSpread`. -/
theorem realSpectralSpread_def (A : Matrix n n ℝ) :
    A.realSpectralSpread = (A.map Complex.ofReal).spectralSpread := by
  rfl

/-- The spectral spread of any real square matrix is nonnegative. -/
theorem realSpectralSpread_nonneg (A : Matrix n n ℝ) : 0 ≤ A.realSpectralSpread :=
  (A.map Complex.ofReal).spectralSpread_nonneg

/-- On an empty index type, `Matrix.realSpectralSpread` vanishes. -/
@[simp]
theorem realSpectralSpread_of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) :
    A.realSpectralSpread = 0 :=
  spectralSpread_of_isEmpty _

/-- On an at-most-one-element index type, `Matrix.realSpectralSpread` vanishes. -/
@[simp]
theorem realSpectralSpread_of_subsingleton [Subsingleton n] (A : Matrix n n ℝ) :
    A.realSpectralSpread = 0 :=
  spectralSpread_of_subsingleton _

/-- The zero real matrix has spectral spread `0`. -/
@[simp]
theorem realSpectralSpread_zero : (0 : Matrix n n ℝ).realSpectralSpread = 0 := by
  rw [realSpectralSpread_def, map_ofReal_zero, spectralSpread_zero]

/-- The real identity matrix has spectral spread `0`. -/
@[simp]
theorem realSpectralSpread_one : (1 : Matrix n n ℝ).realSpectralSpread = 0 := by
  rw [realSpectralSpread_def, map_ofReal_one, spectralSpread_one]

/-- Pairwise complex eigenvalue distance bound for `Matrix.realSpectralSpread`. -/
theorem norm_sub_le_realSpectralSpread {A : Matrix n n ℝ} {lam lam' : ℂ}
    (h : lam ∈ spectrum ℂ (A.map Complex.ofReal))
    (h' : lam' ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖lam - lam'‖ ≤ A.realSpectralSpread :=
  norm_sub_le_spectralSpread h h'

/-- Threshold characterization of `Matrix.realSpectralSpread` for `0 ≤ c`. -/
theorem realSpectralSpread_le_iff {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    A.realSpectralSpread ≤ c ↔
      ∀ lam ∈ spectrum ℂ (A.map Complex.ofReal),
        ∀ lam' ∈ spectrum ℂ (A.map Complex.ofReal), ‖lam - lam'‖ ≤ c :=
  spectralSpread_le_iff hc

/-- On a nonempty finite index type, `A.realSpectralSpread` is attained by a pair of complex
eigenvalues of `A`. -/
theorem exists_mem_spectrum_norm_sub_eq_realSpectralSpread [Nonempty n] (A : Matrix n n ℝ) :
    ∃ lam ∈ spectrum ℂ (A.map Complex.ofReal),
      ∃ lam' ∈ spectrum ℂ (A.map Complex.ofReal), ‖lam - lam'‖ = A.realSpectralSpread :=
  exists_mem_spectrum_norm_sub_eq_spectralSpread (A.map Complex.ofReal)

/-- Real scalar homogeneity of `Matrix.realSpectralSpread`:
`(c • A).realSpectralSpread = |c| * A.realSpectralSpread`. -/
theorem realSpectralSpread_smul (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).realSpectralSpread = |c| * A.realSpectralSpread := by
  rw [realSpectralSpread_def, map_ofReal_smul, spectralSpread_smul, Complex.norm_real,
    Real.norm_eq_abs, ← realSpectralSpread_def]

/-- Translation invariance of `Matrix.realSpectralSpread` along real scalar multiples of `1`:
`(A + c • 1).realSpectralSpread = A.realSpectralSpread`. -/
theorem realSpectralSpread_add_smul_one (c : ℝ) (A : Matrix n n ℝ) :
    (A + c • 1).realSpectralSpread = A.realSpectralSpread := by
  rw [realSpectralSpread_def, map_ofReal_add_smul_one, spectralSpread_add_smul_one,
    ← realSpectralSpread_def]

/-- Transpose invariance of `Matrix.realSpectralSpread`:
`Aᵀ.realSpectralSpread = A.realSpectralSpread`. -/
@[simp]
theorem realSpectralSpread_transpose (A : Matrix n n ℝ) :
    Aᵀ.realSpectralSpread = A.realSpectralSpread := by
  have htr : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [realSpectralSpread_def, htr, spectralSpread_def, Matrix.spectrum_transpose,
    ← spectralSpread_def, ← realSpectralSpread_def]

/-- Bijection reindexing preserves `Matrix.realSpectralSpread`. -/
theorem realSpectralSpread_reindex (e : m ≃ n) (A : Matrix m m ℝ) :
    (reindex e e A).realSpectralSpread = A.realSpectralSpread := by
  have hre : (reindex e e A).map Complex.ofReal = reindex e e (A.map Complex.ofReal) := by
    ext i j; rfl
  rw [realSpectralSpread_def, hre, spectralSpread_reindex, ← realSpectralSpread_def]

/-- Principal bijection submatrix reindexing preserves `Matrix.realSpectralSpread`. -/
theorem realSpectralSpread_submatrix_equiv (e : m ≃ n) (A : Matrix n n ℝ) :
    (A.submatrix e e).realSpectralSpread = A.realSpectralSpread :=
  realSpectralSpread_reindex e.symm A

/-- Orthogonal permutation-matrix conjugation preserves `Matrix.realSpectralSpread`:
`(σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).realSpectralSpread = A.realSpectralSpread`. -/
theorem realSpectralSpread_permMatrix_conj (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).realSpectralSpread = A.realSpectralSpread := by
  have hconj : σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      · intro k _ hk
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro k _ hk
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hconj, realSpectralSpread_submatrix_equiv]

end RealSpectralSpread

/-! ### 2. Hermitian and Symmetric Spectral Spread and Entrywise Continuity -/

section HermitianAndSymmetricSpread

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma range_eigenvalues_eq_range_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    Set.range hM.eigenvalues = Set.range hM.eigenvalues₀ := by
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm i, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k, by simp [Matrix.IsHermitian.eigenvalues]⟩

private lemma csSup_range_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] [Nonempty n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    sSup (Set.range hM.eigenvalues₀) = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let _ : Nonempty (Fin (Fintype.card n)) := ⟨⟨0, Fintype.card_pos⟩⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_csSup (Set.finite_range _).bddAbove ⟨⟨0, Fintype.card_pos⟩, rfl⟩)
  rintro _ ⟨k, rfl⟩
  exact hM.eigenvalues₀_antitone (Fin.zero_le k)

private lemma csInf_range_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] [Nonempty n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    sInf (Set.range hM.eigenvalues₀) =
      hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let last : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let _ : Nonempty (Fin (Fintype.card n)) := ⟨last⟩
  refine le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨last, rfl⟩)
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨k, rfl⟩
  exact hM.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- **Mirsky's Hermitian spectral spread formula**: for a Hermitian complex matrix `M` on a
nonempty finite index type `n`, `M.spectralSpread` equals the difference between its largest and
smallest sorted real eigenvalues. -/
theorem IsHermitian.spectralSpread_eq_sub_eigenvalues₀ [Nonempty n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) :
    M.spectralSpread =
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [spectralSpread_def, hM.spectrum_eq_image_range, range_eigenvalues_eq_range_eigenvalues₀]
  have hiso : Metric.diam ((RCLike.ofReal : ℝ → ℂ) '' Set.range hM.eigenvalues₀) =
      Metric.diam (Set.range hM.eigenvalues₀) :=
    Complex.ofRealLI.isometry.diam_image _
  rw [hiso, Real.diam_eq (Set.finite_range _).isBounded, csSup_range_eigenvalues₀ hM,
    csInf_range_eigenvalues₀ hM]

private lemma spectrum_map_ofReal_eq_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    spectrum ℂ (A.map Complex.ofReal) =
      Complex.ofReal '' Set.range (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hcp : (A.map Complex.ofReal).charpoly =
      ∏ i : n, (X - C ((hH.eigenvalues i : ℝ) : ℂ)) := by
    have hmap : A.map Complex.ofReal = A.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, hH.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [← range_eigenvalues_eq_range_eigenvalues₀ hH]
  ext z
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hcp, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_image,
    Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨hH.eigenvalues i, ⟨i, rfl⟩, hi.symm⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma maxEigenvalue_eq_eigenvalues₀ [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.maxEigenvalue = (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hmem : hA.maxEigenvalue ∈ spectrum ℝ A :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, heig⟩
    rw [hH.spectrum_real_eq_range_eigenvalues, range_eigenvalues_eq_range_eigenvalues₀ hH] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact hk ▸ hH.eigenvalues₀_antitone (Fin.zero_le k)
  · have hv0 : (⇑(hH.eigenvectorBasis i₀) : n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
    have hmem := (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hv0 (hH.mulVec_eigenvectorBasis i₀)).2
    simpa [i₀, Matrix.IsHermitian.eigenvalues] using hmem

private lemma minEigenvalue_eq_eigenvalues₀ [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.minEigenvalue =
      (isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let last : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let il : n := Fintype.equivOfCardEq (Fintype.card_fin _) last
  refine le_antisymm ?_ ?_
  · have hv0 : (⇑(hH.eigenvectorBasis il) : n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero il)
    have hmem := (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hv0 (hH.mulVec_eigenvectorBasis il)).1
    simpa [il, Matrix.IsHermitian.eigenvalues] using hmem
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hmem : hA.minEigenvalue ∈ spectrum ℝ A :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, heig⟩
    rw [hH.spectrum_real_eq_range_eigenvalues, range_eigenvalues_eq_range_eigenvalues₀ hH] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact hk ▸ hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- **Real symmetric spectral spread formula**: for any real symmetric matrix `A : Matrix n n ℝ`
(including `IsEmpty n`), `A.realSpectralSpread = hA.maxEigenvalue - hA.minEigenvalue`. -/
theorem IsSymm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    A.realSpectralSpread = hA.maxEigenvalue - hA.minEigenvalue := by
  rcases isEmpty_or_nonempty n with hE | hN
  · have : IsEmpty n := hE
    rw [realSpectralSpread_of_isEmpty, IsSymm.maxEigenvalue_def, IsSymm.minEigenvalue_def,
      Set.range_eq_empty_iff.mpr hE, Real.sSup_empty, Real.sInf_empty, sub_zero]
  · let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    have hiso : Metric.diam (Complex.ofReal '' Set.range hH.eigenvalues₀) =
        Metric.diam (Set.range hH.eigenvalues₀) :=
      Complex.ofRealLI.isometry.diam_image _
    rw [realSpectralSpread_def, spectralSpread_def, spectrum_map_ofReal_eq_of_isSymm hA, hiso,
      Real.diam_eq (Set.finite_range _).isBounded, csSup_range_eigenvalues₀ hH,
      csInf_range_eigenvalues₀ hH, maxEigenvalue_eq_eigenvalues₀ hA,
      minEigenvalue_eq_eigenvalues₀ hA]

/-- **Entrywise perturbation stability of symmetric spectral spread**: if `A` and `B` are real
symmetric matrices on `n` with `|A i j - B i j| ≤ ε` for all `i, j`, then their spectral spreads
differ by at most `2 * card n * ε`. -/
theorem IsSymm.abs_realSpectralSpread_sub_le_of_entry_le {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {ε : ℝ}
    (hentry : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.realSpectralSpread - B.realSpectralSpread| ≤ 2 * (Fintype.card n : ℝ) * ε := by
  rcases isEmpty_or_nonempty n with hE | hN
  · simp
  · let hHA : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    let hHB : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
    have h0 := hHA.abs_eigenvalues₀_sub_le_of_entry_le hHB
      (fun i j ↦ by simpa only [Real.norm_eq_abs] using hentry i j) ⟨0, Fintype.card_pos⟩
    have hlast := hHA.abs_eigenvalues₀_sub_le_of_entry_le hHB
      (fun i j ↦ by simpa only [Real.norm_eq_abs] using hentry i j)
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
      hB.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
      maxEigenvalue_eq_eigenvalues₀ hA, maxEigenvalue_eq_eigenvalues₀ hB,
      minEigenvalue_eq_eigenvalues₀ hA, minEigenvalue_eq_eigenvalues₀ hB]
    let last : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have htri : |(hHA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hHA.eigenvalues₀ last) -
        (hHB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hHB.eigenvalues₀ last)| ≤
        |hHA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hHB.eigenvalues₀ ⟨0, Fintype.card_pos⟩| +
        |hHA.eigenvalues₀ last - hHB.eigenvalues₀ last| := by
      have heq : (hHA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hHA.eigenvalues₀ last) -
          (hHB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hHB.eigenvalues₀ last) =
          (hHA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hHB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) -
          (hHA.eigenvalues₀ last - hHB.eigenvalues₀ last) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith

open scoped Matrix.Norms.Elementwise in
/-- Equipped with the entrywise supremum norm `Matrix.Norms.Elementwise`,
`Matrix.realSpectralSpread` is `(2 * Fintype.card n)`-Lipschitz on
`{A : Matrix n n ℝ | A.IsSymm}`. -/
theorem lipschitzOnWith_realSpectralSpread_isSymm :
    LipschitzOnWith (2 * Fintype.card n : ℝ≥0) (realSpectralSpread (n := n))
      {A : Matrix n n ℝ | A.IsSymm} := by
  refine LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hentry : ∀ i j, |A i j - B i j| ≤ ‖A - B‖ := fun i j ↦ by
    simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
      Matrix.norm_apply_le_norm (A - B) (i := i) (j := j)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] using
    hA.abs_realSpectralSpread_sub_le_of_entry_le hB hentry

/-- Continuity of `Matrix.realSpectralSpread` on `{A : Matrix n n ℝ | A.IsSymm}` under the
product (equivalently, entrywise supremum) topology on `Matrix n n ℝ`. -/
theorem continuousOn_realSpectralSpread_isSymm :
    ContinuousOn (realSpectralSpread (n := n)) {A : Matrix n n ℝ | A.IsSymm} := by
  let _ : SeminormedAddCommGroup (Matrix n n ℝ) := Matrix.seminormedAddCommGroup
  exact (lipschitzOnWith_realSpectralSpread_isSymm (n := n)).continuousOn

end HermitianAndSymmetricSpread

/-! ### 3. Symmetric Part, Bendixson's Real-Part Enclosure, and Constantine's Lower Bound -/

section BendixsonAndConstantine

/-- The symmetric part of the zero real matrix is `0`. -/
theorem symmPart_zero {n : Type*} : symmPart (0 : Matrix n n ℝ) = 0 := by
  ext i j; simp [symmPart_apply]

/-- Transposing a real matrix leaves its symmetric part invariant. -/
@[simp]
theorem symmPart_transpose {n : Type*} (A : Matrix n n ℝ) : symmPart Aᵀ = symmPart A := by
  ext i j; simp [symmPart_apply, add_comm]

/-- Linearity of `Matrix.symmPart` under matrix addition. -/
theorem symmPart_add {n : Type*} (A B : Matrix n n ℝ) :
    symmPart (A + B) = symmPart A + symmPart B := by
  ext i j; simp only [symmPart_apply, Matrix.add_apply]; ring

/-- Linearity of `Matrix.symmPart` under real scalar multiplication. -/
theorem symmPart_smul {n : Type*} (c : ℝ) (A : Matrix n n ℝ) :
    symmPart (c • A) = c • symmPart A := by
  ext i j; simp only [symmPart_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Real quadratic-form identity for `Matrix.symmPart`:
`x ⬝ᵥ (symmPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x)` for every `x : n → ℝ`. -/
theorem dotProduct_symmPart_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) :
    dotProduct x (symmPart A *ᵥ x) = dotProduct x (A *ᵥ x) := by
  have htr : dotProduct x (Aᵀ *ᵥ x) = dotProduct x (A *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [symmPart_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
  ring

section FintypeDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Bendixson's real-part enclosure** (Bendixson, 1902): for every real square matrix
`A : Matrix n n ℝ` and every complex eigenvalue `lam ∈ spectrum ℂ (A.map Complex.ofReal)`,
`lam.re` lies between the smallest and largest eigenvalues of `symmPart A`. -/
theorem re_mem_Icc_minEigenvalue_maxEigenvalue_symmPart {A : Matrix n n ℝ} {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (A.map Complex.ofReal)) :
    lam.re ∈ Set.Icc (isSymm_symmPart A).minEigenvalue (isSymm_symmPart A).maxEigenvalue := by
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  let x : n → ℝ := fun i ↦ (z i).re
  let y : n → ℝ := fun i ↦ (z i).im
  have hpos : 0 < dotProduct x x + dotProduct y y := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    have hsq_pos : 0 < x i₀ * x i₀ + y i₀ * y i₀ := by
      have hne : x i₀ ≠ 0 ∨ y i₀ ≠ 0 := by
        by_contra hboth
        rw [not_or, not_ne_iff, not_ne_iff] at hboth
        exact hi₀ (Complex.ext hboth.1 hboth.2)
      rcases hne with hx0 | hy0
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx0) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hy0)
    have hle_x : x i₀ * x i₀ ≤ dotProduct x x :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i₀)
    have hle_y : y i₀ * y i₀ ≤ dotProduct y y :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i₀)
    linarith
  have hAx : ∀ i, (A *ᵥ x) i = lam.re * x i - lam.im * y i := fun i ↦ by
    have hi := congrArg Complex.re (congrFun hAz i)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul,
      x, y] using hi
  have hAy : ∀ i, (A *ᵥ y) i = lam.im * x i + lam.re * y i := fun i ↦ by
    have hi := congrArg Complex.im (congrFun hAz i)
    have hsim : (A *ᵥ y) i = lam.re * y i + lam.im * x i := by
      simpa only [mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul,
        x, y] using hi
    linarith
  have hsum : dotProduct x (A *ᵥ x) + dotProduct y (A *ᵥ y) =
      lam.re * (dotProduct x x + dotProduct y y) := by
    simp only [dotProduct, hAx, hAy, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlo_x := (isSymm_symmPart A).minEigenvalue_mul_dotProduct_le x
  have hlo_y := (isSymm_symmPart A).minEigenvalue_mul_dotProduct_le y
  have hhi_x := (isSymm_symmPart A).dotProduct_mulVec_le_maxEigenvalue_mul x
  have hhi_y := (isSymm_symmPart A).dotProduct_mulVec_le_maxEigenvalue_mul y
  rw [dotProduct_symmPart_mulVec] at hlo_x hlo_y hhi_x hhi_y
  refine ⟨le_of_mul_le_mul_right ?_ hpos, le_of_mul_le_mul_right ?_ hpos⟩
  · linarith
  · linarith

/-- **Real-part spread bound via `Matrix.symmPart`**: for any two complex eigenvalues `lam` and
`lam'` of `A : Matrix n n ℝ`, `|lam.re - lam'.re| ≤ (symmPart A).realSpectralSpread`. -/
theorem abs_re_sub_re_le_realSpectralSpread_symmPart {A : Matrix n n ℝ} {lam lam' : ℂ}
    (h : lam ∈ spectrum ℂ (A.map Complex.ofReal))
    (h' : lam' ∈ spectrum ℂ (A.map Complex.ofReal)) :
    |lam.re - lam'.re| ≤ (symmPart A).realSpectralSpread := by
  obtain ⟨hlo, hhi⟩ := re_mem_Icc_minEigenvalue_maxEigenvalue_symmPart h
  obtain ⟨hlo', hhi'⟩ := re_mem_Icc_minEigenvalue_maxEigenvalue_symmPart h'
  rw [(isSymm_symmPart A).realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue, abs_le]
  exact ⟨by linarith, by linarith⟩

end FintypeDecidable

/-- **Constantine's lower bound** (Constantine, 1985): if `B : Matrix n n ℝ` is symmetric and all
entries satisfy `0 ≤ B i j ≤ c` (`0 ≤ c`), then `-(card n) / 2 * c ≤ hB.minEigenvalue`. -/
theorem IsSymm.neg_card_div_two_mul_le_minEigenvalue {n : Type*} [Fintype n] {B : Matrix n n ℝ}
    (hB : B.IsSymm) {c : ℝ} (hc : 0 ≤ c) (hnn : ∀ i j, 0 ≤ B i j) (hle : ∀ i j, B i j ≤ c) :
    -(Fintype.card n : ℝ) / 2 * c ≤ hB.minEigenvalue := by
  rcases isEmpty_or_nonempty n with hE | hN
  · rw [Fintype.card_eq_zero, Nat.cast_zero, neg_zero, zero_div, zero_mul, IsSymm.minEigenvalue_def,
      Set.range_eq_empty, Real.sInf_empty]
  · obtain ⟨v, hv1, heig⟩ := hB.exists_unit_eigenvector_minEigenvalue
    have hvB : hB.minEigenvalue = dotProduct v (B *ᵥ v) := by
      have h := congrArg (dotProduct v) heig
      simpa only [dotProduct_smul, smul_eq_mul, hv1, mul_one] using h.symm
    let C : Matrix n n ℝ := Matrix.of fun i j ↦ B i j - c / 2
    have hC_sq : ∀ i j, (C i j) ^ 2 ≤ (c / 2) ^ 2 := fun i j ↦ by
      have h1 : -(c / 2) ≤ C i j := by
        change -(c / 2) ≤ B i j - c / 2
        linarith [hnn i j]
      have h2 : C i j ≤ c / 2 := by
        change B i j - c / 2 ≤ c / 2
        linarith [hle i j]
      exact sq_le_sq.mpr
        (by rw [abs_of_nonneg (div_nonneg hc zero_le_two), abs_le]; exact ⟨h1, h2⟩)
    have hsplit : dotProduct v (B *ᵥ v) =
        c / 2 * (∑ i, v i) ^ 2 + ∑ p : n × n, C p.1 p.2 * (v p.1 * v p.2) := by
      have hB_eq : ∀ i j, B i j = c / 2 + C i j := fun i j ↦ by
        change B i j = c / 2 + (B i j - c / 2)
        ring
      calc
        dotProduct v (B *ᵥ v)
            = ∑ i, ∑ j, v i * ((c / 2 + C i j) * v j) := by
                simp only [dotProduct, mulVec]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [← hB_eq i j]
        _ = (∑ i, ∑ j, c / 2 * (v i * v j)) + ∑ i, ∑ j, C i j * (v i * v j) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c / 2 * (∑ i, v i) ^ 2 + ∑ p : n × n, C p.1 p.2 * (v p.1 * v p.2) := by
                congr 1
                · simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
                · exact (Fintype.sum_prod_type fun p : n × n ↦ C p.1 p.2 * (v p.1 * v p.2)).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun p : n × n ↦ C p.1 p.2) (fun p : n × n ↦ v p.1 * v p.2)
    have hsumC : ∑ p : n × n, (C p.1 p.2) ^ 2 ≤ ((Fintype.card n : ℝ) / 2 * c) ^ 2 := by
      calc
        ∑ p : n × n, (C p.1 p.2) ^ 2
            ≤ ∑ _p : n × n, (c / 2) ^ 2 := Finset.sum_le_sum fun p _ ↦ hC_sq p.1 p.2
        _ = ((Fintype.card n : ℝ) ^ 2) * (c / 2) ^ 2 := by
            simp [Fintype.card_prod, sq]
        _ = ((Fintype.card n : ℝ) / 2 * c) ^ 2 := by ring
    have hsumV : ∑ p : n × n, (v p.1 * v p.2) ^ 2 = 1 := by
      have hv_sq : ∑ i : n, v i ^ 2 = 1 := by simpa only [dotProduct, sq] using hv1
      calc
        ∑ p : n × n, (v p.1 * v p.2) ^ 2
            = ∑ i : n, ∑ j : n, v i ^ 2 * v j ^ 2 := by
                rw [Fintype.sum_prod_type fun p : n × n ↦ (v p.1 * v p.2) ^ 2]
                exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ 2
        _ = (∑ i : n, v i ^ 2) * ∑ j : n, v j ^ 2 := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 1 := by rw [hv_sq, mul_one]
    have hsq_le : (∑ p : n × n, C p.1 p.2 * (v p.1 * v p.2)) ^ 2 ≤
        ((Fintype.card n : ℝ) / 2 * c) ^ 2 := by
      calc
        (∑ p : n × n, C p.1 p.2 * (v p.1 * v p.2)) ^ 2
            ≤ (∑ p : n × n, (C p.1 p.2) ^ 2) * ∑ p : n × n, (v p.1 * v p.2) ^ 2 := hcs
        _ ≤ ((Fintype.card n : ℝ) / 2 * c) ^ 2 * 1 := by
            rw [hsumV]
            exact mul_le_mul_of_nonneg_right hsumC zero_le_one
        _ = ((Fintype.card n : ℝ) / 2 * c) ^ 2 := mul_one _
    have hR_nn : 0 ≤ (Fintype.card n : ℝ) / 2 * c := by positivity
    have habs : |∑ p : n × n, C p.1 p.2 * (v p.1 * v p.2)| ≤ (Fintype.card n : ℝ) / 2 * c := by
      simpa only [abs_of_nonneg hR_nn] using sq_le_sq.mp hsq_le
    have hfirst_nn : 0 ≤ c / 2 * (∑ i, v i) ^ 2 :=
      mul_nonneg (div_nonneg hc zero_le_two) (sq_nonneg _)
    rw [hvB, hsplit]
    linarith [(abs_le.mp habs).1]

/-- **Bendixson–Constantine real-part lower bound**: for any real matrix `A : Matrix n n ℝ` (not
necessarily symmetric) whose entries satisfy `0 ≤ A i j ≤ c` (`0 ≤ c`), every complex eigenvalue
`lam ∈ spectrum ℂ (A.map Complex.ofReal)` satisfies `-(card n) / 2 * c ≤ lam.re`. -/
theorem neg_card_div_two_mul_le_re_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hnn : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ c)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ (A.map Complex.ofReal)) :
    -(Fintype.card n : ℝ) / 2 * c ≤ lam.re := by
  have hS_nn : ∀ i j, 0 ≤ symmPart A i j := fun i j ↦ by
    rw [symmPart_apply]
    linarith [hnn i j, hnn j i]
  have hS_le : ∀ i j, symmPart A i j ≤ c := fun i j ↦ by
    rw [symmPart_apply]
    linarith [hle i j, hle j i]
  exact ((isSymm_symmPart A).neg_card_div_two_mul_le_minEigenvalue hc hS_nn hS_le).trans
    (re_mem_Icc_minEigenvalue_maxEigenvalue_symmPart hlam).1

open scoped Matrix.Norms.Elementwise in
/-- **Unit entrywise-norm Bendixson–Constantine bound**: if `A : Matrix n n ℝ` is entrywise
nonnegative and has entrywise supremum norm `‖A‖ ≤ 1`, then every complex eigenvalue `lam` of `A`
satisfies `-(card n) / 2 ≤ lam.re`. -/
theorem neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (A.map Complex.ofReal)) :
    -(Fintype.card n : ℝ) / 2 ≤ lam.re := by
  have hle : ∀ i j, A i j ≤ 1 := fun i j ↦
    (le_abs_self (A i j)).trans <| by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_norm A (i := i) (j := j)).trans hnorm
  simpa only [mul_one] using
    neg_card_div_two_mul_le_re_of_mem_spectrum zero_le_one hnn hle hlam

end BendixsonAndConstantine

/-! ### 4. Minc's Perron Root Monotonicity and Symmetric Rayleigh Entry-Sum Bound -/

section PerronMonotonicityAndRayleigh

variable {n : Type*} [Fintype n]

/-- **Minc's entrywise monotonicity of the Perron root**: if `0 ≤ B i j ≤ A i j` for all `i, j : n`,
then `perronRoot B ≤ perronRoot A`. -/
theorem perronRoot_mono_of_nonneg {A B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hBA : ∀ i j, B i j ≤ A i j) :
    perronRoot B ≤ perronRoot A := by
  rcases isEmpty_or_nonempty n with hE | hN
  · classical
    simp [perronRoot_def]
  · have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ (hB i j).trans (hBA i j)
    obtain ⟨r, hr, hρB, v, hv, hv0, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hB
    have hrB : perronRoot B = r := by
      rw [perronRoot_def, hρB, ENNReal.toReal_ofReal hr]
    have hle_vec : r • v ≤ A *ᵥ v := fun i ↦ by
      have hBi : (B *ᵥ v) i = r * v i := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hBv i
      rw [Pi.smul_apply, smul_eq_mul, ← hBi, mulVec, mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBA i j) (hv j)
    have hρ_le := ofReal_le_spectralRadius_of_smul_le_mulVec hA hv hv0 hle_vec
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hρ_le
    rw [hrB]
    exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hρ_le

/-- All-ones Rayleigh upper bound for real symmetric matrices:
`∑ i, ∑ j, B i j ≤ card n * hB.maxEigenvalue`. -/
theorem IsSymm.sum_entries_le_card_mul_maxEigenvalue {B : Matrix n n ℝ} (hB : B.IsSymm) :
    ∑ i : n, ∑ j : n, B i j ≤ (Fintype.card n : ℝ) * hB.maxEigenvalue := by
  have hray := hB.dotProduct_mulVec_le_maxEigenvalue_mul (fun _ ↦ (1 : ℝ))
  have hL : dotProduct (fun _ : n ↦ (1 : ℝ)) (B *ᵥ fun _ ↦ 1) = ∑ i : n, ∑ j : n, B i j := by
    simp [dotProduct, mulVec]
  have hR : dotProduct (fun _ : n ↦ (1 : ℝ)) (fun _ ↦ 1) = (Fintype.card n : ℝ) := by
    simp [dotProduct]
  rw [hL, hR, mul_comm] at hray
  exact hray

/-- For an entrywise nonnegative real symmetric matrix `B` on a nonempty finite index type,
`perronRoot B = hB.maxEigenvalue`. -/
theorem IsSymm.perronRoot_eq_maxEigenvalue_of_nonneg [Nonempty n] {B : Matrix n n ℝ}
    (hB : B.IsSymm) (hnn : ∀ i j, 0 ≤ B i j) :
    perronRoot B = hB.maxEigenvalue := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr, hρ, v, _, hv0, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hnn
    have hr_eq : perronRoot B = r := by
      rw [perronRoot_def, hρ, ENNReal.toReal_ofReal hr]
    rw [hr_eq]
    exact (hB.eigenvalue_mem_Icc_of_mulVec_eq_smul hv0 hBv).2
  · obtain ⟨v, hv1, heig⟩ := hB.exists_unit_eigenvector_maxEigenvalue
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hmem : (hB.maxEigenvalue : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
      refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
      · intro h0
        exact hv0 (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
      · ext i
        have hi := congrFun heig i
        simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        exact_mod_cast hi
    have hle : (‖(hB.maxEigenvalue : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞))
        (hB.maxEigenvalue : ℂ) hmem
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot B, ENNReal.coe_nnreal_eq,
      coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg B)).mp hle)

/-- **Symmetric nonnegative Rayleigh entry-sum bound**: for any entrywise nonnegative real symmetric
matrix `B : Matrix n n ℝ`, `∑ i, ∑ j, B i j ≤ card n * perronRoot B`. -/
theorem sum_entries_le_card_mul_perronRoot_of_isSymm_nonneg {B : Matrix n n ℝ} (hB : B.IsSymm)
    (hnn : ∀ i j, 0 ≤ B i j) :
    ∑ i : n, ∑ j : n, B i j ≤ (Fintype.card n : ℝ) * perronRoot B := by
  rcases isEmpty_or_nonempty n with hE | hN
  · simp
  · rw [hB.perronRoot_eq_maxEigenvalue_of_nonneg hnn]
    exact hB.sum_entries_le_card_mul_maxEigenvalue

end PerronMonotonicityAndRayleigh

/-! ### 5. Two-Dimensional Attainment and Non-Symmetric Witnesses -/

section FinTwoWitnesses

/-- The `Fin 2` off-diagonal ones matrix `Matrix.of ![![0, 1], ![1, 0]]` is symmetric. -/
theorem isSymm_offDiagOne_fin_two : (Matrix.of ![![0, (1 : ℝ)], ![1, 0]]).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `Matrix.of ![![0, 1], ![1, 0]]` lies in `[0, 1]`. -/
theorem offDiagOne_fin_two_mem_Icc (i j : Fin 2) :
    Matrix.of ![![0, (1 : ℝ)], ![1, 0]] i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Attainment of Constantine's lower bound on `Fin 2`:
`(Matrix.of ![![0, 1], ![1, 0]]).minEigenvalue = -1 = -(card (Fin 2)) / 2 * 1`. -/
theorem minEigenvalue_offDiagOne_fin_two :
    isSymm_offDiagOne_fin_two.minEigenvalue = -1 := by
  refine le_antisymm ?_ ?_
  · have hv : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    have heig : Matrix.of ![![0, (1 : ℝ)], ![1, 0]] *ᵥ ![(1 : ℝ), -1] =
        (-1 : ℝ) • ![(1 : ℝ), -1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    exact (isSymm_offDiagOne_fin_two.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · simpa using isSymm_offDiagOne_fin_two.neg_card_div_two_mul_le_minEigenvalue zero_le_one
      (fun i j ↦ (offDiagOne_fin_two_mem_Icc i j).1)
      (fun i j ↦ (offDiagOne_fin_two_mem_Icc i j).2)

/-- Largest eigenvalue of `Matrix.of ![![0, 1], ![1, 0]]` equals `1`. -/
theorem maxEigenvalue_offDiagOne_fin_two :
    isSymm_offDiagOne_fin_two.maxEigenvalue = 1 := by
  refine le_antisymm ?_ ?_
  · refine isSymm_offDiagOne_fin_two.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (c 0 - c 1)]
  · have hv : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    have heig : Matrix.of ![![0, (1 : ℝ)], ![1, 0]] *ᵥ ![(1 : ℝ), 1] =
        (1 : ℝ) • ![(1 : ℝ), 1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    exact (isSymm_offDiagOne_fin_two.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2

/-- The Perron root of `Matrix.of ![![0, 1], ![1, 0]]` equals `1`. -/
theorem perronRoot_offDiagOne_fin_two :
    perronRoot (Matrix.of ![![0, (1 : ℝ)], ![1, 0]]) = 1 := by
  rw [isSymm_offDiagOne_fin_two.perronRoot_eq_maxEigenvalue_of_nonneg
    (fun i j ↦ (offDiagOne_fin_two_mem_Icc i j).1), maxEigenvalue_offDiagOne_fin_two]

/-- The spectral spread of `Matrix.of ![![0, 1], ![1, 0]]` equals `2`. -/
theorem realSpectralSpread_offDiagOne_fin_two :
    (Matrix.of ![![0, (1 : ℝ)], ![1, 0]]).realSpectralSpread = 2 := by
  rw [isSymm_offDiagOne_fin_two.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
    maxEigenvalue_offDiagOne_fin_two, minEigenvalue_offDiagOne_fin_two]
  norm_num

/-- Attainment of the symmetric nonnegative Rayleigh entry-sum bound on
`Matrix.of ![![0, 1], ![1, 0]]`: `∑ i, ∑ j, B i j = 2 = card (Fin 2) * perronRoot B`. -/
theorem sum_entries_offDiagOne_fin_two :
    (∑ i : Fin 2, ∑ j : Fin 2, Matrix.of ![![0, (1 : ℝ)], ![1, 0]] i j) =
      (Fintype.card (Fin 2) : ℝ) * perronRoot (Matrix.of ![![0, (1 : ℝ)], ![1, 0]]) := by
  rw [perronRoot_offDiagOne_fin_two, Fin.sum_univ_two]; simp [Fin.sum_univ_two]; norm_num

/-- The skew-symmetric `Fin 2` matrix `Matrix.of ![![0, 1], ![-1, 0]]` has symmetric part `0`. -/
theorem symmPart_skewOne_fin_two :
    symmPart (Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmPart_apply]

/-- The symmetric part of `Matrix.of ![![0, 1], ![-1, 0]]` has spectral spread `0`. -/
theorem realSpectralSpread_symmPart_skewOne_fin_two :
    (symmPart (Matrix.of ![![0, (1 : ℝ)], ![-1, 0]])).realSpectralSpread = 0 := by
  rw [symmPart_skewOne_fin_two, realSpectralSpread_zero]

/-- Complex spectrum of the real skew-symmetric matrix `Matrix.of ![![0, 1], ![-1, 0]]`:
`spectrum ℂ (J.map Complex.ofReal) = {Complex.I, -Complex.I}`. -/
theorem spectrum_skewOne_fin_two :
    spectrum ℂ ((Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]).map Complex.ofReal) =
      {Complex.I, -Complex.I} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, eval_charpoly, det_fin_two] at hz
    have hsq : z * z + 1 = 0 := by simpa [scalar_apply] using hz
    have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
      calc (z - Complex.I) * (z + Complex.I) = z * z - Complex.I * Complex.I := by ring
        _ = z * z + 1 := by rw [Complex.I_mul_I]; ring
        _ = 0 := hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, Complex.I],
        fun h0 ↦ by have h := congrFun h0 0; norm_num at h, ?_⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, -Complex.I],
        fun h0 ↦ by have h := congrFun h0 0; norm_num at h, ?_⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Although `symmPart (Matrix.of ![![0, 1], ![-1, 0]]) = 0` has spread `0` and Bendixson's bounds
pin every eigenvalue real part to `0`, the complex spectral spread of
`Matrix.of ![![0, 1], ![-1, 0]]` equals `2`. -/
theorem realSpectralSpread_skewOne_fin_two :
    (Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]).realSpectralSpread = 2 := by
  rw [realSpectralSpread_def, spectralSpread_def, spectrum_skewOne_fin_two, Metric.diam_pair,
    dist_eq_norm, show Complex.I - -Complex.I = (2 : ℂ) * Complex.I by ring, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one]

end FinTwoWitnesses

end Matrix
