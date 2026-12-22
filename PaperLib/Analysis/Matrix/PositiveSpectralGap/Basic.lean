module

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.PseudoinverseNorm
public import PaperLib.Analysis.Matrix.SpectralPartition.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Positive Spectral Gaps, Rayleigh Coercivity, and Moore–Penrose Operator Norms

For finite matrices over `[RCLike 𝕜]` (`𝕜 ∈ {ℝ, ℂ}`), this module develops:

1. **Positive spectral gap (`Matrix.lambdaMinPos`) and effective positive condition number
   (`Matrix.posCondNum`)**: smallest strictly positive real eigenvalue via `sInf`, evaluations
   at `0`, `1`, and empty index types, eigenvector attainment on `(ker A)ᗮ`, equality
   `A.lambdaMinPos = A.minPosSingularValue` for PSD `A`, Rayleigh coercivity on `(ker A)ᗮ`
   (together with range-projected and real `dotProduct` forms), and positive scaling / unitary
   congruence invariance.
2. **Moore–Penrose minimum-norm coercivity and Hermitian/PSD pseudoinverse specializations**:
   minimum-norm solution coercivity (`norm_le_inv_smallestNonzeroSingularValue_of_apply_eq`,
   `norm_le_of_toEuclideanLin_eq_of_mem_orthogonal_ker`), real scalar homogeneity
   `minPosSingularValue_real_smul`, and Hermitian/PSD specializations
   `‖A.hermitianPseudoInverse‖ = A.lambdaMinPos⁻¹` and
   `‖A‖ * ‖A.hermitianPseudoInverse‖ = A.posCondNum`.

## Formalization Notes

None.

## References

* Demyan Yarmoshik, Alexander Rogozin, Oleg. O. Khamisov, Pavel Dvurechensky, Alexander
  Gasnikov, *Decentralized convex optimization under affine constraints for power systems
  control*, arXiv:2203.16686 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module InnerProductSpace
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Positive Spectral Gap and Effective Condition Number -/

namespace Matrix

/-- Real eigenvalue membership characterization via nonzero eigenvectors: `μ ∈ spectrum ℝ M` if
and only if there exists `x ≠ 0` with `M *ᵥ x = (μ : 𝕜) • x`. -/
theorem mem_spectrum_real_iff_exists_mulVec {𝕜 q : Type*} [RCLike 𝕜] [Fintype q]
    [DecidableEq q] (M : Matrix q q 𝕜) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ x : q → 𝕜, x ≠ 0 ∧ M *ᵥ x = (μ : 𝕜) • x := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), ← mulVec_injective_iff_isUnit]
  have hinj : Function.Injective (((μ : 𝕜) • (1 : Matrix q q 𝕜) - M).mulVec) ↔
      ∀ x : q → 𝕜, ((μ : 𝕜) • (1 : Matrix q q 𝕜) - M) *ᵥ x = 0 → x = 0 := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]
  rw [hinj]; push Not
  refine exists_congr fun x ↦ ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]; exact and_comm

section LambdaMinPosDefs

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **smallest strictly positive real eigenvalue** `λ_min⁺(A)` of a square matrix
`A : Matrix n n 𝕜`, defined as `sInf {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}` (guarded to `0` when
`A` has no strictly positive real eigenvalues, including `A = 0` and empty `n`). -/
noncomputable def lambdaMinPos (A : Matrix n n 𝕜) : ℝ := sInf {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}

/-- Definitional formula for `Matrix.lambdaMinPos`. -/
theorem lambdaMinPos_def (A : Matrix n n 𝕜) :
    A.lambdaMinPos = sInf {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} := rfl

/-- `Matrix.lambdaMinPos` is unconditionally nonnegative. -/
theorem lambdaMinPos_nonneg (A : Matrix n n 𝕜) : 0 ≤ A.lambdaMinPos :=
  Real.sInf_nonneg fun _ h ↦ h.2.le

/-- The positive spectral gap of the zero matrix is `0`. -/
@[simp, grind =]
theorem lambdaMinPos_zero : (0 : Matrix n n 𝕜).lambdaMinPos = 0 := by
  rw [lambdaMinPos_def]
  have hempty : {μ : ℝ | μ ∈ spectrum ℝ (0 : Matrix n n 𝕜) ∧ 0 < μ} = ∅ := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hμ
    rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
    · simp [spectrum.of_subsingleton] at hμ
    · have : Nontrivial (Matrix n n 𝕜) := ⟨0, 1, fun h ↦ by simpa using congr_fun₂ h i₀ i₀⟩
      rw [spectrum.zero_eq, Set.mem_singleton_iff] at hμ; linarith
  rw [hempty, Real.sInf_empty]

/-- On an empty index type, `Matrix.lambdaMinPos` vanishes. -/
@[simp, grind =]
theorem lambdaMinPos_of_isEmpty [IsEmpty n] (A : Matrix n n 𝕜) : A.lambdaMinPos = 0 := by
  rw [Subsingleton.elim A 0, lambdaMinPos_zero]

/-- On a nonempty finite index type, `(1 : Matrix n n 𝕜).lambdaMinPos = 1`. -/
@[simp, grind =]
theorem lambdaMinPos_one [Nonempty n] : (1 : Matrix n n 𝕜).lambdaMinPos = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have : Nontrivial (Matrix n n 𝕜) := ⟨0, 1, fun h ↦ by simpa using congr_fun₂ h i₀ i₀⟩
  have hset : {μ : ℝ | μ ∈ spectrum ℝ (1 : Matrix n n 𝕜) ∧ 0 < μ} = {1} := by
    ext μ; simp only [Set.mem_ofPred_eq, spectrum.one_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩
  rw [lambdaMinPos_def, hset, csInf_singleton]

/-- The **effective positive condition number** `A.posCondNum = ‖A‖ / A.lambdaMinPos` of a
square matrix `A : Matrix n n 𝕜` (evaluating to `0` when `A.lambdaMinPos = 0`). -/
noncomputable def posCondNum (A : Matrix n n 𝕜) : ℝ := ‖A‖ / A.lambdaMinPos

/-- Definitional formula for `Matrix.posCondNum`. -/
theorem posCondNum_def (A : Matrix n n 𝕜) : A.posCondNum = ‖A‖ / A.lambdaMinPos := rfl

/-- `Matrix.posCondNum` is unconditionally nonnegative. -/
theorem posCondNum_nonneg (A : Matrix n n 𝕜) : 0 ≤ A.posCondNum :=
  div_nonneg (norm_nonneg A) (lambdaMinPos_nonneg A)

/-- The effective positive condition number of the zero matrix is `0`. -/
@[simp, grind =]
theorem posCondNum_zero : (0 : Matrix n n 𝕜).posCondNum = 0 := by simp [posCondNum_def]

/-- On an empty index type, `Matrix.posCondNum` vanishes. -/
@[simp, grind =]
theorem posCondNum_of_isEmpty [IsEmpty n] (A : Matrix n n 𝕜) : A.posCondNum = 0 := by
  rw [Subsingleton.elim A 0, posCondNum_zero]

/-- On a nonempty finite index type, `(1 : Matrix n n 𝕜).posCondNum = 1`. -/
@[simp, grind =]
theorem posCondNum_one [Nonempty n] : (1 : Matrix n n 𝕜).posCondNum = 1 := by
  have hone : ‖(1 : Matrix n n 𝕜)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  rw [posCondNum_def, hone, lambdaMinPos_one, div_one]

end LambdaMinPosDefs

section LambdaMinPosHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma bddBelow_pos_spectrum (A : Matrix n n 𝕜) :
    BddBelow {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} := ⟨0, fun _ h ↦ h.2.le⟩

private lemma finite_pos_spectrum_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}.Finite := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range hA.eigenvalues).subset fun _ h ↦ h.1

/-- For a Hermitian matrix `A`, `A.lambdaMinPos` is the infimum of its strictly positive
eigenvalues. -/
theorem IsHermitian.lambdaMinPos_eq_sInf_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.lambdaMinPos = sInf {μ : ℝ | (∃ i : n, hA.eigenvalues i = μ) ∧ 0 < μ} := by
  rw [lambdaMinPos_def, hA.spectrum_real_eq_range_eigenvalues]; rfl

/-- When a Hermitian matrix `A` has at least one strictly positive eigenvalue, `A.lambdaMinPos`
is the least element of `{μ ∈ spectrum ℝ A | 0 < μ}`. -/
theorem IsHermitian.isLeast_lambdaMinPos_spectrum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hne : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}.Nonempty) :
    IsLeast {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} A.lambdaMinPos :=
  ⟨(finite_pos_spectrum_of_isHermitian hA).isClosed.csInf_mem hne (bddBelow_pos_spectrum A),
    fun _ hμ ↦ csInf_le (bddBelow_pos_spectrum A) hμ⟩

/-- A Hermitian matrix `A` has `0 < A.lambdaMinPos` if and only if it has a strictly positive
eigenvalue. -/
theorem IsHermitian.lambdaMinPos_pos_iff_exists_eigenvalue_pos {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : 0 < A.lambdaMinPos ↔ ∃ i : n, 0 < hA.eigenvalues i := by
  have hne_iff : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}.Nonempty ↔ ∃ i : n, 0 < hA.eigenvalues i := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact ⟨fun ⟨_, ⟨i, hi⟩, hpos⟩ ↦ ⟨i, hi ▸ hpos⟩,
      fun ⟨i, hi⟩ ↦ ⟨hA.eigenvalues i, ⟨i, rfl⟩, hi⟩⟩
  refine ⟨fun hpos ↦ hne_iff.mp ?_,
    fun hex ↦ (hA.isLeast_lambdaMinPos_spectrum (hne_iff.mpr hex)).1.2⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [lambdaMinPos_def, hempty, Real.sInf_empty] at hpos; exact lt_irrefl 0 hpos

/-- Every Hermitian matrix satisfies `A.lambdaMinPos ≤ ‖A‖`. -/
theorem IsHermitian.lambdaMinPos_le_opNorm {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.lambdaMinPos ≤ ‖A‖ := by
  by_cases hpos : ∃ i : n, 0 < hA.eigenvalues i
  · obtain ⟨⟨hi, -⟩, -⟩ := hA.isLeast_lambdaMinPos_spectrum <| by
      rw [hA.spectrum_real_eq_range_eigenvalues]
      obtain ⟨j, hj⟩ := hpos; exact ⟨hA.eigenvalues j, ⟨j, rfl⟩, hj⟩
    rw [hA.spectrum_real_eq_range_eigenvalues] at hi; obtain ⟨j, hj⟩ := hi
    rw [hA.l2_opNorm_eq_norm_eigenvalues, ← hj]
    exact (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues j)
  · have hzero : A.lambdaMinPos = 0 := by
      by_contra hne
      exact hpos (hA.lambdaMinPos_pos_iff_exists_eigenvalue_pos.mp
        (lt_of_le_of_ne (lambdaMinPos_nonneg A) (Ne.symm hne)))
    rw [hzero]; exact norm_nonneg A

/-- Whenever a Hermitian matrix `A` has `0 < A.lambdaMinPos`, there exists a unit eigenvector
`v ∈ (ker A.toEuclideanLin)ᗮ` with eigenvalue `A.lambdaMinPos`. -/
theorem IsHermitian.exists_unit_eigenvector_lambdaMinPos {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hpos : 0 < A.lambdaMinPos) :
    ∃ v : EuclideanSpace 𝕜 n, v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ ‖v‖ = 1 ∧
      A.toEuclideanLin v = (A.lambdaMinPos : 𝕜) • v ∧
      RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 = A.lambdaMinPos := by
  have hmem := (hA.isLeast_lambdaMinPos_spectrum <| by
    obtain ⟨j, hj⟩ := hA.lambdaMinPos_pos_iff_exists_eigenvalue_pos.mp hpos
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨hA.eigenvalues j, ⟨j, rfl⟩, hj⟩).1.1
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem; obtain ⟨i, hi⟩ := hmem
  let v := hA.eigenvectorBasis i
  have hv_eig : A.toEuclideanLin v = (A.lambdaMinPos : 𝕜) • v := by
    rw [← hi]; exact hA.toEuclideanLin_eigenvectorBasis i
  have hv_orth : v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have h0 : (A.lambdaMinPos : 𝕜) * ⟪w, v⟫_𝕜 = 0 := by
      calc (A.lambdaMinPos : 𝕜) * ⟪w, v⟫_𝕜 = ⟪w, (A.lambdaMinPos : 𝕜) • v⟫_𝕜 := by
              rw [inner_smul_right]
        _ = ⟪w, A.toEuclideanLin v⟫_𝕜 := by rw [hv_eig]
        _ = ⟪A.toEuclideanLin w, v⟫_𝕜 := ((isSymmetric_toEuclideanLin_iff.mpr hA) w v).symm
        _ = 0 := by rw [LinearMap.mem_ker.mp hw, inner_zero_left]
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hpos.ne')
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  exact ⟨v, hv_orth, hv_norm, hv_eig, by
    rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp⟩

private lemma spectrum_real_smul_pos {c : ℝ} (hc : 0 < c) (A : Matrix n n 𝕜) :
    spectrum ℝ (c • A) = (fun μ : ℝ ↦ c * μ) '' spectrum ℝ A := by
  ext μ; simp only [Set.mem_image, mem_spectrum_real_iff_exists_mulVec]
  constructor
  · rintro ⟨x, hx0, hmul⟩
    refine ⟨c⁻¹ * μ, ⟨x, hx0, ?_⟩, by field_simp [hc.ne']⟩
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, smul_mulVec] at hmul
    have h1 := congrArg ((c⁻¹ : 𝕜) • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul, smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul] at h1
    exact h1
  · rintro ⟨ν, ⟨x, hx0, hmul⟩, rfl⟩
    refine ⟨x, hx0, ?_⟩
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, smul_mulVec, hmul, smul_smul,
      ← RCLike.ofReal_mul]

/-- Positive real scalar homogeneity of `Matrix.lambdaMinPos` for all `0 ≤ c` and all
`A : Matrix n n 𝕜`. -/
theorem lambdaMinPos_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n 𝕜) :
    (c • A).lambdaMinPos = c * A.lambdaMinPos := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul, lambdaMinPos_zero, zero_mul]
  · have hset : {μ : ℝ | μ ∈ spectrum ℝ (c • A) ∧ 0 < μ} =
        (fun ν : ℝ ↦ c * ν) '' {ν : ℝ | ν ∈ spectrum ℝ A ∧ 0 < ν} := by
      ext μ; rw [spectrum_real_smul_pos hc_pos]; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨⟨ν, hν, heq⟩, hpos⟩ ↦ ⟨ν, ⟨hν, (mul_pos_iff_of_pos_left hc_pos).mp (heq ▸ hpos)⟩,
        heq⟩, fun ⟨ν, ⟨hν, hpos⟩, heq⟩ ↦ ⟨⟨ν, hν, heq⟩, heq ▸ mul_pos hc_pos hpos⟩⟩
    rw [lambdaMinPos_def, hset]
    by_cases hne : {ν : ℝ | ν ∈ spectrum ℝ A ∧ 0 < ν}.Nonempty
    · have hmon : Monotone (fun ν : ℝ ↦ c * ν) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
      exact (hmon.map_csInf_of_continuousAt (continuous_const_mul c).continuousAt
        hne (bddBelow_pos_spectrum A)).symm.trans (by rw [lambdaMinPos_def])
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.image_empty, Real.sInf_empty, lambdaMinPos_def, hne, Real.sInf_empty, mul_zero]

/-- Positive real scalar invariance of `Matrix.posCondNum` for `0 < c`. -/
theorem posCondNum_smul_of_pos {c : ℝ} (hc : 0 < c) (A : Matrix n n 𝕜) :
    (c • A).posCondNum = A.posCondNum := by
  rw [posCondNum_def, posCondNum_def, lambdaMinPos_smul_of_nonneg hc.le,
    RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, norm_smul, RCLike.norm_ofReal, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- Unitary congruence invariance of `Matrix.lambdaMinPos`. -/
theorem lambdaMinPos_unitary_conj (A : Matrix n n 𝕜) {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) : (U * A * star U).lambdaMinPos = A.lambdaMinPos := by
  have h1 : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have h2 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU_unit : IsUnit U := ⟨⟨U, star U, h1, h2⟩, rfl⟩
  have hUs_unit : IsUnit (star U) := ⟨⟨star U, U, h2, h1⟩, rfl⟩
  have hspec : spectrum ℝ (U * A * star U) = spectrum ℝ A := by
    ext μ
    have hsub : (μ : 𝕜) • (1 : Matrix n n 𝕜) - U * A * star U =
        U * ((μ : 𝕜) • (1 : Matrix n n 𝕜) - A) * star U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
    rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) μ, hsub]
    exact not_congr (hUs_unit.mul_right_iff.trans hU_unit.mul_left_iff)
  rw [lambdaMinPos_def, lambdaMinPos_def, hspec]

/-- Unitary congruence invariance of `Matrix.posCondNum`. -/
theorem posCondNum_unitary_conj (A : Matrix n n 𝕜) {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) : (U * A * star U).posCondNum = A.posCondNum := by
  have hnorm : ‖U * A * star U‖ = ‖A‖ := by
    change ‖((⟨U, hU⟩ : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) * A *
      ((star (⟨U, hU⟩ : unitary (Matrix n n 𝕜)) : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)‖ = ‖A‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [posCondNum_def, posCondNum_def, hnorm, lambdaMinPos_unitary_conj A hU]

end LambdaMinPosHermitian

section LambdaMinPosPSD

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A positive semidefinite matrix `A` has `0 < A.lambdaMinPos` if and only if `A ≠ 0`. -/
theorem PosSemidef.lambdaMinPos_pos_iff {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 < A.lambdaMinPos ↔ A ≠ 0 := by
  rw [hA.isHermitian.lambdaMinPos_pos_iff_exists_eigenvalue_pos]
  refine ⟨fun ⟨i, hi⟩ h0 ↦ hi.ne' ?_, fun hAne ↦ ?_⟩
  · subst h0
    have hz : hA.isHermitian.eigenvalues = 0 := hA.isHermitian.eigenvalues_eq_zero_iff.mpr rfl
    exact congr_fun hz i
  · by_contra hnone; push Not at hnone
    exact hAne (hA.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦
      le_antisymm (hnone i) (hA.eigenvalues_nonneg i)))

/-- For a positive semidefinite matrix `A`, `A.lambdaMinPos = 0` if and only if `A = 0`. -/
@[simp, grind =]
theorem PosSemidef.lambdaMinPos_eq_zero_iff {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.lambdaMinPos = 0 ↔ A = 0 := by
  have hiff := not_congr hA.lambdaMinPos_pos_iff; push Not at hiff
  exact ⟨fun h ↦ hiff.mp (h ▸ le_rfl), fun h ↦ le_antisymm (hiff.mpr h) (lambdaMinPos_nonneg A)⟩

/-- Every nonzero eigenvalue of a positive semidefinite matrix `A` is at least `A.lambdaMinPos`. -/
theorem PosSemidef.lambdaMinPos_le_eigenvalue_of_ne_zero {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {i : n} (hi : hA.isHermitian.eigenvalues i ≠ 0) :
    A.lambdaMinPos ≤ hA.isHermitian.eigenvalues i :=
  csInf_le (bddBelow_pos_spectrum A)
    ⟨hA.isHermitian.eigenvalues_mem_spectrum_real i,
      lt_of_le_of_ne (hA.eigenvalues_nonneg i) hi.symm⟩

/-- Every strictly positive eigenvalue of a Hermitian matrix `A` is at least `A.lambdaMinPos`. -/
theorem IsHermitian.lambdaMinPos_le_eigenvalue_of_pos {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {i : n} (hi : 0 < hA.eigenvalues i) : A.lambdaMinPos ≤ hA.eigenvalues i :=
  csInf_le (bddBelow_pos_spectrum A) ⟨hA.eigenvalues_mem_spectrum_real i, hi⟩

/-- For a positive semidefinite matrix on a nonempty index type, `A.lambdaMinPos` never exceeds
`hA.isHermitian.maxEigenvalue`. -/
theorem PosSemidef.lambdaMinPos_le_maxEigenvalue [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) : A.lambdaMinPos ≤ hA.isHermitian.maxEigenvalue := by
  rw [← hA.l2_opNorm_eq_maxEigenvalue]; exact hA.isHermitian.lambdaMinPos_le_opNorm

/-- On a nonempty index type, the smallest positive eigenvalue of a positive definite matrix
equals its minimum eigenvalue. -/
theorem PosDef.lambdaMinPos_eq_minEigenvalue [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A.lambdaMinPos = hA.isHermitian.minEigenvalue := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hne : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}.Nonempty :=
    ⟨_, hA.isHermitian.eigenvalues_mem_spectrum_real i₀, hA.eigenvalues_pos i₀⟩
  have hleast := hA.isHermitian.isLeast_lambdaMinPos_spectrum hne
  have hset : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} = Set.range hA.isHermitian.eigenvalues := by
    ext μ; rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    simp only [Set.mem_ofPred_eq, Set.mem_range, and_iff_left_iff_imp]
    rintro ⟨i, rfl⟩; exact hA.eigenvalues_pos i
  rw [hset] at hleast; exact hleast.unique hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue

private lemma singularValues_toEuclideanLin_of_posSemidef_aux {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (k : Fin (Fintype.card n)) :
    A.toEuclideanLin.singularValues k = hA.isHermitian.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (i : Fin (Fintype.card n)) :
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (b i) =
        ((hA.isHermitian.eigenvalues₀ i ^ 2 : ℝ) : 𝕜) • b i := by
    have h1 : A.toEuclideanLin (b i) = (hA.isHermitian.eigenvalues₀ i : 𝕜) • b i :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
    rw [LinearMap.comp_apply, h1, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq, h1, smul_smul, ← RCLike.ofReal_mul, sq]
  have hanti : Antitone fun i : Fin (Fintype.card n) ↦ hA.isHermitian.eigenvalues₀ i ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (hA.eigenvalues₀_nonneg _)
      (hA.isHermitian.eigenvalues₀_antitone hij) 2
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _) (hA.eigenvalues₀_nonneg k)).mp
    (A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb k)

/-- For every positive semidefinite matrix `A`, `A.lambdaMinPos` coincides with
`A.minPosSingularValue`. -/
theorem PosSemidef.lambdaMinPos_eq_minPosSingularValue {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.lambdaMinPos = A.minPosSingularValue := by
  rcases eq_or_ne A 0 with rfl | hAne
  · simp
  · have hpos_eig : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ}.Nonempty := by
      obtain ⟨i, hi⟩ := hA.isHermitian.lambdaMinPos_pos_iff_exists_eigenvalue_pos.mp
        (hA.lambdaMinPos_pos_iff.mpr hAne)
      exact ⟨hA.isHermitian.eigenvalues i, hA.isHermitian.eigenvalues_mem_spectrum_real i, hi⟩
    have hleast_eig := hA.isHermitian.isLeast_lambdaMinPos_spectrum hpos_eig
    have hset : {μ : ℝ | μ ∈ spectrum ℝ A ∧ 0 < μ} =
        {s ∈ Set.range A.toEuclideanLin.singularValues | 0 < s} := by
      ext s; rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
      simp only [Set.mem_ofPred_eq, Set.mem_range, and_congr_left_iff]
      intro hs; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, (singularValues_toEuclideanLin_of_posSemidef_aux hA (e.symm i)).trans
          (by simp [IsHermitian.eigenvalues, e])⟩
      · rintro ⟨k, rfl⟩
        have hlt : k < Fintype.card n := by
          by_contra hk
          have hk' : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ k := by
            simpa [finrank_euclideanSpace] using not_lt.mp hk
          exact hs.ne' (A.toEuclideanLin.singularValues_of_finrank_le hk')
        refine ⟨e ⟨k, hlt⟩, ?_⟩
        rw [show hA.isHermitian.eigenvalues (e ⟨k, hlt⟩) =
          hA.isHermitian.eigenvalues₀ ⟨k, hlt⟩ from by simp [IsHermitian.eigenvalues, e]]
        exact (singularValues_toEuclideanLin_of_posSemidef_aux hA ⟨k, hlt⟩).symm
    rw [hset] at hleast_eig; exact hleast_eig.unique (isLeast_minPosSingularValue hAne)

private lemma ker_eigenvector_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {i : Fin (Fintype.card n)} (hi : hA.eigenvalues₀ i = 0) :
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace i ∈
      LinearMap.ker A.toEuclideanLin := by
  rw [LinearMap.mem_ker]
  have h1 := (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace i
  change A.toEuclideanLin _ = (hA.eigenvalues₀ i : 𝕜) • _ at h1
  rw [h1, hi, RCLike.ofReal_zero, zero_smul]

/-- **Rayleigh coercivity on `(ker A)ᗮ`**: for any positive semidefinite matrix `A` and
`x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`, `A.lambdaMinPos * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_𝕜`. -/
theorem PosSemidef.lambdaMinPos_mul_norm_sq_le_re_inner {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    A.lambdaMinPos * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsym : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm]
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [hsym, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change _ ≤ hA.isHermitian.eigenvalues₀ i * ‖b.repr x i‖ ^ 2
  by_cases hi : hA.isHermitian.eigenvalues₀ i = 0
  · have hbi0 : b.repr x i = 0 := by
      rw [b.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ _).mp hx (b i) (ker_eigenvector_zero hA.isHermitian hi)
    simp [hi, hbi0]
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have heig : hA.isHermitian.eigenvalues (e i) = hA.isHermitian.eigenvalues₀ i := by
      simp [IsHermitian.eigenvalues, e]
    exact mul_le_mul_of_nonneg_right
      (heig ▸ hA.lambdaMinPos_le_eigenvalue_of_ne_zero (heig.symm ▸ hi)) (sq_nonneg _)

/-- **Unconditional range-projected Rayleigh coercivity**: for any positive semidefinite matrix `A`
and any `x : EuclideanSpace 𝕜 n`,
`A.lambdaMinPos * ‖A.hermitianRangeProj.toEuclideanLin x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_𝕜`. -/
theorem PosSemidef.lambdaMinPos_mul_norm_sq_hermitianRangeProj_le_re_inner {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (x : EuclideanSpace 𝕜 n) :
    A.lambdaMinPos * ‖A.hermitianRangeProj.toEuclideanLin x‖ ^ 2 ≤
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  let px := A.hermitianRangeProj.toEuclideanLin x
  have hpx_range : px ∈ LinearMap.range A.toEuclideanLin := by
    rw [← toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA.isHermitian]
    change A.hermitianRangeProj.toEuclideanLin (A.hermitianRangeProj.toEuclideanLin x) = _
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hermitianRangeProj_mul_self]
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hpx_orth : px ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro y hy; obtain ⟨z, hz⟩ := hpx_range
    rw [← hz, ← hsym y z, LinearMap.mem_ker.mp hy, inner_zero_left]
  have hAx : A.toEuclideanLin px = A.toEuclideanLin x := by
    change A.toEuclideanLin (A.hermitianRangeProj.toEuclideanLin x) = A.toEuclideanLin x
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_hermitianRangeProj_eq hA.isHermitian]
  have hsub : A.toEuclideanLin (x - px) = 0 := by rw [map_sub, hAx, sub_self]
  have horth_inner : ⟪x - px, A.toEuclideanLin px⟫_𝕜 = 0 := by
    rw [← hsym (x - px) px, hsub, inner_zero_left]
  have hinner_eq : ⟪x, A.toEuclideanLin x⟫_𝕜 = ⟪px, A.toEuclideanLin px⟫_𝕜 := by
    calc ⟪x, A.toEuclideanLin x⟫_𝕜
        = ⟪(x - px) + px, A.toEuclideanLin ((x - px) + px)⟫_𝕜 := by
          rw [sub_add_cancel]
      _ = ⟪(x - px) + px, A.toEuclideanLin px⟫_𝕜 := by rw [map_add, hsub, zero_add]
      _ = ⟪px, A.toEuclideanLin px⟫_𝕜 := by rw [inner_add_left, horth_inner, zero_add]
  rw [hinner_eq]; exact hA.lambdaMinPos_mul_norm_sq_le_re_inner hpx_orth

/-- Norm coercivity on `(ker A)ᗮ` for positive semidefinite `A`:
`A.lambdaMinPos * ‖x‖ ≤ ‖A.toEuclideanLin x‖`. -/
theorem PosSemidef.lambdaMinPos_mul_norm_le_of_mem_orthogonal_ker {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    A.lambdaMinPos * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rw [hA.lambdaMinPos_eq_minPosSingularValue]
  exact A.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hx

/-- Real `dotProduct` Rayleigh coercivity for a real PSD matrix on vectors orthogonal to `ker A`.
-/
theorem PosSemidef.lambdaMinPos_mul_dotProduct_le {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {x : n → ℝ} (hx : ∀ y : n → ℝ, A *ᵥ y = 0 → y ⬝ᵥ x = 0) :
    A.lambdaMinPos * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  let xE : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hx_orth : xE ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    have hdot := hx y.ofLp (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hy))
    rw [dotProduct_comm] at hdot
    simpa [xE, PiLp.inner_apply, RCLike.inner_apply, dotProduct] using hdot
  have hcoerc := hA.lambdaMinPos_mul_norm_sq_le_re_inner hx_orth
  have hinner : RCLike.re ⟪xE, A.toEuclideanLin xE⟫_ℝ = x ⬝ᵥ A *ᵥ x := by
    simpa [xE, dotProduct, mul_comm] using inner_toEuclideanCLM A xE xE
  have hnorm : ‖xE‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [xE, dotProduct, Real.norm_eq_abs, sq]
  rwa [hinner, hnorm] at hcoerc

/-- On a nonempty index type, the effective positive condition number of a positive semidefinite
matrix equals `hA.isHermitian.maxEigenvalue / A.lambdaMinPos`. -/
theorem PosSemidef.posCondNum_eq_maxEigenvalue_div_lambdaMinPos [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) : A.posCondNum = hA.isHermitian.maxEigenvalue / A.lambdaMinPos := by
  rw [posCondNum_def, hA.l2_opNorm_eq_maxEigenvalue]

/-- Every nonzero positive semidefinite matrix satisfies `1 ≤ A.posCondNum`. -/
theorem PosSemidef.one_le_posCondNum {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    1 ≤ A.posCondNum := by
  rw [posCondNum_def, one_le_div (hA.lambdaMinPos_pos_iff.mpr hAne)]
  exact hA.isHermitian.lambdaMinPos_le_opNorm

/-- On a nonempty index type, the effective positive condition number of a positive definite matrix
coincides with `A.l2CondNumber`. -/
theorem PosDef.posCondNum_eq_l2CondNumber [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A.posCondNum = A.l2CondNumber := by
  rw [hA.posSemidef.posCondNum_eq_maxEigenvalue_div_lambdaMinPos,
    hA.lambdaMinPos_eq_minEigenvalue, ← hA.l2_opNorm_mul_l2_opNorm_inv, l2CondNumber_def]

end LambdaMinPosPSD

end Matrix

/-! ### 2. Moore–Penrose Operator-Norm Identities and Minimum-Norm Coercivity -/

namespace ContinuousLinearMap

section OperatorMoorePenroseNorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Consistent minimum-norm bounds for `A : E →L[𝕜] F`: whenever `A x = y` and
`x ∈ (LinearMap.ker A.toLinearMap)ᗮ`, `x = A.toLinearMap.moorePenroseInverse y`,
`A.smallestNonzeroSingularValue * ‖x‖ ≤ ‖y‖`, `‖x‖ ≤ ‖A⁺‖ * ‖y‖`, and
`‖x‖ ≤ A.smallestNonzeroSingularValue⁻¹ * ‖y‖`. -/
theorem norm_le_inv_smallestNonzeroSingularValue_of_apply_eq {A : E →L[𝕜] F} {x : E} {y : F}
    (hxy : A x = y) (hx : x ∈ (LinearMap.ker A.toLinearMap)ᗮ) :
    x = A.toLinearMap.moorePenroseInverse y ∧ A.smallestNonzeroSingularValue * ‖x‖ ≤ ‖y‖ ∧
      ‖x‖ ≤ ‖A.toLinearMap.moorePenroseInverse.toContinuousLinearMap‖ * ‖y‖ ∧
      ‖x‖ ≤ A.smallestNonzeroSingularValue⁻¹ * ‖y‖ := by
  have hls : IsLeastSquaresSol A y x := fun _ ↦ by
    rw [hxy, sub_self, norm_zero]; exact norm_nonneg _
  have hmp := eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal hls hx
  have hcoerc : A.smallestNonzeroSingularValue * ‖x‖ ≤ ‖y‖ := by
    simpa only [hxy] using A.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx
  have hnorm_mp : ‖x‖ ≤ ‖A.toLinearMap.moorePenroseInverse.toContinuousLinearMap‖ * ‖y‖ :=
    hmp ▸ A.toLinearMap.moorePenroseInverse.toContinuousLinearMap.le_opNorm y
  exact ⟨hmp, hcoerc, hnorm_mp, by rwa [opNorm_toLinearMap_moorePenroseInverse] at hnorm_mp⟩

end OperatorMoorePenroseNorm

end ContinuousLinearMap

namespace Matrix

section MatrixPinvNormCoercivity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Real scalar homogeneity of `Matrix.minPosSingularValue`:
`(c • A).minPosSingularValue = |c| * A.minPosSingularValue`. -/
theorem minPosSingularValue_real_smul [DecidableEq n] (c : ℝ) (A : Matrix m n 𝕜) :
    (c • A).minPosSingularValue = |c| * A.minPosSingularValue := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, minPosSingularValue_smul, RCLike.norm_ofReal]

/-- Consistent minimum-norm bounds for rectangular matrix systems `A.toEuclideanLin x = b` with
`x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem norm_le_of_toEuclideanLin_eq_of_mem_orthogonal_ker [DecidableEq m] [DecidableEq n]
    {A : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b : EuclideanSpace 𝕜 m}
    (hxb : A.toEuclideanLin x = b) (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    x = A.pinv.toEuclideanLin b ∧ A.minPosSingularValue * ‖x‖ ≤ ‖b‖ ∧
      ‖x‖ ≤ ‖A.pinv‖ * ‖b‖ ∧ ‖x‖ ≤ (A.minPosSingularValue)⁻¹ * ‖b‖ := by
  obtain ⟨h1, h2, -, h4⟩ :=
    ContinuousLinearMap.norm_le_inv_smallestNonzeroSingularValue_of_apply_eq
      (A := A.toEuclideanLin.toContinuousLinearMap) (x := x) (y := b)
      (by simpa using hxb) (by simpa using hx)
  change x = A.toEuclideanLin.moorePenroseInverse b at h1
  rw [← toEuclideanLin_pinv] at h1
  rw [← minPosSingularValue_eq_smallestNonzeroSingularValue] at h2 h4
  have h3 : ‖x‖ ≤ ‖A.pinv‖ * ‖b‖ := by
    simpa only [PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minPosSingularValue] using h4
  exact ⟨h1, h2, h3, h4⟩

/-- For a Hermitian matrix `A`, `A.hermitianPseudoInverse` equals `A.pinv`. -/
theorem IsHermitian.hermitianPseudoInverse_eq_pinv [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : A.hermitianPseudoInverse = A.pinv :=
  (eq_hermitianPseudoInverse_of_penrose hA (mul_pinv_mul_self A) (pinv_mul_self_mul_pinv A)
    (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)).symm

/-- For every Hermitian matrix `A`, `‖A.hermitianPseudoInverse‖ = (A.minPosSingularValue)⁻¹`. -/
theorem IsHermitian.l2_opNorm_hermitianPseudoInverse_eq_inv_minPosSingularValue [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ‖A.hermitianPseudoInverse‖ = (A.minPosSingularValue)⁻¹ := by
  rw [hA.hermitianPseudoInverse_eq_pinv,
    PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minPosSingularValue]

/-- For every positive semidefinite matrix `A`,
`‖A.hermitianPseudoInverse‖ = (A.lambdaMinPos)⁻¹`. -/
theorem PosSemidef.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : ‖A.hermitianPseudoInverse‖ = (A.lambdaMinPos)⁻¹ := by
  rw [hA.isHermitian.l2_opNorm_hermitianPseudoInverse_eq_inv_minPosSingularValue,
    hA.lambdaMinPos_eq_minPosSingularValue]

/-- For every positive semidefinite matrix `A`,
`‖A‖ * ‖A.hermitianPseudoInverse‖ = A.posCondNum`. -/
theorem PosSemidef.opNorm_mul_opNorm_hermitianPseudoInverse_eq_posCondNum [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : ‖A‖ * ‖A.hermitianPseudoInverse‖ = A.posCondNum := by
  rw [hA.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos, posCondNum_def, div_eq_mul_inv]

end MatrixPinvNormCoercivity

end Matrix
