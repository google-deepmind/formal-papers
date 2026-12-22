module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bhatia–Davis Inequality, Signed Gershgorin Bounds, and Subset Schur Majorization

For finite matrices over `[RCLike 𝕜]` (`ℝ` and `ℂ`), this module develops three foundational
analytic inequalities extending `PaperLib.Analysis.Matrix.HermitianInverse`,
`PaperLib.LinearAlgebra.Matrix.DiagDominant`, and `TauCeti.Analysis.InnerProductSpace.SchurHorn`:

1. **Off-diagonal squared sums & spectral intervals**: `Matrix.offDiagSqSum`, its identity with
   `RCLike.re ((A ^ 2) i i) - (RCLike.re (A i i)) ^ 2` for Hermitian matrices, and the equivalence
   between `spectrum ℝ A ⊆ Set.Icc m M` and the Loewner interval `m • 1 ≤ A ∧ A ≤ M • 1`.
2. **Bhatia–Davis variance inequality**: for any `ℝ`-linear (in particular `𝕜`-linear) positive
   unital linear map `Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜` and any Hermitian matrix `A` satisfying
   `m • 1 ≤ A ≤ M • 1`, `Φ A` is Hermitian in `[m • 1, M • 1]` and satisfies
   `Φ (A ^ 2) - (Φ A) ^ 2 ≤ (M • 1 - Φ A) * (Φ A - m • 1) ≤ ((M - m) / 2) ^ 2 • 1`,
   together with scalar positive unital functional forms and coordinate diagonal evaluation
   `PositiveLinearMap.diagFunctional`.
3. **Signed Hermitian Gershgorin extreme bounds**:
   `inf'_i (re (A i i) - r_i(A)) ≤ λ_min(A) ≤ re (A j j) ≤ λ_max(A) ≤ sup'_i (re (A i i) + r_i(A))`.
4. **Trace identity & subset Schur majorization**: for any subset `S : Finset n`, the sum of
   `S.card` smallest eigenvalues is at most `∑ i ∈ S, re (A i i)`, and `∑ i ∈ S, re (A i i)` is
   at most the sum of `S.card` largest eigenvalues.
5. **Non-vacuity & sharpness witnesses**: complex `2 × 2` Bhatia–Davis variance equality
   attainment and negative-diagonal signed vs. modulus Gershgorin separation.

## Main declarations

- `Matrix.offDiagSqSum`, `Matrix.IsHermitian.sq_diag_add_offDiagSqSum_eq_re_sq_diag`.
- `Matrix.IsHermitian.spectrum_real_subset_Icc_iff_smul_one_le`,
  `Matrix.IsHermitian.minEigenvalue_smul_one_le`, `Matrix.IsHermitian.le_maxEigenvalue_smul_one`.
- `PositiveLinearMap.isHermitian_apply`, `PositiveLinearMap.bhatiaDavis_sq_sub_apply_sq_le`,
  `PositiveLinearMap.bhatiaDavis_prod_le_half_diff_sq`, `PositiveLinearMap.bhatiaDavis_re_state`,
  `PositiveLinearMap.diagFunctional`, `PositiveLinearMap.diagFunctional_sq_sub_sq`.
- `Matrix.IsHermitian.inf'_diag_sub_offDiagRowSum_le_minEigenvalue`,
  `Matrix.IsHermitian.maxEigenvalue_le_sup'_diag_add_offDiagRowSum`,
  `Matrix.IsHermitian.minEigenvalue_le_re_diag`, `Matrix.IsHermitian.re_diag_le_maxEigenvalue`.
- `Matrix.IsHermitian.sum_eigenvaluesInc_eq_re_trace`,
  `Matrix.IsHermitian.sum_diag_le_sum_eigenvalues₀_of_finset`,
  `Matrix.IsHermitian.sum_eigenvaluesInc_le_sum_diag_of_finset`,
  `Matrix.IsHermitian.sum_eigenvaluesInc_prefix_le_sum_diag`.
- `Matrix.bhatiaDavis_complex_fin_two_attainment_witness`,
  `Matrix.hermitian_gershgorin_neg_diag_separation_witness`.

## References

* Rajendra Bhatia, Rajesh Sharma, *Extensions of the Schur majorisation inequalities*,
  arXiv:2204.11299 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### Off-diagonal squared row sums -/

section OffDiagSqSum

section Norm

variable {n R : Type*} [Fintype n] [DecidableEq n] [Norm R]

/-- The off-diagonal `ℓ²` squared sum `∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2` of row `i`
of a finite square matrix `A`. -/
noncomputable def offDiagSqSum (A : Matrix n n R) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2

/-- Definitional expansion of `Matrix.offDiagSqSum`. -/
theorem offDiagSqSum_def (A : Matrix n n R) (i : n) :
    A.offDiagSqSum i = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2 := rfl

/-- Every off-diagonal squared sum is nonnegative. -/
theorem offDiagSqSum_nonneg (A : Matrix n n R) (i : n) : 0 ≤ A.offDiagSqSum i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Reindexing both row and column indices by an equivalence `e : m ≃ n` permutes
`offDiagSqSum` accordingly. -/
@[simp, grind =]
theorem offDiagSqSum_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (e : m ≃ n) (i : m) :
    (A.submatrix e e).offDiagSqSum i = A.offDiagSqSum (e i) := by
  simp only [offDiagSqSum_def, submatrix_apply]
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact e.injective.ne hj
  · intro a _ b _ hab
    exact e.injective hab
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    refine ⟨e.symm k, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply k⟩
    intro h
    exact hk (by rw [← h, e.apply_symm_apply])

end Norm

section DiagonalNeg

/-- For a diagonal matrix over `[NormedAddGroup R]`, every `offDiagSqSum` vanishes. -/
@[simp, grind =]
theorem offDiagSqSum_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [NormedAddGroup R]
    (d : n → R) (i : n) : (diagonal d).offDiagSqSum i = 0 := by
  rw [offDiagSqSum_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, norm_zero, zero_pow two_ne_zero]

/-- Negating a matrix leaves `offDiagSqSum` unchanged. -/
@[simp, grind =]
theorem offDiagSqSum_neg {n R : Type*} [Fintype n] [DecidableEq n] [SeminormedAddGroup R]
    (A : Matrix n n R) (i : n) : (-A).offDiagSqSum i = A.offDiagSqSum i := by
  simp [offDiagSqSum_def]

end DiagonalNeg

section HermitianSq

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `A : Matrix n n 𝕜` over `[RCLike 𝕜]`, the squared diagonal real part
plus the off-diagonal squared sum equals `RCLike.re ((A ^ 2) i i)`. -/
theorem IsHermitian.sq_diag_add_offDiagSqSum_eq_re_sq_diag {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : n) :
    (RCLike.re (A i i)) ^ 2 + A.offDiagSqSum i = RCLike.re ((A ^ 2) i i) := by
  have hdiag : A i i = (RCLike.re (A i i) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (hA.apply i i)).symm
  have hterm : ∀ j, RCLike.re (A i j * A j i) = ‖A i j‖ ^ 2 := fun j ↦ by
    have hji : A j i = star (A i j) := (hA.apply j i).symm
    rw [hji, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [pow_two A, Matrix.mul_apply, map_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_re : RCLike.re (A i i * A i i) = (RCLike.re (A i i)) ^ 2 := by
    conv_lhs => rw [hdiag, ← RCLike.ofReal_mul, RCLike.ofReal_re, ← sq]
  rw [hi_re, offDiagSqSum_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm

end HermitianSq

end OffDiagSqSum

/-! ### Spectral containment and Loewner intervals -/

section SpectralInterval

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A lower Loewner scalar bound `m • 1 ≤ A` for Hermitian `A` holds if and only if `m` bounds
the real spectrum of `A` from below. -/
theorem IsHermitian.smul_one_le_iff_le_spectrum {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m : ℝ) :
    m • (1 : Matrix n n 𝕜) ≤ A ↔ ∀ μ ∈ spectrum ℝ A, m ≤ μ := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_le_iff_le_spectrum hA.isSelfAdjoint

/-- An upper Loewner scalar bound `A ≤ M • 1` for Hermitian `A` holds if and only if `M` bounds
the real spectrum of `A` from above. -/
theorem IsHermitian.le_smul_one_iff_spectrum_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) (M : ℝ) :
    A ≤ M • (1 : Matrix n n 𝕜) ↔ ∀ μ ∈ spectrum ℝ A, μ ≤ M := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact le_algebraMap_iff_spectrum_le hA.isSelfAdjoint

/-- For Hermitian `A : Matrix n n 𝕜`, `spectrum ℝ A ⊆ Set.Icc m M` holds if and only if
`m • 1 ≤ A ∧ A ≤ M • 1` in the Loewner order. -/
theorem IsHermitian.spectrum_real_subset_Icc_iff_smul_one_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (m M : ℝ) :
    spectrum ℝ A ⊆ Set.Icc m M ↔ m • (1 : Matrix n n 𝕜) ≤ A ∧ A ≤ M • (1 : Matrix n n 𝕜) := by
  rw [hA.smul_one_le_iff_le_spectrum, hA.le_smul_one_iff_spectrum_le]
  exact ⟨fun h ↦ ⟨fun μ hμ ↦ (h hμ).1, fun μ hμ ↦ (h hμ).2⟩, fun ⟨h1, h2⟩ μ hμ ↦ ⟨h1 μ hμ, h2 μ hμ⟩⟩

variable [Nonempty n]

/-- Every Hermitian matrix on a nonempty index type satisfies `λ_min(A) • 1 ≤ A`. -/
theorem IsHermitian.minEigenvalue_smul_one_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minEigenvalue • (1 : Matrix n n 𝕜) ≤ A := by
  rw [hA.smul_one_le_iff_le_spectrum, hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.minEigenvalue_le_eigenvalues i

/-- Every Hermitian matrix on a nonempty index type satisfies `A ≤ λ_max(A) • 1`. -/
theorem IsHermitian.le_maxEigenvalue_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A ≤ hA.maxEigenvalue • (1 : Matrix n n 𝕜) := by
  rw [hA.le_smul_one_iff_spectrum_le, hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_le_maxEigenvalue i

/-- The real spectrum of a Hermitian matrix on a nonempty index type is contained in
`Set.Icc hA.minEigenvalue hA.maxEigenvalue`. -/
theorem IsHermitian.spectrum_real_subset_Icc_minEigenvalue_maxEigenvalue {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Icc hA.minEigenvalue hA.maxEigenvalue :=
  (hA.spectrum_real_subset_Icc_iff_smul_one_le _ _).mpr
    ⟨hA.minEigenvalue_smul_one_le, hA.le_maxEigenvalue_smul_one⟩

end SpectralInterval

end Matrix

/-! ### Bhatia–Davis Matrix and Scalar Variance Inequalities -/

namespace PositiveLinearMap

section MatrixBhatiaDavis

private lemma isHermitian_real_smul {𝕜 k : Type*} [RCLike 𝕜] {M : Matrix k k 𝕜}
    (hM : M.IsHermitian) (r : ℝ) : (r • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- Every `ℝ`-linear positive map sends Hermitian matrices to Hermitian matrices. -/
theorem isHermitian_apply {𝕜 n k : Type*} [RCLike 𝕜] [Finite n]
    (Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜) {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (Φ A).IsHermitian := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hne | _
  · have hA0 : A = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    rw [hA0, map_zero]
    exact Matrix.isHermitian_zero
  have hm := hA.minEigenvalue_smul_one_le
  have hdiff : (Φ (A - hA.minEigenvalue • (1 : Matrix n n 𝕜))).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg (sub_nonneg.mpr hm))).isHermitian
  have h1 : (Φ (1 : Matrix n n 𝕜)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg Matrix.PosSemidef.one.nonneg)).isHermitian
  have hdecomp : Φ A = Φ (A - hA.minEigenvalue • (1 : Matrix n n 𝕜)) +
      hA.minEigenvalue • Φ (1 : Matrix n n 𝕜) := by
    rw [map_sub, map_smul, sub_add_cancel]
  rw [hdecomp]
  exact hdiff.add (isHermitian_real_smul h1 hA.minEigenvalue)

/-- A unital positive `ℝ`-linear map preserves two-sided scalar Loewner bounds
`m • 1 ≤ A ≤ M • 1`. -/
theorem bhatiaDavis_apply_bounds {𝕜 n k : Type*} [RCLike 𝕜] [DecidableEq n] [DecidableEq k]
    (Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜) (h1 : Φ 1 = 1)
    {A : Matrix n n 𝕜} (m M : ℝ) (hm : m • (1 : Matrix n n 𝕜) ≤ A)
    (hM : A ≤ M • (1 : Matrix n n 𝕜)) :
    m • (1 : Matrix k k 𝕜) ≤ Φ A ∧ Φ A ≤ M • (1 : Matrix k k 𝕜) := by
  have hlo : 0 ≤ Φ (A - m • (1 : Matrix n n 𝕜)) := Φ.map_nonneg (sub_nonneg.mpr hm)
  have hhi : 0 ≤ Φ (M • (1 : Matrix n n 𝕜) - A) := Φ.map_nonneg (sub_nonneg.mpr hM)
  rw [map_sub, map_smul, h1, sub_nonneg] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Bhatia–Davis variance inequality (matrix form, first inequality)**: for an `ℝ`-linear
positive unital map `Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜` and Hermitian `A` satisfying
`m • 1 ≤ A ≤ M • 1`, `Φ (A ^ 2) - (Φ A) ^ 2 ≤ (M • 1 - Φ A) * (Φ A - m • 1)`. -/
theorem bhatiaDavis_sq_sub_apply_sq_le {𝕜 n k : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜) (h1 : Φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m M : ℝ}
    (hm : m • (1 : Matrix n n 𝕜) ≤ A) (hM : A ≤ M • (1 : Matrix n n 𝕜)) :
    Φ (A ^ 2) - Φ A ^ 2 ≤
      (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) := by
  have hspec_lo := (hA.smul_one_le_iff_le_spectrum m).mp hm
  have hspec_hi := (hA.le_smul_one_iff_spectrum_le M).mp hM
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hpoly : 0 ≤ (M + m) • A - A ^ 2 - (m * M) • (1 : Matrix n n 𝕜) := by
    have hcfc_eq : (M + m) • A - A ^ 2 - (m * M) • (1 : Matrix n n 𝕜) =
        cfc (fun r : ℝ ↦ (M + m) * r - r ^ 2 - m * M) A := by
      have hid : A = cfc (fun r : ℝ ↦ r) A := (cfc_id' ℝ A hA.isSelfAdjoint).symm
      have hsq : A ^ 2 = cfc (fun r : ℝ ↦ r ^ 2) A := by
        rw [pow_two]
        conv_lhs => rw [← cfc_id' ℝ A hA.isSelfAdjoint]
        rw [← cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ r) A (hfin.continuousOn _)
          (hfin.continuousOn _)]
        exact cfc_congr fun r _ ↦ (sq r).symm
      conv_lhs =>
        enter [2]
        rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const (m * M) A]
      conv_lhs => enter [1, 1, 2]; rw [hid]
      rw [← cfc_const_mul (M + m) (fun r : ℝ ↦ r) A (hfin.continuousOn _), hsq,
        ← cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
        ← cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
    rw [hcfc_eq, show (0 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ (0 : ℝ)) A by simp]
    refine (cfc_le_iff _ _ A (hfin.continuousOn _) (hfin.continuousOn _)
      hA.isSelfAdjoint).mpr fun r hr ↦ ?_
    have h1r := mul_nonneg (sub_nonneg.mpr (hspec_hi r hr)) (sub_nonneg.mpr (hspec_lo r hr))
    linarith
  have hmap : 0 ≤ (M + m) • Φ A - Φ (A ^ 2) - (m * M) • (1 : Matrix k k 𝕜) := by
    simpa only [map_sub, map_smul, h1] using Φ.map_nonneg hpoly
  have hle : Φ (A ^ 2) ≤ (M + m) • Φ A - (m * M) • (1 : Matrix k k 𝕜) := by
    rw [sub_nonneg, le_sub_iff_add_le] at hmap
    rw [le_sub_iff_add_le, add_comm]
    exact hmap
  have halg : (M + m) • Φ A - Φ A ^ 2 - (m * M) • (1 : Matrix k k 𝕜) =
      (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, add_smul, ← pow_two]
    rw [mul_comm m M]
    abel
  rw [← halg]
  simpa only [sub_right_comm] using sub_le_sub_right hle (Φ A ^ 2)

/-- **Bhatia–Davis variance inequality (matrix form, second inequality)**: for any `ℝ`-linear
positive map `Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜` and any Hermitian `A`,
`(M • 1 - Φ A) * (Φ A - m • 1) ≤ ((M - m) / 2) ^ 2 • 1`. -/
theorem bhatiaDavis_prod_le_half_diff_sq {𝕜 n k : Type*} [RCLike 𝕜] [Finite n]
    [Fintype k] [DecidableEq k] (Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (m M : ℝ) :
    (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ≤
      ((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) := by
  set B : Matrix k k 𝕜 := Φ A - ((M + m) / 2) • (1 : Matrix k k 𝕜)
  have hB : B.IsHermitian :=
    (isHermitian_apply Φ hA).sub (isHermitian_real_smul Matrix.isHermitian_one _)
  have hsq : 0 ≤ B ^ 2 := by
    rw [show B ^ 2 = Bᴴ * B by rw [pow_two, hB.eq]]
    exact (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  have hid : ((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) -
      (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) = B ^ 2 := by
    have hexp1 : (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) =
        -(Φ A * Φ A) + (M + m) • Φ A - (m * M) • (1 : Matrix k k 𝕜) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, add_smul]
      abel
    have hexp2 : B ^ 2 =
        Φ A * Φ A - (M + m) • Φ A + (((M + m) / 2) ^ 2) • (1 : Matrix k k 𝕜) := by
      have h2 : (M + m) / 2 + (M + m) / 2 = M + m := by ring
      rw [pow_two B]
      simp only [B, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      calc
        Φ A * Φ A - ((M + m) / 2) • Φ A - (((M + m) / 2) • Φ A -
            ((M + m) / 2 * ((M + m) / 2)) • (1 : Matrix k k 𝕜))
            = Φ A * Φ A - (((M + m) / 2) • Φ A + ((M + m) / 2) • Φ A) +
                (((M + m) / 2) ^ 2) • (1 : Matrix k k 𝕜) := by
              rw [← pow_two ((M + m) / 2)]; abel
        _ = Φ A * Φ A - (M + m) • Φ A + (((M + m) / 2) ^ 2) • (1 : Matrix k k 𝕜) := by
              rw [← add_smul, h2]
    rw [hexp1, hexp2]
    have h3 : ((M - m) / 2) ^ 2 + m * M = ((M + m) / 2) ^ 2 := by ring
    calc
      ((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) -
          (-(Φ A * Φ A) + (M + m) • Φ A - (m * M) • (1 : Matrix k k 𝕜))
          = Φ A * Φ A - (M + m) • Φ A +
              (((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) + (m * M) • (1 : Matrix k k 𝕜)) := by abel
      _ = Φ A * Φ A - (M + m) • Φ A + (((M + m) / 2) ^ 2) • (1 : Matrix k k 𝕜) := by
            rw [← add_smul, h3]
  rw [← sub_nonneg, hid]
  exact hsq

/-- **Bhatia–Davis variance inequality (spectrum-interval form)** for an `ℝ`-linear positive
unital map `Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜`. -/
theorem bhatiaDavis_sq_sub_apply_sq_le_of_spectrum_subset {𝕜 n k : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜) (h1 : Φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m M : ℝ}
    (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ 2) - Φ A ^ 2 ≤ (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ∧
      (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ≤
        ((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) := by
  obtain ⟨hm, hM⟩ := (hA.spectrum_real_subset_Icc_iff_smul_one_le m M).mp hspec
  exact ⟨bhatiaDavis_sq_sub_apply_sq_le Φ h1 hA hm hM, bhatiaDavis_prod_le_half_diff_sq Φ hA m M⟩

/-- Restricting a `𝕜`-linear positive map `Φ : E₁ →ₚ[𝕜] E₂` to `ℝ`-scalars yields an `ℝ`-linear
positive map with the same underlying function. -/
def restrictScalarsReal {𝕜 E₁ E₂ : Type*} [RCLike 𝕜] [AddCommMonoid E₁] [PartialOrder E₁]
    [AddCommMonoid E₂] [PartialOrder E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]
    [Module ℝ E₁] [Module ℝ E₂] [IsScalarTower ℝ 𝕜 E₁] [IsScalarTower ℝ 𝕜 E₂]
    (Φ : E₁ →ₚ[𝕜] E₂) : E₁ →ₚ[ℝ] E₂ where
  toLinearMap := Φ.toLinearMap.restrictScalars ℝ
  monotone' := Φ.monotone'

@[simp, grind =]
theorem restrictScalarsReal_apply {𝕜 E₁ E₂ : Type*} [RCLike 𝕜] [AddCommMonoid E₁] [PartialOrder E₁]
    [AddCommMonoid E₂] [PartialOrder E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]
    [Module ℝ E₁] [Module ℝ E₂] [IsScalarTower ℝ 𝕜 E₁] [IsScalarTower ℝ 𝕜 E₂]
    (Φ : E₁ →ₚ[𝕜] E₂) (x : E₁) : Φ.restrictScalarsReal x = Φ x := rfl

/-- **Bhatia–Davis variance inequality (`𝕜`-linear form)** for positive unital `𝕜`-linear maps
`Φ : Matrix n n 𝕜 →ₚ[𝕜] Matrix k k 𝕜`. -/
theorem bhatiaDavis_sq_sub_apply_sq_le_of_linear {𝕜 n k : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Matrix n n 𝕜 →ₚ[𝕜] Matrix k k 𝕜) (h1 : Φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m M : ℝ}
    (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ 2) - Φ A ^ 2 ≤ (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ∧
      (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ≤
        ((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) :=
  bhatiaDavis_sq_sub_apply_sq_le_of_spectrum_subset (restrictScalarsReal Φ) h1 hA hspec

end MatrixBhatiaDavis

section ScalarState

private lemma fin_one_le_iff {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} :
    (0 : Matrix (Fin 1) (Fin 1) 𝕜) ≤ Matrix.of (fun _ _ ↦ z) ↔ 0 ≤ z := by
  constructor
  · intro hz
    simpa only [Matrix.of_apply] using
      (Matrix.nonneg_iff_posSemidef.mp hz).diag_nonneg (i := (0 : Fin 1))
  · intro hz
    have hre : 0 ≤ RCLike.re z ∧ RCLike.im z = 0 := RCLike.nonneg_iff.mp hz
    have hher : (Matrix.of fun _ _ : Fin 1 ↦ z).IsHermitian := by
      ext i j; fin_cases i; fin_cases j
      simp [RCLike.conj_eq_iff_im.mpr hre.2]
    refine (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hher fun x ↦ ?_).nonneg
    have hzeq : z = (RCLike.re z : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr hre.2)).symm
    have hx : star x ⬝ᵥ (Matrix.of fun _ _ : Fin 1 ↦ z) *ᵥ x =
        ((RCLike.re z * ‖x 0‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Matrix.of_apply]
      conv_lhs => rw [hzeq]
      rw [mul_left_comm (star (x 0)), RCLike.star_def, RCLike.conj_mul,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
    rw [hx, RCLike.nonneg_iff, RCLike.ofReal_re, RCLike.ofReal_im]
    exact ⟨mul_nonneg hre.1 (sq_nonneg _), rfl⟩

private lemma fin_one_of_le_of_iff {𝕜 : Type*} [RCLike 𝕜] {a b : 𝕜} :
    (Matrix.of (fun _ _ ↦ a) : Matrix (Fin 1) (Fin 1) 𝕜) ≤ Matrix.of (fun _ _ ↦ b) ↔
      a ≤ b := by
  rw [Matrix.le_iff,
    show (Matrix.of fun _ _ : Fin 1 ↦ b) - Matrix.of (fun _ _ : Fin 1 ↦ a) =
      Matrix.of fun _ _ : Fin 1 ↦ b - a from rfl,
    ← Matrix.nonneg_iff_posSemidef, fin_one_le_iff, sub_nonneg]

private lemma fin_one_smul_one {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    r • (1 : Matrix (Fin 1) (Fin 1) 𝕜) = Matrix.of (fun _ _ ↦ (r : 𝕜)) := by
  ext i j; fin_cases i; fin_cases j
  simp [RCLike.real_smul_eq_coe_mul]

private def toFinOneMatrix {𝕜 n : Type*} [RCLike 𝕜] (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) :
    Matrix n n 𝕜 →ₚ[ℝ] Matrix (Fin 1) (Fin 1) 𝕜 where
  toFun A := Matrix.of fun _ _ ↦ φ A
  map_add' A B := by ext; simp [map_add]
  map_smul' r A := by ext; simp [map_smul]
  monotone' _ _ hAB := fin_one_of_le_of_iff.mpr (φ.monotone hAB)

@[simp]
private lemma toFinOneMatrix_apply {𝕜 n : Type*} [RCLike 𝕜] (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜)
    (A : Matrix n n 𝕜) (i j : Fin 1) : (toFinOneMatrix φ A) i j = φ A := rfl

private lemma toFinOneMatrix_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1) : toFinOneMatrix φ 1 = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp [toFinOneMatrix_apply, h1]

/-- Every positive `ℝ`-linear functional `φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜` takes real (`im = 0`) values
on Hermitian matrices. -/
theorem isSelfAdjoint_apply_state {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.im (φ A) = 0 := by
  have hM := isHermitian_apply (toFinOneMatrix φ) hA
  have hstar : star (φ A) = φ A := by
    have := hM.apply 0 0
    simpa [toFinOneMatrix_apply] using this
  exact RCLike.conj_eq_iff_im.mp hstar

/-- Every positive unital `ℝ`-linear functional `φ` maps a Hermitian matrix satisfying
`m • 1 ≤ A ≤ M • 1` into `Set.Icc m M`. -/
theorem re_apply_mem_Icc_state {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1)
    {A : Matrix n n 𝕜} (m M : ℝ) (hm : m • (1 : Matrix n n 𝕜) ≤ A)
    (hM : A ≤ M • (1 : Matrix n n 𝕜)) :
    RCLike.re (φ A) ∈ Set.Icc m M := by
  obtain ⟨hlo, hhi⟩ := bhatiaDavis_apply_bounds (toFinOneMatrix φ) (toFinOneMatrix_one φ h1)
    m M hm hM
  rw [fin_one_smul_one] at hlo hhi
  change Matrix.of (fun _ _ : Fin 1 ↦ (m : 𝕜)) ≤ Matrix.of (fun _ _ : Fin 1 ↦ φ A) at hlo
  change Matrix.of (fun _ _ : Fin 1 ↦ φ A) ≤ Matrix.of (fun _ _ : Fin 1 ↦ (M : 𝕜)) at hhi
  rw [fin_one_of_le_of_iff] at hlo hhi
  exact ⟨by simpa only [RCLike.ofReal_re] using (RCLike.le_iff_re_im.mp hlo).1,
    by simpa only [RCLike.ofReal_re] using (RCLike.le_iff_re_im.mp hhi).1⟩

/-- **Bhatia–Davis scalar variance inequality**: for any positive unital `ℝ`-linear functional
`φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜` and any Hermitian matrix `A` satisfying `m • 1 ≤ A ≤ M • 1`,
`re (φ (A ^ 2)) - (re (φ A)) ^ 2 ≤ (M - re (φ A)) * (re (φ A) - m) ≤ ((M - m) / 2) ^ 2`. -/
theorem bhatiaDavis_re_state {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m M : ℝ}
    (hm : m • (1 : Matrix n n 𝕜) ≤ A) (hM : A ≤ M • (1 : Matrix n n 𝕜)) :
    RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2 ≤
        (M - RCLike.re (φ A)) * (RCLike.re (φ A) - m) ∧
      (M - RCLike.re (φ A)) * (RCLike.re (φ A) - m) ≤ ((M - m) / 2) ^ 2 := by
  have h1m := toFinOneMatrix_one φ h1
  have hbd1 := bhatiaDavis_sq_sub_apply_sq_le (toFinOneMatrix φ) h1m hA hm hM
  have hbd2 := bhatiaDavis_prod_le_half_diff_sq (toFinOneMatrix φ) hA m M
  have him : RCLike.im (φ A) = 0 := isSelfAdjoint_apply_state φ hA
  have hreal : φ A = (RCLike.re (φ A) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him)).symm
  have hsub1 : (toFinOneMatrix φ) (A ^ 2) - (toFinOneMatrix φ A) ^ 2 =
      Matrix.of fun _ _ : Fin 1 ↦ φ (A ^ 2) - φ A ^ 2 := by
    ext i j; fin_cases i; fin_cases j
    simp [toFinOneMatrix_apply, pow_two, Matrix.mul_apply]
  have hsub2 : (M • (1 : Matrix (Fin 1) (Fin 1) 𝕜) - toFinOneMatrix φ A) *
      (toFinOneMatrix φ A - m • (1 : Matrix (Fin 1) (Fin 1) 𝕜)) =
      Matrix.of fun _ _ : Fin 1 ↦ ((M : 𝕜) - φ A) * (φ A - (m : 𝕜)) := by
    ext i j; fin_cases i; fin_cases j
    simp [toFinOneMatrix_apply, Matrix.mul_apply, RCLike.real_smul_eq_coe_mul]
  have hsub3 : ((M - m) / 2) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) 𝕜) =
      Matrix.of fun _ _ : Fin 1 ↦ (((M - m) / 2 : ℝ) ^ 2 : 𝕜) := by
    rw [fin_one_smul_one, RCLike.ofReal_pow]
  rw [hsub1, hsub2, fin_one_of_le_of_iff] at hbd1
  rw [hsub2, hsub3, fin_one_of_le_of_iff] at hbd2
  have hp1 := (RCLike.le_iff_re_im.mp hbd1).1
  have hp2 := (RCLike.le_iff_re_im.mp hbd2).1
  rw [map_sub, hreal, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, RCLike.ofReal_re] at hp1
  rw [hreal, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul,
    RCLike.ofReal_re, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hp2
  exact ⟨hp1, hp2⟩

/-- Specialization of `bhatiaDavis_re_state` to `𝕜`-linear positive unital functionals
`φ : Matrix n n 𝕜 →ₚ[𝕜] 𝕜` and extreme eigenvalues `hA.minEigenvalue` and `hA.maxEigenvalue`. -/
theorem bhatiaDavis_re_state_eigenvalues {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (φ : Matrix n n 𝕜 →ₚ[𝕜] 𝕜) (h1 : φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2 ≤
        (hA.maxEigenvalue - RCLike.re (φ A)) * (RCLike.re (φ A) - hA.minEigenvalue) ∧
      (hA.maxEigenvalue - RCLike.re (φ A)) * (RCLike.re (φ A) - hA.minEigenvalue) ≤
        ((hA.maxEigenvalue - hA.minEigenvalue) / 2) ^ 2 :=
  bhatiaDavis_re_state (restrictScalarsReal φ) h1 hA
    hA.minEigenvalue_smul_one_le hA.le_maxEigenvalue_smul_one

/-- The positive unital `𝕜`-linear coordinate functional `A ↦ A i i` on `Matrix n n 𝕜`. -/
def diagFunctional {𝕜 n : Type*} [RCLike 𝕜] (i : n) : Matrix n n 𝕜 →ₚ[𝕜] 𝕜 where
  toFun A := A i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ hAB :=
    sub_nonneg.mp ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hAB)).diag_nonneg (i := i))

@[simp, grind =]
theorem diagFunctional_apply {𝕜 n : Type*} [RCLike 𝕜] (i : n) (A : Matrix n n 𝕜) :
    diagFunctional (𝕜 := 𝕜) i A = A i i := rfl

/-- Evaluation of `diagFunctional i` at the identity matrix equals `1`. -/
theorem diagFunctional_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n] (i : n) :
    diagFunctional (𝕜 := 𝕜) i 1 = 1 :=
  Matrix.one_apply_eq i

/-- For a Hermitian matrix `A`, the variance of `diagFunctional i` on `A` equals
`A.offDiagSqSum i`. -/
theorem diagFunctional_sq_sub_sq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    RCLike.re ((diagFunctional (𝕜 := 𝕜) i) (A ^ 2)) -
        (RCLike.re ((diagFunctional (𝕜 := 𝕜) i) A)) ^ 2 = A.offDiagSqSum i := by
  simp only [diagFunctional_apply]
  linarith [hA.sq_diag_add_offDiagSqSum_eq_re_sq_diag i]

end ScalarState

end PositiveLinearMap

namespace Matrix

/-! ### Signed Hermitian Gershgorin Extreme Eigenvalue Bounds -/

section SignedGershgorin

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Lower diagonal bound**: every diagonal real part of a Hermitian matrix dominates its smallest
eigenvalue. -/
theorem IsHermitian.minEigenvalue_le_re_diag {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    hA.minEigenvalue ≤ RCLike.re (A i i) := by
  set x : EuclideanSpace 𝕜 n := EuclideanSpace.single i (1 : 𝕜)
  have hnorm : ‖x‖ = 1 := by
    simp [x, PiLp.norm_single]
  have hinner : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re (A i i) := by
    have hx : x.ofLp = Pi.single i (1 : 𝕜) := by simp [x, EuclideanSpace.single]
    have hdot : ⟪x, A.toEuclideanLin x⟫_𝕜 = A i i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, hx, mulVec_single]
      simp
    rw [hdot]
  have hquad := hA.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [hnorm, one_pow, mul_one, hinner] at hquad
  exact hquad

/-- **Upper diagonal bound**: every diagonal real part of a Hermitian matrix is at most its largest
eigenvalue. -/
theorem IsHermitian.re_diag_le_maxEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    RCLike.re (A i i) ≤ hA.maxEigenvalue := by
  have h := hA.neg.minEigenvalue_le_re_diag i
  rw [hA.minEigenvalue_neg, Matrix.neg_apply, map_neg] at h
  linarith

/-- **Signed Hermitian Gershgorin lower bound**:
`inf'_i (re (A i i) - A.offDiagRowSum i) ≤ hA.minEigenvalue`. -/
theorem IsHermitian.inf'_diag_sub_offDiagRowSum_le_minEigenvalue {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i) ≤
      hA.minEigenvalue := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let k₀ : n := e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let v := hA.eigenvectorBasis k₀
  let x : n → 𝕜 := v.ofLp
  have hv1 : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
    have hnorm : ‖v‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.norm_eq_one k₀, one_pow]
    simpa only [x, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hnorm
  have hquad : RCLike.re (star x ⬝ᵥ A *ᵥ x) = hA.minEigenvalue := by
    have heig : A *ᵥ x = (hA.eigenvalues k₀ : 𝕜) • x := by
      simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜), x] using hA.mulVec_eigenvectorBasis k₀
    have hxnorm : star x ⬝ᵥ x = 1 := by
      rw [dotProduct_comm]
      have hv : ⟪v, v⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.norm_eq_one k₀]
        simp only [map_one, one_pow]
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, x, Pi.star_def] using hv
    have hmin : hA.eigenvalues k₀ = hA.minEigenvalue := by
      dsimp only [k₀, e]
      rw [hA.eigenvalues_apply_equivOfCardEq, minEigenvalue_eq_eigenvalues₀_last]
    rw [heig, dotProduct_smul, hxnorm, smul_eq_mul, mul_one, RCLike.ofReal_re, hmin]
  let μ₀ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i)
  calc
    μ₀ = μ₀ * ∑ i : n, ‖x i‖ ^ 2 := by rw [hv1, mul_one]
    _ = ∑ i : n, μ₀ * ‖x i‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : n, (RCLike.re (A i i) - A.offDiagRowSum i) * ‖x i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le (fun j ↦ RCLike.re (A j j) - A.offDiagRowSum j) (Finset.mem_univ i))
        (sq_nonneg _)
    _ ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x) := hA.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct x
    _ = hA.minEigenvalue := hquad

/-- **Signed Hermitian Gershgorin upper bound**:
`hA.maxEigenvalue ≤ sup'_i (re (A i i) + A.offDiagRowSum i)`. -/
theorem IsHermitian.maxEigenvalue_le_sup'_diag_add_offDiagRowSum {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    hA.maxEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) := by
  have h := hA.neg.inf'_diag_sub_offDiagRowSum_le_minEigenvalue
  rw [hA.minEigenvalue_neg] at h
  have hneg : ∀ i, RCLike.re ((-A) i i) - (-A).offDiagRowSum i =
      -(RCLike.re (A i i) + A.offDiagRowSum i) := fun i ↦ by
    simp only [Matrix.neg_apply, map_neg, offDiagRowSum_def, norm_neg]; ring
  simp_rw [hneg] at h
  have hsup :
      -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ -(RCLike.re (A i i) + A.offDiagRowSum i)) := by
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ neg_le_neg ?_
      exact Finset.le_sup' (fun j ↦ RCLike.re (A j j) + A.offDiagRowSum j) hi
    · refine le_neg.mp (Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ le_neg.mp ?_)
      exact Finset.inf'_le (fun j ↦ -(RCLike.re (A j j) + A.offDiagRowSum j)) hi
  linarith [hsup]

end SignedGershgorin

/-! ### Trace Identities and Subset Schur Majorization -/

section SubsetSchur

private lemma re_trace_eq_sum_re_diag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) :
    RCLike.re A.trace = ∑ i : n, RCLike.re (A i i) := by
  simp only [trace, diag_apply, map_sum]

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real trace identity in terms of ascending eigenvalues `eigenvaluesInc`. -/
theorem IsHermitian.sum_eigenvaluesInc_eq_re_trace {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∑ k : Fin (Fintype.card n), hA.eigenvaluesInc k = RCLike.re A.trace := by
  rw [← hA.sum_eigenvalues₀_eq_re_trace]
  refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun k _ ↦ ?_
  · intro a _ b _ hab; exact Fin.rev_injective hab
  · intro b _; exact ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩
  · simp [IsHermitian.eigenvaluesInc_def]

private lemma card_compl_finset (S : Finset n) :
    Fintype.card ↥(Sᶜ : Finset n) = Fintype.card n - S.card := by
  rw [Fintype.card_coe, Finset.card_compl]

/-- **Subset Schur upper bound**: for any Hermitian matrix `A : Matrix n n 𝕜` and any subset
`S : Finset n`, the sum of diagonal real parts over `S` is at most the sum of the `S.card`
largest eigenvalues. -/
theorem IsHermitian.sum_diag_le_sum_eigenvalues₀_of_finset {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (S : Finset n) :
    ∑ i ∈ S, RCLike.re (A i i) ≤
      ∑ j : Fin S.card, hA.eigenvalues₀ (Fin.castLE (Finset.card_le_univ S) j) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let eS : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eSc : Fin (Fintype.card n - S.card) ≃ ↥(Sᶜ : Finset n) :=
    (Fintype.equivFinOfCardEq (card_compl_finset S)).symm
  let eCompl : ↥S ⊕ ↥(Sᶜ : Finset n) ≃ n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hnx : x ∉ S := Finset.mem_compl.mp hx
          simp [hnx]
      right_inv := fun x ↦ by by_cases hx : x ∈ S <;> simp [hx] }
  let σ : Fin (Fintype.card n) ≃ n :=
    ((finCongr (Nat.add_sub_of_le (Finset.card_le_univ S))).symm.trans
      finSumFinEquiv.symm).trans ((Equiv.sumCongr eS eSc).trans eCompl)
  let e : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
    (EuclideanSpace.basisFun n 𝕜).reindex σ.symm
  let c : Fin (Fintype.card n) → ℝ := fun k ↦ if k.val < S.card then 1 else 0
  have hc : Antitone c := fun a b hab ↦ by
    rw [Fin.le_def] at hab
    dsimp [c]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hschur := hT.sum_mul_re_inner_apply_self_le_sum_mul_eigenvalues finrank_euclideanSpace e hc
  have hlhs : ∑ k : Fin (Fintype.card n),
      c k * RCLike.re ⟪A.toEuclideanLin (e k), e k⟫_𝕜 = ∑ i ∈ S, RCLike.re (A i i) := by
    have hdiag_k : ∀ k, RCLike.re ⟪A.toEuclideanLin (e k), e k⟫_𝕜 = RCLike.re (A (σ k) (σ k)) := by
      intro k
      have hek : e k = EuclideanSpace.single (σ k) (1 : 𝕜) := by
        simp [e, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
      have hinner : ⟪A.toEuclideanLin (e k), e k⟫_𝕜 = star (A (σ k) (σ k)) := by
        rw [hek, EuclideanSpace.inner_eq_star_dotProduct]
        have hx : (EuclideanSpace.single (σ k) (1 : 𝕜)).ofLp = Pi.single (σ k) (1 : 𝕜) := by
          simp [EuclideanSpace.single]
        rw [toLpLin_apply, hx, mulVec_single]
        simp
      rw [hinner, RCLike.star_def, RCLike.conj_re]
    simp_rw [hdiag_k]
    have hsplit := Fin.sum_univ_add (a := S.card) (b := Fintype.card n - S.card)
      (fun k ↦ c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k) *
        RCLike.re (A (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k))
          (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k))))
    have hrew : (∑ k : Fin (Fintype.card n), c k * RCLike.re (A (σ k) (σ k))) =
        ∑ k : Fin (S.card + (Fintype.card n - S.card)),
          c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k) *
            RCLike.re (A (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k))
              (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k))) := by
      rw [← (finCongr (Nat.add_sub_of_le (Finset.card_le_univ S))).symm.sum_comp]
      rfl
    rw [hrew, hsplit]
    have hzero : ∑ i : Fin (Fintype.card n - S.card),
        c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.natAdd S.card i)) *
          RCLike.re (A (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S))
              (Fin.natAdd S.card i)))
            (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.natAdd S.card i)))) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [c]
    rw [hzero, add_zero]
    have h1 : ∀ j : Fin S.card,
        c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.castAdd _ j)) = 1 := by
      intro j; simp [c, j.isLt]
    have hsig : ∀ j : Fin S.card,
        σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.castAdd _ j)) =
            (eS j).val := by
      intro j
      simp [σ, eCompl]
    calc
      ∑ j : Fin S.card, c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.castAdd _ j)) *
          RCLike.re (A (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.castAdd _ j)))
            (σ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.castAdd _ j))))
          = ∑ j : Fin S.card, RCLike.re (A (eS j).val (eS j).val) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [h1 j, one_mul, hsig j]
      _ = ∑ x : ↥S, RCLike.re (A x.val x.val) :=
          eS.sum_comp (fun x : ↥S ↦ RCLike.re (A x.val x.val))
      _ = ∑ i ∈ S, RCLike.re (A i i) := Finset.sum_coe_sort S fun i ↦ RCLike.re (A i i)
  have hrhs : ∑ i : Fin (Fintype.card n), c i * hT.eigenvalues finrank_euclideanSpace i =
      ∑ j : Fin S.card, hA.eigenvalues₀ (Fin.castLE (Finset.card_le_univ S) j) := by
    have hev : ∀ i, hT.eigenvalues finrank_euclideanSpace i = hA.eigenvalues₀ i := fun _ ↦ rfl
    simp_rw [hev]
    have hrew : ∑ k : Fin (Fintype.card n), c k * hA.eigenvalues₀ k =
        ∑ k : Fin (S.card + (Fintype.card n - S.card)),
          c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k) *
            hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) k) := by
      rw [← (finCongr (Nat.add_sub_of_le (Finset.card_le_univ S))).symm.sum_comp]
      rfl
    rw [hrew, Fin.sum_univ_add]
    have hzero : ∑ i : Fin (Fintype.card n - S.card),
        c (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.natAdd S.card i)) *
          hA.eigenvalues₀
            (Fin.cast (Nat.add_sub_of_le (Finset.card_le_univ S)) (Fin.natAdd S.card i)) =
        0 := Finset.sum_eq_zero fun i _ ↦ by simp [c]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, j.isLt, Fin.castLE, Fin.castAdd]
  linarith

/-- **Subset Schur majorization bound (ascending eigenvalues)**: for any Hermitian matrix
`A : Matrix n n 𝕜` and any subset `S : Finset n`, the sum of the `S.card` smallest eigenvalues
is at most `∑ i ∈ S, RCLike.re (A i i)`. -/
theorem IsHermitian.sum_eigenvaluesInc_le_sum_diag_of_finset {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (S : Finset n) :
    ∑ j : Fin S.card, hA.eigenvaluesInc (Fin.castLE (Finset.card_le_univ S) j) ≤
      ∑ i ∈ S, RCLike.re (A i i) := by
  have hcomp := hA.sum_diag_le_sum_eigenvalues₀_of_finset Sᶜ
  have htr : ∑ k : Fin (Fintype.card n), hA.eigenvaluesInc k = ∑ i : n, RCLike.re (A i i) := by
    rw [hA.sum_eigenvaluesInc_eq_re_trace, re_trace_eq_sum_re_diag A]
  have hsplit_diag : ∑ i : n, RCLike.re (A i i) =
      (∑ i ∈ S, RCLike.re (A i i)) + ∑ i ∈ Sᶜ, RCLike.re (A i i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm, Finset.compl_eq_univ_sdiff]
  have hcard : S.card + (Sᶜ : Finset n).card = Fintype.card n := by
    rw [Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ S)]
  have hsplit_eig : ∑ k : Fin (Fintype.card n), hA.eigenvaluesInc k =
      (∑ j : Fin S.card, hA.eigenvaluesInc (Fin.castLE (Finset.card_le_univ S) j)) +
        ∑ j : Fin (Sᶜ : Finset n).card,
          hA.eigenvalues₀ (Fin.castLE (Finset.card_le_univ Sᶜ) j) := by
    have hrew : ∑ k : Fin (Fintype.card n), hA.eigenvaluesInc k =
        ∑ k : Fin (S.card + (Sᶜ : Finset n).card), hA.eigenvaluesInc (Fin.cast hcard k) := by
      rw [← (finCongr hcard).symm.sum_comp]
      rfl
    rw [hrew, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun j _ ↦ ?_
    · intro a _ b _ hab; exact Fin.rev_injective hab
    · intro b _; exact ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩
    · rw [IsHermitian.eigenvaluesInc_def]
      congr 1
      ext
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd, Fin.val_castLE]
      have hc := Finset.card_compl S
      have hj := j.isLt
      omega
  linarith

/-- **Schur majorization prefix inequality** for ascending eigenvalues on `Fin n`: for any
`r ≤ n` and Hermitian `A : Matrix (Fin n) (Fin n) 𝕜`,
`∑ j : Fin r, hA.eigenvaluesInc ⟨j.1, _⟩ ≤ ∑ j : Fin r, RCLike.re (A ⟨j.1, _⟩ ⟨j.1, _⟩)`. -/
theorem IsHermitian.sum_eigenvaluesInc_prefix_le_sum_diag {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) {r : ℕ} (hr : r ≤ m) :
    ∑ j : Fin r, hA.eigenvaluesInc ⟨j.val, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ j : Fin r, RCLike.re (A ⟨j.val, by omega⟩ ⟨j.val, by omega⟩) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.val < r)
  have hScard : S.card = r := by
    have hbij : S = Finset.image (Fin.castLE hr) Finset.univ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hr), Finset.card_fin]
  have hsub := hA.sum_eigenvaluesInc_le_sum_diag_of_finset S
  have hlhs : ∑ j : Fin S.card, hA.eigenvaluesInc (Fin.castLE (Finset.card_le_univ S) j) =
      ∑ j : Fin r, hA.eigenvaluesInc ⟨j.val, by rw [Fintype.card_fin]; omega⟩ := by
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hScard j) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ fun j _ ↦ ?_
    · intro a _ b _ hab; exact Fin.cast_injective hScard hab
    · intro b _; exact ⟨Fin.cast hScard.symm b, Finset.mem_univ _, Fin.ext rfl⟩
    · congr 1
  have hrhs : ∑ i ∈ S, RCLike.re (A i i) =
      ∑ j : Fin r, RCLike.re (A ⟨j.val, by omega⟩ ⟨j.val, by omega⟩) := by
    have hbij : S = Finset.image (Fin.castLE hr) Finset.univ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hr hab)]
    rfl
  linarith

end SubsetSchur

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Variance equality attainment witness (`Fin 2 × Fin 2` complex Hermitian)**:
`A = Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]` has `minEigenvalue = 1`,
`maxEigenvalue = 3`, `offDiagSqSum 0 = 1`, and attains both sides of the scalar Bhatia–Davis
inequality at `diagFunctional 0`. -/
theorem bhatiaDavis_complex_fin_two_attainment_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]
    ∃ hA : A.IsHermitian,
      hA.minEigenvalue = 1 ∧ hA.maxEigenvalue = 3 ∧
      RCLike.re ((PositiveLinearMap.diagFunctional (𝕜 := ℂ) 0) (A ^ 2)) -
        (RCLike.re ((PositiveLinearMap.diagFunctional (𝕜 := ℂ) 0) A)) ^ 2 = 1 ∧
      (hA.maxEigenvalue - RCLike.re (A 0 0)) * (RCLike.re (A 0 0) - hA.minEigenvalue) = 1 ∧
      ((hA.maxEigenvalue - hA.minEigenvalue) / 2) ^ 2 = 1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have htr : RCLike.re A.trace = 4 := by
    simp only [A, trace_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdet : RCLike.re A.det = 3 := by
    simp only [A, det_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.I_sq]
  have hdisc : (RCLike.re A.trace) ^ 2 - 4 * RCLike.re A.det = 2 ^ 2 := by
    rw [htr, hdet]; norm_num
  have hmin : hA.minEigenvalue = 1 := by
    rw [hA.minEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num), htr]; norm_num
  have hmax : hA.maxEigenvalue = 3 := by
    rw [hA.maxEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num), htr]; norm_num
  have hvar : RCLike.re ((PositiveLinearMap.diagFunctional (𝕜 := ℂ) 0) (A ^ 2)) -
      (RCLike.re ((PositiveLinearMap.diagFunctional (𝕜 := ℂ) 0) A)) ^ 2 = 1 := by
    rw [PositiveLinearMap.diagFunctional_sq_sub_sq hA 0, offDiagSqSum_def]
    simp [A]
  have hre0 : RCLike.re (A 0 0) = 2 := by simp [A]
  exact ⟨hA, hmin, hmax, hvar, by rw [hmin, hmax, hre0]; norm_num, by rw [hmin, hmax]; norm_num⟩

/-- **Signed vs. modulus Gershgorin separation witness (`Fin 2 × Fin 2` real diagonal)**:
on `B = diagonal ![(-3 : ℝ), -1]`, signed Gershgorin recovers `λ_max(B) = -1` exactly, strictly
improving the modulus bound `sup'_i (|B i i| + B.offDiagRowSum i) = 3`. -/
theorem hermitian_gershgorin_neg_diag_separation_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-3 : ℝ), -1]
    ∃ hB : B.IsHermitian,
      hB.maxEigenvalue = -1 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (B i i) + B.offDiagRowSum i) = -1 ∧
      (-1 : ℝ) <
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖B i i‖ + B.offDiagRowSum i) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-3 : ℝ), -1]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have htr : RCLike.re B.trace = -4 := by
    simp only [B, trace_fin_two, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.re_to_real]
    norm_num
  have hdet : RCLike.re B.det = 3 := by
    simp only [B, det_fin_two, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, mul_zero, sub_zero,
      RCLike.re_to_real]
    norm_num
  have hdisc : (RCLike.re B.trace) ^ 2 - 4 * RCLike.re B.det = 2 ^ 2 := by
    rw [htr, hdet]; norm_num
  have hmax : hB.maxEigenvalue = -1 := by
    rw [hB.maxEigenvalue_fin_two, hdisc, Real.sqrt_sq (by norm_num), htr]; norm_num
  have hoff : ∀ i : Fin 2, B.offDiagRowSum i = 0 := fun i ↦ by
    rw [offDiagRowSum_def]
    fin_cases i <;> simp [B]
  have hsigned : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ RCLike.re (B i i) + B.offDiagRowSum i) = -1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [hoff i, add_zero]
      fin_cases i <;> norm_num [B]
    · exact le_trans (by norm_num [B, hoff 1])
        (Finset.le_sup' (fun i ↦ RCLike.re (B i i) + B.offDiagRowSum i)
          (Finset.mem_univ (1 : Fin 2)))
  have hmod : (-1 : ℝ) <
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖B i i‖ + B.offDiagRowSum i) := by
    refine lt_of_lt_of_le (by norm_num [B, hoff 0])
      (Finset.le_sup' (fun i ↦ ‖B i i‖ + B.offDiagRowSum i) (Finset.mem_univ (0 : Fin 2)))
  exact ⟨hB, hmax, hsigned, hmod⟩

end Witnesses

end Matrix
