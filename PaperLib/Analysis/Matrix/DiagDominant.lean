module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.NumericalRange
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-!
# Diagonal Dominance Definiteness, Conditioning, Spectral Similarity, and Kronecker Positivity

For finite square matrices over real and `RCLike` scalar fields (`ℝ` and `ℂ`), this module
develops analytic consequences of strict diagonal dominance, positive Hermitian parts, generalized
Rayleigh enclosures for `A⁻¹ * B`, and Kronecker/block-diagonal Loewner and fractional-power
identities:

1. **Strict diagonal dominance and Lévy–Desplanques nonsingularity**: positive definiteness of
   strictly diagonally dominant Hermitian matrices (`IsHermitian.posDef_of_diag_gt_sum_norm`,
   `IsHermitian.posDef_of_diag_gt_sum_abs`, `IsSymm.posDef_of_diag_gt_sum_abs`), nonsingularity
   (`isUnit_of_diag_gt_sum_norm`, `isUnit_of_diag_gt_sum_col_norm`), and Loewner bounds.
2. **Positive Hermitian/symmetric part invertibility**: `posDef_add_conjTranspose_isUnit`,
   `posDef_add_transpose_isUnit`, and Euclidean coercivity from `2δ • 1 ≤ A + Aᴴ`.
3. **Conditioning and spectral similarity for `A⁻¹ * B`**: identification of `l2CondNumber` with
   `spectralCond`, `M.l2CondNumber = √(κ₂(M * Mᵀ))`, Loewner sandwich condition-number bound,
   symmetric similarity via `CFC.sqrt A`, and bidirectional Rayleigh/Loewner/spectral enclosures.
4. **Kronecker Loewner monotonicity, fractional powers, and block-diagonal positivity**:
   `PosSemidef.kronecker_mono_right`, `PosSemidef.kronecker_mono_left`,
   `PosDef.cfc_rpow_kronecker_one`, `PosDef.cfc_rpow_one_kronecker`, `PosDef.cfc_rpow_kronecker`,
   and `PosDef.posDef_blockDiagonal_iff`.
5. **Concrete `Fin 2` non-vacuity and sharpness witnesses**.

## Main declarations

- `Matrix.IsHermitian.posDef_of_diag_gt_sum_norm`, `Matrix.IsHermitian.posDef_of_diag_gt_sum_abs`,
  `Matrix.IsSymm.posDef_of_diag_gt_sum_abs`, `Matrix.isUnit_of_diag_gt_sum_norm`,
  `Matrix.isUnit_of_diag_gt_sum_col_norm`, `Matrix.IsHermitian.smul_one_le_of_diag_sub_sum_ge`,
  `Matrix.IsHermitian.le_smul_one_of_diag_add_sum_le`, `Matrix.posDef_add_conjTranspose_isUnit`,
  `Matrix.posDef_add_transpose_isUnit`,
  `Matrix.norm_toEuclideanLin_ge_of_smul_one_le_add_conjTranspose`.
- `Matrix.posDef_mul_transpose_self`, `Matrix.PosDef.l2CondNumber_eq_spectralCond_of_fintype`,
  `Matrix.PosDef.l2CondNumber_eq_sqrt_spectralCond_mul_transpose`,
  `Matrix.PosDef.l2CondNumber_le_of_mul_transpose_sandwich`, `Matrix.PosDef.sim_inv_mul_eq`,
  `Matrix.PosDef.spectrum_inv_mul_eq_spectrum_inv_sqrt`,
  `Matrix.PosDef.spectrum_inv_mul_complex_eq_ofReal_image`,
  `Matrix.PosDef.spectrum_inv_mul_real_subset_Ioo`,
  `Matrix.PosDef.spectrum_inv_mul_real_subset_Icc`,
  `Matrix.PosDef.spectrum_inv_mul_complex_subset_Ioo`,
  `Matrix.PosDef.spectrum_inv_mul_complex_subset_Icc`,
  `Matrix.PosDef.loewner_sandwich_of_spectrum_inv_mul_subset_Ioo`,
  `Matrix.PosDef.loewner_sandwich_of_spectrum_inv_mul_subset_Icc`,
  `Matrix.PosDef.posDef_sub_smul_and_smul_sub_of_spectrum_inv_mul_subset_Ioo`,
  `Matrix.PosDef.rayleigh_sandwich_of_spectrum_inv_mul_subset_Ioo`,
  `Matrix.PosDef.rayleigh_sandwich_of_spectrum_inv_mul_subset_Icc`,
  `Matrix.PosDef.spectrum_inv_mul_real_subset_Ioo_iff`,
  `Matrix.PosDef.spectrum_inv_mul_real_subset_Icc_iff`.
- `Matrix.PosSemidef.kronecker_mono_right`, `Matrix.PosSemidef.kronecker_mono_left`,
  `Matrix.PosSemidef.kronecker_le_kronecker`, `Matrix.PosSemidef.cfc_rpow_kronecker_one`,
  `Matrix.PosSemidef.cfc_rpow_one_kronecker`, `Matrix.PosDef.cfc_rpow_kronecker_one`,
  `Matrix.PosDef.cfc_rpow_one_kronecker`, `Matrix.PosDef.cfc_rpow_kronecker`,
  `Matrix.PosDef.posDef_blockDiagonal_iff`, `Matrix.PosSemidef.posSemidef_blockDiagonal_iff`.
- `Matrix.diagDominant_posDef_and_nonHermitian_witness_fin_two`,
  `Matrix.posDef_add_transpose_witness_fin_two`,
  `Matrix.l2CondNumber_mul_transpose_sharp_witness_fin_two`,
  `Matrix.spectrum_inv_mul_loewner_witness_fin_two`,
  `Matrix.kronecker_blockDiagonal_witness_fin_two`.

## Formalization notes

None.

## References

* Xuelei Lin, Jiamei Dong, Sean Hon, *A single-sided all-at-once preconditioning for linear
  system from a non-local evolutionary equation with weakly singular kernels*, arXiv:2404.13974
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### 1. Strict Diagonal Dominance and Lévy–Desplanques Nonsingularity -/

section DiagDominant

variable {𝕜 ι : Type*} [RCLike 𝕜]

private lemma norm_diag_eq_re_of_isHermitian_of_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {i : ι} (hi : 0 ≤ RCLike.re (A i i)) : ‖A i i‖ = RCLike.re (A i i) := by
  have hreal : A i i = ((RCLike.re (A i i) : ℝ) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (hA.apply i i)).symm
  rw [hreal, RCLike.norm_of_nonneg hi, RCLike.ofReal_re]

private lemma isHermitian_real_smul_one [DecidableEq ι] (c : ℝ) :
    (c • (1 : Matrix ι ι 𝕜)).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact IsHermitian.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, eq_comm]

variable [Fintype ι] [DecidableEq ι]

/-- **Hermitian strict diagonal dominance (`[RCLike 𝕜]`)**: if `A` is Hermitian and
`∑ j ≠ i, ‖A i j‖ < RCLike.re (A i i)` for all `i`, then `A` is positive definite. -/
theorem IsHermitian.posDef_of_diag_gt_sum_norm {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < RCLike.re (A i i)) : A.PosDef := by
  have hdiag : ∀ i, 0 ≤ RCLike.re (A i i) := fun i ↦
    ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans_lt (hdom i)).le
  have hstrict : A.IsStrictlyRowDiagDominant := fun i ↦ by
    rw [offDiagRowSum_def, norm_diag_eq_re_of_isHermitian_of_nonneg hA (hdiag i)]
    exact hdom i
  exact hA.posDef_of_isStrictlyRowDiagDominant hdiag hstrict

/-- **Real symmetric strict diagonal dominance**: if `A : Matrix ι ι ℝ` is Hermitian (symmetric)
and `∑ j ≠ i, |A i j| < A i i` for all `i`, then `A` is positive definite. -/
theorem IsHermitian.posDef_of_diag_gt_sum_abs {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) : A.PosDef :=
  hA.posDef_of_diag_gt_sum_norm (by simpa only [Real.norm_eq_abs, RCLike.re_to_real] using hdom)

/-- **Real symmetric strict diagonal dominance (`IsSymm` form)**: if `A : Matrix ι ι ℝ` is
symmetric and `∑ j ≠ i, |A i j| < A i i` for all `i`, then `A` is positive definite. -/
theorem IsSymm.posDef_of_diag_gt_sum_abs {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) : A.PosDef :=
  (isHermitian_iff_isSymm.mpr hA).posDef_of_diag_gt_sum_abs hdom

/-- **Lévy–Desplanques nonsingularity theorem (row form)**: any square matrix `A : Matrix ι ι 𝕜`
over `[RCLike 𝕜]` satisfying `∑ j ≠ i, ‖A i j‖ < ‖A i i‖` for all `i` is invertible (`IsUnit A`).
-/
theorem isUnit_of_diag_gt_sum_norm {A : Matrix ι ι 𝕜}
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) : IsUnit A :=
  IsStrictlyRowDiagDominant.isUnit (fun i ↦ by simpa only [offDiagRowSum_def] using hdom i)

/-- **Lévy–Desplanques nonsingularity theorem (column form)**: any square matrix `A : Matrix ι ι 𝕜`
over `[RCLike 𝕜]` satisfying `∑ i ≠ j, ‖A i j‖ < ‖A j j‖` for all `j` is invertible (`IsUnit A`).
-/
theorem isUnit_of_diag_gt_sum_col_norm {A : Matrix ι ι 𝕜}
    (hdom : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ < ‖A j j‖) : IsUnit A :=
  IsStrictlyColDiagDominant.isUnit (fun j ↦ by simpa only [offDiagColSum_def] using hdom j)

/-- **Quantitative Loewner lower bound from diagonal dominance**: if `A` is Hermitian and
`δ ≤ RCLike.re (A i i) - ∑ j ≠ i, ‖A i j‖` for all `i`, then `δ • 1 ≤ A`. -/
theorem IsHermitian.smul_one_le_of_diag_sub_sum_ge {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {δ : ℝ} (hδ : ∀ i, δ ≤ RCLike.re (A i i) - ∑ j ∈ Finset.univ.erase i, ‖A i j‖) :
    δ • (1 : Matrix ι ι 𝕜) ≤ A := by
  rw [Matrix.le_iff]
  have hH : (A - δ • (1 : Matrix ι ι 𝕜)).IsHermitian := hA.sub (isHermitian_real_smul_one δ)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ RCLike.nonneg_iff.mpr
    ⟨?_, RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)⟩
  have hquad := hA.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct x
  have hdiff : star x ⬝ᵥ (A - δ • (1 : Matrix ι ι 𝕜)) *ᵥ x =
      star x ⬝ᵥ A *ᵥ x - ((δ : 𝕜) * (star x ⬝ᵥ x)) := by
    rw [sub_mulVec, dotProduct_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec,
      one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm_sq : RCLike.re ((δ : 𝕜) * (star x ⬝ᵥ x)) = δ * ∑ i : ι, ‖x i‖ ^ 2 := by
    have hdot : star x ⬝ᵥ x = ((∑ i : ι, ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
        RCLike.ofReal_pow]
    rw [hdot, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [hdiff, map_sub, hnorm_sq, sub_nonneg, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (by simpa only [offDiagRowSum_def] using hδ i) (sq_nonneg _)).trans hquad

/-- **Quantitative Loewner upper bound from diagonal dominance**: if `A` is Hermitian and
`RCLike.re (A i i) + ∑ j ≠ i, ‖A i j‖ ≤ M` for all `i`, then `A ≤ M • 1`. -/
theorem IsHermitian.le_smul_one_of_diag_add_sum_le {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {M : ℝ} (hM : ∀ i, RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ M) :
    A ≤ M • (1 : Matrix ι ι 𝕜) := by
  have hneg := hA.neg.smul_one_le_of_diag_sub_sum_ge (δ := -M) fun i ↦ by
    simp only [Matrix.neg_apply, map_neg, norm_neg]; linarith [hM i]
  simpa only [neg_smul, neg_le_neg_iff] using hneg

end DiagDominant

/-! ### 2. Positive Hermitian/Symmetric Part Invertibility -/

section AccretiveInvertibility

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Positive Hermitian part invertibility (`[RCLike 𝕜]`)**: if `A + Aᴴ` is positive definite,
then `A` is invertible (`IsUnit A`). -/
theorem posDef_add_conjTranspose_isUnit {A : Matrix ι ι 𝕜} (hA : (A + Aᴴ).PosDef) : IsUnit A :=
  (isStrictlyAccretive_iff_posDef_add_conjTranspose.mpr hA).isUnit

/-- **Positive symmetric part invertibility (`ℝ`)**: if `A + Aᵀ` is positive definite, then `A`
is invertible (`IsUnit A`). -/
theorem posDef_add_transpose_isUnit {A : Matrix ι ι ℝ} (hA : (A + Aᵀ).PosDef) : IsUnit A :=
  posDef_add_conjTranspose_isUnit (by simpa only [conjTranspose_eq_transpose_of_trivial] using hA)

/-- **Quantitative Euclidean coercivity from a lower bound on the Hermitian part**: if
`(2 * δ) • 1 ≤ A + Aᴴ`, then `δ * ‖x‖ ≤ ‖A.toEuclideanLin x‖` for all `x : EuclideanSpace 𝕜 ι`.
-/
theorem norm_toEuclideanLin_ge_of_smul_one_le_add_conjTranspose {A : Matrix ι ι 𝕜} {δ : ℝ}
    (hlo : (2 * δ) • (1 : Matrix ι ι 𝕜) ≤ A + Aᴴ) (x : EuclideanSpace 𝕜 ι) :
    δ * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  have hq : 0 ≤ RCLike.re (star x.ofLp ⬝ᵥ ((A + Aᴴ - (2 * δ) • (1 : Matrix ι ι 𝕜)) *ᵥ x.ofLp)) :=
    (RCLike.nonneg_iff.mp ((Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg x.ofLp)).1
  have hinner : ⟪x, A.toEuclideanLin x⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hid : star x.ofLp ⬝ᵥ ((A + Aᴴ) *ᵥ x.ofLp) =
      ((2 * RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 : ℝ) : 𝕜) := by
    have hinner_adj : star x.ofLp ⬝ᵥ Aᴴ *ᵥ x.ofLp = star ⟪x, A.toEuclideanLin x⟫_𝕜 := by
      calc star x.ofLp ⬝ᵥ Aᴴ *ᵥ x.ofLp = (star x.ofLp ᵥ* Aᴴ) ⬝ᵥ x.ofLp := dotProduct_mulVec _ _ _
        _ = star (A *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by rw [← star_mulVec]
        _ = star (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp) := by simp [dotProduct, mul_comm]
        _ = star ⟪x, A.toEuclideanLin x⟫_𝕜 := by rw [hinner]
    rw [add_mulVec, dotProduct_add, hinner_adj, ← hinner, RCLike.star_def, RCLike.add_conj]
    push_cast; ring
  have hnorm_sq : star x.ofLp ⬝ᵥ (((2 * δ) • (1 : Matrix ι ι 𝕜)) *ᵥ x.ofLp) =
      (((2 * δ) * ‖x‖ ^ 2 : ℝ) : 𝕜) := by
    have hxx : star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_pow]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, hxx, ← RCLike.ofReal_mul]
  rw [sub_mulVec, dotProduct_sub, hid, hnorm_sq, map_sub, RCLike.ofReal_re, RCLike.ofReal_re] at hq
  have hre : δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by linarith
  have hcs : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ ‖x‖ * ‖A.toEuclideanLin x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm x (A.toEuclideanLin x))
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [← hx0]
  · nlinarith

end AccretiveInvertibility

/-! ### 3. Conditioning and Spectral Similarity for `A⁻¹ * B` -/

section ConditioningAndSpectralSimilarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma minEigenvalue_of_isEmpty [IsEmpty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    hA.minEigenvalue = 0 := by
  rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

private lemma isSymm_minEigenvalue_eq_isHermitian [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : hA.isSymm.minEigenvalue = hA.minEigenvalue := by
  rw [IsSymm.minEigenvalue_def, hA.minEigenvalue_eq_sInf_range]
  congr 2

private lemma isSymm_maxEigenvalue_eq_isHermitian [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : hA.isSymm.maxEigenvalue = hA.maxEigenvalue := by
  rw [IsSymm.maxEigenvalue_def, hA.maxEigenvalue_eq_sSup_range]
  congr 2

/-- For any invertible real square matrix `M`, its Gram matrix `M * Mᵀ` is positive definite. -/
theorem posDef_mul_transpose_self {M : Matrix ι ι ℝ} (hM : IsUnit M) : (M * Mᵀ).PosDef := by
  have hMt : IsUnit Mᵀ := (isUnit_iff_isUnit_det Mᵀ).mpr
    (by rw [det_transpose]; exact (isUnit_iff_isUnit_det M).mp hM)
  have h := (PosDef.one (n := ι) (R := ℝ)).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hMt)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one] using h

/-- For a real symmetric positive definite matrix `P`, its Euclidean condition number
`P.l2CondNumber` equals its spectral condition number `hP.spectralCond`. -/
theorem PosDef.l2CondNumber_eq_spectralCond_of_fintype {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    P.l2CondNumber = hP.spectralCond := by
  open scoped Matrix.Norms.L2Operator in
  by_cases hne : Nonempty ι
  · rw [l2CondNumber_def, hP.l2_opNorm_mul_l2_opNorm_inv, PosDef.spectralCond_def,
      isSymm_maxEigenvalue_eq_isHermitian hP.isHermitian,
      isSymm_minEigenvalue_eq_isHermitian hP.isHermitian]
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    have hP0 : P = 0 := Subsingleton.elim P 0; subst hP0
    rw [l2CondNumber_zero, PosDef.spectralCond_def, minEigenvalue_of_isEmpty, div_zero]

/-- **Gram square-root conditioning formula**: for any invertible real square matrix `M`,
`M.l2CondNumber = Real.sqrt (posDef_mul_transpose_self hM).spectralCond`. -/
theorem PosDef.l2CondNumber_eq_sqrt_spectralCond_mul_transpose {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    M.l2CondNumber = Real.sqrt (posDef_mul_transpose_self hM).spectralCond := by
  rw [← (posDef_mul_transpose_self hM).l2CondNumber_eq_spectralCond_of_fintype,
    l2CondNumber_mul_transpose_self, Real.sqrt_sq (l2CondNumber_nonneg M)]

/-- **Loewner sandwich condition-number bound**: if `M : Matrix ι ι ℝ` is invertible, `0 < α`, and
`α • 1 ≤ M * Mᵀ ≤ β • 1`, then `M.l2CondNumber ≤ Real.sqrt (β / α)`. -/
theorem PosDef.l2CondNumber_le_of_mul_transpose_sandwich {M : Matrix ι ι ℝ} (hM : IsUnit M)
    {α β : ℝ} (hα : 0 < α) (hlo : α • (1 : Matrix ι ι ℝ) ≤ M * Mᵀ)
    (hhi : M * Mᵀ ≤ β • (1 : Matrix ι ι ℝ)) : M.l2CondNumber ≤ Real.sqrt (β / α) := by
  by_cases hne : Nonempty ι
  · rw [PosDef.l2CondNumber_eq_sqrt_spectralCond_mul_transpose hM]
    refine Real.sqrt_le_sqrt
      ((posDef_mul_transpose_self hM).spectralCond_le_of_rayleigh_bounds hα
        (fun c ↦ ?_) (fun c ↦ ?_))
    · have hq := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg c
      rwa [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hq
    · have hq := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c
      rwa [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hq
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    have hM0 : M = 0 := Subsingleton.elim M 0; subst hM0
    rw [l2CondNumber_zero]; exact Real.sqrt_nonneg _

section SimilarityAndSpectrum

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Symmetric similarity of `A⁻¹ * B` via `CFC.sqrt A`**: when `A.PosDef`,
`CFC.sqrt A * (A⁻¹ * B) * (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem PosDef.sim_inv_mul_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) (B : Matrix ι ι 𝕜) :
    CFC.sqrt A * (A⁻¹ * B) * (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
  set S : Matrix ι ι 𝕜 := CFC.sqrt A
  have hS_det : IsUnit S.det :=
    (isUnit_iff_isUnit_det S).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hA_inv : A⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  calc S * (A⁻¹ * B) * S⁻¹ = S * (S⁻¹ * S⁻¹ * B) * S⁻¹ := by rw [hA_inv]
    _ = (S * S⁻¹) * (S⁻¹ * B * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * B * S⁻¹ := by rw [mul_nonsing_inv S hS_det, Matrix.one_mul]

private lemma spectrum_conj_eq {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    {U : Matrix ι ι 𝕜} (hU : IsUnit U) (X : Matrix ι ι 𝕜) :
    spectrum R (U * X * U⁻¹) = spectrum R X := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  let e : Matrix ι ι 𝕜 ≃ₐ[R] Matrix ι ι 𝕜 :=
    { toFun := fun M ↦ U * M * U⁻¹
      invFun := fun M ↦ U⁻¹ * M * U
      left_inv := fun M ↦ by
        simp only [Matrix.mul_assoc]; rw [nonsing_inv_mul U hdet, Matrix.mul_one,
          ← Matrix.mul_assoc, nonsing_inv_mul U hdet, Matrix.one_mul]
      right_inv := fun M ↦ by
        simp only [Matrix.mul_assoc]; rw [mul_nonsing_inv U hdet, Matrix.mul_one,
          ← Matrix.mul_assoc, mul_nonsing_inv U hdet, Matrix.one_mul]
      map_mul' := fun M N ↦ by
        rw [show U * (M * N) * U⁻¹ = U * M * (U⁻¹ * U) * N * U⁻¹ by
          rw [nonsing_inv_mul U hdet, Matrix.mul_one, Matrix.mul_assoc U M N]]
        simp only [Matrix.mul_assoc]
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M ↦ by rw [mul_smul_comm, smul_mul_assoc] }
  exact AlgEquiv.spectrum_eq e X

/-- **Spectrum invariance under symmetrization of `A⁻¹ * B`**: for `A.PosDef` and any `B`,
`spectrum R (A⁻¹ * B) = spectrum R ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)` for `R = ℝ` or `𝕜`. -/
theorem PosDef.spectrum_inv_mul_eq_spectrum_inv_sqrt (R : Type*) [CommSemiring R] [Algebra R 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) (B : Matrix ι ι 𝕜) :
    spectrum R (A⁻¹ * B) = spectrum R ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
  rw [← hA.sim_inv_mul_eq B]
  exact (spectrum_conj_eq (R := R) (hA.isStrictlyPositive.isUnit_cfcSqrt A) (A⁻¹ * B)).symm

end SimilarityAndSpectrum

section RealSpectrumAndLoewner

private lemma isUnit_map_ofReal_iff (X : Matrix ι ι ℝ) :
    IsUnit (X.map Complex.ofReal) ↔ IsUnit X := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det,
    show X.map Complex.ofReal = (Complex.ofRealHom.mapMatrix) X from rfl,
    ← RingHom.map_det Complex.ofRealHom X]
  simp [isUnit_iff_ne_zero]

private lemma mem_spectrum_complex_ofReal_iff (X : Matrix ι ι ℝ) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ (X.map Complex.ofReal) ↔ r ∈ spectrum ℝ X := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← not_iff_not]
  have hmap : (r : ℂ) • (1 : Matrix ι ι ℂ) - X.map Complex.ofReal =
      (r • (1 : Matrix ι ι ℝ) - X).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, isUnit_map_ofReal_iff]

/-- **Complexification spectrum of `A⁻¹ * B`**: when `A : Matrix ι ι ℝ` is positive definite and
`B : Matrix ι ι ℝ` is symmetric, every complex eigenvalue of `(A⁻¹ * B).map Complex.ofReal` is real
and `spectrum ℂ ((A⁻¹ * B).map Complex.ofReal) = Complex.ofReal '' spectrum ℝ (A⁻¹ * B)`. -/
theorem PosDef.spectrum_inv_mul_complex_eq_ofReal_image {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) :
    spectrum ℂ ((A⁻¹ * B).map Complex.ofReal) = Complex.ofReal '' spectrum ℝ (A⁻¹ * B) := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  let M : Matrix ι ι ℝ := S⁻¹ * B * S⁻¹
  have hM : M.IsHermitian := isHermitian_inv_sqrt_mul_mul_inv_sqrt A (isHermitian_iff_isSymm.mpr hB)
  have hMC : (M.map Complex.ofReal).IsHermitian :=
    IsHermitian.ext fun i j ↦ by simpa using congrArg Complex.ofReal (hM.apply i j)
  have hS_unit : IsUnit (S.map Complex.ofReal) :=
    (isUnit_map_ofReal_iff S).mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsimC : (S.map Complex.ofReal) * ((A⁻¹ * B).map Complex.ofReal) *
      (S.map Complex.ofReal)⁻¹ = M.map Complex.ofReal := by
    have hmap_mul (X Y : Matrix ι ι ℝ) :
        (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    have hS_inv : (S.map Complex.ofReal)⁻¹ = S⁻¹.map Complex.ofReal := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← hmap_mul, mul_nonsing_inv S
        ((isUnit_iff_isUnit_det S).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hS_inv, ← hmap_mul, ← hmap_mul, hA.sim_inv_mul_eq B]
  have hspec_eq :
      spectrum ℂ ((A⁻¹ * B).map Complex.ofReal) = spectrum ℂ (M.map Complex.ofReal) := by
    rw [← hsimC]; exact (spectrum_conj_eq (R := ℂ) hS_unit _).symm
  ext z
  refine ⟨fun hz ↦ ?_, fun ⟨r, hr, hz⟩ ↦ hz ▸ (mem_spectrum_complex_ofReal_iff _ r).mpr hr⟩
  have hzM : z ∈ spectrum ℂ (M.map Complex.ofReal) := hspec_eq ▸ hz
  rw [hMC.spectrum_eq_image_range] at hzM
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hzM
  exact ⟨hMC.eigenvalues i, (mem_spectrum_complex_ofReal_iff _ _).mp hz, rfl⟩

private lemma spectrum_inv_mul_real_mem_of_rayleigh {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (A⁻¹ * B)) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ 0 < x ⬝ᵥ A *ᵥ x ∧ x ⬝ᵥ B *ᵥ x = μ * (x ⬝ᵥ A *ᵥ x) := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  let M : Matrix ι ι ℝ := S⁻¹ * B * S⁻¹
  have hM : M.IsHermitian := isHermitian_inv_sqrt_mul_mul_inv_sqrt A (isHermitian_iff_isSymm.mpr hB)
  have hμM : μ ∈ spectrum ℝ M := (hA.spectrum_inv_mul_eq_spectrum_inv_sqrt ℝ B) ▸ hμ
  rw [hM.spectrum_real_eq_range_eigenvalues] at hμM
  obtain ⟨i, rfl⟩ := hμM
  let v : ι → ℝ := (hM.eigenvectorBasis i : ι → ℝ)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm1 := hM.eigenvectorBasis.norm_eq_one i
    have hv0 : hM.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
    rw [hv0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
  have hS_unit : IsUnit S := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv_tr : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_inv_sqrt A).eq
  let x : ι → ℝ := S⁻¹ *ᵥ v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne ((mulVec_injective_iff_isUnit.mpr
    (isUnit_nonsing_inv_iff.mpr hS_unit)) (h0.trans (mulVec_zero _).symm))
  have hx_vec : x = v ᵥ* S⁻¹ := by simpa only [hS_inv_tr] using mulVec_transpose S⁻¹ v
  have hA_eq : x ⬝ᵥ A *ᵥ x = v ⬝ᵥ v := by
    calc x ⬝ᵥ A *ᵥ x = (v ᵥ* S⁻¹) ⬝ᵥ ((S * S) *ᵥ (S⁻¹ *ᵥ v)) := by
          rw [← hx_vec, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      _ = v ⬝ᵥ ((S⁻¹ * (S * S) * S⁻¹) *ᵥ v) := by
          rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = v ⬝ᵥ v := by
          rw [show S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) by simp only [Matrix.mul_assoc],
            nonsing_inv_mul S hS_det, mul_nonsing_inv S hS_det, Matrix.mul_one, one_mulVec]
  have hB_eq : x ⬝ᵥ B *ᵥ x = v ⬝ᵥ (M *ᵥ v) := by
    calc x ⬝ᵥ B *ᵥ x = (v ᵥ* S⁻¹) ⬝ᵥ (B *ᵥ (S⁻¹ *ᵥ v)) := by nth_rw 1 [hx_vec]
      _ = v ⬝ᵥ (M *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  exact ⟨x, hx_ne, by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx_ne,
    by rw [hB_eq, hA_eq, hM.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]⟩

/-- **Generalized open-interval spectral enclosure for `A⁻¹ * B` over `ℝ`**: if `A.PosDef`,
`B.IsSymm`, and `a * (x ⬝ᵥ A *ᵥ x) < x ⬝ᵥ B *ᵥ x < b * (x ⬝ᵥ A *ᵥ x)` for every `x ≠ 0`, then
`spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b`. -/
theorem PosDef.spectrum_inv_mul_real_subset_Ioo {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) {a b : ℝ} (hray : ∀ x : ι → ℝ,
      x ≠ 0 → a * (x ⬝ᵥ A *ᵥ x) < x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x < b * (x ⬝ᵥ A *ᵥ x)) :
    spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b := fun μ hμ ↦ by
  obtain ⟨x, hx_ne, hxAx, hxBx⟩ := spectrum_inv_mul_real_mem_of_rayleigh hA hB hμ
  obtain ⟨hlo, hhi⟩ := hray x hx_ne
  rw [hxBx] at hlo hhi
  exact ⟨lt_of_mul_lt_mul_right hlo hxAx.le, lt_of_mul_lt_mul_right hhi hxAx.le⟩

/-- **Generalized closed-interval spectral enclosure for `A⁻¹ * B` over `ℝ`**: if `A.PosDef`,
`B.IsSymm`, and `a * (x ⬝ᵥ A *ᵥ x) ≤ x ⬝ᵥ B *ᵥ x ≤ b * (x ⬝ᵥ A *ᵥ x)` for every `x ≠ 0`, then
`spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b`. -/
theorem PosDef.spectrum_inv_mul_real_subset_Icc {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) {a b : ℝ} (hray : ∀ x : ι → ℝ,
      x ≠ 0 → a * (x ⬝ᵥ A *ᵥ x) ≤ x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x ≤ b * (x ⬝ᵥ A *ᵥ x)) :
    spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b := fun μ hμ ↦ by
  obtain ⟨x, hx_ne, hxAx, hxBx⟩ := spectrum_inv_mul_real_mem_of_rayleigh hA hB hμ
  obtain ⟨hlo, hhi⟩ := hray x hx_ne
  rw [hxBx] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hxAx, le_of_mul_le_mul_right hhi hxAx⟩

/-- **Generalized open-interval complex spectrum enclosure for `(A⁻¹ * B).map Complex.ofReal`**.
-/
theorem PosDef.spectrum_inv_mul_complex_subset_Ioo {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) {a b : ℝ} (hray : ∀ x : ι → ℝ,
      x ≠ 0 → a * (x ⬝ᵥ A *ᵥ x) < x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x < b * (x ⬝ᵥ A *ᵥ x)) :
    spectrum ℂ ((A⁻¹ * B).map Complex.ofReal) ⊆ Complex.ofReal '' Set.Ioo a b := by
  rw [hA.spectrum_inv_mul_complex_eq_ofReal_image hB]
  exact Set.image_mono (hA.spectrum_inv_mul_real_subset_Ioo hB hray)

/-- **Generalized closed-interval complex spectrum enclosure for `(A⁻¹ * B).map Complex.ofReal`**.
-/
theorem PosDef.spectrum_inv_mul_complex_subset_Icc {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) {a b : ℝ} (hray : ∀ x : ι → ℝ,
      x ≠ 0 → a * (x ⬝ᵥ A *ᵥ x) ≤ x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x ≤ b * (x ⬝ᵥ A *ᵥ x)) :
    spectrum ℂ ((A⁻¹ * B).map Complex.ofReal) ⊆ Complex.ofReal '' Set.Icc a b := by
  rw [hA.spectrum_inv_mul_complex_eq_ofReal_image hB]
  exact Set.image_mono (hA.spectrum_inv_mul_real_subset_Icc hB hray)

private lemma sqrt_conj_inv_sqrt_sandwich {A B : Matrix ι ι ℝ} (hA : A.PosDef) (c : ℝ) :
    let S : Matrix ι ι ℝ := CFC.sqrt A
    let M : Matrix ι ι ℝ := S⁻¹ * B * S⁻¹
    Sᴴ * (M - c • (1 : Matrix ι ι ℝ)) * S = B - c • A ∧
      Sᴴ * (c • (1 : Matrix ι ι ℝ) - M) * S = c • A - B := by
  intro S M
  have hS_det : IsUnit S.det :=
    (isUnit_iff_isUnit_det S).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hSH : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSMS : S * M * S = B := by
    calc S * (S⁻¹ * B * S⁻¹) * S = (S * S⁻¹) * B * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [mul_nonsing_inv S hS_det, nonsing_inv_mul S hS_det,
          Matrix.one_mul, Matrix.mul_one]
  have hS1S : S * (1 : Matrix ι ι ℝ) * S = A := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  exact ⟨by rw [hSH, Matrix.mul_sub, Matrix.sub_mul, hSMS, Matrix.mul_smul, Matrix.smul_mul, hS1S],
    by rw [hSH, Matrix.mul_sub, Matrix.sub_mul, hSMS, Matrix.mul_smul, Matrix.smul_mul, hS1S]⟩

/-- **Converse Loewner sandwich from `spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b`**: when `A.PosDef` and
`B.IsSymm`, `spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b` implies `a • A ≤ B ∧ B ≤ b • A`. -/
theorem PosDef.loewner_sandwich_of_spectrum_inv_mul_subset_Icc {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) {a b : ℝ} (hspec : spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b) :
    a • A ≤ B ∧ B ≤ b • A := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  let M : Matrix ι ι ℝ := S⁻¹ * B * S⁻¹
  have hM : M.IsHermitian := isHermitian_inv_sqrt_mul_mul_inv_sqrt A (isHermitian_iff_isSymm.mpr hB)
  have hspecM : spectrum ℝ M ⊆ Set.Icc a b :=
    (hA.spectrum_inv_mul_eq_spectrum_inv_sqrt ℝ B) ▸ hspec
  have hloM : a • (1 : Matrix ι ι ℝ) ≤ M := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_le_iff_le_spectrum hM.isSelfAdjoint |>.mpr fun μ hμ ↦ (hspecM hμ).1
  have hhiM : M ≤ b • (1 : Matrix ι ι ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact le_algebraMap_iff_spectrum_le hM.isSelfAdjoint |>.mpr fun μ hμ ↦ (hspecM hμ).2
  obtain ⟨hdiff1, _⟩ := sqrt_conj_inv_sqrt_sandwich (B := B) hA a
  obtain ⟨_, hdiff2⟩ := sqrt_conj_inv_sqrt_sandwich (B := B) hA b
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, ← hdiff1]; exact (Matrix.le_iff.mp hloM).conjTranspose_mul_mul_same S
  · rw [Matrix.le_iff, ← hdiff2]; exact (Matrix.le_iff.mp hhiM).conjTranspose_mul_mul_same S

/-- **Converse Loewner sandwich from `spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b`**: when `A.PosDef` and
`B.IsSymm`, `spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b` implies `a • A ≤ B ∧ B ≤ b • A`. -/
theorem PosDef.loewner_sandwich_of_spectrum_inv_mul_subset_Ioo {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) {a b : ℝ} (hspec : spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b) :
    a • A ≤ B ∧ B ≤ b • A :=
  hA.loewner_sandwich_of_spectrum_inv_mul_subset_Icc hB (hspec.trans Set.Ioo_subset_Icc_self)

/-- **Strict positive-definiteness sandwich from `spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b`**: when
`A.PosDef` and `B.IsSymm`, `spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b` implies `(B - a • A).PosDef` and
`(b • A - B).PosDef`. -/
theorem PosDef.posDef_sub_smul_and_smul_sub_of_spectrum_inv_mul_subset_Ioo {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) {a b : ℝ} (hspec : spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b) :
    (B - a • A).PosDef ∧ (b • A - B).PosDef := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  let M : Matrix ι ι ℝ := S⁻¹ * B * S⁻¹
  have hM : M.IsHermitian := isHermitian_inv_sqrt_mul_mul_inv_sqrt A (isHermitian_iff_isSymm.mpr hB)
  have hspecM : spectrum ℝ M ⊆ Set.Ioo a b :=
    (hA.spectrum_inv_mul_eq_spectrum_inv_sqrt ℝ B) ▸ hspec
  have hS_inj : Function.Injective S.mulVec :=
    mulVec_injective_iff_isUnit.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hM_lo : (M - a • (1 : Matrix ι ι ℝ)).PosDef := by
    have hH := hM.sub (isHermitian_real_smul_one a)
    refine hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
    have hμ' : hH.eigenvalues i + a ∈ spectrum ℝ M := by
      have hμ := hH.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
      rwa [show (hH.eigenvalues i + a) • (1 : Matrix ι ι ℝ) - M =
        hH.eigenvalues i • 1 - (M - a • 1) by rw [add_smul]; abel]
    linarith [(hspecM hμ').1]
  have hM_hi : (b • (1 : Matrix ι ι ℝ) - M).PosDef := by
    have hH := (isHermitian_real_smul_one b).sub hM
    refine hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
    have hμ' : b - hH.eigenvalues i ∈ spectrum ℝ M := by
      have hμ := hH.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
      have heq : hH.eigenvalues i • (1 : Matrix ι ι ℝ) - (b • 1 - M) =
          -((b - hH.eigenvalues i) • 1 - M) := by rw [sub_smul]; abel
      exact fun hu ↦ hμ (by rw [heq]; exact hu.neg)
    linarith [(hspecM hμ').2]
  obtain ⟨hdiff1, _⟩ := sqrt_conj_inv_sqrt_sandwich (B := B) hA a
  obtain ⟨_, hdiff2⟩ := sqrt_conj_inv_sqrt_sandwich (B := B) hA b
  exact ⟨hdiff1 ▸ hM_lo.conjTranspose_mul_mul_same hS_inj,
    hdiff2 ▸ hM_hi.conjTranspose_mul_mul_same hS_inj⟩

omit [DecidableEq ι] in
private lemma rayleigh_bounds_of_loewner {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hlo : a • A ≤ B) (hhi : B ≤ b • A) (x : ι → ℝ) :
    a * (x ⬝ᵥ A *ᵥ x) ≤ x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x ≤ b * (x ⬝ᵥ A *ᵥ x) := by
  have qlo := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg x
  have qhi := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at qlo qhi; exact ⟨qlo, qhi⟩

/-- **Converse strict Rayleigh sandwich from `spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b`**. -/
theorem PosDef.rayleigh_sandwich_of_spectrum_inv_mul_subset_Ioo {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) {a b : ℝ} (hspec : spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b)
    {x : ι → ℝ} (hx : x ≠ 0) :
    a * (x ⬝ᵥ A *ᵥ x) < x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x < b * (x ⬝ᵥ A *ᵥ x) := by
  obtain ⟨hlo, hhi⟩ := hA.posDef_sub_smul_and_smul_sub_of_spectrum_inv_mul_subset_Ioo hB hspec
  have qlo := hlo.dotProduct_mulVec_pos hx; have qhi := hhi.dotProduct_mulVec_pos hx
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sub_pos] at qlo qhi; exact ⟨qlo, qhi⟩

/-- **Converse Rayleigh sandwich from `spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b`**. -/
theorem PosDef.rayleigh_sandwich_of_spectrum_inv_mul_subset_Icc {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) {a b : ℝ} (hspec : spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b)
    (x : ι → ℝ) :
    a * (x ⬝ᵥ A *ᵥ x) ≤ x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x ≤ b * (x ⬝ᵥ A *ᵥ x) :=
  let ⟨hlo, hhi⟩ := hA.loewner_sandwich_of_spectrum_inv_mul_subset_Icc hB hspec
  rayleigh_bounds_of_loewner hlo hhi x

/-- **Exact equivalence between `spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b` and strict Rayleigh bounds**.
-/
theorem PosDef.spectrum_inv_mul_real_subset_Ioo_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (a b : ℝ) :
    spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo a b ↔
      ∀ x : ι → ℝ, x ≠ 0 → a * (x ⬝ᵥ A *ᵥ x) < x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x < b * (x ⬝ᵥ A *ᵥ x) :=
  ⟨fun h _ hx ↦ hA.rayleigh_sandwich_of_spectrum_inv_mul_subset_Ioo hB h hx,
    hA.spectrum_inv_mul_real_subset_Ioo hB⟩

/-- **Exact equivalence between `spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b` and the Loewner sandwich
`a • A ≤ B ∧ B ≤ b • A`**. -/
theorem PosDef.spectrum_inv_mul_real_subset_Icc_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (a b : ℝ) :
    spectrum ℝ (A⁻¹ * B) ⊆ Set.Icc a b ↔ a • A ≤ B ∧ B ≤ b • A :=
  ⟨hA.loewner_sandwich_of_spectrum_inv_mul_subset_Icc hB,
    fun ⟨hlo, hhi⟩ ↦ hA.spectrum_inv_mul_real_subset_Icc hB fun x _ ↦
      rayleigh_bounds_of_loewner hlo hhi x⟩

end RealSpectrumAndLoewner

end ConditioningAndSpectralSimilarity

/-! ### 4. Kronecker Loewner Monotonicity, Fractional Powers, and Block Diagonal Positivity -/

section KroneckerAndBlockDiagonal

variable {𝕜 m n : Type*} [RCLike 𝕜]

section KroneckerLoewner

private lemma kronecker_sub_right (P : Matrix m m 𝕜) (A B : Matrix n n 𝕜) :
    P ⊗ₖ (B - A) = P ⊗ₖ B - P ⊗ₖ A := by ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub]

private lemma kronecker_sub_left (A B : Matrix m m 𝕜) (P : Matrix n n 𝕜) :
    (B - A) ⊗ₖ P = B ⊗ₖ P - A ⊗ₖ P := by ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul]

/-- **Right Loewner monotonicity of the Kronecker product**: if `P.PosSemidef` and `A ≤ B`,
then `P ⊗ₖ A ≤ P ⊗ₖ B`. -/
theorem PosSemidef.kronecker_mono_right {P : Matrix m m 𝕜} (hP : P.PosSemidef)
    {A B : Matrix n n 𝕜} (hAB : A ≤ B) : P ⊗ₖ A ≤ P ⊗ₖ B := by
  rw [Matrix.le_iff, ← kronecker_sub_right]; exact hP.kronecker (Matrix.le_iff.mp hAB)

/-- **Left Loewner monotonicity of the Kronecker product**: if `P.PosSemidef` and `A ≤ B`,
then `A ⊗ₖ P ≤ B ⊗ₖ P`. -/
theorem PosSemidef.kronecker_mono_left {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    {A B : Matrix m m 𝕜} (hAB : A ≤ B) : A ⊗ₖ P ≤ B ⊗ₖ P := by
  rw [Matrix.le_iff, ← kronecker_sub_left]; exact (Matrix.le_iff.mp hAB).kronecker hP

/-- **Bimonotonicity of the Kronecker product on positive semidefinite matrices**: if `0 ≤ P`,
`0 ≤ A`, `P ≤ Q`, and `A ≤ B`, then `P ⊗ₖ A ≤ Q ⊗ₖ B`. -/
theorem PosSemidef.kronecker_le_kronecker {P Q : Matrix m m 𝕜} {A B : Matrix n n 𝕜}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hPQ : P ≤ Q) (hAB : A ≤ B) : P ⊗ₖ A ≤ Q ⊗ₖ B :=
  ((Matrix.LE.le.posSemidef hP).kronecker_mono_right hAB).trans
    ((Matrix.LE.le.posSemidef (hA.trans hAB)).kronecker_mono_left hPQ)

end KroneckerLoewner

section KroneckerRpow

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For positive semidefinite `A`, `(A ⊗ₖ 1) ^ s = (A ^ s) ⊗ₖ 1` for every real `s`. -/
theorem PosSemidef.cfc_rpow_kronecker_one {A : Matrix m m 𝕜} (hA : A.PosSemidef) (s : ℝ) :
    (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ s = (A ^ s) ⊗ₖ (1 : Matrix n n 𝕜) := by
  rw [CFC.rpow_eq_cfc_real (hA.kronecker PosSemidef.one).nonneg, cfc_kronecker_one,
    ← CFC.rpow_eq_cfc_real hA.nonneg]

/-- For positive semidefinite `B`, `(1 ⊗ₖ B) ^ s = 1 ⊗ₖ (B ^ s)` for every real `s`. -/
theorem PosSemidef.cfc_rpow_one_kronecker {B : Matrix n n 𝕜} (hB : B.PosSemidef) (s : ℝ) :
    ((1 : Matrix m m 𝕜) ⊗ₖ B) ^ s = (1 : Matrix m m 𝕜) ⊗ₖ (B ^ s) := by
  rw [CFC.rpow_eq_cfc_real (PosSemidef.one.kronecker hB).nonneg, cfc_one_kronecker,
    ← CFC.rpow_eq_cfc_real hB.nonneg]

/-- For positive definite `A`, `(A ⊗ₖ 1) ^ s = (A ^ s) ⊗ₖ 1` for every real `s`. -/
theorem PosDef.cfc_rpow_kronecker_one {A : Matrix m m 𝕜} (hA : A.PosDef) (s : ℝ) :
    (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ s = (A ^ s) ⊗ₖ (1 : Matrix n n 𝕜) :=
  hA.posSemidef.cfc_rpow_kronecker_one s

/-- For positive definite `B`, `(1 ⊗ₖ B) ^ s = 1 ⊗ₖ (B ^ s)` for every real `s`. -/
theorem PosDef.cfc_rpow_one_kronecker {B : Matrix n n 𝕜} (hB : B.PosDef) (s : ℝ) :
    ((1 : Matrix m m 𝕜) ⊗ₖ B) ^ s = (1 : Matrix m m 𝕜) ⊗ₖ (B ^ s) :=
  hB.posSemidef.cfc_rpow_one_kronecker s

/-- **Multiplicativity of real powers over Kronecker products**: for positive definite `A, B` and
every `s : ℝ`, `(A ⊗ₖ B) ^ s = (A ^ s) ⊗ₖ (B ^ s)`. -/
theorem PosDef.cfc_rpow_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (s : ℝ) :
    (A ⊗ₖ B) ^ s = (A ^ s) ⊗ₖ (B ^ s) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (m × n) (m × n) 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA1_pos : IsStrictlyPositive (A ⊗ₖ (1 : Matrix n n 𝕜)) :=
    isStrictlyPositive_iff_posDef.2 (hA.kronecker .one)
  have h1B_pos : IsStrictlyPositive ((1 : Matrix m m 𝕜) ⊗ₖ B) :=
    isStrictlyPositive_iff_posDef.2 (PosDef.one.kronecker hB)
  have hAB_pos : IsStrictlyPositive (A ⊗ₖ B) := isStrictlyPositive_iff_posDef.2 (hA.kronecker hB)
  have hAB_eq : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n 𝕜)) * ((1 : Matrix m m 𝕜) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hc : Commute (A ⊗ₖ (1 : Matrix n n 𝕜)) ((1 : Matrix m m 𝕜) ⊗ₖ B) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hcomm : Commute (CFC.log (A ⊗ₖ (1 : Matrix n n 𝕜))) (CFC.log ((1 : Matrix m m 𝕜) ⊗ₖ B)) :=
    ((hc.cfc_real Real.log).symm.cfc_real Real.log).symm
  have hlog : CFC.log (A ⊗ₖ B) =
      CFC.log (A ⊗ₖ (1 : Matrix n n 𝕜)) + CFC.log ((1 : Matrix m m 𝕜) ⊗ₖ B) := by
    rw [hAB_eq]; exact CFC.log_mul_of_commute hc hA1_pos h1B_pos
  have hcomm_s : Commute (s • CFC.log (A ⊗ₖ (1 : Matrix n n 𝕜)))
      (s • CFC.log ((1 : Matrix m m 𝕜) ⊗ₖ B)) := (hcomm.smul_left s).smul_right s
  let +nondep : NormedAlgebra ℚ (Matrix (m × n) (m × n) 𝕜) := .restrictScalars ℚ ℝ _
  rw [CFC.rpow_eq_exp_smul_log _ s hAB_pos, hlog, smul_add,
    NormedSpace.exp_add_of_commute hcomm_s,
    ← CFC.rpow_eq_exp_smul_log _ s hA1_pos, ← CFC.rpow_eq_exp_smul_log _ s h1B_pos,
    hA.cfc_rpow_kronecker_one s, hB.cfc_rpow_one_kronecker s, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

end KroneckerRpow

end KroneckerAndBlockDiagonal

section BlockDiagonalPosDef

private lemma finsupp_sum_blockDiagonal {R ι m : Type*} [Ring R] [StarRing R] [DecidableEq ι]
    (f : ι → Matrix m m R) (x : m × ι →₀ R) :
    (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * blockDiagonal f a b * xb) =
      (x.mapDomain Prod.swap).curry.sum
        (fun i y ↦ y.sum fun a ya ↦ y.sum fun b yb ↦ star ya * f i a b * yb) := by
  classical
  let z : ι × m →₀ R := x.mapDomain Prod.swap
  have hz : x = z.mapDomain Prod.swap := by
    rw [← Finsupp.mapDomain_comp, show Prod.swap ∘ Prod.swap = id from funext fun _ ↦ rfl,
      Finsupp.mapDomain_id]
  have hsum_swap : ∀ G : m × ι → R → R, (∀ p, G p 0 = 0) →
      (∀ p a b, G p (a + b) = G p a + G p b) → x.sum G = z.sum (fun q v ↦ G q.swap v) := by
    intro G h0 hadd; conv_lhs => rw [hz]
    exact Finsupp.sum_mapDomain_index (fun _ ↦ h0 _) (fun _ ↦ hadd _)
  rw [hsum_swap _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [star_add, add_mul, Finsupp.sum_add]),
    ← Finsupp.uncurry_curry z]
  simp only [Finsupp.sum_uncurry_index]
  refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun a _ ↦ ?_
  rw [hsum_swap _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
  conv_lhs => rw [← Finsupp.uncurry_curry z]
  simp only [Finsupp.sum_uncurry_index]
  rw [Finsupp.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by
    simp [blockDiagonal_apply_ne _ _ _ hji.symm]) (fun hni ↦ by simp [hni])]
  simp [blockDiagonal_apply_eq]

/-- **Block-diagonal positive definiteness**: `Matrix.blockDiagonal f` is positive definite iff
every diagonal block `f i` is positive definite. -/
theorem PosDef.posDef_blockDiagonal_iff {R ι m : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] [DecidableEq ι] {f : ι → Matrix m m R} :
    (blockDiagonal f).PosDef ↔ ∀ i, (f i).PosDef := by
  refine ⟨fun hf i ↦ ?_, fun hf ↦ ⟨isHermitian_blockDiagonal_iff.mpr fun i ↦ (hf i).isHermitian,
    fun x hx ↦ ?_⟩⟩
  · have hinj : Function.Injective (fun k : m ↦ (k, i)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hsub : (blockDiagonal f).submatrix (fun k ↦ (k, i)) (fun k ↦ (k, i)) = f i := by
      ext a b; exact blockDiagonal_apply_eq f a b i
    exact hsub ▸ hf.submatrix hinj
  · have hc : (x.mapDomain Prod.swap).curry ≠ 0 := fun h ↦ hx <|
      Finsupp.mapDomain_injective Prod.swap_injective <| by
        have hz : x.mapDomain Prod.swap = 0 := by
          rw [← Finsupp.uncurry_curry (x.mapDomain Prod.swap)]; ext ⟨i, a⟩; simp [h]
        exact hz.trans Finsupp.mapDomain_zero.symm
    rw [finsupp_sum_blockDiagonal]
    exact Finsupp.sum_pos (fun i hi ↦ (hf i).2 (Finsupp.mem_support_iff.mp hi)) hc

/-- **Block-diagonal positive semidefiniteness**: `Matrix.blockDiagonal f` is positive
semidefinite iff every diagonal block `f i` is positive semidefinite. -/
theorem PosSemidef.posSemidef_blockDiagonal_iff {R ι m : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [IsOrderedAddMonoid R] [DecidableEq ι] {f : ι → Matrix m m R} :
    (blockDiagonal f).PosSemidef ↔ ∀ i, (f i).PosSemidef := by
  refine ⟨fun hf i ↦ ?_, fun hf ↦ ⟨isHermitian_blockDiagonal_iff.mpr fun i ↦ (hf i).isHermitian,
    fun x ↦ ?_⟩⟩
  · have hsub : (blockDiagonal f).submatrix (fun k ↦ (k, i)) (fun k ↦ (k, i)) = f i := by
      ext a b; exact blockDiagonal_apply_eq f a b i
    exact hsub ▸ hf.submatrix (fun k ↦ (k, i))
  · rw [finsupp_sum_blockDiagonal]; exact Finsupp.sum_nonneg fun i _ ↦ (hf i).2 _

end BlockDiagonalPosDef

/-! ### 5. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` diagonal-dominance witnesses (`PosDef`, non-Hermitian `IsUnit`, and singular
boundary). -/
theorem diagDominant_posDef_and_nonHermitian_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 : ℝ), 1], ![1, 4]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![-1, 3]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
    A.PosDef ∧ IsUnit A ∧ ¬ B.IsHermitian ∧ IsUnit B ∧ ¬ IsUnit C ∧ ¬ C.PosDef := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 : ℝ), 1], ![1, 4]]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![-1, 3]]
  set C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hA : A.PosDef := (IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]).posDef_of_diag_gt_sum_abs fun i ↦ by
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hB_notH : ¬ B.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; norm_num [B] at h01
  have hB_unit : IsUnit B := isUnit_of_diag_gt_sum_norm fun i ↦ by
    fin_cases i <;> simp [B, Fin.sum_univ_two]
  have hC_notUnit : ¬ IsUnit C := fun hu ↦
    isUnit_iff_ne_zero.mp (C.isUnit_iff_isUnit_det.mp hu) (by rw [det_fin_two]; norm_num [C])
  exact ⟨hA, hA.isUnit, hB_notH, hB_unit, hC_notUnit, fun hpd ↦ hC_notUnit hpd.isUnit⟩

/-- Concrete `Fin 2` witnesses for positive symmetric part invertibility and its converse failure.
-/
theorem posDef_add_transpose_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![-2, 1]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
    (¬ ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) ∧
      (A + Aᵀ).PosDef ∧ IsUnit A ∧ IsUnit E ∧ ¬ (E + Eᵀ).PosDef := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![-2, 1]]
  set E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
  have hnot_dom : ¬ ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i| := fun h ↦ by
    have h0 := h 0; simp [A, Fin.sum_univ_two] at h0
  have hAAt_pd : (A + Aᵀ).PosDef := by
    rw [show A + Aᵀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num]
    exact PosDef.one.smul (by norm_num)
  have hE_unit : IsUnit E := E.isUnit_iff_isUnit_det.mpr (by rw [det_fin_two]; norm_num [E])
  have hEEt : E + Eᵀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hEEt_not : ¬ (E + Eᵀ).PosDef := fun h ↦ by
    have h0 := h.diag_pos (i := 0); rw [hEEt] at h0; simp at h0
  exact ⟨hnot_dom, hAAt_pd, posDef_add_transpose_isUnit hAAt_pd, hE_unit, hEEt_not⟩

private lemma finTwo_l2_opNorm_ge_of_eigenvector (M : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0)
    (hMx : M.toEuclideanLin x = c • x) :
    open scoped Matrix.Norms.L2Operator in c ≤ ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  have h := M.l2_opNorm_mulVec x.ofLp
  have heq : WithLp.toLp 2 (M *ᵥ x.ofLp) = M.toEuclideanLin x := rfl
  rw [heq, WithLp.toLp_ofLp, hMx, norm_smul, Real.norm_of_nonneg hc] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)

private lemma finTwo_psd_diag_sub (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = Matrix.of ![![(5 : ℝ), 4], ![4, 5]]) :
    (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M ∧
      M ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  subst hM; refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
    rw [star_trivial, show x ⬝ᵥ ((Matrix.of ![![(5 : ℝ), 4], ![4, 5]] - (1 : ℝ) • 1) *ᵥ x) =
      4 * (x 0 + x 1) ^ 2 by simp [dotProduct, mulVec, Fin.sum_univ_two]; ring]; positivity
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
    rw [star_trivial, show x ⬝ᵥ (((9 : ℝ) • 1 - Matrix.of ![![(5 : ℝ), 4], ![4, 5]]) *ᵥ x) =
      4 * (x 0 - x 1) ^ 2 by simp [dotProduct, mulVec, Fin.sum_univ_two]; ring]; positivity

/-- Concrete `Fin 2` sharpness witness for `PosDef.l2CondNumber_le_of_mul_transpose_sandwich`:
`M = ![![2, 1], ![1, 2]]` attains `M.l2CondNumber = 3 = Real.sqrt (9 / 1)`. -/
theorem l2CondNumber_mul_transpose_sharp_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    ∃ hM : IsUnit M,
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M * Mᵀ ∧
      M * Mᵀ ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      M.l2CondNumber = Real.sqrt (posDef_mul_transpose_self hM).spectralCond ∧
      M.l2CondNumber = 3 ∧ M.l2CondNumber = Real.sqrt (9 / 1) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hM : IsUnit M := (IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [M]).posDef_of_diag_gt_sum_abs (fun i ↦ by
      fin_cases i <;> simp [M, Fin.sum_univ_two]) |>.isUnit
  have hMMt : M * Mᵀ = Matrix.of ![![(5 : ℝ), 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hlo, hhi⟩ := finTwo_psd_diag_sub (M * Mᵀ) hMMt
  have hle : M.l2CondNumber ≤ 3 := by
    have h := PosDef.l2CondNumber_le_of_mul_transpose_sandwich hM one_pos hlo hhi
    rwa [div_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hge : (3 : ℝ) ≤ M.l2CondNumber := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h00 := congrFun (congrArg WithLp.ofLp h0) 0; norm_num [v] at h00
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h00 := congrFun (congrArg WithLp.ofLp h0) 0; norm_num [w] at h00
    have hMv : M.toEuclideanLin v = (3 : ℝ) • v := WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [M, v, toLpLin_apply] <;> norm_num
    have hMw : M.toEuclideanLin w = w := WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [M, w, toLpLin_apply] <;> norm_num
    have hMinv_w : M⁻¹.toEuclideanLin w = (1 : ℝ) • w := WithLp.ofLp_injective 2 <| by
      rw [one_smul]; change M⁻¹ *ᵥ w.ofLp = w.ofLp
      have h1 := congrArg (M⁻¹ *ᵥ ·) (congrArg WithLp.ofLp hMw)
      simpa [mulVec_mulVec, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)] using h1.symm
    open scoped Matrix.Norms.L2Operator in
    have hnormM := finTwo_l2_opNorm_ge_of_eigenvector M (by norm_num) v hv_ne hMv
    open scoped Matrix.Norms.L2Operator in
    have hnormMinv := finTwo_l2_opNorm_ge_of_eigenvector M⁻¹ zero_le_one w hw_ne hMinv_w
    rw [l2CondNumber_def]; nlinarith [open scoped Matrix.Norms.L2Operator in norm_nonneg M]
  have hcond3 : M.l2CondNumber = 3 := le_antisymm hle hge
  refine ⟨hM, hlo, hhi, PosDef.l2CondNumber_eq_sqrt_spectralCond_mul_transpose hM, hcond3, ?_⟩
  rw [hcond3, div_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete `Fin 2` generalized spectrum and Loewner sandwich witness (`A = diagonal ![1, 4]`,
`B = ![![2, 1], ![1, 8]]`). -/
theorem spectrum_inv_mul_loewner_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 8]]
    A.PosDef ∧ B.IsSymm ∧ spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo 1 3 ∧
      (1 : ℝ) • A ≤ B ∧ B ≤ (3 : ℝ) • A ∧ (3 / 2 : ℝ) ∈ spectrum ℝ (A⁻¹ * B) ∧
      ¬ (spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo (3 / 2) 3) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 4]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 8]]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hray : ∀ x : Fin 2 → ℝ, x ≠ 0 →
      (1 : ℝ) * (x ⬝ᵥ A *ᵥ x) < x ⬝ᵥ B *ᵥ x ∧ x ⬝ᵥ B *ᵥ x < (3 : ℝ) * (x ⬝ᵥ A *ᵥ x) := by
    intro x hx
    have hAx : x ⬝ᵥ A *ᵥ x = (x 0) ^ 2 + 4 * (x 1) ^ 2 := by
      simp [A, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
    have hBx : x ⬝ᵥ B *ᵥ x = 2 * (x 0) ^ 2 + 2 * (x 0 * x 1) + 8 * (x 1) ^ 2 := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hnz : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      by_contra hle
      have h0 : (x 0) ^ 2 + (x 1) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0)])
      exact hx (funext fun i ↦ by fin_cases i; exacts [hx0, hx1])
    rw [hAx, hBx]; constructor <;> nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  have hspec : spectrum ℝ (A⁻¹ * B) ⊆ Set.Ioo 1 3 := hA.spectrum_inv_mul_real_subset_Ioo hB hray
  have hloew := hA.loewner_sandwich_of_spectrum_inv_mul_subset_Ioo hB hspec
  have hAinv : A⁻¹ = diagonal ![(1 : ℝ), 1 / 4] := Matrix.inv_eq_right_inv <| by
    rw [show A = diagonal ![(1 : ℝ), 4] from rfl, diagonal_mul_diagonal]
    rw [show (fun i : Fin 2 ↦ (![(1 : ℝ), 4] i) * (![(1 : ℝ), 1 / 4] i)) = 1 from
      funext fun i ↦ by fin_cases i <;> norm_num]; rfl
  have hmem32 : (3 / 2 : ℝ) ∈ spectrum ℝ (A⁻¹ * B) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hdet0 : ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A⁻¹ * B).det = 0 := by
      rw [hAinv, det_fin_two]; simp [B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    exact (isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)) hdet0
  exact ⟨hA, hB, hspec, hloew.1, hloew.2, hmem32, fun h ↦ (h hmem32).1.ne rfl⟩

/-- Concrete `Fin 2` witnesses for Kronecker Loewner monotonicity, fractional powers, and
block-diagonal positive definiteness. -/
theorem kronecker_blockDiagonal_witness_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
    let fPos : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![A, P]
    let fNeg : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![A, diagonal ![(1 : ℝ), 0]]
    P ⊗ₖ A ≤ P ⊗ₖ B ∧
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (1 / 2 : ℝ) =
        (A ^ (1 / 2 : ℝ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (blockDiagonal fPos).PosDef ∧ ¬ (blockDiagonal fNeg).PosDef := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 4]
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
  have hP : P.PosDef := (IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P]).posDef_of_diag_gt_sum_abs fun i ↦ by
    fin_cases i <;> simp [P, Fin.sum_univ_two]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAB : A ≤ B := by
    rw [Matrix.le_iff, show B - A = diagonal ![(1 : ℝ), 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPos : (blockDiagonal (![A, P])).PosDef :=
    PosDef.posDef_blockDiagonal_iff.mpr fun i ↦ by fin_cases i; exacts [hA, hP]
  have hNeg : ¬ (blockDiagonal (![A, diagonal ![(1 : ℝ), 0]])).PosDef := fun h ↦ by
    have h1 := (PosDef.posDef_blockDiagonal_iff.mp h 1).diag_pos (i := 1); simp at h1
  exact ⟨hP.posSemidef.kronecker_mono_right hAB, hA.cfc_rpow_kronecker_one (1 / 2), hPos, hNeg⟩

end Witnesses

end Matrix
