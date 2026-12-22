module

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import PaperLib.Probability.Distributions.UniformSphere
public import PaperLib.Statistics.Dependence.Concordance.GradeCorrelation

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Spearman Grade Correlation Matrices, Topology, Convexity, and Latent Uniform Factors

This module develops the multivariate geometry of Spearman's rank correlation matrices and their
latent uniform factorizations on top of `ProbabilityTheory.spearmanGradeCorr`,
`ProbabilityTheory.HasContinuousCDF`, `Matrix.elliptope`, and
`ProbabilityTheory.unitSphereUniformMeasure3`:

1. **Spearman grade correlation formulas**: rescaled `U[-√3, √3]` and `U[0, 1]` integral identities
   under `ProbabilityTheory.HasContinuousCDF`, specializations for `U[-√3, √3]` and `U[0, 1]`
   marginals, and unit self-correlation `spearmanGradeCorr X X P = 1`.
2. **Spearman matrices and $\mathcal{S}_d$**: `ProbabilityTheory.spearmanMatrix` and the set
   `ProbabilityTheory.spearmanMatrices d` of Spearman rank correlation matrices realized on
   atomless probability spaces (`MeasureTheory.IsAtomless`), positive semidefiniteness and
   elliptope inclusion `spearmanMatrices d ⊆ Matrix.elliptope d`, principal submatrix closure,
   universe-polymorphic realization via `(P.map X).prod (TauCeti.Probability.uniformMeasure 0 1)`,
   and uniform-marginal characterizations on `[0, 1]` and `[-√3, √3]`.
3. **Topology and convexity of `spearmanMatrices d`**: realization as the continuous image of
   uniform-marginal couplings `ProbabilityTheory.unitCubeCouplings d` on
   `Fin d → Set.Icc (0 : ℝ) 1` under `ProbabilityTheory.spearmanEvalMap d`, proving compactness,
   closedness, and convexity via Prokhorov's theorem.
4. **Latent uniform factors and Archimedes' theorem**: `ProbabilityTheory.IsLatentUniformFactor`
   and `ProbabilityTheory.HasLatentUniformFactor`, universe-polymorphic atomless realization,
   second-moment and Spearman-matrix factorization `A * Aᵀ ∈ spearmanMatrices d`, unit-row
   inclusion `A ∈ Matrix.unitRowMatrices d k`, zero-column padding and orthogonal equivariance, and
   construction of latent uniform factors for `k ≤ 3` from `unitSphereUniformMeasure3`.
5. **Nontrivial `Fin 2` witnesses**: positive witnesses `1 ∈ spearmanMatrices 2` and
   `HasLatentUniformFactor (1 : Matrix (Fin 2) (Fin 2) ℝ)` together with negative separation
   witnesses `0 ∉ spearmanMatrices 2` and `¬ HasLatentUniformFactor (0 : Matrix (Fin 2) (Fin 2) ℝ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Matrix ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Spearman Grade Correlation Formulas -/

section SpearmanGradeFormulas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private lemma integral_eq_half_of_isUniform_Icc_zero_one
    (hU : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) : ∫ ω, X ω ∂P = 1 / 2 := by
  have hlaw := (isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mp hU
  have hm := integral_map (f := fun x : ℝ ↦ x) hlaw.aemeasurable aestronglyMeasurable_id
  rw [hlaw.map_eq, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one] at hm
  simpa using hm.symm.trans (by norm_num)

private lemma cdf_comp_rescaled_ae_eq_of_isUniform_Icc_neg_sqrt_three
    (hX : pdf.IsUniform X (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :
    (fun ω ↦ Real.sqrt 3 * (2 * cdf (P.map X) (X ω) - 1)) =ᵐ[P] X := by
  have hlaw := (isUniform_Icc_iff_hasLaw_uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)).mp hX
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  filter_upwards [hX.ae_mem_Icc] with ω hω
  rw [hlaw.map_eq, TauCeti.Probability.cdf_uniformMeasure neg_sqrt_three_lt_sqrt_three]
  by_cases h1 : X ω ≤ -Real.sqrt 3
  · rw [ite_eq_left h1, le_antisymm h1 hω.1]; ring
  · rw [ite_eq_right h1]
    by_cases h2 : Real.sqrt 3 ≤ X ω
    · rw [ite_eq_left h2, le_antisymm hω.2 h2]; ring
    · rw [ite_eq_right h2]; field_simp [hs3]; ring

/-- Under a probability measure, the Spearman grade correlation of two random variables with
continuous CDFs equals the integral of their rescaled `U[-√3, √3]` probability integral
transforms. -/
theorem spearmanGradeCorr_eq_integral_rescaled [IsProbabilityMeasure P]
    (hX : HasContinuousCDF X P) (hY : HasContinuousCDF Y P) :
    spearmanGradeCorr X Y P =
      ∫ ω, (Real.sqrt 3 * (2 * cdf (P.map X) (X ω) - 1)) *
        (Real.sqrt 3 * (2 * cdf (P.map Y) (Y ω) - 1)) ∂P := by
  let UX : Ω → ℝ := fun ω ↦ cdf (P.map X) (X ω)
  let UY : Ω → ℝ := fun ω ↦ cdf (P.map Y) (Y ω)
  have hUX : pdf.IsUniform UX (Set.Icc (0 : ℝ) 1) P := hX.isUniform_cdf_comp
  have hUY : pdf.IsUniform UY (Set.Icc (0 : ℝ) 1) P := hY.isUniform_cdf_comp
  let ZX : Ω → ℝ := fun ω ↦ Real.sqrt 3 * (2 * UX ω - 1)
  let ZY : Ω → ℝ := fun ω ↦ Real.sqrt 3 * (2 * UY ω - 1)
  have hZX : pdf.IsUniform ZX (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P :=
    isUniform_Icc_neg_sqrt_three_iff.mpr hUX
  have hZY : pdf.IsUniform ZY (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P :=
    isUniform_Icc_neg_sqrt_three_iff.mpr hUY
  have haff := pearsonCorr_affine_pos (hUX.memLp_of_Icc zero_lt_one 2)
    (hUY.memLp_of_Icc zero_lt_one 2) (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)
    (by positivity : (0 : ℝ) < 2 * Real.sqrt 3) (-Real.sqrt 3) (-Real.sqrt 3)
  have hZX_eq : (fun ω ↦ 2 * Real.sqrt 3 * UX ω + -Real.sqrt 3) = ZX := by ext ω; dsimp [ZX]; ring
  have hZY_eq : (fun ω ↦ 2 * Real.sqrt 3 * UY ω + -Real.sqrt 3) = ZY := by ext ω; dsimp [ZY]; ring
  rw [hZX_eq, hZY_eq] at haff
  rw [spearmanGradeCorr_def]
  change pearsonCorr UX UY P = ∫ ω, ZX ω * ZY ω ∂P
  rw [← haff, pearsonCorr_def, variance_eq_one_of_Icc_neg_sqrt_three hZX,
    variance_eq_one_of_Icc_neg_sqrt_three hZY, Real.sqrt_one, mul_one, div_one,
    covariance_eq_sub (hZX.memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2)
      (hZY.memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2),
    integral_eq_zero_of_Icc_neg_sqrt_three hZX, integral_eq_zero_of_Icc_neg_sqrt_three hZY,
    mul_zero, sub_zero]
  rfl

/-- Under a probability measure, the Spearman grade correlation of two random variables with
continuous CDFs satisfies `spearmanGradeCorr X Y P = 12 * ∫ F_X(X) F_Y(Y) ∂P - 3`. -/
theorem spearmanGradeCorr_eq_twelve_mul_integral_sub_three [IsProbabilityMeasure P]
    (hX : HasContinuousCDF X P) (hY : HasContinuousCDF Y P) :
    spearmanGradeCorr X Y P =
      12 * (∫ ω, cdf (P.map X) (X ω) * cdf (P.map Y) (Y ω) ∂P) - 3 := by
  let UX : Ω → ℝ := fun ω ↦ cdf (P.map X) (X ω)
  let UY : Ω → ℝ := fun ω ↦ cdf (P.map Y) (Y ω)
  have hUX : pdf.IsUniform UX (Set.Icc (0 : ℝ) 1) P := hX.isUniform_cdf_comp
  have hUY : pdf.IsUniform UY (Set.Icc (0 : ℝ) 1) P := hY.isUniform_cdf_comp
  have hUX_lp : MemLp UX 2 P := hUX.memLp_of_Icc zero_lt_one 2
  have hUY_lp : MemLp UY 2 P := hUY.memLp_of_Icc zero_lt_one 2
  have hUX_int : Integrable UX P := hUX_lp.integrable one_le_two
  have hUY_int : Integrable UY P := hUY_lp.integrable one_le_two
  have hUV_int : Integrable (fun ω ↦ UX ω * UY ω) P := hUX_lp.integrable_mul hUY_lp
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hexp : (fun ω ↦ (Real.sqrt 3 * (2 * UX ω - 1)) * (Real.sqrt 3 * (2 * UY ω - 1))) =
      fun ω ↦ ((12 * (UX ω * UY ω) - 6 * UX ω) - 6 * UY ω) + 3 := by
    ext ω
    calc (Real.sqrt 3 * (2 * UX ω - 1)) * (Real.sqrt 3 * (2 * UY ω - 1))
        = (Real.sqrt 3 * Real.sqrt 3) * ((2 * UX ω - 1) * (2 * UY ω - 1)) := by ring
      _ = 3 * ((2 * UX ω - 1) * (2 * UY ω - 1)) := by rw [hsq]
      _ = ((12 * (UX ω * UY ω) - 6 * UX ω) - 6 * UY ω) + 3 := by ring
  rw [spearmanGradeCorr_eq_integral_rescaled hX hY, hexp]
  have hs₁ : Integrable (fun ω ↦ 12 * (UX ω * UY ω) - 6 * UX ω) P :=
    (hUV_int.const_mul 12).sub (hUX_int.const_mul 6)
  have hs₂ : Integrable (fun ω ↦ (12 * (UX ω * UY ω) - 6 * UX ω) - 6 * UY ω) P :=
    hs₁.sub (hUY_int.const_mul 6)
  rw [integral_add hs₂ (integrable_const (3 : ℝ)), integral_sub hs₁ (hUY_int.const_mul 6),
    integral_sub (hUV_int.const_mul 12) (hUX_int.const_mul 6),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_eq_half_of_isUniform_Icc_zero_one hUX,
    integral_eq_half_of_isUniform_Icc_zero_one hUY]
  ring

/-- For two random variables distributed uniformly on `[-√3, √3]`, their Spearman grade correlation
equals the expectation of their product `∫ ω, X ω * Y ω ∂P`. -/
theorem spearmanGradeCorr_eq_integral_of_isUniform_Icc_neg_sqrt_three
    (hX : pdf.IsUniform X (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P)
    (hY : pdf.IsUniform Y (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :
    spearmanGradeCorr X Y P = ∫ ω, X ω * Y ω ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_of_Icc neg_sqrt_three_lt_sqrt_three
  rw [spearmanGradeCorr_eq_integral_rescaled
    (hX.hasContinuousCDF_of_Icc neg_sqrt_three_lt_sqrt_three)
    (hY.hasContinuousCDF_of_Icc neg_sqrt_three_lt_sqrt_three)]
  exact integral_congr_ae ((cdf_comp_rescaled_ae_eq_of_isUniform_Icc_neg_sqrt_three hX).mul
    (cdf_comp_rescaled_ae_eq_of_isUniform_Icc_neg_sqrt_three hY))

/-- For two random variables distributed uniformly on `[0, 1]`, their Spearman grade correlation
equals `12 * ∫ ω, X ω * Y ω ∂P - 3`. -/
theorem spearmanGradeCorr_eq_twelve_mul_integral_sub_three_of_isUniform_Icc_zero_one
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P) :
    spearmanGradeCorr X Y P = 12 * (∫ ω, X ω * Y ω ∂P) - 3 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_of_Icc zero_lt_one
  rw [spearmanGradeCorr_eq_twelve_mul_integral_sub_three
    (hX.hasContinuousCDF_of_Icc zero_lt_one) (hY.hasContinuousCDF_of_Icc zero_lt_one)]
  congr 2
  exact integral_congr_ae (hX.cdf_comp_ae_eq_self_of_Icc_zero_one.mul
    hY.cdf_comp_ae_eq_self_of_Icc_zero_one)

/-- Any random variable with a continuous CDF on a probability space has Spearman grade correlation
`1` with itself. -/
theorem spearmanGradeCorr_self [IsProbabilityMeasure P] (hX : HasContinuousCDF X P) :
    spearmanGradeCorr X X P = 1 := by
  have hZ := isUniform_Icc_neg_sqrt_three_iff.mpr hX.isUniform_cdf_comp
  rw [spearmanGradeCorr_eq_integral_rescaled hX hX,
    integral_congr_ae (.of_forall fun ω ↦ (sq _).symm),
    integral_sq_eq_one_of_Icc_neg_sqrt_three hZ]

end SpearmanGradeFormulas

/-! ### 2. Spearman Rank Correlation Matrix and `spearmanMatrices` -/

section SpearmanMatrixAndSet

/-- The `d × d` Spearman rank correlation matrix of a random vector `X : Ω → Fin d → ℝ` under a
measure `P`, with `(i, j)`-entry `spearmanGradeCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P`. -/
def spearmanMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Ω → Fin d → ℝ)
    (P : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ spearmanGradeCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P

/-- Definitional unfolding of `ProbabilityTheory.spearmanMatrix`. -/
theorem spearmanMatrix_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Ω → Fin d → ℝ)
    (P : Measure Ω) :
    spearmanMatrix X P =
      Matrix.of fun i j ↦ spearmanGradeCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.spearmanMatrix`. -/
@[simp, grind =]
theorem spearmanMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Ω → Fin d → ℝ)
    (P : Measure Ω) (i j : Fin d) :
    spearmanMatrix X P i j = spearmanGradeCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P :=
  rfl

/-- For a random vector with continuous marginal CDFs on a probability space, `spearmanMatrix X P`
is standardized (has unit diagonal). -/
theorem spearmanMatrix_isStandardized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) :
    (spearmanMatrix X P).IsStandardized :=
  fun i ↦ by rw [spearmanMatrix_apply, spearmanGradeCorr_self (hX i)]

/-- For a random vector with continuous marginal CDFs on a probability space, `spearmanMatrix X P`
is positive semidefinite. -/
theorem spearmanMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) :
    (spearmanMatrix X P).PosSemidef := by
  let Y : Ω → Fin d → ℝ :=
    fun ω i ↦ Real.sqrt 3 * (2 * cdf (P.map (fun ω' ↦ X ω' i)) (X ω i) - 1)
  have hY : ∀ i, pdf.IsUniform (fun ω ↦ Y ω i) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P :=
    fun i ↦ isUniform_Icc_neg_sqrt_three_iff.mpr (hX i).isUniform_cdf_comp
  have hInt : ∀ i j : Fin d, Integrable (fun ω ↦ Y ω i * Y ω j) P := fun i j ↦
    ((hY i).memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2).integrable_mul
      ((hY j).memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j
    exact spearmanGradeCorr_comm (fun ω ↦ X ω j) (fun ω ↦ X ω i) P
  · have h_entry : ∀ i j : Fin d,
        x i * (spearmanMatrix X P i j * x j) = ∫ ω, (x i * Y ω i) * (x j * Y ω j) ∂P := fun i j ↦ by
      rw [spearmanMatrix_apply, spearmanGradeCorr_eq_integral_rescaled (hX i) (hX j)]
      calc x i * ((∫ ω, Y ω i * Y ω j ∂P) * x j)
          = (x i * x j) * ∫ ω, Y ω i * Y ω j ∂P := by ring
        _ = ∫ ω, (x i * x j) * (Y ω i * Y ω j) ∂P := (integral_const_mul _ _).symm
        _ = ∫ ω, (x i * Y ω i) * (x j * Y ω j) ∂P :=
            integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hquad : star x ⬝ᵥ (spearmanMatrix X P *ᵥ x) = ∫ ω, (∑ i : Fin d, x i * Y ω i) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      simp_rw [h_entry]
      have hrow : ∀ i : Fin d, (∑ j : Fin d, ∫ ω, (x i * Y ω i) * (x j * Y ω j) ∂P) =
          ∫ ω, ∑ j : Fin d, (x i * Y ω i) * (x j * Y ω j) ∂P := fun i ↦
        (integral_finsetSum Finset.univ fun j _ ↦
          ((hInt i j).const_mul (x i * x j)).congr (.of_forall fun ω ↦ by ring)).symm
      simp_rw [hrow]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hInt i j).const_mul (x i * x j)).congr (.of_forall fun ω ↦ by ring)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- For any random vector with continuous marginal CDFs on a probability space, its Spearman rank
correlation matrix belongs to `Matrix.elliptope d`. -/
theorem spearmanMatrix_mem_elliptope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) :
    spearmanMatrix X P ∈ Matrix.elliptope d :=
  ⟨spearmanMatrix_posSemidef hX, spearmanMatrix_isStandardized hX⟩

/-- The set of all `d × d` Spearman rank correlation matrices realized by random vectors with
continuous marginal CDFs on atomless probability spaces. -/
def spearmanMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ MeasureTheory.IsAtomless P ∧
    ∃ X : Ω → Fin d → ℝ, (∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) ∧ spearmanMatrix X P = R}

/-- Definitional unfolding of `ProbabilityTheory.spearmanMatrices`. -/
theorem spearmanMatrices_def (d : ℕ) :
    spearmanMatrices d =
      {R | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ MeasureTheory.IsAtomless P ∧
        ∃ X : Ω → Fin d → ℝ, (∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) ∧
          spearmanMatrix X P = R} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.spearmanMatrices`. -/
@[simp, grind =]
theorem mem_spearmanMatrices_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ spearmanMatrices d ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ MeasureTheory.IsAtomless P ∧
        ∃ X : Ω → Fin d → ℝ, (∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) ∧
          spearmanMatrix X P = R :=
  Iff.rfl

/-- Every `d × d` Spearman rank correlation matrix belongs to `Matrix.elliptope d`. -/
theorem spearmanMatrices_subset_elliptope (d : ℕ) :
    spearmanMatrices d ⊆ Matrix.elliptope d := by
  rintro R ⟨Ω, _, P, _, _, X, hX, rfl⟩
  exact spearmanMatrix_mem_elliptope hX

/-- Any principal submatrix of a Spearman rank correlation matrix along `e : Fin m → Fin d` is a
Spearman rank correlation matrix of dimension `m`. -/
theorem submatrix_mem_spearmanMatrices {m d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ spearmanMatrices d) (e : Fin m → Fin d) :
    R.submatrix e e ∈ spearmanMatrices m := by
  rcases hR with ⟨Ω, mΩ, P, hP, hAt, X, hX, rfl⟩
  exact ⟨Ω, mΩ, P, hP, hAt, fun ω r ↦ X ω (e r), fun r ↦ hX (e r), rfl⟩

private lemma isAtomless_prod_uniformMeasure_zero_one {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) ∧
      MeasureTheory.IsAtomless (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    MeasureTheory.isAtomless_iff_nullSingletonClass.mp (isAtomless_uniformMeasure zero_lt_one)
  have _ : NullSingletonClass (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.prod.instNullSingletonClass_snd
  exact ⟨inferInstance, MeasureTheory.isAtomless_iff_nullSingletonClass.mpr inferInstance⟩

/-- Universe-polymorphic realization: for any probability space `(Ω, P)` (without requiring `Ω` to
live in `Type` or `P` to be atomless) and any random vector `X : Ω → Fin d → ℝ` with continuous
marginal CDFs, `spearmanMatrix X P ∈ spearmanMatrices d`. -/
theorem spearmanMatrix_mem_spearmanMatrices {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) :
    spearmanMatrix X P ∈ spearmanMatrices d := by
  have hX_aem : AEMeasurable X P := aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_aem).mpr inferInstance
  let μ : Measure ((Fin d → ℝ) × ℝ) := (P.map X).prod (TauCeti.Probability.uniformMeasure 0 1)
  obtain ⟨hμ_prob, hμ_at⟩ := isAtomless_prod_uniformMeasure_zero_one (P.map X)
  let Y : (Fin d → ℝ) × ℝ → Fin d → ℝ := fun p ↦ p.1
  have hfst : μ.map Prod.fst = P.map X := (measurePreserving_fst (μ := P.map X)).map_eq
  have hmap_coord : ∀ i : Fin d, μ.map (fun p ↦ Y p i) = P.map (fun ω ↦ X ω i) := fun i ↦ by
    have hcomp : (fun p : (Fin d → ℝ) × ℝ ↦ Y p i) = (fun v : Fin d → ℝ ↦ v i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX_aem]
    rfl
  have hY : ∀ i : Fin d, HasContinuousCDF (fun p ↦ Y p i) μ := fun i ↦
    ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable,
      by rw [hmap_coord i]; exact (hX i).continuous_cdf⟩
  refine ⟨(Fin d → ℝ) × ℝ, inferInstance, μ, hμ_prob, hμ_at, Y, hY, ?_⟩
  ext i j
  rw [spearmanMatrix_apply, spearmanMatrix_apply,
    spearmanGradeCorr_eq_twelve_mul_integral_sub_three (hY i) (hY j),
    spearmanGradeCorr_eq_twelve_mul_integral_sub_three (hX i) (hX j)]
  congr 2
  let f : (Fin d → ℝ) → ℝ := fun v ↦
    cdf (P.map (fun ω ↦ X ω i)) (v i) * cdf (P.map (fun ω ↦ X ω j)) (v j)
  have hf_meas : Measurable f :=
    ((monotone_cdf _).measurable.comp (measurable_pi_apply i)).mul
      ((monotone_cdf _).measurable.comp (measurable_pi_apply j))
  have hint_eq : (∫ p, f p.1 ∂μ) = ∫ ω, f (X ω) ∂P := by
    calc ∫ p, f p.1 ∂μ
        = ∫ v, f v ∂(μ.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hf_meas.aestronglyMeasurable).symm
      _ = ∫ v, f v ∂(P.map X) := by rw [hfst]
      _ = ∫ ω, f (X ω) ∂P := integral_map hX_aem hf_meas.aestronglyMeasurable
  simpa only [f, Y, hmap_coord i, hmap_coord j] using hint_eq

/-- Characterization of `spearmanMatrices d` dropping the atomlessness hypothesis on the witness
probability space. -/
theorem mem_spearmanMatrices_iff_exists_probSpace {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ spearmanMatrices d ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Ω → Fin d → ℝ,
          (∀ i, HasContinuousCDF (fun ω ↦ X ω i) P) ∧ spearmanMatrix X P = R :=
  ⟨fun ⟨Ω, mΩ, P, hP, _, X, hX, hR⟩ ↦ ⟨Ω, mΩ, P, hP, X, hX, hR⟩,
    fun ⟨_, _, _, _, _, hX, hR⟩ ↦ hR ▸ spearmanMatrix_mem_spearmanMatrices hX⟩

/-- Characterization of `spearmanMatrices d` via couplings with `U[0, 1]` marginals. -/
theorem mem_spearmanMatrices_iff_exists_uniform_unitInterval {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ spearmanMatrices d ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ U : Ω → Fin d → ℝ,
          (∀ i, pdf.IsUniform (fun ω ↦ U ω i) (Set.Icc (0 : ℝ) 1) P) ∧
          ∀ i j, 12 * (∫ ω, U ω i * U ω j ∂P) - 3 = R i j := by
  rw [mem_spearmanMatrices_iff_exists_probSpace]
  refine ⟨?_, ?_⟩
  · rintro ⟨Ω, mΩ, P, hP, X, hX, rfl⟩
    exact ⟨Ω, mΩ, P, hP, fun ω i ↦ cdf (P.map (fun ω' ↦ X ω' i)) (X ω i),
      fun i ↦ (hX i).isUniform_cdf_comp, fun i j ↦
        (spearmanGradeCorr_eq_twelve_mul_integral_sub_three (hX i) (hX j)).symm⟩
  · rintro ⟨Ω, mΩ, P, hP, U, hU, hR⟩
    refine ⟨Ω, mΩ, P, hP, U, fun i ↦ (hU i).hasContinuousCDF_of_Icc zero_lt_one, ?_⟩
    ext i j
    rw [spearmanMatrix_apply,
      spearmanGradeCorr_eq_twelve_mul_integral_sub_three_of_isUniform_Icc_zero_one (hU i) (hU j),
      hR i j]

/-- Characterization of `spearmanMatrices d` via couplings with `U[-√3, √3]` marginals. -/
theorem mem_spearmanMatrices_iff_exists_uniform_neg_sqrt_three {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ spearmanMatrices d ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ Y : Ω → Fin d → ℝ,
          (∀ i, pdf.IsUniform (fun ω ↦ Y ω i) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) ∧
          ∀ i j, ∫ ω, Y ω i * Y ω j ∂P = R i j := by
  rw [mem_spearmanMatrices_iff_exists_probSpace]
  refine ⟨?_, ?_⟩
  · rintro ⟨Ω, mΩ, P, hP, X, hX, rfl⟩
    exact ⟨Ω, mΩ, P, hP,
      fun ω i ↦ Real.sqrt 3 * (2 * cdf (P.map (fun ω' ↦ X ω' i)) (X ω i) - 1),
      fun i ↦ isUniform_Icc_neg_sqrt_three_iff.mpr (hX i).isUniform_cdf_comp, fun i j ↦
        (spearmanGradeCorr_eq_integral_rescaled (hX i) (hX j)).symm⟩
  · rintro ⟨Ω, mΩ, P, hP, Y, hY, hR⟩
    refine ⟨Ω, mΩ, P, hP, Y,
      fun i ↦ (hY i).hasContinuousCDF_of_Icc neg_sqrt_three_lt_sqrt_three, ?_⟩
    ext i j
    rw [spearmanMatrix_apply,
      spearmanGradeCorr_eq_integral_of_isUniform_Icc_neg_sqrt_three (hY i) (hY j), hR i j]

end SpearmanMatrixAndSet

/-! ### 3. Compactness, Closedness, and Convexity of `spearmanMatrices d` -/

section TopologyAndConvexity

/-- The set of Borel probability measures on `[0, 1]^d` whose coordinate marginals are all
`TauCeti.Probability.uniformMeasure 0 1`. -/
def unitCubeCouplings (d : ℕ) : Set (ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1)) :=
  {μ | ∀ i : Fin d, μ.map (fun x ↦ (x i : ℝ)) =
    (TauCeti.Probability.uniformMeasure 0 1).toProbabilityMeasure}

/-- Definitional unfolding of `ProbabilityTheory.unitCubeCouplings`. -/
theorem unitCubeCouplings_def (d : ℕ) :
    unitCubeCouplings d =
      {μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1) |
        ∀ i : Fin d, μ.map (fun x ↦ (x i : ℝ)) =
          (TauCeti.Probability.uniformMeasure 0 1).toProbabilityMeasure} :=
  rfl

/-- Characterization of `ProbabilityTheory.unitCubeCouplings` in terms of `pdf.IsUniform`. -/
@[simp, grind =]
theorem mem_unitCubeCouplings_iff {d : ℕ}
    {μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1)} :
    μ ∈ unitCubeCouplings d ↔
      ∀ i : Fin d,
        pdf.IsUniform (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) (Set.Icc (0 : ℝ) 1)
          (μ : Measure (Fin d → Set.Icc (0 : ℝ) 1)) := by
  refine forall_congr' fun i ↦ ?_
  rw [isUniform_Icc_iff_hasLaw_uniformMeasure 0 1,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]
  have hm : Measurable (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) :=
    measurable_subtypeVal.comp (measurable_pi_apply i)
  exact ⟨fun h ↦ ⟨hm.aemeasurable, h⟩, fun h ↦ h.map_eq⟩

/-- Continuous evaluation map sending a probability measure `μ` on `[0, 1]^d` to the `d × d` matrix
with `(i, j)`-entry `12 * ∫ x, (x i : ℝ) * (x j : ℝ) ∂μ - 3`. -/
def spearmanEvalMap (d : ℕ) (μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    12 * (∫ x : Fin d → Set.Icc (0 : ℝ) 1, (x i : ℝ) * (x j : ℝ)
      ∂(μ : Measure (Fin d → Set.Icc (0 : ℝ) 1))) - 3

/-- Definitional unfolding of `ProbabilityTheory.spearmanEvalMap`. -/
theorem spearmanEvalMap_def (d : ℕ) (μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1)) :
    spearmanEvalMap d μ =
      Matrix.of fun i j ↦
        12 * (∫ x : Fin d → Set.Icc (0 : ℝ) 1, (x i : ℝ) * (x j : ℝ)
          ∂(μ : Measure (Fin d → Set.Icc (0 : ℝ) 1))) - 3 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.spearmanEvalMap`. -/
@[simp, grind =]
theorem spearmanEvalMap_apply (d : ℕ) (μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1))
    (i j : Fin d) :
    spearmanEvalMap d μ i j =
      12 * (∫ x : Fin d → Set.Icc (0 : ℝ) 1, (x i : ℝ) * (x j : ℝ)
        ∂(μ : Measure (Fin d → Set.Icc (0 : ℝ) 1))) - 3 :=
  rfl

/-- The evaluation map `ProbabilityTheory.spearmanEvalMap d` is continuous with respect to weak
convergence of probability measures on `[0, 1]^d`. -/
theorem continuous_spearmanEvalMap (d : ℕ) : Continuous (spearmanEvalMap d) := by
  refine continuous_matrix fun i j ↦ ?_
  let f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ (x i : ℝ) * (x j : ℝ),
      (continuous_subtypeVal.comp (continuous_apply i)).mul
        (continuous_subtypeVal.comp (continuous_apply j))⟩
  exact (continuous_const.mul (ProbabilityMeasure.continuous_integral_of_compactSpace f)).sub
    continuous_const

/-- The set `ProbabilityTheory.unitCubeCouplings d` is closed in
`ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1)`. -/
theorem isClosed_unitCubeCouplings (d : ℕ) : IsClosed (unitCubeCouplings d) := by
  have h_eq : unitCubeCouplings d =
      ⋂ i : Fin d, {μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1) |
        μ.map (fun x ↦ (x i : ℝ)) =
          (TauCeti.Probability.uniformMeasure 0 1).toProbabilityMeasure} := by
    ext μ; simp [unitCubeCouplings_def]
  rw [h_eq]
  exact isClosed_iInter fun i ↦
    isClosed_eq (ProbabilityMeasure.continuous_map
      (continuous_subtypeVal.comp (continuous_apply i))) continuous_const

/-- The set `ProbabilityTheory.unitCubeCouplings d` is compact by Prokhorov's theorem. -/
theorem isCompact_unitCubeCouplings (d : ℕ) : IsCompact (unitCubeCouplings d) :=
  (isClosed_unitCubeCouplings d).isCompact

/-- The image of `ProbabilityTheory.unitCubeCouplings d` under `ProbabilityTheory.spearmanEvalMap d`
equals `ProbabilityTheory.spearmanMatrices d`. -/
theorem image_spearmanEvalMap_unitCubeCouplings (d : ℕ) :
    spearmanEvalMap d '' unitCubeCouplings d = spearmanMatrices d := by
  ext R
  rw [Set.mem_image, mem_spearmanMatrices_iff_exists_uniform_unitInterval]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨Fin d → Set.Icc (0 : ℝ) 1, inferInstance, (μ : Measure _), inferInstance,
      fun x i ↦ (x i : ℝ), mem_unitCubeCouplings_iff.mp hμ, fun _ _ ↦ rfl⟩
  · rintro ⟨Ω, _, P, _, U, hU, hR⟩
    let Φ : Ω → Fin d → Set.Icc (0 : ℝ) 1 := fun ω i ↦
      ⟨cdf (P.map (fun ω' ↦ U ω' i)) (U ω i), ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩
    have hX : ∀ i : Fin d, HasContinuousCDF (fun ω ↦ U ω i) P :=
      fun i ↦ (hU i).hasContinuousCDF_of_Icc zero_lt_one
    have hΦ_aem : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun i ↦
      ((hX i).continuous_cdf.measurable.comp_aemeasurable (hX i).aemeasurable).subtype_mk
    have hP_map : IsProbabilityMeasure (P.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦ_aem).mpr inferInstance
    let μ : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1) := ⟨P.map Φ, hP_map⟩
    refine ⟨μ, mem_unitCubeCouplings_iff.mpr fun i ↦ ?_, ?_⟩
    · have hm : Measurable (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) :=
        measurable_subtypeVal.comp (measurable_pi_apply i)
      refine ⟨hm.aemeasurable, ?_⟩
      have hcomp := AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hΦ_aem
      rw [ProbabilityMeasure.coe_mk, hcomp]
      exact (hX i).isUniform_cdf_comp.map_eq
    · ext i j
      rw [spearmanEvalMap_apply, ← hR i j]
      congr 2
      have h_meas : AEStronglyMeasurable
          (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ) * (x j : ℝ)) (P.map Φ) :=
        ((continuous_subtypeVal.comp (continuous_apply i)).mul
          (continuous_subtypeVal.comp (continuous_apply j))).aestronglyMeasurable
      rw [ProbabilityMeasure.coe_mk, integral_map hΦ_aem h_meas]
      refine integral_congr_ae ?_
      filter_upwards [(hU i).cdf_comp_ae_eq_self_of_Icc_zero_one,
        (hU j).cdf_comp_ae_eq_self_of_Icc_zero_one] with ω h₁ h₂
      dsimp [Φ]; rw [h₁, h₂]

/-- The set `ProbabilityTheory.spearmanMatrices d` is compact in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isCompact_spearmanMatrices (d : ℕ) : IsCompact (spearmanMatrices d) := by
  rw [← image_spearmanEvalMap_unitCubeCouplings d]
  exact (isCompact_unitCubeCouplings d).image (continuous_spearmanEvalMap d)

/-- The set `ProbabilityTheory.spearmanMatrices d` is closed in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isClosed_spearmanMatrices (d : ℕ) : IsClosed (spearmanMatrices d) :=
  (isCompact_spearmanMatrices d).isClosed

/-- The set `ProbabilityTheory.spearmanMatrices d` is convex in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem convex_spearmanMatrices (d : ℕ) : Convex ℝ (spearmanMatrices d) := by
  rw [← image_spearmanEvalMap_unitCubeCouplings d]
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let ν : Measure (Fin d → Set.Icc (0 : ℝ) 1) :=
    ENNReal.ofReal a • (μ₁ : Measure _) + ENNReal.ofReal b • (μ₂ : Measure _)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  let νP : ProbabilityMeasure (Fin d → Set.Icc (0 : ℝ) 1) := ⟨ν, hν_prob⟩
  refine ⟨νP, mem_unitCubeCouplings_iff.mpr fun i ↦ ?_, ?_⟩
  · have hm : Measurable (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ)) :=
      measurable_subtypeVal.comp (measurable_pi_apply i)
    refine ⟨hm.aemeasurable, ?_⟩
    change ν.map (fun x ↦ (x i : ℝ)) = _
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, (mem_unitCubeCouplings_iff.mp hμ₁ i).map_eq,
      (mem_unitCubeCouplings_iff.mp hμ₂ i).map_eq, ← add_smul, ← ENNReal.ofReal_add ha hb, hab,
      ENNReal.ofReal_one, one_smul]
  · ext i j
    have hf_cont : Continuous (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ) * (x j : ℝ)) :=
      (continuous_subtypeVal.comp (continuous_apply i)).mul
        (continuous_subtypeVal.comp (continuous_apply j))
    have hint₁ : Integrable (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ) * (x j : ℝ))
        (ENNReal.ofReal a • (μ₁ : Measure _)) :=
      (hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top
    have hint₂ : Integrable (fun x : Fin d → Set.Icc (0 : ℝ) 1 ↦ (x i : ℝ) * (x j : ℝ))
        (ENNReal.ofReal b • (μ₂ : Measure _)) :=
      (hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top
    simp only [spearmanEvalMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change 12 * (∫ x, (x i : ℝ) * (x j : ℝ) ∂ν) - 3 = _
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    linarith [hab]

end TopologyAndConvexity

/-! ### 4. Latent Uniform Factors and Archimedes' Theorem -/

section LatentUniformFactors

/-- A random vector `V : Ω → Fin k → ℝ` under `P` is a **latent uniform factor** for a matrix
`A : Matrix (Fin d) (Fin k) ℝ` if `P` is a probability measure, `V` has centered orthonormal `L²(P)`
coordinates (`cov[V_s, V_t; P] = δ_{s t}`), and every row projection `(A *ᵥ V) i` is
uniformly distributed on `Set.Icc (-√3) (√3)`. -/
def IsLatentUniformFactor {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (V : Ω → Fin k → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
    (∀ s, ∫ ω, V ω s ∂P = 0) ∧
    (∀ s t, cov[fun ω ↦ V ω s, fun ω ↦ V ω t; P] = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
    (∀ i, pdf.IsUniform (fun ω ↦ (A *ᵥ V ω) i) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P)

/-- Definitional unfolding of `ProbabilityTheory.IsLatentUniformFactor`. -/
theorem isLatentUniformFactor_def {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (V : Ω → Fin k → ℝ) (P : Measure Ω) :
    IsLatentUniformFactor A V P ↔
      IsProbabilityMeasure P ∧
        (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
        (∀ s, ∫ ω, V ω s ∂P = 0) ∧
        (∀ s t, cov[fun ω ↦ V ω s, fun ω ↦ V ω t; P] = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
        (∀ i, pdf.IsUniform (fun ω ↦ (A *ᵥ V ω) i) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsLatentUniformFactor`. -/
@[simp, grind =]
theorem isLatentUniformFactor_iff {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ} {P : Measure Ω} :
    IsLatentUniformFactor A V P ↔
      IsProbabilityMeasure P ∧
        (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
        (∀ s, ∫ ω, V ω s ∂P = 0) ∧
        (∀ s t, cov[fun ω ↦ V ω s, fun ω ↦ V ω t; P] = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
        (∀ i, pdf.IsUniform (fun ω ↦ (A *ᵥ V ω) i) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) P) :=
  Iff.rfl

/-- Existence of a latent uniform factor for `A : Matrix (Fin d) (Fin k) ℝ` on an atomless
probability space `(Ω, P)` with `Ω : Type`. -/
def HasLatentUniformFactor {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ MeasureTheory.IsAtomless P ∧
    ∃ V : Ω → Fin k → ℝ, IsLatentUniformFactor A V P

/-- Definitional unfolding of `ProbabilityTheory.HasLatentUniformFactor`. -/
theorem hasLatentUniformFactor_def {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    HasLatentUniformFactor A ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ MeasureTheory.IsAtomless P ∧
        ∃ V : Ω → Fin k → ℝ, IsLatentUniformFactor A V P :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.HasLatentUniformFactor`. -/
@[simp, grind =]
theorem hasLatentUniformFactor_iff {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} :
    HasLatentUniformFactor A ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ MeasureTheory.IsAtomless P ∧
        ∃ V : Ω → Fin k → ℝ, IsLatentUniformFactor A V P :=
  Iff.rfl

/-- Universe-polymorphic upgrade: any latent uniform factor `V` on an arbitrary probability space
`(Ω, P)` (without requiring `Ω : Type` or atomlessness of `P`) induces
`HasLatentUniformFactor A` via `(P.map V).prod (uniformMeasure 0 1)`. -/
theorem HasLatentUniformFactor.of_isLatentUniformFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ}
    (hV : IsLatentUniformFactor A V P) :
    HasLatentUniformFactor A := by
  have : IsProbabilityMeasure P := hV.1
  have hV_aem : AEMeasurable V P :=
    aemeasurable_pi_iff.mpr fun s ↦ (hV.2.1 s).aestronglyMeasurable.aemeasurable
  have _ : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV_aem).mpr inferInstance
  let μ : Measure ((Fin k → ℝ) × ℝ) := (P.map V).prod (TauCeti.Probability.uniformMeasure 0 1)
  obtain ⟨hμ_prob, hμ_at⟩ := isAtomless_prod_uniformMeasure_zero_one (P.map V)
  let W : (Fin k → ℝ) × ℝ → Fin k → ℝ := fun p ↦ p.1
  have hmp : MeasurePreserving Prod.fst μ (P.map V) := measurePreserving_fst (μ := P.map V)
  have hfst : μ.map Prod.fst = P.map V := hmp.map_eq
  refine ⟨(Fin k → ℝ) × ℝ, inferInstance, μ, hμ_prob, hμ_at, W, hμ_prob, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ((memLp_map_measure_iff (measurable_pi_apply s).aestronglyMeasurable hV_aem).mpr
      (hV.2.1 s)).comp_measurePreserving hmp
  · intro s
    have hm1 : (∫ p : (Fin k → ℝ) × ℝ, (fun v : Fin k → ℝ ↦ v s) p.1 ∂μ) =
        ∫ v : Fin k → ℝ, v s ∂(μ.map Prod.fst) :=
      (integral_map (μ := μ) (φ := Prod.fst) (f := fun v : Fin k → ℝ ↦ v s)
        measurable_fst.aemeasurable (measurable_pi_apply s).aestronglyMeasurable).symm
    change ∫ p : (Fin k → ℝ) × ℝ, (fun v : Fin k → ℝ ↦ v s) p.1 ∂μ = 0
    rw [hm1, hfst, integral_map hV_aem (measurable_pi_apply s).aestronglyMeasurable]
    exact hV.2.2.1 s
  · intro s t
    change cov[(fun v : Fin k → ℝ ↦ v s) ∘ Prod.fst,
      (fun v : Fin k → ℝ ↦ v t) ∘ Prod.fst; μ] = (1 : Matrix (Fin k) (Fin k) ℝ) s t
    rw [← covariance_map (measurable_pi_apply s).aestronglyMeasurable
        (measurable_pi_apply t).aestronglyMeasurable measurable_fst.aemeasurable,
      hfst, covariance_map (measurable_pi_apply s).aestronglyMeasurable
        (measurable_pi_apply t).aestronglyMeasurable hV_aem]
    exact hV.2.2.2.1 s t
  · intro i
    let row : (Fin k → ℝ) → ℝ := fun v ↦ (A *ᵥ v) i
    have hrow_cont : Continuous row :=
      continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul (continuous_apply s)
    have hcomp : (fun p : (Fin k → ℝ) × ℝ ↦ (A *ᵥ W p) i) = row ∘ Prod.fst := rfl
    refine ⟨(hrow_cont.measurable.comp measurable_fst).aemeasurable, ?_⟩
    rw [hcomp, ← Measure.map_map hrow_cont.measurable measurable_fst, hfst,
      AEMeasurable.map_map_of_aemeasurable hrow_cont.measurable.aemeasurable hV_aem]
    exact (hV.2.2.2.2 i).map_eq

private lemma memLp_dotProduct {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] {P : Measure Ω}
    {V : Ω → n → ℝ} {p : ℝ≥0∞} (hV : ∀ s : n, MemLp (fun ω ↦ V ω s) p P) (u : n → ℝ) :
    MemLp (fun ω ↦ u ⬝ᵥ V ω) p P :=
  memLp_finsetSum Finset.univ fun s _ ↦ (hV s).const_mul (u s)

private lemma integral_dotProduct {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] {P : Measure Ω}
    {V : Ω → n → ℝ} (hV : ∀ s : n, Integrable (fun ω ↦ V ω s) P) (u : n → ℝ) :
    ∫ ω, u ⬝ᵥ V ω ∂P = ∑ s : n, u s * ∫ ω, V ω s ∂P := by
  simp only [dotProduct]
  rw [integral_finsetSum Finset.univ fun s _ ↦ (hV s).const_mul (u s)]
  exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul (u s) _

private lemma integral_dotProduct_mul_dotProduct {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} {V : Ω → n → ℝ} (hV : ∀ s : n, MemLp (fun ω ↦ V ω s) 2 P)
    (u w : n → ℝ) :
    ∫ ω, (u ⬝ᵥ V ω) * (w ⬝ᵥ V ω) ∂P =
      ∑ s : n, ∑ t : n, u s * (∫ ω, V ω s * V ω t ∂P) * w t := by
  have hInt : ∀ s t : n, Integrable (fun ω ↦ V ω s * V ω t) P :=
    fun s t ↦ (hV s).integrable_mul (hV t)
  have hexp : (fun ω : Ω ↦ (u ⬝ᵥ V ω) * (w ⬝ᵥ V ω)) =
      fun ω ↦ ∑ s : n, ∑ t : n, (u s * w t) * (V ω s * V ω t) := by
    ext ω
    simp only [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun s _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ (hInt s t).const_mul (u s * w t)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t _ ↦ (hInt s t).const_mul (u s * w t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul]; ring

/-- For any latent uniform factor `V` under `P`, the second-moment matrix of `V` is the identity
matrix `1 : Matrix (Fin k) (Fin k) ℝ`. -/
theorem IsLatentUniformFactor.integral_mul_eq_one_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ}
    (hV : IsLatentUniformFactor A V P) (s t : Fin k) :
    ∫ ω, V ω s * V ω t ∂P = (1 : Matrix (Fin k) (Fin k) ℝ) s t := by
  have : IsProbabilityMeasure P := hV.1
  have hcov := hV.2.2.2.1 s t
  rw [covariance_eq_sub (hV.2.1 s) (hV.2.1 t), hV.2.2.1 s, hV.2.2.1 t] at hcov
  simpa only [Pi.mul_apply, mul_zero, sub_zero] using hcov

/-- For any latent uniform factor `V` of `A` under `P`, the second-moment matrix of `A *ᵥ V` is
`A * Aᵀ`. -/
theorem IsLatentUniformFactor.integral_mulVec_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ}
    (hV : IsLatentUniformFactor A V P) (i j : Fin d) :
    ∫ ω, (A *ᵥ V ω) i * (A *ᵥ V ω) j ∂P = (A * Aᵀ) i j := by
  simp only [Matrix.mulVec]
  rw [integral_dotProduct_mul_dotProduct hV.2.1 (A i) (A j)]
  simp only [hV.integral_mul_eq_one_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts; rw [Matrix.one_apply_ne (Ne.symm hts), mul_zero, zero_mul]
  · intro hs; exact False.elim (hs (Finset.mem_univ s))

/-- If `V` is a latent uniform factor for `A` under `P`, then the Spearman rank correlation matrix
of `ω ↦ A *ᵥ V ω` under `P` equals `A * Aᵀ`. -/
theorem IsLatentUniformFactor.spearmanMatrix_mulVec_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ}
    (hV : IsLatentUniformFactor A V P) :
    spearmanMatrix (fun ω ↦ A *ᵥ V ω) P = A * Aᵀ := by
  ext i j
  rw [spearmanMatrix_apply,
    spearmanGradeCorr_eq_integral_of_isUniform_Icc_neg_sqrt_three (hV.2.2.2.2 i) (hV.2.2.2.2 j),
    hV.integral_mulVec_mul_eq i j]

/-- Any matrix admitting a latent uniform factor `V` under `P` has unit Euclidean rows
(`A ∈ Matrix.unitRowMatrices d k`). -/
theorem IsLatentUniformFactor.mem_unitRowMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ}
    (hV : IsLatentUniformFactor A V P) :
    A ∈ Matrix.unitRowMatrices d k := by
  rw [Matrix.mem_unitRowMatrices_iff_isStandardized_mul_transpose_self]
  intro i
  have hsq : (∫ ω, ((A *ᵥ V ω) i) ^ 2 ∂P) = ∫ ω, (A *ᵥ V ω) i * (A *ᵥ V ω) i ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ sq _)
  exact (hV.integral_mulVec_mul_eq i i).symm.trans
    (hsq.symm.trans (integral_sq_eq_one_of_Icc_neg_sqrt_three (hV.2.2.2.2 i)))

/-- Any matrix satisfying `HasLatentUniformFactor A` belongs to `Matrix.unitRowMatrices d k`. -/
theorem HasLatentUniformFactor.mem_unitRowMatrices {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : HasLatentUniformFactor A) :
    A ∈ Matrix.unitRowMatrices d k := by
  rcases hA with ⟨_, _, _, _, _, _, hV⟩
  exact hV.mem_unitRowMatrices

/-- If `A` admits a latent uniform factor (`HasLatentUniformFactor A`), then `A * Aᵀ` is a
Spearman rank correlation matrix (`A * Aᵀ ∈ spearmanMatrices d`). -/
theorem HasLatentUniformFactor.mul_transpose_self_mem_spearmanMatrices {d k : ℕ}
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : HasLatentUniformFactor A) :
    A * Aᵀ ∈ spearmanMatrices d := by
  rcases hA with ⟨Ω, mΩ, P, hP, hAt, V, hV⟩
  exact ⟨Ω, mΩ, P, hP, hAt, fun ω ↦ A *ᵥ V ω,
    fun i ↦ (hV.2.2.2.2 i).hasContinuousCDF_of_Icc neg_sqrt_three_lt_sqrt_three,
    hV.spearmanMatrix_mulVec_eq⟩

/-- Truncating a latent uniform factor for `Matrix.padCols m A` (`k ≤ m`) to its first `k`
coordinates yields a latent uniform factor for `A`. -/
theorem IsLatentUniformFactor.of_padCols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d k m : ℕ} (hk : k ≤ m) {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin m → ℝ}
    (hV : IsLatentUniformFactor (Matrix.padCols m A) V P) :
    IsLatentUniformFactor A (fun ω ↦ V ω ∘ Fin.castLE hk) P := by
  refine ⟨hV.1, fun r ↦ hV.2.1 (Fin.castLE hk r), fun r ↦ hV.2.2.1 (Fin.castLE hk r),
    fun r s ↦ ?_, fun i ↦ ?_⟩
  · have hcov := hV.2.2.2.1 (Fin.castLE hk r) (Fin.castLE hk s)
    by_cases hrs : r = s
    · subst hrs; simpa using hcov
    · have hne : Fin.castLE hk r ≠ Fin.castLE hk s := fun h ↦ hrs (Fin.castLE_injective hk h)
      simpa [Matrix.one_apply, hrs, hne] using hcov
  · have heq : (fun ω ↦ (A *ᵥ (V ω ∘ Fin.castLE hk)) i) =
        fun ω ↦ (Matrix.padCols m A *ᵥ V ω) i := by
      ext ω; rw [Matrix.padCols_mulVec A hk (V ω)]; rfl
    rw [heq]; exact hV.2.2.2.2 i

/-- If `Matrix.padCols m A` admits a latent uniform factor for `k ≤ m`, then `A` admits a latent
uniform factor. -/
theorem HasLatentUniformFactor.of_padCols {d k m : ℕ} (hk : k ≤ m)
    {A : Matrix (Fin d) (Fin k) ℝ} (h : HasLatentUniformFactor (Matrix.padCols m A)) :
    HasLatentUniformFactor A := by
  obtain ⟨Ω, mΩ, P, hP, hAt, V, hV⟩ := h
  exact ⟨Ω, mΩ, P, hP, hAt, fun ω ↦ V ω ∘ Fin.castLE hk, hV.of_padCols hk⟩

private lemma isUniform_comp_fst_prod {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure α) [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {a b : ℝ} (hab : a < b) (hX : pdf.IsUniform X (Set.Icc a b) P) :
    pdf.IsUniform (fun p : Ω × α ↦ X p.1) (Set.Icc a b) (P.prod ν) := by
  have hfst : (P.prod ν).map Prod.fst = P := (measurePreserving_fst (μ := P) (ν := ν)).map_eq
  have hX_fst : AEMeasurable X ((P.prod ν).map Prod.fst) := by rw [hfst]; exact hX.aemeasurable
  have hmap : (P.prod ν).map (fun p : Ω × α ↦ X p.1) = P.map X := by
    simpa only [Function.comp_def, hfst] using
      (AEMeasurable.map_map_of_aemeasurable hX_fst measurable_fst.aemeasurable).symm
  rw [isUniform_Icc_iff_cdf_eq hab] at hX ⊢
  exact ⟨hX_fst.comp_measurable measurable_fst, fun x ↦ by rw [hmap, hX.2 x]⟩

private lemma padCols_succ_hasLatentUniformFactor {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    (h : HasLatentUniformFactor A) :
    HasLatentUniformFactor (Matrix.padCols (k + 1) A) := by
  obtain ⟨Ω, _, P, _, _, V, hV⟩ := h
  have : IsProbabilityMeasure P := hV.1
  let μI : Measure ℝ := TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)
  have _ : IsProbabilityMeasure μI :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three
  let Q : Measure (Ω × ℝ) := P.prod μI
  have hU : pdf.IsUniform (id : ℝ → ℝ) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) μI :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure _ _).mpr HasLaw.id
  have hU_lp : MemLp (id : ℝ → ℝ) 2 μI := hU.memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2
  have hU_mean : ∫ x, x ∂μI = 0 := integral_eq_zero_of_Icc_neg_sqrt_three hU
  let W : Ω × ℝ → Fin (k + 1) → ℝ := fun p r ↦
    if hr : (r : ℕ) < k then V p.1 ⟨r, hr⟩ else p.2
  have hW_lp : ∀ r : Fin (k + 1), MemLp (fun p : Ω × ℝ ↦ W p r) 2 Q := fun r ↦ by
    by_cases hr : (r : ℕ) < k
    · simp only [W, hr, ↓reduceDIte]
      exact (hV.2.1 ⟨r, hr⟩).comp_measurePreserving (measurePreserving_fst (μ := P) (ν := μI))
    · simp only [W, hr, ↓reduceDIte]
      exact hU_lp.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := μI))
  have hW_mean : ∀ r : Fin (k + 1), ∫ p : Ω × ℝ, W p r ∂Q = 0 := fun r ↦ by
    by_cases hr : (r : ℕ) < k
    · simp only [W, hr, ↓reduceDIte]
      have h1 := integral_prod_mul (μ := P) (ν := μI) (fun ω ↦ V ω ⟨r, hr⟩) (fun _ : ℝ ↦ (1 : ℝ))
      simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
      rw [h1, hV.2.2.1 ⟨r, hr⟩]
    · simp only [W, hr, ↓reduceDIte]
      have h1 := integral_prod_mul (μ := P) (ν := μI) (fun _ : Ω ↦ (1 : ℝ)) (fun x : ℝ ↦ x)
      simp only [integral_const, probReal_univ, one_smul, one_mul] at h1
      rw [h1, hU_mean]
  refine HasLatentUniformFactor.of_isLatentUniformFactor
    ⟨inferInstance, hW_lp, hW_mean, fun r s ↦ ?_, fun i ↦ ?_⟩
  · rw [covariance_eq_sub (hW_lp r) (hW_lp s), hW_mean r, hW_mean s]
    simp only [Pi.mul_apply, mul_zero, sub_zero]
    by_cases hr : (r : ℕ) < k <;> by_cases hs : (s : ℕ) < k
    · simp only [W, hr, hs, ↓reduceDIte]
      have hfst_int : (∫ p : Ω × ℝ, V p.1 ⟨r, hr⟩ * V p.1 ⟨s, hs⟩ ∂Q) =
          ∫ ω, V ω ⟨r, hr⟩ * V ω ⟨s, hs⟩ ∂P := by
        simpa using integral_prod_mul (μ := P) (ν := μI)
          (fun ω ↦ V ω ⟨r, hr⟩ * V ω ⟨s, hs⟩) (fun _ : ℝ ↦ (1 : ℝ))
      rw [hfst_int, hV.integral_mul_eq_one_apply ⟨r, hr⟩ ⟨s, hs⟩]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : (⟨r, hr⟩ : Fin k) ≠ ⟨s, hs⟩ := fun h ↦ hrs (Fin.ext (Fin.mk.inj h))
        rw [Matrix.one_apply_ne hrs, Matrix.one_apply_ne hne]
    · simp only [W, hr, hs, ↓reduceDIte]
      have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
      rw [Matrix.one_apply_ne hrs,
        integral_prod_mul (μ := P) (ν := μI) (fun ω ↦ V ω ⟨r, hr⟩) (fun x : ℝ ↦ x),
        hV.2.2.1 ⟨r, hr⟩, zero_mul]
    · simp only [W, hr, hs, ↓reduceDIte]
      have hrs : r ≠ s := fun h ↦ hr (h.symm ▸ hs)
      have hcomm : (∫ p : Ω × ℝ, p.2 * V p.1 ⟨s, hs⟩ ∂Q) =
          ∫ p : Ω × ℝ, V p.1 ⟨s, hs⟩ * p.2 ∂Q :=
        integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
      rw [Matrix.one_apply_ne hrs, hcomm,
        integral_prod_mul (μ := P) (ν := μI) (fun ω ↦ V ω ⟨s, hs⟩) (fun x : ℝ ↦ x),
        hV.2.2.1 ⟨s, hs⟩, zero_mul]
    · simp only [W, hr, hs, ↓reduceDIte]
      have hrs : r = s := Fin.ext ((Nat.le_antisymm (Nat.le_of_lt_succ r.isLt) (not_lt.mp hr)).trans
        (Nat.le_antisymm (Nat.le_of_lt_succ s.isLt) (not_lt.mp hs)).symm)
      have hsnd_int : (∫ p : Ω × ℝ, p.2 * p.2 ∂Q) = ∫ x : ℝ, (id x) ^ 2 ∂μI := by
        have h1 := integral_prod_mul (μ := P) (ν := μI) (fun _ : Ω ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ 2)
        simpa [sq] using h1
      rw [hrs, Matrix.one_apply_eq, hsnd_int, integral_sq_eq_one_of_Icc_neg_sqrt_three hU]
  · have h_mv : (fun p : Ω × ℝ ↦ (Matrix.padCols (k + 1) A *ᵥ W p) i) =
        fun p : Ω × ℝ ↦ (A *ᵥ V p.1) i := by
      ext p; rw [Matrix.padCols_mulVec A (Nat.le_succ k) (W p)]
      congr 1; ext ⟨r, hr⟩; simp [W, hr, Fin.castLE]
    rw [h_mv]
    exact isUniform_comp_fst_prod μI neg_sqrt_three_lt_sqrt_three (hV.2.2.2.2 i)

/-- Padding a matrix `A : Matrix (Fin d) (Fin k) ℝ` with zero columns up to `m ≥ k` preserves the
existence of a latent uniform factor (`HasLatentUniformFactor`). -/
theorem HasLatentUniformFactor.padCols {d k m : ℕ} (hk : k ≤ m)
    {A : Matrix (Fin d) (Fin k) ℝ} (h : HasLatentUniformFactor A) :
    HasLatentUniformFactor (Matrix.padCols m A) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => simpa only [Nat.add_zero, Matrix.padCols_self] using h
  | succ n ih =>
    have hpad : Matrix.padCols (k + (n + 1)) A =
        Matrix.padCols (k + n + 1) (Matrix.padCols (k + n) A) := by
      ext i ⟨j, hj⟩
      by_cases hjk : j < k
      · simp [Matrix.padCols_apply_of_lt, hjk, Nat.lt_of_lt_of_le hjk (Nat.le_add_right k n)]
      · by_cases hjkn : j < k + n
        · simp [Matrix.padCols_apply_of_lt, Matrix.padCols_apply_of_ge, not_lt.mp hjk, hjkn]
        · simp [Matrix.padCols_apply_of_ge, not_lt.mp hjk, not_lt.mp hjkn]
    rw [hpad]
    exact padCols_succ_hasLatentUniformFactor (ih (Nat.le_add_right k n))

/-- Orthogonal invariance of latent uniform factors: if `V` is a latent uniform factor for
`A * Q` where `Q * Qᵀ = 1`, then `fun ω ↦ Q *ᵥ V ω` is a latent uniform factor for `A`. -/
theorem IsLatentUniformFactor.mul_orthogonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q * Qᵀ = 1)
    {V : Ω → Fin m → ℝ} (hV : IsLatentUniformFactor (A * Q) V P) :
    IsLatentUniformFactor A (fun ω ↦ Q *ᵥ V ω) P := by
  have : IsProbabilityMeasure P := hV.1
  have hQV_lp : ∀ r : Fin m, MemLp (fun ω ↦ (Q *ᵥ V ω) r) 2 P :=
    fun r ↦ memLp_dotProduct hV.2.1 (Q r)
  have hQV_mean : ∀ r : Fin m, ∫ ω, (Q *ᵥ V ω) r ∂P = 0 := fun r ↦ by
    simp only [Matrix.mulVec]
    rw [integral_dotProduct (fun s ↦ (hV.2.1 s).integrable one_le_two) (Q r)]
    simp [hV.2.2.1]
  refine ⟨hV.1, hQV_lp, hQV_mean, fun r s ↦ ?_, fun i ↦ ?_⟩
  · rw [covariance_eq_sub (hQV_lp r) (hQV_lp s), hQV_mean r, hQV_mean s]
    simp only [Pi.mul_apply, mul_zero, sub_zero, Matrix.mulVec]
    rw [integral_dotProduct_mul_dotProduct hV.2.1 (Q r) (Q s)]
    have h_sum : (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        Q r t₁ * (∫ ω, V ω t₁ * V ω t₂ ∂P) * Q s t₂) = (Q * Qᵀ) r s := by
      simp only [hV.integral_mul_eq_one_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.sum_eq_single t₁]
      · simp
      · intro t₂ _ ht₂; rw [Matrix.one_apply_ne (Ne.symm ht₂), mul_zero, zero_mul]
      · intro ht₁; exact False.elim (ht₁ (Finset.mem_univ t₁))
    rw [h_sum, hQ]
  · have heq : (fun ω ↦ (A *ᵥ (Q *ᵥ V ω)) i) = fun ω ↦ ((A * Q) *ᵥ V ω) i := by
      ext ω; rw [Matrix.mulVec_mulVec]
    rw [heq]; exact hV.2.2.2.2 i

/-- If `A * Q` admits a latent uniform factor for an orthogonal matrix `Q` (`Q * Qᵀ = 1`), then
`A` admits a latent uniform factor. -/
theorem HasLatentUniformFactor.of_mul_orthogonal {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (h : HasLatentUniformFactor (A * Q)) :
    HasLatentUniformFactor A := by
  obtain ⟨Ω, mΩ, P, hP, hAt, V, hV⟩ := h
  exact ⟨Ω, mΩ, P, hP, hAt, fun ω ↦ Q *ᵥ V ω, hV.mul_orthogonal hQ⟩

/-- **Archimedes' theorem as a latent uniform factor**: for any unit-row matrix
`A ∈ Matrix.unitRowMatrices d 3`, the rescaled 3D unit-sphere coordinate vector
`u ↦ √3 • unitSphereCoordVec3 u` is a latent uniform factor for `A` under
`unitSphereUniformMeasure3`. -/
theorem isLatentUniformFactor_sqrt_three_unitSphere3 {d : ℕ}
    {A : Matrix (Fin d) (Fin 3) ℝ} (hA : A ∈ Matrix.unitRowMatrices d 3) :
    IsLatentUniformFactor A (fun u ↦ Real.sqrt 3 • unitSphereCoordVec3 u)
      unitSphereUniformMeasure3 := by
  have hV_lp : ∀ s : Fin 3,
      MemLp (fun u ↦ (Real.sqrt 3 • unitSphereCoordVec3 u) s) 2 unitSphereUniformMeasure3 := by
    intro s
    have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (Real.sqrt 3 • unitSphereCoordVec3 u) s) := by
      simp only [Pi.smul_apply, smul_eq_mul, unitSphereCoordVec3_apply]
      exact continuous_const.mul ((PiLp.continuous_apply 2 _ s).comp continuous_subtypeVal)
    refine MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt 3) (.of_forall fun u ↦ ?_)
    have hle : |(u : EuclideanSpace ℝ (Fin 3)) s| ≤ 1 := by
      simpa [norm_eq_of_mem_sphere u] using PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 3)) s
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    simp only [Pi.smul_apply, smul_eq_mul, unitSphereCoordVec3_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left hle hpos).trans_eq (mul_one _)
  refine ⟨inferInstance, hV_lp, integral_sqrt_three_smul_unitSphereCoordVec3,
    fun s t ↦ ?_, fun i ↦ isUniform_mulVec_uniformSphere3_neg_sqrt_three A i
      (Matrix.mem_unitRowMatrices_iff.mp hA i)⟩
  rw [covariance_eq_sub (hV_lp s) (hV_lp t), integral_sqrt_three_smul_unitSphereCoordVec3 s,
    integral_sqrt_three_smul_unitSphereCoordVec3 t, mul_zero, sub_zero]
  simpa [Pi.mul_apply, Matrix.one_apply] using
    integral_mul_sqrt_three_smul_unitSphereCoordVec3 s t

/-- Every unit-row matrix `A ∈ Matrix.unitRowMatrices d 3` admits a latent uniform factor
(`HasLatentUniformFactor A`). -/
theorem hasLatentUniformFactor_of_mem_unitRowMatrices_three {d : ℕ}
    {A : Matrix (Fin d) (Fin 3) ℝ} (hA : A ∈ Matrix.unitRowMatrices d 3) :
    HasLatentUniformFactor A :=
  ⟨_, _, unitSphereUniformMeasure3, inferInstance, isAtomless_unitSphereUniformMeasure3,
    _, isLatentUniformFactor_sqrt_three_unitSphere3 hA⟩

/-- Every unit-row matrix `A ∈ Matrix.unitRowMatrices d k` with `k ≤ 3` admits a latent uniform
factor (`HasLatentUniformFactor A`). -/
theorem hasLatentUniformFactor_of_unitRows_le_three {d k : ℕ} (hk : k ≤ 3)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : A ∈ Matrix.unitRowMatrices d k) :
    HasLatentUniformFactor A :=
  (hasLatentUniformFactor_of_mem_unitRowMatrices_three
    (Matrix.padCols_mem_unitRowMatrices hA hk)).of_padCols hk

end LatentUniformFactors

/-! ### 5. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Positive witness: the `2 × 2` identity matrix admits a latent uniform factor. -/
theorem hasLatentUniformFactor_one_two :
    HasLatentUniformFactor (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine hasLatentUniformFactor_of_unitRows_le_three (by decide : 2 ≤ 3) ?_
  rw [Matrix.mem_unitRowMatrices_iff]
  intro i
  fin_cases i <;> simp [Matrix.one_apply]

/-- Positive witness: the `2 × 2` identity matrix is a Spearman rank correlation matrix. -/
theorem one_mem_spearmanMatrices_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ spearmanMatrices 2 := by
  simpa using hasLatentUniformFactor_one_two.mul_transpose_self_mem_spearmanMatrices

/-- Negative witness: the `2 × 2` zero matrix is not a Spearman rank correlation matrix. -/
theorem zero_notMem_spearmanMatrices_two :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ spearmanMatrices 2 := by
  intro h0
  have hdiag := Matrix.diag_eq_one_of_mem_elliptope (spearmanMatrices_subset_elliptope 2 h0) 0
  simp at hdiag

/-- Negative witness: the `2 × 2` zero matrix admits no latent uniform factor. -/
theorem not_hasLatentUniformFactor_zero_two :
    ¬ HasLatentUniformFactor (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h0
  have hrow := Matrix.mem_unitRowMatrices_iff.mp h0.mem_unitRowMatrices 0
  simp at hrow

end Witnesses

end ProbabilityTheory

end
