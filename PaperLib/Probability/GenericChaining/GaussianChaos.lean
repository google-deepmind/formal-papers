module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Probability.GenericChaining.Basic
public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.BanachLocalTheory.GaussianTail
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Suprema of Gaussian Chaos Processes: Definitions, Second Moments, and Decoupling

This module develops the foundational definitions, exact second-moment identities, and Gaussian
decoupling infrastructure for the Krahmer–Mendelson–Rauhut (2014) inequality for suprema of
real and proper complex Gaussian chaos processes `sup_{A ∈ 𝒜} |‖A ξ‖₂² - ‖A‖_F²|`.
The finite-set `L^p` generic chaining bootstrap (`finset_real_gaussianChaos_lp_le`), exponential
tail bounds, extension to bounded matrix sets, and the complex chaos theorem via realification
are proved in `PaperLib.Probability.GenericChaining.GaussianChaosTail`.

## Main declarations

- `ProbabilityTheory.matrixFrobRadius`, `ProbabilityTheory.matrixOpRadius`,
  `ProbabilityTheory.matrixOpDist`, `ProbabilityTheory.matrixChaosSup`:
  Frobenius and `ℓ²`-operator radii, operator distance, and Gaussian chaos supremum on sets of
  matrices over an `RCLike` field `𝕜` (using canonical `Matrix.matrixFrobNorm`).
- `ProbabilityTheory.integral_norm_sq_mulVec_pi_gaussianReal`,
  `ProbabilityTheory.map_sqrt_two_complexToRealPi_properComplexGaussianMeasure`,
  `ProbabilityTheory.matrixFrobNorm_realifyScaled`,
  `ProbabilityTheory.norm_sq_mulVec_realifyScaled`,
  `ProbabilityTheory.integral_norm_sq_mulVec_properComplexGaussianMeasure`:
  exact second-moment identity `𝔼[‖A ξ‖₂²] = ‖A‖_F²` for standard real and proper
  complex Gaussian vectors and the realification bridge lemmas.
- `ProbabilityTheory.integrable_rpow_of_subgaussian_tail`,
  `ProbabilityTheory.integrable_norm_mulVec_rpow_pi_gaussianReal`,
  `ProbabilityTheory.integrable_finset_chaos_rpow`,
  `ProbabilityTheory.decoupling_finset_real_gaussianChaos_lp_le`,
  `ProbabilityTheory.measureReal_abs_inner_gt_pi_gaussianReal`,
  `ProbabilityTheory.integral_abs_inner_rpow_le_pi_gaussianReal`,
  `ProbabilityTheory.norm_mulVec_lp_le_pi_gaussianReal`,
  `ProbabilityTheory.inner_mulVec_eq_dot_transpose`,
  `ProbabilityTheory.norm_transpose_mulVec_le`,
  `ProbabilityTheory.single_matrix_decoupled_lp_le`:
  reusable sub-Gaussian `L^p` tail integration, Gaussian orthogonal decoupling for finite-set
  matrix chaos, linear/norm `L^p` Gaussian moment bounds, and single-matrix decoupled bounds.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace ProbabilityTheory

/-! ### 1. Matrix Radii, Chaos Supremum, and Second Moments -/

section MatrixChaosDefs

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]

/-- The Frobenius radius `d_F(𝒜) = sup_{A ∈ 𝒜} ‖A‖_F` of a set of matrices `𝒜`. -/
noncomputable def matrixFrobRadius (𝒜 : Set (Matrix m k 𝕜)) : ℝ :=
  sSup (Matrix.matrixFrobNorm '' 𝒜)

theorem matrixFrobRadius_def (𝒜 : Set (Matrix m k 𝕜)) :
    matrixFrobRadius 𝒜 = sSup (Matrix.matrixFrobNorm '' 𝒜) := by
  rfl

/-- The `ℓ²`-operator radius `d₂(𝒜) = sup_{A ∈ 𝒜} ‖A‖₂` of a matrix set `𝒜`. -/
noncomputable def matrixOpRadius [DecidableEq k] (𝒜 : Set (Matrix m k 𝕜)) : ℝ :=
  sSup ((fun A : Matrix m k 𝕜 ↦ ‖A‖) '' 𝒜)

theorem matrixOpRadius_def [DecidableEq k] (𝒜 : Set (Matrix m k 𝕜)) :
    matrixOpRadius 𝒜 = sSup ((fun A : Matrix m k 𝕜 ↦ ‖A‖) '' 𝒜) := by
  rfl

/-- The `ℓ²`-operator distance `d₂(A, B) = ‖A - B‖₂` on `Matrix m k 𝕜`. -/
noncomputable def matrixOpDist [DecidableEq k] (A B : Matrix m k 𝕜) : ℝ :=
  ‖A - B‖

theorem matrixOpDist_def [DecidableEq k] (A B : Matrix m k 𝕜) :
    matrixOpDist A B = ‖A - B‖ := by
  rfl

/-- The Gaussian chaos supremum `sup_{A ∈ 𝒜} |‖A ξ‖₂² - ‖A‖_F²|` at `ξ : k → 𝕜`. -/
noncomputable def matrixChaosSup (𝒜 : Set (Matrix m k 𝕜)) (ξ : k → 𝕜) : ℝ :=
  sSup ((fun A : Matrix m k 𝕜 ↦
    |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) '' 𝒜)

theorem matrixChaosSup_def (𝒜 : Set (Matrix m k 𝕜)) (ξ : k → 𝕜) :
    matrixChaosSup 𝒜 ξ =
      sSup ((fun A : Matrix m k 𝕜 ↦
        |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) '' 𝒜) := by
  rfl

@[simp]
theorem matrixFrobRadius_empty : matrixFrobRadius (∅ : Set (Matrix m k 𝕜)) = 0 := by
  simp [matrixFrobRadius_def]

@[simp]
theorem matrixOpRadius_empty [DecidableEq k] :
    matrixOpRadius (∅ : Set (Matrix m k 𝕜)) = 0 := by
  simp [matrixOpRadius_def]

@[simp]
theorem matrixChaosSup_empty (ξ : k → 𝕜) :
    matrixChaosSup (∅ : Set (Matrix m k 𝕜)) ξ = 0 := by
  simp [matrixChaosSup_def]

@[simp]
theorem matrixOpDist_self [DecidableEq k] (A : Matrix m k 𝕜) : matrixOpDist A A = 0 := by
  simp [matrixOpDist_def]

theorem matrixOpDist_nonneg [DecidableEq k] (A B : Matrix m k 𝕜) : 0 ≤ matrixOpDist A B :=
  norm_nonneg _

theorem matrixOpDist_comm [DecidableEq k] (A B : Matrix m k 𝕜) :
    matrixOpDist A B = matrixOpDist B A :=
  norm_sub_rev A B

theorem matrixOpDist_triangle [DecidableEq k] (A B C : Matrix m k 𝕜) :
    matrixOpDist A C ≤ matrixOpDist A B + matrixOpDist B C :=
  norm_sub_le_norm_sub_add_norm_sub A B C

private lemma continuous_chaos_matrix (ξ : k → 𝕜) :
    Continuous (fun A : Matrix m k 𝕜 ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) := by
  have hmul : Continuous (fun A : Matrix m k 𝕜 ↦ WithLp.toLp 2 (A.mulVec ξ)) :=
    (EuclideanSpace.equiv m 𝕜).symm.continuous.comp <| continuous_pi fun i ↦ by
      change Continuous (fun A : Matrix m k 𝕜 ↦ ∑ j : k, A i j * ξ j); fun_prop
  exact ((hmul.norm.pow 2).sub (Matrix.continuous_matrixFrobNorm.pow 2)).abs

theorem bddAbove_matrixFrobNorm_image [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) : BddAbove (Matrix.matrixFrobNorm '' 𝒜) :=
  have := FiniteDimensional.proper 𝕜 (Matrix m k 𝕜)
  (hbdd.isCompact_closure.image Matrix.continuous_matrixFrobNorm).bddAbove.mono
    (Set.image_mono subset_closure)

theorem bddAbove_l2_opNorm_image [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) : BddAbove ((fun A : Matrix m k 𝕜 ↦ ‖A‖) '' 𝒜) :=
  have := FiniteDimensional.proper 𝕜 (Matrix m k 𝕜)
  (hbdd.isCompact_closure.image continuous_norm).bddAbove.mono (Set.image_mono subset_closure)

theorem bddAbove_chaos_image [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) (ξ : k → 𝕜) :
    BddAbove ((fun A : Matrix m k 𝕜 ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) '' 𝒜) :=
  have := FiniteDimensional.proper 𝕜 (Matrix m k 𝕜)
  (hbdd.isCompact_closure.image (continuous_chaos_matrix ξ)).bddAbove.mono
    (Set.image_mono subset_closure)

theorem matrixFrobRadius_nonneg (𝒜 : Set (Matrix m k 𝕜)) : 0 ≤ matrixFrobRadius 𝒜 :=
  Real.sSup_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ Matrix.matrixFrobNorm_nonneg A

theorem matrixOpRadius_nonneg [DecidableEq k] (𝒜 : Set (Matrix m k 𝕜)) :
    0 ≤ matrixOpRadius 𝒜 :=
  Real.sSup_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ norm_nonneg A

theorem matrixChaosSup_nonneg (𝒜 : Set (Matrix m k 𝕜)) (ξ : k → 𝕜) :
    0 ≤ matrixChaosSup 𝒜 ξ :=
  Real.sSup_nonneg fun _ ⟨_, _, hA⟩ ↦ hA ▸ abs_nonneg _

theorem matrixFrobNorm_le_matrixFrobRadius [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) {A : Matrix m k 𝕜} (hA : A ∈ 𝒜) :
    Matrix.matrixFrobNorm A ≤ matrixFrobRadius 𝒜 :=
  le_csSup (bddAbove_matrixFrobNorm_image hbdd) ⟨A, hA, rfl⟩

theorem l2_opNorm_le_matrixOpRadius [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) {A : Matrix m k 𝕜} (hA : A ∈ 𝒜) :
    ‖A‖ ≤ matrixOpRadius 𝒜 :=
  le_csSup (bddAbove_l2_opNorm_image hbdd) ⟨A, hA, rfl⟩

theorem abs_norm_sq_sub_frob_le_matrixChaosSup [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (hbdd : Bornology.IsBounded 𝒜) {A : Matrix m k 𝕜} (hA : A ∈ 𝒜) (ξ : k → 𝕜) :
    |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2| ≤ matrixChaosSup 𝒜 ξ :=
  le_csSup (bddAbove_chaos_image hbdd ξ) ⟨A, hA, rfl⟩

theorem matrixFrobRadius_le_iff [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (h𝒜 : 𝒜.Nonempty) (hbdd : Bornology.IsBounded 𝒜) {r : ℝ} :
    matrixFrobRadius 𝒜 ≤ r ↔ ∀ A ∈ 𝒜, Matrix.matrixFrobNorm A ≤ r :=
  ⟨fun h _ hA ↦ (matrixFrobNorm_le_matrixFrobRadius hbdd hA).trans h,
   fun h ↦ csSup_le (h𝒜.image _) fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ h A hA⟩

theorem matrixOpRadius_le_iff [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (h𝒜 : 𝒜.Nonempty) (hbdd : Bornology.IsBounded 𝒜) {r : ℝ} :
    matrixOpRadius 𝒜 ≤ r ↔ ∀ A ∈ 𝒜, ‖A‖ ≤ r :=
  ⟨fun h _ hA ↦ (l2_opNorm_le_matrixOpRadius hbdd hA).trans h,
   fun h ↦ csSup_le (h𝒜.image _) fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ h A hA⟩

theorem matrixChaosSup_le_iff [DecidableEq k] {𝒜 : Set (Matrix m k 𝕜)}
    (h𝒜 : 𝒜.Nonempty) (hbdd : Bornology.IsBounded 𝒜) (ξ : k → 𝕜) {r : ℝ} :
    matrixChaosSup 𝒜 ξ ≤ r ↔
      ∀ A ∈ 𝒜, |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2| ≤ r :=
  ⟨fun h _ hA ↦ (abs_norm_sq_sub_frob_le_matrixChaosSup hbdd hA ξ).trans h,
   fun h ↦ csSup_le (h𝒜.image _) fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ h A hA⟩

end MatrixChaosDefs

section SecondMoments

variable {m k : Type*} [Fintype m] [Fintype k]

/-- Exact second moment for a real standard Gaussian vector `ξ ~ N(0, I_k)`:
`𝔼[‖A ξ‖₂²] = ‖A‖_F²`. -/
theorem integral_norm_sq_mulVec_pi_gaussianReal (A : Matrix m k ℝ) :
    ∫ ξ : k → ℝ, ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1) =
      Matrix.matrixFrobNorm A ^ 2 := by
  classical
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hrow : ∀ i : m,
      ∫ ξ : k → ℝ, (A.mulVec ξ i) ^ 2 ∂μ = ∑ j : k, (A i j) ^ 2 := fun i ↦ by
    have hlin : ∀ ξ : k → ℝ,
        A.mulVec ξ i = ⟪WithLp.toLp 2 (fun j ↦ A i j), WithLp.toLp 2 ξ⟫ := fun ξ ↦ by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    simp_rw [hlin]
    rw [show ∫ ξ : k → ℝ, ⟪WithLp.toLp 2 (fun j ↦ A i j), WithLp.toLp 2 ξ⟫ ^ 2 ∂μ =
        ∫ x : EuclideanSpace ℝ k, ⟪WithLp.toLp 2 (fun j ↦ A i j), x⟫ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ k) by
      rw [← map_pi_eq_stdGaussian (ι := k), integral_map (by fun_prop) (by fun_prop)]]
    have hgauss := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ k))
      (innerSL ℝ (WithLp.toLp 2 (fun j ↦ A i j)))
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at hgauss
    have h1 := TauCeti.Probability.integral_sq_gaussianReal 0
      (‖WithLp.toLp 2 (fun j ↦ A i j)‖ ^ 2).toNNReal
    rw [show gaussianReal 0 (‖WithLp.toLp 2 (fun j ↦ A i j)‖ ^ 2).toNNReal =
        (stdGaussian (EuclideanSpace ℝ k)).map (innerSL ℝ (WithLp.toLp 2 (fun j ↦ A i j))) by
      simpa using hgauss.symm, integral_map (by fun_prop) (by fun_prop),
      Real.coe_toNNReal _ (sq_nonneg _), zero_pow (by decide), add_zero] at h1
    exact h1.trans (by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs])
  have hint_row : ∀ i : m, Integrable (fun ξ : k → ℝ ↦ (A.mulVec ξ i) ^ 2) μ :=
    fun i ↦ by
      have hmem : MemLp (fun ξ : k → ℝ ↦ A.mulVec ξ i) 2 μ := by
        simpa [Matrix.mulVec, dotProduct] using memLp_finsetSum Finset.univ fun j _ ↦
          ((memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving
            (measurePreserving_eval (fun _ : k ↦ gaussianReal 0 1) j)).const_mul (A i j)
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  have hnorm_eq : (fun ξ : k → ℝ ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2) =
      fun ξ : k → ℝ ↦ ∑ i : m, (A.mulVec ξ i) ^ 2 := by
    ext ξ; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, integral_finsetSum _ fun i _ ↦ hint_row i]
  simp_rw [hrow, Matrix.matrixFrobNorm_sq, Real.norm_eq_abs, sq_abs]

/-- Pushforward of the standard proper complex Gaussian measure `ℂN(0, I_k)` under
`ξ ↦ √2 • complexToRealPi k ξ` equals the standard real Gaussian product measure on `k ⊕ k`. -/
theorem map_sqrt_two_complexToRealPi_properComplexGaussianMeasure [DecidableEq k] :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : k → ℂ) (1 : Matrix k k ℂ)).map
        (fun ξ : k → ℂ ↦ Real.sqrt 2 • TauCeti.complexToRealPi k ξ) =
      Measure.pi fun _ : k ⊕ k ↦ gaussianReal 0 1 := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure (0 : k → ℂ) (1 : Matrix k k ℂ)
  have hreal : μ.map (TauCeti.complexToRealEuclidean k) =
      multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (k ⊕ k) (k ⊕ k) ℝ)) := by
    rw [TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure]
    simp [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one]
  have hsmul : (μ.map (TauCeti.complexToRealEuclidean k)).map
      (fun x : EuclideanSpace ℝ (k ⊕ k) ↦ Real.sqrt 2 • x) =
      stdGaussian (EuclideanSpace ℝ (k ⊕ k)) := by
    rw [hreal]
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (k ⊕ k))
      ((Matrix.PosSemidef.one (n := k ⊕ k)).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      0 (Real.sqrt 2)
    simp only [zero_add, smul_zero, Real.sq_sqrt zero_le_two, smul_smul] at haff
    rwa [show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, multivariateGaussian_zero_one] at haff
  have hpi : (stdGaussian (EuclideanSpace ℝ (k ⊕ k))).map WithLp.ofLp =
      Measure.pi fun _ : k ⊕ k ↦ gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  rw [← hpi, ← hsmul, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext ξ i; simp

/-- The scaled realification `(1 / √2) • A.realify` preserves Frobenius norm. -/
theorem matrixFrobNorm_realifyScaled (A : Matrix m k ℂ) :
    Matrix.matrixFrobNorm ((1 / Real.sqrt 2 : ℝ) • A.realify) = Matrix.matrixFrobNorm A := by
  have hsq : Matrix.matrixFrobNorm ((1 / Real.sqrt 2 : ℝ) • A.realify) ^ 2 =
      Matrix.matrixFrobNorm A ^ 2 := by
    have hscale : (1 / Real.sqrt 2 : ℝ) ^ 2 = (2⁻¹ : ℝ) := by
      rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]
    rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), hscale,
      ← Finset.mul_sum, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      Real.norm_eq_abs, sq_abs, neg_sq, RCLike.re_to_complex, RCLike.im_to_complex]
    have hsum : ∑ i : m, (∑ j : k, (A i j).re ^ 2 + ∑ j : k, (A i j).im ^ 2) +
        ∑ i : m, (∑ j : k, (A i j).im ^ 2 + ∑ j : k, (A i j).re ^ 2) =
        2 * ∑ i : m, ∑ j : k, ‖A i j‖ ^ 2 := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsum]; ring
  nlinarith [Matrix.matrixFrobNorm_nonneg ((1 / Real.sqrt 2 : ℝ) • A.realify),
    Matrix.matrixFrobNorm_nonneg A]

/-- Scaled realification preserves the squared `ℓ²` norm of `A.mulVec ξ`. -/
theorem norm_sq_mulVec_realifyScaled (A : Matrix m k ℂ) (ξ : k → ℂ) :
    ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 =
      ‖WithLp.toLp 2 (((1 / Real.sqrt 2 : ℝ) • A.realify).mulVec
        (Real.sqrt 2 • TauCeti.complexToRealPi k ξ))‖ ^ 2 := by
  have hvec : ((1 / Real.sqrt 2 : ℝ) • A.realify).mulVec
      (Real.sqrt 2 • TauCeti.complexToRealPi k ξ) = TauCeti.complexToRealPi m (A.mulVec ξ) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two), one_smul,
      TauCeti.complexToRealPi_mulVec]
  rw [hvec, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [TauCeti.complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr,
    Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Exact second moment for a standard proper complex Gaussian vector `ξ ~ ℂN(0, I_k)`:
`𝔼[‖A ξ‖₂²] = ‖A‖_F²`. -/
theorem integral_norm_sq_mulVec_properComplexGaussianMeasure [DecidableEq k] (A : Matrix m k ℂ) :
    ∫ ξ : k → ℂ, ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : k → ℂ) (1 : Matrix k k ℂ) =
      Matrix.matrixFrobNorm A ^ 2 := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure (0 : k → ℂ) (1 : Matrix k k ℂ)
  let B : Matrix (m ⊕ m) (k ⊕ k) ℝ := (1 / Real.sqrt 2) • A.realify
  have hcont_f :
      Continuous (fun ξ : k → ℂ ↦ Real.sqrt 2 • TauCeti.complexToRealPi k ξ) := by
    fun_prop
  have hcont_g : Continuous (fun x : k ⊕ k → ℝ ↦ ‖WithLp.toLp 2 (B.mulVec x)‖ ^ 2) :=
    ((EuclideanSpace.equiv (m ⊕ m) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      change Continuous (fun x : k ⊕ k → ℝ ↦ ∑ j : k ⊕ k, B i j * x j)
      fun_prop).norm.pow 2
  calc ∫ ξ : k → ℂ, ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 ∂μ
      = ∫ ξ : k → ℂ,
          ‖WithLp.toLp 2 (B.mulVec (Real.sqrt 2 • TauCeti.complexToRealPi k ξ))‖ ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ (norm_sq_mulVec_realifyScaled A))
    _ = ∫ x : k ⊕ k → ℝ, ‖WithLp.toLp 2 (B.mulVec x)‖ ^ 2
          ∂(μ.map (fun ξ : k → ℂ ↦ Real.sqrt 2 • TauCeti.complexToRealPi k ξ)) :=
        (integral_map hcont_f.measurable.aemeasurable hcont_g.aestronglyMeasurable).symm
    _ = ∫ x : k ⊕ k → ℝ, ‖WithLp.toLp 2 (B.mulVec x)‖ ^ 2
          ∂(Measure.pi fun _ : k ⊕ k ↦ gaussianReal 0 1) := by
        rw [map_sqrt_two_complexToRealPi_properComplexGaussianMeasure]
    _ = Matrix.matrixFrobNorm B ^ 2 := integral_norm_sq_mulVec_pi_gaussianReal B
    _ = Matrix.matrixFrobNorm A ^ 2 := by rw [matrixFrobNorm_realifyScaled]

end SecondMoments

/-! ### 2. `L^p` Tail Integration, Gaussian Orthogonal Decoupling, and Moment Helpers -/

private lemma continuous_toLp_mulVec_real {m k : Type*} [Fintype k] (A : Matrix m k ℝ) :
    Continuous (fun ξ : k → ℝ ↦ WithLp.toLp 2 (A.mulVec ξ)) :=
  (EuclideanSpace.equiv m ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
    change Continuous (fun ξ : k → ℝ ↦ ∑ j : k, A i j * ξ j); fun_prop

section RealChaosDecoupling

variable {m k : Type*} [Fintype m] [Fintype k]

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simpa only [Finset.sup'_cons ht] using (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma abs_sub_sq_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    |a - b| ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hp0 : 0 < p := by linarith
  have habs : |a - b| ≤ a + b := by simpa [abs_of_nonneg ha, abs_of_nonneg hb] using abs_sub a b
  have hconv := (convexOn_rpow hp).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  have hlhs : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p = (2 : ℝ) ^ (-p) * (a + b) ^ p := by
    rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (2 : ℝ)⁻¹ * (a + b) by ring,
      Real.mul_rpow (by positivity) (add_nonneg ha hb), Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hlhs] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg zero_le_two p)
  rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  exact (Real.rpow_le_rpow (abs_nonneg _) habs hp0.le).trans <| hmul.trans <|
    mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p])
      (Real.rpow_nonneg zero_le_two p)

/-- Integrate a sub-Gaussian tail bound `ℙ(Z > K u) ≤ c exp(-2 p u²)` (`u ≥ 1`) to obtain
`L^p` integrability and moment bound `(𝔼[Z^p])^(1/p) ≤ (1 + c / 2) K` for `p ≥ 1`. -/
theorem integrable_rpow_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {p K c : ℝ}
    (hp : 1 ≤ p) (hK : 0 < K) (hc : 0 < c)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_meas : AEMeasurable Z μ)
    (htail : ∀ u : ℝ, 1 ≤ u →
      μ.real {ω | K * u < Z ω} ≤ c * Real.exp (-2 * p * u ^ 2)) :
    Integrable (fun ω ↦ Z ω ^ p) μ ∧
      (∫ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤ (1 + c / 2) * K := by
  have hp0 : 0 < p := by linarith
  have h1 : ∀ u : ℝ, 1 ≤ u →
      u ^ (p - 1) * Real.exp (-2 * p * u ^ 2) ≤ u * Real.exp (-p * u ^ 2) := fun u hu ↦ by
    have hlog : Real.log u ≤ u ^ 2 := by
      nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
    have h2 : u ^ (p - 2) ≤ Real.exp (p * u ^ 2) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < u)]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg hu])
    have hpow : u ^ (p - 1) ≤ u * Real.exp (p * u ^ 2) := by
      have hadd := Real.rpow_add (by linarith : 0 < u) 1 (p - 2)
      rw [Real.rpow_one, show (1 : ℝ) + (p - 2) = p - 1 by ring] at hadd
      rw [hadd]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    calc u ^ (p - 1) * Real.exp (-2 * p * u ^ 2)
        ≤ (u * Real.exp (p * u ^ 2)) * Real.exp (-2 * p * u ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = u * Real.exp (-p * u ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hderiv_K : ∀ t ∈ Ici K, HasDerivAt (fun x : ℝ ↦ -Real.exp (-p * (x / K) ^ 2))
      ((2 * p / K) * (t / K) * Real.exp (-p * (t / K) ^ 2)) t := fun t _ ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x / K) ^ 2) (2 * (t / K) ^ (2 - 1) * (1 / K)) t :=
      ((hasDerivAt_id t).div_const K).pow 2
    convert ((hsq.const_mul (-p)).exp).neg using 1
    simp only [Nat.reduceSub, pow_one]; ring
  have htend_K : Tendsto (fun x : ℝ ↦ -Real.exp (-p * (x / K) ^ 2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ p * (x / K) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hp0 <|
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (Filter.Tendsto.atTop_div_const hK tendsto_id)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-p * (x / K) ^ 2)) atTop (𝓝 0) := by
      have h' : (fun x : ℝ ↦ Real.exp (-p * (x / K) ^ 2)) =
          (fun y : ℝ ↦ Real.exp (-y)) ∘ (fun x : ℝ ↦ p * (x / K) ^ 2) := by
        ext x; simp [neg_mul]
      rw [h']; exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa using hexp.neg
  have hg'_nn : ∀ t ∈ Ioi K, 0 ≤ (2 * p / K) * (t / K) * Real.exp (-p * (t / K) ^ 2) :=
    fun t ht ↦ mul_nonneg (mul_nonneg (by positivity) (div_nonneg (hK.trans ht).le hK.le))
      (Real.exp_nonneg _)
  have hdom_K : ∫ t in Ioi K, (2 * p / K) * (t / K) * Real.exp (-p * (t / K) ^ 2) =
      Real.exp (-p) := by
    simpa [div_self hK.ne'] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_K hg'_nn htend_K
  have hdom_K_int : IntegrableOn
      (fun t : ℝ ↦ (2 * p / K) * (t / K) * Real.exp (-p * (t / K) ^ 2)) (Ioi K) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_K hg'_nn htend_K
  have hI0 : ∫⁻ t in Ioc (0 : ℝ) K, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (K ^ p / p) := by
    refine (setLIntegral_mono' measurableSet_Ioc fun t _ ↦ by
      simpa using mul_le_mul_left (prob_le_one (μ := μ) (s := {ω | t < Z ω})) _).trans ?_
    have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioc 0 K) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := K) (by linarith : -1 < p - 1)).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _),
      ← intervalIntegral.integral_of_le hK.le, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show p - 1 + 1 = p by ring]
  have hI1 : ∫⁻ t in Ioi K, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (c * K ^ p / (2 * p)) := by
    have hchg : ∫⁻ t in Ioi K, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ t in Ioi K, ENNReal.ofReal
          (c * K ^ (p - 1) * ((t / K) * Real.exp (-p * (t / K) ^ 2))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      have htu : 1 ≤ t / K := (one_le_div hK).mpr ht.le
      have hmeas_le :
          μ {ω | t < Z ω} ≤ ENNReal.ofReal (c * Real.exp (-2 * p * (t / K) ^ 2)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal <| by
          simpa [measureReal_def, mul_div_cancel₀ t hK.ne'] using htail (t / K) htu
      calc μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal (c * Real.exp (-2 * p * (t / K) ^ 2)) * ENNReal.ofReal (t ^ (p - 1)) :=
            mul_le_mul_left hmeas_le _
        _ = ENNReal.ofReal (c * K ^ (p - 1) *
              ((t / K) ^ (p - 1) * Real.exp (-2 * p * (t / K) ^ 2))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have htK : K ^ (p - 1) * (t / K) ^ (p - 1) = t ^ (p - 1) := by
              rw [← Real.mul_rpow hK.le (div_nonneg (hK.trans ht).le hK.le),
                mul_div_cancel₀ t hK.ne']
            congr 1; rw [← htK]; ring
        _ ≤ ENNReal.ofReal (c * K ^ (p - 1) * ((t / K) * Real.exp (-p * (t / K) ^ 2))) :=
            ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left (h1 (t / K) htu) (by positivity)
    refine hchg.trans ?_
    have hfun_eq : (fun t : ℝ ↦ c * K ^ (p - 1) * ((t / K) * Real.exp (-p * (t / K) ^ 2))) =
        fun t : ℝ ↦ (c * K ^ p / (2 * p)) *
          ((2 * p / K) * (t / K) * Real.exp (-p * (t / K) ^ 2)) := by
      ext t; rw [show K ^ p = K ^ (p - 1) * K by rw [← Real.rpow_add_one hK.ne', sub_add_cancel]]
      field_simp [hp0.ne', hK.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal (hfun_eq ▸ hdom_K_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (by positivity) (mul_nonneg (div_nonneg (hK.trans ht).le hK.le)
          (Real.exp_nonneg _))), hfun_eq, integral_const_mul, hdom_K]
    exact ENNReal.ofReal_le_ofReal <| by
      nlinarith [Real.exp_le_one_iff.mpr (by linarith : -p ≤ 0),
        show 0 ≤ c * K ^ p / (2 * p) by positivity]
  have hlint_le :
      ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ ≤ ENNReal.ofReal ((1 + c / 2) * K ^ p) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hZ_nn) hZ_meas hp0,
      (Set.Ioc_union_Ioi_eq_Ioi hK.le).symm,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    refine (mul_le_mul_right (add_le_add hI0 hI1) _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hp0.le]
    congr 1; field_simp [hp0.ne']
  have hmeas_p : AEStronglyMeasurable (fun ω ↦ Z ω ^ p) μ :=
    (hZ_meas.pow_const p).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Z ω ^ p) μ := ⟨hmeas_p, by
    rw [HasFiniteIntegral,
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (hZ_nn ω) p)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hint_le : ∫ ω, Z ω ^ p ∂μ ≤ (1 + c / 2) * K ^ p := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p)
      hmeas_p]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le
  have h1c : (1 + c / 2) ^ (1 / p) ≤ 1 + c / 2 :=
    Real.rpow_le_self_of_one_le (by linarith) (div_le_one_of_le₀ hp hp0.le)
  calc (∫ ω, Z ω ^ p ∂μ) ^ (1 / p)
      ≤ ((1 + c / 2) * K ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p)
          hint_le (by positivity)
    _ = (1 + c / 2) ^ (1 / p) * K := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (1 + c / 2) * K := mul_le_mul_of_nonneg_right h1c hK.le

private lemma map_orth_rot_pi_gaussianReal :
    ((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1)).map
      (fun p : (k → ℝ) × (k → ℝ) ↦
        ((1 / Real.sqrt 2) • (p.1 + p.2), (1 / Real.sqrt 2) • (p.1 - p.2))) =
      (Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1) := by
  classical
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  set γ := stdGaussian (EuclideanSpace ℝ k)
  let Φ : EuclideanSpace ℝ k × EuclideanSpace ℝ k →L[ℝ]
      EuclideanSpace ℝ k × EuclideanSpace ℝ k :=
    ContinuousLinearMap.prod
      ((1 / Real.sqrt 2 : ℝ) •
        (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _))
      ((1 / Real.sqrt 2 : ℝ) •
        (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _))
  have hΦ_std : (γ.prod γ).map Φ = γ.prod γ := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
    let L₁ : StrongDual ℝ (EuclideanSpace ℝ k) := L.comp (.inl ℝ _ _)
    let L₂ : StrongDual ℝ (EuclideanSpace ℝ k) := L.comp (.inr ℝ _ _)
    have hcomp_inl :
        (L.comp Φ).comp (.inl ℝ _ _) = (1 / Real.sqrt 2 : ℝ) • (L₁ + L₂) := by
      ext x
      have h1 : Φ (x, 0) = (1 / Real.sqrt 2 : ℝ) • ((x, 0) + (0, x)) := by ext <;> simp [Φ]
      change L (Φ (x, 0)) = (1 / Real.sqrt 2 : ℝ) * (L (x, 0) + L (0, x))
      rw [h1, map_smul, map_add, smul_eq_mul]
    have hcomp_inr :
        (L.comp Φ).comp (.inr ℝ _ _) = (1 / Real.sqrt 2 : ℝ) • (L₁ - L₂) := by
      ext x
      have h1 : Φ (0, x) = (1 / Real.sqrt 2 : ℝ) • ((x, 0) - (0, x)) := by ext <;> simp [Φ]
      change L (Φ (0, x)) = (1 / Real.sqrt 2 : ℝ) * (L (x, 0) - L (0, x))
      rw [h1, map_smul, map_sub, smul_eq_mul]
    rw [hcomp_inl, hcomp_inr, charFunDual_stdGaussian, charFunDual_stdGaussian,
      charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hpara :
        ‖L₁ + L₂‖ ^ 2 + ‖L₁ - L₂‖ ^ 2 = 2 * ‖L₁‖ ^ 2 + 2 * ‖L₂‖ ^ 2 := by
      have hiso : ∀ M : StrongDual ℝ (EuclideanSpace ℝ k),
          ‖M‖ = ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)).symm M‖ := fun M ↦
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)).symm.norm_map M).symm
      rw [hiso (L₁ + L₂), hiso (L₁ - L₂), hiso L₁, hiso L₂, map_add, map_sub]
      have hp := parallelogram_law_with_norm ℝ
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)).symm L₁)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)).symm L₂)
      simp only [sq] at hp ⊢; linarith
    have hnorm_sum : ‖(1 / Real.sqrt 2 : ℝ) • (L₁ + L₂)‖ ^ 2 +
        ‖(1 / Real.sqrt 2 : ℝ) • (L₁ - L₂)‖ ^ 2 = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
        mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt zero_le_two]; linarith
    have hnorm_sum' : (((‖(1 / Real.sqrt 2 : ℝ) • (L₁ + L₂)‖ : ℂ) ^ 2) +
        ((‖(1 / Real.sqrt 2 : ℝ) • (L₁ - L₂)‖ : ℂ) ^ 2)) =
        ((‖L₁‖ : ℂ) ^ 2) + ((‖L₂‖ : ℂ) ^ 2) := by exact_mod_cast hnorm_sum
    have hneg_div : ∀ a b : ℂ, -a / 2 + -b / 2 = -(a + b) / 2 := fun a b ↦ by ring
    change -((‖(1 / Real.sqrt 2 : ℝ) • (L₁ + L₂)‖ : ℂ) ^ 2) / 2 +
        -((‖(1 / Real.sqrt 2 : ℝ) • (L₁ - L₂)‖ : ℂ) ^ 2) / 2 =
        -((‖L₁‖ : ℂ) ^ 2) / 2 + -((‖L₂‖ : ℂ) ^ 2) / 2
    rw [hneg_div, hneg_div, hnorm_sum']
  have hprod_map : (μ.prod μ).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) = γ.prod γ := by
    rw [← Measure.map_prod_map μ μ (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  have hinv_map : (γ.prod γ).map (Prod.map WithLp.ofLp WithLp.ofLp) = μ.prod μ := by
    rw [← hprod_map, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, Prod.map_map]
  calc (μ.prod μ).map (fun p : (k → ℝ) × (k → ℝ) ↦
          ((1 / Real.sqrt 2) • (p.1 + p.2), (1 / Real.sqrt 2) • (p.1 - p.2)))
      = (μ.prod μ).map ((Prod.map WithLp.ofLp WithLp.ofLp ∘ Φ) ∘
          Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) := by
        congr 1
    _ = ((γ.prod γ).map Φ).map (Prod.map WithLp.ofLp WithLp.ofLp) := by
        rw [← hprod_map, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
    _ = μ.prod μ := by rw [hΦ_std, hinv_map]

/-- Every `q ≥ 1` moment of `‖A ξ‖₂` under a standard real Gaussian vector is integrable. -/
theorem integrable_norm_mulVec_rpow_pi_gaussianReal (A : Matrix m k ℝ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun ξ : k → ℝ ↦ ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ q)
      (Measure.pi fun _ : k ↦ gaussianReal 0 1) := by
  classical
  have hT := TauCeti.integrable_norm_comp_rpow_stdGaussian
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := k)).trans
      LinearMap.toContinuousLinearMap A) hq
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp
    ((map_pi_eq_stdGaussian (ι := k)).symm ▸ hT)

private lemma sq_rpow_eq_rpow_two_mul {x p : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ p = x ^ (2 * p) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, Nat.cast_ofNat]

private lemma integrable_finset_sup'_rpow {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Finset ι} (hF : F.Nonempty) {f : ι → Ω → ℝ} {p : ℝ}
    (hnn : ∀ A ∈ F, ∀ ω, 0 ≤ f A ω)
    (hmeas : AEStronglyMeasurable (fun ω ↦ F.sup' hF (f · ω)) μ)
    (hint : ∀ A ∈ F, Integrable (fun ω ↦ f A ω ^ p) μ) :
    Integrable (fun ω ↦ (F.sup' hF fun A ↦ f A ω) ^ p) μ := by
  refine (integrable_finsetSum F hint).mono'
    (hmeas.aemeasurable.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hsup_nn : 0 ≤ F.sup' hF fun A ↦ f A ω :=
    (hnn _ hF.choose_spec ω).trans (Finset.le_sup' (f := fun A ↦ f A ω) hF.choose_spec)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hsup_nn p)]
  obtain ⟨A, hAF, hAeq⟩ := Finset.exists_mem_eq_sup' hF (fun A ↦ f A ω)
  rw [hAeq]
  exact Finset.single_le_sum (f := fun B ↦ f B ω ^ p)
    (fun B hB ↦ Real.rpow_nonneg (hnn B hB ω) p) hAF

/-- `L^p` (`p ≥ 1`) integrability of the finite-set real Gaussian chaos supremum. -/
theorem integrable_finset_chaos_rpow {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ξ : k → ℝ ↦
      (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p)
      (Measure.pi fun _ : k ↦ gaussianReal 0 1) := by
  have hp0 : 0 < p := by linarith
  refine integrable_finset_sup'_rpow hF (fun _ _ _ ↦ abs_nonneg _)
    (continuous_finset_sup' hF fun A _ ↦
      (((continuous_toLp_mulVec_real A).norm.pow 2).sub continuous_const).abs).aestronglyMeasurable
    fun A _ ↦ ?_
  have hdom : Integrable (fun ξ : k → ℝ ↦
      2 ^ p * (‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ (2 * p) + (Matrix.matrixFrobNorm A ^ 2) ^ p))
      (Measure.pi fun _ : k ↦ gaussianReal 0 1) :=
    ((integrable_norm_mulVec_rpow_pi_gaussianReal A (by linarith)).add
      (integrable_const _)).const_mul (2 ^ p)
  refine hdom.mono'
    ((((continuous_toLp_mulVec_real A).norm.pow 2).sub continuous_const).abs.rpow_const
      fun _ ↦ Or.inr hp0.le).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  have h := abs_sub_sq_rpow_le (sq_nonneg ‖WithLp.toLp 2 (A.mulVec ξ)‖)
    (sq_nonneg (Matrix.matrixFrobNorm A)) hp
  rwa [sq_rpow_eq_rpow_two_mul (norm_nonneg _)] at h

private lemma integrable_finset_prod_diff_rpow {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun q : (k → ℝ) × (k → ℝ) ↦
      (F.sup' hF fun A ↦
        |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2|) ^ p)
      ((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1)) := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hp0 : 0 < p := by linarith
  have hcont : Continuous (fun q : (k → ℝ) × (k → ℝ) ↦ F.sup' hF fun A ↦
      |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2|) :=
    continuous_finset_sup' hF fun A _ ↦
      ((((continuous_toLp_mulVec_real A).comp continuous_fst).norm.pow 2).sub
        (((continuous_toLp_mulVec_real A).comp continuous_snd).norm.pow 2)).abs
  refine integrable_finset_sup'_rpow hF (fun _ _ _ ↦ abs_nonneg _) hcont.aestronglyMeasurable
    fun A _ ↦ ?_
  have hdom : Integrable (fun q : (k → ℝ) × (k → ℝ) ↦
      2 ^ p * (‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ (2 * p) +
        ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ (2 * p))) (μ.prod μ) :=
    (((integrable_norm_mulVec_rpow_pi_gaussianReal A (by linarith)).comp_fst μ).add
      ((integrable_norm_mulVec_rpow_pi_gaussianReal A (by linarith)).comp_snd μ)).const_mul
      (2 ^ p)
  refine hdom.mono'
    (((((continuous_toLp_mulVec_real A).comp continuous_fst).norm.pow 2).sub
      (((continuous_toLp_mulVec_real A).comp continuous_snd).norm.pow 2)).abs.rpow_const
      fun _ ↦ Or.inr hp0.le).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  have h := abs_sub_sq_rpow_le (sq_nonneg ‖WithLp.toLp 2 (A.mulVec q.1)‖)
    (sq_nonneg ‖WithLp.toLp 2 (A.mulVec q.2)‖) hp
  rwa [sq_rpow_eq_rpow_two_mul (norm_nonneg _), sq_rpow_eq_rpow_two_mul (norm_nonneg _)] at h

private lemma decoupling_section_jensen {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) (ξ : k → ℝ) :
    (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p ≤
      ∫ ξ' : k → ℝ, (F.sup' hF fun A ↦
        |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2|) ^ p
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1) := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hp0 : 0 < p := by linarith
  have hq2_int : ∀ A : Matrix m k ℝ,
      Integrable (fun ξ' : k → ℝ ↦ ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2) μ := fun A ↦ by
    simpa [Real.rpow_two] using integrable_norm_mulVec_rpow_pi_gaussianReal A (q := 2) (by norm_num)
  obtain ⟨A, hAF, hAeq⟩ := Finset.exists_mem_eq_sup' hF
    (fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|)
  rw [hAeq]
  have hmean : ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2 =
      ∫ ξ' : k → ℝ,
        (‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2) ∂μ := by
    rw [integral_sub (integrable_const _) (hq2_int A), integral_const, probReal_univ, one_smul,
      integral_norm_sq_mulVec_pi_gaussianReal]
  have habs_int : |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2| ≤
      ∫ ξ' : k → ℝ,
        |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2| ∂μ := by
    rw [hmean]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun ξ' : k → ℝ ↦
        ‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2)
  set G : (k → ℝ) → ℝ := fun ξ' ↦
    F.sup' hF fun B ↦
      |‖WithLp.toLp 2 (B.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (B.mulVec ξ')‖ ^ 2|
  have hG_nn : ∀ ξ', 0 ≤ G ξ' := fun ξ' ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun B ↦
      |‖WithLp.toLp 2 (B.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (B.mulVec ξ')‖ ^ 2|)
      hF.choose_spec)
  have hcont_G : Continuous G := continuous_finset_sup' hF fun B _ ↦
    (continuous_const.sub ((continuous_toLp_mulVec_real B).norm.pow 2)).abs
  have hsec_q : ∀ q : ℝ, 1 ≤ q → Integrable (fun ξ' ↦ G ξ' ^ q) μ := fun q hq ↦
    integrable_finset_sup'_rpow hF (fun _ _ _ ↦ abs_nonneg _) hcont_G.aestronglyMeasurable
      fun B _ ↦ by
      have hdom : Integrable (fun ξ' : k → ℝ ↦
          2 ^ q * (‖WithLp.toLp 2 (B.mulVec ξ)‖ ^ (2 * q) +
            ‖WithLp.toLp 2 (B.mulVec ξ')‖ ^ (2 * q))) μ :=
        ((integrable_const _).add
          (integrable_norm_mulVec_rpow_pi_gaussianReal B (by linarith))).const_mul (2 ^ q)
      refine hdom.mono'
        ((continuous_const.sub ((continuous_toLp_mulVec_real B).norm.pow 2)).abs.rpow_const
          fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable (ae_of_all _ fun ξ' ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      have h := abs_sub_sq_rpow_le (sq_nonneg ‖WithLp.toLp 2 (B.mulVec ξ)‖)
        (sq_nonneg ‖WithLp.toLp 2 (B.mulVec ξ')‖) hq
      rwa [sq_rpow_eq_rpow_two_mul (norm_nonneg _), sq_rpow_eq_rpow_two_mul (norm_nonneg _)] at h
  have hsec_1 : Integrable G μ := by simpa [Real.rpow_one] using hsec_q 1 le_rfl
  have hsup_le : ∫ ξ' : k → ℝ,
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2| ∂μ ≤
        ∫ ξ', G ξ' ∂μ :=
    integral_mono ((integrable_const _).sub (hq2_int A)).abs hsec_1 fun ξ' ↦ Finset.le_sup'
      (f := fun B ↦
        |‖WithLp.toLp 2 (B.mulVec ξ)‖ ^ 2 - ‖WithLp.toLp 2 (B.mulVec ξ')‖ ^ 2|) hAF
  exact (Real.rpow_le_rpow (abs_nonneg _) (habs_int.trans hsup_le) hp0.le).trans <|
    (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici
      (ae_of_all _ hG_nn) hsec_1 (hsec_q p hp)

/-- Gaussian orthogonal decoupling in `L^p` (`p ≥ 1`) for finite sets of real matrices:
`(𝔼[sup_{A ∈ F} |‖A ξ‖₂² - ‖A‖_F²|^p])^(1/p) ≤ 2 (𝔼[sup_{A ∈ F} |⟪A ξ₁, A ξ₂⟫|^p])^(1/p)`. -/
theorem decoupling_finset_real_gaussianChaos_lp_le {F : Finset (Matrix m k ℝ)} (hF : F.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ξ : k → ℝ ↦
      (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p)
      (Measure.pi fun _ : k ↦ gaussianReal 0 1) ∧
    Integrable (fun q : (k → ℝ) × (k → ℝ) ↦
      (F.sup' hF fun A ↦ |⟪WithLp.toLp 2 (A.mulVec q.1), WithLp.toLp 2 (A.mulVec q.2)⟫|) ^ p)
      ((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1)) ∧
    (∫ ξ : k → ℝ,
      (F.sup' hF fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      2 * (∫ q : (k → ℝ) × (k → ℝ),
        (F.sup' hF fun A ↦
          |⟪WithLp.toLp 2 (A.mulVec q.1), WithLp.toLp 2 (A.mulVec q.2)⟫|) ^ p
          ∂((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : k ↦ gaussianReal 0 1))) ^ (1 / p) := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hp0 : 0 < p := by linarith
  have hS_int := integrable_finset_chaos_rpow hF hp
  have hprod_diff_int := integrable_finset_prod_diff_rpow hF hp
  let rot : (k → ℝ) × (k → ℝ) → (k → ℝ) × (k → ℝ) := fun q ↦
    ((1 / Real.sqrt 2) • (q.1 + q.2), (1 / Real.sqrt 2) • (q.1 - q.2))
  have hrot_id : ∀ (A : Matrix m k ℝ) (q : (k → ℝ) × (k → ℝ)),
      2 * ⟪WithLp.toLp 2 (A.mulVec (rot q).1), WithLp.toLp 2 (A.mulVec (rot q).2)⟫ =
        ‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2 :=
    fun A q ↦ by
      have h1 : WithLp.toLp 2 (A.mulVec (rot q).1) =
          (1 / Real.sqrt 2 : ℝ) •
            (WithLp.toLp 2 (A.mulVec q.1) + WithLp.toLp 2 (A.mulVec q.2)) := by
        ext i; simp [rot, Matrix.mulVec_smul, Matrix.mulVec_add]
      have h2 : WithLp.toLp 2 (A.mulVec (rot q).2) =
          (1 / Real.sqrt 2 : ℝ) •
            (WithLp.toLp 2 (A.mulVec q.1) - WithLp.toLp 2 (A.mulVec q.2)) := by
        ext i; simp [rot, Matrix.mulVec_smul, Matrix.mulVec_sub]
      rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsq : 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]; linarith [Real.mul_self_sqrt zero_le_two]
      have hinner : ⟪WithLp.toLp 2 (A.mulVec q.1) + WithLp.toLp 2 (A.mulVec q.2),
          WithLp.toLp 2 (A.mulVec q.1) - WithLp.toLp 2 (A.mulVec q.2)⟫ =
          ‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2 := by
        rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm (WithLp.toLp 2 (A.mulVec q.2))]; ring
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul, hinner]
  have hrot_pres : (μ.prod μ).map rot = μ.prod μ := map_orth_rot_pi_gaussianReal
  have hrot_meas : Measurable rot := by
    change Measurable (fun q : (k → ℝ) × (k → ℝ) ↦
      ((1 / Real.sqrt 2) • (q.1 + q.2), (1 / Real.sqrt 2) • (q.1 - q.2))); fun_prop
  set I_fn : (k → ℝ) × (k → ℝ) → ℝ := fun q ↦
    F.sup' hF fun A ↦ |⟪WithLp.toLp 2 (A.mulVec q.1), WithLp.toLp 2 (A.mulVec q.2)⟫|
  have hI_nn : ∀ q, 0 ≤ I_fn q := fun q ↦
    (abs_nonneg _).trans (Finset.le_sup' (f := fun A ↦
      |⟪WithLp.toLp 2 (A.mulVec q.1), WithLp.toLp 2 (A.mulVec q.2)⟫|) hF.choose_spec)
  have hrot_eq : ∀ q : (k → ℝ) × (k → ℝ),
      (F.sup' hF fun A ↦
          |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2|) ^ p =
        2 ^ p * I_fn (rot q) ^ p := fun q ↦ by
    have hpt : ∀ A ∈ F,
        |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2| =
          2 * |⟪WithLp.toLp 2 (A.mulVec (rot q).1), WithLp.toLp 2 (A.mulVec (rot q).2)⟫| :=
      fun A _ ↦ by rw [← hrot_id A q, abs_mul, abs_of_nonneg zero_le_two]
    have hsup_eq : (F.sup' hF fun A ↦
        |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2|) =
        2 * I_fn (rot q) := by
      refine le_antisymm (Finset.sup'_le hF _ fun A hA ↦ by
        rw [hpt A hA]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun A ↦
          |⟪WithLp.toLp 2 (A.mulVec (rot q).1), WithLp.toLp 2 (A.mulVec (rot q).2)⟫|) hA)
          zero_le_two) ?_
      obtain ⟨A, hAF, hAeq⟩ := Finset.exists_mem_eq_sup' hF
        (fun A ↦ |⟪WithLp.toLp 2 (A.mulVec (rot q).1), WithLp.toLp 2 (A.mulVec (rot q).2)⟫|)
      change 2 * I_fn (rot q) ≤ _
      rw [show I_fn (rot q) = _ from hAeq, ← hpt A hAF]
      exact Finset.le_sup' (f := fun A ↦
        |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2|) hAF
    rw [hsup_eq, Real.mul_rpow zero_le_two (hI_nn (rot q))]
  have hcont_inner : Continuous (fun q ↦ I_fn q ^ p) :=
    (continuous_finset_sup' hF fun A _ ↦
      (((continuous_toLp_mulVec_real A).comp continuous_fst).inner
        ((continuous_toLp_mulVec_real A).comp continuous_snd)).abs).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hinner_int : Integrable (fun q ↦ I_fn q ^ p) (μ.prod μ) := by
    rw [← hrot_pres]
    refine (integrable_map_measure hcont_inner.aestronglyMeasurable hrot_meas.aemeasurable).mpr ?_
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (2 : ℝ) ^ p ≠ 0))
      _).mp (hprod_diff_int.congr (ae_of_all _ hrot_eq))
  refine ⟨hS_int, hinner_int, ?_⟩
  have hraw : ∫ ξ : k → ℝ,
      (F.sup' hF fun A ↦
        |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p ∂μ ≤
      2 ^ p * ∫ q, I_fn q ^ p ∂(μ.prod μ) := by
    calc ∫ ξ : k → ℝ,
          (F.sup' hF fun A ↦
            |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) ^ p ∂μ
        ≤ ∫ ξ : k → ℝ, (∫ ξ' : k → ℝ, (F.sup' hF fun A ↦
            |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 -
              ‖WithLp.toLp 2 (A.mulVec ξ')‖ ^ 2|) ^ p ∂μ) ∂μ :=
          integral_mono hS_int hprod_diff_int.integral_prod_left (decoupling_section_jensen hF hp)
      _ = ∫ q : (k → ℝ) × (k → ℝ), (F.sup' hF fun A ↦
            |‖WithLp.toLp 2 (A.mulVec q.1)‖ ^ 2 - ‖WithLp.toLp 2 (A.mulVec q.2)‖ ^ 2|) ^ p
            ∂(μ.prod μ) := (integral_prod _ hprod_diff_int).symm
      _ = 2 ^ p * ∫ q, I_fn (rot q) ^ p ∂(μ.prod μ) := by
          rw [integral_congr_ae (ae_of_all _ hrot_eq), integral_const_mul]
      _ = 2 ^ p * ∫ q, I_fn q ^ p ∂((μ.prod μ).map rot) := by
          rw [integral_map hrot_meas.aemeasurable hcont_inner.aestronglyMeasurable]
      _ = 2 ^ p * ∫ q, I_fn q ^ p ∂(μ.prod μ) := by rw [hrot_pres]
  have h1 := Real.rpow_le_rpow (integral_nonneg fun ξ ↦ Real.rpow_nonneg
    ((abs_nonneg _).trans (Finset.le_sup' (f := fun A ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) hF.choose_spec)) p)
    hraw (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [Real.mul_rpow (by positivity) (integral_nonneg fun q ↦ Real.rpow_nonneg (hI_nn q) p),
    ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1

/-- Sub-Gaussian tail bound for `|⟪v, η⟫|` under a standard real Gaussian vector `η`. -/
theorem measureReal_abs_inner_gt_pi_gaussianReal (v : EuclideanSpace ℝ k) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : k ↦ gaussianReal 0 1).real
        {η : k → ℝ | t < |⟪v, WithLp.toLp 2 η⟫|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ‖v‖ ^ 2)) := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hlip :
      LipschitzWith ‖v‖₊ (fun x : EuclideanSpace ℝ k ↦ ⟪v, WithLp.toLp 2 x.ofLp⟫) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm, ← inner_sub_right] using abs_real_inner_le_norm v (x - y)
  have hzero : ∫ y : k → ℝ, ⟪v, WithLp.toLp 2 y⟫ ∂μ = 0 := by
    rw [← integral_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian (ι := k)]
    exact integral_strongDual_stdGaussian (innerSL ℝ v)
  have hsub : {η : k → ℝ | t < |⟪v, WithLp.toLp 2 η⟫|} ⊆
      {η : k → ℝ | t ≤ |⟪v, WithLp.toLp 2 η⟫ - ∫ y, ⟪v, WithLp.toLp 2 y⟫ ∂μ|} :=
    fun η hη ↦ by
      simp only [mem_ofPred_eq, hzero, sub_zero] at hη ⊢; exact hη.le
  exact (measureReal_mono hsub).trans <| by
    simpa [coe_nnNorm] using
      measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
        (f := fun η : k → ℝ ↦ ⟪v, WithLp.toLp 2 η⟫) hlip ht

/-- `L^p` (`p ≥ 1`) moment bound for `|⟪v, η⟫|` under a standard real Gaussian vector. -/
theorem integral_abs_inner_rpow_le_pi_gaussianReal (v : EuclideanSpace ℝ k) {p : ℝ}
    (hp : 1 ≤ p) :
    Integrable (fun η : k → ℝ ↦ |⟪v, WithLp.toLp 2 η⟫| ^ p)
      (Measure.pi fun _ : k ↦ gaussianReal 0 1) ∧
    (∫ η : k → ℝ, |⟪v, WithLp.toLp 2 η⟫| ^ p
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      4 * Real.sqrt p * ‖v‖ := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
  · have hv : v = 0 := norm_eq_zero.mp hv0.symm
    subst hv
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  have hK : 0 < 2 * Real.sqrt p * ‖v‖ := by positivity
  have hcont : Continuous (fun η : k → ℝ ↦ |⟪v, WithLp.toLp 2 η⟫|) :=
    (continuous_const.inner (EuclideanSpace.equiv k ℝ).symm.continuous).abs
  have h := integrable_rpow_of_subgaussian_tail (μ := Measure.pi fun _ : k ↦ gaussianReal 0 1)
    hp hK two_pos (fun _ ↦ abs_nonneg _) hcont.aemeasurable fun u hu ↦ by
      refine (measureReal_abs_inner_gt_pi_gaussianReal v (t := 2 * Real.sqrt p * ‖v‖ * u)
        (by positivity)).trans_eq ?_
      congr 2
      have hsq : (2 * Real.sqrt p * ‖v‖ * u) ^ 2 = 4 * p * ‖v‖ ^ 2 * u ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp0.le]; ring
      rw [hsq]; field_simp [hv_pos.ne']; ring
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- `L^p` (`p ≥ 1`) moment bound for `‖A η‖₂` under a standard real Gaussian vector `η`:
`(𝔼[‖A η‖₂^p])^(1/p) ≤ ‖A‖_F + 4 √p ‖A‖₂`. -/
theorem norm_mulVec_lp_le_pi_gaussianReal [DecidableEq k] (A : Matrix m k ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫ η : k → ℝ, ‖WithLp.toLp 2 (A.mulVec η)‖ ^ p
        ∂(Measure.pi fun _ : k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      Matrix.matrixFrobNorm A + 4 * Real.sqrt p * ‖A‖ := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hp0 : 0 < p := by linarith
  set f : (k → ℝ) → ℝ := fun η ↦ ‖WithLp.toLp 2 (A.mulVec η)‖
  have hf_nn : ∀ η, 0 ≤ f η := fun _ ↦ norm_nonneg _
  have hf_lip : LipschitzWith ‖A‖₊ (fun x : EuclideanSpace ℝ k ↦ f x.ofLp) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 : |f x.ofLp - f y.ofLp| ≤ ‖WithLp.toLp 2 (A.mulVec (x.ofLp - y.ofLp))‖ := by
        simpa [f, Matrix.mulVec_sub] using
          abs_norm_sub_norm_le (WithLp.toLp 2 (A.mulVec x.ofLp)) (WithLp.toLp 2 (A.mulVec y.ofLp))
      have h2 : ‖WithLp.toLp 2 (A.mulVec (x.ofLp - y.ofLp))‖ ≤ ‖A‖ * ‖x - y‖ := by
        have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := k)).trans
          LinearMap.toContinuousLinearMap A).le_opNorm (x - y)
        rw [Matrix.l2_opNorm_def]; exact h
      simpa [Real.dist_eq, dist_eq_norm] using h1.trans h2
  have hmean_le : ∫ η, f η ∂μ ≤ Matrix.matrixFrobNorm A := by
    have hint1 : Integrable f μ := by
      simpa [Real.rpow_one] using integrable_norm_mulVec_rpow_pi_gaussianReal A (q := 1) le_rfl
    have hint2 : Integrable (fun η ↦ f η ^ 2) μ := by
      simpa [Real.rpow_two] using
        integrable_norm_mulVec_rpow_pi_gaussianReal A (q := 2) (by norm_num)
    have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ hf_nn) hint1 hint2
    rw [integral_norm_sq_mulVec_pi_gaussianReal] at hj
    nlinarith [integral_nonneg (μ := μ) (f := f) hf_nn, Matrix.matrixFrobNorm_nonneg A]
  have hdev_lp : Integrable (fun η ↦ |f η - ∫ y, f y ∂μ| ^ p) μ ∧
      (∫ η, |f η - ∫ y, f y ∂μ| ^ p ∂μ) ^ (1 / p) ≤ 4 * Real.sqrt p * ‖A‖ := by
    rcases eq_or_lt_of_le (norm_nonneg A) with hA0 | hA_pos
    · have hA : A = 0 := norm_eq_zero.mp hA0.symm
      subst hA
      simp [f, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
    have hK : 0 < 2 * Real.sqrt p * ‖A‖ := by positivity
    have h := integrable_rpow_of_subgaussian_tail (μ := μ) hp hK two_pos (fun _ ↦ abs_nonneg _)
      (((continuous_toLp_mulVec_real A).norm.sub continuous_const).abs.aemeasurable) fun u hu ↦ by
      have hsub : {η | 2 * Real.sqrt p * ‖A‖ * u < |f η - ∫ y, f y ∂μ|} ⊆
          {η | 2 * Real.sqrt p * ‖A‖ * u ≤ |f η - ∫ y, f y ∂μ|} := fun η hη ↦ by
        simp only [mem_ofPred_eq] at hη ⊢; exact le_of_lt hη
      refine (measureReal_mono hsub).trans <|
        (measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith hf_lip
          (by positivity)).trans_eq ?_
      congr 2
      have hsq : (2 * Real.sqrt p * ‖A‖ * u) ^ 2 = 4 * p * ‖A‖ ^ 2 * u ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp0.le]; ring
      simp only [coe_nnNorm, hsq]; field_simp [hA_pos.ne']; ring
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  have hadd_lp := TauCeti.lp_integral_add_le
    (f := fun η ↦ |f η - ∫ y, f y ∂μ|) (g := fun _ ↦ ∫ y, f y ∂μ)
    hp (fun _ ↦ abs_nonneg _)
    (fun _ ↦ integral_nonneg (μ := μ) (f := f) hf_nn)
    (((continuous_toLp_mulVec_real A).norm.sub continuous_const).abs.aestronglyMeasurable)
    aestronglyMeasurable_const hdev_lp.1 (integrable_const _)
  have hmono : (∫ η, f η ^ p ∂μ) ^ (1 / p) ≤
      (∫ η, (|f η - ∫ y, f y ∂μ| + ∫ y, f y ∂μ) ^ p ∂μ) ^ (1 / p) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (integral_mono (integrable_norm_mulVec_rpow_pi_gaussianReal A hp) hadd_lp.1 fun η ↦
        Real.rpow_le_rpow (hf_nn η)
          (by linarith [le_abs_self (f η - ∫ y, f y ∂μ)]) hp0.le)
      (by positivity)
  have hconst_val : (∫ _ : k → ℝ, (∫ y, f y ∂μ) ^ p ∂μ) ^ (1 / p) = ∫ y, f y ∂μ := by
    rw [integral_const, probReal_univ, one_smul,
      ← Real.rpow_mul (integral_nonneg (μ := μ) (f := f) hf_nn),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  linarith [hmono.trans (hadd_lp.2.trans_eq (by rw [hconst_val]))]

/-- Adjoint identity `⟪A x, B y⟫ = ⟪Bᵀ (A x), y⟫` in `EuclideanSpace ℝ`. -/
theorem inner_mulVec_eq_dot_transpose (A B : Matrix m k ℝ) (x y : k → ℝ) :
    ⟪WithLp.toLp 2 (A.mulVec x), WithLp.toLp 2 (B.mulVec y)⟫ =
      ⟪WithLp.toLp 2 (Bᵀ.mulVec (A.mulVec x)), WithLp.toLp 2 y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Operator-norm bound `‖Bᵀ v‖₂ ≤ ‖B‖₂ ‖v‖₂` for the transpose of a real matrix. -/
theorem norm_transpose_mulVec_le [DecidableEq k] (B : Matrix m k ℝ) (v : m → ℝ) :
    ‖WithLp.toLp 2 (Bᵀ.mulVec v)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 v‖ := by
  classical
  have hT : ‖Bᵀ‖ = ‖B‖ := by
    simp
  have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := k) (n := m)).trans
    LinearMap.toContinuousLinearMap Bᵀ).le_opNorm (WithLp.toLp 2 v)
  rw [← hT, Matrix.l2_opNorm_def]; exact h

/-- Single-matrix decoupled `L^p` (`p ≥ 1`) moment bound under two independent standard real
Gaussian vectors: `(𝔼[|⟪C ξ₁, C ξ₂⟫|^p])^(1/p) ≤ 4 √p ‖C‖₂ ‖C‖_F + 16 p ‖C‖₂²`. -/
theorem single_matrix_decoupled_lp_le [DecidableEq k] (C : Matrix m k ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    Integrable (fun q : (k → ℝ) × (k → ℝ) ↦
      |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p)
      ((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : k ↦ gaussianReal 0 1)) ∧
    (∫ q : (k → ℝ) × (k → ℝ),
      |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p
        ∂((Measure.pi fun _ : k ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : k ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      4 * Real.sqrt p * ‖C‖ * Matrix.matrixFrobNorm C + 16 * p * ‖C‖ ^ 2 := by
  set μ : Measure (k → ℝ) := Measure.pi fun _ : k ↦ gaussianReal 0 1
  have hp0 : 0 < p := by linarith
  have h_int' : Integrable (fun q : (k → ℝ) × (k → ℝ) ↦
      |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p) (μ.prod μ) := by
    simpa using (decoupling_finset_real_gaussianChaos_lp_le
      (F := {C}) (Finset.singleton_nonempty C) hp).2.1
  refine ⟨h_int', ?_⟩
  have hsec : ∀ η₁ : k → ℝ,
      ∫ η₂ : k → ℝ,
          |⟪WithLp.toLp 2 (C.mulVec η₁), WithLp.toLp 2 (C.mulVec η₂)⟫| ^ p ∂μ ≤
        (4 * Real.sqrt p * ‖C‖) ^ p * ‖WithLp.toLp 2 (C.mulVec η₁)‖ ^ p := fun η₁ ↦ by
    have hrew : (fun η₂ : k → ℝ ↦
        |⟪WithLp.toLp 2 (C.mulVec η₁), WithLp.toLp 2 (C.mulVec η₂)⟫| ^ p) =
        fun η₂ ↦
          |⟪WithLp.toLp 2 (Cᵀ.mulVec (C.mulVec η₁)), WithLp.toLp 2 η₂⟫| ^ p := by
      ext η₂; rw [inner_mulVec_eq_dot_transpose]
    rw [hrew]
    have h1 := (integral_abs_inner_rpow_le_pi_gaussianReal
      (WithLp.toLp 2 (Cᵀ.mulVec (C.mulVec η₁))) hp).2
    have hnn : 0 ≤ ∫ η₂,
        |⟪WithLp.toLp 2 (Cᵀ.mulVec (C.mulVec η₁)), WithLp.toLp 2 η₂⟫| ^ p ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    have h2 : ∫ η₂,
          |⟪WithLp.toLp 2 (Cᵀ.mulVec (C.mulVec η₁)), WithLp.toLp 2 η₂⟫| ^ p ∂μ ≤
        (4 * Real.sqrt p * ‖WithLp.toLp 2 (Cᵀ.mulVec (C.mulVec η₁))‖) ^ p := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hp0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    refine h2.trans ?_
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by
      calc 4 * Real.sqrt p * ‖WithLp.toLp 2 (Cᵀ.mulVec (C.mulVec η₁))‖
          ≤ 4 * Real.sqrt p * (‖C‖ * ‖WithLp.toLp 2 (C.mulVec η₁)‖) :=
            mul_le_mul_of_nonneg_left (norm_transpose_mulVec_le C (C.mulVec η₁)) (by positivity)
        _ = 4 * Real.sqrt p * ‖C‖ * ‖WithLp.toLp 2 (C.mulVec η₁)‖ := by ring) hp0.le
  have hraw : ∫ q : (k → ℝ) × (k → ℝ),
      |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p ∂(μ.prod μ) ≤
      (4 * Real.sqrt p * ‖C‖) ^ p *
        ∫ η₁, ‖WithLp.toLp 2 (C.mulVec η₁)‖ ^ p ∂μ := by
    rw [integral_prod _ h_int', ← integral_const_mul]
    exact integral_mono h_int'.integral_prod_left
      ((integrable_norm_mulVec_rpow_pi_gaussianReal C hp).const_mul _) hsec
  have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hraw
    (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  calc (∫ q, |⟪WithLp.toLp 2 (C.mulVec q.1), WithLp.toLp 2 (C.mulVec q.2)⟫| ^ p
          ∂(μ.prod μ)) ^ (1 / p)
      ≤ (4 * Real.sqrt p * ‖C‖) *
          (∫ η₁, ‖WithLp.toLp 2 (C.mulVec η₁)‖ ^ p ∂μ) ^ (1 / p) := h1
    _ ≤ (4 * Real.sqrt p * ‖C‖) * (Matrix.matrixFrobNorm C + 4 * Real.sqrt p * ‖C‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_lp_le_pi_gaussianReal C hp) (by positivity)
    _ = 4 * Real.sqrt p * ‖C‖ * Matrix.matrixFrobNorm C + 16 * p * ‖C‖ ^ 2 := by
        nlinarith [Real.mul_self_sqrt hp0.le]

end RealChaosDecoupling

end ProbabilityTheory
