module

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Cochran's Decomposition for Normal Sample Means and Residual Sums of Squares

Finite-sample algebraic identities (parallel-axis decomposition, affine equivariance, nonnegativity
and vanishing locus, and the two-sample pooled-mean identity) together with Cochran's theorem
factorizing the joint law of `(sampleMean X, sampleSumSqDev X / σ ^ 2)` into independent normal
and chi-squared laws, and the two-sample pooled-mean and contrast factorization.

Built directly on the polymorphic `ProbabilityTheory.sampleMean`, `ProbabilityTheory.centerVec`,
and `ProbabilityTheory.centeredL2Norm` API from `PaperLib.Statistics.Clustering.Standardization`.

## Main declarations

- `ProbabilityTheory.sampleSumSqDev`: residual sum of squared deviations
  `∑ i, (x i - sampleMean x) ^ 2` over any finite index type `{ι : Type*} [Fintype ι]` (together
  with `_def`, `_apply`, `@[fun_prop]` measurability, reindexing invariance, and the bridge
  `ProbabilityTheory.sampleSumSqDev_eq_centeredL2Norm_sq`).
- `ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add`,
  `ProbabilityTheory.sum_sq_eq_sumSqDev_add_mul_sampleMean_sq`,
  `ProbabilityTheory.sampleSumSqDev_add_const`, `ProbabilityTheory.sampleSumSqDev_const_mul`,
  `ProbabilityTheory.sampleSumSqDev_nonneg`, `ProbabilityTheory.sampleSumSqDev_eq_zero_iff`,
  `ProbabilityTheory.sampleSumSqDev_eq_zero_iff_eq`, `ProbabilityTheory.weightedSumSq_decomp`:
  algebraic identities for sample means, residual sums of squares, and two-sample weighted sums of
  squares.
- `ProbabilityTheory.map_sampleMean_sampleSumSqDev_pi_gaussianReal`,
  `ProbabilityTheory.hasLaw_sampleMean_pi_gaussianReal`,
  `ProbabilityTheory.hasLaw_sampleSumSqDev_div_sq_pi_gaussianReal`,
  `ProbabilityTheory.indepFun_sampleMean_sampleSumSqDev_pi_gaussianReal`, and random-variable
  `HasLaw` transfer theorems (`ProbabilityTheory.hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun`,
  `ProbabilityTheory.hasLaw_sampleMean_of_iIndepFun`,
  `ProbabilityTheory.hasLaw_sampleSumSqDev_div_sq_of_iIndepFun`,
  `ProbabilityTheory.indepFun_sampleMean_sampleSumSqDev_of_iIndepFun`), plus `Fin n`
  specializations (`_fin`): Cochran's theorem for i.i.d. `N(μ, σ ^ 2)` observations (`[Nonempty ι]`,
  `0 < σ`).
- `ProbabilityTheory.hasLaw_twoSample_pooledMean_contrast_of_indepFun`,
  `ProbabilityTheory.indepFun_twoSample_pooledMean_contrast_of_hasLaw`,
  `ProbabilityTheory.hasLaw_twoSample_pooledMean_of_indepFun`,
  `ProbabilityTheory.hasLaw_twoSample_contrast_of_indepFun`,
  `ProbabilityTheory.hasLaw_twoSample_contrast_sq_div_sq_of_indepFun`: two-sample pooled-mean and
  normalized-contrast factorization.
- `ProbabilityTheory.sum_sq_fin_two_zero_two_witness`,
  `ProbabilityTheory.map_sampleMean_sampleSumSqDev_pi_gaussianReal_two_zero_one`: concrete
  nontrivial witnesses (`n = 2`, `μ = 0`, `σ = 1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Residual sum of squared deviations `∑ i, (x i - sampleMean x) ^ 2` of `x : ι → ℝ`. -/
def sampleSumSqDev (x : ι → ℝ) : ℝ :=
  ∑ i, (x i - sampleMean x) ^ 2

/-- Unfolding lemma for `ProbabilityTheory.sampleSumSqDev`. -/
lemma sampleSumSqDev_def :
    (sampleSumSqDev : (ι → ℝ) → ℝ) = fun x ↦ ∑ i, (x i - sampleMean x) ^ 2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleSumSqDev`. -/
@[simp, grind =]
lemma sampleSumSqDev_apply (x : ι → ℝ) :
    sampleSumSqDev x = ∑ i, (x i - sampleMean x) ^ 2 := rfl

/-- Bridge expressing `ProbabilityTheory.sampleSumSqDev` as the squared
`ProbabilityTheory.centeredL2Norm` from `PaperLib.Statistics.Clustering.Standardization`. -/
lemma sampleSumSqDev_eq_centeredL2Norm_sq (x : ι → ℝ) :
    sampleSumSqDev x = centeredL2Norm x ^ 2 := by
  simpa [sampleSumSqDev_apply, centerVec_apply] using sum_sq_centerVec x

/-- Over an empty index type, `ProbabilityTheory.sampleSumSqDev` equals `0`. -/
@[grind =]
lemma sampleSumSqDev_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : sampleSumSqDev x = 0 := by simp

/-- Reindexing along a bijection preserves `ProbabilityTheory.sampleSumSqDev`. -/
lemma sampleSumSqDev_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleSumSqDev (x ∘ e) = sampleSumSqDev x := by
  rw [sampleSumSqDev_eq_centeredL2Norm_sq, centeredL2Norm_comp_equiv,
    ← sampleSumSqDev_eq_centeredL2Norm_sq]

/-- Measurability of `ProbabilityTheory.sampleSumSqDev`. -/
@[fun_prop]
lemma measurable_sampleSumSqDev : Measurable (sampleSumSqDev : (ι → ℝ) → ℝ) := by
  rw [sampleSumSqDev_def]
  have hm : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  fun_prop

end Definitions

section AlgebraicIdentities

variable {ι : Type*} [Fintype ι]

/-- Parallel-axis identity:
`∑ i, (x i - c) ^ 2 = sampleSumSqDev x + (Fintype.card ι : ℝ) * (sampleMean x - c) ^ 2`. -/
theorem sum_sq_sub_const_eq_sampleSumSqDev_add (x : ι → ℝ) (c : ℝ) :
    ∑ i, (x i - c) ^ 2 = sampleSumSqDev x + (Fintype.card ι : ℝ) * (sampleMean x - c) ^ 2 := by
  have hsum : ∑ i, (x i - sampleMean x) = 0 := by
    simpa [centerVec_apply] using sum_centerVec x
  have hterm : ∀ i : ι,
      (x i - c) ^ 2 =
        (x i - sampleMean x) ^ 2 + 2 * (sampleMean x - c) * (x i - sampleMean x) +
          (sampleMean x - c) ^ 2 := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sampleSumSqDev_apply]

/-- Sum-of-squares decomposition around zero:
`∑ i, x i ^ 2 = sampleSumSqDev x + (Fintype.card ι : ℝ) * sampleMean x ^ 2`. -/
theorem sum_sq_eq_sumSqDev_add_mul_sampleMean_sq (x : ι → ℝ) :
    ∑ i, x i ^ 2 = sampleSumSqDev x + (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
  simpa using sum_sq_sub_const_eq_sampleSumSqDev_add x 0

/-- Shift invariance of `ProbabilityTheory.sampleSumSqDev`. -/
theorem sampleSumSqDev_add_const (x : ι → ℝ) (c : ℝ) :
    sampleSumSqDev (fun i ↦ x i + c) = sampleSumSqDev x := by
  rw [sampleSumSqDev_eq_centeredL2Norm_sq, centeredL2Norm_add_const,
    ← sampleSumSqDev_eq_centeredL2Norm_sq]

/-- Quadratic scaling of `ProbabilityTheory.sampleSumSqDev`. -/
theorem sampleSumSqDev_const_mul (c : ℝ) (x : ι → ℝ) :
    sampleSumSqDev (fun i ↦ c * x i) = c ^ 2 * sampleSumSqDev x := by
  rw [sampleSumSqDev_eq_centeredL2Norm_sq, centeredL2Norm_const_mul, mul_pow, sq_abs,
    ← sampleSumSqDev_eq_centeredL2Norm_sq]

/-- Nonnegativity of `ProbabilityTheory.sampleSumSqDev`. -/
lemma sampleSumSqDev_nonneg (x : ι → ℝ) : 0 ≤ sampleSumSqDev x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing characterization of `ProbabilityTheory.sampleSumSqDev`: `sampleSumSqDev x = 0` iff
every coordinate equals `sampleMean x`. -/
theorem sampleSumSqDev_eq_zero_iff (x : ι → ℝ) :
    sampleSumSqDev x = 0 ↔ ∀ i, x i = sampleMean x := by
  rw [sampleSumSqDev_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Vanishing of `ProbabilityTheory.sampleSumSqDev` equivalently characterizes constant vectors:
`sampleSumSqDev x = 0` iff all coordinates of `x` are equal. -/
theorem sampleSumSqDev_eq_zero_iff_eq (x : ι → ℝ) :
    sampleSumSqDev x = 0 ↔ ∀ i j, x i = x j := by
  rw [sampleSumSqDev_eq_centeredL2Norm_sq, sq_eq_zero_iff, centeredL2Norm_eq_zero_iff_const]

/-- Two-sample pooled-mean variance decomposition for `0 < n₁` and `0 < n₂`. -/
theorem weightedSumSq_decomp {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (x y : ℝ) :
    (n₁ : ℝ) * x ^ 2 + (n₂ : ℝ) * y ^ 2 =
      ((n₁ : ℝ) + n₂) * (((n₁ : ℝ) * x + (n₂ : ℝ) * y) / ((n₁ : ℝ) + n₂)) ^ 2 +
        ((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) * (y - x) ^ 2 := by
  have hsum_pos : (0 : ℝ) < (n₁ : ℝ) + n₂ :=
    add_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  field_simp [hsum_pos.ne']
  ring

end AlgebraicIdentities

section CochranSingleSample

private lemma map_sum_pi_stdGaussianReal (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map (fun y : ι → ℝ ↦ ∑ i, y i) =
      gaussianReal 0 (NNReal.mk (Fintype.card ι) (Nat.cast_nonneg _)) := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure
      (gaussianReal (0 : ℝ) (NNReal.mk (Fintype.card ι) (Nat.cast_nonneg _))) :=
    instIsProbabilityMeasureGaussianReal _ _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hexp (y : ι → ℝ) :
      Complex.exp (↑(⟪∑ i, y i, t⟫) * Complex.I) =
        ∏ i : ι, Complex.exp (↑(y i) * ↑t * Complex.I) := by
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.sum_mul, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  change (∫ y : ι → ℝ, Complex.exp (↑(⟪∑ i, y i, t⟫) * Complex.I)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1)) = _
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : ι) (x : ℝ) ↦
      Complex.exp (↑x * ↑t * Complex.I))]
  have hfac : (∫ x : ℝ, Complex.exp (↑x * ↑t * Complex.I) ∂gaussianReal (0 : ℝ) 1) =
      charFun (gaussianReal (0 : ℝ) 1) t := by
    rw [charFun_apply]
    congr 1
    funext x
    simp [RCLike.inner_apply, mul_comm]
  rw [Finset.prod_congr rfl fun (_ : ι) _ ↦ hfac]
  rw [Finset.prod_const, Finset.card_univ, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_natCast_mul]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub]
  push_cast
  ring

private lemma map_sampleMean_sampleSumSqDev_pi_stdGaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
        (fun y ↦ (sampleMean y, sampleSumSqDev y)) =
      (gaussianReal (0 : ℝ) ⟨(Fintype.card ι : ℝ)⁻¹, by positivity⟩).prod
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hi₀ : ι := Classical.arbitrary ι
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure
      (gaussianReal (0 : ℝ) (NNReal.mk (Fintype.card ι : ℝ)⁻¹ (by positivity))) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (by linarith [show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard_pos])
  let oneVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ 1)
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {oneVec}
  have hnorm : ‖oneVec‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [oneVec]
  have hne : oneVec ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard_pos
    linarith
  have hfin : Module.finrank ℝ Kᗮ = Fintype.card ι - 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hne,
      finrank_euclideanSpace]
  have hinner (x : EuclideanSpace ℝ ι) : ⟪oneVec, x⟫ = ∑ i, x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, oneVec]
  have hK (x : EuclideanSpace ℝ ι) :
      K.starProjection x = ((∑ i, x i) / (Fintype.card ι : ℝ)) • oneVec := by
    dsimp [K]
    rw [Submodule.starProjection_singleton, hinner x, hnorm, RCLike.ofReal_real_eq_id, id_eq]
  have hK_eval (x : EuclideanSpace ℝ ι) :
      (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀ = sampleMean x.ofLp := by
    rw [← Submodule.starProjection_apply, hK]
    simp [oneVec, sampleMean_apply]
  have hK_orth (x : EuclideanSpace ℝ ι) :
      ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2 = sampleSumSqDev x.ofLp := by
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
      Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hK x, oneVec, sampleMean_apply]
  let fam : Fin 2 → Submodule ℝ (EuclideanSpace ℝ ι) := fun i ↦ if i = 0 then K else Kᗮ
  have hfam : Pairwise fun i j : Fin 2 ↦ fam i ⟂ fam j := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> try exact (hij rfl).elim
    · exact Submodule.isOrtho_orthogonal_right K
    · exact Submodule.isOrtho_orthogonal_left K
  have hind := (iIndepFun_orthogonalProjectionOnto_stdGaussian fam hfam).indepFun
    (by decide : (0 : Fin 2) ≠ 1)
  have hm1 : Measurable (fun v : fam 0 ↦ (v : EuclideanSpace ℝ ι) hi₀) :=
    (EuclideanSpace.proj hi₀).continuous.measurable.comp continuous_subtypeVal.measurable
  have hm2 : Measurable (fun v : fam 1 ↦ ‖v‖ ^ 2) :=
    continuous_norm.measurable.pow_const 2
  have hind_scalars := hind.comp hm1 hm2
  have hlaw_mean :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦
          ((fam 0).orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀)
        (gaussianReal (0 : ℝ) (NNReal.mk (Fintype.card ι : ℝ)⁻¹ (by positivity)))
        (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine ⟨(hm1.comp (fam 0).orthogonalProjectionOnto.continuous.measurable).aemeasurable, ?_⟩
    have hcomp_eval : (fun x : EuclideanSpace ℝ ι ↦
        (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀) ∘ WithLp.toLp 2 =
        sampleMean := by
      funext y
      exact hK_eval (WithLp.toLp 2 y)
    have hpi_mean : (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
        (sampleMean : (ι → ℝ) → ℝ) =
        gaussianReal (0 : ℝ) (NNReal.mk (Fintype.card ι : ℝ)⁻¹ (by positivity)) := by
      have hdiv : (sampleMean : (ι → ℝ) → ℝ) =
          (fun s : ℝ ↦ s / (Fintype.card ι : ℝ)) ∘ fun y ↦ ∑ i, y i := by
        funext y
        simp [sampleMean_apply]
      rw [hdiv, ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_pi_stdGaussianReal ι,
        gaussianReal_map_div_const (μ := (0 : ℝ))
          (v := NNReal.mk (Fintype.card ι) (Nat.cast_nonneg _)) (Fintype.card ι : ℝ)]
      simp only [zero_div]
      congr 1
      apply NNReal.coe_injective
      change (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) ^ 2) = (Fintype.card ι : ℝ)⁻¹
      have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
      field_simp [hn0]
    have hto : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
    have hmK : Measurable (fun x : EuclideanSpace ℝ ι ↦
        (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀) :=
      (EuclideanSpace.proj hi₀).continuous.measurable.comp
        (continuous_subtypeVal.measurable.comp K.orthogonalProjectionOnto.continuous.measurable)
    change Measure.map (fun x : EuclideanSpace ℝ ι ↦
        (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀)
        (stdGaussian (EuclideanSpace ℝ ι)) = _
    rw [← map_pi_eq_stdGaussian, Measure.map_map hmK hto, hcomp_eval, hpi_mean]
  have hlaw_ss :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ ‖(fam 1).orthogonalProjectionOnto x‖ ^ 2)
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hss : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2)
        (chiSquaredMeasure (Module.finrank ℝ Kᗮ))
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι)))
        |>.norm_sq_orthogonalProjectionOnto_stdGaussian Kᗮ
    have hfinR : (Module.finrank ℝ Kᗮ : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [hfin, Nat.cast_sub hcard_pos]
      simp
    rw [hfinR] at hss
    exact hss
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hlaw_mean hlaw_ss).1 hind_scalars
  have hto : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hm_pair : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (((fam 0).orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀,
       ‖(fam 1).orthogonalProjectionOnto x‖ ^ 2)) :=
    (hm1.comp (fam 0).orthogonalProjectionOnto.continuous.measurable).prodMk
      (hm2.comp (fam 1).orthogonalProjectionOnto.continuous.measurable)
  have hmap_pair : (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
      (fun y ↦ (sampleMean y, sampleSumSqDev y)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x : EuclideanSpace ℝ ι ↦
        (((fam 0).orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀,
         ‖(fam 1).orthogonalProjectionOnto x‖ ^ 2)) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hm_pair hto]
    congr 1
    funext y
    exact Prod.ext (hK_eval (WithLp.toLp 2 y)).symm (hK_orth (WithLp.toLp 2 y)).symm
  rw [hmap_pair]
  exact hprod.map_eq

/-- **Cochran's theorem (product-measure form)**: for any nonempty finite index type `ι` and
`0 < σ`, under the product measure of `N(μ, σ ^ 2)`, the pair
`(sampleMean x, sampleSumSqDev x / σ ^ 2)` has law
`N(μ, σ ^ 2 / Fintype.card ι) ⊗ χ²_{Fintype.card ι - 1}` (including `Fintype.card ι = 1`, where
`χ²_0 = δ_0`). -/
theorem map_sampleMean_sampleSumSqDev_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2)) =
      (gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩).prod
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hm_mean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let v₀ : ℝ≥0 := ⟨(Fintype.card ι : ℝ)⁻¹, by positivity⟩
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) v₀) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure
      (gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (by linarith [show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard_pos])
  have hfac : gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      (gaussianReal (0 : ℝ) 1).map (fun z ↦ μ + σ * z) := by
    rw [gaussianReal_map_const_add_const_mul 0 1 μ σ, mul_zero, add_zero, mul_one]
    congr 1
  have hpi : (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map (fun z i ↦ μ + σ * z i) := by
    have hsf : ∀ _ : ι, SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun z ↦ μ + σ * z)) :=
      fun _ ↦ by rw [← hfac]; infer_instance
    simp only [hfac]
    exact (Measure.pi_map_pi fun _ ↦
      (measurable_const_add μ |>.comp (measurable_const_mul σ)).aemeasurable).symm
  have hcomp : (fun x : ι → ℝ ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2)) ∘
      (fun (z : ι → ℝ) i ↦ μ + σ * z i) =
      (Prod.map (fun u : ℝ ↦ μ + σ * u) id) ∘ (fun z ↦ (sampleMean z, sampleSumSqDev z)) := by
    funext z
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    refine Prod.ext ?_ ?_
    · have hadd : (fun i ↦ μ + σ * z i) = fun i ↦ σ * z i + μ := funext fun _ ↦ add_comm _ _
      rw [hadd, sampleMean_add_const, sampleMean_const_mul, add_comm]
    · have hadd : (fun i ↦ μ + σ * z i) = fun i ↦ σ * z i + μ := funext fun _ ↦ add_comm _ _
      rw [hadd, sampleSumSqDev_add_const, sampleSumSqDev_const_mul]
      field_simp [hσ.ne']
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sampleMean_sampleSumSqDev_pi_stdGaussianReal]
  have hm1 : (gaussianReal (0 : ℝ) v₀).map (fun u ↦ μ + σ * u) =
      gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩ := by
    rw [gaussianReal_map_const_add_const_mul 0 v₀ μ σ, mul_zero, add_zero]
    congr 1
  change ((gaussianReal (0 : ℝ) v₀).prod (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1))).map
      (Prod.map (fun u ↦ μ + σ * u) id) = _
  rw [← Measure.map_prod_map (gaussianReal (0 : ℝ) v₀)
    (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) (by fun_prop) measurable_id,
    hm1, Measure.map_id]

private lemma hasLaw_sampleMean_sampleSumSqDev_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun x : ι → ℝ ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2))
      ((gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩).prod
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)))
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hm_mean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  exact ⟨by fun_prop, map_sampleMean_sampleSumSqDev_pi_gaussianReal μ hσ⟩

/-- Marginal normal law of `ProbabilityTheory.sampleMean` under i.i.d. `N(μ, σ ^ 2)`. -/
theorem hasLaw_sampleMean_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (sampleMean : (ι → ℝ) → ℝ)
      (gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩)
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (by linarith [show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast Fintype.card_pos (α := ι)])
  exact MeasureTheory.measurePreserving_fst.hasLaw.fun_comp
    (hasLaw_sampleMean_sampleSumSqDev_pi_gaussianReal μ hσ)

/-- Marginal chi-squared law of `sampleSumSqDev x / σ ^ 2` under i.i.d. `N(μ, σ ^ 2)`. -/
theorem hasLaw_sampleSumSqDev_div_sq_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun x : ι → ℝ ↦ sampleSumSqDev x / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1))
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let _ : IsProbabilityMeasure
      (gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure
      (by linarith [show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast Fintype.card_pos (α := ι)])
  exact MeasureTheory.measurePreserving_snd.hasLaw.fun_comp
    (hasLaw_sampleMean_sampleSumSqDev_pi_gaussianReal μ hσ)

/-- Independence of `sampleMean` and `sampleSumSqDev` under i.i.d. `N(μ, σ ^ 2)`. -/
theorem indepFun_sampleMean_sampleSumSqDev_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IndepFun (sampleMean : (ι → ℝ) → ℝ) sampleSumSqDev
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hind := (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_sampleMean_pi_gaussianReal (ι := ι) μ hσ)
    (hasLaw_sampleSumSqDev_div_sq_pi_gaussianReal (ι := ι) μ hσ)).2
      (hasLaw_sampleMean_sampleSumSqDev_pi_gaussianReal (ι := ι) μ hσ)
  have heq : (sampleSumSqDev : (ι → ℝ) → ℝ) =
      fun x ↦ σ ^ 2 * (sampleSumSqDev x / σ ^ 2) := by
    funext x
    field_simp [hσ.ne']
  rw [heq]
  exact hind.comp measurable_id (measurable_const_mul (σ ^ 2))

/-- **Cochran's theorem (random-variable form)**: for mutually independent random variables
`X i ~ N(μ, σ ^ 2)` over a nonempty finite index type `ι` (`0 < σ`), the pair
`(sampleMean (X · ω), sampleSumSqDev (X · ω) / σ ^ 2)` has joint law
`N(μ, σ ^ 2 / Fintype.card ι) ⊗ χ²_{Fintype.card ι - 1}`. -/
theorem hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (sampleMean (fun i ↦ X i ω), sampleSumSqDev (fun i ↦ X i ω) / σ ^ 2))
      ((gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩).prod
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1))) P :=
  (hasLaw_sampleMean_sampleSumSqDev_pi_gaussianReal (ι := ι) μ hσ).fun_comp (hind.hasLaw_pi hX)

/-- Marginal normal law of `sampleMean` for mutually independent `X i ~ N(μ, σ ^ 2)`. -/
theorem hasLaw_sampleMean_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩) P :=
  (hasLaw_sampleMean_pi_gaussianReal (ι := ι) μ hσ).fun_comp (hind.hasLaw_pi hX)

/-- Marginal chi-squared law of `sampleSumSqDev / σ ^ 2` for mutually independent
`X i ~ N(μ, σ ^ 2)`. -/
theorem hasLaw_sampleSumSqDev_div_sq_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ sampleSumSqDev (fun i ↦ X i ω) / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P :=
  (hasLaw_sampleSumSqDev_div_sq_pi_gaussianReal (ι := ι) μ hσ).fun_comp (hind.hasLaw_pi hX)

/-- Independence of `sampleMean` and `sampleSumSqDev` for mutually independent
`X i ~ N(μ, σ ^ 2)`. -/
theorem indepFun_sampleMean_sampleSumSqDev_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleSumSqDev (fun i ↦ X i ω)) P := by
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure P := (hX (Classical.arbitrary ι)).isProbabilityMeasure
  have hjoint := hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun hσ hind hX
  have hind' := (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_sampleMean_of_iIndepFun hσ hind hX)
    (hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ hind hX)).2 hjoint
  have heq : (fun ω ↦ sampleSumSqDev (fun i ↦ X i ω)) =
      fun ω ↦ σ ^ 2 * (sampleSumSqDev (fun i ↦ X i ω) / σ ^ 2) := by
    funext ω
    field_simp [hσ.ne']
  rw [heq]
  exact hind'.comp measurable_id (measurable_const_mul (σ ^ 2))

/-- `Fin n` specialization of `ProbabilityTheory.map_sampleMean_sampleSumSqDev_pi_gaussianReal`
for `0 < n` and `0 < σ`. -/
theorem map_sampleMean_sampleSumSqDev_pi_gaussianReal_fin
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2)) =
      (gaussianReal μ ⟨σ ^ 2 / n, by positivity⟩).prod (chiSquaredMeasure ((n : ℝ) - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using
    map_sampleMean_sampleSumSqDev_pi_gaussianReal (ι := Fin n) μ hσ

/-- `Fin n` specialization of `ProbabilityTheory.hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun`
for `0 < n` and `0 < σ`. -/
theorem hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (sampleMean (fun i ↦ X i ω), sampleSumSqDev (fun i ↦ X i ω) / σ ^ 2))
      ((gaussianReal μ ⟨σ ^ 2 / n, by positivity⟩).prod (chiSquaredMeasure ((n : ℝ) - 1))) P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun hσ hind hX

end CochranSingleSample

section TwoSampleContrast

private lemma map_rotate_prod_stdGaussianReal (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)).map
        (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2, -b * p.1 + a * p.2)) =
      (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1) := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let μ := (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)
  let rot : ℝ × ℝ → ℝ × ℝ := fun p ↦ (a * p.1 + b * p.2, -b * p.1 + a * p.2)
  have hto : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) := by fun_prop
  have hmap : (μ.map rot).map (WithLp.toLp 2) = μ.map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    ext t
    rw [Measure.map_map hto (by fun_prop), charFun_prod, charFun_gaussianReal, charFun_gaussianReal,
      charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    let u : WithLp 2 (ℝ × ℝ) :=
      WithLp.toLp 2 (a * t.ofLp.1 - b * t.ofLp.2, b * t.ofLp.1 + a * t.ofLp.2)
    have hinn : ∀ p : ℝ × ℝ, ⟪WithLp.toLp 2 (rot p), t⟫ = ⟪WithLp.toLp 2 p, u⟫ := by
      intro p
      simp only [WithLp.prod_inner_apply, rot, u, RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [Function.comp_apply, hinn]
    have hcf : (∫ x : ℝ × ℝ, Complex.exp (↑⟪WithLp.toLp 2 x, u⟫ * Complex.I) ∂μ) =
        charFun (μ.map (WithLp.toLp 2)) u := by
      rw [charFun_apply, integral_map hto.aemeasurable (by fun_prop)]
    rw [hcf, charFun_prod, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    simp only [u, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    push_cast
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    linear_combination (-(t.ofLp.1 : ℂ) ^ 2 / 2 - (t.ofLp.2 : ℂ) ^ 2 / 2) * habC
  have hof : Measurable (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) := by fun_prop
  have h1 := congrArg (fun ν : Measure (WithLp 2 (ℝ × ℝ)) ↦ ν.map WithLp.ofLp) hmap
  rw [Measure.map_map hof (by fun_prop), Measure.map_map hof hto] at h1
  simpa only [Function.comp_def, WithLp.ofLp_toLp, Measure.map_id'] using h1

/-- **Two-sample pooled-mean and contrast factorization**: for independent sample means
`Xbar ~ N(μ, σ ^ 2 / n₁)` and `Ybar ~ N(μ, σ ^ 2 / n₂)` (`0 < n₁`, `0 < n₂`, `0 < σ`), the pooled
mean `(n₁ * Xbar + n₂ * Ybar) / (n₁ + n₂)` and normalized contrast
`√(n₁ * n₂ / (n₁ + n₂)) * (Ybar - Xbar)` have joint product law
`N(μ, σ ^ 2 / (n₁ + n₂)) ⊗ N(0, σ ^ 2)`. -/
theorem hasLaw_twoSample_pooledMean_contrast_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xbar Ybar : Ω → ℝ}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {μ σ : ℝ} (hσ : 0 < σ)
    (hind : IndepFun Xbar Ybar P)
    (hX : HasLaw Xbar (gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩) P)
    (hY : HasLaw Ybar (gaussianReal μ ⟨σ ^ 2 / n₂, by positivity⟩) P) :
    HasLaw
      (fun ω ↦ (((n₁ : ℝ) * Xbar ω + (n₂ : ℝ) * Ybar ω) / ((n₁ : ℝ) + n₂),
        √((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) * (Ybar ω - Xbar ω)))
      ((gaussianReal μ ⟨σ ^ 2 / ((n₁ : ℝ) + n₂), by positivity⟩).prod
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)) P := by
  let v₁ : ℝ≥0 := ⟨σ ^ 2 / n₁, by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 / n₂, by positivity⟩
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ v₁) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ v₂) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let U₁ : Ω → ℝ := fun ω ↦ (√(n₁ : ℝ) / σ) * (Xbar ω - μ)
  let U₂ : Ω → ℝ := fun ω ↦ (√(n₂ : ℝ) / σ) * (Ybar ω - μ)
  have hU₁ : HasLaw U₁ (gaussianReal 0 1) P := by
    have hm : (gaussianReal μ v₁).map (fun x ↦ (√(n₁ : ℝ) / σ) * (x - μ)) = gaussianReal 0 1 := by
      have hlin : (fun x : ℝ ↦ (√(n₁ : ℝ) / σ) * (x - μ)) =
          fun x ↦ -(√(n₁ : ℝ) / σ) * μ + (√(n₁ : ℝ) / σ) * x := by
        funext x
        ring
      rw [hlin, gaussianReal_map_const_add_const_mul μ v₁]
      refine congrArg₂ gaussianReal (by ring) ?_
      apply NNReal.coe_injective
      change (√(n₁ : ℝ) / σ) ^ 2 * (σ ^ 2 / (n₁ : ℝ)) = 1
      have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
      rw [div_pow, Real.sq_sqrt hn1_pos.le]
      field_simp [hσ.ne', hn1_pos.ne']
    exact (HasLaw.mk (by fun_prop) hm).fun_comp hX
  have hU₂ : HasLaw U₂ (gaussianReal 0 1) P := by
    have hm : (gaussianReal μ v₂).map (fun y ↦ (√(n₂ : ℝ) / σ) * (y - μ)) = gaussianReal 0 1 := by
      have hlin : (fun y : ℝ ↦ (√(n₂ : ℝ) / σ) * (y - μ)) =
          fun y ↦ -(√(n₂ : ℝ) / σ) * μ + (√(n₂ : ℝ) / σ) * y := by
        funext y
        ring
      rw [hlin, gaussianReal_map_const_add_const_mul μ v₂]
      refine congrArg₂ gaussianReal (by ring) ?_
      apply NNReal.coe_injective
      change (√(n₂ : ℝ) / σ) ^ 2 * (σ ^ 2 / (n₂ : ℝ)) = 1
      have hn2_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
      rw [div_pow, Real.sq_sqrt hn2_pos.le]
      field_simp [hσ.ne', hn2_pos.ne']
    exact (HasLaw.mk (by fun_prop) hm).fun_comp hY
  have hU_ind : IndepFun U₁ U₂ P :=
    hind.comp (measurable_const_mul (√(n₁ : ℝ) / σ) |>.comp (measurable_id.sub_const μ))
      (measurable_const_mul (√(n₂ : ℝ) / σ) |>.comp (measurable_id.sub_const μ))
  have hU_pair : HasLaw (fun ω ↦ (U₁ ω, U₂ ω))
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) P :=
    hU_ind.hasLaw_prod hU₁ hU₂
  let N : ℝ := (n₁ : ℝ) + n₂
  have hN : 0 < N := by dsimp [N]; positivity
  have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn2_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  let a : ℝ := √((n₁ : ℝ) / N)
  let b : ℝ := √((n₂ : ℝ) / N)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
    exact div_self hN.ne'
  have hV_pair : HasLaw (fun ω ↦ (a * U₁ ω + b * U₂ ω, -b * U₁ ω + a * U₂ ω))
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) P :=
    (HasLaw.mk (by fun_prop) (map_rotate_prod_stdGaussianReal a b hab)).fun_comp hU_pair
  let scale : ℝ × ℝ → ℝ × ℝ := fun q ↦ (μ + (σ / √N) * q.1, σ * q.2)
  have hscale_map : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)).map scale =
      (gaussianReal μ ⟨σ ^ 2 / N, by positivity⟩).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
    change ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)).map
        (Prod.map (fun q1 : ℝ ↦ μ + (σ / √N) * q1) (fun q2 : ℝ ↦ σ * q2)) = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    have hm1 : (gaussianReal (0 : ℝ) 1).map (fun q1 : ℝ ↦ μ + (σ / √N) * q1) =
        gaussianReal μ ⟨σ ^ 2 / N, by positivity⟩ := by
      rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
      congr 1
      apply NNReal.coe_injective
      change (σ / √N) ^ 2 = σ ^ 2 / N
      rw [div_pow, Real.sq_sqrt hN.le]
    have hm2 : (gaussianReal (0 : ℝ) 1).map (fun q2 : ℝ ↦ σ * q2) =
        gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
    rw [hm1, hm2]
  have hjoint := (HasLaw.mk (by fun_prop) hscale_map).fun_comp hV_pair
  refine hjoint.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [Function.comp_apply, scale, U₁, U₂, a, b, N]
  have hsqrtN : √((n₁ : ℝ) + n₂) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  refine Prod.ext ?_ ?_
  · rw [Real.sqrt_div hn1_pos.le, Real.sqrt_div hn2_pos.le, mul_add]
    have h1 : √(n₁ : ℝ) * √(n₁ : ℝ) = n₁ := Real.mul_self_sqrt hn1_pos.le
    have h2 : √(n₂ : ℝ) * √(n₂ : ℝ) = n₂ := Real.mul_self_sqrt hn2_pos.le
    have hN2 : √((n₁ : ℝ) + n₂) * √((n₁ : ℝ) + n₂) = (n₁ : ℝ) + n₂ := Real.mul_self_sqrt hN.le
    have ht1 : σ / √((n₁ : ℝ) + n₂) *
          (√(n₁ : ℝ) / √((n₁ : ℝ) + n₂) * (√(n₁ : ℝ) / σ * (Xbar ω - μ))) =
        (n₁ : ℝ) / ((n₁ : ℝ) + n₂) * (Xbar ω - μ) := by
      calc
        σ / √((n₁ : ℝ) + n₂) *
            (√(n₁ : ℝ) / √((n₁ : ℝ) + n₂) * (√(n₁ : ℝ) / σ * (Xbar ω - μ)))
            = (σ / σ) * ((√(n₁ : ℝ) * √(n₁ : ℝ)) / (√((n₁ : ℝ) + n₂) * √((n₁ : ℝ) + n₂))) *
                (Xbar ω - μ) := by ring
        _ = (n₁ : ℝ) / ((n₁ : ℝ) + n₂) * (Xbar ω - μ) := by
          rw [div_self hσ.ne', h1, hN2, one_mul]
    have ht2 : σ / √((n₁ : ℝ) + n₂) *
          (√(n₂ : ℝ) / √((n₁ : ℝ) + n₂) * (√(n₂ : ℝ) / σ * (Ybar ω - μ))) =
        (n₂ : ℝ) / ((n₁ : ℝ) + n₂) * (Ybar ω - μ) := by
      calc
        σ / √((n₁ : ℝ) + n₂) *
            (√(n₂ : ℝ) / √((n₁ : ℝ) + n₂) * (√(n₂ : ℝ) / σ * (Ybar ω - μ)))
            = (σ / σ) * ((√(n₂ : ℝ) * √(n₂ : ℝ)) / (√((n₁ : ℝ) + n₂) * √((n₁ : ℝ) + n₂))) *
                (Ybar ω - μ) := by ring
        _ = (n₂ : ℝ) / ((n₁ : ℝ) + n₂) * (Ybar ω - μ) := by
          rw [div_self hσ.ne', h2, hN2, one_mul]
    rw [ht1, ht2]
    field_simp [hN.ne']
    ring
  · have hprod_sq : √((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) =
        (√(n₁ : ℝ) * √(n₂ : ℝ)) / √((n₁ : ℝ) + n₂) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hn1_pos.le]
    rw [Real.sqrt_div hn1_pos.le, Real.sqrt_div hn2_pos.le, hprod_sq]
    field_simp [hσ.ne', hsqrtN]
    ring

/-- Independence of the pooled mean `(n₁ * Xbar + n₂ * Ybar) / (n₁ + n₂)` and the normalized
contrast `√(n₁ * n₂ / (n₁ + n₂)) * (Ybar - Xbar)` for independent `Xbar ~ N(μ, σ ^ 2 / n₁)`
and `Ybar ~ N(μ, σ ^ 2 / n₂)`. -/
theorem indepFun_twoSample_pooledMean_contrast_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xbar Ybar : Ω → ℝ}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {μ σ : ℝ} (hσ : 0 < σ)
    (hind : IndepFun Xbar Ybar P)
    (hX : HasLaw Xbar (gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩) P)
    (hY : HasLaw Ybar (gaussianReal μ ⟨σ ^ 2 / n₂, by positivity⟩) P) :
    IndepFun
      (fun ω ↦ ((n₁ : ℝ) * Xbar ω + (n₂ : ℝ) * Ybar ω) / ((n₁ : ℝ) + n₂))
      (fun ω ↦ √((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) * (Ybar ω - Xbar ω)) P := by
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2 / ((n₁ : ℝ) + n₂), by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hjoint := hasLaw_twoSample_pooledMean_contrast_of_indepFun hn₁ hn₂ hσ hind hX hY
  have hpool : HasLaw (fun ω ↦ ((n₁ : ℝ) * Xbar ω + (n₂ : ℝ) * Ybar ω) / ((n₁ : ℝ) + n₂))
      (gaussianReal μ ⟨σ ^ 2 / ((n₁ : ℝ) + n₂), by positivity⟩) P :=
    MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hjoint
  have hcon : HasLaw (fun ω ↦ √((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) * (Ybar ω - Xbar ω))
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hjoint
  exact (indepFun_iff_hasLaw_prodMk_prod hpool hcon).2 hjoint

/-- Marginal normal law `N(μ, σ ^ 2 / (n₁ + n₂))` of the two-sample pooled mean. -/
theorem hasLaw_twoSample_pooledMean_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xbar Ybar : Ω → ℝ}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {μ σ : ℝ} (hσ : 0 < σ)
    (hind : IndepFun Xbar Ybar P)
    (hX : HasLaw Xbar (gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩) P)
    (hY : HasLaw Ybar (gaussianReal μ ⟨σ ^ 2 / n₂, by positivity⟩) P) :
    HasLaw (fun ω ↦ ((n₁ : ℝ) * Xbar ω + (n₂ : ℝ) * Ybar ω) / ((n₁ : ℝ) + n₂))
      (gaussianReal μ ⟨σ ^ 2 / ((n₁ : ℝ) + n₂), by positivity⟩) P := by
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2 / ((n₁ : ℝ) + n₂), by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  exact MeasureTheory.measurePreserving_fst.hasLaw.fun_comp
    (hasLaw_twoSample_pooledMean_contrast_of_indepFun hn₁ hn₂ hσ hind hX hY)

/-- Marginal normal law `N(0, σ ^ 2)` of the two-sample normalized contrast
`√(n₁ * n₂ / (n₁ + n₂)) * (Ybar - Xbar)`. -/
theorem hasLaw_twoSample_contrast_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xbar Ybar : Ω → ℝ}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {μ σ : ℝ} (hσ : 0 < σ)
    (hind : IndepFun Xbar Ybar P)
    (hX : HasLaw Xbar (gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩) P)
    (hY : HasLaw Ybar (gaussianReal μ ⟨σ ^ 2 / n₂, by positivity⟩) P) :
    HasLaw (fun ω ↦ √((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) * (Ybar ω - Xbar ω))
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2 / ((n₁ : ℝ) + n₂), by positivity⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  exact MeasureTheory.measurePreserving_snd.hasLaw.fun_comp
    (hasLaw_twoSample_pooledMean_contrast_of_indepFun hn₁ hn₂ hσ hind hX hY)

/-- Scaled squared two-sample contrast `((n₁ * n₂ / (n₁ + n₂)) * (Ybar - Xbar) ^ 2) / σ ^ 2`
has law `χ²_1`. -/
theorem hasLaw_twoSample_contrast_sq_div_sq_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xbar Ybar : Ω → ℝ}
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {μ σ : ℝ} (hσ : 0 < σ)
    (hind : IndepFun Xbar Ybar P)
    (hX : HasLaw Xbar (gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩) P)
    (hY : HasLaw Ybar (gaussianReal μ ⟨σ ^ 2 / n₂, by positivity⟩) P) :
    HasLaw (fun ω ↦ ((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) * (Ybar ω - Xbar ω) ^ 2 / σ ^ 2)
      (chiSquaredMeasure 1) P := by
  have hcon := hasLaw_twoSample_contrast_of_indepFun hn₁ hn₂ hσ hind hX hY
  have hm : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (fun x : ℝ ↦ x ^ 2 / σ ^ 2) =
      chiSquaredMeasure 1 := by
    have hmul : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (fun x : ℝ ↦ x / σ) =
        gaussianReal 0 1 := by
      have hdiv : (fun x : ℝ ↦ x / σ) = fun x ↦ σ⁻¹ * x := by
        funext x
        simp [div_eq_mul_inv, mul_comm]
      rw [hdiv, gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := ⟨σ ^ 2, sq_nonneg σ⟩) σ⁻¹,
        mul_zero]
      congr 1
      apply NNReal.coe_injective
      change (σ⁻¹) ^ 2 * σ ^ 2 = 1
      field_simp [hσ.ne']
    have hsq : (fun x : ℝ ↦ x ^ 2 / σ ^ 2) = (fun u : ℝ ↦ u ^ 2) ∘ (fun x ↦ x / σ) := by
      funext x
      simp [div_pow]
    rw [hsq, ← Measure.map_map (by fun_prop) (by fun_prop), hmul, gaussianReal_map_sq]
  have hlaw := (HasLaw.mk (by fun_prop) hm).fun_comp hcon
  refine hlaw.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [Function.comp_apply]
  rw [mul_pow, Real.sq_sqrt (by positivity)]

end TwoSampleContrast

section Witnesses

/-- Concrete deterministic witness at `n = 2`: for `x = ![0, 2]`, `sampleMean x = 1`,
`sampleSumSqDev x = 2`, and `∑ i, x i ^ 2 = 4 = sampleSumSqDev x + 2 * sampleMean x ^ 2`. -/
theorem sum_sq_fin_two_zero_two_witness :
    sampleMean (![0, 2] : Fin 2 → ℝ) = 1 ∧
      sampleSumSqDev (![0, 2] : Fin 2 → ℝ) = 2 ∧
      (∑ i : Fin 2, (![0, 2] : Fin 2 → ℝ) i ^ 2) = 4 := by
  have hm : sampleMean (![0, 2] : Fin 2 → ℝ) = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_two]
    norm_num
  have hss : sampleSumSqDev (![0, 2] : Fin 2 → ℝ) = 2 := by
    rw [sampleSumSqDev_apply, Fin.sum_univ_two, hm]
    norm_num
  have hraw : (∑ i : Fin 2, (![0, 2] : Fin 2 → ℝ) i ^ 2) = 4 := by
    rw [sum_sq_eq_sumSqDev_add_mul_sampleMean_sq, hm, hss]
    norm_num
  exact ⟨hm, hss, hraw⟩

/-- Concrete distributional witness (`n = 2`, `μ = 0`, `σ = 1`): Cochran's theorem specializes to
`(sampleMean x, sampleSumSqDev x)` having law `N(0, 1 / 2) ⊗ χ²_1`. -/
theorem map_sampleMean_sampleSumSqDev_pi_gaussianReal_two_zero_one :
    (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1).map
        (fun x ↦ (sampleMean x, sampleSumSqDev x)) =
      (gaussianReal (0 : ℝ) ⟨1 / 2, by norm_num⟩).prod (chiSquaredMeasure 1) := by
  have h := map_sampleMean_sampleSumSqDev_pi_gaussianReal_fin (n := 2) (by decide : 0 < 2) 0
    (σ := 1) one_pos
  have hvar : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    change (1 : ℝ) ^ 2 = 1
    norm_num
  have hvar2 : (⟨(1 : ℝ) ^ 2 / ((2 : ℕ) : ℝ), by positivity⟩ : ℝ≥0) = ⟨1 / 2, by norm_num⟩ := by
    apply NNReal.coe_injective
    change (1 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) = 1 / 2
    norm_num
  have hdeg : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have hpi : (fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) ⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩) =
      fun _ ↦ gaussianReal (0 : ℝ) 1 :=
    funext fun _ ↦ congrArg (gaussianReal 0) hvar
  have hfn : (fun x : Fin 2 → ℝ ↦ (sampleMean x, sampleSumSqDev x / (1 : ℝ) ^ 2)) =
      fun x ↦ (sampleMean x, sampleSumSqDev x) := by
    funext x
    simp
  rw [hpi, hfn, hvar2, hdeg] at h
  exact h

end Witnesses

end ProbabilityTheory
