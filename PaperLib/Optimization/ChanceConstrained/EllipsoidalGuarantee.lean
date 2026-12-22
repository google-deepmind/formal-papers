module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Ellipsoidal and Ellipsoidal-Box Chance-Constraint Guarantees

Reusable chance-constraint guarantees for Gaussian and independent bounded sub-Gaussian
uncertainties over ellipsoids and box-truncated ellipsoids:

1. **Gaussian halfspace quantile guarantee and ellipsoid equivalence**:
   `ChanceConstrained.quantile_gaussianReal_zero_one_nonneg`,
   `ChanceConstrained.gaussian_halfspace_chance_of_quantile_le`, and
   `ChanceConstrained.gaussian_halfspace_ellipsoid_iff`.
2. **Conditioned Gaussian ellipsoidal-box guarantee**:
   `ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee`,
   `ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee_cond`, and
   `ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee_cond_real`.
3. **Hoeffding ellipsoidal-box guarantee for independent zero-mean bounded uncertainties**:
   `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee`,
   `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_log`,
   `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_of_one_le`, and
   `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_of_quarter_one_le`.
4. **Non-vacuity and sharpness witnesses**:
   `ChanceConstrained.gaussian_singular_fin2_witness` and
   `ChanceConstrained.hoeffding_covariance_condition_sharp_witness`.

## Main declarations

- `ChanceConstrained.quantile_gaussianReal_zero_one_nonneg`
- `ChanceConstrained.gaussian_halfspace_chance_of_quantile_le`
- `ChanceConstrained.gaussian_halfspace_ellipsoid_iff`
- `ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee`
- `ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee_cond`
- `ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee_cond_real`
- `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee`
- `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_log`
- `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_of_one_le`
- `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_of_quarter_one_le`
- `ChanceConstrained.gaussian_singular_fin2_witness`
- `ChanceConstrained.hoeffding_covariance_condition_sharp_witness`

## References

* Karl Zhu, Yassine Bohafid, Omar Kadir, Dimitris Bertsimas, *Robust Optimization for Green
  Ammonia Production*, arXiv:2606.08335 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder

namespace ChanceConstrained

/-! ### 1. Matrix square-root inner-product helpers -/

private lemma cfc_sqrt_transpose_eq {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) :
    (let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S)ᵀ =
      (let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) := by
  classical
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma dotProduct_cfc_sqrt_mulVec {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (q ξ : ι → ℝ) :
    q ⬝ᵥ ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ ξ) =
      ⟪WithLp.toLp 2 ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ q),
        WithLp.toLp 2 ξ⟫_ℝ := by
  classical
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := cfc_sqrt_transpose_eq S
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_toLp_cfc_sqrt_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v)‖ ^ 2 =
      ⟪WithLp.toLp 2 v, S.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  rw [EuclideanSpace.norm_sq_eq]
  have hlhs : ∑ i : ι, ‖(WithLp.toLp 2 (CFC.sqrt S *ᵥ v)) i‖ ^ 2 =
      (CFC.sqrt S *ᵥ v) ⬝ᵥ (CFC.sqrt S *ᵥ v) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hmid : (CFC.sqrt S *ᵥ v) ⬝ᵥ (CFC.sqrt S *ᵥ v) = v ⬝ᵥ (S *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr, dotProduct_comm,
      Matrix.mulVec_mulVec, hsq, dotProduct_comm]
  have hrhs : ⟪WithLp.toLp 2 v, S.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = v ⬝ᵥ (S *ᵥ v) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, RCLike.inner_apply, mul_comm]
  rw [hlhs, hmid, hrhs]

private lemma norm_sq_toLp_cfc_sqrt_mulVec_eq_dotProduct {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : ι → ℝ) :
    ‖WithLp.toLp 2 ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ v)‖ ^ 2 =
      v ⬝ᵥ (S *ᵥ v) := by
  classical
  rw [norm_sq_toLp_cfc_sqrt_mulVec hS v, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toLpLin_apply, RCLike.inner_apply, mul_comm]

/-! ### 2. Gaussian halfspace quantile guarantee and ellipsoid equivalence -/

/-- For every level `u ∈ [1 / 2, 1)`, the standard Gaussian quantile is nonnegative. -/
theorem quantile_gaussianReal_zero_one_nonneg {u : ℝ} (hu_half : 1 / 2 ≤ u) (hu_lt : u < 1) :
    0 ≤ (ProbabilityTheory.gaussianReal 0 1).quantile u := by
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hu_lt⟩
  have hy : 2 * u - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu01]
  refine mul_nonneg (Real.sqrt_nonneg 2) ?_
  rw [Real.le_erfInv_iff hy, TauCeti.Real.erf_zero]
  linarith

/-- If a linear Gaussian halfspace satisfies the standard-quantile ellipsoidal margin
`c + Φ⁻¹(1 - ε) * ‖S^{1/2} q‖₂ ≤ b`, then `multivariateGaussian 0 S` assigns mass at least
`1 - ε` to `{u | c + ⟪q, u⟫ ≤ b}` (including for singular `S` and zero-variance directions). -/
theorem gaussian_halfspace_chance_of_quantile_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {q : ι → ℝ} {c b ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbound : c + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) *
      ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤ b) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b} := by
  set P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set qE : EuclideanSpace ℝ ι := WithLp.toLp 2 q
  set X : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪qE, u⟫_ℝ
  set σ : ℝ := ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖
  set v : NNReal := Real.toNNReal (σ ^ 2)
  have hX_meas : Measurable X := (innerSL ℝ qE).continuous.measurable
  have hset : {u : EuclideanSpace ℝ ι | c + ⟪qE, u⟫_ℝ ≤ b} = X ⁻¹' Set.Iic (b - c) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, X]
    constructor <;> intro h <;> linarith
  have hmap : P.map X = ProbabilityTheory.gaussianReal 0 v := by
    have hlaw := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) qE hS
    have hvar : ⟪qE, S.toEuclideanLin qE⟫_ℝ = σ ^ 2 :=
      (norm_sq_toLp_cfc_sqrt_mulVec hS q).symm
    have hzero : ⟪qE, (0 : EuclideanSpace ℝ ι)⟫_ℝ = 0 := inner_zero_right qE
    rw [hzero, hvar] at hlaw
    exact hlaw
  rw [hset, ← map_measureReal_apply hX_meas measurableSet_Iic, hmap]
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 (CFC.sqrt S *ᵥ q))) with hσ0 | hσpos
  · have hσ0' : σ = 0 := hσ0.symm
    have hv0 : v = 0 := by simp [v, hσ0']
    have hcb : 0 ≤ b - c := by
      have h' : c + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) * 0 ≤ b := by
        simpa [σ, ← hσ0'] using hbound
      linarith
    rw [hv0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr hcb)]
    simp only [Pi.one_apply, ENNReal.toReal_one]
    linarith
  · have hvcoe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
    have hvne : v ≠ 0 := by
      intro h
      have : (v : ℝ) = 0 := by simp [h]
      rw [hvcoe] at this
      exact (pow_ne_zero 2 hσpos.ne') this
    have hq_le : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) ≤ (b - c) / σ := by
      rw [le_div_iff₀ hσpos]
      linarith
    rw [Measure.quantile_le_iff (ProbabilityTheory.gaussianReal 0 1)
      (by linarith) (by linarith)] at hq_le
    have hcdf : cdf (ProbabilityTheory.gaussianReal 0 v) (b - c) =
        cdf (ProbabilityTheory.gaussianReal 0 1) ((b - c) / σ) := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hvne (b - c),
        hvcoe, Real.sqrt_sq hσpos.le, sub_zero]
    rw [← cdf_eq_real, hcdf]
    exact hq_le

/-- For `ε ∈ (0, 1 / 2]` and `S.PosSemidef`, the standard-quantile ellipsoidal margin is
equivalent to robust satisfaction of the halfspace constraint over the `Φ⁻¹(1 - ε)`-ball. -/
theorem gaussian_halfspace_ellipsoid_iff {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (_hS : S.PosSemidef) {q : ι → ℝ} {c b ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    (c + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) *
        ‖WithLp.toLp 2 ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ q)‖ ≤ b) ↔
      (∀ ξ : ι → ℝ, ‖WithLp.toLp 2 ξ‖ ≤ (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) →
        c + q ⬝ᵥ ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ ξ) ≤ b) := by
  classical
  set Ω : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε)
  have hΩ : 0 ≤ Ω := quantile_gaussianReal_zero_one_nonneg (by linarith) (by linarith)
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (CFC.sqrt S *ᵥ q)
  constructor
  · intro hbound ξ hξ
    have hdot : q ⬝ᵥ (CFC.sqrt S *ᵥ ξ) = ⟪v, WithLp.toLp 2 ξ⟫_ℝ :=
      dotProduct_cfc_sqrt_mulVec S q ξ
    have hcs : ⟪v, WithLp.toLp 2 ξ⟫_ℝ ≤ ‖v‖ * ‖WithLp.toLp 2 ξ‖ :=
      real_inner_le_norm v (WithLp.toLp 2 ξ)
    have hmul : ‖v‖ * ‖WithLp.toLp 2 ξ‖ ≤ Ω * ‖v‖ := by
      rw [mul_comm Ω ‖v‖]
      exact mul_le_mul_of_nonneg_left hξ (norm_nonneg v)
    linarith
  · intro hfor
    by_cases hv : v = 0
    · have h0 := hfor 0 (by simpa using hΩ)
      have hdot0 : q ⬝ᵥ (CFC.sqrt S *ᵥ (0 : ι → ℝ)) = 0 := by simp
      have hv0 : ‖v‖ = 0 := by simp [hv]
      rw [hdot0, add_zero] at h0
      change c + Ω * ‖v‖ ≤ b
      rw [hv0, mul_zero, add_zero]
      exact h0
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set ξ : ι → ℝ := (Ω / ‖v‖) • (CFC.sqrt S *ᵥ q)
      have hξLp : WithLp.toLp 2 ξ = (Ω / ‖v‖) • v := rfl
      have hξnorm : ‖WithLp.toLp 2 ξ‖ ≤ Ω := by
        rw [hξLp, norm_smul, Real.norm_of_nonneg (div_nonneg hΩ hvpos.le),
          div_mul_cancel₀ _ hvpos.ne']
      have h1 := hfor ξ hξnorm
      have hdot : q ⬝ᵥ (CFC.sqrt S *ᵥ ξ) = ⟪v, (Ω / ‖v‖) • v⟫_ℝ := by
        rw [dotProduct_cfc_sqrt_mulVec S q ξ, hξLp]
      have hval : ⟪v, (Ω / ‖v‖) • v⟫_ℝ = Ω * ‖v‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hvpos.ne']
      change c + Ω * ‖v‖ ≤ b
      linarith

/-! ### 3. Conditioned Gaussian ellipsoidal-box chance guarantee -/

private lemma measurableSet_box {ι : Type*} [Countable ι] (L U : ι → ℝ) :
    MeasurableSet {u : EuclideanSpace ℝ ι | ∀ i, L i ≤ u i ∧ u i ≤ U i} := by
  have heq : {u : EuclideanSpace ℝ ι | ∀ i, L i ≤ u i ∧ u i ≤ U i} =
      ⋂ i : ι, {u : EuclideanSpace ℝ ι | L i ≤ u i} ∩ {u : EuclideanSpace ℝ ι | u i ≤ U i} := by
    ext u
    simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hcoord : Measurable (fun u : EuclideanSpace ℝ ι ↦ u i) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable
  exact (measurableSet_le measurable_const hcoord).inter
    (measurableSet_le hcoord measurable_const)

private lemma box_dual_shift_le {ι : Type*} [Fintype ι] {L U q α β u : ι → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : ∀ i, L i ≤ u i ∧ u i ≤ U i) (c : ℝ) :
    c + ∑ i, q i * u i ≤
      c + U ⬝ᵥ β - L ⬝ᵥ α + ∑ i, (q i - β i + α i) * u i := by
  have hsum : (c + U ⬝ᵥ β - L ⬝ᵥ α + ∑ i, (q i - β i + α i) * u i) -
      (c + ∑ i, q i * u i) =
      ∑ i, (β i * (U i - u i) + α i * (u i - L i)) := by
    simp only [dotProduct]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i, β i * (U i - u i) = ∑ i, U i * β i - ∑ i, β i * u i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h2 : ∑ i, α i * (u i - L i) = ∑ i, α i * u i - ∑ i, L i * α i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h3 : ∑ i, (q i - β i + α i) * u i =
        ∑ i, q i * u i - ∑ i, β i * u i + ∑ i, α i * u i := by
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hnonneg : 0 ≤ ∑ i : ι, (β i * (U i - u i) + α i * (u i - L i)) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg
      (mul_nonneg (hβ i) (sub_nonneg.mpr (hu i).2))
      (mul_nonneg (hα i) (sub_nonneg.mpr (hu i).1))
  linarith

/-- Conditioned on a measurable box `B = ∏ [L i, U i]` of positive Gaussian probability `pB`,
if an ellipsoidal-box dual certificate holds at quantile level `1 - ε * pB`, then the conditional
halfspace probability given `B` is at least `1 - ε` (expressed as a real ratio). -/
theorem gaussian_cond_ellipsoidalBox_chance_guarantee {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {L U q : ι → ℝ} {c b ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpB : 0 < (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {u | ∀ i, L i ≤ u i ∧ u i ≤ U i})
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + U ⬝ᵥ β - L ⬝ᵥ α +
        (ProbabilityTheory.gaussianReal 0 1).quantile
          (1 - ε * (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
            {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}) *
          ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ b) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
        ({u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b} ∩ {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}) /
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
        {u | ∀ i, L i ≤ u i ∧ u i ≤ U i} := by
  set P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set B : Set (EuclideanSpace ℝ ι) := {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}
  set pB : ℝ := P.real B
  obtain ⟨α, β, hα, hβ, hbound⟩ := hcert
  have hpB_le : pB ≤ 1 := measureReal_mono (Set.subset_univ B) |>.trans_eq probReal_univ
  have hεp0 : 0 < ε * pB := mul_pos hε0 hpB
  have hεp1 : ε * pB < 1 := (mul_le_of_le_one_right hε0.le hpB_le).trans_lt hε1
  set c' : ℝ := c + U ⬝ᵥ β - L ⬝ᵥ α
  set q' : ι → ℝ := q - β + α
  have hhalf := gaussian_halfspace_chance_of_quantile_le hS (q := q') (c := c') (b := b)
    hεp0 hεp1 hbound
  set E : Set (EuclideanSpace ℝ ι) := {u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b}
  set E' : Set (EuclideanSpace ℝ ι) := {u | c' + ⟪WithLp.toLp 2 q', u⟫_ℝ ≤ b}
  have hinter : E' ∩ B ⊆ E ∩ B := by
    intro u ⟨huE', huB⟩
    refine ⟨?_, huB⟩
    have hshift := box_dual_shift_le (q := q) hα hβ huB c
    have hinner1 : ⟪WithLp.toLp 2 q, u⟫_ℝ = ∑ i, q i * u i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have hinner2 : ⟪WithLp.toLp 2 q', u⟫_ℝ = ∑ i, (q i - β i + α i) * u i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [q', RCLike.inner_apply, mul_comm]
    have huE'' : c' + ⟪WithLp.toLp 2 q', u⟫_ℝ ≤ b := huE'
    change c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b
    linarith
  have hsub : E' ⊆ (E' ∩ B) ∪ Bᶜ := fun u hu ↦ by
    by_cases huB : u ∈ B
    · exact Or.inl ⟨hu, huB⟩
    · exact Or.inr huB
  have hmeasB : MeasurableSet B := measurableSet_box L U
  have hcompl : P.real Bᶜ = 1 - pB := by
    rw [measureReal_compl hmeasB, probReal_univ]
  have hsplit : P.real E' ≤ P.real (E ∩ B) + (1 - pB) := by
    calc P.real E'
        ≤ P.real ((E' ∩ B) ∪ Bᶜ) := measureReal_mono hsub
      _ ≤ P.real (E' ∩ B) + P.real Bᶜ := measureReal_union_le _ _
      _ ≤ P.real (E ∩ B) + (1 - pB) := by
        rw [hcompl]
        exact add_le_add_left (measureReal_mono hinter (measure_ne_top P (E ∩ B))) _
  rw [le_div_iff₀ hpB]
  linarith

/-- Extended-nonnegative conditional probability form of
`ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee`. -/
theorem gaussian_cond_ellipsoidalBox_chance_guarantee_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {L U q : ι → ℝ} {c b ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpB : 0 < (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {u | ∀ i, L i ≤ u i ∧ u i ≤ U i})
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + U ⬝ᵥ β - L ⬝ᵥ α +
        (ProbabilityTheory.gaussianReal 0 1).quantile
          (1 - ε * (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
            {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}) *
          ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ b) :
    ENNReal.ofReal (1 - ε) ≤
      (ProbabilityTheory.cond (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
        {u | ∀ i, L i ≤ u i ∧ u i ≤ U i})
        {u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b} := by
  set P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set B : Set (EuclideanSpace ℝ ι) := {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}
  set E : Set (EuclideanSpace ℝ ι) := {u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b}
  have hreal := gaussian_cond_ellipsoidalBox_chance_guarantee hS hε0 hε1 hpB hcert
  have hmul : P.real B * (1 - ε) ≤ P.real (E ∩ B) := by
    rw [mul_comm]
    exact (le_div_iff₀ hpB).mp hreal
  have hPB_ne_top : P B ≠ ⊤ := measure_ne_top P B
  have hPB_ne_zero : P B ≠ 0 := by
    intro h0
    have : P.real B = 0 := by simp [measureReal_def, h0]
    linarith
  rw [ProbabilityTheory.cond_apply (measurableSet_box L U) P E, Set.inter_comm B E,
    ← ENNReal.mul_le_iff_le_inv hPB_ne_zero hPB_ne_top, ← ofReal_measureReal (s := B),
    ← ofReal_measureReal (s := E ∩ B), ← ENNReal.ofReal_mul measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hmul

/-- Real-valued conditional probability form of
`ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee`. -/
theorem gaussian_cond_ellipsoidalBox_chance_guarantee_cond_real {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {L U q : ι → ℝ} {c b ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpB : 0 < (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {u | ∀ i, L i ≤ u i ∧ u i ≤ U i})
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + U ⬝ᵥ β - L ⬝ᵥ α +
        (ProbabilityTheory.gaussianReal 0 1).quantile
          (1 - ε * (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
            {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}) *
          ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ b) :
    1 - ε ≤
      (ProbabilityTheory.cond (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
        {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}).real
        {u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b} := by
  set P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set B : Set (EuclideanSpace ℝ ι) := {u | ∀ i, L i ≤ u i ∧ u i ≤ U i}
  set E : Set (EuclideanSpace ℝ ι) := {u | c + ⟪WithLp.toLp 2 q, u⟫_ℝ ≤ b}
  have hcond := gaussian_cond_ellipsoidalBox_chance_guarantee_cond hS hε0 hε1 hpB hcert
  have hPB_ne_zero : P B ≠ 0 := by
    intro h0
    have : P.real B = 0 := by simp [measureReal_def, h0]
    linarith
  have hne : (ProbabilityTheory.cond P B) E ≠ ⊤ := by
    rw [ProbabilityTheory.cond_apply (measurableSet_box L U) P E]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPB_ne_zero) (measure_ne_top P _)
  have := ENNReal.toReal_mono hne hcond
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le)] at this

/-! ### 4. Hoeffding ellipsoidal-box chance-constraint guarantee -/

/-- Hoeffding ellipsoidal-box chance-constraint guarantee for independent zero-mean bounded random
variables `u i ∈ [L i, U i]` whose half-width radii `r i ≥ (U i - L i) / 2` are dominated by
the covariance-like matrix `S` in the sense `∑ i, (r i * v i)^2 ≤ ‖S^{1/2} v‖₂^2`. -/
theorem hoeffding_ellipsoidalBox_chance_guarantee
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι]
    {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {u : ι → Ω₀ → ℝ} (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ i, AEMeasurable (u i) μ)
    (hmean : ∀ i, μ[u i] = 0)
    {L U : ι → ℝ} (hLU : ∀ i, L i ≤ U i)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, u i ω ∈ Set.Icc (L i) (U i))
    {r : ι → ℝ} (hr : ∀ i, (U i - L i) / 2 ≤ r i)
    {S : Matrix ι ι ℝ} (_hS : S.PosSemidef)
    (hdom : ∀ v : ι → ℝ, ∑ i, (r i * v i) ^ 2 ≤
      ‖WithLp.toLp 2 ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ v)‖ ^ 2)
    {q : ι → ℝ} {c b Ω : ℝ} (hΩ : 0 ≤ Ω)
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + U ⬝ᵥ β - L ⬝ᵥ α +
        Ω * ‖WithLp.toLp 2
          ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ (q - β + α))‖ ≤ b) :
    1 - Real.exp (-Ω ^ 2 / 2) ≤ μ.real {ω | c + ∑ i, q i * u i ω ≤ b} := by
  classical
  obtain ⟨α, β, hα, hβ, hbound⟩ := hcert
  set v : ι → ℝ := q - β + α
  set σ : ℝ := ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v)‖
  let w : ι → NNReal := fun i ↦ (‖U i - L i‖₊ / 2) ^ 2
  let cVec : ι → NNReal := fun i ↦ ⟨(v i) ^ 2, sq_nonneg (v i)⟩ * w i
  have hu_subG : ∀ i, ProbabilityTheory.HasSubgaussianMGF (u i) (w i) μ := fun i ↦
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmeas i) (hbdd i) (hmean i)
  have hX_subG : ∀ i, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ v i * u i ω) (cVec i) μ :=
    fun i ↦ (hu_subG i).const_mul (v i)
  have hindep_scaled : ProbabilityTheory.iIndepFun (fun i ω ↦ v i * u i ω) μ :=
    hindep.comp (fun i x ↦ v i * x) (fun i ↦ measurable_const_mul (v i))
  have hcVec_le : ∀ i, (cVec i : ℝ) ≤ (r i * v i) ^ 2 := fun i ↦ by
    have hhw_nn : 0 ≤ (U i - L i) / 2 := div_nonneg (sub_nonneg.mpr (hLU i)) zero_le_two
    have hhw_sq : ((U i - L i) / 2) ^ 2 ≤ (r i) ^ 2 :=
      pow_le_pow_left₀ hhw_nn (hr i) 2
    have hnorm : (‖U i - L i‖₊ : ℝ) = U i - L i := by
      rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr (hLU i))]
    have hval : (cVec i : ℝ) = (v i) ^ 2 * ((U i - L i) / 2) ^ 2 := by
      rw [← hnorm]
      rfl
    rw [hval, mul_pow, mul_comm ((r i) ^ 2) ((v i) ^ 2)]
    exact mul_le_mul_of_nonneg_left hhw_sq (sq_nonneg (v i))
  have hsum_le : ∑ i, (cVec i : ℝ) ≤ σ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hcVec_le i).trans (hdom v)
  set E : Set Ω₀ := {ω | c + ∑ i, q i * u i ω ≤ b}
  have hsum_aem : AEMeasurable (fun ω ↦ c + ∑ i, q i * u i ω) μ := by
    have hfn : (fun ω ↦ c + ∑ i, q i * u i ω) =
        fun ω ↦ c + (∑ i, fun ω' ↦ q i * u i ω') ω := by
      ext ω
      simp
    rw [hfn]
    exact aemeasurable_const.add (Finset.aemeasurable_sum Finset.univ fun i _ ↦
      (hmeas i).const_mul (q i))
  have hE_null : NullMeasurableSet E μ := nullMeasurableSet_le hsum_aem aemeasurable_const
  have hae_bdd : ∀ᵐ ω ∂μ, ∀ i, u i ω ∈ Set.Icc (L i) (U i) := ae_all_iff.mpr hbdd
  by_cases hsum0 : ∑ i, cVec i = 0
  · have hc0 : ∀ i, cVec i = 0 := fun i ↦
      Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
    have hae_zero : ∀ᵐ ω ∂μ, ∀ i, v i * u i ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hc0 i ▸ hX_subG i).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_E : ∀ᵐ ω ∂μ, ω ∈ E := by
      filter_upwards [hae_bdd, hae_zero] with ω hω_bdd hω_zero
      have hshift := box_dual_shift_le hα hβ hω_bdd c (q := q)
      have hv0 : ∑ i, (q i - β i + α i) * u i ω = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hω_zero i
      have hσ_nonneg : 0 ≤ Ω * σ := mul_nonneg hΩ (norm_nonneg _)
      change c + ∑ i, q i * u i ω ≤ b
      linarith
    have hEc0 : μ.real Eᶜ = 0 := by
      have h0 : μ Eᶜ = 0 := ae_iff.mp hae_E
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hE1 : μ.real E = 1 := by
      have h := measureReal_add_measureReal_compl₀ (μ := μ) hE_null
      rw [probReal_univ, hEc0, add_zero] at h
      exact h
    rw [hE1]
    linarith [Real.exp_pos (-Ω ^ 2 / 2)]
  · have hsum_pos : 0 < ∑ i, (cVec i : ℝ) := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ (cVec i).coe_nonneg) ?_
      intro heq
      apply hsum0
      ext
      push_cast
      exact heq.symm
    have hσ_pos : 0 < σ ^ 2 := lt_of_lt_of_le hsum_pos hsum_le
    set Ebad : Set Ω₀ := {ω | Ω * σ ≤ ∑ i, v i * u i ω}
    have hae_sub : ∀ᵐ ω ∂μ, ω ∈ Eᶜ → ω ∈ Ebad := by
      filter_upwards [hae_bdd] with ω hω_bdd hωEc
      have hω_gt : b < c + ∑ i, q i * u i ω := lt_of_not_ge hωEc
      have hshift := box_dual_shift_le hα hβ hω_bdd c (q := q)
      have hbad : Ω * σ < ∑ i, v i * u i ω := by
        simp only [v, Pi.add_apply, Pi.sub_apply]
        linarith
      exact hbad.le
    have hcompl_le : μ.real Eᶜ ≤ μ.real Ebad := by
      have hle : μ Eᶜ ≤ μ Ebad := measure_mono_ae hae_sub
      exact ENNReal.toReal_mono (measure_ne_top μ Ebad) hle
    have hhoeff : μ.real Ebad ≤ Real.exp (-(Ω * σ) ^ 2 / (2 * ∑ i, (cVec i : ℝ))) := by
      have h := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        hindep_scaled (s := Finset.univ) (fun i _ ↦ hX_subG i)
        (mul_nonneg hΩ (norm_nonneg (WithLp.toLp 2 (CFC.sqrt S *ᵥ v))))
      simpa [Ebad, Finset.sum_coe_sort] using h
    have hexp_le : Real.exp (-(Ω * σ) ^ 2 / (2 * ∑ i, (cVec i : ℝ))) ≤ Real.exp (-Ω ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : Ω ^ 2 * σ ^ 2 / (2 * σ ^ 2) ≤ (Ω * σ) ^ 2 / (2 * ∑ i, (cVec i : ℝ)) := by
        rw [mul_pow]
        exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg Ω) (sq_nonneg σ))
          (mul_pos zero_lt_two hsum_pos) (mul_le_mul_of_nonneg_left hsum_le zero_le_two)
      have hsimp : Ω ^ 2 * σ ^ 2 / (2 * σ ^ 2) = Ω ^ 2 / 2 := by
        rw [mul_div_mul_right _ _ hσ_pos.ne']
      rw [hsimp] at hdiv
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact hdiv
    have hEc : μ.real Eᶜ = 1 - μ.real E := by
      rw [measureReal_compl₀ hE_null, probReal_univ]
    linarith

/-- Logarithmic risk-level form of `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee`
for `ε ∈ (0, 1]`, taking `Ω = √(2 * Real.log ε⁻¹)`. -/
theorem hoeffding_ellipsoidalBox_chance_guarantee_log
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι]
    {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {u : ι → Ω₀ → ℝ} (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ i, AEMeasurable (u i) μ)
    (hmean : ∀ i, μ[u i] = 0)
    {L U : ι → ℝ} (hLU : ∀ i, L i ≤ U i)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, u i ω ∈ Set.Icc (L i) (U i))
    {r : ι → ℝ} (hr : ∀ i, (U i - L i) / 2 ≤ r i)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdom : ∀ v : ι → ℝ, ∑ i, (r i * v i) ^ 2 ≤
      ‖WithLp.toLp 2 ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ v)‖ ^ 2)
    {q : ι → ℝ} {c b ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + U ⬝ᵥ β - L ⬝ᵥ α +
        √(2 * Real.log ε⁻¹) *
          ‖WithLp.toLp 2
            ((let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *ᵥ (q - β + α))‖ ≤ b) :
    1 - ε ≤ μ.real {ω | c + ∑ i, q i * u i ω ≤ b} := by
  have h := hoeffding_ellipsoidalBox_chance_guarantee hindep hmeas hmean hLU hbdd hr hS hdom
    (Real.sqrt_nonneg _) hcert
  have hlog_nn : 0 ≤ 2 * Real.log ε⁻¹ :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ hε.1).mpr hε.2))
  have hexp : Real.exp (-(√(2 * Real.log ε⁻¹)) ^ 2 / 2) = ε := by
    rw [Real.sq_sqrt hlog_nn]
    have hdiv : -(2 * Real.log ε⁻¹) / 2 = Real.log ε := by
      rw [Real.log_inv]
      ring
    rw [hdiv, Real.exp_log hε.1]
  rwa [hexp] at h

private lemma posSemidef_of_smul_one_le {ι : Type*} [DecidableEq ι]
    {a : ℝ} (ha : 0 ≤ a) {S : Matrix ι ι ℝ} (hS : a • (1 : Matrix ι ι ℝ) ≤ S) :
    S.PosSemidef := by
  have hsub : (S - a • (1 : Matrix ι ι ℝ)).PosSemidef := hS
  have hleft : (a • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul ha
  simpa using hsub.add hleft

private lemma sum_sq_smul_le_norm_sq_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (ha : 0 ≤ a) {S : Matrix ι ι ℝ} (hS : a • (1 : Matrix ι ι ℝ) ≤ S)
    (v : ι → ℝ) :
    ∑ i, (√a * v i) ^ 2 ≤ ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v)‖ ^ 2 := by
  have hpsd : S.PosSemidef := posSemidef_of_smul_one_le ha hS
  rw [norm_sq_toLp_cfc_sqrt_mulVec_eq_dotProduct hpsd v]
  have hsub : 0 ≤ v ⬝ᵥ ((S - a • (1 : Matrix ι ι ℝ)) *ᵥ v) := hS.dotProduct_mulVec_nonneg v
  have hlin : v ⬝ᵥ ((S - a • (1 : Matrix ι ι ℝ)) *ᵥ v) =
      v ⬝ᵥ (S *ᵥ v) - a * ∑ i, (v i) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, sq]
  have hsum : ∑ i, (√a * v i) ^ 2 = a * ∑ i, (v i) ^ 2 := by
    simp_rw [mul_pow, Real.sq_sqrt ha, ← Finset.mul_sum]
  linarith

/-- Specialization of `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee` for
independent zero-mean variables on `[-1, 1]` and `1 ≤ S` in the Loewner order. -/
theorem hoeffding_ellipsoidalBox_chance_guarantee_of_one_le
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι] [DecidableEq ι]
    {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {u : ι → Ω₀ → ℝ} (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ i, AEMeasurable (u i) μ)
    (hmean : ∀ i, μ[u i] = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, u i ω ∈ Set.Icc (-1 : ℝ) 1)
    {S : Matrix ι ι ℝ} (hS : (1 : Matrix ι ι ℝ) ≤ S)
    {q : ι → ℝ} {c b Ω : ℝ} (hΩ : 0 ≤ Ω)
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + ∑ i, β i + ∑ i, α i + Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ b) :
    1 - Real.exp (-Ω ^ 2 / 2) ≤ μ.real {ω | c + ∑ i, q i * u i ω ≤ b} := by
  have hS' : (1 : ℝ) • (1 : Matrix ι ι ℝ) ≤ S := by simpa using hS
  have hpsd : S.PosSemidef := posSemidef_of_smul_one_le zero_le_one hS'
  have hdom : ∀ v : ι → ℝ, ∑ i, (1 * v i) ^ 2 ≤ ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v)‖ ^ 2 :=
    fun v ↦ by simpa using sum_sq_smul_le_norm_sq_cfc_sqrt zero_le_one hS' v
  refine hoeffding_ellipsoidalBox_chance_guarantee hindep hmeas hmean
    (L := fun _ ↦ -1) (U := fun _ ↦ 1) (fun _ ↦ by norm_num) hbdd
    (r := fun _ ↦ 1) (fun _ ↦ by norm_num) hpsd hdom hΩ ?_
  rcases hcert with ⟨α, β, hα, hβ, hbound⟩
  refine ⟨α, β, hα, hβ, ?_⟩
  have hdotU : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ β = ∑ i, β i := by simp [dotProduct]
  have hdotL : (fun _ : ι ↦ (-1 : ℝ)) ⬝ᵥ α = -∑ i, α i := by simp [dotProduct]
  rw [hdotU, hdotL]
  linarith

/-- Specialization of `ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee` for
independent zero-mean variables in intervals `[L i, U i]` of width at most `1` and
`(1 / 4 : ℝ) • 1 ≤ S` in the Loewner order. -/
theorem hoeffding_ellipsoidalBox_chance_guarantee_of_quarter_one_le
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι] [DecidableEq ι]
    {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {u : ι → Ω₀ → ℝ} (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ i, AEMeasurable (u i) μ)
    (hmean : ∀ i, μ[u i] = 0)
    {L U : ι → ℝ} (hLU : ∀ i, L i ≤ U i)
    (hwidth : ∀ i, U i - L i ≤ 1)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, u i ω ∈ Set.Icc (L i) (U i))
    {S : Matrix ι ι ℝ} (hS : (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) ≤ S)
    {q : ι → ℝ} {c b Ω : ℝ} (hΩ : 0 ≤ Ω)
    (hcert : ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      c + U ⬝ᵥ β - L ⬝ᵥ α + Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ b) :
    1 - Real.exp (-Ω ^ 2 / 2) ≤ μ.real {ω | c + ∑ i, q i * u i ω ≤ b} := by
  have hpsd : S.PosSemidef := posSemidef_of_smul_one_le (by norm_num) hS
  have hdom : ∀ v : ι → ℝ,
      ∑ i, ((1 / 2 : ℝ) * v i) ^ 2 ≤ ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v)‖ ^ 2 := fun v ↦ by
    have h0 := sum_sq_smul_le_norm_sq_cfc_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4) hS v
    convert h0 using 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact hoeffding_ellipsoidalBox_chance_guarantee hindep hmeas hmean hLU hbdd
    (r := fun _ ↦ 1 / 2) (fun i ↦ by linarith [hwidth i]) hpsd hdom hΩ hcert

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness on `Fin 2`: for the singular covariance `S = !![1, 0; 0, 0]` (`S.det = 0`)
and `ε = 1 / 4`, `ChanceConstrained.gaussian_halfspace_chance_of_quantile_le` applies both to the
unit-variance direction `![1, 0]` and to the zero-variance direction `![0, 1]`. -/
theorem gaussian_singular_fin2_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let b := (ProbabilityTheory.gaussianReal 0 1).quantile (1 - 1 / 4)
    S.PosSemidef ∧ S.det = 0 ∧
      3 / 4 ≤ (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).real
        {u | ⟪WithLp.toLp 2 ![1, 0], u⟫_ℝ ≤ b} ∧
      3 / 4 ≤ (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).real
        {u | ⟪WithLp.toLp 2 ![0, 1], u⟫_ℝ ≤ 0} := by
  intro S b
  have hdiag : S = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS : S.PosSemidef := by
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdet : S.det = 0 := by simp [S]
  have hsqrt : CFC.sqrt S = S := by
    have hsq : S * S = S := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
    exact CFC.sqrt_eq_iff S S hS.nonneg hS.nonneg |>.mpr hsq
  have hq1_norm : ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ ![1, 0])‖ = 1 := by
    have hmv : CFC.sqrt S *ᵥ ![1, 0] = ![1, 0] := by
      rw [hsqrt]
      ext i
      fin_cases i <;> simp [S, Matrix.mulVec, dotProduct]
    rw [hmv, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    norm_num
  have hq2_norm : ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ ![0, 1])‖ = 0 := by
    have hmv : CFC.sqrt S *ᵥ ![0, 1] = 0 := by
      rw [hsqrt]
      ext i
      fin_cases i <;> simp [S, Matrix.mulVec, dotProduct]
    simp [hmv]
  have hw1 := gaussian_halfspace_chance_of_quantile_le hS (q := ![1, 0]) (c := 0) (b := b)
    (ε := 1 / 4) (by norm_num) (by norm_num) (by simp [hq1_norm, b])
  have hw2 := gaussian_halfspace_chance_of_quantile_le hS (q := ![0, 1]) (c := 0) (b := 0)
    (ε := 1 / 4) (by norm_num) (by norm_num) (by simp [hq2_norm])
  have h34 : (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
  rw [h34]
  refine ⟨hS, hdet, ?_, ?_⟩
  · simpa using hw1
  · simpa using hw2

/-- Sharpness witness for the variance-domination condition: for the zero-mean skewed distribution
`P(u = 1) = 1 / 20`, `P(u = -1 / 19) = 19 / 20`, the exact covariance `S = !![1 / 19]` satisfies
`S ≺ (1 / 4) • 1`, and taking `Ω = 4`, `b = 19 / 20` satisfies `Ω * ‖S^{1/2} q‖₂ ≤ b` while
the actual satisfaction probability `19 / 20` is strictly below `1 - exp(-Ω^2 / 2)`. -/
theorem hoeffding_covariance_condition_sharp_witness :
    let μ : Measure ℝ :=
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-(1 / 19 : ℝ)) ⟨1 / 20, by norm_num⟩
    let u : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let S : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 19]
    let q : Fin 1 → ℝ := ![1]
    IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun u μ ∧
      (∀ i, μ[u i] = 0) ∧
      (∀ i, ∀ᵐ x ∂μ, u i x ∈ Set.Icc (-(1 / 19 : ℝ)) 1) ∧
      S.PosSemidef ∧
      cov[u 0, u 0; μ] = S 0 0 ∧
      S 0 0 < 1 / 4 ∧
      (4 : ℝ) * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤ (19 / 20 : ℝ) ∧
      μ.real {x | ∑ i, q i * u i x ≤ (19 / 20 : ℝ)} < 1 - Real.exp (-(4 : ℝ) ^ 2 / 2) := by
  intro μ u S q
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hindep : ProbabilityTheory.iIndepFun u μ := ProbabilityTheory.iIndepFun.of_subsingleton
  have hmean : ∀ i, μ[u i] = 0 := fun _ ↦ by
    dsimp only [u, μ]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have hbdd : ∀ i, ∀ᵐ x ∂μ, u i x ∈ Set.Icc (-(1 / 19 : ℝ)) 1 := fun _ ↦ by
    rw [ae_iff]
    refine ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _ ?_ ?_ ?_
    · exact measurableSet_Icc.compl
    · simp; norm_num
    · simp; norm_num
  have hS : S.PosSemidef := by
    have hdiag : S = Matrix.diagonal ![1 / 19] := by
      ext i j; fin_cases i; fin_cases j; simp [S]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
  have hmemLp : MemLp (u 0) 2 μ := by
    refine MemLp.of_bound (measurable_id.aestronglyMeasurable) 1 ?_
    filter_upwards [hbdd 0] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hcov : cov[u 0, u 0; μ] = S 0 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hmemLp hmemLp, hmean 0, mul_zero, sub_zero]
    have hsq : μ[u 0 * u 0] =
        (1 / 20 : ℝ) • ((1 : ℝ) * 1) + (1 - 1 / 20 : ℝ) • (-(1 / 19 : ℝ) * -(1 / 19 : ℝ)) :=
      ProbabilityTheory.integral_bernoulliMeasure (1 : ℝ) (-(1 / 19 : ℝ))
        ⟨1 / 20, by norm_num⟩ (u 0 * u 0)
    rw [hsq]
    simp [S]
    norm_num
  have hnorm_sq : ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ^ 2 = 1 / 19 := by
    rw [norm_sq_toLp_cfc_sqrt_mulVec_eq_dotProduct hS q]
    simp [S, q, dotProduct, Matrix.mulVec]
  have hnorm_le : (4 : ℝ) * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤ (19 / 20 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (by norm_num)
      (by norm_num : 2 ≠ 0), mul_pow, hnorm_sq]
    norm_num
  have hreal_prob : μ.real {x | ∑ i, q i * u i x ≤ (19 / 20 : ℝ)} = 19 / 20 := by
    have hset : {x : ℝ | ∑ i, q i * u i x ≤ (19 / 20 : ℝ)} = Set.Iic (19 / 20 : ℝ) := by
      ext x; simp [q, u]
    rw [hset, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
      ⟨1 / 20, by norm_num⟩ measurableSet_Iic (by simp; norm_num) (by simp; norm_num)]
    norm_num
  have hexp_lt : Real.exp (-(4 : ℝ) ^ 2 / 2) < 1 / 20 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he8 : (256 : ℝ) < Real.exp 8 := by
      have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have hmul : (Real.exp 1) ^ 8 = Real.exp 8 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
    have heneg8 : Real.exp (-8 : ℝ) < 1 / 20 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 8) (by norm_num)]
      linarith
    have harg : -(4 : ℝ) ^ 2 / 2 = -8 := by norm_num
    rwa [harg]
  refine ⟨hprob, hindep, hmean, hbdd, hS, hcov, by simp [S]; norm_num, hnorm_le, ?_⟩
  linarith

end ChanceConstrained

end
