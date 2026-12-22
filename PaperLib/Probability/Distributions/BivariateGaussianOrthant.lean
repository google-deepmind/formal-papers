module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Sheppard's Bivariate Gaussian Orthant Formula and Orthogonal Conditioning

Sign-product expectations, quadrant probabilities, and orthogonal conditioning independence for
centered multivariate Gaussian distributions `ProbabilityTheory.multivariateGaussian 0 S`.

In particular, for a positive definite `2 × 2` covariance matrix `K : Matrix (Fin 2) (Fin 2) ℝ`
with correlation `ρ = K 0 1 / (Real.sqrt (K 0 0) * Real.sqrt (K 1 1))`, this module proves
**Sheppard's bivariate normal orthant formula**:
`(multivariateGaussian 0 K).real {w | w 0 ≤ 0 ∧ w 1 ≤ 0} = 1 / 4 + Real.arcsin ρ / (2 * Real.pi)`,
together with the orthogonal Gaussian decomposition showing that `w ↦ w 0 - (K 0 1 / K 1 1) * w 1`
is independent of `w ↦ w 1` under `multivariateGaussian 0 K`.

## Main declarations

* `ProbabilityTheory.integral_sign_inner_mul_sign_inner_multivariateGaussian`: sign-product
  expectation `(2 / π) * arcsin (⟪u, S v⟫ / (√⟪u, S u⟫ * √⟪v, S v⟫))` under
  `multivariateGaussian 0 S`.
* `ProbabilityTheory.measureReal_multivariateGaussian_inner_nonpos_and_inner_nonpos`: general
  bivariate linear-functional orthant probability `1 / 4 + arcsin ρ / (2 * π)` under
  `multivariateGaussian 0 S`.
* `ProbabilityTheory.measureReal_multivariateGaussian_finTwo_nonpos`: Sheppard's orthant formula
  for `multivariateGaussian 0 K` on `EuclideanSpace ℝ (Fin 2)`.
* `ProbabilityTheory.indepFun_orthogonal_component_multivariateGaussian_finTwo`: independence of
  `w 0 - (K 0 1 / K 1 1) * w 1` and `w 1` under `multivariateGaussian 0 K`.
* `ProbabilityTheory.measureReal_multivariateGaussian_finTwo_nonpos_zero`,
  `ProbabilityTheory.measureReal_multivariateGaussian_finTwo_nonpos_half`,
  `ProbabilityTheory.measureReal_multivariateGaussian_finTwo_nonpos_neg_half`: non-vacuity and
  correlation-sensitivity witnesses at `ρ = 0`, `ρ = 1 / 2`, and `ρ = -1 / 2`.

## References

* Silvio C. Patricio, *Boundary inference for the Makeham term in mortality models*,
  arXiv:2610.03685 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real TauCeti.Probability
open scoped MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

section MultivariateSignAndOrthant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_sign_inner_multivariateGaussian (S : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ Real.sign ⟪u, x⟫) (multivariateGaussian 0 S) := by
  refine Integrable.of_bound
    (TauCeti.measurable_real_sign.comp
      (continuous_const.inner continuous_id).measurable).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rcases Real.sign_apply_eq ⟪u, x⟫ with h | h | h <;> simp [h]

private lemma integrable_sign_inner_mul_sign_inner_multivariateGaussian (S : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫) (multivariateGaussian 0 S) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ ι ↦ Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫) :=
    (TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable).mul
      (TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |Real.sign ⟪u, x⟫| ≤ 1 := by
    rcases Real.sign_apply_eq ⟪u, x⟫ with h | h | h <;> simp [h]
  have h2 : |Real.sign ⟪v, x⟫| ≤ 1 := by
    rcases Real.sign_apply_eq ⟪v, x⟫ with h | h | h <;> simp [h]
  nlinarith [abs_nonneg (Real.sign ⟪u, x⟫), abs_nonneg (Real.sign ⟪v, x⟫)]

private lemma inner_cfcSqrt_left (S : Matrix ι ι ℝ) (u g : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) g⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u, g⟫ := by
  have ht : (CFC.sqrt S).transpose = CFC.sqrt S := by
    have hnn : (CFC.sqrt S).IsSymm := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg S).isHermitian
    exact hnn.eq
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : CFC.sqrt S j i = CFC.sqrt S i j := congrFun (congrFun ht i) j
  rw [hij]; ring

private lemma cfcSqrt_toEuclideanCLM_inner_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) v⟫ =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  rw [← inner_cfcSqrt_left]
  congr 1
  ext i
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hsq]

private lemma cfcSqrt_toEuclideanCLM_ne_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {u : EuclideanSpace ℝ ι} (hu : 0 < ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u ≠ 0 := by
  intro h0
  have hinner := cfcSqrt_toEuclideanCLM_inner_eq hS u u
  rw [h0, inner_zero_left] at hinner
  linarith

private lemma cfcSqrt_toEuclideanCLM_norm_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u‖ =
      Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ := by
  have hinner := cfcSqrt_toEuclideanCLM_inner_eq hS u u
  rw [real_inner_self_eq_norm_sq] at hinner
  rw [← hinner, Real.sqrt_sq (norm_nonneg _)]

private lemma ae_inner_ne_zero_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {u : EuclideanSpace ℝ ι} (hu : 0 < ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫) :
    ∀ᵐ x ∂multivariateGaussian 0 S, ⟪u, x⟫ ≠ 0 := by
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | ⟪u, x⟫ ≠ 0} :=
    ((isClosed_singleton (x := (0 : ℝ))).preimage
      (continuous_const.inner continuous_id)).measurableSet.compl
  rw [ae_map_iff (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.aemeasurable
    hmeas]
  have hAu := cfcSqrt_toEuclideanCLM_ne_zero hS hu
  filter_upwards [ae_inner_ne_zero_stdGaussian (E := EuclideanSpace ℝ ι) hAu] with g hg
  rwa [inner_cfcSqrt_left]

private lemma integral_sign_inner_multivariateGaussian (S : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    ∫ x, Real.sign ⟪u, x⟫ ∂multivariateGaussian 0 S = 0 := by
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ Real.sign ⟪u, x⟫) :=
    TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable
  rw [integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.aemeasurable
    hmeas.aestronglyMeasurable]
  simp_rw [inner_cfcSqrt_left]
  exact integral_sign_inner_stdGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u)

/-- **Multivariate Gaussian sign-product expectation**: for a centered multivariate Gaussian
`multivariateGaussian 0 S` (`S.PosSemidef`) and linear functionals `⟪u, ·⟫`, `⟪v, ·⟫` with
strictly positive variances `⟪u, S u⟫ > 0` and `⟪v, S v⟫ > 0`,
`∫ x, Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫ ∂multivariateGaussian 0 S =`
`(2 / Real.pi) * Real.arcsin (⟪u, S v⟫ / (Real.sqrt ⟪u, S u⟫ * Real.sqrt ⟪v, S v⟫))`. -/
theorem integral_sign_inner_mul_sign_inner_multivariateGaussian {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {u v : EuclideanSpace ℝ ι}
    (hu : 0 < ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫)
    (hv : 0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫) :
    ∫ x, Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫ ∂multivariateGaussian 0 S =
      (2 / Real.pi) * Real.arcsin
        (⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ /
          (Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ *
            Real.sqrt ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫)) := by
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫) :=
    (TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable).mul
      (TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable)
  rw [integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.aemeasurable
    hmeas.aestronglyMeasurable]
  simp_rw [inner_cfcSqrt_left]
  rw [integral_sign_inner_mul_sign_inner_stdGaussian
    (cfcSqrt_toEuclideanCLM_ne_zero hS hu) (cfcSqrt_toEuclideanCLM_ne_zero hS hv),
    cfcSqrt_toEuclideanCLM_inner_eq hS u v,
    cfcSqrt_toEuclideanCLM_norm_eq hS u, cfcSqrt_toEuclideanCLM_norm_eq hS v]

/-- **General bivariate Gaussian orthant probability**: for `multivariateGaussian 0 S`
(`S.PosSemidef`) and linear functionals `⟪u, ·⟫`, `⟪v, ·⟫` with strictly positive variances,
`(multivariateGaussian 0 S).real {x | ⟪u, x⟫ ≤ 0 ∧ ⟪v, x⟫ ≤ 0} =`
`1 / 4 + Real.arcsin (⟪u, S v⟫ / (Real.sqrt ⟪u, S u⟫ * Real.sqrt ⟪v, S v⟫)) / (2 * Real.pi)`. -/
theorem measureReal_multivariateGaussian_inner_nonpos_and_inner_nonpos {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {u v : EuclideanSpace ℝ ι}
    (hu : 0 < ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫)
    (hv : 0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫) :
    (multivariateGaussian 0 S).real {x | ⟪u, x⟫ ≤ 0 ∧ ⟪v, x⟫ ≤ 0} =
      1 / 4 + Real.arcsin
        (⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ /
          (Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ *
            Real.sqrt ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫)) /
        (2 * Real.pi) := by
  let μ := multivariateGaussian 0 S
  let E_set : Set (EuclideanSpace ℝ ι) := {x | ⟪u, x⟫ ≤ 0 ∧ ⟪v, x⟫ ≤ 0}
  have hE_meas : MeasurableSet E_set := by
    have h1 : MeasurableSet {x : EuclideanSpace ℝ ι | ⟪u, x⟫ ≤ 0} :=
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
    have h2 : MeasurableSet {x : EuclideanSpace ℝ ι | ⟪v, x⟫ ≤ 0} :=
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
    exact h1.inter h2
  have hae : ∀ᵐ x ∂μ,
      4 * E_set.indicator (fun _ ↦ (1 : ℝ)) x =
        1 - Real.sign ⟪u, x⟫ - Real.sign ⟪v, x⟫ +
          Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫ := by
    filter_upwards [ae_inner_ne_zero_multivariateGaussian hS hu,
      ae_inner_ne_zero_multivariateGaussian hS hv] with x hxu hxv
    by_cases h1 : ⟪u, x⟫ ≤ 0 <;> by_cases h2 : ⟪v, x⟫ ≤ 0
    · have hs1 : Real.sign ⟪u, x⟫ = -1 := Real.sign_of_neg (lt_of_le_of_ne h1 hxu)
      have hs2 : Real.sign ⟪v, x⟫ = -1 := Real.sign_of_neg (lt_of_le_of_ne h2 hxv)
      have hxE : x ∈ E_set := ⟨h1, h2⟩
      simp [hxE, hs1, hs2]; norm_num
    · have hs1 : Real.sign ⟪u, x⟫ = -1 := Real.sign_of_neg (lt_of_le_of_ne h1 hxu)
      have hs2 : Real.sign ⟪v, x⟫ = 1 := Real.sign_of_pos (not_le.mp h2)
      have hxE : x ∉ E_set := fun h ↦ h2 h.2
      simp [hxE, hs1, hs2]
    · have hs1 : Real.sign ⟪u, x⟫ = 1 := Real.sign_of_pos (not_le.mp h1)
      have hs2 : Real.sign ⟪v, x⟫ = -1 := Real.sign_of_neg (lt_of_le_of_ne h2 hxv)
      have hxE : x ∉ E_set := fun h ↦ h1 h.1
      simp [hxE, hs1, hs2]
    · have hs1 : Real.sign ⟪u, x⟫ = 1 := Real.sign_of_pos (not_le.mp h1)
      have hs2 : Real.sign ⟪v, x⟫ = 1 := Real.sign_of_pos (not_le.mp h2)
      have hxE : x ∉ E_set := fun h ↦ h1 h.1
      simp [hxE, hs1, hs2]
  have hint_ind : ∫ x, E_set.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real E_set := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hint_rhs :
      ∫ x, (1 - Real.sign ⟪u, x⟫ - Real.sign ⟪v, x⟫ +
          Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫) ∂μ =
        1 + (2 / Real.pi) * Real.arcsin
          (⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ /
            (Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ *
              Real.sqrt ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫)) := by
    let f1 : EuclideanSpace ℝ ι → ℝ := fun _ ↦ 1
    let f2 : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.sign ⟪u, x⟫
    let f3 : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.sign ⟪v, x⟫
    let f4 : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫
    have h1 : Integrable f1 μ := integrable_const 1
    have h2 : Integrable f2 μ := integrable_sign_inner_multivariateGaussian S u
    have h3 : Integrable f3 μ := integrable_sign_inner_multivariateGaussian S v
    have h4 : Integrable f4 μ := integrable_sign_inner_mul_sign_inner_multivariateGaussian S u v
    have heq : (fun x ↦ 1 - Real.sign ⟪u, x⟫ - Real.sign ⟪v, x⟫ +
          Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫) = (f1 - f2 - f3) + f4 := rfl
    rw [heq, integral_add' ((h1.sub h2).sub h3) h4,
      integral_sub' (h1.sub h2) h3, integral_sub' h1 h2]
    dsimp only [f1, f2, f3, f4]
    rw [integral_const, probReal_univ, one_smul,
      integral_sign_inner_multivariateGaussian S u,
      integral_sign_inner_multivariateGaussian S v,
      integral_sign_inner_mul_sign_inner_multivariateGaussian hS hu hv]
    ring
  have h4 : 4 * μ.real E_set =
      1 + (2 / Real.pi) * Real.arcsin
        (⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ /
          (Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ *
            Real.sqrt ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫)) := by
    calc 4 * μ.real E_set = 4 * ∫ x, E_set.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by rw [hint_ind]
      _ = ∫ x, 4 * E_set.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := (integral_const_mul 4 _).symm
      _ = ∫ x, (1 - Real.sign ⟪u, x⟫ - Real.sign ⟪v, x⟫ +
            Real.sign ⟪u, x⟫ * Real.sign ⟪v, x⟫) ∂μ := integral_congr_ae hae
      _ = _ := hint_rhs
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiv : ((2 / Real.pi) * Real.arcsin
      (⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ /
        (Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ *
          Real.sqrt ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫))) / 4 =
      Real.arcsin
        (⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ /
          (Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫ *
            Real.sqrt ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫)) /
        (2 * Real.pi) := by
    field_simp; ring
  linarith

end MultivariateSignAndOrthant

section BivariateFinTwo

/-- **Sheppard's bivariate normal orthant probability formula**: for a positive definite
`2 × 2` covariance matrix `K : Matrix (Fin 2) (Fin 2) ℝ` with correlation
`ρ = K 0 1 / (Real.sqrt (K 0 0) * Real.sqrt (K 1 1))`,
`(multivariateGaussian 0 K).real {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0 ∧ w 1 ≤ 0} =`
`1 / 4 + Real.arcsin ρ / (2 * Real.pi)`. -/
theorem measureReal_multivariateGaussian_finTwo_nonpos {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.PosDef) :
    (multivariateGaussian 0 K).real {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0 ∧ w 1 ≤ 0} =
      1 / 4 + Real.arcsin (K 0 1 / (Real.sqrt (K 0 0) * Real.sqrt (K 1 1))) / (2 * Real.pi) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have he0_inner (w : EuclideanSpace ℝ (Fin 2)) : ⟪e0, w⟫ = w 0 := by
    simp [e0, EuclideanSpace.inner_single_left]
  have he1_inner (w : EuclideanSpace ℝ (Fin 2)) : ⟪e1, w⟫ = w 1 := by
    simp [e1, EuclideanSpace.inner_single_left]
  have hK00 : ⟪e0, Matrix.toEuclideanCLM (𝕜 := ℝ) K e0⟫ = K 0 0 := by
    rw [he0_inner]
    simp [e0, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hK11 : ⟪e1, Matrix.toEuclideanCLM (𝕜 := ℝ) K e1⟫ = K 1 1 := by
    rw [he1_inner]
    simp [e1, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hK01 : ⟪e0, Matrix.toEuclideanCLM (𝕜 := ℝ) K e1⟫ = K 0 1 := by
    rw [he0_inner]
    simp [e1, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hpos0 : 0 < K 0 0 := hK.diag_pos
  have hpos1 : 0 < K 1 1 := hK.diag_pos
  have hset : {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0 ∧ w 1 ≤ 0} =
      {w : EuclideanSpace ℝ (Fin 2) | ⟪e0, w⟫ ≤ 0 ∧ ⟪e1, w⟫ ≤ 0} := by
    ext w; simp [he0_inner, he1_inner]
  rw [hset, measureReal_multivariateGaussian_inner_nonpos_and_inner_nonpos hK.posSemidef
    (hK00.symm ▸ hpos0) (hK11.symm ▸ hpos1), hK00, hK11, hK01]

/-- **Orthogonal conditioning independence for bivariate Gaussians**: under
`multivariateGaussian 0 K` (`K.PosDef`), the residual `w ↦ w 0 - (K 0 1 / K 1 1) * w 1` and the
second coordinate `w ↦ w 1` are independent under `multivariateGaussian 0 K`. -/
theorem indepFun_orthogonal_component_multivariateGaussian_finTwo {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.PosDef) :
    IndepFun (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 - (K 0 1 / K 1 1) * w 1)
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (multivariateGaussian 0 K) := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
      (K 0 1 / K 1 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hid_law : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 K) :=
    IsGaussian.hasGaussianLaw_id
  have hG : HasGaussianLaw (fun w : EuclideanSpace ℝ (Fin 2) ↦ (L0 w, L1 w))
      (multivariateGaussian 0 K) :=
    hid_law.map (L0.prod L1)
  have hcov : cov[L0, L1; multivariateGaussian 0 K] = 0 := by
    have h0_mem : MemLp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 2 (multivariateGaussian 0 K) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hid_law.memLp_two
    have h1_mem : MemLp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 2 (multivariateGaussian 0 K) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hid_law.memLp_two
    have hL0_eq : (L0 : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
          (K 0 1 / K 1 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
    rw [hL0_eq, covariance_sub_left h0_mem (h1_mem.const_smul _) h1_mem,
      covariance_smul_left]
    have hcov_entry (i j : Fin 2) :
        cov[EuclideanSpace.proj (𝕜 := ℝ) i, EuclideanSpace.proj (𝕜 := ℝ) j;
          multivariateGaussian 0 K] = K i j := by
      have hcm := congrFun (congrFun (covMatrix_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) hK.posSemidef) i) j
      simpa [TauCeti.covMatrix_apply] using hcm
    rw [hcov_entry 0 1, hcov_entry 1 1]
    have hK11 : K 1 1 ≠ 0 := (hK.diag_pos (i := 1)).ne'
    field_simp; ring
  exact hG.indepFun_of_covariance_eq_zero hcov

end BivariateFinTwo

section Witnesses

private lemma posDef_finTwo_unit_diag {ρ : ℝ} (hρ : |ρ| < 1) :
    (Matrix.of ![![(1 : ℝ), ρ], ![ρ, 1]]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0; exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  have hρ_bounds := abs_lt.mp hρ
  have hquad : x 0 ^ 2 + 2 * ρ * (x 0 * x 1) + x 1 ^ 2 > 0 := by
    rcases ne_or_eq (x 1) 0 with h1 | h1
    · have hdisc : 0 < 1 - ρ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x 0 + ρ * x 1), sq_pos_of_ne_zero h1]
    · rcases hne with h0 | h1'
      · simp [h1, sq_pos_of_ne_zero h0]
      · exact absurd h1 h1'
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using by linarith

private lemma arcsin_half_eq : Real.arcsin (1 / 2) = Real.pi / 6 := by
  refine Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six ⟨?_, ?_⟩
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

/-- Witness at `ρ = 0`: uncorrelated standard bivariate Gaussians assign orthant probability
`1 / 4`. -/
theorem measureReal_multivariateGaussian_finTwo_nonpos_zero :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    K.PosDef ∧
      (multivariateGaussian 0 K).real {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0 ∧ w 1 ≤ 0} =
        1 / 4 := by
  intro K
  have hK : K.PosDef := posDef_finTwo_unit_diag (by norm_num)
  refine ⟨hK, ?_⟩
  rw [measureReal_multivariateGaussian_finTwo_nonpos hK]
  simp [K]

/-- Witness at `ρ = 1 / 2`: positively correlated bivariate Gaussians assign orthant probability
`1 / 3`. -/
theorem measureReal_multivariateGaussian_finTwo_nonpos_half :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
    K.PosDef ∧
      (multivariateGaussian 0 K).real {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0 ∧ w 1 ≤ 0} =
        1 / 3 := by
  intro K
  have hK : K.PosDef := posDef_finTwo_unit_diag (by norm_num)
  refine ⟨hK, ?_⟩
  rw [measureReal_multivariateGaussian_finTwo_nonpos hK]
  have hK00 : K 0 0 = 1 := rfl
  have hK11 : K 1 1 = 1 := rfl
  have hK01 : K 0 1 = 1 / 2 := rfl
  rw [hK00, hK11, hK01, Real.sqrt_one, mul_one, div_one, arcsin_half_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; norm_num

/-- Witness at `ρ = -1 / 2`: negatively correlated bivariate Gaussians assign orthant probability
`1 / 6`. -/
theorem measureReal_multivariateGaussian_finTwo_nonpos_neg_half :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(1 / 2)], ![-(1 / 2), 1]]
    K.PosDef ∧
      (multivariateGaussian 0 K).real {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0 ∧ w 1 ≤ 0} =
        1 / 6 := by
  intro K
  have hK : K.PosDef := posDef_finTwo_unit_diag (by norm_num)
  refine ⟨hK, ?_⟩
  rw [measureReal_multivariateGaussian_finTwo_nonpos hK]
  have hK00 : K 0 0 = 1 := rfl
  have hK11 : K 1 1 = 1 := rfl
  have hK01 : K 0 1 = -(1 / 2) := rfl
  rw [hK00, hK11, hK01, Real.sqrt_one, mul_one, div_one, Real.arcsin_neg, arcsin_half_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; norm_num

end Witnesses

end ProbabilityTheory

end
