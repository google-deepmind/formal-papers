module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Gaussian Sign Correlations and Grothendieck's Identity

Sign expectations, sign-product correlations, and Grothendieck's identity for the standard
Gaussian measure `ProbabilityTheory.stdGaussian E` on any finite-dimensional real inner product
space `E`.

For any nonzero vectors `x, x' : E`, the linear functional `g ↦ ⟪x, g⟫_ℝ` vanishes only on a
`stdGaussian E`-null set, `g ↦ Real.sign ⟪x, g⟫_ℝ` has zero expectation, and the expected sign
product satisfies
`∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E =`
`(2 / π) * arcsin (⟪x, x'⟫_ℝ / (‖x‖ * ‖x'‖))`.
Specializing to unit vectors (`‖x‖ = 1`, `‖x'‖ = 1`) and inverting `arcsin` yields
**Grothendieck's identity**
`⟪x, x'⟫_ℝ = sin ((π / 2) * ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E)`.

## Main declarations

* `ProbabilityTheory.ae_inner_ne_zero_stdGaussian`: for `x ≠ 0`, `⟪x, g⟫_ℝ ≠ 0` almost surely
  under `stdGaussian E`.
* `ProbabilityTheory.integrable_sign_inner_stdGaussian`,
  `ProbabilityTheory.integrable_sign_inner_mul_sign_inner_stdGaussian`: Bochner integrability of
  Gaussian sign observables and their pairwise products.
* `ProbabilityTheory.integral_sign_inner_stdGaussian`: oddness vanishing
  `∫ g, Real.sign ⟪x, g⟫_ℝ ∂stdGaussian E = 0`.
* `ProbabilityTheory.integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one`,
  `ProbabilityTheory.integral_sign_inner_mul_sign_inner_stdGaussian`: closed-form arcsine
  correlation formulas for unit and general nonzero vectors.
* `ProbabilityTheory.inner_eq_sin_pi_div_two_mul_integral_sign_stdGaussian`: Grothendieck's
  identity for unit vectors.
* `ProbabilityTheory.integral_sign_inner_mul_sign_inner_stdGaussian_fin_two_collinear`,
  `ProbabilityTheory.integral_sign_inner_mul_sign_inner_stdGaussian_fin_two_orth`,
  `ProbabilityTheory.inner_ne_sin_pi_div_two_mul_integral_sign_stdGaussian_fin_two_nonunit`:
  positive and negative separation witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* March Boedihardjo, Thomas Strohmer, Roman Vershynin, *Covariance loss, Szemeredi regularity,
  and differential privacy*, arXiv:2301.02705 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace ProbabilityTheory

section GaussianSign

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma sign_mul_of_pos {c r : ℝ} (hc : 0 < c) : Real.sign (c * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hr), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hr), Real.sign_of_pos hr]

private lemma intervalIntegral_const_of_Ioo {a b c : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ∀ θ ∈ Set.Ioo a b, f θ = c) :
    ∫ θ in a..b, f θ = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const, Real.volume_real_Ioo_of_le hab,
    smul_eq_mul]

/-- A nonzero linear functional `g ↦ ⟪x, g⟫_ℝ` vanishes only on a `stdGaussian E`-null set. -/
theorem ae_inner_ne_zero_stdGaussian {x : E} (hx : x ≠ 0) :
    ∀ᵐ g ∂(stdGaussian E), ⟪x, g⟫_ℝ ≠ 0 := by
  have hmap : (stdGaussian E).map (innerSL ℝ x) = gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ x), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hvar : (‖x‖ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsing : ((stdGaussian E).map (innerSL ℝ x)) ({0} : Set ℝ) = 0 := by
    rw [hmap]
    exact gaussianReal_absolutelyContinuous 0 hvar Real.volume_singleton
  rw [Measure.map_apply (innerSL ℝ x).continuous.measurable (measurableSet_singleton 0)] at hsing
  have hpre : (innerSL ℝ x) ⁻¹' {0} = {g : E | ¬⟪x, g⟫_ℝ ≠ 0} := by
    ext g
    simp
  rw [hpre] at hsing
  exact ae_iff.mpr hsing

/-- For every `x : E`, `g ↦ Real.sign ⟪x, g⟫_ℝ` is Bochner integrable under `stdGaussian E`. -/
theorem integrable_sign_inner_stdGaussian (x : E) :
    Integrable (fun g ↦ Real.sign ⟪x, g⟫_ℝ) (stdGaussian E) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun g ↦ ?_)
  · exact (TauCeti.measurable_real_sign.comp
      (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using abs_sign_le_one ⟪x, g⟫_ℝ

/-- For all `x, x' : E`, `g ↦ Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ` is Bochner integrable under
`stdGaussian E`. -/
theorem integrable_sign_inner_mul_sign_inner_stdGaussian (x x' : E) :
    Integrable (fun g ↦ Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ) (stdGaussian E) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun g ↦ ?_)
  · have hm : ∀ v : E, Measurable (fun g ↦ Real.sign ⟪v, g⟫_ℝ) := fun v ↦
      TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable
    exact ((hm x).mul (hm x')).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_sign_le_one ⟪x, g⟫_ℝ, abs_sign_le_one ⟪x', g⟫_ℝ,
      abs_nonneg (Real.sign ⟪x, g⟫_ℝ), abs_nonneg (Real.sign ⟪x', g⟫_ℝ)]

/-- Every Gaussian sign observable `g ↦ Real.sign ⟪x, g⟫_ℝ` has expectation `0`. -/
theorem integral_sign_inner_stdGaussian (x : E) :
    ∫ g, Real.sign ⟪x, g⟫_ℝ ∂stdGaussian E = 0 := by
  have hodd : Function.Odd (fun g : E ↦ Real.sign ⟪x, g⟫_ℝ) := fun g ↦ by
    simp [inner_neg_right, Real.sign_neg]
  simpa only [id_eq, integral_id_stdGaussian, sub_zero] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) hodd

private lemma map_orthonormal_pair_stdGaussian {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    (stdGaussian E).map (fun g ↦ WithLp.toLp 2 ![⟪e₁, g⟫_ℝ, ⟪e₂, g⟫_ℝ]) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then innerSL ℝ e₁ else innerSL ℝ e₂)
  have hL : (fun g ↦ WithLp.toLp 2 ![⟪e₁, g⟫_ℝ, ⟪e₂, g⟫_ℝ]) = L := by
    funext g
    ext i
    fin_cases i <;> simp [L, innerSL_apply_apply]
  rw [hL]
  apply Measure.ext_of_charFun
  funext t
  have hinner : ∀ g : E, ⟪L g, t⟫_ℝ = ⟪g, t 0 • e₁ + t 1 • e₂⟫_ℝ := fun g ↦ by
    rw [real_inner_comm, real_inner_comm _ g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp only [Pi.star_apply, star_trivial, inner_add_left, real_inner_smul_left]
    have h0 : (L g) 0 = ⟪e₁, g⟫_ℝ := by rw [← congrFun hL g]; rfl
    have h1 : (L g) 1 = ⟪e₂, g⟫_ℝ := by rw [← congrFun hL g]; rfl
    rw [h0, h1]
    ring
  calc
    charFun ((stdGaussian E).map L) t = charFun (stdGaussian E) (t 0 • e₁ + t 1 • e₂) := by
      rw [charFun_apply, charFun_apply,
        integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
      simp_rw [hinner]
    _ = charFun (stdGaussian (EuclideanSpace ℝ (Fin 2))) t := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      have hnorm : ‖t 0 • e₁ + t 1 • e₂‖ = ‖t‖ := by
        have hnorm_sq : ‖t 0 • e₁ + t 1 • e₂‖ ^ 2 = ‖t‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
            real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero,
            mul_zero, add_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [norm_nonneg (t 0 • e₁ + t 1 • e₂), norm_nonneg t, hnorm_sq]
      rw [hnorm]

private lemma integral_sign_fin_two_stdGaussian (α : ℝ) (hα₁ : -(Real.pi / 2) < α)
    (hα₂ : α < Real.pi / 2) :
    ∫ z : EuclideanSpace ℝ (Fin 2),
        Real.sign (z 0) * Real.sign (Real.sin α * z 0 + Real.cos α * z 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) =
      (2 / Real.pi) * α := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  have hnz : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin 2)), z ≠ 0 := by
    have hsingle : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    filter_upwards [ae_inner_ne_zero_stdGaussian hsingle] with z hz
    intro h0
    subst h0
    simp at hz
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    Real.sign (z 0) * Real.sign (Real.sin α * z 0 + Real.cos α * z 1)
  have hΦ_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.sign (z 0) * Real.sign (Real.sin α * z 0 + Real.cos α * z 1)) =ᵐ[
        stdGaussian (EuclideanSpace ℝ (Fin 2))]
      fun z ↦ Φ (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hnz] with z hz
    have hnpos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
    have hdir : (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) = ‖z‖⁻¹ • z := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e₀ hz]; rfl
    dsimp only [Φ]
    rw [hdir, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hlin : Real.sin α * (‖z‖⁻¹ * z 0) + Real.cos α * (‖z‖⁻¹ * z 1) =
        ‖z‖⁻¹ * (Real.sin α * z 0 + Real.cos α * z 1) := by ring
    rw [hlin, sign_mul_of_pos hnpos, sign_mul_of_pos hnpos]
  have hmeas_Φ : Measurable Φ := by
    have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    exact (TauCeti.measurable_real_sign.comp hm0).mul
      (TauCeti.measurable_real_sign.comp ((measurable_const_mul _).comp hm0 |>.add
        ((measurable_const_mul _).comp hm1)))
  have hm_sub : AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ Φ u)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
    (hmeas_Φ.comp continuous_subtypeVal.measurable).aestronglyMeasurable
  have hmap_sph : ∫ z, Φ (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2))
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e₀,
      integral_map (TauCeti.measurable_sphereDirection e₀).aemeasurable
        (by simpa only [TauCeti.Probability.stdGaussian_map_sphereDirection e₀] using hm_sub)]
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmap_circ : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Φ u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      ∫ θ : AddCircle (2 * Real.pi),
        Φ (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))
        ∂AddCircle.haarAddCircle := by
    rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      integral_map TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable
        (by simpa only [TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle] using hm_sub)]
  rw [integral_congr_ae hΦ_eq, hmap_sph, hmap_circ, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-(Real.pi / 2))]
  have htop : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  rw [htop]
  let g : ℝ → ℝ := fun θ ↦ Real.sign (Real.cos θ) * Real.sign (Real.sin (θ + α))
  have hg_congr : ∀ θ : ℝ,
      Φ (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) = g θ := fun θ ↦ by
    dsimp only [Φ, g]
    rw [TauCeti.circleSphereHomeomorph_coe]
    change Real.sign (Real.cos θ) * Real.sign (Real.sin α * Real.cos θ + Real.cos α * Real.sin θ) =
      Real.sign (Real.cos θ) * Real.sign (Real.sin (θ + α))
    have hsin : Real.sin α * Real.cos θ + Real.cos α * Real.sin θ = Real.sin (θ + α) := by
      rw [Real.sin_add]; ring
    rw [hsin]
  simp_rw [hg_congr]
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine IntegrableOn.of_bound isCompact_uIcc.measure_lt_top ?_ 1
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    · exact ((TauCeti.measurable_real_sign.comp Real.continuous_cos.measurable).mul
        (TauCeti.measurable_real_sign.comp
          (Real.continuous_sin.measurable.comp (measurable_id.add_const α)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_sign_le_one (Real.cos θ), abs_sign_le_one (Real.sin (θ + α)),
        abs_nonneg (Real.sign (Real.cos θ)), abs_nonneg (Real.sign (Real.sin (θ + α)))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-(Real.pi / 2)) (Real.pi / 2))
    (hg_int (Real.pi / 2) (3 * Real.pi / 2))]
  have hshift : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g θ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ := by
    have hper : ∀ θ : ℝ, g (θ + Real.pi) = g θ := fun θ ↦ by
      dsimp only [g]
      have h1 : θ + Real.pi + α = θ + α + Real.pi := by ring
      rw [Real.cos_add_pi, h1, Real.sin_add_pi, Real.sign_neg, Real.sign_neg, neg_mul_neg]
    have htr := intervalIntegral.integral_comp_add_right g Real.pi (a := -(Real.pi / 2))
      (b := Real.pi / 2)
    simp_rw [hper, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
      show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at htr
    exact htr.symm
  rw [hshift, ← two_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-(Real.pi / 2)) (-α))
      (hg_int (-α) (Real.pi / 2))]
  have hleft : ∫ θ in (-(Real.pi / 2))..(-α), g θ = (-α - -(Real.pi / 2)) * (-1) := by
    refine intervalIntegral_const_of_Ioo (by linarith) fun θ hθ ↦ ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, hα₁]⟩
    have hsin : Real.sin (θ + α) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [hθ.1, hα₁])
    simp [g, Real.sign_of_pos hcos, Real.sign_of_neg hsin]
  have hright : ∫ θ in (-α)..(Real.pi / 2), g θ = (Real.pi / 2 - -α) * 1 := by
    refine intervalIntegral_const_of_Ioo (by linarith) fun θ hθ ↦ ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hα₂], hθ.2⟩
    have hsin : 0 < Real.sin (θ + α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hα₂])
    simp [g, Real.sign_of_pos hcos, Real.sign_of_pos hsin]
  rw [hleft, hright, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Gaussian sign correlation for unit vectors**: for `‖x‖ = 1` and `‖x'‖ = 1`,
`∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E =`
`(2 / Real.pi) * Real.arcsin ⟪x, x'⟫_ℝ`. -/
theorem integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one
    {x x' : E} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) :
    ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E =
      (2 / Real.pi) * Real.arcsin ⟪x, x'⟫_ℝ := by
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hcs : |⟪x, x'⟫_ℝ| ≤ 1 := by
    simpa only [hx, hx', mul_one] using abs_real_inner_le_norm x x'
  have hc_ge : -1 ≤ ⟪x, x'⟫_ℝ := (abs_le.mp hcs).1
  have hc_le : ⟪x, x'⟫_ℝ ≤ 1 := (abs_le.mp hcs).2
  rcases hc_le.eq_or_lt with h1 | hlt1
  · have hdiff : ‖x - x'‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hx', h1]; ring
    have heq : x' = x := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm
    have hae : (fun g : E ↦ Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ) =ᵐ[stdGaussian E]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_inner_ne_zero_stdGaussian hx_ne] with g hg
      rw [heq]
      rcases Real.sign_apply_eq_of_ne_zero ⟪x, g⟫_ℝ hg with h | h <;> simp [h]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one, h1,
      Real.arcsin_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rcases hc_ge.eq_or_lt with hm1 | hgt1
  · have hsum : ‖x + x'‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx, hx', ← hm1]; ring
    have heq : x' = -x := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))
    have hae : (fun g : E ↦ Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ) =ᵐ[stdGaussian E]
        fun _ ↦ (-1 : ℝ) := by
      filter_upwards [ae_inner_ne_zero_stdGaussian hx_ne] with g hg
      rw [heq, inner_neg_left, Real.sign_neg]
      rcases Real.sign_apply_eq_of_ne_zero ⟪x, g⟫_ℝ hg with h | h <;> simp [h]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul, ← hm1,
      Real.arcsin_neg_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · let c : ℝ := ⟪x, x'⟫_ℝ
    let α : ℝ := Real.arcsin c
    have hα₁ : -(Real.pi / 2) < α := by
      simpa only [Real.arcsin_neg_one] using Real.arcsin_lt_arcsin le_rfl hgt1 hlt1.le
    have hα₂ : α < Real.pi / 2 := by
      simpa only [Real.arcsin_one] using Real.arcsin_lt_arcsin hgt1.le hlt1 le_rfl
    have hsin : Real.sin α = c := Real.sin_arcsin hc_ge hc_le
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨hα₁, hα₂⟩
    have hcos_sq : Real.cos α ^ 2 = 1 - c ^ 2 := by
      rw [← hsin, Real.cos_sq']
    let y : E := x' - c • x
    have hy_norm_sq : ‖y‖ ^ 2 = Real.cos α ^ 2 := by
      dsimp only [y]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, hx', real_inner_smul_right,
        real_inner_comm]
      change 1 ^ 2 - 2 * (c * c) + (|c| * 1) ^ 2 = Real.cos α ^ 2
      rw [mul_one, sq_abs, hcos_sq]
      ring
    have hy_norm : ‖y‖ = Real.cos α := by
      nlinarith [norm_nonneg y, hcos_pos, hy_norm_sq]
    let e₁ : E := x
    let e₂ : E := (Real.cos α)⁻¹ • y
    have he₁ : ‖e₁‖ = 1 := hx
    have he₂ : ‖e₂‖ = 1 := by
      dsimp only [e₂]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcos_pos), hy_norm,
        inv_mul_cancel₀ hcos_pos.ne']
    have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
      dsimp only [e₁, e₂, y]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hx, one_pow, mul_one]
      change (Real.cos α)⁻¹ * (c - c) = 0
      simp
    have hx'_decomp : x' = Real.sin α • e₁ + Real.cos α • e₂ := by
      dsimp only [e₁, e₂, y]
      rw [smul_smul, mul_inv_cancel₀ hcos_pos.ne', one_smul, hsin]
      abel
    let L : E → EuclideanSpace ℝ (Fin 2) := fun g ↦ WithLp.toLp 2 ![⟪e₁, g⟫_ℝ, ⟪e₂, g⟫_ℝ]
    have hL_map : (stdGaussian E).map L = stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
      map_orthonormal_pair_stdGaussian he₁ he₂ he₁₂
    have hcomp : (fun g : E ↦ Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ) =
        fun g ↦
          Real.sign ((L g) 0) * Real.sign (Real.sin α * (L g) 0 + Real.cos α * (L g) 1) := by
      funext g
      have hz0 : (L g) 0 = ⟪e₁, g⟫_ℝ := rfl
      have hz1 : (L g) 1 = ⟪e₂, g⟫_ℝ := rfl
      rw [hz0, hz1, hx'_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hmeas_L : Measurable L := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact (continuous_const.inner continuous_id).measurable
      · exact (continuous_const.inner continuous_id).measurable
    have hmeas_tgt : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        Real.sign (z 0) * Real.sign (Real.sin α * z 0 + Real.cos α * z 1)) := by
      have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
      have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
      exact (TauCeti.measurable_real_sign.comp hm0).mul
        (TauCeti.measurable_real_sign.comp ((measurable_const_mul _).comp hm0 |>.add
          ((measurable_const_mul _).comp hm1)))
    have hint_map := integral_map hmeas_L.aemeasurable hmeas_tgt.aestronglyMeasurable
      (μ := stdGaussian E)
    rw [hL_map] at hint_map
    rw [hcomp, ← hint_map]
    exact integral_sign_fin_two_stdGaussian α hα₁ hα₂

/-- **Gaussian sign correlation for general nonzero vectors**: for `x ≠ 0` and `x' ≠ 0`,
`∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E =`
`(2 / Real.pi) * Real.arcsin (⟪x, x'⟫_ℝ / (‖x‖ * ‖x'‖))`. -/
theorem integral_sign_inner_mul_sign_inner_stdGaussian
    {x x' : E} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E =
      (2 / Real.pi) * Real.arcsin (⟪x, x'⟫_ℝ / (‖x‖ * ‖x'‖)) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnx' : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  let u : E := ‖x‖⁻¹ • x
  let u' : E := ‖x'‖⁻¹ • x'
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
  have hu' : ‖u'‖ = 1 := by
    dsimp only [u']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx'), inv_mul_cancel₀ hnx'.ne']
  have hfun : (fun g : E ↦ Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ) =
      fun g : E ↦ Real.sign ⟪u, g⟫_ℝ * Real.sign ⟪u', g⟫_ℝ := by
    funext g
    dsimp only [u, u']
    rw [real_inner_smul_left, real_inner_smul_left,
      sign_mul_of_pos (inv_pos.mpr hnx), sign_mul_of_pos (inv_pos.mpr hnx')]
  have hinner : ⟪u, u'⟫_ℝ = ⟪x, x'⟫_ℝ / (‖x‖ * ‖x'‖) := by
    dsimp only [u, u']
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hfun, integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one hu hu', hinner]

/-- **Grothendieck's identity**: for any unit vectors `x, x' : E` (`‖x‖ = 1`, `‖x'‖ = 1`),
`⟪x, x'⟫_ℝ =`
`Real.sin ((Real.pi / 2) * ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E)`. -/
theorem inner_eq_sin_pi_div_two_mul_integral_sign_stdGaussian
    {x x' : E} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) :
    ⟪x, x'⟫_ℝ =
      Real.sin ((Real.pi / 2) *
        ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ ∂stdGaussian E) := by
  have hcs : |⟪x, x'⟫_ℝ| ≤ 1 := by
    simpa only [hx, hx', mul_one] using abs_real_inner_le_norm x x'
  have hc := abs_le.mp hcs
  rw [integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one hx hx']
  have harg : (Real.pi / 2) * ((2 / Real.pi) * Real.arcsin ⟪x, x'⟫_ℝ) =
      Real.arcsin ⟪x, x'⟫_ℝ := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [harg, Real.sin_arcsin hc.1 hc.2]

end GaussianSign

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: collinear unit vectors satisfy sign correlation
`1` and Grothendieck's identity `⟪e₀, e₀⟫_ℝ = 1 = Real.sin (π / 2 * 1)`. -/
theorem integral_sign_inner_mul_sign_inner_stdGaussian_fin_two_collinear :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    (∫ g, Real.sign ⟪e₀, g⟫_ℝ * Real.sign ⟪e₀, g⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 1) ∧
      ⟪e₀, e₀⟫_ℝ =
        Real.sin ((Real.pi / 2) *
          ∫ g, Real.sign ⟪e₀, g⟫_ℝ * Real.sign ⟪e₀, g⟫_ℝ
            ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcorr : ∫ g, Real.sign ⟪e₀, g⟫_ℝ * Real.sign ⟪e₀, g⟫_ℝ
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one he₀ he₀,
      real_inner_self_eq_norm_sq, he₀, one_pow, Real.arcsin_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  exact ⟨hcorr, inner_eq_sin_pi_div_two_mul_integral_sign_stdGaussian he₀ he₀⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: orthogonal unit basis vectors `e₀, e₁` have
sign correlation `0` and satisfy Grothendieck's identity `0 = Real.sin (π / 2 * 0)`. -/
theorem integral_sign_inner_mul_sign_inner_stdGaussian_fin_two_orth :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    (∫ g, Real.sign ⟪e₀, g⟫_ℝ * Real.sign ⟪e₁, g⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0) ∧
      ⟪e₀, e₁⟫_ℝ =
        Real.sin ((Real.pi / 2) *
          ∫ g, Real.sign ⟪e₀, g⟫_ℝ * Real.sign ⟪e₁, g⟫_ℝ
            ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀ e₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hcorr : ∫ g, Real.sign ⟪e₀, g⟫_ℝ * Real.sign ⟪e₁, g⟫_ℝ
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one he₀ he₁, horth,
      Real.arcsin_zero, mul_zero]
  exact ⟨hcorr, inner_eq_sin_pi_div_two_mul_integral_sign_stdGaussian he₀ he₁⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: Grothendieck's unnormalized identity fails
when `‖x‖ = 2`, since for `x = 2 • e₀` and `x' = e₀` one has `⟪x, x'⟫_ℝ = 2 ≠ Real.sin (...)`. -/
theorem inner_ne_sin_pi_div_two_mul_integral_sign_stdGaussian_fin_two_nonunit :
    let x : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let x' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ‖x‖ = 2 ∧ ‖x'‖ = 1 ∧ ⟪x, x'⟫_ℝ = 2 ∧
      ⟪x, x'⟫_ℝ ≠
        Real.sin ((Real.pi / 2) *
          ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ
            ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro x x'
  have hnx : ‖x‖ = 2 := by simp [x, norm_smul, PiLp.norm_single]
  have hnx' : ‖x'‖ = 1 := by simp [x', PiLp.norm_single]
  have hinner : ⟪x, x'⟫_ℝ = 2 := by
    simp [x, x', real_inner_smul_left]
  have hne : ⟪x, x'⟫_ℝ ≠
      Real.sin ((Real.pi / 2) *
        ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    rw [hinner]
    have hle := Real.sin_le_one ((Real.pi / 2) *
      ∫ g, Real.sign ⟪x, g⟫_ℝ * Real.sign ⟪x', g⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)))
    linarith
  exact ⟨hnx, hnx', hinner, hne⟩

end Witnesses

end ProbabilityTheory
