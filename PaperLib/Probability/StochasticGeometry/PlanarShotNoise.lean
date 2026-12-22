module

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration

/-!
# Planar Power-Law Shot-Noise Processes and Radial Integration

This module develops polar-coordinate Lebesgue and Bochner integration on the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, evaluates the planar power-law absorption integral
`∫ x, (1 - exp (-a * ‖x‖ ^ (-α)))` for path-loss exponents `α > 2`, defines the marked planar
power-law Poisson shot-noise functional `ProbabilityTheory.planarPowerLawShotNoise` and the
normalized sinc function `ProbabilityTheory.normalizedSinc`, and establishes the closed-form Laplace
transforms, almost-sure finiteness, Rayleigh-fading specialization, exponential-comparison
coverage identity, independent-sum Laplace factorization, and canonical product realization.

## Main declarations

- `MeasureTheory.integrable_comp_norm_euclideanTwo`,
  `MeasureTheory.integral_comp_norm_euclideanTwo`,
  `MeasureTheory.lintegral_comp_norm_euclideanTwo`: Bochner integrability, Bochner integral, and
  extended nonnegative Lebesgue integral of radial functions on `EuclideanSpace ℝ (Fin 2)`.
- `MeasureTheory.integrable_one_sub_exp_neg_rpow_euclideanTwo`,
  `MeasureTheory.integral_one_sub_exp_neg_rpow_euclideanTwo`,
  `MeasureTheory.lintegral_one_sub_expNeg_rpow_euclideanTwo`: integrability and exact Gamma-function
  evaluation `π * a ^ (2 / α) * Γ(1 - 2 / α)` of the planar power-law absorption integral for
  `0 ≤ a` and `2 < α`.
- `ProbabilityTheory.planarPowerLawShotNoise`,
  `ProbabilityTheory.planarPowerLawShotNoise_def`,
  `ProbabilityTheory.planarPowerLawShotNoise_zero_measure`,
  `ProbabilityTheory.planarPowerLawShotNoise_add_measure`,
  `ProbabilityTheory.measurable_planarPowerLawShotNoise`: marked planar power-law shot-noise
  functional and its basic additivity and measurability API.
- `ProbabilityTheory.normalizedSinc`,
  `ProbabilityTheory.normalizedSinc_def`,
  `ProbabilityTheory.normalizedSinc_zero`,
  `ProbabilityTheory.normalizedSinc_of_ne_zero`,
  `ProbabilityTheory.normalizedSinc_pos_of_mem_Ioo`,
  `ProbabilityTheory.Gamma_one_add_mul_Gamma_one_sub_eq_inv_normalizedSinc`: normalized sinc
  function `sin (π x) / (π x)` and its Euler reflection identity with `Γ(1 + σ) * Γ(1 - σ)`.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_expNeg_planarPowerLawShotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_planarPowerLawShotNoise_lt_top`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_exp_neg_planarPowerLawShotNoise`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_exp_neg_planarPowerLawShotNoise_expMeasure`,
  `ProbabilityTheory.measureReal_exp_ge_mul_add_of_indepFun`,
  `ProbabilityTheory.iIndepFun.integral_exp_neg_sum`,
  `ProbabilityTheory.exists_isPoissonRandomMeasure_prod`,
  `ProbabilityTheory.exists_planarPowerLawShotNoise_rayleigh_witness`: Laplace transforms,
  almost-sure finiteness, Rayleigh-fading closed form, exponential tail-expectation bridge,
  product realization, and active planar Rayleigh witness.

## References

* Meysam Masoudi, Amin Azari, Emre Altug Yavuz, Cicek Cavdar, *Grant-free Radio Access IoT
  Networks: Scalability Analysis in Coexistence Scenarios*, arXiv:1711.00581 (2017) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Planar radial Lebesgue integration -/

namespace MeasureTheory

private lemma volume_ball_euclideanTwo_one :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi := by
  rw [EuclideanSpace.volume_ball_fin_two]
  simp

private lemma volumeReal_ball_euclideanTwo_one :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [measureReal_def, volume_ball_euclideanTwo_one, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- A radial function `x ↦ f ‖x‖` on the Euclidean plane `EuclideanSpace ℝ (Fin 2)` is Bochner
integrable if and only if `r ↦ r • f r` is integrable on `(0, ∞)`. -/
theorem integrable_comp_norm_euclideanTwo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖) ↔
      IntegrableOn (fun r : ℝ ↦ r • f r) (Set.Ioi 0) := by
  simpa [finrank_euclideanSpace_fin] using
    (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) (f := f))

/-- Polar-coordinate Bochner integration on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:
`∫ x, f ‖x‖ = (2 * π) • ∫ r in Ioi 0, r • f r`. -/
theorem integral_comp_norm_euclideanTwo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖ =
      (2 * Real.pi) • ∫ r in Set.Ioi (0 : ℝ), r • f r := by
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) f,
    finrank_euclideanSpace_fin, volumeReal_ball_euclideanTwo_one]
  simp only [Nat.add_one_sub_one, pow_one, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]

/-- Polar-coordinate extended nonnegative Lebesgue integration on `EuclideanSpace ℝ (Fin 2)`:
`∫⁻ x, g ‖x‖ = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi 0, ENNReal.ofReal r * g r`. -/
theorem lintegral_comp_norm_euclideanTwo {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  let E := EuclideanSpace ℝ (Fin 2)
  let μ : Measure E := volume
  change ∫⁻ x : E, g ‖x‖ ∂μ = _
  have h0 : μ.restrict ({(0 : E)}ᶜ) = μ := restrict_compl_singleton (0 : E)
  rw [← h0, ← lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl]
  have mp := (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun p ↦ g p.2.val)
  have hlhs :
      (∫⁻ x : ({(0 : E)}ᶜ : Set E), g (homeomorphUnitSphereProd E x).2.val ∂(μ.comap (↑))) =
        ∫⁻ x : ({(0 : E)}ᶜ : Set E), g ‖x.val‖ ∂(μ.comap (↑)) := by
    refine lintegral_congr fun x ↦ ?_
    rw [homeomorphUnitSphereProd_apply_snd_coe]
  rw [← hlhs, mp, finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one]
  rw [lintegral_prod (fun b : ↑(Metric.sphere (0 : E) 1) × ↑(Set.Ioi (0 : ℝ)) ↦ g b.2.val)
    (by fun_prop)]
  dsimp only
  rw [lintegral_const, mul_comm]
  have hsphere : μ.toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [μ.toSphere_apply_univ, finrank_euclideanSpace_fin, volume_ball_euclideanTwo_one,
      ← ENNReal.ofReal_natCast, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  rw [hsphere]
  congr 1
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul
    (f := fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ 1))
    (g := fun r : Set.Ioi (0 : ℝ) ↦ g r.val)
    _ (by fun_prop) (hg.comp measurable_subtypeVal)]
  simp only [pow_one]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦ ENNReal.ofReal r * g r)

/-! ### Planar power-law absorption integral for `α > 2` -/

private lemma one_sub_expNeg_ofReal_eq {y : ℝ} (hy : 0 ≤ y) :
    1 - (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-y)) := by
  have hcoe : (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-y)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe]
    rfl
  rw [hcoe, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos (-y)).le]

private lemma ofReal_one_sub_exp_neg_eq_lintegral {A : ℝ} (hA : 0 ≤ A) :
    ENNReal.ofReal (1 - Real.exp (-A)) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        (Set.Iio A).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u))) u := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) A,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-u)) u := by
    intro u _
    simpa using (hasDerivAt_id u).fun_neg.exp.fun_neg
  have hint_iv : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) volume 0 A :=
    Continuous.intervalIntegrable (by fun_prop) 0 A
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
  have hval : ∫ u in Set.Ioo (0 : ℝ) A, Real.exp (-u) = 1 - Real.exp (-A) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hA, hftc]
    simp
    ring
  have hint_oo : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioo (0 : ℝ) A) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mp hint_iv).congr_set_ae Ioo_ae_eq_Ioc
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_oo
    (ae_of_all _ fun u ↦ (Real.exp_pos (-u)).le), lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]

private lemma rpow_lt_iff_lt_rpow_inv {r a u α : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hu : 0 < u) (hα : 0 < α) :
    u < a * r ^ (-α) ↔ r < (a / u) ^ (1 / α) := by
  have hra : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hau : 0 < a / u := div_pos ha hu
  rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, lt_div_iff₀ hra, mul_comm u (r ^ α),
    ← lt_div_iff₀ hu]
  constructor
  · intro h
    calc
      r = (r ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul hr.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      _ < (a / u) ^ (1 / α) := Real.rpow_lt_rpow hra.le h (one_div_pos.mpr hα)
  · intro h
    calc
      r ^ α < ((a / u) ^ (1 / α)) ^ α := Real.rpow_lt_rpow hr.le h hα
      _ = a / u := by rw [← Real.rpow_mul hau.le, one_div_mul_cancel hα.ne', Real.rpow_one]

private lemma setLIntegral_Ioo_ofReal_id {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal r = ENNReal.ofReal ((1 / 2 : ℝ) * R ^ 2) := by
  have hint_iv : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 R :=
    Continuous.intervalIntegrable continuous_id 0 R
  have hval : ∫ r in Set.Ioo (0 : ℝ) R, r = (1 / 2 : ℝ) * R ^ 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR, integral_id]
    ring
  have hint_oo : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioo (0 : ℝ) R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hint_iv).congr_set_ae Ioo_ae_eq_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) R)] fun r : ℝ ↦ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hr.1.le
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_oo hnn]

private lemma setLIntegral_Ioi_rpow_mul_exp_neg {σ : ℝ} (hσ1 : σ < 1) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-σ) * Real.exp (-u)) =
      ENNReal.ofReal (Real.Gamma (1 - σ)) := by
  have hs : 0 < 1 - σ := sub_pos.mpr hσ1
  have hint := Real.GammaIntegral_convergent hs
  have hval := Real.Gamma_eq_integral hs
  have heq : EqOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 - σ - 1))
      (fun u : ℝ ↦ u ^ (-σ) * Real.exp (-u)) (Set.Ioi 0) := by
    intro u _
    dsimp only
    rw [show (1 : ℝ) - σ - 1 = -σ by ring, mul_comm]
  have hint' : IntegrableOn (fun u : ℝ ↦ u ^ (-σ) * Real.exp (-u)) (Set.Ioi 0) :=
    hint.congr_fun heq measurableSet_Ioi
  have hval' : ∫ u in Set.Ioi (0 : ℝ), u ^ (-σ) * Real.exp (-u) = Real.Gamma (1 - σ) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← hval]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun u : ℝ ↦ u ^ (-σ) * Real.exp (-u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  rw [← hval', ofReal_integral_eq_lintegral_ofReal hint' hnn]

private lemma inner_lintegral_powerLaw_slice {a α u : ℝ}
    (ha : 0 < a) (hα : 2 < α) (hu : 0 < u) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
        {p : ℝ × ℝ | p.2 < a * p.1 ^ (-α)}.indicator
          (fun p ↦ ENNReal.ofReal p.1 * ENNReal.ofReal (Real.exp (-p.2))) (r, u)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * a ^ (2 / α)) *
        ENNReal.ofReal (u ^ (-(2 / α)) * Real.exp (-u)) := by
  have hα0 : 0 < α := by linarith
  let R : ℝ := (a / u) ^ (1 / α)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos ha hu) (1 / α)
  have hcongr :
      (∫⁻ r in Set.Ioi (0 : ℝ),
          {p : ℝ × ℝ | p.2 < a * p.1 ^ (-α)}.indicator
            (fun p ↦ ENNReal.ofReal p.1 * ENNReal.ofReal (Real.exp (-p.2))) (r, u)) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          (Set.Iio R).indicator (fun r ↦ ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-u))) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    by_cases hlt : u < a * r ^ (-α)
    · have hrR : r < R := (rpow_lt_iff_lt_rpow_inv hr ha hu hα0).mp hlt
      simp [hlt, hrR]
    · have hrR : ¬ r < R := fun hrR ↦ hlt ((rpow_lt_iff_lt_rpow_inv hr ha hu hα0).mpr hrR)
      simp [hlt, hrR]
  rw [hcongr, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, lintegral_mul_const _ ENNReal.measurable_ofReal,
    setLIntegral_Ioo_ofReal_id hR.le]
  have hR2 : R ^ 2 = a ^ (2 / α) * u ^ (-(2 / α)) := by
    dsimp [R]
    rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (div_pos ha hu).le,
      one_div_mul_eq_div, Real.div_rpow ha.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le]
  rw [hR2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Extended nonnegative planar power-law absorption integral for `0 ≤ a` and `2 < α`:
`∫⁻ x : EuclideanSpace ℝ (Fin 2), (1 - expNeg (ofReal (a * ‖x‖ ^ (-α)))) =`
`ENNReal.ofReal (π * a ^ (2 / α) * Γ(1 - 2 / α))`. -/
theorem lintegral_one_sub_expNeg_rpow_euclideanTwo {a α : ℝ} (ha : 0 ≤ a) (hα : 2 < α) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x‖ ^ (-α))) : ℝ≥0∞)) =
      ENNReal.ofReal (Real.pi * a ^ (2 / α) * Real.Gamma (1 - 2 / α)) := by
  have hα0 : 0 < α := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h2α : (2 / α : ℝ) ≠ 0 := (div_pos two_pos hα0).ne'
    simp [Real.zero_rpow h2α]
  · let g : ℝ → ℝ≥0∞ := fun r ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (a * r ^ (-α))) : ℝ≥0∞)
    have hg : Measurable g :=
      measurable_const.sub (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const (-α))))))
    rw [lintegral_comp_norm_euclideanTwo hg]
    have hstep1 :
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g r) =
          ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
            {p : ℝ × ℝ | p.2 < a * p.1 ^ (-α)}.indicator
              (fun p ↦ ENNReal.ofReal p.1 * ENNReal.ofReal (Real.exp (-p.2))) (r, u) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have har : 0 ≤ a * r ^ (-α) := mul_nonneg ha_pos.le (Real.rpow_nonneg hr.le _)
      have hind_meas : Measurable
          (fun u : ℝ ↦ (Set.Iio (a * r ^ (-α))).indicator
            (fun u ↦ ENNReal.ofReal (Real.exp (-u))) u) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Iio
      dsimp only [g]
      rw [one_sub_expNeg_ofReal_eq har, ofReal_one_sub_exp_neg_eq_lintegral har,
        ← lintegral_const_mul _ hind_meas]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u < a * r ^ (-α) <;> simp [hu]
    let F : ℝ × ℝ → ℝ≥0∞ :=
      {p : ℝ × ℝ | p.2 < a * p.1 ^ (-α)}.indicator
        (fun p ↦ ENNReal.ofReal p.1 * ENNReal.ofReal (Real.exp (-p.2)))
    have hF : Measurable F :=
      (ENNReal.measurable_ofReal.comp measurable_fst |>.mul
        (ENNReal.measurable_ofReal.comp (by fun_prop))).indicator
          (measurableSet_lt measurable_snd (measurable_const.mul (measurable_fst.pow_const (-α))))
    rw [hstep1, lintegral_lintegral_swap (f := fun r u ↦ F (r, u)) hF.aemeasurable]
    have hm_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-(2 / α)) * Real.exp (-u))) := by
      fun_prop
    have hstep2 :
        (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioi (0 : ℝ), F (r, u)) =
          ENNReal.ofReal ((1 / 2 : ℝ) * a ^ (2 / α)) *
            ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(2 / α)) * Real.exp (-u)) := by
      rw [← lintegral_const_mul _ hm_u]
      exact setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
        inner_lintegral_powerLaw_slice ha_pos hα hu
    have hσ1 : (2 / α : ℝ) < 1 := (div_lt_one hα0).mpr hα
    rw [hstep2, setLIntegral_Ioi_rpow_mul_exp_neg hσ1, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- The planar power-law absorption function `x ↦ 1 - exp (-(a * ‖x‖ ^ (-α)))` on
`EuclideanSpace ℝ (Fin 2)` is Lebesgue integrable for all `0 ≤ a` and `2 < α`. -/
theorem integrable_one_sub_exp_neg_rpow_euclideanTwo {a α : ℝ} (ha : 0 ≤ a) (hα : 2 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.exp (-(a * ‖x‖ ^ (-α)))) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - Real.exp (-(a * ‖x‖ ^ (-α)))
  have hf_meas : Measurable f :=
    measurable_const.sub (measurable_const.mul (continuous_norm.measurable.pow_const (-α))).neg.exp
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ₑ) =
      fun x ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x‖ ^ (-α))) : ℝ≥0∞) := by
    ext x
    have hax : 0 ≤ a * ‖x‖ ^ (-α) := mul_nonneg ha (Real.rpow_nonneg (norm_nonneg x) _)
    have hfx : 0 ≤ f x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hax))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hfx, one_sub_expNeg_ofReal_eq hax]
  rw [heq, lintegral_one_sub_expNeg_rpow_euclideanTwo ha hα]
  exact ENNReal.ofReal_lt_top

/-- Exact Gamma-function evaluation of the planar power-law absorption integral on
`EuclideanSpace ℝ (Fin 2)` for `0 ≤ a` and `2 < α`:
`∫ x, (1 - exp (-(a * ‖x‖ ^ (-α)))) = π * a ^ (2 / α) * Γ(1 - 2 / α)`. -/
theorem integral_one_sub_exp_neg_rpow_euclideanTwo {a α : ℝ} (ha : 0 ≤ a) (hα : 2 < α) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (1 - Real.exp (-(a * ‖x‖ ^ (-α)))) =
      Real.pi * a ^ (2 / α) * Real.Gamma (1 - 2 / α) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - Real.exp (-(a * ‖x‖ ^ (-α)))
  have hf_meas : Measurable f :=
    measurable_const.sub (measurable_const.mul (continuous_norm.measurable.pow_const (-α))).neg.exp
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ f x := fun x ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ha (Real.rpow_nonneg (norm_nonneg x) _))))
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (f x)) =
      fun x ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x‖ ^ (-α))) : ℝ≥0∞) := by
    ext x
    exact (one_sub_expNeg_ofReal_eq (mul_nonneg ha (Real.rpow_nonneg (norm_nonneg x) _))).symm
  have hrhs_nn : 0 ≤ Real.pi * a ^ (2 / α) * Real.Gamma (1 - 2 / α) := by
    have hγ : 0 < Real.Gamma (1 - 2 / α) :=
      Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hα))
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable,
    heq, lintegral_one_sub_expNeg_rpow_euclideanTwo ha hα, ENNReal.toReal_ofReal hrhs_nn]

end MeasureTheory

/-! ### Marked planar power-law shot noise and normalized sinc -/

namespace ProbabilityTheory

section PlanarShotNoiseDefs

variable {Ω : Type*}

/-- The **marked planar power-law shot-noise functional**
`I(ω) = ∫⁻ (x, h), ofReal (max h 0 * ‖x‖ ^ (-α)) ∂M ω` on `EuclideanSpace ℝ (Fin 2) × ℝ`,
expressing the aggregate interference from transmitters `x ∈ ℝ²` with fading marks `h ∈ ℝ` under
power-law path loss `‖x‖ ^ (-α)`. -/
@[expose]
noncomputable def planarPowerLawShotNoise
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (α : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ennrealShotNoise M (fun p _ ↦ ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α))) ω ()

/-- Defining equation for `ProbabilityTheory.planarPowerLawShotNoise`. -/
theorem planarPowerLawShotNoise_def
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (α : ℝ) (ω : Ω) :
    planarPowerLawShotNoise M α ω =
      ennrealShotNoise M (fun p _ ↦ ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α))) ω () :=
  rfl

/-- The planar power-law shot noise driven by the zero random measure vanishes identically. -/
@[simp, grind =]
theorem planarPowerLawShotNoise_zero_measure (α : ℝ) (ω : Ω) :
    planarPowerLawShotNoise
      (fun _ : Ω ↦ (0 : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))) α ω = 0 := by
  rw [planarPowerLawShotNoise_def, ennrealShotNoise_zero_measure]

/-- Additivity of `planarPowerLawShotNoise` under superposition of driving random measures. -/
@[simp]
theorem planarPowerLawShotNoise_add_measure
    (M₁ M₂ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (α : ℝ) (ω : Ω) :
    planarPowerLawShotNoise (fun ω' ↦ M₁ ω' + M₂ ω') α ω =
      planarPowerLawShotNoise M₁ α ω + planarPowerLawShotNoise M₂ α ω := by
  rw [planarPowerLawShotNoise_def, ennrealShotNoise_add_measure]
  rfl

/-- Measurability of `ω ↦ planarPowerLawShotNoise M α ω` whenever `M` is measurable. -/
@[fun_prop]
theorem measurable_planarPowerLawShotNoise [MeasurableSpace Ω]
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hM : Measurable M) (α : ℝ) :
    Measurable (planarPowerLawShotNoise M α) := by
  have heq : planarPowerLawShotNoise M α =
      fun ω ↦ ennrealShotNoise M (fun p _ ↦ ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α))) ω () :=
    rfl
  rw [heq]
  exact measurable_ennrealShotNoise hM (by fun_prop)

end PlanarShotNoiseDefs

section NormalizedSinc

/-- The **normalized sinc function** `normalizedSinc x = sin (π x) / (π x)` for `x ≠ 0` and
`normalizedSinc 0 = 1`. -/
@[expose]
noncomputable def normalizedSinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

/-- Defining equation for `ProbabilityTheory.normalizedSinc`. -/
theorem normalizedSinc_def (x : ℝ) :
    normalizedSinc x = if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x) :=
  rfl

/-- The normalized sinc function takes value `1` at `0`. -/
@[simp]
theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

/-- Evaluation of `ProbabilityTheory.normalizedSinc` away from `0`. -/
theorem normalizedSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normalizedSinc x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  simp [normalizedSinc, hx]

/-- The normalized sinc function is strictly positive on `(0, 1)`. -/
theorem normalizedSinc_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < normalizedSinc x := by
  rw [normalizedSinc_of_ne_zero hx0.ne']
  have hpi0 : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hpi1 : Real.pi * x < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx1
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpi0 hpi1) hpi0

/-- Euler reflection identity for `Γ(1 + σ) * Γ(1 - σ)` on `(0, 1)` in terms of
`ProbabilityTheory.normalizedSinc`: `Γ(1 + σ) * Γ(1 - σ) = (normalizedSinc σ)⁻¹`. -/
theorem Gamma_one_add_mul_Gamma_one_sub_eq_inv_normalizedSinc
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Real.Gamma (1 + σ) * Real.Gamma (1 - σ) = (normalizedSinc σ)⁻¹ := by
  have hpos := normalizedSinc_pos_of_mem_Ioo hσ0 hσ1
  rw [add_comm (1 : ℝ) σ, Real.Gamma_add_one hσ0.ne', mul_assoc,
    Real.Gamma_mul_Gamma_one_sub σ, normalizedSinc_of_ne_zero hσ0.ne', inv_div]
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsin : Real.sin (Real.pi * σ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hσ0)
      (mul_lt_of_lt_one_right Real.pi_pos hσ1)).ne'
  field_simp [hpos.ne', hpi0, hsin]

end NormalizedSinc

end ProbabilityTheory

/-! ### Laplace transforms, Rayleigh specialization, and canonical realization -/

namespace TauCeti.Probability

private lemma ennreal_expNeg_ofReal_eq {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hc, ENNReal.expNeg_coe]
  rfl

/-- **Extended nonnegative Laplace transform of marked planar power-law Poisson shot noise.**
For a Poisson random measure `M` on `EuclideanSpace ℝ (Fin 2) × ℝ` with intensity
`(ENNReal.ofReal lam • volume).prod μ_h` (`0 ≤ lam`, `IsProbabilityMeasure μ_h`), `2 < α`, and
`0 ≤ s`:
`∫⁻ ω, expNeg (ofReal s * planarPowerLawShotNoise M α ω) ∂P =`
`expNeg (ofReal (lam * π * s ^ (2 / α) * Γ(1 - 2 / α)) * ∫⁻ h, ofReal (max h 0 ^ (2 / α)) ∂μ_h)`.
-/
theorem IsPoissonRandomMeasure.lintegral_expNeg_planarPowerLawShotNoise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam α s : ℝ} {μ_h : Measure ℝ} [IsProbabilityMeasure μ_h]
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod μ_h))
    (hlam : 0 ≤ lam) (hα : 2 < α) (hs : 0 ≤ s) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal s * planarPowerLawShotNoise M α ω) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (lam * Real.pi * s ^ (2 / α) * Real.Gamma (1 - 2 / α)) *
        ∫⁻ h : ℝ, ENNReal.ofReal (max h 0 ^ (2 / α)) ∂μ_h) : ℝ≥0∞) := by
  let kernel : EuclideanSpace ℝ (Fin 2) × ℝ → Unit → ℝ≥0∞ :=
    fun p _ ↦ ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α))
  have hh : Measurable fun p ↦ kernel p () := by fun_prop
  simp_rw [planarPowerLawShotNoise_def]
  rw [hM.lintegral_expNeg_ennrealShotNoise hh (ENNReal.ofReal s)]
  congr 2
  let rlam : ℝ≥0 := ⟨lam, hlam⟩
  have hlam_coe : ENNReal.ofReal lam = (rlam : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hlam
  rw [hlam_coe]
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    rlam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hF : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      1 - (ENNReal.expNeg (ENNReal.ofReal s * kernel p ()) : ℝ≥0∞) := by
    fun_prop
  change ∫⁻ p, (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      1 - (ENNReal.expNeg (ENNReal.ofReal s * kernel p ()) : ℝ≥0∞)) p ∂(ν.prod μ_h) = _
  rw [lintegral_prod_symm' _ hF]
  have hγ : 0 ≤ Real.Gamma (1 - 2 / α) :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hα))).le
  have hslice (h : ℝ) :
      (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          1 - (ENNReal.expNeg (ENNReal.ofReal s * kernel (x, h) ()) : ℝ≥0∞) ∂ν) =
        ENNReal.ofReal (lam * Real.pi * s ^ (2 / α) * Real.Gamma (1 - 2 / α)) *
          ENNReal.ofReal (max h 0 ^ (2 / α)) := by
    have hmul (x : EuclideanSpace ℝ (Fin 2)) :
        ENNReal.ofReal s * kernel (x, h) () =
          ENNReal.ofReal ((s * max h 0) * ‖x‖ ^ (-α)) := by
      dsimp only [kernel]
      rw [← ENNReal.ofReal_mul hs]
      congr 1
      ring
    simp_rw [hmul]
    rw [lintegral_smul_measure,
      lintegral_one_sub_expNeg_rpow_euclideanTwo (mul_nonneg hs (le_max_right h 0)) hα,
      ENNReal.smul_def, smul_eq_mul, ← hlam_coe, Real.mul_rpow hs (le_max_right h 0),
      ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hslice]
  exact lintegral_const_mul _ (by fun_prop)

/-- When `h ↦ max h 0 ^ (2 / α)` is `μ_h`-integrable, the marked planar power-law Poisson shot
noise `planarPowerLawShotNoise M α ω` is `P`-almost surely finite. -/
theorem IsPoissonRandomMeasure.ae_planarPowerLawShotNoise_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam α : ℝ} {μ_h : Measure ℝ} [IsProbabilityMeasure μ_h]
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod μ_h))
    (hlam : 0 ≤ lam) (hα : 2 < α)
    (hint : Integrable (fun h : ℝ ↦ max h 0 ^ (2 / α)) μ_h) :
    ∀ᵐ ω ∂P, planarPowerLawShotNoise M α ω < ⊤ := by
  let _ := hM.isProbabilityMeasure
  let I_h : ℝ≥0∞ := ∫⁻ h : ℝ, ENNReal.ofReal (max h 0 ^ (2 / α)) ∂μ_h
  have hI_lt : I_h ≠ ⊤ := by
    have hnn : ∀ h : ℝ, 0 ≤ max h 0 ^ (2 / α) := fun h ↦ Real.rpow_nonneg (le_max_right h 0) _
    have heq : I_h = ENNReal.ofReal (∫ h : ℝ, max h 0 ^ (2 / α) ∂μ_h) :=
      (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos (n : ℕ) : 0 < seq n := inv_pos.mpr (by positivity)
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    (ENNReal.expNeg (ENNReal.ofReal (seq n) * planarPowerLawShotNoise M α ω) : ℝ≥0∞)
  have hf_meas (n : ℕ) : Measurable (f n) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (measurable_planarPowerLawShotNoise hM.measurable α)))
  have hf_mono : Monotone f := by
    intro m n hmn ω
    refine ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (mul_le_mul_left ?_ _))
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmn 1
  let limFun : Ω → ℝ≥0∞ := {ω : Ω | planarPowerLawShotNoise M α ω < ⊤}.indicator (fun _ ↦ 1)
  have hf_tend : ∀ ω : Ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (limFun ω)) := by
    intro ω
    by_cases hlt : planarPowerLawShotNoise M α ω < ⊤
    · have hlim1 : limFun ω = 1 := indicator_of_mem hlt _
      rw [hlim1]
      have ht0 : Tendsto (fun n ↦ ENNReal.ofReal (seq n) * planarPowerLawShotNoise M α ω)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ ENNReal.ofReal (seq n)) atTop (𝓝 0) := by
          simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hseq_tend
        simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hlt.ne)
      have hcomp : (fun n ↦ f n ω) =
          (fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞)) ∘
            (fun n ↦ ENNReal.ofReal (seq n) * planarPowerLawShotNoise M α ω) := rfl
      rw [hcomp]
      have hexp0 :
          Tendsto (fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞)) (𝓝 0)
            (𝓝 ((ENNReal.expNeg 0 : ℝ≥0) : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto
      rw [ENNReal.expNeg_zero, ENNReal.coe_one] at hexp0
      exact hexp0.comp ht0
    · have htop : planarPowerLawShotNoise M α ω = ⊤ := top_unique (not_lt.mp hlt)
      have hlim0 : limFun ω = 0 := indicator_of_notMem hlt _
      have hzero : (fun n ↦ f n ω) = fun _ ↦ 0 := by
        ext n
        have hne : ENNReal.ofReal (seq n) ≠ 0 := (ENNReal.ofReal_pos.mpr (hseq_pos n)).ne'
        simp [f, htop, ENNReal.mul_top hne]
      rw [hlim0, hzero]
      exact tendsto_const_nhds
  have hlhs := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
    (fun n ↦ (hf_meas n).aemeasurable) (ae_of_all P fun ω m n hmn ↦ hf_mono hmn ω)
    (ae_of_all P hf_tend)
  have hrhs_eq (n : ℕ) : ∫⁻ ω, f n ω ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (lam * Real.pi * seq n ^ (2 / α) * Real.Gamma (1 - 2 / α)) *
        I_h) : ℝ≥0∞) :=
    hM.lintegral_expNeg_planarPowerLawShotNoise hlam hα (hseq_pos n).le
  simp_rw [hrhs_eq] at hlhs
  have hexp_tend : Tendsto (fun n ↦ seq n ^ (2 / α)) atTop (𝓝 (0 : ℝ)) := by
    have hpow := (Real.continuous_rpow_const
      (div_pos two_pos (by linarith)).le).continuousAt.tendsto.comp hseq_tend
    rwa [Real.zero_rpow (div_pos two_pos (by linarith)).ne'] at hpow
  have harg_tend : Tendsto (fun n ↦
      ENNReal.ofReal (lam * Real.pi * seq n ^ (2 / α) * Real.Gamma (1 - 2 / α)) * I_h)
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n ↦ ENNReal.ofReal (lam * Real.pi * seq n ^ (2 / α) * Real.Gamma (1 - 2 / α)))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun n ↦ lam * Real.pi * seq n ^ (2 / α) * Real.Gamma (1 - 2 / α))
          atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hexp_tend).mul_const (Real.Gamma (1 - 2 / α)))
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    have hmul := ENNReal.Tendsto.mul_const h1 (Or.inr hI_lt)
    rwa [zero_mul] at hmul
  have hrhs := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
    harg_tend
  simp only [Function.comp_apply, ENNReal.expNeg_zero, ENNReal.coe_one] at hrhs
  have hmset : MeasurableSet {ω : Ω | planarPowerLawShotNoise M α ω < ⊤} :=
    measurableSet_lt (measurable_planarPowerLawShotNoise hM.measurable α) measurable_const
  have hprob : P {ω : Ω | planarPowerLawShotNoise M α ω < ⊤} = 1 := by
    have hint_lim := tendsto_nhds_unique hlhs hrhs
    rwa [← lintegral_indicator_one hmset]
  rw [ae_iff]
  have hcompl : {ω : Ω | ¬ planarPowerLawShotNoise M α ω < ⊤} =
      {ω : Ω | planarPowerLawShotNoise M α ω < ⊤}ᶜ := rfl
  rw [hcompl, measure_compl hmset (measure_ne_top P _), hprob, measure_univ, tsub_self 1]

/-- **Real Bochner Laplace transform of marked planar power-law Poisson shot noise.**
When `h ↦ max h 0 ^ (2 / α)` is `μ_h`-integrable, for all `0 ≤ lam`, `2 < α`, and `0 ≤ s`:
`∫ ω, exp (-(s * (planarPowerLawShotNoise M α ω).toReal)) ∂P =`
`exp (-(lam * π * s ^ (2 / α) * (∫ h, max h 0 ^ (2 / α) ∂μ_h) * Γ(1 - 2 / α)))`. -/
theorem IsPoissonRandomMeasure.integral_exp_neg_planarPowerLawShotNoise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam α s : ℝ} {μ_h : Measure ℝ} [IsProbabilityMeasure μ_h]
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod μ_h))
    (hlam : 0 ≤ lam) (hα : 2 < α) (hs : 0 ≤ s)
    (hint : Integrable (fun h : ℝ ↦ max h 0 ^ (2 / α)) μ_h) :
    ∫ ω, Real.exp (-(s * (planarPowerLawShotNoise M α ω).toReal)) ∂P =
      Real.exp (-(lam * Real.pi * s ^ (2 / α) * (∫ h : ℝ, max h 0 ^ (2 / α) ∂μ_h) *
        Real.Gamma (1 - 2 / α))) := by
  let _ := hM.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦ Real.exp (-(s * (planarPowerLawShotNoise M α ω).toReal))
  have hg_meas : Measurable g :=
    (measurable_const.mul
      (measurable_planarPowerLawShotNoise hM.measurable α).ennreal_toReal).neg.exp
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs ENNReal.toReal_nonneg)
  have heq_ae : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal s * planarPowerLawShotNoise M α ω) : ℝ≥0∞) := by
    filter_upwards [hM.ae_planarPowerLawShotNoise_lt_top hlam hα hint] with ω hω
    have hmul_nn : 0 ≤ s * (planarPowerLawShotNoise M α ω).toReal :=
      mul_nonneg hs ENNReal.toReal_nonneg
    rw [← ennreal_expNeg_ofReal_eq hmul_nn, ENNReal.ofReal_mul hs,
      ENNReal.ofReal_toReal hω.ne]
  have hlint : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P =
      ENNReal.ofReal (Real.exp (-(lam * Real.pi * s ^ (2 / α) *
        (∫ h : ℝ, max h 0 ^ (2 / α) ∂μ_h) * Real.Gamma (1 - 2 / α)))) := by
    rw [lintegral_congr_ae heq_ae,
      hM.lintegral_expNeg_planarPowerLawShotNoise hlam hα hs]
    have hnn : ∀ h : ℝ, 0 ≤ max h 0 ^ (2 / α) := fun h ↦ Real.rpow_nonneg (le_max_right h 0) _
    have hI_eq : ∫⁻ h : ℝ, ENNReal.ofReal (max h 0 ^ (2 / α)) ∂μ_h =
        ENNReal.ofReal (∫ h : ℝ, max h 0 ^ (2 / α) ∂μ_h) :=
      (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
    have hI_nn : 0 ≤ ∫ h : ℝ, max h 0 ^ (2 / α) ∂μ_h := integral_nonneg hnn
    have hγ : 0 ≤ Real.Gamma (1 - 2 / α) :=
      (Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hα))).le
    have hC_nn : 0 ≤ lam * Real.pi * s ^ (2 / α) * Real.Gamma (1 - 2 / α) := by positivity
    rw [hI_eq, ← ENNReal.ofReal_mul hC_nn,
      ennreal_expNeg_ofReal_eq (mul_nonneg hC_nn hI_nn)]
    congr 2
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    hg_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Rayleigh-fading Laplace transform of planar power-law Poisson shot noise.**
When the marks follow the unit-rate exponential distribution `expMeasure 1` (Rayleigh power fading),
setting `σ := 2 / α` for `2 < α` and `0 ≤ s`:
`∫ ω, exp (-(s * (planarPowerLawShotNoise M α ω).toReal)) ∂P =`
`exp (-(lam * π * s ^ σ / normalizedSinc σ))`. -/
theorem IsPoissonRandomMeasure.integral_exp_neg_planarPowerLawShotNoise_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam α s : ℝ}
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod (expMeasure 1)))
    (hlam : 0 ≤ lam) (hα : 2 < α) (hs : 0 ≤ s) :
    let σ : ℝ := 2 / α
    ∫ ω, Real.exp (-(s * (planarPowerLawShotNoise M α ω).toReal)) ∂P =
      Real.exp (-(lam * Real.pi * s ^ σ / normalizedSinc σ)) := by
  intro σ
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hα0 : 0 < α := by linarith
  have hσ0 : 0 < σ := div_pos two_pos hα0
  have hσ1 : σ < 1 := (div_lt_one hα0).mpr hα
  have hgt : (-1 : ℝ) < σ := by linarith
  have hint_pow : Integrable (fun h : ℝ ↦ h ^ σ) (expMeasure 1) :=
    (integrable_rpow_expMeasure_iff one_pos σ).mpr hgt
  have hae_eq : (fun h : ℝ ↦ max h 0 ^ σ) =ᵐ[expMeasure 1] fun h : ℝ ↦ h ^ σ := by
    filter_upwards [ae_pos_expMeasure 1] with h hh
    rw [max_eq_left hh.le]
  have hint_max : Integrable (fun h : ℝ ↦ max h 0 ^ σ) (expMeasure 1) :=
    hint_pow.congr hae_eq.symm
  have hint_val : ∫ h : ℝ, max h 0 ^ σ ∂expMeasure 1 = Real.Gamma (1 + σ) := by
    rw [integral_congr_ae hae_eq, integral_rpow_expMeasure one_pos hgt, Real.one_rpow, div_one]
  rw [hM.integral_exp_neg_planarPowerLawShotNoise hlam hα hs hint_max, hint_val]
  congr 2
  calc
    lam * Real.pi * s ^ σ * Real.Gamma (1 + σ) * Real.Gamma (1 - σ)
      = lam * Real.pi * s ^ σ * (Real.Gamma (1 + σ) * Real.Gamma (1 - σ)) := by ring
    _ = lam * Real.pi * s ^ σ * (normalizedSinc σ)⁻¹ := by
        rw [Gamma_one_add_mul_Gamma_one_sub_eq_inv_normalizedSinc hσ0 hσ1]
    _ = lam * Real.pi * s ^ σ / normalizedSinc σ := by rw [div_eq_mul_inv]

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

/-- **Rayleigh-fading SINR / tail-comparison identity.** If `h₀ ~ expMeasure 1` is independent of
an a.e. nonnegative random variable `I` and `0 ≤ a`, `0 ≤ b`, then
`P.real {ω | a * (I ω + b) ≤ h₀ ω} = exp (-(a * b)) * ∫ ω, exp (-(a * I ω)) ∂P`. -/
theorem measureReal_exp_ge_mul_add_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h₀ I : Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hI_meas : AEMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    (hind : IndepFun h₀ I P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.real {ω | a * (I ω + b) ≤ h₀ ω} =
      Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂P := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ := hh₀.isProbabilityMeasure
  let h₀' := hh₀.aemeasurable.mk h₀
  let I' := hI_meas.mk I
  have hh₀' : Measurable h₀' := hh₀.aemeasurable.measurable_mk
  have hI' : Measurable I' := hI_meas.measurable_mk
  have hh₀_ae : h₀ =ᵐ[P] h₀' := hh₀.aemeasurable.ae_eq_mk
  have hI_ae : I =ᵐ[P] I' := hI_meas.ae_eq_mk
  have hh₀'_law : HasLaw h₀' (expMeasure 1) P := hh₀.congr hh₀_ae.symm
  have hind' : IndepFun h₀' I' P := hind.congr hh₀_ae hI_ae
  have hI'_nn : 0 ≤ᵐ[P] I' := hI_nn.trans hI_ae.le
  have hset_ae :
      ({ω : Ω | a * (I ω + b) ≤ h₀ ω} : Set Ω) =ᵐ[P] {ω : Ω | a * (I' ω + b) ≤ h₀' ω} := by
    filter_upwards [hh₀_ae, hI_ae] with ω hω₀ hωI
    simp [hω₀, hωI]
  have hint_ae : (fun ω ↦ Real.exp (-(a * I ω))) =ᵐ[P] fun ω ↦ Real.exp (-(a * I' ω)) := by
    filter_upwards [hI_ae] with ω hωI
    simp [hωI]
  rw [measureReal_congr hset_ae, integral_congr_ae hint_ae]
  let μI : Measure ℝ := P.map I'
  have _ : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hI'.aemeasurable).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (h₀' ω, I' ω)) ((expMeasure 1).prod μI) P :=
    hind'.hasLaw_prod hh₀'_law (hasLaw_map hI'.aemeasurable)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | a * (p.2 + b) ≤ p.1}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.mul (measurable_snd.add measurable_const)) measurable_fst
  have hpre : (fun ω ↦ (h₀' ω, I' ω)) ⁻¹' S = {ω | a * (I' ω + b) ≤ h₀' ω} := rfl
  have hμI_nn : ∀ᵐ y ∂μI, 0 ≤ y := (ae_map_iff hI'.aemeasurable measurableSet_Ici).2 hI'_nn
  have hprod_meas : ((expMeasure 1).prod μI) S =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * (y + b)))) ∂μI := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hμI_nn] with y (hy : 0 ≤ y)
    have hsec : (fun x : ℝ ↦ (x, y)) ⁻¹' S = Set.Ici (a * (y + b)) := rfl
    have hayb : 0 ≤ a * (y + b) := mul_nonneg ha (add_nonneg hy hb)
    rw [hsec, ← measure_congr (Ioi_ae_eq_Ici (μ := expMeasure 1) (a := a * (y + b))),
      measure_Ioi_expMeasure one_pos, ite_eq_left hayb, one_mul]
  have hlint_eq : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * (y + b)))) ∂μI =
      ENNReal.ofReal (∫ ω, Real.exp (-(a * (I' ω + b))) ∂P) := by
    have hm_exp : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-(a * (y + b))))) := by
      fun_prop
    rw [lintegral_map hm_exp hI']
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(a * (y + b)))) := by fun_prop
    have hint_ab : Integrable (fun ω ↦ Real.exp (-(a * (I' ω + b)))) P := by
      refine Integrable.of_bound
        (hcont.aestronglyMeasurable.comp_aemeasurable hI'.aemeasurable) 1 ?_
      filter_upwards [hI'_nn] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg ha (add_nonneg hω hb))
    exact (ofReal_integral_eq_lintegral_ofReal hint_ab
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)).symm
  have hreal_eq : P.real {ω | a * (I' ω + b) ≤ h₀' ω} =
      ∫ ω, Real.exp (-(a * (I' ω + b))) ∂P := by
    rw [← hpre, measureReal_def, ← Measure.map_apply (hh₀'.prodMk hI') hS, hpair.map_eq,
      hprod_meas, hlint_eq, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (Real.exp_pos _).le)]
  have hexp_split (ω : Ω) :
      Real.exp (-(a * (I' ω + b))) = Real.exp (-(a * b)) * Real.exp (-(a * I' ω)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp_split] at hreal_eq
  rw [hreal_eq, integral_const_mul]

/-- **Laplace factorization for finite sums of independent nonnegative random variables:**
`∫ ω, exp (-(s * ∑ i, Y i ω)) ∂P = ∏ i, ∫ ω, exp (-(s * Y i ω)) ∂P`. -/
theorem iIndepFun.integral_exp_neg_sum
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y P)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (_hY_nn : ∀ i, 0 ≤ᵐ[P] Y i)
    {s : ℝ} (_hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * ∑ i, Y i ω)) ∂P = ∏ i, ∫ ω, Real.exp (-(s * Y i ω)) ∂P := by
  have hprod_eq : (fun ω ↦ Real.exp (-(s * ∑ i, Y i ω))) =
      fun ω ↦ ∏ i : ι, Real.exp (-(s * Y i ω)) := by
    ext ω
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hprod_eq]
  exact hind.integral_fun_prod_comp hY_meas
    (fun i ↦ (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(s * y))).aestronglyMeasurable)

universe u v

/-- **Canonical product-intensity realization:** for any sigma-finite measure `Λ₁` on `X` and any
probability measure `μ₂` on `E`, there exists a probability space `(Ω, P)` and a Poisson random
measure `M : Ω → Measure (X × E)` with intensity `Λ₁.prod μ₂`. -/
theorem exists_isPoissonRandomMeasure_prod
    {X : Type u} {E : Type v} [MeasurableSpace X] [MeasurableSpace E]
    (Λ₁ : Measure X) [SigmaFinite Λ₁] (μ₂ : Measure E) [IsProbabilityMeasure μ₂] :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure (X × E)),
      IsProbabilityMeasure P ∧ IsPoissonRandomMeasure P M (Λ₁.prod μ₂) :=
  ⟨Measure (X × E), inferInstance, (Λ₁.prod μ₂).poissonLaw, id,
    inferInstance, isPoissonRandomMeasure_poissonLaw (Λ₁.prod μ₂)⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2) × ℝ`: for unit spatial intensity,
path-loss exponent `α = 4`, and unit-rate exponential fading `expMeasure 1`, there exists a
canonical Poisson random measure whose Laplace transform at `s = 1` equals `exp (-(π ^ 2 / 2))`
(strictly in `(0, 1)`). -/
theorem exists_planarPowerLawShotNoise_rayleigh_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonRandomMeasure P M
        ((ENNReal.ofReal 1 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
          (expMeasure 1)) ∧
      ∫ ω, Real.exp (-(1 * (planarPowerLawShotNoise M 4 ω).toReal)) ∂P =
        Real.exp (-(Real.pi ^ 2 / 2)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Λ₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 : ℝ≥0) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨Ω, mΩ, P, M, _, hM⟩ := exists_isPoissonRandomMeasure_prod Λ₁ (expMeasure 1)
  have hM' : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal 1 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod (expMeasure 1)) := by
    simpa [Λ₁] using hM
  refine ⟨Ω, mΩ, P, M, hM', ?_⟩
  have hlap := hM'.integral_exp_neg_planarPowerLawShotNoise_expMeasure
    (lam := 1) (α := 4) (s := 1) zero_le_one (by norm_num) zero_le_one
  dsimp only at hlap
  have hsinc : normalizedSinc (2 / 4 : ℝ) = 2 / Real.pi := by
    rw [show (2 / 4 : ℝ) = 1 / 2 by norm_num, normalizedSinc_of_ne_zero (by norm_num),
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    field_simp
  rw [hlap, hsinc, Real.one_rpow]
  congr 2
  field_simp [Real.pi_pos.ne']

end ProbabilityTheory
