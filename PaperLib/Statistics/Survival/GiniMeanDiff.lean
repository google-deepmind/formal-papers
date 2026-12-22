module

public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar
public import PaperLib.Statistics.Survival.Orderings

/-!
# Copula-Distorted Gini Mean Differences, Classical GMD, and Aging Bounds

This module develops generalized copula-distorted Gini mean differences, classical Gini mean
differences and indices, real-line expectation identities, general dispersive-order comparisons for
continuous survival functionals, and NBU/NWU Gini-index bounds.

## Main declarations

- `ProbabilityTheory.integrableOn_cdf_Iio_of_integrable_id`,
  `ProbabilityTheory.integral_id_eq_integral_survivalFun_sub_cdf`,
  `ProbabilityTheory.integral_sub_eq_integral_survivalFun_Ioi`: real-line expectation identities via
  the survival function and cumulative distribution function.
- `ProbabilityTheory.copulaGiniMeanDiffIntegrand`, `ProbabilityTheory.copulaGiniMeanDiff`,
  `ProbabilityTheory.giniMeanDiff`, `ProbabilityTheory.relGiniMeanDiff`,
  `ProbabilityTheory.giniIndex`, `ProbabilityTheory.copulaGiniIndex`: copula-distorted and
  classical Gini mean differences, relative mean differences, and Gini indices.
- `ProbabilityTheory.integral_abs_sub_eq_copulaGiniMeanDiff`,
  `ProbabilityTheory.integral_abs_sub_prod_self`,
  `ProbabilityTheory.copulaGiniMeanDiff_map_add_left`,
  `ProbabilityTheory.copulaGiniMeanDiff_map_mul_left`,
  `ProbabilityTheory.giniMeanDiff_expMeasure`,
  `ProbabilityTheory.giniMeanDiff_uniformMeasure`: variability-measure properties, expected
  absolute difference representation, and exact exponential and uniform witnesses.
- `ProbabilityTheory.lintegral_comp_survivalFun_le_of_dispersiveLe_of_continuousOn`,
  `ProbabilityTheory.integral_comp_survivalFun_le_of_dispersiveLe_of_continuousOn`,
  `ProbabilityTheory.copulaGiniMeanDiff_le_of_dispersiveLe`: general dispersive-order comparison on
  `ℝ` for continuous nonnegative survival functionals vanishing at the endpoints.
- `ProbabilityTheory.giniMeanDiff_sub_integral`, `ProbabilityTheory.giniIndex_le_half_of_isNBU`,
  `ProbabilityTheory.half_le_giniIndex_of_isNWU`: NBU/NWU Gini-index half-bounds.

## References

* Marco Capaldo, Antonio Di Crescenzo, Franco Pellerey, *Generalized Gini's mean difference
  through distortions and copulas, and related minimizing problems*, arXiv:2307.14307 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Real-line expectation identities -/

section RealLineExpectation

private theorem lintegral_ofReal_cdf_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ s in Set.Iio (0 : ℝ), ENNReal.ofReal (cdf μ s) =
      ∫⁻ x : ℝ, ENNReal.ofReal (max (-x) 0) ∂μ := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun s x ↦ if x ≤ s then 1 else 0
  have hmeas : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Iio (0 : ℝ))) (ν := μ)
    (f := K) hmeas.aemeasurable
  have hlhs : (∫⁻ s in Set.Iio (0 : ℝ), ∫⁻ x : ℝ, K s x ∂μ) =
      ∫⁻ s in Set.Iio (0 : ℝ), ENNReal.ofReal (cdf μ s) := by
    refine setLIntegral_congr_fun measurableSet_Iio fun s _ ↦ ?_
    have hK : (fun x : ℝ ↦ K s x) = (Set.Iic s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; simp [K, Set.indicator_apply]
    rw [hK, lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul,
      (ofReal_cdf μ s).symm]
  have hrhs : (∫⁻ x : ℝ, ∫⁻ s in Set.Iio (0 : ℝ), K s x ∂volume ∂μ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (max (-x) 0) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hK : (fun s : ℝ ↦ K s x) = (Set.Ici x).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext s; simp [K, Set.indicator_apply]
    rw [hK, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.Ici_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ico, zero_sub]
    rcases le_total (-x) 0 with hx | hx
    · rw [max_eq_right hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
    · rw [max_eq_left hx]
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- If a probability measure `μ` on `ℝ` has a finite first moment, then `cdf μ` is integrable on
`(-∞, 0)`. -/
theorem integrableOn_cdf_Iio_of_integrable_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) : IntegrableOn (cdf μ) (Set.Iio (0 : ℝ)) := by
  have hmax : Integrable (fun x : ℝ ↦ max (-x) 0) μ :=
    (hint.neg).sup (integrable_zero _ _ _)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (monotone_cdf μ).measurable.aestronglyMeasurable (ae_of_all _ fun s ↦ cdf_nonneg μ s),
    lintegral_ofReal_cdf_Iio μ]
  exact (lintegral_ofReal_ne_top_iff_integrable hmax.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr hmax

/-- For an integrable probability measure `μ` on `ℝ`,
`∫ s in Iio 0, cdf μ s = ∫ x, max (-x) 0 ∂μ`. -/
theorem integral_cdf_Iio_eq_integral_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    ∫ s in Set.Iio (0 : ℝ), cdf μ s = ∫ x : ℝ, max (-x) 0 ∂μ := by
  have hmax : Integrable (fun x : ℝ ↦ max (-x) 0) μ :=
    (hint.neg).sup (integrable_zero _ _ _)
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Iio (0 : ℝ)))
    (f := cdf μ) (ae_of_all _ fun s ↦ cdf_nonneg μ s)
    (monotone_cdf μ).measurable.aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := μ) (f := fun x : ℝ ↦ max (-x) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) hmax.aestronglyMeasurable
  rw [h1, h2, lintegral_ofReal_cdf_Iio μ]

/-- General expectation identity on `ℝ`: for every integrable probability measure `μ` on `ℝ`,
`∫ x, x ∂μ = (∫ t in Ioi 0, survivalFun μ t) - ∫ t in Iio 0, cdf μ t`. -/
theorem integral_id_eq_integral_survivalFun_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    ∫ x : ℝ, x ∂μ =
      (∫ t in Set.Ioi (0 : ℝ), survivalFun μ t) - ∫ t in Set.Iio (0 : ℝ), cdf μ t := by
  have hpos : Integrable (fun x : ℝ ↦ max x 0) μ := hint.sup (integrable_zero _ _ _)
  have hneg : Integrable (fun x : ℝ ↦ max (-x) 0) μ := (hint.neg).sup (integrable_zero _ _ _)
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), survivalFun μ t = ∫ x : ℝ, max x 0 ∂μ := by
    rw [integral_survivalFun_Ioi_eq_setIntegral_sub hint 0, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp [hx, max_eq_left hx.le]
    · simp [hx, max_eq_right (not_lt.mp hx)]
  have hsplit : (id : ℝ → ℝ) = fun x ↦ max x 0 - max (-x) 0 := by
    ext x; rcases le_total 0 x with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  rw [hIoi, integral_cdf_Iio_eq_integral_max hint, ← integral_sub hpos hneg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ congrFun hsplit x)

/-- Lower-bounded expectation identity: if `μ` is an integrable probability measure on `ℝ` with
`μ (Set.Iio l) = 0`, then `(∫ x, x ∂μ) - l = ∫ t in Set.Ioi l, survivalFun μ t`. -/
theorem integral_sub_eq_integral_survivalFun_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {l : ℝ} (hl : μ (Set.Iio l) = 0) :
    (∫ x : ℝ, x ∂μ) - l = ∫ t in Set.Ioi l, survivalFun μ t := by
  have hsub : (∫ x : ℝ, x ∂μ) - l = ∫ x : ℝ, (x - l) ∂μ := by
    have hl_int : l = ∫ _ : ℝ, l ∂μ := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    calc (∫ x : ℝ, x ∂μ) - l
        = (∫ x : ℝ, x ∂μ) - ∫ _ : ℝ, l ∂μ := by rw [← hl_int]
      _ = ∫ x : ℝ, (x - l) ∂μ := (integral_sub hint (integrable_const l)).symm
  rw [integral_survivalFun_Ioi_eq_setIntegral_sub hint l, hsub,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂μ, l ≤ x := by
    rw [ae_iff]; convert hl using 2; ext x; simp
  filter_upwards [hae] with x hx
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · rw [Set.indicator_of_mem hlt]

end RealLineExpectation

/-! ### Copula-distorted Gini mean difference, classical GMD, and Gini index -/

section CopulaGiniDefs

/-- Integrand `S_μ(t) + S_ν(t) - 2 C(S_μ(t), S_ν(t))` defining `copulaGiniMeanDiff C μ ν`. -/
noncomputable def copulaGiniMeanDiffIntegrand (C : Copula) (μ ν : Measure ℝ) (t : ℝ) : ℝ :=
  survivalFun μ t + survivalFun ν t - 2 * C.cdf (survivalFun μ t) (survivalFun ν t)

/-- Definitional expansion of `copulaGiniMeanDiffIntegrand`. -/
theorem copulaGiniMeanDiffIntegrand_def (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    copulaGiniMeanDiffIntegrand C μ ν t =
      survivalFun μ t + survivalFun ν t - 2 * C.cdf (survivalFun μ t) (survivalFun ν t) := by
  rfl

/-- Pointwise evaluation of `copulaGiniMeanDiffIntegrand`. -/
@[simp, grind =]
theorem copulaGiniMeanDiffIntegrand_apply (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    copulaGiniMeanDiffIntegrand C μ ν t =
      survivalFun μ t + survivalFun ν t - 2 * C.cdf (survivalFun μ t) (survivalFun ν t) := by
  rfl

/-- `copulaGiniMeanDiffIntegrand C μ ν` is Borel measurable for every copula and pair of measures.
-/
@[fun_prop]
theorem measurable_copulaGiniMeanDiffIntegrand (C : Copula) (μ ν : Measure ℝ) :
    Measurable (copulaGiniMeanDiffIntegrand C μ ν) := by
  have hfun : copulaGiniMeanDiffIntegrand C μ ν =
      fun t ↦ survivalFun μ t + survivalFun ν t -
        2 * Function.uncurry C.cdf (survivalFun μ t, survivalFun ν t) :=
    funext fun t ↦ copulaGiniMeanDiffIntegrand_def C μ ν t
  rw [hfun]
  exact ((measurable_survivalFun μ).add (measurable_survivalFun ν)).sub
    (measurable_const.mul (C.continuous_uncurry_cdf.measurable.comp
      ((measurable_survivalFun μ).prodMk (measurable_survivalFun ν))))

private lemma copula_cdf_survivalFun_bounds (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    survivalFun μ t + survivalFun ν t - 1 ≤ C.cdf (survivalFun μ t) (survivalFun ν t) ∧
      C.cdf (survivalFun μ t) (survivalFun ν t) ≤ min (survivalFun μ t) (survivalFun ν t) := by
  rw [C.cdf_def, projIcc_survivalFun, projIcc_survivalFun]
  have hlo : survivalFun μ t + survivalFun ν t - 1 ≤ C (survivalUnit μ t) (survivalUnit ν t) := by
    calc survivalFun μ t + survivalFun ν t - 1
        = (survivalUnit μ t : ℝ) + (survivalUnit ν t : ℝ) - 1 := by
          rw [coe_survivalUnit, coe_survivalUnit]
      _ ≤ max ((survivalUnit μ t : ℝ) + (survivalUnit ν t : ℝ) - 1) 0 := le_max_left _ _
      _ ≤ C (survivalUnit μ t) (survivalUnit ν t) :=
          C.frechetLower_le (survivalUnit μ t) (survivalUnit ν t)
  have hhi : C (survivalUnit μ t) (survivalUnit ν t) ≤ min (survivalFun μ t) (survivalFun ν t) := by
    calc C (survivalUnit μ t) (survivalUnit ν t)
        ≤ min (survivalUnit μ t : ℝ) (survivalUnit ν t : ℝ) :=
          C.le_frechetUpper (survivalUnit μ t) (survivalUnit ν t)
      _ = min (survivalFun μ t) (survivalFun ν t) := by rw [coe_survivalUnit, coe_survivalUnit]
  exact ⟨hlo, hhi⟩

/-- Pointwise nonnegativity of `copulaGiniMeanDiffIntegrand`. -/
theorem copulaGiniMeanDiffIntegrand_nonneg (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    0 ≤ copulaGiniMeanDiffIntegrand C μ ν t := by
  rw [copulaGiniMeanDiffIntegrand_def]
  have hle := (copula_cdf_survivalFun_bounds C μ ν t).2
  linarith [min_le_left (survivalFun μ t) (survivalFun ν t),
    min_le_right (survivalFun μ t) (survivalFun ν t)]

/-- Upper bound on `copulaGiniMeanDiffIntegrand` by `survivalFun μ t + survivalFun ν t`. -/
theorem copulaGiniMeanDiffIntegrand_le_add_survivalFun (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    copulaGiniMeanDiffIntegrand C μ ν t ≤ survivalFun μ t + survivalFun ν t := by
  rw [copulaGiniMeanDiffIntegrand_def, C.cdf_def, projIcc_survivalFun, projIcc_survivalFun]
  linarith [C.nonneg (survivalUnit μ t) (survivalUnit ν t)]

/-- Upper bound on `copulaGiniMeanDiffIntegrand` by `cdf μ t + cdf ν t`. -/
theorem copulaGiniMeanDiffIntegrand_le_add_cdf (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    copulaGiniMeanDiffIntegrand C μ ν t ≤ cdf μ t + cdf ν t := by
  rw [copulaGiniMeanDiffIntegrand_def]
  have hlo := (copula_cdf_survivalFun_bounds C μ ν t).1
  rw [survivalFun_def μ t, survivalFun_def ν t] at hlo ⊢
  linarith

/-- Survival-copula duality form of `copulaGiniMeanDiffIntegrand` in terms of `cdf` and
`C.survival`. -/
theorem copulaGiniMeanDiffIntegrand_eq_cdf (C : Copula) (μ ν : Measure ℝ) (t : ℝ) :
    copulaGiniMeanDiffIntegrand C μ ν t =
      cdf μ t + cdf ν t - 2 * C.survival.cdf (cdf μ t) (cdf ν t) := by
  rw [copulaGiniMeanDiffIntegrand_def, C.cdf_def, projIcc_survivalFun, projIcc_survivalFun,
    C.survival.cdf_def, projIcc_cdf, projIcc_cdf, C.survival_apply,
    ← survivalUnit_eq_symm_cdfUnit, ← survivalUnit_eq_symm_cdfUnit]
  simp only [coe_cdfUnit, survivalFun_def]
  ring

/-- For integrable probability laws `μ` and `ν` on `ℝ`, `copulaGiniMeanDiffIntegrand C μ ν` is
Lebesgue integrable over all of `ℝ` for every bivariate copula `C`. -/
theorem integrable_copulaGiniMeanDiffIntegrand (C : Copula) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (copulaGiniMeanDiffIntegrand C μ ν) := by
  have hmeas : AEStronglyMeasurable (copulaGiniMeanDiffIntegrand C μ ν) volume :=
    (measurable_copulaGiniMeanDiffIntegrand C μ ν).aestronglyMeasurable
  have hIio : IntegrableOn (copulaGiniMeanDiffIntegrand C μ ν) (Set.Iio 0) :=
    ((integrableOn_cdf_Iio_of_integrable_id hμ).add
      (integrableOn_cdf_Iio_of_integrable_id hν)).mono' hmeas.restrict
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (copulaGiniMeanDiffIntegrand_nonneg C μ ν t)]
        exact copulaGiniMeanDiffIntegrand_le_add_cdf C μ ν t)
  have hIci : IntegrableOn (copulaGiniMeanDiffIntegrand C μ ν) (Set.Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact ((integrableOn_survivalFun_Ioi_zero hμ).add
      (integrableOn_survivalFun_Ioi_zero hν)).mono' hmeas.restrict
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (copulaGiniMeanDiffIntegrand_nonneg C μ ν t)]
        exact copulaGiniMeanDiffIntegrand_le_add_survivalFun C μ ν t)
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union hIci

/-- Copula-distorted Gini mean difference of `μ` and `ν` under survival copula `C`:
$$\int_{\mathbb{R}} \bigl(S_\mu(t) + S_\nu(t) - 2 C(S_\mu(t), S_\nu(t))\bigr)\,\mathrm{d}t.$$ -/
noncomputable def copulaGiniMeanDiff (C : Copula) (μ ν : Measure ℝ) : ℝ :=
  ∫ t : ℝ, copulaGiniMeanDiffIntegrand C μ ν t

/-- Definitional expansion of `copulaGiniMeanDiff`. -/
theorem copulaGiniMeanDiff_def (C : Copula) (μ ν : Measure ℝ) :
    copulaGiniMeanDiff C μ ν = ∫ t : ℝ, copulaGiniMeanDiffIntegrand C μ ν t := by
  rfl

/-- Classical Gini mean difference of a real measure `μ`:
`2 * ∫ t, cdf μ t * survivalFun μ t`. -/
noncomputable def giniMeanDiff (μ : Measure ℝ) : ℝ :=
  2 * ∫ t : ℝ, cdf μ t * survivalFun μ t

/-- Definitional expansion of `giniMeanDiff`. -/
theorem giniMeanDiff_def (μ : Measure ℝ) :
    giniMeanDiff μ = 2 * ∫ t : ℝ, cdf μ t * survivalFun μ t := by
  rfl

/-- Relative Gini mean difference `giniMeanDiff μ / ∫ x, x ∂μ`. -/
noncomputable def relGiniMeanDiff (μ : Measure ℝ) : ℝ :=
  giniMeanDiff μ / ∫ x : ℝ, x ∂μ

/-- Definitional expansion of `relGiniMeanDiff`. -/
theorem relGiniMeanDiff_def (μ : Measure ℝ) :
    relGiniMeanDiff μ = giniMeanDiff μ / ∫ x : ℝ, x ∂μ := by
  rfl

/-- Classical Gini index `giniMeanDiff μ / (2 * ∫ x, x ∂μ)`. -/
noncomputable def giniIndex (μ : Measure ℝ) : ℝ :=
  giniMeanDiff μ / (2 * ∫ x : ℝ, x ∂μ)

/-- Definitional expansion of `giniIndex`. -/
theorem giniIndex_def (μ : Measure ℝ) :
    giniIndex μ = giniMeanDiff μ / (2 * ∫ x : ℝ, x ∂μ) := by
  rfl

/-- Relationship `giniIndex μ = relGiniMeanDiff μ / 2`. -/
theorem giniIndex_eq_relGiniMeanDiff_div_two (μ : Measure ℝ) :
    giniIndex μ = relGiniMeanDiff μ / 2 := by
  rw [giniIndex_def, relGiniMeanDiff_def, div_div, mul_comm]

/-- Copula-distorted Gini index `copulaGiniMeanDiff C μ ν / ((∫ x, x ∂μ) + (∫ x, x ∂ν))`. -/
noncomputable def copulaGiniIndex (C : Copula) (μ ν : Measure ℝ) : ℝ :=
  copulaGiniMeanDiff C μ ν / ((∫ x : ℝ, x ∂μ) + ∫ x : ℝ, x ∂ν)

/-- Definitional expansion of `copulaGiniIndex`. -/
theorem copulaGiniIndex_def (C : Copula) (μ ν : Measure ℝ) :
    copulaGiniIndex C μ ν = copulaGiniMeanDiff C μ ν / ((∫ x : ℝ, x ∂μ) + ∫ x : ℝ, x ∂ν) := by
  rfl

/-- Pointwise evaluation of `copulaGiniMeanDiffIntegrand Copula.indep μ ν`. -/
theorem copulaGiniMeanDiffIntegrand_indep (μ ν : Measure ℝ) (t : ℝ) :
    copulaGiniMeanDiffIntegrand Copula.indep μ ν t =
      cdf μ t * survivalFun ν t + survivalFun μ t * cdf ν t := by
  rw [copulaGiniMeanDiffIntegrand_def, Copula.cdf_def, projIcc_survivalFun,
    projIcc_survivalFun, Copula.indep_apply, coe_survivalUnit, coe_survivalUnit,
    survivalFun_def μ t, survivalFun_def ν t]
  ring

/-- Integrability of `t ↦ cdf μ t * survivalFun μ t` for an integrable probability law `μ`. -/
theorem integrable_cdf_mul_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) : Integrable (fun t : ℝ ↦ cdf μ t * survivalFun μ t) := by
  have heq : (fun t : ℝ ↦ cdf μ t * survivalFun μ t) =
      fun t ↦ (2⁻¹ : ℝ) * copulaGiniMeanDiffIntegrand Copula.indep μ μ t := by
    ext t; rw [copulaGiniMeanDiffIntegrand_indep]; ring
  rw [heq]
  exact (integrable_copulaGiniMeanDiffIntegrand Copula.indep hint hint).const_mul _

/-- Under the independence copula and equal marginals, `copulaGiniMeanDiff` coincides with
`giniMeanDiff`. -/
theorem copulaGiniMeanDiff_indep_self (μ : Measure ℝ) :
    copulaGiniMeanDiff Copula.indep μ μ = giniMeanDiff μ := by
  rw [copulaGiniMeanDiff_def, giniMeanDiff_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rw [copulaGiniMeanDiffIntegrand_indep]; ring

private lemma copulaGiniMeanDiffIntegrand_eq_zero_of_lt_lower {C : Copula} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {l t : ℝ} (hμ : μ (Set.Iio l) = 0) (hν : ν (Set.Iio l) = 0) (ht : t < l) :
    copulaGiniMeanDiffIntegrand C μ ν t = 0 := by
  have hSμ : survivalFun μ t = 1 :=
    survivalFun_eq_one_of_measure_Iic_eq_zero (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hμ)
  have hSν : survivalFun ν t = 1 :=
    survivalFun_eq_one_of_measure_Iic_eq_zero (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hν)
  rw [copulaGiniMeanDiffIntegrand_def, hSμ, hSν, C.cdf_of_mem_Icc ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩, (show (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : unitInterval) = 1 from rfl),
    C.one_one]
  ring

private lemma copulaGiniMeanDiffIntegrand_eq_zero_of_upper_lt {C : Copula} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r t : ℝ}
    (hμ : μ (Set.Ioi r) = 0) (hν : ν (Set.Ioi r) = 0) (ht : r < t) :
    copulaGiniMeanDiffIntegrand C μ ν t = 0 := by
  have hSμ : survivalFun μ t = 0 := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      measure_mono_null (Set.Ioi_subset_Ioi ht.le) hμ, ENNReal.toReal_zero]
  have hSν : survivalFun ν t = 0 := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      measure_mono_null (Set.Ioi_subset_Ioi ht.le) hν, ENNReal.toReal_zero]
  rw [copulaGiniMeanDiffIntegrand_def, hSμ, hSν, C.cdf_of_nonpos_left le_rfl 0]; ring

/-- When `μ` and `ν` assign zero mass to `(-∞, l)`, `copulaGiniMeanDiff C μ ν` reduces to a set
integral over `(l, ∞)`. -/
theorem copulaGiniMeanDiff_eq_setIntegral_Ioi_of_measure_Iio_eq_zero (C : Copula) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {l : ℝ} (hμ : μ (Set.Iio l) = 0) (hν : ν (Set.Iio l) = 0) :
    copulaGiniMeanDiff C μ ν = ∫ t in Set.Ioi l, copulaGiniMeanDiffIntegrand C μ ν t := by
  rw [copulaGiniMeanDiff_def]
  have hzero : ∀ t ∉ Set.Ioi l, t ≠ l → copulaGiniMeanDiffIntegrand C μ ν t = 0 :=
    fun t ht hne ↦ copulaGiniMeanDiffIntegrand_eq_zero_of_lt_lower hμ hν
      (lt_of_le_of_ne (not_lt.mp ht) hne)
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton l).ae_notMem volume] with t hne
  by_cases ht : t ∈ Set.Ioi l
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, hzero t ht hne]

/-- When `μ` and `ν` assign zero mass outside `[l, r]`, `copulaGiniMeanDiff C μ ν` reduces to a set
integral over `(l, r)`. -/
theorem copulaGiniMeanDiff_eq_setIntegral_Ioo_of_measure_eq_zero (C : Copula) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {l r : ℝ}
    (hμl : μ (Set.Iio l) = 0) (hνl : ν (Set.Iio l) = 0)
    (hμr : μ (Set.Ioi r) = 0) (hνr : ν (Set.Ioi r) = 0) :
    copulaGiniMeanDiff C μ ν = ∫ t in Set.Ioo l r, copulaGiniMeanDiffIntegrand C μ ν t := by
  rw [copulaGiniMeanDiff_def, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton l).ae_notMem volume,
    (Set.countable_singleton r).ae_notMem volume] with t hnl hnr
  by_cases hlt : t ∈ Set.Ioo l r
  · rw [Set.indicator_of_mem hlt]
  · rw [Set.indicator_of_notMem hlt]
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hlt
    rcases hlt with htl | hrt
    · exact copulaGiniMeanDiffIntegrand_eq_zero_of_lt_lower hμl hνl (lt_of_le_of_ne htl hnl)
    · exact copulaGiniMeanDiffIntegrand_eq_zero_of_upper_lt hμr hνr
        (lt_of_le_of_ne hrt (Ne.symm hnr))

/-- When `μ (Set.Iio l) = 0`, `giniMeanDiff μ` equals
`2 * ∫ t in Ioi l, cdf μ t * survivalFun μ t`. -/
theorem giniMeanDiff_eq_setIntegral_Ioi_of_measure_Iio_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {l : ℝ} (hμ : μ (Set.Iio l) = 0) :
    giniMeanDiff μ = 2 * ∫ t in Set.Ioi l, cdf μ t * survivalFun μ t := by
  rw [← copulaGiniMeanDiff_indep_self,
    copulaGiniMeanDiff_eq_setIntegral_Ioi_of_measure_Iio_eq_zero Copula.indep hμ hμ,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [copulaGiniMeanDiffIntegrand_indep]; ring

end CopulaGiniDefs

/-! ### Variability-measure properties, `E|X - Y|`, and concrete witnesses -/

section CopulaGiniProperties

/-- Nonnegativity of `copulaGiniMeanDiff`. -/
theorem copulaGiniMeanDiff_nonneg (C : Copula) (μ ν : Measure ℝ) :
    0 ≤ copulaGiniMeanDiff C μ ν := by
  rw [copulaGiniMeanDiff_def]
  exact integral_nonneg (copulaGiniMeanDiffIntegrand_nonneg C μ ν)

/-- Nonnegativity of `giniMeanDiff`. -/
theorem giniMeanDiff_nonneg (μ : Measure ℝ) : 0 ≤ giniMeanDiff μ := by
  rw [← copulaGiniMeanDiff_indep_self]; exact copulaGiniMeanDiff_nonneg Copula.indep μ μ

/-- `copulaGiniMeanDiff` vanishes for equal Dirac point masses. -/
theorem copulaGiniMeanDiff_dirac (C : Copula) (a : ℝ) :
    copulaGiniMeanDiff C (Measure.dirac a) (Measure.dirac a) = 0 := by
  rw [copulaGiniMeanDiff_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with t
  rw [Pi.zero_apply, copulaGiniMeanDiffIntegrand_def, survivalFun_dirac]
  split_ifs with h
  · rw [C.cdf_of_mem_Icc ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
      (show (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : unitInterval) = 1 from rfl), C.one_one]; ring
  · rw [C.cdf_of_nonpos_left le_rfl 0]; ring

/-- `giniMeanDiff` vanishes for every Dirac point mass. -/
theorem giniMeanDiff_dirac (a : ℝ) : giniMeanDiff (Measure.dirac a) = 0 := by
  rw [← copulaGiniMeanDiff_indep_self]; exact copulaGiniMeanDiff_dirac Copula.indep a

/-- Antitonicity of `copulaGiniMeanDiff` in the concordance order on `Copula`. -/
theorem copulaGiniMeanDiff_antitone_copula {C₁ C₂ : Copula} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ)
    (hν : Integrable id ν) (hC : C₁ ≤ C₂) :
    copulaGiniMeanDiff C₂ μ ν ≤ copulaGiniMeanDiff C₁ μ ν := by
  rw [copulaGiniMeanDiff_def, copulaGiniMeanDiff_def]
  refine integral_mono (integrable_copulaGiniMeanDiffIntegrand C₂ hμ hν)
    (integrable_copulaGiniMeanDiffIntegrand C₁ hμ hν) fun t ↦ ?_
  rw [copulaGiniMeanDiffIntegrand_def, copulaGiniMeanDiffIntegrand_def,
    C₁.cdf_def, C₂.cdf_def, projIcc_survivalFun, projIcc_survivalFun]
  linarith [Copula.le_def.mp hC (survivalUnit μ t) (survivalUnit ν t)]

/-- Symmetry of `copulaGiniMeanDiff` under swapping marginals and transposing the copula. -/
theorem copulaGiniMeanDiff_swap (C : Copula) (μ ν : Measure ℝ) :
    copulaGiniMeanDiff C.swap ν μ = copulaGiniMeanDiff C μ ν := by
  rw [copulaGiniMeanDiff_def, copulaGiniMeanDiff_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rw [copulaGiniMeanDiffIntegrand_def, copulaGiniMeanDiffIntegrand_def, C.swap.cdf_def,
    C.cdf_def, projIcc_survivalFun, projIcc_survivalFun, C.swap_apply]
  ring

private lemma survivalFun_map_add_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ t : ℝ) :
    survivalFun (μ.map (δ + ·)) t = survivalFun μ (t - δ) := by
  have hm : Measurable (fun x : ℝ ↦ δ + x) := measurable_const.add measurable_id
  let _ : IsProbabilityMeasure (μ.map (δ + ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply hm measurableSet_Ioi]
  congr 2; ext x; simp only [Set.mem_preimage, Set.mem_Ioi]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Translation invariance of `copulaGiniMeanDiff` under shifting both laws by `δ`. -/
theorem copulaGiniMeanDiff_map_add_left (C : Copula) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (δ : ℝ) :
    copulaGiniMeanDiff C (μ.map (δ + ·)) (ν.map (δ + ·)) = copulaGiniMeanDiff C μ ν := by
  rw [copulaGiniMeanDiff_def, copulaGiniMeanDiff_def,
    ← integral_sub_right_eq_self (copulaGiniMeanDiffIntegrand C μ ν) δ]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [copulaGiniMeanDiffIntegrand_def, copulaGiniMeanDiffIntegrand_def,
    survivalFun_map_add_left μ δ t, survivalFun_map_add_left ν δ t]

/-- Translation invariance of `giniMeanDiff` under shifting by `δ`. -/
theorem giniMeanDiff_map_add_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) :
    giniMeanDiff (μ.map (δ + ·)) = giniMeanDiff μ := by
  rw [← copulaGiniMeanDiff_indep_self, ← copulaGiniMeanDiff_indep_self]
  exact copulaGiniMeanDiff_map_add_left Copula.indep μ μ δ

private lemma survivalFun_map_mul_left (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    survivalFun (μ.map (δ * ·)) t = survivalFun μ (t / δ) := by
  have hm : Measurable (fun x : ℝ ↦ δ * x) := measurable_const.mul measurable_id
  let _ : IsProbabilityMeasure (μ.map (δ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply hm measurableSet_Ioi]
  congr 2; ext x; simp [div_lt_iff₀' hδ]

/-- Positive homogeneity of `copulaGiniMeanDiff` under positive scaling `δ > 0`. -/
theorem copulaGiniMeanDiff_map_mul_left (C : Copula) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    copulaGiniMeanDiff C (μ.map (δ * ·)) (ν.map (δ * ·)) = δ * copulaGiniMeanDiff C μ ν := by
  rw [copulaGiniMeanDiff_def, copulaGiniMeanDiff_def]
  have heq : copulaGiniMeanDiffIntegrand C (μ.map (δ * ·)) (ν.map (δ * ·)) =
      fun t ↦ copulaGiniMeanDiffIntegrand C μ ν (t / δ) := by
    ext t; rw [copulaGiniMeanDiffIntegrand_def, copulaGiniMeanDiffIntegrand_def,
      survivalFun_map_mul_left μ hδ t, survivalFun_map_mul_left ν hδ t]
  rw [heq, Measure.integral_comp_div (copulaGiniMeanDiffIntegrand C μ ν) δ, abs_of_pos hδ,
    smul_eq_mul]

/-- Positive homogeneity of `giniMeanDiff` under positive scaling `δ > 0`. -/
theorem giniMeanDiff_map_mul_left (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    giniMeanDiff (μ.map (δ * ·)) = δ * giniMeanDiff μ := by
  rw [← copulaGiniMeanDiff_indep_self, ← copulaGiniMeanDiff_indep_self]
  exact copulaGiniMeanDiff_map_mul_left Copula.indep μ μ hδ

/-- General Fubini identity for `∫ p, |p.1 - p.2| ∂π` in terms of marginal survival functions and
`jointSurvival π`. -/
theorem integral_abs_sub_eq_integral_jointSurvival (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂π =
      ∫ t : ℝ, (survivalFun π.fst t + survivalFun π.snd t - 2 * jointSurvival π t t) := by
  let K : (ℝ × ℝ) → ℝ → ℝ≥0∞ := fun p t ↦
    (if p.2 ≤ t ∧ t < p.1 then 1 else 0) + (if p.1 ≤ t ∧ t < p.2 then 1 else 0)
  have hmeas_K : Measurable (uncurry K) := by
    have h1 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.2 ≤ q.2 ∧ q.2 < q.1.1} :=
      (measurableSet_le measurable_fst.snd measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst.fst)
    have h2 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ q.2 ∧ q.2 < q.1.2} :=
      (measurableSet_le measurable_fst.fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst.snd)
    exact (Measurable.ite h1 measurable_const measurable_const).add
      (Measurable.ite h2 measurable_const measurable_const)
  have hswap := lintegral_lintegral_swap (μ := π) (ν := volume) (f := K) hmeas_K.aemeasurable
  have hlhs : (∫⁻ p : ℝ × ℝ, ∫⁻ t : ℝ, K p t ∂volume ∂π) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |p.1 - p.2| ∂π := by
    refine lintegral_congr fun p ↦ ?_
    have hK : (fun t : ℝ ↦ K p t) = fun t ↦
        (Set.Ico p.2 p.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t +
          (Set.Ico p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      ext t; dsimp only [K]; simp [Set.indicator_apply]
    rw [hK, lintegral_add_left (measurable_const.indicator measurableSet_Ico),
      lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Ico,
      setLIntegral_const, setLIntegral_const, one_mul, one_mul, Real.volume_Ico, Real.volume_Ico]
    rcases le_total p.1 p.2 with hp | hp
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hp), zero_add, abs_of_nonpos (sub_nonpos.mpr hp),
        neg_sub]
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hp), add_zero, abs_of_nonneg (sub_nonneg.mpr hp)]
  have hjle : ∀ t : ℝ,
      jointSurvival π t t ≤ survivalFun π.fst t ∧ jointSurvival π t t ≤ survivalFun π.snd t :=
    fun t ↦ by
      simp only [jointSurvival_def, survivalFun_eq_measureReal_Ioi, measureReal_def,
        Measure.fst_apply measurableSet_Ioi, Measure.snd_apply measurableSet_Ioi]
      exact ⟨ENNReal.toReal_mono (measure_ne_top π _) (measure_mono fun _ h ↦ h.1),
        ENNReal.toReal_mono (measure_ne_top π _) (measure_mono fun _ h ↦ h.2)⟩
  have hrhs : (∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, K p t ∂π) =
      ∫⁻ t : ℝ, ENNReal.ofReal (survivalFun π.fst t + survivalFun π.snd t -
        2 * jointSurvival π t t) := by
    refine lintegral_congr fun t ↦ ?_
    let A : Set (ℝ × ℝ) := {p | p.2 ≤ t ∧ t < p.1}
    let B : Set (ℝ × ℝ) := {p | p.1 ≤ t ∧ t < p.2}
    let J : Set (ℝ × ℝ) := Set.Ioi t ×ˢ Set.Ioi t
    have hA_m : MeasurableSet A :=
      (measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hB_m : MeasurableSet B :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd)
    have hJ_m : MeasurableSet J := measurableSet_Ioi.prod measurableSet_Ioi
    have hK : (fun p : ℝ × ℝ ↦ K p t) = fun p ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
      ext p; dsimp only [K]; simp [A, B, Set.indicator_apply]
    have hπA : π A = ENNReal.ofReal (survivalFun π.fst t - jointSurvival π t t) := by
      have hU : A ∪ J = Prod.fst ⁻¹' Set.Ioi t := by
        ext ⟨x, y⟩; simp only [A, J, mem_union, mem_ofPred_eq, mem_prod, mem_Ioi, mem_preimage]
        exact ⟨fun h ↦ h.elim And.right And.left, fun hx ↦
          (le_or_gt y t).imp (fun hy ↦ ⟨hy, hx⟩) (fun hy ↦ ⟨hx, hy⟩)⟩
      have hd : Disjoint A J := Set.disjoint_left.mpr fun _ ha hj ↦ hj.2.not_ge ha.1
      have hsum := measure_union (μ := π) hd hJ_m
      rw [hU, ← Measure.fst_apply measurableSet_Ioi] at hsum
      have hadd := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top π _) (measure_ne_top π _)] at hadd
      have hreal : π.real A = survivalFun π.fst t - jointSurvival π t t := by
        rw [measureReal_def, survivalFun_eq_measureReal_Ioi, jointSurvival_def, measureReal_def,
          measureReal_def]
        linarith [hadd]
      rw [← ofReal_measureReal (s := A), hreal]
    have hπB : π B = ENNReal.ofReal (survivalFun π.snd t - jointSurvival π t t) := by
      have hU : B ∪ J = Prod.snd ⁻¹' Set.Ioi t := by
        ext ⟨x, y⟩; simp only [B, J, mem_union, mem_ofPred_eq, mem_prod, mem_Ioi, mem_preimage]
        exact ⟨fun h ↦ h.elim And.right And.right, fun hy ↦
          (le_or_gt x t).imp (fun hx ↦ ⟨hx, hy⟩) (fun hx ↦ ⟨hx, hy⟩)⟩
      have hd : Disjoint B J := Set.disjoint_left.mpr fun _ hb hj ↦ hj.1.not_ge hb.1
      have hsum := measure_union (μ := π) hd hJ_m
      rw [hU, ← Measure.snd_apply measurableSet_Ioi] at hsum
      have hadd := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top π _) (measure_ne_top π _)] at hadd
      have hreal : π.real B = survivalFun π.snd t - jointSurvival π t t := by
        rw [measureReal_def, survivalFun_eq_measureReal_Ioi, jointSurvival_def, measureReal_def,
          measureReal_def]
        linarith [hadd]
      rw [← ofReal_measureReal (s := B), hreal]
    rw [hK, lintegral_add_left (measurable_const.indicator hA_m),
      lintegral_indicator hA_m, lintegral_indicator hB_m, setLIntegral_const, setLIntegral_const,
      one_mul, one_mul, hπA, hπB,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (hjle t).1) (sub_nonneg.mpr (hjle t).2)]
    congr 1; ring
  have hmeas_lhs : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) π :=
    ((continuous_abs.measurable).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hmeas_rhs : AEStronglyMeasurable
      (fun t : ℝ ↦ survivalFun π.fst t + survivalFun π.snd t - 2 * jointSurvival π t t) volume := by
    have hmJ : Measurable fun t : ℝ ↦ jointSurvival π t t := by
      refine (show Antitone fun t : ℝ ↦ jointSurvival π t t from fun a b hab ↦ ?_).measurable
      simp only [jointSurvival_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top π _)
        (measure_mono (Set.prod_mono (Set.Ioi_subset_Ioi hab) (Set.Ioi_subset_Ioi hab)))
    exact ((measurable_survivalFun π.fst).add (measurable_survivalFun π.snd)).sub
      (measurable_const.mul hmJ) |>.aestronglyMeasurable
  have hnn_rhs : ∀ t : ℝ, 0 ≤ survivalFun π.fst t + survivalFun π.snd t - 2 * jointSurvival π t t :=
    fun t ↦ by linarith [(hjle t).1, (hjle t).2]
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      (ae_of_all _ fun _ ↦ abs_nonneg _) hmeas_lhs,
    integral_eq_lintegral_of_nonneg_ae
      (f := fun t : ℝ ↦ survivalFun π.fst t + survivalFun π.snd t - 2 * jointSurvival π t t)
      (ae_of_all _ hnn_rhs) hmeas_rhs,
    ← hlhs, hswap, hrhs]

/-- Expected absolute difference representation `∫ p, |p.1 - p.2| ∂π` as
`copulaGiniMeanDiff C π.fst π.snd` for any coupling `π` with joint survival represented by `C`. -/
theorem integral_abs_sub_eq_copulaGiniMeanDiff (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    {C : Copula}
    (hC : ∀ x y : ℝ, jointSurvival π x y = C.cdf (survivalFun π.fst x) (survivalFun π.snd y)) :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂π = copulaGiniMeanDiff C π.fst π.snd := by
  rw [integral_abs_sub_eq_integral_jointSurvival π, copulaGiniMeanDiff_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; rw [copulaGiniMeanDiffIntegrand_def, hC t t])

/-- Expected absolute difference representation for an atomless-marginal joint law `π` via its
canonical `survivalCopula π`. -/
theorem integral_abs_sub_eq_survivalCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂π = copulaGiniMeanDiff (survivalCopula π) π.fst π.snd :=
  integral_abs_sub_eq_copulaGiniMeanDiff π (jointSurvival_eq_survivalCopula_cdf π)

/-- Expected absolute difference representation for independent probability laws `μ` and `ν`. -/
theorem integral_abs_sub_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod ν) = copulaGiniMeanDiff Copula.indep μ ν := by
  have hC : ∀ x y : ℝ, jointSurvival (μ.prod ν) x y =
      Copula.indep.cdf (survivalFun (μ.prod ν).fst x) (survivalFun (μ.prod ν).snd y) := by
    intro x y
    rw [Measure.fst_prod, Measure.snd_prod, jointSurvival_prod, Copula.cdf_def,
      projIcc_survivalFun, projIcc_survivalFun, Copula.indep_apply, coe_survivalUnit,
      coe_survivalUnit, survivalFun_def μ x, survivalFun_def ν y]
  rw [integral_abs_sub_eq_copulaGiniMeanDiff (μ.prod ν) hC, Measure.fst_prod, Measure.snd_prod]

/-- Classical representation `∫ p, |p.1 - p.2| ∂(μ.prod μ) = giniMeanDiff μ`. -/
theorem integral_abs_sub_prod_self (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) = giniMeanDiff μ := by
  rw [integral_abs_sub_prod μ μ, copulaGiniMeanDiff_indep_self]

/-- Closed-form Gini mean difference of `expMeasure r`: `r⁻¹` for `0 < r`. -/
theorem giniMeanDiff_expMeasure {r : ℝ} (hr : 0 < r) :
    giniMeanDiff (expMeasure r) = r⁻¹ := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hexp0 : expMeasure r (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)
  rw [giniMeanDiff_eq_setIntegral_Ioi_of_measure_Iio_eq_zero hexp0, ← integral_const_mul]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), 2 * (cdf (expMeasure r) t * survivalFun (expMeasure r) t) =
      ∫ t in Set.Ioi (0 : ℝ), (2 * Real.exp (-r * t) - 2 * Real.exp (-(2 * r) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hS : survivalFun (expMeasure r) t = Real.exp (-r * t) :=
      survivalFun_expMeasure_of_nonneg hr ht.le
    have hF : cdf (expMeasure r) t = 1 - Real.exp (-r * t) := by
      have hdef := survivalFun_def (expMeasure r) t
      linarith
    have h2 : Real.exp (-r * t) * Real.exp (-r * t) = Real.exp (-(2 * r) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hS, hF]
    linarith [show 2 * ((1 - Real.exp (-r * t)) * Real.exp (-r * t)) =
      2 * Real.exp (-r * t) - 2 * (Real.exp (-r * t) * Real.exp (-r * t)) by ring]
  have hE : ∀ {a : ℝ}, 0 < a → ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := fun {a} ha ↦ by
    let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
    have ha0 : expMeasure a (Set.Iio 0) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        ((TauCeti.Probability.ae_pos_expMeasure a).mono fun _ hx hlt ↦ hx.not_gt hlt)
    have hint : Integrable id (expMeasure a) :=
      (TauCeti.Probability.integrable_pow_expMeasure ha 1).congr (ae_of_all _ fun x ↦ pow_one x)
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t)
        = ∫ t in Set.Ioi (0 : ℝ), survivalFun (expMeasure a) t :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
            (survivalFun_expMeasure_of_nonneg ha ht.le).symm
      _ = ∫ x : ℝ, x ∂expMeasure a := integral_survivalFun_Ioi_zero_eq_integral ha0 hint
      _ = a⁻¹ := TauCeti.Probability.integral_id_expMeasure ha
  have hi1 : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-r * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -r) (by linarith) 0).const_mul _
  have hi2 : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(2 * r) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * r)) (by linarith) 0).const_mul _
  rw [hcongr, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hE hr, hE (by linarith)]
  field_simp; ring

/-- Relative Gini mean difference of `expMeasure r` equals `1` for `0 < r`. -/
theorem relGiniMeanDiff_expMeasure {r : ℝ} (hr : 0 < r) :
    relGiniMeanDiff (expMeasure r) = 1 := by
  rw [relGiniMeanDiff_def, giniMeanDiff_expMeasure hr,
    TauCeti.Probability.integral_id_expMeasure hr, div_self (inv_pos.mpr hr).ne']

/-- Gini index of `expMeasure r` equals `1 / 2` for `0 < r`. -/
theorem giniIndex_expMeasure {r : ℝ} (hr : 0 < r) :
    giniIndex (expMeasure r) = 1 / 2 := by
  rw [giniIndex_eq_relGiniMeanDiff_div_two, relGiniMeanDiff_expMeasure hr]

/-- Closed-form Gini mean difference of `uniformMeasure a b`: `(b - a) / 3` for `a < b`. -/
theorem giniMeanDiff_uniformMeasure {a b : ℝ} (hab : a < b) :
    giniMeanDiff (TauCeti.Probability.uniformMeasure a b) = (b - a) / 3 := by
  let μ := TauCeti.Probability.uniformMeasure a b
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hμl : μ (Set.Iio a) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio hab hab.le]; simp
  have hμr : μ (Set.Ioi b) = 0 := by
    rw [← compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic,
      ← ofReal_cdf μ b, TauCeti.Probability.cdf_uniformMeasure hab,
      ite_eq_right (not_le.mpr hab), ite_eq_left le_rfl, ENNReal.ofReal_one]
  rw [← copulaGiniMeanDiff_indep_self,
    copulaGiniMeanDiff_eq_setIntegral_Ioo_of_measure_eq_zero Copula.indep hμl hμl hμr hμr]
  have hcongr : ∫ t in Set.Ioo a b, copulaGiniMeanDiffIntegrand Copula.indep μ μ t =
      ∫ t in a..b, (2 * ((t - a) / (b - a)) * ((b - t) / (b - a))) := by
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [copulaGiniMeanDiffIntegrand_indep, TauCeti.Probability.cdf_uniformMeasure hab,
      survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hab,
      ite_eq_right (not_le.mpr ht.1), ite_eq_right (not_le.mpr ht.2)]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have h1 : 1 - (t - a) / (b - a) = (b - t) / (b - a) := by field_simp; ring
    rw [h1]; ring
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (-(x - a) ^ 3 / 3 + (b - a) * (x - a) ^ 2 / 2) *
        (2 / (b - a) ^ 2)) (2 * ((t - a) / (b - a)) * ((b - t) / (b - a))) t := fun t _ ↦ by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have h1 := ((hasDerivAt_id t).sub_const a).pow 3
    have h2 := ((hasDerivAt_id t).sub_const a).pow 2
    have hd := (((h1.neg.div_const 3).add ((h2.const_mul (b - a)).div_const 2)).mul_const
      (2 / (b - a) ^ 2))
    refine hd.congr_deriv ?_
    simp only [id_eq]
    field_simp; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp; ring

/-- Gini index of `uniformMeasure a b`: `(b - a) / (3 * (a + b))` for `a < b`. -/
theorem giniIndex_uniformMeasure {a b : ℝ} (hab : a < b) :
    giniIndex (TauCeti.Probability.uniformMeasure a b) = (b - a) / (3 * (a + b)) := by
  rw [giniIndex_def, giniMeanDiff_uniformMeasure hab,
    TauCeti.Probability.integral_id_uniformMeasure hab]
  field_simp

end CopulaGiniProperties

/-! ### General continuous dispersive-order comparison on `ℝ` -/

section GeneralDispersiveComparison

private theorem tendsto_quantile_nhdsGT_upperQuantile_g (μ : Measure ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : Tendsto μ.quantile (𝓝[>] p) (𝓝 (μ.upperQuantile p)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hp1] with r hr
    exact ha.trans_le (Measure.upperQuantile_le_quantile μ hp hr.1 hr.2)
  · filter_upwards [Ioo_mem_nhdsGT hp1,
      (Measure.continuousWithinAt_Ioi_upperQuantile μ hp).eventually (eventually_lt_nhds hb)]
      with r hr hrb
    exact (Measure.quantile_le_upperQuantile μ (hp.trans hr.1) hr.2).trans_lt hrb

private theorem upperQuantile_sub_le_of_dispersiveLe_g {μ ν : Measure ℝ} (hdisp : DispersiveLe μ ν)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    μ.quantile q - μ.upperQuantile p ≤ ν.quantile q - ν.upperQuantile p := by
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (tendsto_quantile_nhdsGT_upperQuantile_g μ hp (hpq.trans hq)))
    (tendsto_const_nhds.sub (tendsto_quantile_nhdsGT_upperQuantile_g ν hp (hpq.trans hq))) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with r hr
  exact dispersiveLe_iff.mp hdisp (hp.trans hr.1) hr.2 hq

private theorem volume_preimage_cdf_Ioo (η : Measure ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    volume ((cdf η) ⁻¹' Set.Ioo p q) = ENNReal.ofReal (η.quantile q - η.upperQuantile p) := by
  have hsub1 : Set.Ioo (η.upperQuantile p) (η.quantile q) ⊆ (cdf η) ⁻¹' Set.Ioo p q :=
    fun _ ht ↦ ⟨Measure.lt_cdf_of_upperQuantile_lt η (hpq.trans hq) ht.1,
      (Measure.lt_quantile_iff η (hp.trans hpq) hq).mp ht.2⟩
  have hsub2 : (cdf η) ⁻¹' Set.Ioo p q ⊆ Set.Icc (η.upperQuantile p) (η.quantile q) :=
    fun _ ht ↦ ⟨Measure.upperQuantile_le_of_lt_cdf η hp ht.1,
      ((Measure.lt_quantile_iff η (hp.trans hpq) hq).mpr ht.2).le⟩
  exact le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))

private lemma open_component_eq_Ioo {S : Set ℝ} {δ : ℝ} (hS_open : IsOpen S) (hS_ne : S.Nonempty)
    (hS_ord : S.OrdConnected) (hS_sub : S ⊆ Set.Icc δ (1 - δ)) :
    δ ≤ sInf S ∧ sInf S < sSup S ∧ sSup S ≤ 1 - δ ∧ S = Set.Ioo (sInf S) (sSup S) := by
  have hbddB : BddBelow S := ⟨δ, fun _ h ↦ (hS_sub h).1⟩
  have hbddA : BddAbove S := ⟨1 - δ, fun _ h ↦ (hS_sub h).2⟩
  have hS_eq : S = Set.Ioo (sInf S) (sSup S) := by
    ext s; constructor
    · intro hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open s hs
      have h1 : s - ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      have h2 : s + ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      exact ⟨(csInf_le hbddB h1).trans_lt (by linarith),
        (by linarith : s < s + ε / 2).trans_le (le_csSup hbddA h2)⟩
    · rintro ⟨has, hsb⟩
      obtain ⟨u, huS, hus⟩ := exists_lt_of_csInf_lt hS_ne has
      obtain ⟨v, hvS, hsv⟩ := exists_lt_of_lt_csSup hS_ne hsb
      exact hS_ord.out huS hvS ⟨hus.le, hsv.le⟩
  have ha0 : δ ≤ sInf S := le_csInf hS_ne fun _ hx ↦ (hS_sub hx).1
  have hb1 : sSup S ≤ 1 - δ := csSup_le hS_ne fun _ hx ↦ (hS_sub hx).2
  obtain ⟨u, hu⟩ := hS_ne
  have hab : sInf S < sSup S := by rw [hS_eq] at hu; exact hu.1.trans hu.2
  exact ⟨ha0, hab, hb1, hS_eq⟩

/-- General dispersive-order comparison on `ℝ` (`ℝ≥0∞` form): for any real measures
`μ` and `ν` satisfying `DispersiveLe μ ν`, and any function `g : ℝ → ℝ` continuous and nonnegative
on `[0, 1]` with `g 0 = 0` and `g 1 = 0`,
$$\int_{\mathbb{R}} g(S_\mu(t))\,\mathrm{d}t \le \int_{\mathbb{R}} g(S_\nu(t))\,\mathrm{d}t$$
in `ℝ≥0∞`, without support-endpoint, atomlessness, or concavity hypotheses. -/
theorem lintegral_comp_survivalFun_le_of_dispersiveLe_of_continuousOn
    {μ ν : Measure ℝ} (hdisp : DispersiveLe μ ν) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g s)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∫⁻ t : ℝ, ENNReal.ofReal (g (survivalFun μ t)) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (g (survivalFun ν t)) := by
  let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 1 zero_le_one s)
  have hgExt_cont : Continuous gExt :=
    hcont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 1 zero_le_one s).property
  have hmeas_g : ∀ η : Measure ℝ, AEMeasurable (fun t ↦ g (survivalFun η t)) volume := fun η ↦ by
    have heq : (fun t ↦ g (survivalFun η t)) = fun t ↦ gExt (survivalFun η t) := funext fun t ↦ by
      dsimp only [gExt]
      rw [Set.projIcc_of_mem zero_le_one ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩]
    rw [heq]
    exact (hgExt_cont.measurable.comp (measurable_survivalFun η)).aemeasurable
  have hnn_g : ∀ η : Measure ℝ, 0 ≤ᵐ[volume] fun t ↦ g (survivalFun η t) := fun η ↦
    ae_of_all _ fun t ↦ hnonneg _ ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩
  rw [lintegral_eq_lintegral_meas_lt volume (hnn_g μ) (hmeas_g μ),
    lintegral_eq_lintegral_meas_lt volume (hnn_g ν) (hmeas_g ν)]
  have hanti_ν : Antitone fun y : ℝ ↦ volume {t : ℝ | y < g (survivalFun ν t)} :=
    fun _ _ h ↦ measure_mono fun _ ht ↦ h.trans_lt ht
  refine setLIntegral_mono_ae hanti_ν.measurable.aemeasurable
    (ae_of_all _ fun y (hy : 0 < y) ↦ ?_)
  let V : Set ℝ := {u ∈ Set.Ioo (0 : ℝ) 1 | y < g (1 - u)}
  have hpre : ∀ η : Measure ℝ, {t : ℝ | y < g (survivalFun η t)} = (cdf η) ⁻¹' V := fun η ↦ by
    ext t; simp only [mem_ofPred_eq, mem_preimage, V, mem_Ioo]
    constructor
    · intro hgt
      have h0 : cdf η t ≠ 0 := fun h ↦ by
        have hS : survivalFun η t = 1 := by rw [survivalFun_def, h, sub_zero]
        rw [hS, hg1] at hgt; linarith
      have h1 : cdf η t ≠ 1 := fun h ↦ by
        have hS : survivalFun η t = 0 := by rw [survivalFun_def, h, sub_self]
        rw [hS, hg0] at hgt; linarith
      rw [survivalFun_def] at hgt
      exact ⟨⟨(cdf_nonneg η t).lt_of_ne' h0, (cdf_le_one η t).lt_of_ne h1⟩, hgt⟩
    · rintro ⟨_, hgt⟩; rwa [survivalFun_def]
  have hV_open : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun u hu ↦ ?_
    have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.1.2, sub_lt_self 1 hu.1.1⟩
    have hc : ContinuousAt (fun v : ℝ ↦ g (1 - v)) u :=
      ((hcont (1 - u) (Set.Ioo_subset_Icc_self h1u)).continuousAt
        (Icc_mem_nhds h1u.1 h1u.2)).comp ((continuousAt_const.sub continuousAt_id))
    filter_upwards [Ioo_mem_nhds hu.1.1 hu.1.2, hc.eventually (eventually_gt_nhds hu.2)]
      with _ hv hgt
    exact ⟨hv, hgt⟩
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousWithinAt_iff.mp
    (hcont 1 ⟨zero_le_one, le_rfl⟩) (y / 2) (half_pos hy)
  obtain ⟨δ₀, hδ₀, hbd₀⟩ := Metric.continuousWithinAt_iff.mp
    (hcont 0 ⟨le_rfl, zero_le_one⟩) (y / 2) (half_pos hy)
  let δ : ℝ := min (min δ₀ δ₁) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by norm_num)
  have hV_sub : V ⊆ Set.Icc δ (1 - δ) := fun u hu ↦ by
    have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.1.2.le, sub_le_self 1 hu.1.1.le⟩
    refine ⟨le_of_not_gt fun hlt ↦ ?_, le_of_not_gt fun hgt ↦ ?_⟩
    · have hdist : dist (1 - u) 1 < δ₁ := by
        rw [Real.dist_eq, show (1 - u) - 1 = -u by ring, abs_neg, abs_of_pos hu.1.1]
        exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hb := hbd₁ h1u hdist
      rw [Real.dist_eq, hg1, sub_zero, abs_lt] at hb; linarith [hu.2]
    · have hdist : dist (1 - u) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hu.1.2)]
        exact (by linarith : 1 - u < δ).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hb := hbd₀ h1u hdist
      rw [Real.dist_eq, hg0, sub_zero, abs_lt] at hb; linarith [hu.2]
  let 𝒜 : Set (Set ℝ) := {S : Set ℝ | ∃ u ∈ V, S = connectedComponentIn V u}
  have h𝒜_count : 𝒜.Countable := by
    let f : {q : ℚ // (q : ℝ) ∈ V} → Set ℝ := fun q ↦ connectedComponentIn V q.val
    refine (Set.countable_range f).mono fun S hS ↦ ?_
    rcases hS with ⟨u, hu, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open.connectedComponentIn u
      (mem_connectedComponentIn hu)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : u < u + ε)
    have hq_mem : (q : ℝ) ∈ connectedComponentIn V u :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
    exact ⟨⟨q, connectedComponentIn_subset V u hq_mem⟩, (connectedComponentIn_eq hq_mem).symm⟩
  have h𝒜_disj : 𝒜.PairwiseDisjoint id := by
    rintro S₁ ⟨u₁, _, rfl⟩ S₂ ⟨u₂, _, rfl⟩ hne
    dsimp only [Function.onFun, id_eq]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne_int
    obtain ⟨z, hz1, hz2⟩ := Set.ne_empty_iff_nonempty.mp hne_int
    exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
  have h𝒜_union : V = ⋃ S ∈ 𝒜, S := by
    ext u; constructor
    · intro hu; exact mem_biUnion ⟨u, hu, rfl⟩ (mem_connectedComponentIn hu)
    · intro hu; rcases mem_iUnion₂.mp hu with ⟨S, ⟨v, _, rfl⟩, huv⟩
      exact connectedComponentIn_subset V v huv
  have hvol_sum : ∀ η : Measure ℝ,
      volume ((cdf η) ⁻¹' V) = ∑' S : 𝒜, volume ((cdf η) ⁻¹' S.val) := fun η ↦ by
    have hmeas_pre : ∀ S ∈ 𝒜, MeasurableSet ((cdf η) ⁻¹' S) := by
      rintro S ⟨u, _, rfl⟩
      exact hV_open.connectedComponentIn.measurableSet.preimage (monotone_cdf η).measurable
    rw [h𝒜_union, Set.preimage_iUnion₂]
    exact measure_biUnion h𝒜_count
      (fun S₁ h₁ S₂ h₂ hne ↦ (h𝒜_disj h₁ h₂ hne).preimage (cdf η)) hmeas_pre
  rw [hpre μ, hpre ν, hvol_sum μ, hvol_sum ν]
  refine tsum_le_tsum fun S ↦ ?_
  rcases S.property with ⟨u, hu, hSu⟩
  have hS_open : IsOpen S.val := hSu ▸ hV_open.connectedComponentIn
  have hS_ne : S.val.Nonempty := ⟨u, hSu ▸ mem_connectedComponentIn hu⟩
  have hS_ord : S.val.OrdConnected := isPreconnected_iff_ordConnected.mp
    (hSu ▸ isPreconnected_connectedComponentIn)
  have hS_sub : S.val ⊆ Set.Icc δ (1 - δ) := fun v hv ↦ hV_sub
    (connectedComponentIn_subset V u (hSu ▸ hv))
  obtain ⟨ha, hab, hb, hIoo⟩ := open_component_eq_Ioo hS_open hS_ne hS_ord hS_sub
  have ha0 : 0 < sInf S.val := hδ_pos.trans_le ha
  have hb1 : sSup S.val < 1 := hb.trans_lt (by linarith)
  rw [hIoo, volume_preimage_cdf_Ioo μ ha0 hab hb1, volume_preimage_cdf_Ioo ν ha0 hab hb1]
  exact ENNReal.ofReal_le_ofReal (upperQuantile_sub_le_of_dispersiveLe_g hdisp ha0 hab hb1)

/-- General dispersive-order comparison on `ℝ` (Bochner form): for real measures
`μ` and `ν` with `DispersiveLe μ ν`, any function `g : ℝ → ℝ` continuous and nonnegative on `[0, 1]`
with `g 0 = g 1 = 0`, and `Integrable (fun t ↦ g (survivalFun ν t))`,
$$\int_{\mathbb{R}} g(S_\mu(t))\,\mathrm{d}t \le \int_{\mathbb{R}} g(S_\nu(t))\,\mathrm{d}t.$$ -/
theorem integral_comp_survivalFun_le_of_dispersiveLe_of_continuousOn
    {μ ν : Measure ℝ} (hdisp : DispersiveLe μ ν) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g s)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hν_int : Integrable (fun t : ℝ ↦ g (survivalFun ν t))) :
    ∫ t : ℝ, g (survivalFun μ t) ≤ ∫ t : ℝ, g (survivalFun ν t) := by
  let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 1 zero_le_one s)
  have hgExt_cont : Continuous gExt :=
    hcont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 1 zero_le_one s).property
  have hmeas : ∀ η : Measure ℝ, AEStronglyMeasurable (fun t ↦ g (survivalFun η t)) volume :=
    fun η ↦ by
      have heq : (fun t ↦ g (survivalFun η t)) = fun t ↦ gExt (survivalFun η t) := funext fun t ↦ by
        dsimp only [gExt]
        rw [Set.projIcc_of_mem zero_le_one ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩]
      rw [heq]
      exact (hgExt_cont.measurable.comp (measurable_survivalFun η)).aestronglyMeasurable
  have hnn : ∀ η : Measure ℝ, 0 ≤ᵐ[volume] fun t ↦ g (survivalFun η t) := fun η ↦
    ae_of_all _ fun t ↦ hnonneg _ ⟨survivalFun_nonneg η t, survivalFun_le_one η t⟩
  have hν_ne_top : (∫⁻ t : ℝ, ENNReal.ofReal (g (survivalFun ν t))) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas ν) (hnn ν)).mpr hν_int
  rw [integral_eq_lintegral_of_nonneg_ae (hnn μ) (hmeas μ),
    integral_eq_lintegral_of_nonneg_ae (hnn ν) (hmeas ν)]
  exact ENNReal.toReal_mono hν_ne_top
    (lintegral_comp_survivalFun_le_of_dispersiveLe_of_continuousOn hdisp hcont hnonneg hg0 hg1)

/-- Dispersive-order consistency of `copulaGiniMeanDiff` on equal marginals: if
`DispersiveLe μ ν` and `ν` has finite first moment, then
`copulaGiniMeanDiff C μ μ ≤ copulaGiniMeanDiff C ν ν`. -/
theorem copulaGiniMeanDiff_le_of_dispersiveLe (C : Copula) {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hdisp : DispersiveLe μ ν) (hν : Integrable id ν) :
    copulaGiniMeanDiff C μ μ ≤ copulaGiniMeanDiff C ν ν := by
  let g : ℝ → ℝ := fun s ↦ 2 * s - 2 * C.cdf s s
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (C.continuous_uncurry_cdf.comp
        (continuous_id.prodMk continuous_id)))).continuousOn
  have hg_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g s := fun s hs ↦ by
    dsimp only [g]
    rw [C.cdf_of_mem_Icc hs hs]
    linarith [C.le_frechetUpper ⟨s, hs⟩ ⟨s, hs⟩, min_self s]
  have hg0 : g 0 = 0 := by simp [g, C.cdf_of_nonpos_left le_rfl 0]
  have hg1 : g 1 = 0 := by
    dsimp only [g]
    rw [C.cdf_of_mem_Icc ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
      (show (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : unitInterval) = 1 from rfl), C.one_one]; ring
  have hrewrite : ∀ η : Measure ℝ,
      copulaGiniMeanDiffIntegrand C η η = fun t ↦ g (survivalFun η t) := fun η ↦ by
    ext t; dsimp only [g]; rw [copulaGiniMeanDiffIntegrand_def]; ring
  rw [copulaGiniMeanDiff_def, copulaGiniMeanDiff_def, hrewrite μ, hrewrite ν]
  exact integral_comp_survivalFun_le_of_dispersiveLe_of_continuousOn hdisp hg_cont hg_nn hg0 hg1
    (by rw [← hrewrite ν]; exact integrable_copulaGiniMeanDiffIntegrand C hν hν)

end GeneralDispersiveComparison

/-! ### NBU and NWU Gini-index bounds -/

section NbuNwuGini

private lemma integrableOn_survivalFun_two_mul_Ioi_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    IntegrableOn (fun t : ℝ ↦ survivalFun μ (2 * t)) (Set.Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (survivalFun μ) 0 two_pos).mpr
    (by simpa [mul_zero] using integrableOn_survivalFun_Ioi_zero hint)

private lemma integrableOn_survivalFun_sq_Ioi_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    IntegrableOn (fun t : ℝ ↦ survivalFun μ t ^ 2) (Set.Ioi 0) :=
  (integrableOn_survivalFun_Ioi_zero hint).mono'
    ((measurable_survivalFun μ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      have h0 := survivalFun_nonneg μ t; have h1 := survivalFun_le_one μ t
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      nlinarith)

/-- Rescaled tail-expectation identity: `2 * ∫ t in Ioi 0, survivalFun μ (2 * t) = ∫ x, x ∂μ`.
-/
theorem two_mul_integral_survivalFun_two_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    2 * ∫ t in Set.Ioi (0 : ℝ), survivalFun μ (2 * t) = ∫ x : ℝ, x ∂μ := by
  have hcomp := integral_comp_mul_left_Ioi' (survivalFun μ) (0 : ℝ) two_pos
  rw [mul_zero, smul_eq_mul, integral_survivalFun_Ioi_zero_eq_integral h0 hint] at hcomp
  exact hcomp

/-- Exact comparison identity on `[0, ∞)`:
`giniMeanDiff μ - ∫ x, x ∂μ = 2 * ∫ t in Ioi 0, (survivalFun μ (2 * t) - survivalFun μ t ^ 2)`.
-/
theorem giniMeanDiff_sub_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    giniMeanDiff μ - ∫ x : ℝ, x ∂μ =
      2 * ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ (2 * t) - survivalFun μ t ^ 2) := by
  rw [giniMeanDiff_eq_setIntegral_Ioi_of_measure_Iio_eq_zero h0]
  have hS := integrableOn_survivalFun_Ioi_zero hint
  have hS2 := integrableOn_survivalFun_sq_Ioi_zero hint
  have hS2m := integrableOn_survivalFun_two_mul_Ioi_zero hint
  have hrew : ∫ t in Set.Ioi (0 : ℝ), cdf μ t * survivalFun μ t =
      ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ t - survivalFun μ t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [survivalFun_def]; ring
  rw [hrew, integral_sub hS hS2, integral_survivalFun_Ioi_zero_eq_integral h0 hint,
    integral_sub hS2m hS2, mul_sub, mul_sub, two_mul_integral_survivalFun_two_mul h0 hint]
  ring

/-- Symmetry relation
`∫ t in Ioi 0, survivalFun μ t * (2 * survivalFun μ t - 1) = (∫ x, x ∂μ) - giniMeanDiff μ`. -/
theorem integral_survivalFun_mul_two_mul_sub_one_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    ∫ t in Set.Ioi (0 : ℝ), survivalFun μ t * (2 * survivalFun μ t - 1) =
      (∫ x : ℝ, x ∂μ) - giniMeanDiff μ := by
  rw [giniMeanDiff_eq_setIntegral_Ioi_of_measure_Iio_eq_zero h0,
    ← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
  have hS := integrableOn_survivalFun_Ioi_zero hint
  have hS2 := integrableOn_survivalFun_sq_Ioi_zero hint
  have h1 : ∫ t in Set.Ioi (0 : ℝ), survivalFun μ t * (2 * survivalFun μ t - 1) =
      ∫ t in Set.Ioi (0 : ℝ), (2 * survivalFun μ t ^ 2 - survivalFun μ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; ring
  have h2 : ∫ t in Set.Ioi (0 : ℝ), cdf μ t * survivalFun μ t =
      ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ t - survivalFun μ t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [survivalFun_def]; ring
  rw [h1, h2, integral_sub (hS2.const_mul 2) hS, integral_const_mul, integral_sub hS hS2]
  ring

/-- Every integrable NBU probability law on `[0, ∞)` satisfies `giniMeanDiff μ ≤ ∫ x, x ∂μ`. -/
theorem giniMeanDiff_le_integral_of_isNBU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNBU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    giniMeanDiff μ ≤ ∫ x : ℝ, x ∂μ := by
  have hsub := giniMeanDiff_sub_integral h0 hint
  have hle : ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ (2 * t) - survivalFun μ t ^ 2) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun t ht ↦ ?_
    have hnbu := survivalFun_add_le μ ht.le ht.le
    rw [← two_mul, ← sq] at hnbu
    exact sub_nonpos.mpr hnbu
  linarith

/-- Every integrable NBU probability law on `[0, ∞)` satisfies `giniIndex μ ≤ 1 / 2`. -/
theorem giniIndex_le_half_of_isNBU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNBU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    giniIndex μ ≤ 1 / 2 := by
  have hmean_nn : 0 ≤ ∫ x : ℝ, x ∂μ := by
    rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ survivalFun_nonneg μ t
  rcases hmean_nn.eq_or_lt with hzero | hpos
  · rw [giniIndex_def, ← hzero, mul_zero, div_zero]; norm_num
  · rw [giniIndex_def, div_le_div_iff₀ (mul_pos two_pos hpos) two_pos]
    linarith [giniMeanDiff_le_integral_of_isNBU h0 hint]

/-- Every integrable NWU probability law on `[0, ∞)` satisfies `∫ x, x ∂μ ≤ giniMeanDiff μ`. -/
theorem integral_le_giniMeanDiff_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNWU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    ∫ x : ℝ, x ∂μ ≤ giniMeanDiff μ := by
  have hsub := giniMeanDiff_sub_integral h0 hint
  have hge : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), (survivalFun μ (2 * t) - survivalFun μ t ^ 2) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have hnwu := survivalFun_mul_le_add μ ht.le ht.le
    rw [← two_mul, ← sq] at hnwu
    exact sub_nonneg.mpr hnwu
  linarith

/-- Every integrable NWU probability law on `[0, ∞)` with positive mean satisfies
`1 / 2 ≤ giniIndex μ`. -/
theorem half_le_giniIndex_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNWU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hpos : 0 < ∫ x : ℝ, x ∂μ) :
    1 / 2 ≤ giniIndex μ := by
  rw [giniIndex_def, div_le_div_iff₀ two_pos (mul_pos two_pos hpos)]
  linarith [integral_le_giniMeanDiff_of_isNWU h0 hint]

/-- Equivalence `giniIndex μ ≤ 1 / 2 ↔ giniMeanDiff μ ≤ ∫ x, x ∂μ` when `0 < ∫ x, x ∂μ`. -/
theorem giniIndex_le_half_iff_giniMeanDiff_le_integral {μ : Measure ℝ}
    (hpos : 0 < ∫ x : ℝ, x ∂μ) : giniIndex μ ≤ 1 / 2 ↔ giniMeanDiff μ ≤ ∫ x : ℝ, x ∂μ := by
  rw [giniIndex_def, div_le_div_iff₀ (mul_pos two_pos hpos) two_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence `1 / 2 ≤ giniIndex μ ↔ ∫ x, x ∂μ ≤ giniMeanDiff μ` when `0 < ∫ x, x ∂μ`. -/
theorem half_le_giniIndex_iff_integral_le_giniMeanDiff {μ : Measure ℝ}
    (hpos : 0 < ∫ x : ℝ, x ∂μ) : 1 / 2 ≤ giniIndex μ ↔ ∫ x : ℝ, x ∂μ ≤ giniMeanDiff μ := by
  rw [giniIndex_def, div_le_div_iff₀ two_pos (mul_pos two_pos hpos)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end NbuNwuGini

end ProbabilityTheory
