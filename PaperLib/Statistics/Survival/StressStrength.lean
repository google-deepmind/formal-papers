module

public import PaperLib.Probability.Cdf.Distortion
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stress--Strength Reliability, Lehmann Power Families, and Spacing Estimators

Single-component and multicomponent stress--strength reliability functionals
(`stressStrengthMeasure` and `multicomponentStressStrength`), their Lebesgue--Stieltjes integral
representations, closed-form evaluations under Lehmann proportional-reversed-hazard power models,
and Cheng--Amin maximum product of spacings (`cdfSpacing`, `productOfSpacings`,
`logProductOfSpacings`) with AM--GM bounds and strict log-concavity / unique maximization on
power-distorted families. All results hold under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.stressStrengthMeasure`, `ProbabilityTheory.multicomponentStressStrength`:
  single-component reliability $P(Y < X)$ and $c$-out-of-$k$ multicomponent reliability
  $P(\#\{l : Y < X_l\} \ge c)$ on product Borel measures over `ℝ`.
- `ProbabilityTheory.stressStrengthMeasure_eq_integral_cdf`,
  `ProbabilityTheory.stressStrengthMeasure_eq_integral_mul_cdf`,
  `ProbabilityTheory.stressStrengthMeasure_lehmann_power`: CDF integral formula, density integral
  formula, and closed form $\gamma_1 / (\gamma_1 + \gamma_2)$ for power-distorted CDFs.
- `ProbabilityTheory.multicomponentStressStrength_eq_sum_integral`,
  `ProbabilityTheory.multicomponentStressStrength_one_eq`,
  `ProbabilityTheory.multicomponentStressStrength_lehmann_power`: binomial tail expansion,
  series-system simplification, and alternating binomial closed form under Lehmann power laws.
- `ProbabilityTheory.cdfSpacing`, `ProbabilityTheory.productOfSpacings`,
  `ProbabilityTheory.logProductOfSpacings`: probability spacings of an ordered sample,
  geometric-mean spacing objective, and average log-spacing objective.
- `ProbabilityTheory.sum_cdfSpacing_eq_one`, `ProbabilityTheory.productOfSpacings_le_inv_succ`,
  `ProbabilityTheory.strictConcaveOn_logProductOfSpacings_pow`,
  `ProbabilityTheory.existsUnique_isMaxOn_logProductOfSpacings_pow`: unit-sum partition,
  AM--GM upper bound $(n + 1)^{-1}$, strict concavity in $\gamma > 0$, and unique interior
  maximizer with vanishing derivative for power-distorted models $F(t) = t^\gamma$.

## References

* P Gauthami, V M Chacko, *On a new PGDUS transformed model using Inverse Weibull distribution*,
  arXiv:2504.12307 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stress--strength reliability definitions and basic bounds -/

section StressStrengthDefs

/-- Single-component stress--strength reliability $R = (\mu_1 \otimes \mu_2)(\{(x, y) : y < x\})$
for strength distribution $\mu_1$ and stress distribution $\mu_2$ on `ℝ`. -/
noncomputable def stressStrengthMeasure (μ₁ μ₂ : Measure ℝ) : ℝ :=
  (μ₁.prod μ₂).real {p : ℝ × ℝ | p.2 < p.1}

/-- Definitional expansion of `stressStrengthMeasure`. -/
theorem stressStrengthMeasure_def (μ₁ μ₂ : Measure ℝ) :
    stressStrengthMeasure μ₁ μ₂ = (μ₁.prod μ₂).real {p : ℝ × ℝ | p.2 < p.1} := (rfl)

/-- Pointwise evaluation of `stressStrengthMeasure`. -/
@[simp, grind =]
theorem stressStrengthMeasure_apply (μ₁ μ₂ : Measure ℝ) :
    stressStrengthMeasure μ₁ μ₂ = (μ₁.prod μ₂).real {p : ℝ × ℝ | p.2 < p.1} := (rfl)

/-- Stress--strength reliability is always nonnegative. -/
theorem stressStrengthMeasure_nonneg (μ₁ μ₂ : Measure ℝ) : 0 ≤ stressStrengthMeasure μ₁ μ₂ :=
  measureReal_nonneg

/-- For probability distributions $\mu_1, \mu_2$, `stressStrengthMeasure μ₁ μ₂ ≤ 1`. -/
theorem stressStrengthMeasure_le_one (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] : stressStrengthMeasure μ₁ μ₂ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Stress--strength reliability vanishes when the strength measure is zero. -/
theorem stressStrengthMeasure_zero_left (μ₂ : Measure ℝ) : stressStrengthMeasure 0 μ₂ = 0 := by
  simp [stressStrengthMeasure_apply]

/-- Stress--strength reliability vanishes when the stress measure is zero. -/
theorem stressStrengthMeasure_zero_right (μ₁ : Measure ℝ) : stressStrengthMeasure μ₁ 0 = 0 := by
  simp [stressStrengthMeasure_apply]

/-- Multicomponent $c$-out-of-$k$ stress--strength reliability
$R_{c, k} = (\mu_1^{\otimes k} \otimes \mu_2)(\{(x, y) : c \le \#\{l : y < x_l\}\})$
for i.i.d. component strengths $\mu_1$ and common stress $\mu_2$. -/
noncomputable def multicomponentStressStrength (c k : ℕ) (μ₁ μ₂ : Measure ℝ) : ℝ :=
  ((MeasureTheory.Measure.pi fun _ : Fin k ↦ μ₁).prod μ₂).real
    {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card}

/-- Definitional expansion of `multicomponentStressStrength`. -/
theorem multicomponentStressStrength_def (c k : ℕ) (μ₁ μ₂ : Measure ℝ) :
    multicomponentStressStrength c k μ₁ μ₂ =
      ((MeasureTheory.Measure.pi fun _ : Fin k ↦ μ₁).prod μ₂).real
        {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card} := (rfl)

/-- Pointwise evaluation of `multicomponentStressStrength`. -/
@[simp, grind =]
theorem multicomponentStressStrength_apply (c k : ℕ) (μ₁ μ₂ : Measure ℝ) :
    multicomponentStressStrength c k μ₁ μ₂ =
      ((MeasureTheory.Measure.pi fun _ : Fin k ↦ μ₁).prod μ₂).real
        {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card} := (rfl)

/-- Multicomponent stress--strength reliability is always nonnegative. -/
theorem multicomponentStressStrength_nonneg (c k : ℕ) (μ₁ μ₂ : Measure ℝ) :
    0 ≤ multicomponentStressStrength c k μ₁ μ₂ :=
  measureReal_nonneg

/-- For probability distributions $\mu_1, \mu_2$, `multicomponentStressStrength c k μ₁ μ₂ ≤ 1`. -/
theorem multicomponentStressStrength_le_one (c k : ℕ) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    multicomponentStressStrength c k μ₁ μ₂ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- When `c = 0`, every configuration has at least `0` surviving components, so
`multicomponentStressStrength 0 k μ₁ μ₂ = 1`. -/
theorem multicomponentStressStrength_zero_left (k : ℕ) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    multicomponentStressStrength 0 k μ₁ μ₂ = 1 := by
  rw [multicomponentStressStrength_apply]
  have huniv : {p : (Fin k → ℝ) × ℝ | 0 ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card} =
      Set.univ := by ext p; simp
  rw [huniv, probReal_univ]

/-- When `k < c`, no $k$-component system can have $c$ surviving components, so
`multicomponentStressStrength c k μ₁ μ₂ = 0`. -/
theorem multicomponentStressStrength_of_lt {c k : ℕ} (hck : k < c) (μ₁ μ₂ : Measure ℝ) :
    multicomponentStressStrength c k μ₁ μ₂ = 0 := by
  rw [multicomponentStressStrength_apply]
  have hemp : {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card} = ∅ := by
    ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt ((Finset.card_filter_le _ _).trans_eq (by simp)) hck
  rw [hemp, measureReal_empty]

end StressStrengthDefs

/-! ### 2. Integral representations and Lehmann proportional-reversed-hazard closed forms -/

section StressStrengthIntegrals

private lemma measurableSet_snd_lt_fst : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
  measurableSet_lt measurable_snd measurable_fst

private lemma measurable_measureReal_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable fun t : ℝ ↦ μ.real (Set.Iio t) :=
  Monotone.measurable fun _ _ hst ↦ measureReal_mono (Set.Iio_subset_Iio hst)

private lemma integrable_measureReal_Iio (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] : Integrable (fun t : ℝ ↦ μ₂.real (Set.Iio t)) μ₁ :=
  (integrable_const (1 : ℝ)).mono' (measurable_measureReal_Iio μ₂).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- General Tonelli representation `stressStrengthMeasure μ₁ μ₂ = ∫ t, μ₂.real (Set.Iio t) ∂μ₁` for
arbitrary real probability measures `μ₁` and `μ₂`. -/
theorem stressStrengthMeasure_eq_integral_measureReal_Iio (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    stressStrengthMeasure μ₁ μ₂ = ∫ t, μ₂.real (Set.Iio t) ∂μ₁ := by
  rw [stressStrengthMeasure_apply, measureReal_def, Measure.prod_apply measurableSet_snd_lt_fst]
  have hpre : ∀ t : ℝ, Prod.mk t ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = Set.Iio t := fun _ ↦ rfl
  simp_rw [hpre]
  have hlin : (∫⁻ t, μ₂ (Set.Iio t) ∂μ₁) =
      ∫⁻ t, ENNReal.ofReal (μ₂.real (Set.Iio t)) ∂μ₁ := by
    refine lintegral_congr fun t ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal (integrable_measureReal_Iio μ₁ μ₂)
    (ae_of_all _ fun _ ↦ measureReal_nonneg), ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Cumulative distribution integral formula
`stressStrengthMeasure μ₁ μ₂ = ∫ t, cdf μ₂ t ∂μ₁` when `μ₂` is an atomless probability measure
(`NullSingletonClass μ₂`). -/
theorem stressStrengthMeasure_eq_integral_cdf (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂] :
    stressStrengthMeasure μ₁ μ₂ = ∫ t, cdf μ₂ t ∂μ₁ := by
  rw [stressStrengthMeasure_eq_integral_measureReal_Iio]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hunion : Set.Iic t = Set.Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
  have hsing : μ₂.real {t} = 0 := by rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  dsimp only
  rw [cdf_eq_real, hunion,
    measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl t)) (measurableSet_singleton t),
    hsing, add_zero]

/-- Lebesgue-density integral formula `stressStrengthMeasure μ₁ μ₂ = ∫ t, f₁ t * cdf μ₂ t` when
`μ₁` has nonnegative `AEMeasurable` density `f₁` and `μ₂` is atomless. -/
theorem stressStrengthMeasure_eq_integral_mul_cdf (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂] {f₁ : ℝ → ℝ}
    (hμ₁ : μ₁ = volume.withDensity fun t ↦ ENNReal.ofReal (f₁ t))
    (hfm : AEMeasurable f₁) (hnn : 0 ≤ᵐ[volume] f₁) :
    stressStrengthMeasure μ₁ μ₂ = ∫ t, f₁ t * cdf μ₂ t := by
  rw [stressStrengthMeasure_eq_integral_cdf, hμ₁]
  have hdens : (fun t ↦ ENNReal.ofReal (f₁ t)) =ᵐ[volume]
      fun t ↦ ((Real.toNNReal (f₁ t) : ℝ≥0) : ℝ≥0∞) :=
    hnn.mono fun t ht ↦ by dsimp only; rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ht]
  rw [withDensity_congr_ae hdens, integral_withDensity_eq_integral_smul₀ hfm.real_toNNReal]
  refine integral_congr_ae (hnn.mono fun t ht ↦ ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ ht]

private lemma intervalIntegrable_rpow_sub_one {γ : ℝ} (hγ : 0 < γ) (b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ γ * u ^ (γ - 1)) volume 0 b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).const_mul γ

private lemma integral_rpow_sub_one {γ : ℝ} (hγ : 0 < γ) (b : ℝ) :
    ∫ u in (0 : ℝ)..b, γ * u ^ (γ - 1) = b ^ γ := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < γ - 1)),
    sub_add_cancel, Real.zero_rpow hγ.ne', sub_zero, mul_div_cancel₀ _ hγ.ne']

private lemma ae_Iic_eq_preimage_cdf_Iic (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] (x : ℝ) :
    (Set.Iic x : Set ℝ) =ᵐ[μ₀] {t : ℝ | cdf μ₀ t ≤ cdf μ₀ x} := by
  have hnull : μ₀ {t : ℝ | cdf μ₀ t = cdf μ₀ x} = 0 := by
    have hmap : Measure.map (cdf μ₀) μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) :=
      Measure.cdf_map_eq_volume_restrict μ₀
    have hpre : (cdf μ₀) ⁻¹' {cdf μ₀ x} = {t : ℝ | cdf μ₀ t = cdf μ₀ x} := rfl
    rw [← hpre, ← Measure.map_apply (monotone_cdf μ₀).measurable (measurableSet_singleton _), hmap,
      Measure.restrict_apply (measurableSet_singleton _),
      measure_mono_null Set.inter_subset_left Real.volume_singleton]
  have hae : ∀ᵐ t ∂μ₀, (t ∈ Set.Iic x) = (t ∈ {t : ℝ | cdf μ₀ t ≤ cdf μ₀ x}) := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    simp only [mem_ofPred_eq, eq_iff_iff] at ht
    by_cases htx : t ≤ x
    · exact absurd ⟨fun _ ↦ monotone_cdf μ₀ htx, fun _ ↦ htx⟩ ht
    · have hle : cdf μ₀ t ≤ cdf μ₀ x := by
        by_contra hnot
        exact ht ⟨fun htx' ↦ absurd htx' htx, fun hle' ↦ absurd hle' hnot⟩
      exact le_antisymm hle (monotone_cdf μ₀ (le_of_not_ge htx))
  exact Filter.eventuallyEqSet_iff'.mpr hae

private lemma eq_withDensity_rpow_of_cdf_eq {μ₀ μ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (hcdf : ∀ t, cdf μ t = cdf μ₀ t ^ γ) :
    μ = μ₀.withDensity fun t ↦ ENNReal.ofReal (γ * cdf μ₀ t ^ (γ - 1)) := by
  let g : ℝ → ℝ := fun u ↦ γ * u ^ (γ - 1)
  let ν : Measure ℝ := μ₀.withDensity fun t ↦ ENNReal.ofReal (g (cdf μ₀ t))
  have hg_meas : Measurable g := (measurable_id.pow_const (γ - 1)).const_mul γ
  have hcdf_meas : Measurable (cdf μ₀) := (monotone_cdf μ₀).measurable
  have hmap : Measure.map (cdf μ₀) μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.cdf_map_eq_volume_restrict μ₀
  have hset : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ u in Set.Icc (0 : ℝ) 1,
        (Set.Iic c).indicator (fun u ↦ ENNReal.ofReal (g u)) u = ENNReal.ofReal (c ^ γ) := by
    intro c hc
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic c = Set.Icc 0 c := by
      ext u; simp only [mem_inter_iff, mem_Icc, mem_Iic]; constructor
      · rintro ⟨⟨hu0, _⟩, huc⟩; exact ⟨hu0, huc⟩
      · rintro ⟨hu0, huc⟩; exact ⟨⟨hu0, huc.trans hc.2⟩, huc⟩
    have hnn : ∀ᵐ u ∂volume.restrict (Set.Ioc 0 c), 0 ≤ g u :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        mul_nonneg hγ.le (Real.rpow_nonneg hu.1.le _)
    rw [setLIntegral_indicator measurableSet_Iic, inter_comm, hinter,
      setLIntegral_congr Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.1).mp
          (intervalIntegrable_rpow_sub_one hγ c)) hnn,
      ← intervalIntegral.integral_of_le hc.1, integral_rpow_sub_one hγ c]
  have hν_Iic : ∀ x : ℝ, ν (Set.Iic x) = ENNReal.ofReal (cdf μ₀ x ^ γ) := by
    intro x
    have hmem : cdf μ₀ x ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩
    have hpull : ∀ t : ℝ,
        (((cdf μ₀) ⁻¹' Set.Iic (cdf μ₀ x)).indicator (fun t ↦ ENNReal.ofReal (g (cdf μ₀ t)))) t =
          ((Set.Iic (cdf μ₀ x)).indicator (fun u ↦ ENNReal.ofReal (g u))) (cdf μ₀ t) := fun t ↦ by
      by_cases ht : cdf μ₀ t ≤ cdf μ₀ x <;> simp [ht]
    have hpre_eq : {t : ℝ | cdf μ₀ t ≤ cdf μ₀ x} = (cdf μ₀) ⁻¹' Set.Iic (cdf μ₀ x) := rfl
    have hwd : ν (Set.Iic x) = ∫⁻ t in Set.Iic x, ENNReal.ofReal (g (cdf μ₀ t)) ∂μ₀ :=
      withDensity_apply _ measurableSet_Iic
    rw [hwd, setLIntegral_congr (ae_Iic_eq_preimage_cdf_Iic μ₀ x), hpre_eq,
      ← lintegral_indicator (hcdf_meas measurableSet_Iic) (fun t ↦ ENNReal.ofReal (g (cdf μ₀ t))),
      lintegral_congr hpull,
      ← lintegral_map (hg_meas.ennreal_ofReal.indicator measurableSet_Iic) hcdf_meas,
      hmap, hset (cdf μ₀ x) hmem]
  have hν_univ : ν Set.univ = 1 := by
    have hpull : ∀ t : ℝ, ENNReal.ofReal (g (cdf μ₀ t)) =
        ((Set.Iic (1 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (g u))) (cdf μ₀ t) := fun t ↦ by
      simp [cdf_le_one μ₀ t]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_congr hpull,
      ← lintegral_map (hg_meas.ennreal_ofReal.indicator measurableSet_Iic) hcdf_meas,
      hmap, hset 1 ⟨zero_le_one, le_rfl⟩, Real.one_rpow, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  refine ((Measure.cdf_eq_iff ν μ).mp (StieltjesFunction.ext fun x ↦ ?_)).symm
  rw [cdf_eq_real, measureReal_def, hν_Iic x,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (cdf_nonneg μ₀ x) γ), hcdf x]

private lemma integral_comp_cdf_propRevHazard {μ₀ μ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (hcdf : ∀ t, cdf μ t = cdf μ₀ t ^ γ) {h : ℝ → ℝ} (hh_meas : Measurable h) :
    ∫ t, h (cdf μ₀ t) ∂μ = ∫ u in (0 : ℝ)..1, γ * u ^ (γ - 1) * h u := by
  let g : ℝ → ℝ := fun u ↦ γ * u ^ (γ - 1)
  let f : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (g (cdf μ₀ t))
  have hg_meas : Measurable g := (measurable_id.pow_const (γ - 1)).const_mul γ
  have hcdf_meas : Measurable (cdf μ₀) := (monotone_cdf μ₀).measurable
  have hf_meas : Measurable f := (hg_meas.comp hcdf_meas).real_toNNReal
  have hdens : (fun t ↦ ENNReal.ofReal (g (cdf μ₀ t))) = fun t ↦ (f t : ℝ≥0∞) := funext fun t ↦ by
    have hnn : 0 ≤ g (cdf μ₀ t) := mul_nonneg hγ.le (Real.rpow_nonneg (cdf_nonneg μ₀ t) _)
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hnn]
  rw [eq_withDensity_rpow_of_cdf_eq hγ hcdf, hdens, integral_withDensity_eq_integral_smul hf_meas]
  have hcongr : (∫ t, f t • h (cdf μ₀ t) ∂μ₀) = ∫ t, (g * h) (cdf μ₀ t) ∂μ₀ := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hnn : 0 ≤ g (cdf μ₀ t) := mul_nonneg hγ.le (Real.rpow_nonneg (cdf_nonneg μ₀ t) _)
    simp [f, NNReal.smul_def, Real.coe_toNNReal _ hnn, Pi.mul_apply]
  have hmap_int : (∫ t, (g * h) (cdf μ₀ t) ∂μ₀) = ∫ u, (g * h) u ∂Measure.map (cdf μ₀) μ₀ :=
    (integral_map hcdf_meas.aemeasurable (hg_meas.mul hh_meas).aestronglyMeasurable).symm
  rw [hcongr, hmap_int, Measure.cdf_map_eq_volume_restrict μ₀,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma integrable_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ t, ∑ i ∈ s, f i t ∂μ) = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_apply s μ f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hs : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      rw [intervalIntegrable_iff]
      exact integrable_finset_sum_apply s _ f fun i hi ↦
        (intervalIntegrable_iff.mp (hf i (Finset.mem_insert_of_mem hi)))
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Lehmann proportional-reversed-hazard closed form: when `cdf μ₁ t = cdf μ₀ t ^ γ₁` and
`cdf μ₂ t = cdf μ₀ t ^ γ₂` for an atomless baseline probability law `μ₀` and `0 < γ₁, γ₂`,
`stressStrengthMeasure μ₁ μ₂ = γ₁ / (γ₁ + γ₂)`. -/
theorem stressStrengthMeasure_lehmann_power {μ₀ μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hcdf₁ : ∀ t, cdf μ₁ t = cdf μ₀ t ^ γ₁) (hcdf₂ : ∀ t, cdf μ₂ t = cdf μ₀ t ^ γ₂) :
    stressStrengthMeasure μ₁ μ₂ = γ₁ / (γ₁ + γ₂) := by
  have hcont₂ : Continuous (cdf μ₂) := by
    rw [show (cdf μ₂ : ℝ → ℝ) = fun t ↦ cdf μ₀ t ^ γ₂ from funext hcdf₂]
    exact (Real.continuous_rpow_const hγ₂.le).comp (Measure.continuous_cdf_of_noAtoms μ₀)
  let _ : NullSingletonClass μ₂ :=
    ⟨fun t ↦ (Measure.continuousAt_cdf_iff μ₂ t).mp hcont₂.continuousAt⟩
  rw [stressStrengthMeasure_eq_integral_cdf]
  have heq : (fun t ↦ cdf μ₂ t) = fun t ↦ cdf μ₀ t ^ γ₂ := funext hcdf₂
  rw [heq, integral_comp_cdf_propRevHazard hγ₁ hcdf₁ (h := fun u : ℝ ↦ u ^ γ₂)
    (measurable_id.pow_const γ₂)]
  have hcongr : ∫ u in (0 : ℝ)..1, γ₁ * u ^ (γ₁ - 1) * u ^ γ₂ =
      ∫ u in (0 : ℝ)..1, γ₁ * u ^ (γ₁ + γ₂ - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae] with u _ hu_uIoc
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu_uIoc
    rw [mul_assoc, ← Real.rpow_add hu_uIoc.1, show γ₁ - 1 + γ₂ = γ₁ + γ₂ - 1 by ring]
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < γ₁ + γ₂ - 1)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, mul_one_div]

/-- Closed-form stress--strength reliability `r₂ / (r₁ + r₂)` for independent exponential
strength `expMeasure r₁` and stress `expMeasure r₂` (`0 < r₁`, `0 < r₂`). -/
theorem stressStrengthMeasure_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stressStrengthMeasure (expMeasure r₁) (expMeasure r₂) = r₂ / (r₁ + r₂) := by
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  rw [stressStrengthMeasure_eq_integral_cdf]
  have hae : (fun t : ℝ ↦ cdf (expMeasure r₂) t) =ᵐ[expMeasure r₁]
      fun t : ℝ ↦ 1 - Real.exp (-r₂ * t) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₁] with t ht
    rw [cdf_expMeasure_eq hr₂, ite_eq_left ht.le, neg_mul]
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-r₂ * t)) (expMeasure r₁) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr₁ (t := -r₂)).mpr (by linarith)
  rw [integral_congr_ae hae, integral_sub (integrable_const (1 : ℝ)) hint_exp,
    integral_const, probReal_univ, one_smul]
  have hmgf : ∫ t : ℝ, Real.exp (-r₂ * t) ∂expMeasure r₁ = r₁ / (r₁ + r₂) := by
    have h := TauCeti.Probability.mgf_id_expMeasure hr₁ (t := -r₂) (by linarith)
    simpa [mgf, id, sub_neg_eq_add] using h
  rw [hmgf]; field_simp; ring

/-- Non-vacuity witness: equal exponential laws achieve `stressStrengthMeasure = 1 / 2`. -/
theorem exists_stressStrengthMeasure_eq_half :
    ∃ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      stressStrengthMeasure μ₁ μ₂ = 1 / 2 := by
  refine ⟨expMeasure 1, expMeasure 1, isProbabilityMeasure_expMeasure one_pos,
    isProbabilityMeasure_expMeasure one_pos, ?_⟩
  rw [stressStrengthMeasure_expMeasure one_pos one_pos]; norm_num

/-- Sharpness witness: no pair of probability laws can have `1 < stressStrengthMeasure μ₁ μ₂`. -/
theorem not_stressStrengthMeasure_gt_one :
    ¬ ∃ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      1 < stressStrengthMeasure μ₁ μ₂ := by
  rintro ⟨μ₁, μ₂, _, _, hgt⟩
  exact hgt.not_ge (stressStrengthMeasure_le_one μ₁ μ₂)

private lemma measurableSet_multicomponent_event (c k : ℕ) :
    MeasurableSet {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card} := by
  have hmeas : Measurable fun p : (Fin k → ℝ) × ℝ ↦
      ∑ l : Fin k, ({q : (Fin k → ℝ) × ℝ | q.2 < q.1 l}.indicator (fun _ ↦ (1 : ℕ))) p := by
    refine Finset.measurable_sum _ fun l _ ↦ Measurable.indicator measurable_const ?_
    exact measurableSet_lt measurable_snd ((measurable_pi_apply l).comp measurable_fst)
  have heq : (fun p : (Fin k → ℝ) × ℝ ↦ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card) =
      fun p ↦ ∑ l : Fin k, ({q : (Fin k → ℝ) × ℝ | q.2 < q.1 l}.indicator (fun _ ↦ (1 : ℕ))) p := by
    ext p
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : p.2 < p.1 l <;> simp [hl]
  change MeasurableSet
    ((fun p : (Fin k → ℝ) × ℝ ↦ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card) ⁻¹' Set.Ici c)
  rw [heq]
  exact hmeas measurableSet_Ici

private lemma pi_measureReal_card_ge_eq_sum (c k : ℕ) (μ₁ : Measure ℝ)
    [IsProbabilityMeasure μ₁] (t : ℝ) :
    (MeasureTheory.Measure.pi fun _ : Fin k ↦ μ₁).real
      {x : Fin k → ℝ | c ≤ (Finset.univ.filter fun l ↦ t < x l).card} =
        ∑ l ∈ Finset.Icc c k, (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) := by
  let π₁ : Measure (Fin k → ℝ) := MeasureTheory.Measure.pi fun _ : Fin k ↦ μ₁
  let fiber : Finset (Fin k) → Set (Fin k → ℝ) :=
    fun S ↦ {x : Fin k → ℝ | Finset.univ.filter (fun l ↦ t < x l) = S}
  have hfiber_pi : ∀ S : Finset (Fin k),
      fiber S = Set.univ.pi fun l ↦ if l ∈ S then Set.Ioi t else Set.Iic t := by
    intro S; ext x
    simp only [fiber, mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_univ_pi]
    refine forall_congr' fun l ↦ ?_
    by_cases hl : l ∈ S <;> simp [hl, not_lt]
  have hfiber_meas : ∀ S : Finset (Fin k), MeasurableSet (fiber S) := by
    intro S; rw [hfiber_pi]
    exact MeasurableSet.univ_pi fun l ↦ by split_ifs <;> measurability
  have hfiber_val : ∀ S : Finset (Fin k),
      π₁ (fiber S) = μ₁ (Set.Ioi t) ^ S.card * μ₁ (Set.Iic t) ^ (k - S.card) := by
    intro S
    rw [hfiber_pi, Measure.pi_pi]
    have hprod : (∏ l : Fin k, μ₁ (if l ∈ S then Set.Ioi t else Set.Iic t)) =
        (∏ l ∈ S, μ₁ (Set.Ioi t)) * (∏ l ∈ Finset.univ \ S, μ₁ (Set.Iic t)) := by
      have hite : ∀ l : Fin k,
          μ₁ (if l ∈ S then Set.Ioi t else Set.Iic t) =
            if l ∈ S then μ₁ (Set.Ioi t) else μ₁ (Set.Iic t) := fun l ↦ by
        split_ifs <;> rfl
      simp_rw [hite, Finset.prod_ite]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  let idx : Finset (Finset (Fin k)) := Finset.univ.filter fun S : Finset (Fin k) ↦ c ≤ S.card
  have hunion : {x : Fin k → ℝ | c ≤ (Finset.univ.filter fun l ↦ t < x l).card} =
      ⋃ S ∈ idx, fiber S := by
    ext x
    simp only [idx, fiber, mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hc ↦ ⟨_, hc, rfl⟩, fun ⟨S, hc, hS⟩ ↦ hS ▸ hc⟩
  have hdisj : (idx : Set (Finset (Fin k))).PairwiseDisjoint fiber := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  change π₁.real {x : Fin k → ℝ | c ≤ (Finset.univ.filter fun l ↦ t < x l).card} = _
  rw [measureReal_def, hunion, measure_biUnion_finset hdisj (fun S _ ↦ hfiber_meas S)]
  simp_rw [hfiber_val]
  have hpart : idx = (Finset.Icc c k).biUnion fun l ↦ Finset.powersetCard l Finset.univ := by
    ext S
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard_univ]
    refine ⟨fun hc ↦ ⟨S.card, ⟨hc, (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)⟩, rfl⟩,
      fun ⟨l, hl, hcard⟩ ↦ hcard ▸ hl.1⟩
  have hpart_disj :
      ((Finset.Icc c k : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun l ↦ Finset.powersetCard l (Finset.univ : Finset (Fin k)) := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h₁ h₂
    rw [Finset.mem_powersetCard_univ] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hpart, Finset.sum_biUnion hpart_disj]
  have hgroup : ∀ l ∈ Finset.Icc c k,
      ∑ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin k)),
        μ₁ (Set.Ioi t) ^ S.card * μ₁ (Set.Iic t) ^ (k - S.card) =
          (k.choose l : ℝ≥0∞) * (μ₁ (Set.Ioi t) ^ l * μ₁ (Set.Iic t) ^ (k - l)) := by
    intro l _
    have hcongr : ∑ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin k)),
        μ₁ (Set.Ioi t) ^ S.card * μ₁ (Set.Iic t) ^ (k - S.card) =
          ∑ _ ∈ Finset.powersetCard l (Finset.univ : Finset (Fin k)),
            μ₁ (Set.Ioi t) ^ l * μ₁ (Set.Iic t) ^ (k - l) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_powersetCard_univ] at hS
      rw [hS]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hgroup, ENNReal.toReal_sum (fun l _ ↦ ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _))
      (ENNReal.pow_ne_top (measure_ne_top _ _))))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def, survivalFun_eq_measureReal_Ioi,
    ← cdf_eq_real]

/-- Single-component specialization
`multicomponentStressStrength 1 1 μ₁ μ₂ = stressStrengthMeasure μ₁ μ₂`. -/
theorem multicomponentStressStrength_one_one (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] :
    multicomponentStressStrength 1 1 μ₁ μ₂ = stressStrengthMeasure μ₁ μ₂ := by
  rw [multicomponentStressStrength_apply, stressStrengthMeasure_apply, measureReal_def,
    measureReal_def, Measure.prod_apply_symm (measurableSet_multicomponent_event 1 1),
    Measure.prod_apply_symm measurableSet_snd_lt_fst]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  have h1 : (MeasureTheory.Measure.pi fun _ : Fin 1 ↦ μ₁).real
      {x : Fin 1 → ℝ | 1 ≤ (Finset.univ.filter fun l ↦ t < x l).card} =
        μ₁.real (Set.Ioi t) := by
    have h := pi_measureReal_card_ge_eq_sum 1 1 μ₁ t
    simpa [survivalFun_eq_measureReal_Ioi] using h
  rw [measureReal_def] at h1
  have h2 : (fun x : ℝ ↦ (x, t)) ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = Set.Ioi t := rfl
  rw [h2]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h1.trans (measureReal_def μ₁ (Set.Ioi t)))

/-- Binomial tail integral expansion of multicomponent $c$-out-of-$k$ stress--strength
reliability:
$R_{c, k} = \sum_{l = c}^{k} \binom{k}{l}
\int S_{\mu_1}(t)^l F_{\mu_1}(t)^{k - l}\,\mathrm{d}\mu_2(t)$. -/
theorem multicomponentStressStrength_eq_sum_integral (c k : ℕ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    multicomponentStressStrength c k μ₁ μ₂ =
      ∑ l ∈ Finset.Icc c k, (k.choose l : ℝ) *
        ∫ t, survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l) ∂μ₂ := by
  let π₁ : Measure (Fin k → ℝ) := MeasureTheory.Measure.pi fun _ : Fin k ↦ μ₁
  rw [multicomponentStressStrength_apply, measureReal_def,
    Measure.prod_apply_symm (measurableSet_multicomponent_event c k)]
  have hlin : (∫⁻ y : ℝ, π₁ ((fun x : Fin k → ℝ ↦ (x, y)) ⁻¹'
      {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card}) ∂μ₂) =
    ∫⁻ t : ℝ, ENNReal.ofReal
      (∑ l ∈ Finset.Icc c k,
        (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l))) ∂μ₂ := by
    refine lintegral_congr fun t ↦ ?_
    have hpre : (fun x : Fin k → ℝ ↦ (x, t)) ⁻¹'
        {p : (Fin k → ℝ) × ℝ | c ≤ (Finset.univ.filter fun l ↦ p.2 < p.1 l).card} =
          {x : Fin k → ℝ | c ≤ (Finset.univ.filter fun l ↦ t < x l).card} := rfl
    rw [hpre, ← pi_measureReal_card_ge_eq_sum c k μ₁ t, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top π₁ _)]
  rw [hlin]
  have hint_term : ∀ l ∈ Finset.Icc c k,
      Integrable (fun t : ℝ ↦ survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) μ₂ := by
    intro l _
    refine (integrable_const (1 : ℝ)).mono'
      (((measurable_survivalFun μ₁).pow_const l).mul
        ((monotone_cdf μ₁).measurable.pow_const (k - l))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    have hnn : 0 ≤ survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l) :=
      mul_nonneg (pow_nonneg (survivalFun_nonneg μ₁ t) l) (pow_nonneg (cdf_nonneg μ₁ t) (k - l))
    rw [Real.norm_of_nonneg hnn]
    calc survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (survivalFun_nonneg μ₁ t) (survivalFun_le_one μ₁ t))
          (pow_le_one₀ (cdf_nonneg μ₁ t) (cdf_le_one μ₁ t))
          (pow_nonneg (cdf_nonneg μ₁ t) (k - l)) zero_le_one
      _ = 1 := one_mul 1
  have hint_sum : Integrable
      (fun t : ℝ ↦ ∑ l ∈ Finset.Icc c k,
        (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l))) μ₂ :=
    integrable_finset_sum_apply _ _ _ fun l hl ↦ (hint_term l hl).const_mul _
  have hnn_sum : 0 ≤ᵐ[μ₂] fun t : ℝ ↦
      ∑ l ∈ Finset.Icc c k, (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) :=
    ae_of_all _ fun t ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg (survivalFun_nonneg μ₁ t) l) (pow_nonneg (cdf_nonneg μ₁ t) (k - l)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum hnn_sum,
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (survivalFun_nonneg μ₁ t) l)
          (pow_nonneg (cdf_nonneg μ₁ t) (k - l)))),
    integral_finset_sum_apply _ _ _ fun l hl ↦ (hint_term l hl).const_mul _]
  exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _

/-- Series-system simplification
`multicomponentStressStrength 1 k μ₁ μ₂ = 1 - ∫ t, cdf μ₁ t ^ k ∂μ₂`. -/
theorem multicomponentStressStrength_one_eq (k : ℕ) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    multicomponentStressStrength 1 k μ₁ μ₂ = 1 - ∫ t, cdf μ₁ t ^ k ∂μ₂ := by
  rw [multicomponentStressStrength_eq_sum_integral]
  have hint_term : ∀ l ∈ Finset.range (k + 1),
      Integrable (fun t : ℝ ↦
        (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l))) μ₂ := by
    intro l _
    refine (integrable_const (k.choose l : ℝ)).mono'
      ((((measurable_survivalFun μ₁).pow_const l).mul
        ((monotone_cdf μ₁).measurable.pow_const (k - l))).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    have hnn : 0 ≤ (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (survivalFun_nonneg μ₁ t) l) (pow_nonneg (cdf_nonneg μ₁ t) (k - l)))
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    calc survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (survivalFun_nonneg μ₁ t) (survivalFun_le_one μ₁ t))
          (pow_le_one₀ (cdf_nonneg μ₁ t) (cdf_le_one μ₁ t))
          (pow_nonneg (cdf_nonneg μ₁ t) (k - l)) zero_le_one
      _ = 1 := one_mul 1
  have hbinom : ∀ t : ℝ,
      (1 : ℝ) = ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) := by
    intro t
    have h1 : survivalFun μ₁ t + cdf μ₁ t = 1 := by
      rw [survivalFun_def, sub_add_cancel]
    rw [← one_pow k, ← h1, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  have hsplit : (∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * ∫ t, survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l) ∂μ₂) =
        (∫ t, cdf μ₁ t ^ k ∂μ₂) +
          ∑ l ∈ Finset.Icc 1 k,
            (k.choose l : ℝ) * ∫ t, survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l) ∂μ₂ := by
    rw [hrange, Finset.sum_insert hnotmem]
    simp
  have htot : (1 : ℝ) = ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * ∫ t, survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l) ∂μ₂ := by
    calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂μ₂ := by simp
      _ = ∫ t : ℝ, ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) ∂μ₂ := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ hbinom t)
      _ = ∑ l ∈ Finset.range (k + 1),
            ∫ t : ℝ, (k.choose l : ℝ) * (survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) ∂μ₂ :=
          integral_finset_sum_apply _ _ _ hint_term
      _ = ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * ∫ t, survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l) ∂μ₂ :=
          Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  linarith [htot, hsplit]

/-- Closed-form multicomponent reliability under Lehmann proportional-reversed-hazard power laws:
when `cdf μ₁ t = cdf μ₀ t ^ γ₁` and `cdf μ₂ t = cdf μ₀ t ^ γ₂` for an atomless baseline
probability law `μ₀` (`0 < γ₁`, `0 < γ₂`),
$$R_{c, k} = \sum_{l = c}^{k} \sum_{p = 0}^{l} \binom{k}{l}\binom{l}{p}
  \frac{(-1)^p \gamma_2}{\gamma_1 (k + p - l) + \gamma_2}.$$ -/
theorem multicomponentStressStrength_lehmann_power (c k : ℕ)
    {μ₀ μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hcdf₁ : ∀ t, cdf μ₁ t = cdf μ₀ t ^ γ₁) (hcdf₂ : ∀ t, cdf μ₂ t = cdf μ₀ t ^ γ₂) :
    multicomponentStressStrength c k μ₁ μ₂ =
      ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1),
        (k.choose l : ℝ) * (l.choose p : ℝ) *
          ((-1 : ℝ) ^ p * γ₂ / (γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂)) := by
  rw [multicomponentStressStrength_eq_sum_integral]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
  have hterm_eq : (fun t : ℝ ↦ survivalFun μ₁ t ^ l * cdf μ₁ t ^ (k - l)) =
      fun t : ℝ ↦ (1 - cdf μ₀ t ^ γ₁) ^ l * (cdf μ₀ t ^ γ₁) ^ (k - l) := by
    ext t; simp [survivalFun_def, hcdf₁ t]
  have hmeas_h : Measurable fun u : ℝ ↦ (1 - u ^ γ₁) ^ l * (u ^ γ₁) ^ (k - l) :=
    ((measurable_const.sub (measurable_id.pow_const γ₁)).pow_const l).mul
      ((measurable_id.pow_const γ₁).pow_const (k - l))
  have hexpand : ∀ u : ℝ, 0 < u →
      γ₂ * u ^ (γ₂ - 1) * ((1 - u ^ γ₁) ^ l * (u ^ γ₁) ^ (k - l)) =
        ∑ p ∈ Finset.range (l + 1),
          (l.choose p : ℝ) * ((-1 : ℝ) ^ p * γ₂) *
            u ^ (γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1) := by
    intro u hu
    rw [show (1 : ℝ) - u ^ γ₁ = (-u ^ γ₁) + 1 by ring, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpow_nat : (u ^ γ₁) ^ p * (u ^ γ₁) ^ (k - l) =
        u ^ (γ₁ * ((k + p - l : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (u ^ γ₁) p, ← Real.rpow_natCast (u ^ γ₁) (k - l),
        ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
      congr 1
      have hcast : ((k + p - l : ℕ) : ℝ) = (p : ℝ) + ((k - l : ℕ) : ℝ) := by
        have hnat : k + p - l = p + (k - l) := by omega
        rw [hnat, Nat.cast_add]
      rw [hcast]; ring
    have hpow_tot : u ^ (γ₂ - 1) * ((u ^ γ₁) ^ p * (u ^ γ₁) ^ (k - l)) =
        u ^ (γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1) := by
      rw [hpow_nat, ← Real.rpow_add hu]
      congr 1; ring
    have hneg_one : (-u ^ γ₁) ^ p = (-1 : ℝ) ^ p * (u ^ γ₁) ^ p := by
      rw [neg_eq_neg_one_mul, mul_pow]
    calc γ₂ * u ^ (γ₂ - 1) * ((-u ^ γ₁) ^ p * (1 : ℝ) ^ (l - p) * (l.choose p : ℝ) *
          (u ^ γ₁) ^ (k - l))
        = (l.choose p : ℝ) * ((-1 : ℝ) ^ p * γ₂) *
            (u ^ (γ₂ - 1) * ((u ^ γ₁) ^ p * (u ^ γ₁) ^ (k - l))) := by
          rw [one_pow, mul_one, hneg_one]; ring
      _ = (l.choose p : ℝ) * ((-1 : ℝ) ^ p * γ₂) *
            u ^ (γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1) := by rw [hpow_tot]
  have hint_p : ∀ p ∈ Finset.range (l + 1),
      IntervalIntegrable
        (fun u : ℝ ↦ (l.choose p : ℝ) * ((-1 : ℝ) ^ p * γ₂) *
          u ^ (γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1)) volume 0 1 := by
    intro p _
    have hexp : -1 < γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1 := by
      have : 0 ≤ γ₁ * ((k + p - l : ℕ) : ℝ) := mul_nonneg hγ₁.le (Nat.cast_nonneg _)
      linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul _
  rw [hterm_eq,
    integral_comp_cdf_propRevHazard hγ₂ hcdf₂
      (h := fun u ↦ (1 - u ^ γ₁) ^ l * (u ^ γ₁) ^ (k - l)) hmeas_h]
  have hcongr : ∫ u in (0 : ℝ)..1, γ₂ * u ^ (γ₂ - 1) * ((1 - u ^ γ₁) ^ l * (u ^ γ₁) ^ (k - l)) =
      ∫ u in (0 : ℝ)..1, ∑ p ∈ Finset.range (l + 1),
        (l.choose p : ℝ) * ((-1 : ℝ) ^ p * γ₂) *
          u ^ (γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae] with u _ hu_uIoc
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu_uIoc
    exact hexpand u hu_uIoc.1
  rw [hcongr, intervalIntegral_finset_sum _ _ hint_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hexp_pos : 0 < γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ := by
    have : 0 ≤ γ₁ * ((k + p - l : ℕ) : ℝ) := mul_nonneg hγ₁.le (Nat.cast_nonneg _)
    linarith
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < γ₁ * ((k + p - l : ℕ) : ℝ) + γ₂ - 1)),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hexp_pos.ne', sub_zero]
  ring

end StressStrengthIntegrals

/-! ### 3. Cheng--Amin probability spacings and maximum product of spacings (MPS) -/

section ProductOfSpacings

/-- Cumulative probability spacings $D_i(F, x) = F(x_{(i)}) - F(x_{(i - 1)})$ for an ordered
sample $x_0 < \dots < x_{n - 1}$ with boundary conventions $F(x_{(-1)}) = 0$ and
$F(x_{(n)}) = 1$. -/
def cdfSpacing (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h0 : (i : ℕ) = 0 then
    if hn0 : 0 < n then F (x ⟨0, hn0⟩) else 1
  else if hn : (i : ℕ) = n then
    1 - F (x ⟨n - 1, Nat.sub_lt (hn ▸ @Nat.pos_of_ne_zero (i : ℕ) h0) zero_lt_one⟩)
  else
    F (x ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn⟩) -
      F (x ⟨(i : ℕ) - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (@Nat.pos_of_ne_zero (i : ℕ) h0) zero_lt_one) (Nat.lt_succ_iff.mp i.isLt)⟩)

/-- Definitional expansion of `cdfSpacing`. -/
theorem cdfSpacing_def (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    cdfSpacing F n x i =
      if h0 : (i : ℕ) = 0 then
        if hn0 : 0 < n then F (x ⟨0, hn0⟩) else 1
      else if hn : (i : ℕ) = n then
        1 - F (x ⟨n - 1, Nat.sub_lt (hn ▸ @Nat.pos_of_ne_zero (i : ℕ) h0) zero_lt_one⟩)
      else
        F (x ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn⟩) -
          F (x ⟨(i : ℕ) - 1, Nat.lt_of_lt_of_le
            (Nat.sub_lt (@Nat.pos_of_ne_zero (i : ℕ) h0) zero_lt_one)
            (Nat.lt_succ_iff.mp i.isLt)⟩) := (rfl)

/-- Pointwise evaluation of `cdfSpacing`. -/
@[simp, grind =]
theorem cdfSpacing_apply (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    cdfSpacing F n x i =
      if h0 : (i : ℕ) = 0 then
        if hn0 : 0 < n then F (x ⟨0, hn0⟩) else 1
      else if hn : (i : ℕ) = n then
        1 - F (x ⟨n - 1, Nat.sub_lt (hn ▸ @Nat.pos_of_ne_zero (i : ℕ) h0) zero_lt_one⟩)
      else
        F (x ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn⟩) -
          F (x ⟨(i : ℕ) - 1, Nat.lt_of_lt_of_le
            (Nat.sub_lt (@Nat.pos_of_ne_zero (i : ℕ) h0) zero_lt_one)
            (Nat.lt_succ_iff.mp i.isLt)⟩) := (rfl)

/-- For an empty sample `n = 0`, the unique spacing equals `1`. -/
theorem cdfSpacing_zero_sample (F : ℝ → ℝ) (x : Fin 0 → ℝ) (i : Fin 1) :
    cdfSpacing F 0 x i = 1 := by
  simp [cdfSpacing_apply]

/-- Lower-tail spacing $D_0(F, x) = F(x_0)$ for `0 < n`. -/
theorem cdfSpacing_zero {F : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    cdfSpacing F n x ⟨0, Nat.succ_pos n⟩ = F (x ⟨0, hn⟩) := by
  simp [cdfSpacing_apply, hn]

/-- Upper-tail spacing $D_n(F, x) = 1 - F(x_{n - 1})$ for `0 < n`. -/
theorem cdfSpacing_last {F : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    cdfSpacing F n x ⟨n, Nat.lt_succ_self n⟩ = 1 - F (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  simp [cdfSpacing_apply, hn.ne']

/-- Interior spacing $D_i(F, x) = F(x_i) - F(x_{i - 1})$ for `0 < i` and `i < n`. -/
theorem cdfSpacing_interior {F : ℝ → ℝ} {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (hi0 : 0 < i)
    (hin : i < n) :
    cdfSpacing F n x ⟨i, Nat.lt_succ_of_lt hin⟩ =
      F (x ⟨i, hin⟩) - F (x ⟨i - 1, (Nat.sub_lt hi0 zero_lt_one).trans hin⟩) := by
  simp [cdfSpacing_apply, hi0.ne', hin.ne]

/-- Geometric-mean product of spacings
$G_n(F, x) = \bigl(\prod_{i = 0}^n D_i(F, x)\bigr)^{1/(n+1)}$. -/
noncomputable def productOfSpacings (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin (n + 1), cdfSpacing F n x i) ^ (((n + 1 : ℝ))⁻¹)

/-- Definitional expansion of `productOfSpacings`. -/
theorem productOfSpacings_def (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    productOfSpacings F n x =
      (∏ i : Fin (n + 1), cdfSpacing F n x i) ^ (((n + 1 : ℝ))⁻¹) := (rfl)

/-- Pointwise evaluation of `productOfSpacings`. -/
@[simp, grind =]
theorem productOfSpacings_apply (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    productOfSpacings F n x =
      (∏ i : Fin (n + 1), cdfSpacing F n x i) ^ (((n + 1 : ℝ))⁻¹) := (rfl)

/-- Cheng--Amin average log-spacing objective
$H_n(F, x) = \frac{1}{n + 1} \sum_{i = 0}^{n} \log D_i(F, x)$. -/
noncomputable def logProductOfSpacings (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Real.log (cdfSpacing F n x i)

/-- Definitional expansion of `logProductOfSpacings`. -/
theorem logProductOfSpacings_def (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    logProductOfSpacings F n x =
      ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Real.log (cdfSpacing F n x i) := (rfl)

/-- Pointwise evaluation of `logProductOfSpacings`. -/
@[simp, grind =]
theorem logProductOfSpacings_apply (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    logProductOfSpacings F n x =
      ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Real.log (cdfSpacing F n x i) := (rfl)

/-- The `n + 1` probability spacings of any sample `x : Fin n → ℝ` telescope to `1`. -/
theorem sum_cdfSpacing_eq_one (F : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin (n + 1), cdfSpacing F n x i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hdiff : ∀ j : Fin (n + 1),
        cdfSpacing F (n + 1) x j.castSucc =
          cdfSpacing F n (Fin.init x) j +
            if j = Fin.last n then F (x (Fin.last n)) - 1 else 0 := by
      intro j
      by_cases hjn : (j : ℕ) = n
      · have hjlast : j = Fin.last n := Fin.ext hjn
        subst hjlast
        by_cases hn0 : n = 0
        · subst hn0; simp [cdfSpacing_apply]
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
          simp [cdfSpacing_apply, hnpos.ne', Fin.init_def, show (⟨n, Nat.lt_succ_self n⟩ :
            Fin (n + 1)) = Fin.last n from Fin.ext rfl]
      · have hjlt : (j : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
        have hjne : j ≠ Fin.last n := fun h ↦ hjn (congrArg Fin.val h)
        by_cases hj0 : (j : ℕ) = 0
        · have hnpos : 0 < n := hj0 ▸ hjlt
          simp [cdfSpacing_apply, hj0, hnpos, hjne, Fin.init_def]
        · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
          simp [cdfSpacing_apply, hj0, hjne, hjlt.ne, (Nat.lt_succ_of_lt hjlt).ne, Fin.init_def]
    simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ih (Fin.init x)]
    have hlast : cdfSpacing F (n + 1) x (Fin.last (n + 1)) = 1 - F (x (Fin.last n)) := by
      simp [cdfSpacing_apply, Fin.last]
    rw [hlast]; ring

/-- Strict positivity of every spacing `cdfSpacing F n x i` when `x` is strictly increasing,
`F` maps the sample into `(0, 1)`, and `F` is strictly increasing on `Set.range x`. -/
theorem cdfSpacing_pos_of_strictMono {F : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) (hF01 : ∀ j : Fin n, F (x j) ∈ Set.Ioo (0 : ℝ) 1)
    (hFmono : StrictMonoOn F (Set.range x)) (i : Fin (n + 1)) :
    0 < cdfSpacing F n x i := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hi0 : (i : ℕ) = 0
    · have hi : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext hi0
      rw [hi, cdfSpacing_zero hn]
      exact (hF01 ⟨0, hn⟩).1
    · by_cases hin : (i : ℕ) = n
      · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
        rw [hi, cdfSpacing_last hn]
        exact sub_pos.mpr (hF01 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).2
      · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        have hilt : (i : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hin
        have hi : i = ⟨i, Nat.lt_succ_of_lt hilt⟩ := Fin.ext rfl
        rw [hi, cdfSpacing_interior x hipos hilt]
        exact sub_pos.mpr (hFmono ⟨_, rfl⟩ ⟨_, rfl⟩ (hx (Nat.sub_lt hipos zero_lt_one)))

/-- Nonnegativity of `productOfSpacings F n x` whenever all spacings are nonnegative. -/
theorem productOfSpacings_nonneg {F : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hnn : ∀ i : Fin (n + 1), 0 ≤ cdfSpacing F n x i) :
    0 ≤ productOfSpacings F n x :=
  Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hnn i) _

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- AM--GM upper bound `productOfSpacings F n x ≤ ((n + 1 : ℝ))⁻¹` whenever all spacings are
nonnegative, with equality only when all `n + 1` spacings equal `(n + 1)⁻¹`. -/
theorem productOfSpacings_le_inv_succ {F : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hnn : ∀ i : Fin (n + 1), 0 ≤ cdfSpacing F n x i) :
    productOfSpacings F n x ≤ ((n + 1 : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := Nat.cast_add_one_pos n
  have hw_sum : ∑ _ : Fin (n + 1), ((n + 1 : ℝ))⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hpos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin (n + 1) ↦ ((n + 1 : ℝ))⁻¹) (cdfSpacing F n x)
    (fun _ _ ↦ inv_nonneg.mpr hpos.le) hw_sum (fun i _ ↦ hnn i)
  have hprod : (∏ i : Fin (n + 1), cdfSpacing F n x i) ^ (((n + 1 : ℝ))⁻¹) =
      ∏ i : Fin (n + 1), cdfSpacing F n x i ^ (((n + 1 : ℝ))⁻¹) :=
    finset_prod_rpow_of_nonneg Finset.univ (cdfSpacing F n x) (fun i _ ↦ hnn i) _
  rw [productOfSpacings_apply, hprod]
  refine hamgm.trans_eq ?_
  rw [← Finset.mul_sum, sum_cdfSpacing_eq_one, mul_one]

/-- Logarithm identity `logProductOfSpacings F n x = Real.log (productOfSpacings F n x)` when all
spacings are strictly positive. -/
theorem logProductOfSpacings_eq_log_productOfSpacings {F : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hpos : ∀ i : Fin (n + 1), 0 < cdfSpacing F n x i) :
    logProductOfSpacings F n x = Real.log (productOfSpacings F n x) := by
  have hprod_pos : 0 < ∏ i : Fin (n + 1), cdfSpacing F n x i :=
    Finset.prod_pos fun i _ ↦ hpos i
  rw [productOfSpacings_apply, Real.log_rpow hprod_pos,
    Real.log_prod (fun i _ ↦ (hpos i).ne'), logProductOfSpacings_apply]

/-- Logarithmic AM--GM upper bound `logProductOfSpacings F n x ≤ -Real.log (n + 1)` when all
spacings are strictly positive. -/
theorem logProductOfSpacings_le_neg_log_succ {F : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hpos : ∀ i : Fin (n + 1), 0 < cdfSpacing F n x i) :
    logProductOfSpacings F n x ≤ -Real.log (n + 1) := by
  have hprod_pos : 0 < productOfSpacings F n x :=
    productOfSpacings_apply F n x ▸ Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hpos i) _
  rw [logProductOfSpacings_eq_log_productOfSpacings hpos, ← Real.log_inv]
  exact Real.log_le_log hprod_pos (productOfSpacings_le_inv_succ fun i ↦ (hpos i).le)

private lemma hasDerivAt_log_one_sub_rpow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {γ : ℝ}
    (hγ : 0 < γ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - r ^ t)) ((-Real.log r) / (r ^ (-γ) - 1)) γ := by
  have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ r ^ t) (r ^ γ * Real.log r) γ := by
    have h1 : (fun t : ℝ ↦ r ^ t) = fun t ↦ Real.exp (Real.log r * t) :=
      funext fun t ↦ Real.rpow_def_of_pos hr0 t
    rw [h1, Real.rpow_def_of_pos hr0 γ]
    simpa using (((hasDerivAt_id γ).const_mul (Real.log r)).exp)
  have hsub_deriv : HasDerivAt (fun t : ℝ ↦ 1 - r ^ t) (-(r ^ γ * Real.log r)) γ := by
    simpa using hrpow_deriv.const_sub 1
  have hsub_pos : 0 < 1 - r ^ γ := sub_pos.mpr (Real.rpow_lt_one hr0.le hr1 hγ)
  have hlog_deriv := hsub_deriv.log hsub_pos.ne'
  have hneg_gt : 1 < r ^ (-γ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 (by linarith : -γ < 0)
  have hden_ne : r ^ (-γ) - 1 ≠ 0 := by linarith
  have hprod_one : r ^ γ * r ^ (-γ) = 1 := by
    rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have heq : (-(r ^ γ * Real.log r)) / (1 - r ^ γ) = (-Real.log r) / (r ^ (-γ) - 1) := by
    rw [div_eq_div_iff hsub_pos.ne' hden_ne]
    calc (-(r ^ γ * Real.log r)) * (r ^ (-γ) - 1)
        = (-Real.log r) * (r ^ γ * r ^ (-γ) - r ^ γ) := by ring
      _ = (-Real.log r) * (1 - r ^ γ) := by rw [hprod_one]
  rwa [heq] at hlog_deriv

private lemma strictConcaveOn_log_one_sub_rpow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) fun γ : ℝ ↦ Real.log (1 - r ^ γ) := by
  let φ : ℝ → ℝ := fun γ ↦ Real.log (1 - r ^ γ)
  let φ' : ℝ → ℝ := fun γ ↦ (-Real.log r) / (r ^ (-γ) - 1)
  have hcont : ContinuousOn φ (Set.Ioi (0 : ℝ)) :=
    fun γ hγ ↦ (hasDerivAt_log_one_sub_rpow hr0 hr1 hγ).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn φ' (Set.Ioi (0 : ℝ)) := by
    intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hlt
    have hnum_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have hden₁_pos : 0 < r ^ (-γ₁) - 1 := sub_pos.mpr (by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 (by linarith : -γ₁ < 0))
    have hden_lt : r ^ (-γ₁) - 1 < r ^ (-γ₂) - 1 :=
      sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 (by linarith : -γ₂ < -γ₁)) 1
    exact div_lt_div_of_pos_left hnum_pos hden₁_pos hden_lt
  have hderiv_eq : Set.EqOn (deriv φ) φ' (Set.Ioi (0 : ℝ)) :=
    fun γ hγ ↦ (hasDerivAt_log_one_sub_rpow hr0 hr1 hγ).deriv
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ)) hcont ?_
  rw [interior_Ioi]
  exact hanti.congr hderiv_eq.symm

private lemma concaveOn_linear_mul_Ioi (c : ℝ) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) fun γ : ℝ ↦ γ * c := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul]
  linarith [show (a * x + b * y) * c = a * (x * c) + b * (y * c) by ring]

private lemma cdfSpacing_pow_pos {n : ℕ} {u : Fin n → ℝ} (hu_mono : StrictMono u)
    (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) {γ : ℝ} (hγ : 0 < γ) (i : Fin (n + 1)) :
    0 < cdfSpacing (fun t ↦ t ^ γ) n u i := by
  refine cdfSpacing_pos_of_strictMono hu_mono (fun j ↦ ?_) (fun a ha b hb hab ↦ ?_) i
  · exact ⟨Real.rpow_pos_of_pos (hu01 j).1 γ, Real.rpow_lt_one (hu01 j).1.le (hu01 j).2 hγ⟩
  · rcases ha with ⟨j, rfl⟩
    exact Real.rpow_lt_rpow (hu01 j).1.le hab hγ

private lemma concaveOn_log_cdfSpacing_pow {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu_mono : StrictMono u) (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) (i : Fin (n + 1)) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i) := by
  by_cases hi0 : (i : ℕ) = 0
  · have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i))
        (fun γ : ℝ ↦ γ * Real.log (u ⟨0, hn⟩)) (Set.Ioi (0 : ℝ)) := by
      intro γ _
      dsimp only
      simp [cdfSpacing_apply, hi0, hn, Real.log_rpow (hu01 ⟨0, hn⟩).1]
    exact (concaveOn_linear_mul_Ioi (Real.log (u ⟨0, hn⟩))).congr heq.symm
  · by_cases hin : (i : ℕ) = n
    · let jn : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have hn0 : n ≠ 0 := hin ▸ hi0
      have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i))
          (fun γ : ℝ ↦ Real.log (1 - u jn ^ γ)) (Set.Ioi (0 : ℝ)) := by
        intro γ _
        dsimp only
        simp [cdfSpacing_apply, hin, hn0, jn]
      exact (strictConcaveOn_log_one_sub_rpow (hu01 jn).1 (hu01 jn).2).concaveOn.congr heq.symm
    · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      have hilt : (i : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hin
      let jhi : Fin n := ⟨i, hilt⟩
      let jlo : Fin n := ⟨i - 1, (Nat.sub_lt hipos zero_lt_one).trans hilt⟩
      have hlo_lt_hi : u jlo < u jhi := hu_mono (Nat.sub_lt hipos zero_lt_one)
      have hr0 : 0 < u jlo / u jhi := div_pos (hu01 jlo).1 (hu01 jhi).1
      have hr1 : u jlo / u jhi < 1 := (div_lt_one (hu01 jhi).1).mpr hlo_lt_hi
      have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i))
          (fun γ : ℝ ↦ γ * Real.log (u jhi) + Real.log (1 - (u jlo / u jhi) ^ γ))
          (Set.Ioi (0 : ℝ)) := by
        intro γ (hγ : 0 < γ)
        dsimp only
        have hsp : cdfSpacing (fun t ↦ t ^ γ) n u i = u jhi ^ γ - u jlo ^ γ := by
          simp [cdfSpacing_apply, hi0, hin, jhi, jlo]
        have hfact : u jhi ^ γ - u jlo ^ γ = u jhi ^ γ * (1 - (u jlo / u jhi) ^ γ) := by
          rw [Real.div_rpow (hu01 jlo).1.le (hu01 jhi).1.le, mul_sub, mul_one,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu01 jhi).1 γ).ne']
        rw [hsp, hfact, Real.log_mul (Real.rpow_pos_of_pos (hu01 jhi).1 γ).ne'
          (sub_pos.mpr (Real.rpow_lt_one hr0.le hr1 hγ)).ne',
          Real.log_rpow (hu01 jhi).1]
      exact ((concaveOn_linear_mul_Ioi (Real.log (u jhi))).add
        (strictConcaveOn_log_one_sub_rpow hr0 hr1).concaveOn).congr heq.symm

/-- Strict concavity of the Cheng--Amin log-product-of-spacings objective
$\gamma \mapsto H_n(t \mapsto t^\gamma, u)$ on $(0, \infty)$ for any nonempty strictly increasing
sample $u : \mathrm{Fin}\,n \to (0, 1)$. -/
theorem strictConcaveOn_logProductOfSpacings_pow {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu_mono : StrictMono u) (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun γ : ℝ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u) := by
  let jn : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hinit_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun γ : ℝ ↦ ∑ j : Fin n, Real.log (cdfSpacing (fun t ↦ t ^ γ) n u j.castSucc)) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
    · refine ⟨convex_Ioi (0 : ℝ), fun _ _ _ _ a b ha hb hab ↦ ?_⟩
      simp
    · intro j s hjs ih
      have hterm := concaveOn_log_cdfSpacing_pow hn hu_mono hu01 j.castSucc
      have hsum : (fun γ : ℝ ↦ ∑ k ∈ insert j s,
          Real.log (cdfSpacing (fun t ↦ t ^ γ) n u k.castSucc)) =
            (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u j.castSucc)) +
              fun γ : ℝ ↦ ∑ k ∈ s, Real.log (cdfSpacing (fun t ↦ t ^ γ) n u k.castSucc) := by
        ext γ; simp [Finset.sum_insert hjs]
      rw [hsum]
      exact hterm.add ih
  have hlast_sconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u (Fin.last n))) := by
    have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u (Fin.last n)))
        (fun γ : ℝ ↦ Real.log (1 - u jn ^ γ)) (Set.Ioi (0 : ℝ)) := by
      intro γ _
      dsimp only
      simp [cdfSpacing_apply, hn.ne', jn]
    exact (strictConcaveOn_log_one_sub_rpow (hu01 jn).1 (hu01 jn).2).congr heq.symm
  have htot_sconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun γ : ℝ ↦ ∑ i : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i)) := by
    have heq : (fun γ : ℝ ↦ ∑ i : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i)) =
        (fun γ : ℝ ↦ ∑ j : Fin n, Real.log (cdfSpacing (fun t ↦ t ^ γ) n u j.castSucc)) +
          fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u (Fin.last n)) := by
      ext γ; dsimp only [Pi.add_apply]; rw [Fin.sum_univ_castSucc]
    rw [heq]
    exact hinit_conc.add_strictConcaveOn hlast_sconc
  have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos n)
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [logProductOfSpacings_apply, smul_eq_mul]
  have hstep := htot_sconc.2 hx hy hne ha hb hab
  simp only [smul_eq_mul] at hstep
  calc ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
          Real.log (cdfSpacing (fun t ↦ t ^ (a * x + b * y)) n u i)
      > ((n + 1 : ℝ))⁻¹ *
          (a * ∑ i : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ x) n u i) +
            b * ∑ i : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ y) n u i)) :=
        mul_lt_mul_of_pos_left hstep hinv_pos
    _ = a * (((n + 1 : ℝ))⁻¹ *
          ∑ i : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ x) n u i)) +
        b * (((n + 1 : ℝ))⁻¹ *
          ∑ i : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ y) n u i)) := by
        ring

private lemma log_cdfSpacing_pow_nonpos {n : ℕ} {u : Fin n → ℝ} (hu_mono : StrictMono u)
    (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) {γ : ℝ} (hγ : 0 < γ) (i : Fin (n + 1)) :
    Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i) ≤ 0 := by
  have hpos := cdfSpacing_pow_pos hu_mono hu01 hγ i
  have hle : cdfSpacing (fun t ↦ t ^ γ) n u i ≤ 1 := by
    rw [← sum_cdfSpacing_eq_one (fun t ↦ t ^ γ) n u]
    exact Finset.single_le_sum (fun j _ ↦ (cdfSpacing_pow_pos hu_mono hu01 hγ j).le)
      (Finset.mem_univ i)
  exact Real.log_nonpos hpos.le hle

private lemma sum_log_cdfSpacing_pow_le {n : ℕ} {u : Fin n → ℝ} (hu_mono : StrictMono u)
    (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) {γ : ℝ} (hγ : 0 < γ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), Real.log (cdfSpacing (fun t ↦ t ^ γ) n u j) ≤
      Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i) := by
  have hneg := Finset.single_le_sum
    (f := fun j : Fin (n + 1) ↦ -Real.log (cdfSpacing (fun t ↦ t ^ γ) n u j))
    (fun j _ ↦ neg_nonneg.mpr (log_cdfSpacing_pow_nonpos hu_mono hu01 hγ j))
    (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib] at hneg
  linarith

private lemma tendsto_logProductOfSpacings_pow_atTop {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu_mono : StrictMono u) (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun γ : ℝ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u) atTop atBot := by
  let j0 : Fin n := ⟨0, hn⟩
  have hlog_neg : Real.log (u j0) < 0 := Real.log_neg (hu01 j0).1 (hu01 j0).2
  have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos n)
  have hbound : ∀ᶠ γ : ℝ in atTop,
      logProductOfSpacings (fun t ↦ t ^ γ) n u ≤ ((n + 1 : ℝ))⁻¹ * (γ * Real.log (u j0)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    rw [logProductOfSpacings_apply]
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
    have hsingle := sum_log_cdfSpacing_pow_le hu_mono hu01 hγ ⟨0, Nat.succ_pos n⟩
    rwa [cdfSpacing_zero hn, Real.log_rpow (hu01 j0).1] at hsingle
  have hlim : Tendsto (fun γ : ℝ ↦ ((n + 1 : ℝ))⁻¹ * (γ * Real.log (u j0))) atTop atBot := by
    have h1 : Tendsto (fun γ : ℝ ↦ γ * Real.log (u j0)) atTop atBot :=
      Tendsto.atTop_mul_const_of_neg hlog_neg tendsto_id
    simpa [mul_comm] using Tendsto.atBot_mul_const hinv_pos h1
  exact tendsto_atBot_mono' atTop hbound hlim

private lemma tendsto_logProductOfSpacings_pow_nhdsGT_zero {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu_mono : StrictMono u) (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun γ : ℝ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u) (𝓝[>] 0) atBot := by
  let jn : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos n)
  have hbound : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      logProductOfSpacings (fun t ↦ t ^ γ) n u ≤ ((n + 1 : ℝ))⁻¹ * Real.log (1 - u jn ^ γ) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [logProductOfSpacings_apply]
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
    have hsingle := sum_log_cdfSpacing_pow_le hu_mono hu01 hγ ⟨n, Nat.lt_succ_self n⟩
    rwa [cdfSpacing_last hn] at hsingle
  have hsub_tendsto : Tendsto (fun γ : ℝ ↦ 1 - u jn ^ γ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous fun γ : ℝ ↦ 1 - u jn ^ γ := by
        have h1 : (fun γ : ℝ ↦ 1 - u jn ^ γ) = fun γ ↦ 1 - Real.exp (Real.log (u jn) * γ) := by
          ext γ; rw [Real.rpow_def_of_pos (hu01 jn).1]
        rw [h1]; fun_prop
      have hlim0 : Tendsto (fun γ : ℝ ↦ 1 - u jn ^ γ) (𝓝 0) (𝓝 0) := by
        simpa [Real.rpow_zero] using (hcont.continuousAt (x := 0)).tendsto
      exact hlim0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      exact sub_pos.mpr (Real.rpow_lt_one (hu01 jn).1.le (hu01 jn).2 hγ)
  have hlim : Tendsto (fun γ : ℝ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (1 - u jn ^ γ)) (𝓝[>] 0) atBot := by
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hsub_tendsto
    simpa [mul_comm] using Tendsto.atBot_mul_const hinv_pos hlog
  exact tendsto_atBot_mono' (𝓝[>] 0) hbound hlim

private lemma continuousOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Ioi (0 : ℝ))) :
    ContinuousOn (fun γ : ℝ ↦ ∑ i ∈ s, f i γ) (Set.Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Unique interior maximizer of the Cheng--Amin log-product-of-spacings objective on $(0, \infty)$
for power-distorted families $F_\gamma(t) = t^\gamma$: for any nonempty strictly increasing sample
$u : \mathrm{Fin}\,n \to (0, 1)$, there exists a unique $\gamma^* \in (0, \infty)$ maximizing
$\gamma \mapsto H_n(t \mapsto t^\gamma, u)$ on $(0, \infty)$. -/
theorem existsUnique_isMaxOn_logProductOfSpacings_pow {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu_mono : StrictMono u) (hu01 : ∀ j : Fin n, u j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! γ ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun γ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u) (Set.Ioi (0 : ℝ)) γ := by
  let L : ℝ → ℝ := fun γ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u
  have hsconc := strictConcaveOn_logProductOfSpacings_pow hn hu_mono hu01
  have hcont : ContinuousOn L (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_const.mul (continuousOn_finset_sum_Ioi Finset.univ _ fun i _ ↦ ?_)
    by_cases hi0 : (i : ℕ) = 0
    · have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i))
          (fun γ : ℝ ↦ γ * Real.log (u ⟨0, hn⟩)) (Set.Ioi (0 : ℝ)) := by
        intro γ _; dsimp only; simp [cdfSpacing_apply, hi0, hn, Real.log_rpow (hu01 ⟨0, hn⟩).1]
      exact (continuousOn_id.mul continuousOn_const).congr heq
    · by_cases hin : (i : ℕ) = n
      · let jn : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        have hn0 : n ≠ 0 := hin ▸ hi0
        have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i))
            (fun γ : ℝ ↦ Real.log (1 - u jn ^ γ)) (Set.Ioi (0 : ℝ)) := by
          intro γ _; dsimp only; simp [cdfSpacing_apply, hin, hn0, jn]
        exact ContinuousOn.congr
          (fun γ hγ ↦ (hasDerivAt_log_one_sub_rpow (hu01 jn).1 (hu01 jn).2 hγ).continuousAt
            |>.continuousWithinAt) heq
      · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        have hilt : (i : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hin
        let jhi : Fin n := ⟨i, hilt⟩
        let jlo : Fin n := ⟨i - 1, (Nat.sub_lt hipos zero_lt_one).trans hilt⟩
        have hlo_lt_hi : u jlo < u jhi := hu_mono (Nat.sub_lt hipos zero_lt_one)
        have hr0 : 0 < u jlo / u jhi := div_pos (hu01 jlo).1 (hu01 jhi).1
        have hr1 : u jlo / u jhi < 1 := (div_lt_one (hu01 jhi).1).mpr hlo_lt_hi
        have heq : Set.EqOn (fun γ : ℝ ↦ Real.log (cdfSpacing (fun t ↦ t ^ γ) n u i))
            (fun γ : ℝ ↦ γ * Real.log (u jhi) + Real.log (1 - (u jlo / u jhi) ^ γ))
            (Set.Ioi (0 : ℝ)) := by
          intro γ (hγ : 0 < γ); dsimp only
          have hsp : cdfSpacing (fun t ↦ t ^ γ) n u i = u jhi ^ γ - u jlo ^ γ := by
            simp [cdfSpacing_apply, hi0, hin, jhi, jlo]
          have hfact : u jhi ^ γ - u jlo ^ γ = u jhi ^ γ * (1 - (u jlo / u jhi) ^ γ) := by
            rw [Real.div_rpow (hu01 jlo).1.le (hu01 jhi).1.le, mul_sub, mul_one,
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu01 jhi).1 γ).ne']
          rw [hsp, hfact, Real.log_mul (Real.rpow_pos_of_pos (hu01 jhi).1 γ).ne'
            (sub_pos.mpr (Real.rpow_lt_one hr0.le hr1 hγ)).ne',
            Real.log_rpow (hu01 jhi).1]
        exact ContinuousOn.congr ((continuousOn_id.mul continuousOn_const).add
          fun γ hγ ↦ (hasDerivAt_log_one_sub_rpow hr0 hr1 hγ).continuousAt.continuousWithinAt)
          heq
  have htop := tendsto_logProductOfSpacings_pow_atTop hn hu_mono hu01
  have hbot := tendsto_logProductOfSpacings_pow_nhdsGT_zero hn hu_mono hu01
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (htop.eventually (eventually_le_atBot (L 1)))
  let B : ℝ := max 1 B₀
  have hB_ge : ∀ γ ≥ B, L γ ≤ L 1 := fun γ hγ ↦ hB₀ γ ((le_max_right 1 B₀).trans hγ)
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).mp
    (hbot.eventually (eventually_le_atBot (L 1)))
  let a : ℝ := min (1 / 2) (δ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hδ_pos)
  have ha_lt_one : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ha_lt : ∀ γ ∈ Set.Ioo (0 : ℝ) a, L γ ≤ L 1 := by
    intro γ hγ
    refine hδ ⟨?_, hγ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ.1]
    exact lt_of_lt_of_le hγ.2 ((min_le_right (1 / 2) (δ / 2)).trans (half_lt_self hδ_pos).le)
  have hsub : Set.Icc a B ⊆ Set.Ioi (0 : ℝ) := fun γ hγ ↦ ha_pos.trans_le hγ.1
  have h1_mem : (1 : ℝ) ∈ Set.Icc a B := ⟨ha_lt_one.le, le_max_left 1 B₀⟩
  obtain ⟨γ₀, hγ₀_mem, hγ₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1, h1_mem⟩ (hcont.mono hsub)
  have hγ₀_global : IsMaxOn L (Set.Ioi (0 : ℝ)) γ₀ := by
    intro γ (hγ : 0 < γ)
    by_cases hlt_a : γ < a
    · exact (ha_lt γ ⟨hγ, hlt_a⟩).trans (hγ₀_max h1_mem)
    · by_cases hgt_B : B < γ
      · exact (hB_ge γ hgt_B.le).trans (hγ₀_max h1_mem)
      · exact hγ₀_max ⟨not_lt.mp hlt_a, not_lt.mp hgt_B⟩
  refine ⟨γ₀, ⟨hsub hγ₀_mem, hγ₀_global⟩, ?_⟩
  · rintro γ₁ ⟨hγ₁_pos, hγ₁_max⟩
    by_contra hne
    have hmid_mem : (1 / 2 : ℝ) • γ₁ + (1 / 2 : ℝ) • γ₀ ∈ Set.Ioi (0 : ℝ) := by
      simp only [smul_eq_mul, mem_Ioi]; linarith [show (0 : ℝ) < γ₁ from hγ₁_pos,
        show (0 : ℝ) < γ₀ from hsub hγ₀_mem]
    have hstrict := hsconc.2 hγ₁_pos (hsub hγ₀_mem) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    have hle1 : L ((1 / 2 : ℝ) * γ₁ + (1 / 2 : ℝ) * γ₀) ≤ L γ₁ := hγ₁_max hmid_mem
    have hle2 : L γ₁ ≤ L γ₀ := hγ₀_global hγ₁_pos
    change 1 / 2 * L γ₁ + 1 / 2 * L γ₀ < L (1 / 2 * γ₁ + 1 / 2 * γ₀) at hstrict
    linarith [hstrict, hle1, hle2]

/-- First-order optimality condition: at any interior maximizer $\gamma \in (0, \infty)$ of
$\gamma \mapsto H_n(t \mapsto t^\gamma, u)$, the derivative vanishes. -/
theorem deriv_logProductOfSpacings_pow_eq_zero_of_isMaxOn {n : ℕ} {u : Fin n → ℝ} {γ : ℝ}
    (hγ : γ ∈ Set.Ioi (0 : ℝ))
    (hmax : IsMaxOn (fun γ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u) (Set.Ioi (0 : ℝ)) γ) :
    deriv (fun γ ↦ logProductOfSpacings (fun t ↦ t ^ γ) n u) γ = 0 :=
  (hmax.isLocalMax (isOpen_Ioi.mem_nhds hγ)).deriv_eq_zero

/-- Concrete non-vacuity witness for power-family maximum product of spacings on a single
observation $u_0 = 1/2$: there exists a unique maximizer $\gamma^* \in (0, \infty)$ and its
score derivative vanishes. -/
theorem existsUnique_isMaxOn_logProductOfSpacings_pow_one_half :
    ∃! γ ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun γ ↦ logProductOfSpacings (fun t ↦ t ^ γ) 1 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))
        (Set.Ioi (0 : ℝ)) γ ∧
        deriv (fun γ ↦ logProductOfSpacings (fun t ↦ t ^ γ) 1 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) γ =
          0 := by
  have hmono : StrictMono (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := fun i j hij ↦
    absurd (Subsingleton.elim i j) hij.ne
  have h01 : ∀ j : Fin 1, (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  obtain ⟨γ, ⟨hγ, hmax⟩, huniq⟩ :=
    existsUnique_isMaxOn_logProductOfSpacings_pow zero_lt_one hmono h01
  exact ⟨γ, ⟨hγ, hmax, deriv_logProductOfSpacings_pow_eq_zero_of_isMaxOn hγ hmax⟩,
    fun γ' ⟨hγ', hmax', _⟩ ↦ huniq γ' ⟨hγ', hmax'⟩⟩

end ProductOfSpacings

end ProbabilityTheory
