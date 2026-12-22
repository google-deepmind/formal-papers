module

public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Survival.Defs

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Survival Sklar's Theorem, Density Factorization, and Copula Convolutions

This module develops the survival counterpart of Sklar's representation, uniqueness, and monotone
invariance theorem, strict-antitone duality between `sklarCopula` and `survivalCopula`,
mixed-partial copula density factorization, and C-convolution survival integral representations on
`ℝ` and `[0, ∞)` for bivariate random vectors admitting a joint Lebesgue density.

## Main declarations

* `ProbabilityTheory.survivalUnit`, `ProbabilityTheory.dense_range_survivalUnit`: unit-interval
  survival function and density of its range in `unitInterval` for atomless laws.
* `ProbabilityTheory.survivalCopula`, `ProbabilityTheory.jointSurvival_eq_survivalCopula`,
  `ProbabilityTheory.eq_survivalCopula_of_jointSurvival_eq`,
  `ProbabilityTheory.existsUnique_copula_jointSurvival`: survival Sklar representation and
  uniqueness theorem for atomless marginals.
* `ProbabilityTheory.survivalCopula_map_prodMap`,
  `ProbabilityTheory.sklarCopula_map_prodMap_of_strictAnti`,
  `ProbabilityTheory.survivalCopula_map_prodMap_of_strictAnti`: strict-monotone invariance and
  strict-antitone duality swapping `sklarCopula` and `survivalCopula`.
* `ProbabilityTheory.hasDerivAt_deriv_jointCdf_of_copula`,
  `ProbabilityTheory.deriv_deriv_jointCdf_of_copula`,
  `ProbabilityTheory.hasDerivAt_deriv_jointSurvival_of_survivalCopula`,
  `ProbabilityTheory.deriv_deriv_jointSurvival_of_survivalCopula`: mixed-partial copula density
  factorization for joint CDFs and joint survival functions.
* `ProbabilityTheory.setIntegral_Ioi_of_hasDerivAt_comp_survival`,
  `ProbabilityTheory.survivalFun_add_eq_integral_copulaPartial`,
  `ProbabilityTheory.survivalFun_add_eq_integral_of_copulaDensity`,
  `ProbabilityTheory.survivalFun_add_eq_add_setIntegral_Icc_copulaPartial`,
  `ProbabilityTheory.survivalFun_add_eq_add_setIntegral_Icc_of_copulaDensity`,
  `ProbabilityTheory.survivalFun_add_eq_integral_of_prodPDF`,
  `ProbabilityTheory.survivalFun_add_eq_add_setIntegral_Icc_of_prodPDF`: tail-FTC reduction,
  general and nonnegative C-convolution survival integrals, and independence specializations.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace MeasureTheory.Measure

/-- Pushforward of an atomless real measure along a strictly antitone map has null singletons. -/
theorem nullSingletonClass_map_of_strictAnti (μ : Measure ℝ) [NullSingletonClass μ] {φ : ℝ → ℝ}
    (hφ : StrictAnti φ) : NullSingletonClass (μ.map φ) :=
  nullSingletonClass_map_of_injective hφ.antitone.measurable.aemeasurable hφ.injective

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 1. Unit-Interval Survival Function and Survival Sklar's Theorem -/

section SurvivalSklar

/-- The univariate survival function `ProbabilityTheory.survivalFun μ x` bundled into
`unitInterval`. -/
def survivalUnit (μ : Measure ℝ) (x : ℝ) : unitInterval :=
  ⟨survivalFun μ x, survivalFun_nonneg μ x, survivalFun_le_one μ x⟩

/-- Definitional unfolding of `ProbabilityTheory.survivalUnit`. -/
theorem survivalUnit_def (μ : Measure ℝ) (x : ℝ) :
    survivalUnit μ x = ⟨survivalFun μ x, survivalFun_nonneg μ x, survivalFun_le_one μ x⟩ := (rfl)

/-- Coercion of `survivalUnit μ x` to `ℝ` equals `survivalFun μ x`. -/
@[simp, grind =]
theorem coe_survivalUnit (μ : Measure ℝ) (x : ℝ) : (survivalUnit μ x : ℝ) = survivalFun μ x := (rfl)

/-- Clamping `survivalFun μ x` into `unitInterval` recovers `survivalUnit μ x`. -/
@[simp]
theorem projIcc_survivalFun (μ : Measure ℝ) (x : ℝ) :
    Set.projIcc 0 1 zero_le_one (survivalFun μ x) = survivalUnit μ x :=
  projIcc_of_mem zero_le_one ⟨survivalFun_nonneg μ x, survivalFun_le_one μ x⟩

/-- Unit-interval survival duality: `survivalUnit μ x = unitInterval.symm (cdfUnit μ x)`. -/
theorem survivalUnit_eq_symm_cdfUnit (μ : Measure ℝ) (x : ℝ) :
    survivalUnit μ x = unitInterval.symm (cdfUnit μ x) :=
  Subtype.ext (by rw [coe_survivalUnit, survivalFun_def, unitInterval.coe_symm_eq, coe_cdfUnit])

/-- Applying `unitInterval.symm` to `survivalUnit μ x` recovers `cdfUnit μ x`. -/
@[simp]
theorem symm_survivalUnit (μ : Measure ℝ) (x : ℝ) :
    unitInterval.symm (survivalUnit μ x) = cdfUnit μ x := by
  rw [survivalUnit_eq_symm_cdfUnit, unitInterval.symm_symm]

/-- The unit-interval survival function is antitone. -/
theorem antitone_survivalUnit (μ : Measure ℝ) : Antitone (survivalUnit μ) :=
  fun _ _ h ↦ antitone_survivalFun μ h

/-- For a continuous (atomless) Borel probability measure `ν` on `ℝ`, the range of its
unit-interval survival function `survivalUnit ν` is dense in `unitInterval`. -/
theorem dense_range_survivalUnit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Dense (Set.range (survivalUnit ν)) := by
  have hcomp : survivalUnit ν = unitInterval.symm ∘ cdfUnit ν :=
    funext (survivalUnit_eq_symm_cdfUnit ν)
  have hsurj : Function.Surjective unitInterval.symm :=
    Function.LeftInverse.surjective unitInterval.symm_symm
  have hcont : Continuous unitInterval.symm :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _
  rw [hcomp]
  exact hsurj.denseRange.comp (dense_range_cdfUnit ν) hcont

/-- The **survival copula** `(sklarCopula π).survival` of a bivariate probability measure `π` on
`ℝ × ℝ` with atomless marginals `π.fst` and `π.snd`. -/
def survivalCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : Copula :=
  (sklarCopula π).survival

/-- Definitional unfolding of `ProbabilityTheory.survivalCopula`. -/
theorem survivalCopula_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    survivalCopula π = (sklarCopula π).survival := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.survivalCopula` on `unitInterval × unitInterval`. -/
@[simp, grind =]
theorem survivalCopula_apply (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (u v : unitInterval) :
    survivalCopula π u v =
      (u : ℝ) + v - 1 + sklarCopula π (unitInterval.symm u) (unitInterval.symm v) := by
  rw [survivalCopula_def, Copula.survival_apply]

/-- Taking the survival dual of `survivalCopula π` recovers `sklarCopula π`. -/
@[simp]
theorem survivalCopula_survival (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (survivalCopula π).survival = sklarCopula π :=
  Copula.survival_survival (sklarCopula π)

/-- **Survival Sklar representation**: for any probability measure `π` on `ℝ × ℝ` with atomless
marginals, `jointSurvival π x y = survivalCopula π (survivalUnit π.fst x) (survivalUnit π.snd y)`.
-/
theorem jointSurvival_eq_survivalCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    jointSurvival π x y = survivalCopula π (survivalUnit π.fst x) (survivalUnit π.snd y) := by
  rw [jointSurvival_eq, survivalCopula_apply, symm_survivalUnit, symm_survivalUnit,
    coe_survivalUnit, coe_survivalUnit, survivalFun_def, survivalFun_def,
    jointCdf_eq_sklarCopula]
  ring

/-- Clamped `ℝ × ℝ` form of Sklar's representation:
`jointCdf π x y = (sklarCopula π).cdf (cdf π.fst x) (cdf π.snd y)`. -/
theorem jointCdf_eq_sklarCopula_cdf (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    jointCdf π x y = (sklarCopula π).cdf (cdf π.fst x) (cdf π.snd y) := by
  rw [jointCdf_eq_sklarCopula, Copula.cdf_def, projIcc_cdf, projIcc_cdf]

/-- Clamped `ℝ × ℝ` form of survival Sklar's representation:
`jointSurvival π x y = (survivalCopula π).cdf (survivalFun π.fst x) (survivalFun π.snd y)`. -/
theorem jointSurvival_eq_survivalCopula_cdf (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    jointSurvival π x y = (survivalCopula π).cdf (survivalFun π.fst x) (survivalFun π.snd y) := by
  rw [jointSurvival_eq_survivalCopula, Copula.cdf_def, projIcc_survivalFun, projIcc_survivalFun]

/-- **Uniqueness of the survival copula**: any bivariate copula `C` representing `jointSurvival π`
at the marginal survival functions of an atomless-marginal probability measure `π` equals
`survivalCopula π`. -/
theorem eq_survivalCopula_of_jointSurvival_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {C : Copula}
    (hC : ∀ x y : ℝ, jointSurvival π x y = C (survivalUnit π.fst x) (survivalUnit π.snd y)) :
    C = survivalCopula π := by
  have hd_prod : Dense (Set.range (Prod.map (survivalUnit π.fst) (survivalUnit π.snd))) := by
    rw [Set.range_prodMap]
    exact (dense_range_survivalUnit π.fst).prod (dense_range_survivalUnit π.snd)
  have hfun : Function.uncurry C = Function.uncurry (survivalCopula π) := by
    refine Continuous.ext_on hd_prod C.continuous_uncurry (survivalCopula π).continuous_uncurry ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Prod.map_apply]
    rw [← hC x y, jointSurvival_eq_survivalCopula]
  ext u v; exact congrFun hfun (u, v)

/-- **Survival Sklar representation and uniqueness theorem**: for every probability measure `π` on
`ℝ × ℝ` with atomless marginals `π.fst` and `π.snd`, there exists a unique bivariate copula `C`
such that `jointSurvival π x y = C (survivalUnit π.fst x) (survivalUnit π.snd y)` for all
`x, y : ℝ`. -/
theorem existsUnique_copula_jointSurvival (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    ∃! C : Copula, ∀ x y : ℝ,
      jointSurvival π x y = C (survivalUnit π.fst x) (survivalUnit π.snd y) :=
  ⟨survivalCopula π, jointSurvival_eq_survivalCopula π,
    fun _ hC ↦ eq_survivalCopula_of_jointSurvival_eq π hC⟩

/-- Survival copula of `μ.prod ν` (with atomless marginals) is `Copula.indep`. -/
@[simp]
theorem survivalCopula_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    survivalCopula (μ.prod ν) = Copula.indep := by
  rw [survivalCopula_def, sklarCopula_prod, Copula.survival_indep]

/-- Survival copula of `μ.quantileCoupling ν` (with atomless marginals) is `Copula.frechetUpper`.
-/
@[simp]
theorem survivalCopula_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    survivalCopula (μ.quantileCoupling ν) = Copula.frechetUpper := by
  rw [survivalCopula_def, sklarCopula_quantileCoupling, Copula.survival_frechetUpper]

/-- Survival copula of `μ.antitheticCoupling ν` (with atomless marginals) is `Copula.frechetLower`.
-/
@[simp]
theorem survivalCopula_antitheticCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    survivalCopula (μ.antitheticCoupling ν) = Copula.frechetLower := by
  rw [survivalCopula_def, sklarCopula_antitheticCoupling, Copula.survival_frechetLower]

/-- **Strict monotone invariance of the survival copula**: pushing a bivariate probability measure
`π` with atomless marginals forward along `Prod.map φ ψ` for strictly increasing maps
`φ, ψ : ℝ → ℝ` leaves `survivalCopula` invariant. -/
theorem survivalCopula_map_prodMap (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
        hψ.injective) = survivalCopula π := by
  rw [survivalCopula_def, survivalCopula_def, sklarCopula_map_prodMap π hφ hψ]

private lemma fst_map_prodMap' (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).fst = π.fst.map φ := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hφ.prodMap hψ),
    Measure.map_map hφ measurable_fst]; rfl

private lemma snd_map_prodMap' (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).snd = π.snd.map ψ := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hφ.prodMap hψ),
    Measure.map_map hψ measurable_snd]; rfl

private lemma cdfUnit_map_strictAnti (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {φ : ℝ → ℝ} (hφ : StrictAnti φ) (x : ℝ) :
    cdfUnit (μ.map φ) (φ x) = survivalUnit μ x := by
  ext
  rw [coe_cdfUnit, coe_survivalUnit, survivalFun_eq_measureReal_Ioi,
    μ.cdf_map φ hφ.antitone.measurable.aemeasurable]
  have hpre : φ ⁻¹' Set.Iic (φ x) = Set.Ici x := by
    ext t; simp [hφ.le_iff_ge]
  rw [hpre]
  refine (measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self ?_).symm
  have hsdiff : Set.Ici x \ Set.Ioi x = {x} := by
    ext t; simp [le_antisymm_iff]
  rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- **Strict-antitone duality for Sklar's copula**: pushing a bivariate probability measure `π`
with atomless marginals forward along `Prod.map φ ψ` for strictly decreasing maps `φ, ψ : ℝ → ℝ`
turns `sklarCopula` into `survivalCopula π`. -/
theorem sklarCopula_map_prodMap_of_strictAnti (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.antitone.measurable
        hψ.injective) = survivalCopula π := by
  have hφm : Measurable φ := hφ.antitone.measurable
  have hψm : Measurable ψ := hψ.antitone.measurable
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).fst :=
    nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).snd :=
    nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective
  refine eq_survivalCopula_of_jointSurvival_eq π fun x y ↦ ?_
  have hrep := jointCdf_eq_sklarCopula (π.map (Prod.map φ ψ)) (φ x) (ψ y)
  rw [fst_map_prodMap' π hφm hψm, snd_map_prodMap' π hφm hψm,
    cdfUnit_map_strictAnti π.fst hφ x, cdfUnit_map_strictAnti π.snd hψ y] at hrep
  rw [← hrep, jointSurvival_def, jointCdf_def,
    map_measureReal_apply (hφm.prodMap hψm) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.map φ ψ ⁻¹' (Set.Iic (φ x) ×ˢ Set.Iic (ψ y)) = Set.Ici x ×ˢ Set.Ici y := by
    ext ⟨a, b⟩; simp [hφ.le_iff_ge, hψ.le_iff_ge]
  rw [hpre]
  refine measureReal_eq_measureReal_of_null_sdiff
    (Set.prod_mono Set.Ioi_subset_Ici_self Set.Ioi_subset_Ici_self) ?_
  rw [measureReal_eq_zero_iff]
  have hsub : (Set.Ici x ×ˢ Set.Ici y) \ (Set.Ioi x ×ˢ Set.Ioi y) ⊆
      ({x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y}) := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    simp only [mem_prod, mem_Ioi, not_and_or, not_lt] at hnot
    rcases hnot with hax | hby
    · exact Or.inl ⟨le_antisymm hax ha, trivial⟩
    · exact Or.inr ⟨trivial, le_antisymm hby hb⟩
  have hnull₁ : π ({x} ×ˢ Set.univ) = 0 := by
    rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton x)]; exact measure_singleton x
  have hnull₂ : π (Set.univ ×ˢ {y}) = 0 := by
    rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton y)]; exact measure_singleton y
  exact measure_mono_null hsub (measure_union_null hnull₁ hnull₂)

/-- **Strict-antitone duality for the survival copula**: pushing a bivariate probability measure `π`
with atomless marginals forward along `Prod.map φ ψ` for strictly decreasing maps `φ, ψ : ℝ → ℝ`
turns `survivalCopula` into `sklarCopula π`. -/
theorem survivalCopula_map_prodMap_of_strictAnti (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.antitone.measurable
        hψ.injective) = sklarCopula π := by
  rw [survivalCopula_def, sklarCopula_map_prodMap_of_strictAnti π hφ hψ, survivalCopula_survival]

/-- Atomic non-uniqueness witness for survival Sklar's equation: for `Measure.dirac (a, b)`,
*every* bivariate copula `C` represents `jointSurvival (Measure.dirac (a, b))` simultaneously. -/
theorem jointSurvival_dirac_eq_copula_survivalUnit (a b : ℝ) (C : Copula) (x y : ℝ) :
    jointSurvival (Measure.dirac (a, b)) x y =
      C (survivalUnit (Measure.dirac (a, b)).fst x)
        (survivalUnit (Measure.dirac (a, b)).snd y) := by
  have hsurv (c z : ℝ) : survivalUnit (Measure.dirac c) z = if z < c then 1 else 0 := by
    ext; rw [coe_survivalUnit, survivalFun_dirac]; split_ifs <;> simp
  rw [(show (Measure.dirac (a, b)).fst = Measure.dirac a by
      rw [Measure.fst, Measure.map_dirac' measurable_fst]),
    (show (Measure.dirac (a, b)).snd = Measure.dirac b by
      rw [Measure.snd, Measure.map_dirac' measurable_snd]),
    hsurv, hsurv, jointSurvival_def, measureReal_def,
    Measure.dirac_apply' (a, b) (measurableSet_Ioi.prod measurableSet_Ioi)]
  by_cases hxa : x < a <;> by_cases hyb : y < b <;> simp [hxa, hyb]

end SurvivalSklar

/-! ### 2. Copula Density Factorization and General C-Convolution Survival Integrals -/

section CopulaDensityAndConvolution

/-- Derivative `-f` of `survivalFun μ` at `x` from `HasDerivAt (cdf μ) f x`. -/
theorem hasDerivAt_survivalFun_of_hasDerivAt_cdf {μ : Measure ℝ} {f x : ℝ}
    (hf : HasDerivAt (cdf μ) f x) : HasDerivAt (survivalFun μ) (-f) x := by
  have hfun : survivalFun μ = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
  rw [hfun]
  exact hf.const_sub 1

private lemma hasDerivAt_deriv_comp_two {K : ℝ → ℝ → ℝ} {K₂ G₁ G₂ : ℝ → ℝ}
    {c g₁ g₂ x y : ℝ}
    (hK₂ : ∀ᶠ u in 𝓝 (G₁ x), HasDerivAt (fun v ↦ K u v) (K₂ u) (G₂ y))
    (hK₁₂ : HasDerivAt K₂ c (G₁ x))
    (hG₁ : HasDerivAt G₁ g₁ x) (hG₂ : HasDerivAt G₂ g₂ y) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ K (G₁ u) (G₂ v)) y) (c * g₁ * g₂) x := by
  have hev : (fun u ↦ deriv (fun v ↦ K (G₁ u) (G₂ v)) y) =ᶠ[𝓝 x]
      fun u ↦ K₂ (G₁ u) * g₂ := by
    filter_upwards [hG₁.continuousAt.eventually hK₂] with u hu
    exact (HasDerivAt.comp y hu hG₂).deriv
  exact ((HasDerivAt.comp x hK₁₂ hG₁).mul_const g₂).congr_of_eventuallyEq hev

/-- Mixed-partial `HasDerivAt` copula density factorization for `jointCdf π`: when
`jointCdf π u v = C.cdf (cdf π.fst u) (cdf π.snd v)` with partial derivative `C₂` of `C.cdf` near
`cdf π.fst x` at `cdf π.snd y`, mixed partial `c = C₂'(cdf π.fst x)`, and marginal densities
`f₁, f₂`, the iterated derivative of `jointCdf π` has value `c * f₁ * f₂`. -/
theorem hasDerivAt_deriv_jointCdf_of_copula {π : Measure (ℝ × ℝ)} {C : Copula}
    {C₂ : ℝ → ℝ} {c f₁ f₂ x y : ℝ}
    (hrep : ∀ u v, jointCdf π u v = C.cdf (cdf π.fst u) (cdf π.snd v))
    (hC₂ : ∀ᶠ u in 𝓝 (cdf π.fst x), HasDerivAt (fun v ↦ C.cdf u v) (C₂ u) (cdf π.snd y))
    (hC₁₂ : HasDerivAt C₂ c (cdf π.fst x))
    (hf₁ : HasDerivAt (cdf π.fst) f₁ x) (hf₂ : HasDerivAt (cdf π.snd) f₂ y) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ jointCdf π u v) y) (c * f₁ * f₂) x := by
  have hfun : (fun u ↦ deriv (fun v ↦ jointCdf π u v) y) =
      fun u ↦ deriv (fun v ↦ C.cdf (cdf π.fst u) (cdf π.snd v)) y := by
    ext u; congr 1; ext v; exact hrep u v
  rw [hfun]
  exact hasDerivAt_deriv_comp_two hC₂ hC₁₂ hf₁ hf₂

/-- Mixed-partial `deriv` copula density factorization for `jointCdf π`:
`∂₁ ∂₂ jointCdf π (x, y) = c * f₁ * f₂`. -/
theorem deriv_deriv_jointCdf_of_copula {π : Measure (ℝ × ℝ)} {C : Copula}
    {C₂ : ℝ → ℝ} {c f₁ f₂ x y : ℝ}
    (hrep : ∀ u v, jointCdf π u v = C.cdf (cdf π.fst u) (cdf π.snd v))
    (hC₂ : ∀ᶠ u in 𝓝 (cdf π.fst x), HasDerivAt (fun v ↦ C.cdf u v) (C₂ u) (cdf π.snd y))
    (hC₁₂ : HasDerivAt C₂ c (cdf π.fst x))
    (hf₁ : HasDerivAt (cdf π.fst) f₁ x) (hf₂ : HasDerivAt (cdf π.snd) f₂ y) :
    deriv (fun u ↦ deriv (fun v ↦ jointCdf π u v) y) x = c * f₁ * f₂ :=
  (hasDerivAt_deriv_jointCdf_of_copula hrep hC₂ hC₁₂ hf₁ hf₂).deriv

/-- Atomless-marginal copula density factorization for `jointCdf π` via `sklarCopula π`. -/
theorem deriv_deriv_jointCdf_eq_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {C₂ : ℝ → ℝ} {c f₁ f₂ x y : ℝ}
    (hC₂ : ∀ᶠ u in 𝓝 (cdf π.fst x),
      HasDerivAt (fun v ↦ (sklarCopula π).cdf u v) (C₂ u) (cdf π.snd y))
    (hC₁₂ : HasDerivAt C₂ c (cdf π.fst x))
    (hf₁ : HasDerivAt (cdf π.fst) f₁ x) (hf₂ : HasDerivAt (cdf π.snd) f₂ y) :
    deriv (fun u ↦ deriv (fun v ↦ jointCdf π u v) y) x = c * f₁ * f₂ :=
  deriv_deriv_jointCdf_of_copula (jointCdf_eq_sklarCopula_cdf π) hC₂ hC₁₂ hf₁ hf₂

/-- Mixed-partial `HasDerivAt` survival copula density factorization for `jointSurvival π`: when
`jointSurvival π u v = Cs.cdf (survivalFun π.fst u) (survivalFun π.snd v)` with partial derivative
`C₂` near `survivalFun π.fst x` at `survivalFun π.snd y`, mixed partial
`c = C₂'(survivalFun π.fst x)`, and marginal survival derivatives `-f₁, -f₂`, the iterated
derivative of `jointSurvival π` has value `c * f₁ * f₂`. -/
theorem hasDerivAt_deriv_jointSurvival_of_survivalCopula {π : Measure (ℝ × ℝ)} {Cs : Copula}
    {C₂ : ℝ → ℝ} {c f₁ f₂ x y : ℝ}
    (hrep : ∀ u v, jointSurvival π u v = Cs.cdf (survivalFun π.fst u) (survivalFun π.snd v))
    (hC₂ : ∀ᶠ u in 𝓝 (survivalFun π.fst x),
      HasDerivAt (fun v ↦ Cs.cdf u v) (C₂ u) (survivalFun π.snd y))
    (hC₁₂ : HasDerivAt C₂ c (survivalFun π.fst x))
    (hf₁ : HasDerivAt (survivalFun π.fst) (-f₁) x)
    (hf₂ : HasDerivAt (survivalFun π.snd) (-f₂) y) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ jointSurvival π u v) y) (c * f₁ * f₂) x := by
  have hfun : (fun u ↦ deriv (fun v ↦ jointSurvival π u v) y) =
      fun u ↦ deriv (fun v ↦ Cs.cdf (survivalFun π.fst u) (survivalFun π.snd v)) y := by
    ext u; congr 1; ext v; exact hrep u v
  rw [hfun, show c * f₁ * f₂ = c * (-f₁) * (-f₂) by ring]
  exact hasDerivAt_deriv_comp_two hC₂ hC₁₂ hf₁ hf₂

/-- Mixed-partial `deriv` survival copula density factorization for `jointSurvival π`:
`∂₁ ∂₂ jointSurvival π (x, y) = c * f₁ * f₂`. -/
theorem deriv_deriv_jointSurvival_of_survivalCopula {π : Measure (ℝ × ℝ)} {Cs : Copula}
    {C₂ : ℝ → ℝ} {c f₁ f₂ x y : ℝ}
    (hrep : ∀ u v, jointSurvival π u v = Cs.cdf (survivalFun π.fst u) (survivalFun π.snd v))
    (hC₂ : ∀ᶠ u in 𝓝 (survivalFun π.fst x),
      HasDerivAt (fun v ↦ Cs.cdf u v) (C₂ u) (survivalFun π.snd y))
    (hC₁₂ : HasDerivAt C₂ c (survivalFun π.fst x))
    (hf₁ : HasDerivAt (survivalFun π.fst) (-f₁) x)
    (hf₂ : HasDerivAt (survivalFun π.snd) (-f₂) y) :
    deriv (fun u ↦ deriv (fun v ↦ jointSurvival π u v) y) x = c * f₁ * f₂ :=
  (hasDerivAt_deriv_jointSurvival_of_survivalCopula hrep hC₂ hC₁₂ hf₁ hf₂).deriv

/-- Atomless-marginal survival copula density factorization for `jointSurvival π` via
`survivalCopula π`. -/
theorem deriv_deriv_jointSurvival_eq_survivalCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {C₂ : ℝ → ℝ} {c f₁ f₂ x y : ℝ}
    (hC₂ : ∀ᶠ u in 𝓝 (survivalFun π.fst x),
      HasDerivAt (fun v ↦ (survivalCopula π).cdf u v) (C₂ u) (survivalFun π.snd y))
    (hC₁₂ : HasDerivAt C₂ c (survivalFun π.fst x))
    (hf₁ : HasDerivAt (survivalFun π.fst) (-f₁) x)
    (hf₂ : HasDerivAt (survivalFun π.snd) (-f₂) y) :
    deriv (fun u ↦ deriv (fun v ↦ jointSurvival π u v) y) x = c * f₁ * f₂ :=
  deriv_deriv_jointSurvival_of_survivalCopula (jointSurvival_eq_survivalCopula_cdf π) hC₂ hC₁₂
    hf₁ hf₂

private lemma tendsto_neg_comp_survival {S₂ C₁ : ℝ → ℝ}
    (hS₂_nn : ∀ᶠ y in atTop, 0 ≤ S₂ y) (hS₂_lim : Tendsto S₂ atTop (𝓝 0))
    (hC₁_cont : ContinuousWithinAt C₁ (Set.Ici 0) 0) (hC₁_zero : C₁ 0 = 0) :
    Tendsto (-fun y ↦ C₁ (S₂ y)) atTop (𝓝 0) := by
  have hS₂_within : Tendsto S₂ atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S₂ hS₂_lim hS₂_nn
  have h0 : Tendsto (fun y ↦ C₁ (S₂ y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC₁_zero] using hC₁_cont.tendsto.comp hS₂_within
  have hneg_eq : (-fun y ↦ C₁ (S₂ y)) = fun y ↦ -C₁ (S₂ y) := funext fun y ↦ Pi.neg_apply _ y
  rw [hneg_eq]
  simpa only [neg_zero] using h0.neg

/-- **1D tail-FTC identity for copula-partial survival integrals**: if `S₂` is eventually
nonnegative and tends to `0` at `+∞`, `C₁` is right-continuous at `0` with `C₁ 0 = 0`,
`y ↦ C₁ (S₂ y)` is right-continuous at `a` and has derivative `-f₂ y * c (S₂ y)` on `(a, ∞)`, and
`y ↦ f₂ y * c (S₂ y)` is integrable on `(a, ∞)`, then
`∫ y in Set.Ioi a, f₂ y * c (S₂ y) = C₁ (S₂ a)`. -/
theorem setIntegral_Ioi_of_hasDerivAt_comp_survival {S₂ f₂ C₁ c : ℝ → ℝ} {a : ℝ}
    (hS₂_nn : ∀ᶠ y in atTop, 0 ≤ S₂ y)
    (hS₂_lim : Tendsto S₂ atTop (𝓝 0))
    (hC₁_cont : ContinuousWithinAt C₁ (Set.Ici 0) 0)
    (hC₁_zero : C₁ 0 = 0)
    (hcont : ContinuousWithinAt (fun y ↦ C₁ (S₂ y)) (Set.Ici a) a)
    (hderiv : ∀ y ∈ Set.Ioi a, HasDerivAt (fun t ↦ C₁ (S₂ t)) (-f₂ y * c (S₂ y)) y)
    (hint : IntegrableOn (fun y ↦ f₂ y * c (S₂ y)) (Set.Ioi a)) :
    ∫ y in Set.Ioi a, f₂ y * c (S₂ y) = C₁ (S₂ a) := by
  have hlim := tendsto_neg_comp_survival hS₂_nn hS₂_lim hC₁_cont hC₁_zero
  have hderiv_neg : ∀ y ∈ Set.Ioi a,
      HasDerivAt (-fun t ↦ C₁ (S₂ t)) (f₂ y * c (S₂ y)) y := fun y hy ↦ by
    simpa only [neg_mul, neg_neg] using (hderiv y hy).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont.neg hderiv_neg hint hlim
  simpa only [Pi.neg_apply, zero_sub, neg_neg] using hftc

/-- Nonnegative-integrand variant of `setIntegral_Ioi_of_hasDerivAt_comp_survival`, deriving
integrability on `(a, ∞)` automatically from `0 ≤ f₂ y * c (S₂ y)`. -/
theorem setIntegral_Ioi_of_hasDerivAt_comp_survival_of_nonneg {S₂ f₂ C₁ c : ℝ → ℝ} {a : ℝ}
    (hS₂_nn : ∀ᶠ y in atTop, 0 ≤ S₂ y)
    (hS₂_lim : Tendsto S₂ atTop (𝓝 0))
    (hC₁_cont : ContinuousWithinAt C₁ (Set.Ici 0) 0)
    (hC₁_zero : C₁ 0 = 0)
    (hcont : ContinuousWithinAt (fun y ↦ C₁ (S₂ y)) (Set.Ici a) a)
    (hderiv : ∀ y ∈ Set.Ioi a, HasDerivAt (fun t ↦ C₁ (S₂ t)) (-f₂ y * c (S₂ y)) y)
    (hnn : ∀ y ∈ Set.Ioi a, 0 ≤ f₂ y * c (S₂ y)) :
    ∫ y in Set.Ioi a, f₂ y * c (S₂ y) = C₁ (S₂ a) := by
  have hlim := tendsto_neg_comp_survival hS₂_nn hS₂_lim hC₁_cont hC₁_zero
  have hderiv_neg : ∀ y ∈ Set.Ioi a,
      HasDerivAt (-fun t ↦ C₁ (S₂ t)) (f₂ y * c (S₂ y)) y := fun y hy ↦ by
    simpa only [neg_mul, neg_neg] using (hderiv y hy).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hcont.neg hderiv_neg hnn hlim
  simpa only [Pi.neg_apply, zero_sub, neg_neg] using hftc

private lemma setIntegral_Ioi_shear_eq_sub' (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    (∫ v in Set.Ioi s, f x (v - x)) = ∫ y in Set.Ioi (s - x), f x y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (Set.Ioi (s - x)).indicator (f x) y) x)
  congr 1; ext v
  by_cases hv : v ∈ Set.Ioi s
  · rw [indicator_of_mem hv, indicator_of_mem (sub_lt_sub_right hv x)]
  · rw [indicator_of_notMem hv,
      indicator_of_notMem (fun hm ↦ hv ((sub_lt_sub_iff_right x).mp hm))]

private lemma survivalFun_map_eq_toReal_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (s : ℝ) :
    survivalFun (P.map Z) s = (P {ω | s < Z ω}).toReal := by
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply hZ measurableSet_Ioi, measureReal_def]
  rfl

/-- Under `HasBivariatePDF X Y P f` on a probability space, the survival function of `X + Y`
equals the iterated tail integral `∫ x, ∫ y in Set.Ioi (s - x), f x y`. -/
theorem HasBivariatePDF.survivalFun_add_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) (s : ℝ) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s = ∫ x, ∫ y in Set.Ioi (s - x), f x y := by
  have hmeas_add : Measurable fun ω ↦ X ω + Y ω := h.measurable_left.add h.measurable_right
  rw [survivalFun_map_eq_toReal_Ioi hmeas_add s]
  have hset : {ω | s < X ω + Y ω} = {ω | X ω ∈ (Set.univ : Set ℝ) ∧ X ω + Y ω ∈ Set.Ioi s} := by
    ext ω; simp
  rw [hset, h.shear_add.toReal_measure_prod_mem MeasurableSet.univ measurableSet_Ioi,
    Measure.restrict_univ]
  simp_rw [setIntegral_Ioi_shear_eq_sub']

/-- **General C-convolution survival integral on `ℝ`**: if `(X, Y)` satisfies
`HasBivariatePDF X Y P f` on a probability space and the conditional tail slice satisfies
`∫ y in Set.Ioi (s - x), f x y = f₁ x * C₁ (S_X x) (S_Y (s - x))` for Lebesgue-a.e. `x`, then
`S_{X + Y}(s) = ∫ x, f₁ x * C₁ (S_X x) (S_Y (s - x))`. -/
theorem survivalFun_add_eq_integral_copulaPartial {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ → ℝ}
    {f₁ : ℝ → ℝ} {C₁ : ℝ → ℝ → ℝ} {s : ℝ}
    (h : HasBivariatePDF X Y P f)
    (hslice : ∀ᵐ x ∂(volume : Measure ℝ),
      ∫ y in Set.Ioi (s - x), f x y =
        f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x))) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      ∫ x, f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x)) := by
  rw [h.survivalFun_add_eq_integral s]
  exact integral_congr_ae hslice

private lemma slice_integral_eq_of_copulaDensity {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {C₁ c : ℝ → ℝ → ℝ} {s x : ℝ}
    (hx_int : Integrable (f x) volume)
    (hfac : ∀ y ∈ Set.Ioi (s - x),
      f x y = f₁ x * f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
    (hC₁_cont : ContinuousWithinAt (C₁ (survivalFun (P.map X) x)) (Set.Ici 0) 0)
    (hC₁_zero : C₁ (survivalFun (P.map X) x) 0 = 0)
    (hcomp_cont : ContinuousWithinAt
      (fun y ↦ C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
      (Set.Ici (s - x)) (s - x))
    (hderiv : ∀ y ∈ Set.Ioi (s - x),
      HasDerivAt (fun t ↦ C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) t))
        (-f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y)) y) :
    ∫ y in Set.Ioi (s - x), f x y =
      f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x)) := by
  by_cases hf₁ : f₁ x = 0
  · rw [hf₁, zero_mul]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [hfac y hy, hf₁, zero_mul, zero_mul]
  · have hcongr : ∫ y in Set.Ioi (s - x), f x y =
        f₁ x * ∫ y in Set.Ioi (s - x),
          f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [hfac y hy, mul_assoc]
    have hint_tail : IntegrableOn
        (fun y ↦ f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
        (Set.Ioi (s - x)) := by
      refine IntegrableOn.congr_fun (hx_int.integrableOn.const_mul (f₁ x)⁻¹) (fun y hy ↦ ?_)
        measurableSet_Ioi
      rw [hfac y hy, mul_assoc, inv_mul_cancel_left₀ hf₁]
    rw [hcongr, setIntegral_Ioi_of_hasDerivAt_comp_survival
      (Eventually.of_forall (survivalFun_nonneg (P.map Y)))
      (tendsto_survivalFun_atTop (P.map Y)) hC₁_cont hC₁_zero hcomp_cont hderiv hint_tail]

/-- **General C-convolution survival integral from copula density factorization**: derives
`S_{X + Y}(s) = ∫ x, f₁ x * C₁ (S_X x) (S_Y (s - x))` directly from the factored density
`f x y = f₁ x * f₂ y * c (S_X x) (S_Y y)` and the 1D tail-FTC antiderivative `C₁`. -/
theorem survivalFun_add_eq_integral_of_copulaDensity {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {C₁ c : ℝ → ℝ → ℝ} {s : ℝ}
    (h : HasBivariatePDF X Y P f)
    (hfac : ∀ᵐ x ∂(volume : Measure ℝ), ∀ y ∈ Set.Ioi (s - x),
      f x y = f₁ x * f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
    (hC₁_cont : ∀ᵐ x ∂(volume : Measure ℝ),
      ContinuousWithinAt (C₁ (survivalFun (P.map X) x)) (Set.Ici 0) 0)
    (hC₁_zero : ∀ᵐ x ∂(volume : Measure ℝ), C₁ (survivalFun (P.map X) x) 0 = 0)
    (hcomp_cont : ∀ᵐ x ∂(volume : Measure ℝ),
      ContinuousWithinAt (fun y ↦ C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
        (Set.Ici (s - x)) (s - x))
    (hderiv : ∀ᵐ x ∂(volume : Measure ℝ), ∀ y ∈ Set.Ioi (s - x),
      HasDerivAt (fun t ↦ C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) t))
        (-f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y)) y) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      ∫ x, f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x)) := by
  refine survivalFun_add_eq_integral_copulaPartial h ?_
  filter_upwards [h.ae_integrable_right, hfac, hC₁_cont, hC₁_zero, hcomp_cont, hderiv] with
    x hx_int hx_fac hx_c0 hx_z0 hx_cc hx_d
  exact slice_integral_eq_of_copulaDensity hx_int hx_fac hx_c0 hx_z0 hx_cc hx_d

/-- Under `HasBivariatePDF X Y P f` with density vanishing outside `[0, ∞)²`, for `0 ≤ s`,
`S_{X + Y}(s) = S_X(s) + ∫ x in Set.Icc 0 s, ∫ y in Set.Ioi (s - x), f x y`. -/
theorem HasBivariatePDF.survivalFun_add_eq_add_setIntegral_Icc {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {s : ℝ} (hs : 0 ≤ s) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      survivalFun (P.map X) s + ∫ x in Set.Icc 0 s, ∫ y in Set.Ioi (s - x), f x y := by
  have hmeas_add : Measurable fun ω ↦ X ω + Y ω := h.measurable_left.add h.measurable_right
  rw [survivalFun_map_eq_toReal_Ioi hmeas_add s,
    h.toReal_measure_add_lt hf_supp hs, ← h.toReal_measure_lt_and_lt s 0, add_comm]
  congr 1
  rw [survivalFun_map_eq_toReal_Ioi h.measurable_left s]
  congr 1
  refine le_antisymm (measure_mono fun ω hω ↦ hω.1) ?_
  calc
    P {ω | s < X ω} ≤ P ({ω | s < X ω ∧ 0 < Y ω} ∪ {ω | Y ω ≤ 0}) := by
      refine measure_mono fun ω hω ↦ ?_
      by_cases hy : 0 < Y ω
      · exact Or.inl ⟨hω, hy⟩
      · exact Or.inr (not_lt.mp hy)
    _ ≤ P {ω | s < X ω ∧ 0 < Y ω} + P {ω | Y ω ≤ 0} := measure_union_le _ _
    _ = P {ω | s < X ω ∧ 0 < Y ω} := by rw [h.measure_snd_nonpos_eq_zero hf_supp, add_zero]

/-- **Nonnegative C-convolution survival integral**: when `f` vanishes outside `[0, ∞)²` and
`0 ≤ s`, if the conditional tail slice satisfies
`∫ y in Set.Ioi (s - x), f x y = f₁ x * C₁ (S_X x) (S_Y (s - x))` for a.e. `x ∈ [0, s]`, then
`S_{X + Y}(s) = S_X(s) + ∫ x in Set.Icc 0 s, f₁ x * C₁ (S_X x) (S_Y (s - x))`. -/
theorem survivalFun_add_eq_add_setIntegral_Icc_copulaPartial {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ → ℝ}
    {f₁ : ℝ → ℝ} {C₁ : ℝ → ℝ → ℝ} {s : ℝ}
    (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (hs : 0 ≤ s)
    (hslice : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc 0 s →
      ∫ y in Set.Ioi (s - x), f x y =
        f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x))) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      survivalFun (P.map X) s +
        ∫ x in Set.Icc 0 s,
          f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x)) := by
  rw [h.survivalFun_add_eq_add_setIntegral_Icc hf_supp hs]
  congr 1
  exact setIntegral_congr_ae measurableSet_Icc hslice

/-- **Nonnegative C-convolution survival integral from copula density factorization**: derives
`S_{X + Y}(s) = S_X(s) + ∫ x in Set.Icc 0 s, f₁ x * C₁ (S_X x) (S_Y (s - x))` directly from
`f x y = f₁ x * f₂ y * c (S_X x) (S_Y y)` for a.e. `x ∈ [0, s]` and `y > s - x`. -/
theorem survivalFun_add_eq_add_setIntegral_Icc_of_copulaDensity {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {C₁ c : ℝ → ℝ → ℝ} {s : ℝ}
    (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (hs : 0 ≤ s)
    (hfac : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc 0 s → ∀ y ∈ Set.Ioi (s - x),
      f x y = f₁ x * f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
    (hC₁_cont : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc 0 s →
      ContinuousWithinAt (C₁ (survivalFun (P.map X) x)) (Set.Ici 0) 0)
    (hC₁_zero : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc 0 s →
      C₁ (survivalFun (P.map X) x) 0 = 0)
    (hcomp_cont : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc 0 s →
      ContinuousWithinAt (fun y ↦ C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) y))
        (Set.Ici (s - x)) (s - x))
    (hderiv : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc 0 s → ∀ y ∈ Set.Ioi (s - x),
      HasDerivAt (fun t ↦ C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) t))
        (-f₂ y * c (survivalFun (P.map X) x) (survivalFun (P.map Y) y)) y) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      survivalFun (P.map X) s +
        ∫ x in Set.Icc 0 s,
          f₁ x * C₁ (survivalFun (P.map X) x) (survivalFun (P.map Y) (s - x)) := by
  refine survivalFun_add_eq_add_setIntegral_Icc_copulaPartial h hf_supp hs ?_
  filter_upwards [h.ae_integrable_right, hfac, hC₁_cont, hC₁_zero, hcomp_cont, hderiv] with
    x hx_int hx_fac hx_c0 hx_z0 hx_cc hx_d hx_mem
  exact slice_integral_eq_of_copulaDensity hx_int (hx_fac hx_mem) (hx_c0 hx_mem) (hx_z0 hx_mem)
    (hx_cc hx_mem) (hx_d hx_mem)

/-- First partial derivative of the independence copula extension `Copula.indep.cdf`: for
`u ∈ (0, 1)` and `v ∈ [0, 1]`, `∂₁ (Copula.indep.cdf) (u, v) = v`. -/
theorem hasDerivAt_indep_cdf_left {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Copula.indep.cdf t v) v u := by
  have hev : (fun t ↦ Copula.indep.cdf t v) =ᶠ[𝓝 u] fun t ↦ t * v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    rw [Copula.cdf_of_mem_Icc _ (Set.Ioo_subset_Icc_self ht) hv, Copula.indep_apply]
  have hmul : HasDerivAt (fun t : ℝ ↦ t * v) v u := by simpa using (hasDerivAt_id u).mul_const v
  exact hmul.congr_of_eventuallyEq hev

private lemma survivalFun_eq_setIntegral_Ioi_of_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hμ : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) (t : ℝ) :
    survivalFun μ t = ∫ y in Set.Ioi t, g y := by
  have hg_int : Integrable g volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hμ hg_meas.aemeasurable (ae_of_all _ hg_nn)
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, hμ, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ hg_nn y)]

/-- **Independence specialization of the general C-convolution survival integral**: instantiating
`C₁ u v = v` (the first partial derivative of `Copula.indep`) for a product joint density
`f x y = f₁ x * f₂ y` recovers the classical convolution formula
`S_{X + Y}(s) = ∫ x, f₁ x * S_Y(s - x)`. -/
theorem survivalFun_add_eq_integral_of_prodPDF {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f₁ f₂ : ℝ → ℝ}
    (hf₂_meas : Measurable f₂) (hf₂_nn : ∀ y, 0 ≤ f₂ y)
    (hXY : HasBivariatePDF X Y P (fun x y ↦ f₁ x * f₂ y))
    (hY : P.map Y = volume.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))) (s : ℝ) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      ∫ x, f₁ x * survivalFun (P.map Y) (s - x) :=
  survivalFun_add_eq_integral_copulaPartial (C₁ := fun _ v ↦ v) hXY
    (Eventually.of_forall fun x ↦ by
      rw [integral_const_mul, survivalFun_eq_setIntegral_Ioi_of_withDensity hf₂_meas hf₂_nn hY])

/-- **Independence specialization of the nonnegative C-convolution survival integral**: when the
product joint density `f x y = f₁ x * f₂ y` vanishes outside `[0, ∞)²` and `0 ≤ s`, instantiating
`C₁ u v = v` recovers `S_{X + Y}(s) = S_X(s) + ∫ x in Set.Icc 0 s, f₁ x * S_Y(s - x)`. -/
theorem survivalFun_add_eq_add_setIntegral_Icc_of_prodPDF {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {f₁ f₂ : ℝ → ℝ}
    (hf₂_meas : Measurable f₂) (hf₂_nn : ∀ y, 0 ≤ f₂ y)
    (hXY : HasBivariatePDF X Y P (fun x y ↦ f₁ x * f₂ y))
    (hY : P.map Y = volume.withDensity (fun y ↦ ENNReal.ofReal (f₂ y)))
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f₁ x * f₂ y = 0) {s : ℝ} (hs : 0 ≤ s) :
    survivalFun (P.map fun ω ↦ X ω + Y ω) s =
      survivalFun (P.map X) s + ∫ x in Set.Icc 0 s, f₁ x * survivalFun (P.map Y) (s - x) :=
  survivalFun_add_eq_add_setIntegral_Icc_copulaPartial (C₁ := fun _ v ↦ v) hXY hf_supp hs
    (Eventually.of_forall fun x _ ↦ by
      rw [integral_const_mul, survivalFun_eq_setIntegral_Ioi_of_withDensity hf₂_meas hf₂_nn hY])

end CopulaDensityAndConvolution

end ProbabilityTheory
