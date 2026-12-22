module

public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Survival Representation and Genest–MacKay Theorem for Archimedean Kendall's Tau

This module establishes the upper-quadrant survival and lower-quadrant CDF expectation formulas for
population Kendall's tau under atom-free marginals, survival-copula determination of Kendall's tau,
derivative asymptotics for `C²` strict Laplace-type Archimedean generators, the canonical
Archimedean survival-density law, the Genest–MacKay integral formula for Kendall's tau of strict
Archimedean copulas, and explicit evaluations for the Clayton and independence families.

## Main declarations

* `ProbabilityTheory.kendallTau_eq_four_mul_integral_jointSurvival_sub_one`,
  `ProbabilityTheory.kendallTau_eq_four_mul_integral_jointCdf_sub_one`: expectation representations
  `τ(π) = 4 ∫ S_π dπ - 1 = 4 ∫ F_π dπ - 1` for atom-free marginals.
* `ProbabilityTheory.eq_kendallTau_of_sklarCopula_eq_survival`,
  `ProbabilityTheory.eq_kendallTau_of_sklarCopula_survival_eq`: survival-copula invariance and
  determination of Kendall's tau.
* `ProbabilityTheory.IsStrictLaplaceGenerator.deriv_nonpos`,
  `ProbabilityTheory.IsStrictLaplaceGenerator.monotoneOn_deriv`,
  `ProbabilityTheory.IsStrictLaplaceGenerator.deriv2_nonneg`,
  `ProbabilityTheory.IsStrictLaplaceGenerator.tendsto_deriv_atTop`,
  `ProbabilityTheory.IsStrictLaplaceGenerator.tendsto_mul_deriv_atTop`,
  `ProbabilityTheory.IsStrictLaplaceGenerator.tendsto_mul_deriv_nhdsGT_zero`: automatic sign and
  boundary-decay asymptotics for `C²` strict Laplace-type generators.
* `ProbabilityTheory.archimedeanSurvivalMeasure`,
  `ProbabilityTheory.jointSurvival_archimedeanSurvivalMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_archimedeanSurvivalMeasure`,
  `ProbabilityTheory.sklarCopula_survival_archimedeanSurvivalMeasure`: canonical planar law with
  density `ψ''(x + y)` on `(0, ∞)²` realizing `Copula.ofStrictLaplace ψ hψ` as its survival copula.
* `ProbabilityTheory.kendallTau_of_sklarCopula_ofStrictLaplace`,
  `ProbabilityTheory.kendallTau_of_sklarCopula_survival_ofStrictLaplace`: Genest–MacKay theorem
  `τ(π) = 1 - 4 ∫_0^∞ s (ψ'(s))² ds` for Sklar copulas and survival copulas.
* `ProbabilityTheory.kendallTau_of_sklarCopula_clayton`,
  `ProbabilityTheory.kendallTau_of_sklarCopula_survival_clayton`,
  `ProbabilityTheory.kendallTau_of_sklarCopula_survival_clayton_inv`,
  `ProbabilityTheory.one_sub_four_mul_integral_expLaplaceGen_deriv_sq`: explicit Clayton evaluations
  `θ / (2 + θ)` and `1 / (1 + 2 γ)`, and independence verification on `expLaplaceGen`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Survival and CDF Expectations for Kendall's Tau and Survival-Copula Determination -/

private lemma ae_fst_ne_prod (π : Measure (ℝ × ℝ)) [SFinite π] [NullSingletonClass π.fst] :
    ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(π.prod π), p.1.1 ≠ p.2.1 := by
  rw [ae_iff]; simp only [not_not]
  have hmeas : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) (g := fun p ↦ p.2.1)
      (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  rw [Measure.prod_apply hmeas]
  have hslice (z : ℝ × ℝ) :
      π (Prod.mk z ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1}) = 0 := by
    have hpre : Prod.mk z ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} = Prod.fst ⁻¹' {z.1} := by
      ext w; simp [eq_comm]
    rw [hpre, ← Measure.fst_apply (measurableSet_singleton z.1), measure_singleton]
  simp_rw [hslice]; simp

private lemma ae_snd_ne_prod (π : Measure (ℝ × ℝ)) [SFinite π] [NullSingletonClass π.snd] :
    ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(π.prod π), p.1.2 ≠ p.2.2 := by
  rw [ae_iff]; simp only [not_not]
  have hmeas : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} :=
    measurableSet_eq_fun (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) (g := fun p ↦ p.2.2)
      (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  rw [Measure.prod_apply hmeas]
  have hslice (z : ℝ × ℝ) :
      π (Prod.mk z ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2}) = 0 := by
    have hpre : Prod.mk z ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} = Prod.snd ⁻¹' {z.2} := by
      ext w; simp [eq_comm]
    rw [hpre, ← Measure.snd_apply (measurableSet_singleton z.2), measure_singleton]
  simp_rw [hslice]; simp

private lemma measure_Iio_prod_Iio_eq_jointCdf (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    π.real (Set.Iio x ×ˢ Set.Iio y) = jointCdf π x y := by
  rw [jointCdf_def]
  refine measureReal_eq_measureReal_of_null_sdiff
    (Set.prod_mono Iio_subset_Iic_self Iio_subset_Iic_self) ?_
  rw [measureReal_eq_zero_iff]
  have hsub : (Set.Iic x ×ˢ Set.Iic y) \ (Set.Iio x ×ˢ Set.Iio y) ⊆
      ({x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y}) := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    rw [mem_prod, mem_Iio, mem_Iio, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hxa | hyb
    · exact Or.inl ⟨le_antisymm ha hxa, trivial⟩
    · exact Or.inr ⟨trivial, le_antisymm hb hyb⟩
  have h1 : π ({x} ×ˢ Set.univ) = 0 := by
    rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton x), measure_singleton]
  have h2 : π (Set.univ ×ˢ {y}) = 0 := by
    rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton y), measure_singleton]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma measure_Ici_prod_Ici_eq_jointSurvival (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    π.real (Set.Ici x ×ˢ Set.Ici y) = jointSurvival π x y := by
  rw [jointSurvival_def]
  refine (measureReal_eq_measureReal_of_null_sdiff
    (Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self) ?_).symm
  rw [measureReal_eq_zero_iff]
  have hsub : (Set.Ici x ×ˢ Set.Ici y) \ (Set.Ioi x ×ˢ Set.Ioi y) ⊆
      ({x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y}) := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    rw [mem_prod, mem_Ioi, mem_Ioi, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hax | hby
    · exact Or.inl ⟨le_antisymm hax ha, trivial⟩
    · exact Or.inr ⟨trivial, le_antisymm hby hb⟩
  have h1 : π ({x} ×ˢ Set.univ) = 0 := by
    rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton x), measure_singleton]
  have h2 : π (Set.univ ×ˢ {y}) = 0 := by
    rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton y), measure_singleton]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma kendallTau_quadrant_aux (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    kendallTau π = 4 * (∫ z, jointSurvival π z.1 z.2 ∂π) - 1 ∧
      (∫ z, jointSurvival π z.1 z.2 ∂π) = ∫ z, jointCdf π z.1 z.2 ∂π := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 < p.2.1 ∧ p.1.2 < p.2.2}
  let T : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.2.1 < p.1.1 ∧ p.2.2 < p.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hT : MeasurableSet T :=
    (measurableSet_lt (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst))
  have hS_int : Integrable (S.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)) (π.prod π) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hT_int : Integrable (T.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)) (π.prod π) :=
    (integrable_const (1 : ℝ)).indicator hT
  have hswap_eq : (π.prod π).real T = (π.prod π).real S := by
    have hpre : Prod.swap ⁻¹' S = T := by ext p; rfl
    rw [measureReal_def, measureReal_def, ← hpre,
      (Measure.measurePreserving_swap (μ := π) (ν := π)).measure_preimage hS.nullMeasurableSet]
  have hS_eval : (π.prod π).real S = ∫ z, jointSurvival π z.1 z.2 ∂π := by
    rw [← integral_indicator_one hS, integral_prod _ hS_int]
    refine integral_congr_ae (.of_forall fun z₁ ↦ ?_)
    dsimp only
    have hind : (fun z₂ : ℝ × ℝ ↦ S.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z₁, z₂)) =
        (Set.Ioi z₁.1 ×ˢ Set.Ioi z₁.2).indicator (1 : ℝ × ℝ → ℝ) := by
      ext z₂; by_cases h : z₁.1 < z₂.1 ∧ z₁.2 < z₂.2 <;> simp [S, h]
    rw [hind, integral_indicator_one (measurableSet_Ioi.prod measurableSet_Ioi), jointSurvival_def]
  have hT_eval : (π.prod π).real T = ∫ z, jointCdf π z.1 z.2 ∂π := by
    rw [← integral_indicator_one hT, integral_prod _ hT_int]
    refine integral_congr_ae (.of_forall fun z₁ ↦ ?_)
    dsimp only
    have hind : (fun z₂ : ℝ × ℝ ↦ T.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z₁, z₂)) =
        (Set.Iio z₁.1 ×ˢ Set.Iio z₁.2).indicator (1 : ℝ × ℝ → ℝ) := by
      ext z₂; by_cases h : z₂.1 < z₁.1 ∧ z₂.2 < z₁.2 <;> simp [T, h]
    rw [hind, integral_indicator_one (measurableSet_Iio.prod measurableSet_Iio),
      measure_Iio_prod_Iio_eq_jointCdf]
  have hae : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2) =ᵐ[π.prod π]
      fun p ↦ 2 * S.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) p +
        2 * T.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) p - 1 := by
    filter_upwards [ae_fst_ne_prod π, ae_snd_ne_prod π] with p h1 h2
    rw [concordanceKernel_eq_mul_sign]
    rcases lt_or_gt_of_ne h1 with h1lt | h1gt <;> rcases lt_or_gt_of_ne h2 with h2lt | h2gt
    · simp only [S, T, Set.mem_ofPred_eq, h1lt, h2lt, and_self, indicator_of_mem, Pi.one_apply,
        h1lt.not_gt, false_and, not_false_eq_true, indicator_of_notMem,
        Real.sign_of_neg (sub_neg.mpr h1lt), Real.sign_of_neg (sub_neg.mpr h2lt)]
      norm_num
    · simp only [S, T, Set.mem_ofPred_eq, h2gt.not_gt, and_false, not_false_eq_true,
        indicator_of_notMem, h1lt.not_gt, false_and, Real.sign_of_neg (sub_neg.mpr h1lt),
        Real.sign_of_pos (sub_pos.mpr h2gt)]
      norm_num
    · simp only [S, T, Set.mem_ofPred_eq, h1gt.not_gt, false_and, not_false_eq_true,
        indicator_of_notMem, h2lt.not_gt, and_false, Real.sign_of_pos (sub_pos.mpr h1gt),
        Real.sign_of_neg (sub_neg.mpr h2lt)]
      norm_num
    · simp only [S, T, Set.mem_ofPred_eq, h1gt.not_gt, false_and, not_false_eq_true,
        indicator_of_notMem, h1gt, h2gt, and_self, indicator_of_mem, Pi.one_apply,
        Real.sign_of_pos (sub_pos.mpr h1gt), Real.sign_of_pos (sub_pos.mpr h2gt)]
      norm_num
  have htau : kendallTau π = 4 * (∫ z, jointSurvival π z.1 z.2 ∂π) - 1 := by
    rw [kendallTau_eq_integral, integral_congr_ae hae]
    have hsum_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        2 * S.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) p +
          2 * T.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) p) (π.prod π) :=
      (hS_int.const_mul 2).add (hT_int.const_mul 2)
    rw [integral_sub hsum_int (integrable_const (1 : ℝ)),
      integral_add (hS_int.const_mul 2) (hT_int.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const,
      integral_indicator_one hS, integral_indicator_one hT, probReal_univ, one_smul, hswap_eq,
      hS_eval]
    ring
  exact ⟨htau, by rw [← hS_eval, ← hT_eval, hswap_eq]⟩

/-- **Upper-quadrant survival expectation formula for Kendall's tau**: for any planar probability
measure `π` with atom-free marginals, `kendallTau π = 4 * ∫ z, jointSurvival π z.1 z.2 ∂π - 1`. -/
theorem kendallTau_eq_four_mul_integral_jointSurvival_sub_one (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    kendallTau π = 4 * (∫ z, jointSurvival π z.1 z.2 ∂π) - 1 :=
  (kendallTau_quadrant_aux π).1

/-- **Lower-quadrant CDF expectation formula for Kendall's tau**: for any planar probability
measure `π` with atom-free marginals, `kendallTau π = 4 * ∫ z, jointCdf π z.1 z.2 ∂π - 1`. -/
theorem kendallTau_eq_four_mul_integral_jointCdf_sub_one (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    kendallTau π = 4 * (∫ z, jointCdf π z.1 z.2 ∂π) - 1 := by
  have ⟨h1, h2⟩ := kendallTau_quadrant_aux π
  rw [h1, h2]

private lemma cdf_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : ℝ) : cdf (μ.map Neg.neg) x = 1 - cdf μ (-x) := by
  rw [μ.cdf_map Neg.neg measurable_neg.aemeasurable, ← Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hpre : Neg.neg ⁻¹' Set.Iic x = Set.Ici (-x) := by ext z; simp
  rw [hpre]
  refine (measureReal_eq_measureReal_of_null_sdiff Ioi_subset_Ici_self ?_).symm
  rw [measureReal_eq_zero_iff]
  have hdiff : Set.Ici (-x) \ Set.Ioi (-x) ⊆ {-x} := fun z ⟨h1, h2⟩ ↦
    le_antisymm (not_lt.mp h2) h1
  exact measure_mono_null hdiff (measure_singleton (-x))

private lemma sklarCopula_map_neg (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    @sklarCopula (π.map (Prod.map Neg.neg Neg.neg)) inferInstance
      (nullSingletonClass_fst_map_prodMap π measurable_neg neg_injective measurable_neg)
      (nullSingletonClass_snd_map_prodMap π measurable_neg measurable_neg neg_injective) =
      (sklarCopula π).survival := by
  let σ : Measure (ℝ × ℝ) := π.map (Prod.map Neg.neg Neg.neg)
  let _ : NullSingletonClass σ.fst :=
    nullSingletonClass_fst_map_prodMap π measurable_neg neg_injective measurable_neg
  let _ : NullSingletonClass σ.snd :=
    nullSingletonClass_snd_map_prodMap π measurable_neg measurable_neg neg_injective
  have hfst : σ.fst = π.fst.map Neg.neg := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (measurable_neg.prodMap
      measurable_neg), Measure.map_map measurable_neg measurable_fst]; rfl
  have hsnd : σ.snd = π.snd.map Neg.neg := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (measurable_neg.prodMap
      measurable_neg), Measure.map_map measurable_neg measurable_snd]; rfl
  refine (eq_sklarCopula_of_jointCdf_eq σ fun x y ↦ ?_).symm
  have hjcdf : jointCdf σ x y = jointSurvival π (-x) (-y) := by
    rw [jointCdf_def, map_measureReal_apply (measurable_neg.prodMap measurable_neg)
      (measurableSet_Iic.prod measurableSet_Iic)]
    have hpre : Prod.map Neg.neg Neg.neg ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
        Set.Ici (-x) ×ˢ Set.Ici (-y) := by
      ext ⟨a, b⟩; simp [neg_le]
    rw [hpre, measure_Ici_prod_Ici_eq_jointSurvival]
  have hcdf1 : cdf σ.fst x = 1 - cdf π.fst (-x) := by rw [hfst, cdf_map_neg]
  have hcdf2 : cdf σ.snd y = 1 - cdf π.snd (-y) := by rw [hsnd, cdf_map_neg]
  have hsymm1 : unitInterval.symm (cdfUnit σ.fst x) = cdfUnit π.fst (-x) := by
    ext; simp [unitInterval.coe_symm_eq, hcdf1]
  have hsymm2 : unitInterval.symm (cdfUnit σ.snd y) = cdfUnit π.snd (-y) := by
    ext; simp [unitInterval.coe_symm_eq, hcdf2]
  rw [hjcdf, jointSurvival_eq, jointCdf_eq_sklarCopula, Copula.survival_apply,
    coe_cdfUnit, coe_cdfUnit, hsymm1, hsymm2, hcdf1, hcdf2]
  ring

/-- **Survival-copula invariance of Kendall's tau**: if `π₁` and `π₂` are planar probability
measures with atom-free marginals and `sklarCopula π₁ = (sklarCopula π₂).survival`, then
`kendallTau π₁ = kendallTau π₂`. -/
theorem eq_kendallTau_of_sklarCopula_eq_survival {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [NullSingletonClass π₁.fst] [NullSingletonClass π₁.snd]
    [NullSingletonClass π₂.fst] [NullSingletonClass π₂.snd]
    (hcop : sklarCopula π₁ = (sklarCopula π₂).survival) :
    kendallTau π₁ = kendallTau π₂ := by
  let σ : Measure (ℝ × ℝ) := π₂.map (Prod.map Neg.neg Neg.neg)
  let _ : NullSingletonClass σ.fst :=
    nullSingletonClass_fst_map_prodMap π₂ measurable_neg neg_injective measurable_neg
  let _ : NullSingletonClass σ.snd :=
    nullSingletonClass_snd_map_prodMap π₂ measurable_neg measurable_neg neg_injective
  have hsk : sklarCopula π₁ = sklarCopula σ := hcop.trans (sklarCopula_map_neg π₂).symm
  have hanti : StrictAnti (Neg.neg : ℝ → ℝ) := fun _ _ h ↦ neg_lt_neg h
  rw [eq_kendallTau_of_sklarCopula_eq hsk,
    kendallTau_map_prodMap_of_strictAnti π₂ hanti hanti]

/-- **Survival-copula determination of Kendall's tau**: planar probability measures with atom-free
marginals and equal survival copulas have equal `kendallTau`. -/
theorem eq_kendallTau_of_sklarCopula_survival_eq {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [NullSingletonClass π₁.fst] [NullSingletonClass π₁.snd]
    [NullSingletonClass π₂.fst] [NullSingletonClass π₂.snd]
    (hcop : (sklarCopula π₁).survival = (sklarCopula π₂).survival) :
    kendallTau π₁ = kendallTau π₂ :=
  eq_kendallTau_of_sklarCopula_eq <| by
    rw [← Copula.survival_survival (sklarCopula π₁), hcop, Copula.survival_survival]

/-! ### 2. Automatic Derivative Asymptotics for `C²` Strict Laplace-Type Generators -/

namespace IsStrictLaplaceGenerator

/-- The derivative of a differentiable strict Laplace-type generator is nonpositive on `(0, ∞)`. -/
theorem deriv_nonpos {ψ ψ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) {s : ℝ} (hs : 0 < s) : ψ' s ≤ 0 := by
  have hslope := (hψ' s hs).tendsto_slope_zero_right
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hle : ψ (s + t) ≤ ψ s :=
    hψ.antitoneOn hs.le (add_nonneg hs.le ht.le) (le_add_of_nonneg_right ht.le)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr hle)

/-- The derivative of a differentiable strict Laplace-type generator is nondecreasing on
`(0, ∞)`. -/
theorem monotoneOn_deriv {ψ ψ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) : MonotoneOn ψ' (Set.Ioi 0) := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) ψ := hψ.convexOn.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hmono : MonotoneOn (deriv ψ) (Set.Ioi 0) :=
    hconv.monotoneOn_deriv fun s hs ↦ (hψ' s hs).differentiableAt
  intro a ha b hb hab
  rw [← (hψ' a ha).deriv, ← (hψ' b hb).deriv]
  exact hmono ha hb hab

/-- The second derivative of a twice-differentiable strict Laplace-type generator is nonnegative on
`(0, ∞)`. -/
theorem deriv2_nonneg {ψ ψ' ψ'' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    {s : ℝ} (hs : 0 < s) : 0 ≤ ψ'' s := by
  have hmono := hψ.monotoneOn_deriv hψ'
  have hslope := (hψ'' s hs).tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hle : ψ' s ≤ ψ' (s + t) := hmono hs (add_pos hs ht) (le_add_of_nonneg_right ht.le)
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

private lemma two_mul_sub_le_mul_deriv {ψ ψ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) {s : ℝ} (hs : 0 < s) :
    2 * (ψ s - ψ (s / 2)) ≤ s * ψ' s := by
  have hlt : s / 2 < s := half_lt_self hs
  have hcont : ContinuousOn ψ (Set.Icc (s / 2) s) :=
    hψ.continuousOn.mono fun x hx ↦ (half_pos hs).le.trans hx.1
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont
    (fun x hx ↦ hψ' x ((half_pos hs).trans hx.1))
  have hmono : ψ' c ≤ ψ' s := hψ.monotoneOn_deriv hψ' ((half_pos hs).trans hc1) hs hc2.le
  have hmul : s * ψ' c ≤ s * ψ' s := mul_le_mul_of_nonneg_left hmono hs.le
  have hsc : s * ψ' c = 2 * (ψ s - ψ (s / 2)) := by
    rw [hc]; field_simp [hs.ne']; ring
  linarith

/-- Boundary decay `s * ψ'(s) → 0` as `s → ∞` for any differentiable strict Laplace-type
generator `ψ`. -/
theorem tendsto_mul_deriv_atTop {ψ ψ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) :
    Tendsto (fun s ↦ s * ψ' s) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const two_pos tendsto_id
  have hlo : Tendsto (fun s : ℝ ↦ 2 * (ψ s - ψ (s / 2))) atTop (𝓝 0) := by
    simpa using (hψ.tendsto_atTop.sub (hψ.tendsto_atTop.comp hhalf)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    exact two_mul_sub_le_mul_deriv hψ hψ' hs
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) (hψ.deriv_nonpos hψ' hs)

/-- Derivative decay `ψ'(s) → 0` as `s → ∞` for any differentiable strict Laplace-type
generator `ψ`. -/
theorem tendsto_deriv_atTop {ψ ψ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) :
    Tendsto ψ' atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hψ.tendsto_mul_deriv_atTop hψ')
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with s (hs : 1 ≤ s)
    have hs0 : 0 < s := by linarith
    have hnp : ψ' s ≤ 0 := hψ.deriv_nonpos hψ' hs0
    nlinarith
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    exact hψ.deriv_nonpos hψ' hs

/-- Right-boundary decay `s * ψ'(s) → 0` as `s → 0⁺` for any differentiable strict Laplace-type
generator `ψ`. -/
theorem tendsto_mul_deriv_nhdsGT_zero {ψ ψ' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s) :
    Tendsto (fun s ↦ s * ψ' s) (𝓝[>] 0) (𝓝 0) := by
  have hcont0 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
    (hψ.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hhalf_tendsto : Tendsto (fun s : ℝ ↦ s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun s : ℝ ↦ s / 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) :=
        (continuous_id.div_const (2 : ℝ)).continuousAt.tendsto
      rw [zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact half_pos hs
  have hlo : Tendsto (fun s : ℝ ↦ 2 * (ψ s - ψ (s / 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont0.sub (hcont0.comp hhalf_tendsto)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact two_mul_sub_le_mul_deriv hψ hψ' hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) (hψ.deriv_nonpos hψ' hs)

end IsStrictLaplaceGenerator

/-! ### 3. Canonical Archimedean Survival-Density Measure and Genest–MacKay Theorem -/

/-- The **canonical Archimedean survival-density measure** on `ℝ × ℝ` associated with a second
derivative `ψ'' : ℝ → ℝ`, having Lebesgue density `ψ''(x + y)` on `(0, ∞)²` and `0` elsewhere. -/
def archimedeanSurvivalMeasure (ψ'' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦
    ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then ψ'' (p.1 + p.2) else 0)

/-- Definitional unfolding of `ProbabilityTheory.archimedeanSurvivalMeasure`. -/
theorem archimedeanSurvivalMeasure_def (ψ'' : ℝ → ℝ) :
    archimedeanSurvivalMeasure ψ'' =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then ψ'' (p.1 + p.2) else 0) := (rfl)

/-- The first marginal of `archimedeanSurvivalMeasure ψ''` is always atom-free. -/
instance instNullSingletonClassFstArchimedeanSurvivalMeasure (ψ'' : ℝ → ℝ) :
    NullSingletonClass (archimedeanSurvivalMeasure ψ'').fst := by
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.fst_apply (measurableSet_singleton x), archimedeanSurvivalMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [← Set.prod_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The second marginal of `archimedeanSurvivalMeasure ψ''` is always atom-free. -/
instance instNullSingletonClassSndArchimedeanSurvivalMeasure (ψ'' : ℝ → ℝ) :
    NullSingletonClass (archimedeanSurvivalMeasure ψ'').snd := by
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.snd_apply (measurableSet_singleton y), archimedeanSurvivalMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [← Set.univ_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma measurable_indicator_of_continuousOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {Q : Set α} (hQ : MeasurableSet Q) {f : α → ℝ}
    (hf : ContinuousOn f Q) : Measurable (Q.indicator f) := by
  have hsub_meas : Measurable (Q.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  intro s hs
  have hpre : Q.indicator f ⁻¹' s =
      (Subtype.val '' ((Q.domRestrict f) ⁻¹' s)) ∪ (Qᶜ ∩ {p : α | (0 : ℝ) ∈ s}) := by
    ext p
    by_cases hp : p ∈ Q
    · refine ⟨fun h ↦ Or.inl ⟨⟨p, hp⟩, by simpa [indicator_of_mem hp] using h, rfl⟩, ?_⟩
      rintro (⟨⟨q, hq⟩, hmem, rfl⟩ | ⟨hnp, _⟩)
      · simpa [indicator_of_mem hq] using hmem
      · exact (hnp hp).elim
    · refine ⟨fun h ↦ Or.inr ⟨hp, by simpa [indicator_of_notMem hp] using h⟩, ?_⟩
      rintro (⟨⟨q, hq⟩, _, rfl⟩ | ⟨_, h0⟩)
      · exact (hp hq).elim
      · simpa [indicator_of_notMem hp] using h0
  rw [hpre]
  exact ((MeasurableEmbedding.subtypeVal hQ).measurableSet_image.mpr (hsub_meas hs)).union
    (hQ.compl.inter (MeasurableSet.const _))

private lemma measurable_ite_pos_quadrant {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) :
    Measurable fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then g (p.1 + p.2) else 0 := by
  have hind : (fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then g (p.1 + p.2) else 0) =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦ g (p.1 + p.2)) := by
    ext p; by_cases hp : 0 < p.1 ∧ 0 < p.2 <;> simp [hp]
  rw [hind]
  exact measurable_indicator_of_continuousOn (measurableSet_Ioi.prod measurableSet_Ioi)
    (hg.comp continuous_add.continuousOn fun _ hp ↦ add_pos hp.1 hp.2)

private lemma measurable_ite_pos_Ioi {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) :
    Measurable fun s : ℝ ↦ if 0 < s then g s else 0 := by
  have hind : (fun s : ℝ ↦ if 0 < s then g s else 0) = (Set.Ioi (0 : ℝ)).indicator g := by
    ext s; by_cases hs : 0 < s <;> simp [hs]
  rw [hind]
  exact measurable_indicator_of_continuousOn measurableSet_Ioi hg

private lemma archimedeanSurvivalMeasure_Ioi_prod_Ioi_nonneg {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    archimedeanSurvivalMeasure ψ'' (Set.Ioi a ×ˢ Set.Ioi b) = ENNReal.ofReal (ψ (a + b)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 ∧ 0 < p.2 then ψ'' (p.1 + p.2) else 0
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p) :=
    ENNReal.measurable_ofReal.comp (measurable_ite_pos_quadrant hcont'')
  rw [archimedeanSurvivalMeasure_def,
    withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hf_meas.aemeasurable]
  have hinner : ∀ x ∈ Set.Ioi a,
      (∫⁻ y in Set.Ioi b, ENNReal.ofReal (f (x, y))) = ENNReal.ofReal (-ψ' (x + b)) := by
    intro x hx
    have hx0 : 0 < x := ha.trans_lt hx
    have hderiv_y : ∀ y ∈ Set.Ioi b, HasDerivAt (fun t ↦ ψ' (x + t)) (ψ'' (x + y)) y := by
      intro y hy
      have hxy : 0 < x + y := by linarith [hb.trans_lt hy]
      simpa [Function.comp_def] using (hψ'' (x + y) hxy).comp y ((hasDerivAt_id y).const_add x)
    have hcont_b : ContinuousWithinAt (fun t ↦ ψ' (x + t)) (Set.Ici b) b :=
      ((hψ'' (x + b) (by linarith)).comp b
        ((hasDerivAt_id b).const_add x)).continuousAt.continuousWithinAt
    have hnonneg_y : ∀ y ∈ Set.Ioi b, 0 ≤ ψ'' (x + y) := fun y hy ↦
      hψ.deriv2_nonneg hψ' hψ'' (by linarith [hb.trans_lt hy])
    have htop_y : Tendsto (fun t ↦ ψ' (x + t)) atTop (𝓝 0) :=
      (hψ.tendsto_deriv_atTop hψ').comp (tendsto_atTop_add_const_left _ x tendsto_id)
    have hint_y : IntegrableOn (fun y ↦ ψ'' (x + y)) (Set.Ioi b) :=
      integrableOn_Ioi_deriv_of_nonneg hcont_b hderiv_y hnonneg_y htop_y
    have hval_y : (∫ y in Set.Ioi b, ψ'' (x + y)) = -ψ' (x + b) := by
      simpa using integral_Ioi_of_hasDerivAt_of_nonneg hcont_b hderiv_y hnonneg_y htop_y
    have hcongr : (fun y ↦ ENNReal.ofReal (f (x, y))) =ᵐ[volume.restrict (Set.Ioi b)]
        fun y ↦ ENNReal.ofReal (ψ'' (x + y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hb.trans_lt hy
      simp [f, hx0, hy0]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_y
        ((ae_restrict_mem measurableSet_Ioi).mono hnonneg_y),
      hval_y]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hderiv_x : ∀ x ∈ Set.Ioi a, HasDerivAt (fun t ↦ -ψ (t + b)) (-ψ' (x + b)) x := by
    intro x hx
    have hxb : 0 < x + b := by linarith [ha.trans_lt hx]
    simpa [Function.comp_def, Pi.neg_def] using
      ((hψ' (x + b) hxb).comp x ((hasDerivAt_id x).add_const b)).neg
  have hcont_a : ContinuousWithinAt (fun t ↦ -ψ (t + b)) (Set.Ici a) a := by
    have hcomp : ContinuousOn (fun t : ℝ ↦ -ψ (t + b)) (Set.Ici a) :=
      (hψ.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ add_nonneg (ha.trans ht) hb).neg
    exact hcomp a self_mem_Ici
  have hnonneg_x : ∀ x ∈ Set.Ioi a, 0 ≤ -ψ' (x + b) := fun x hx ↦
    neg_nonneg.mpr (hψ.deriv_nonpos hψ' (by linarith [ha.trans_lt hx]))
  have htop_x : Tendsto (fun t ↦ -ψ (t + b)) atTop (𝓝 0) := by
    simpa using (hψ.tendsto_atTop.comp (tendsto_atTop_add_const_right _ b tendsto_id)).neg
  have hint_x : IntegrableOn (fun x ↦ -ψ' (x + b)) (Set.Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg hcont_a hderiv_x hnonneg_x htop_x
  have hval_x : (∫ x in Set.Ioi a, -ψ' (x + b)) = ψ (a + b) := by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg hcont_a hderiv_x hnonneg_x htop_x
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      ((ae_restrict_mem measurableSet_Ioi).mono hnonneg_x),
    hval_x]

private lemma archimedeanSurvivalMeasure_compl_pos_quadrant (ψ'' : ℝ → ℝ) :
    archimedeanSurvivalMeasure ψ'' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ = 0 := by
  have hQc : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ :=
    (measurableSet_Ioi.prod measurableSet_Ioi).compl
  rw [archimedeanSurvivalMeasure_def, withDensity_apply _ hQc]
  have hae : (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then ψ'' (p.1 + p.2) else 0)) =ᵐ[volume.restrict
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_mem hQc] with p hp
    have hnot : ¬ (0 < p.1 ∧ 0 < p.2) := hp
    simp [hnot]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- For every `C²` strict Laplace-type generator `ψ`, `archimedeanSurvivalMeasure ψ''` is a
probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_archimedeanSurvivalMeasure {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0)) :
    IsProbabilityMeasure (archimedeanSurvivalMeasure ψ'') := by
  refine ⟨?_⟩
  have hQ : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  rw [← measure_add_measure_compl hQ,
    archimedeanSurvivalMeasure_Ioi_prod_Ioi_nonneg hψ hψ' hψ'' hcont'' le_rfl le_rfl,
    archimedeanSurvivalMeasure_compl_pos_quadrant, add_zero, add_zero, hψ.map_zero,
    ENNReal.ofReal_one]

/-- Exact upper-quadrant survival function of `archimedeanSurvivalMeasure ψ''` on `[0, ∞)²`:
`jointSurvival (archimedeanSurvivalMeasure ψ'') a b = ψ (a + b)`. -/
theorem jointSurvival_archimedeanSurvivalMeasure {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jointSurvival (archimedeanSurvivalMeasure ψ'') a b = ψ (a + b) := by
  rw [jointSurvival_def, measureReal_def,
    archimedeanSurvivalMeasure_Ioi_prod_Ioi_nonneg hψ hψ' hψ'' hcont'' ha hb,
    ENNReal.toReal_ofReal (hψ.apply_pos (add_nonneg ha hb)).le]

private lemma jointSurvival_archimedeanSurvivalMeasure_eq_max {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0)) (x y : ℝ) :
    jointSurvival (archimedeanSurvivalMeasure ψ'') x y = ψ (max x 0 + max y 0) := by
  have _ : IsProbabilityMeasure (archimedeanSurvivalMeasure ψ'') :=
    isProbabilityMeasure_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
  have hinter : (Set.Ioi x ×ˢ Set.Ioi y) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
      Set.Ioi (max x 0) ×ˢ Set.Ioi (max y 0) := by
    ext ⟨u, v⟩; simp [max_lt_iff]; tauto
  rw [jointSurvival_def, ← jointSurvival_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
      (le_max_right x 0) (le_max_right y 0), jointSurvival_def, ← hinter]
  refine (measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_left ?_).symm
  rw [measureReal_eq_zero_iff]
  exact measure_mono_null (t := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ)
    (fun _ h hQ ↦ h.2 ⟨h.1, hQ⟩) (archimedeanSurvivalMeasure_compl_pos_quadrant ψ'')

/-- **Survival copula identification**: for every `C²` strict Laplace-type generator `ψ`, the
survival copula of `archimedeanSurvivalMeasure ψ''` equals `Copula.ofStrictLaplace ψ hψ`. -/
theorem sklarCopula_survival_archimedeanSurvivalMeasure {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    [IsProbabilityMeasure (archimedeanSurvivalMeasure ψ'')] :
    (sklarCopula (archimedeanSurvivalMeasure ψ'')).survival = Copula.ofStrictLaplace ψ hψ := by
  let μ := archimedeanSurvivalMeasure ψ''
  have hcdf1 (x : ℝ) : 1 - cdf μ.fst x = ψ (max x 0) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.fst,
      map_measureReal_apply measurable_fst measurableSet_Ioi]
    have hpre : Prod.fst ⁻¹' Set.Ioi x = Set.Ioi x ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre]
    have hsub : Set.Ioi x ×ˢ Set.Ioi (0 : ℝ) ⊆ Set.Ioi x ×ˢ (Set.univ : Set ℝ) :=
      Set.prod_mono Subset.rfl (subset_univ _)
    have heq : μ.real (Set.Ioi x ×ˢ (Set.univ : Set ℝ)) = μ.real (Set.Ioi x ×ˢ Set.Ioi (0 : ℝ)) :=
      (measureReal_eq_measureReal_of_null_sdiff hsub <| by
        rw [measureReal_eq_zero_iff]
        exact measure_mono_null (t := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ)
          (fun _ hp hQ ↦ hp.2 ⟨hp.1.1, hQ.2⟩)
          (archimedeanSurvivalMeasure_compl_pos_quadrant ψ'')).symm
    rw [heq, ← jointSurvival_def,
      jointSurvival_archimedeanSurvivalMeasure_eq_max hψ hψ' hψ'' hcont'', max_self, add_zero]
  have hcdf2 (y : ℝ) : 1 - cdf μ.snd y = ψ (max y 0) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.snd,
      map_measureReal_apply measurable_snd measurableSet_Ioi]
    have hpre : Prod.snd ⁻¹' Set.Ioi y = (Set.univ : Set ℝ) ×ˢ Set.Ioi y := by
      ext ⟨u, v⟩; simp
    rw [hpre]
    have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi y ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi y :=
      Set.prod_mono (subset_univ _) Subset.rfl
    have heq : μ.real ((Set.univ : Set ℝ) ×ˢ Set.Ioi y) = μ.real (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi y) :=
      (measureReal_eq_measureReal_of_null_sdiff hsub <| by
        rw [measureReal_eq_zero_iff]
        exact measure_mono_null (t := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ)
          (fun _ hp hQ ↦ hp.2 ⟨hQ.1, hp.1.2⟩)
          (archimedeanSurvivalMeasure_compl_pos_quadrant ψ'')).symm
    rw [heq, ← jointSurvival_def,
      jointSurvival_archimedeanSurvivalMeasure_eq_max hψ hψ' hψ'' hcont'', max_self, zero_add]
  have hsk : (Copula.ofStrictLaplace ψ hψ).survival = sklarCopula μ := by
    refine eq_sklarCopula_of_jointCdf_eq μ fun x y ↦ ?_
    have hsurv := jointSurvival_eq μ x y
    rw [Copula.survival_apply, coe_cdfUnit, coe_cdfUnit]
    have hu : (unitInterval.symm (cdfUnit μ.fst x) : ℝ) = ψ (max x 0) := by
      rw [unitInterval.coe_symm_eq, coe_cdfUnit, hcdf1]
    have hv : (unitInterval.symm (cdfUnit μ.snd y) : ℝ) = ψ (max y 0) := by
      rw [unitInterval.coe_symm_eq, coe_cdfUnit, hcdf2]
    have hu_pos : 0 < (unitInterval.symm (cdfUnit μ.fst x) : ℝ) :=
      hu.symm ▸ hψ.apply_pos (le_max_right x 0)
    have hv_pos : 0 < (unitInterval.symm (cdfUnit μ.snd y) : ℝ) :=
      hv.symm ▸ hψ.apply_pos (le_max_right y 0)
    rw [Copula.ofStrictLaplace_apply_of_pos hψ hu_pos hv_pos, hu, hv,
      strictLaplaceInv_apply_self hψ (le_max_right x 0),
      strictLaplaceInv_apply_self hψ (le_max_right y 0),
      ← jointSurvival_archimedeanSurvivalMeasure_eq_max hψ hψ' hψ'' hcont'']
    linarith
  rw [← hsk, Copula.survival_survival]

private lemma integral_mul_deriv_sq_add_mul_apply_deriv2 {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0)) :
    IntegrableOn (fun s ↦ s * ψ s * ψ'' s) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), s * (ψ' s) ^ 2) +
        (∫ s in Set.Ioi (0 : ℝ), s * ψ s * ψ'' s) = 1 / 2 := by
  let F : ℝ → ℝ := fun s ↦ if s = 0 then -1 / 2 else s * ψ s * ψ' s - (ψ s) ^ 2 / 2
  let G : ℝ → ℝ := fun s ↦ s * (ψ' s) ^ 2 + s * ψ s * ψ'' s
  have hF_lim0 : Tendsto (fun s ↦ s * ψ s * ψ' s - (ψ s) ^ 2 / 2) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
    have hcont0 : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
      rw [← hψ.map_zero]
      exact (hψ.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hmul0 : Tendsto (fun s ↦ s * ψ s * ψ' s) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun s ↦ s * ψ s * ψ' s) = fun s ↦ (s * ψ' s) * ψ s := by ext s; ring
      rw [heq]
      simpa using (hψ.tendsto_mul_deriv_nhdsGT_zero hψ').mul hcont0
    have hsq0 : Tendsto (fun s ↦ (ψ s) ^ 2 / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa using (hcont0.pow 2).div_const (2 : ℝ)
    convert hmul0.sub hsq0 using 1
    norm_num
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show F 0 = -1 / 2 by simp [F],
      show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) by ext s; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, hF_lim0.congr' ?_⟩
    · simpa [F] using tendsto_pure_nhds F 0
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [F, hs.ne']
  have hF_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt F (G s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun t ↦ t * ψ t * ψ' t - (ψ t) ^ 2 / 2) (G s) s := by
      have h1 : HasDerivAt (fun t ↦ t * ψ t) (1 * ψ s + s * ψ' s) s :=
        (hasDerivAt_id s).mul (hψ' s hs)
      have h2 : HasDerivAt (fun t ↦ t * ψ t * ψ' t)
          ((1 * ψ s + s * ψ' s) * ψ' s + s * ψ s * ψ'' s) s :=
        h1.mul (hψ'' s hs)
      have h3 : HasDerivAt (fun t ↦ (ψ t) ^ 2 / 2) ((ψ' s * ψ s + ψ s * ψ' s) / 2) s := by
        have hsq : (fun t ↦ (ψ t) ^ 2 / 2) = fun t ↦ (ψ t * ψ t) / 2 := by ext t; rw [sq]
        rw [hsq]
        exact ((hψ' s hs).mul (hψ' s hs)).div_const 2
      convert h2.sub h3 using 1
      dsimp [G]; ring
    refine hd1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t (ht : 0 < t)
    simp [F, ht.ne']
  have hG_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ G s := fun s hs ↦
    add_nonneg (mul_nonneg (le_of_lt hs) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (le_of_lt hs) (hψ.apply_pos (le_of_lt hs)).le)
        (hψ.deriv2_nonneg hψ' hψ'' hs))
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun s ↦ s * ψ s * ψ' s) atTop (𝓝 0) := by
      have heq : (fun s ↦ s * ψ s * ψ' s) = fun s ↦ (s * ψ' s) * ψ s := by ext s; ring
      rw [heq]
      simpa using (hψ.tendsto_mul_deriv_atTop hψ').mul hψ.tendsto_atTop
    have hsq_top : Tendsto (fun s ↦ (ψ s) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (hψ.tendsto_atTop.pow 2).div_const (2 : ℝ)
    have hsub_top : Tendsto (fun s ↦ s * ψ s * ψ' s - (ψ s) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using hmul_top.sub hsq_top
    refine hsub_top.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s (hs : 0 < s)
    simp [F, hs.ne']
  have hG_int : IntegrableOn G (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hG_nonneg hF_top
  have hG_val : (∫ s in Set.Ioi (0 : ℝ), G s) = 1 / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hG_nonneg hF_top]
    simp only [F, ↓reduceIte]
    norm_num
  have hcont_ψ' : ContinuousOn ψ' (Set.Ioi 0) := fun s hs ↦
    (hψ'' s hs).continuousAt.continuousWithinAt
  have hcont_1 : ContinuousOn (fun s ↦ s * (ψ' s) ^ 2) (Set.Ioi 0) :=
    continuousOn_id.mul (hcont_ψ'.pow 2)
  have hcont_2 : ContinuousOn (fun s ↦ s * ψ s * ψ'' s) (Set.Ioi 0) :=
    (continuousOn_id.mul (hψ.continuousOn.mono Ioi_subset_Ici_self)).mul hcont''
  have hint_1 : IntegrableOn (fun s ↦ s * (ψ' s) ^ 2) (Set.Ioi 0) := by
    refine hG_int.mono' (hcont_1.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le (sq_nonneg _))]
    have h2nn : 0 ≤ s * ψ s * ψ'' s :=
      mul_nonneg (mul_nonneg hs.le (hψ.apply_pos hs.le).le) (hψ.deriv2_nonneg hψ' hψ'' hs)
    dsimp [G]; linarith
  have hint_2 : IntegrableOn (fun s ↦ s * ψ s * ψ'' s) (Set.Ioi 0) := by
    refine hG_int.mono' (hcont_2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have h2nn : 0 ≤ s * ψ s * ψ'' s :=
      mul_nonneg (mul_nonneg hs.le (hψ.apply_pos hs.le).le) (hψ.deriv2_nonneg hψ' hψ'' hs)
    rw [Real.norm_eq_abs, abs_of_nonneg h2nn]
    have h1nn : 0 ≤ s * (ψ' s) ^ 2 := mul_nonneg hs.le (sq_nonneg _)
    dsimp [G]; linarith
  exact ⟨hint_2, by rw [← integral_add hint_1 hint_2]; exact hG_val⟩

/-- Exact Kendall's tau of the canonical Archimedean survival-density law
`archimedeanSurvivalMeasure ψ''`. -/
theorem kendallTau_archimedeanSurvivalMeasure {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0)) :
    kendallTau (archimedeanSurvivalMeasure ψ'') =
      1 - 4 * ∫ s in Set.Ioi (0 : ℝ), s * (ψ' s) ^ 2 := by
  let μ := archimedeanSurvivalMeasure ψ''
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
  rw [kendallTau_eq_four_mul_integral_jointSurvival_sub_one μ]
  let hpos : ℝ × ℝ → ℝ := fun z ↦ if 0 < z.1 ∧ 0 < z.2 then ψ (z.1 + z.2) else 0
  have hhpos_meas : Measurable hpos :=
    measurable_ite_pos_quadrant (hψ.continuousOn.mono Ioi_subset_Ici_self)
  have hae_Q : ∀ᵐ z : ℝ × ℝ ∂μ, 0 < z.1 ∧ 0 < z.2 := by
    rw [ae_iff]; exact archimedeanSurvivalMeasure_compl_pos_quadrant ψ''
  have hae_eq : (fun z : ℝ × ℝ ↦ jointSurvival μ z.1 z.2) =ᵐ[μ] hpos := by
    filter_upwards [hae_Q] with z ⟨hz1, hz2⟩
    simp only [hpos, hz1, hz2, and_self, ↓reduceIte]
    exact jointSurvival_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont'' hz1.le hz2.le
  have hhpos_nn : 0 ≤ᵐ[μ] hpos := .of_forall fun z ↦ by
    dsimp [hpos]; split_ifs with hz
    · exact (hψ.apply_pos (add_pos hz.1 hz.2).le).le
    · exact le_rfl
  let g : ℝ → ℝ := fun s ↦ if 0 < s then ψ s * ψ'' s else 0
  have hg_meas : Measurable fun s ↦ ENNReal.ofReal (g s) :=
    ENNReal.measurable_ofReal.comp
      (measurable_ite_pos_Ioi ((hψ.continuousOn.mono Ioi_subset_Ici_self).mul hcont''))
  have hf_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then ψ'' (p.1 + p.2) else 0) :=
    ENNReal.measurable_ofReal.comp (measurable_ite_pos_quadrant hcont'')
  have hlint_eq : (∫⁻ z, ENNReal.ofReal (hpos z) ∂μ) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * ψ s * ψ'' s) := by
    dsimp only [μ]
    have hhpos_ofReal_meas : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (hpos z) :=
      ENNReal.measurable_ofReal.comp hhpos_meas
    rw [archimedeanSurvivalMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hf_meas hhpos_ofReal_meas]
    have hprod_eq : (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then ψ'' (p.1 + p.2) else 0) *
          ENNReal.ofReal (hpos p)) =
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g (p.1 + p.2))) := by
      ext ⟨x, y⟩
      by_cases hxy : 0 < x ∧ 0 < y
      · have hs : 0 < x + y := add_pos hxy.1 hxy.2
        have hψ''nn : 0 ≤ ψ'' (x + y) := hψ.deriv2_nonneg hψ' hψ'' hs
        simp [hpos, g, hxy, hs, ← ENNReal.ofReal_mul hψ''nn, mul_comm]
      · simp [hpos, hxy]
    have hg_add_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (g (p.1 + p.2)) :=
      hg_meas.comp measurable_add
    simp only [Pi.mul_apply]
    rw [hprod_eq, lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hg_add_meas.aemeasurable]
    have hshift (x : ℝ) :
        (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (x + y))) =
          ∫⁻ s in Set.Ioi x, ENNReal.ofReal (g s) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self
          (fun s : ℝ ↦ (Set.Ioi x).indicator (fun t ↦ ENNReal.ofReal (g t)) s) x]
      congr 1; ext y
      by_cases hy : 0 < y
      · simp [hy, lt_add_of_pos_right x hy]
      · simp [hy, show ¬ x < x + y by linarith]
    simp_rw [hshift]
    have htri : (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi x, ENNReal.ofReal (g s)) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
          if x < s then ENNReal.ofReal (g s) else 0 := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext s
      by_cases hxs : x < s
      · have hs0 : 0 < s := hx.trans hxs
        simp [hxs, hs0]
      · simp [Set.indicator, hxs]
    rw [htri]
    have hmeas_tri : Measurable fun p : ℝ × ℝ ↦ if p.1 < p.2 then ENNReal.ofReal (g p.2) else 0 :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (hg_meas.comp measurable_snd) measurable_const
    rw [lintegral_lintegral_swap hmeas_tri.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hind : (fun x : ℝ ↦ if x < s then ENNReal.ofReal (g s) else 0) =
        (Set.Iio s).indicator (fun _ ↦ ENNReal.ofReal (g s)) := by
      ext x; by_cases hxs : x < s <;> simp [hxs]
    rw [hind, setLIntegral_indicator measurableSet_Iio, setLIntegral_const,
      show Set.Iio s ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) s by ext x; simp [and_comm],
      Real.volume_Ioo, sub_zero, mul_comm,
      ← ENNReal.ofReal_mul hs.le]
    simp [g, hs, mul_assoc]
  obtain ⟨hint_2, hsum⟩ := integral_mul_deriv_sq_add_mul_apply_deriv2 hψ hψ' hψ'' hcont''
  have h2_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ s * ψ s * ψ'' s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (mul_nonneg hs.le (hψ.apply_pos hs.le).le) (hψ.deriv2_nonneg hψ' hψ'' hs)
  have hI : (∫ z, jointSurvival μ z.1 z.2 ∂μ) = ∫ s in Set.Ioi (0 : ℝ), s * ψ s * ψ'' s := by
    rw [integral_congr_ae hae_eq,
      integral_eq_lintegral_of_nonneg_ae hhpos_nn hhpos_meas.aestronglyMeasurable,
      hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_2 h2_nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae h2_nn)]
  rw [hI]
  linarith

/-- **Genest–MacKay theorem for strict Archimedean Sklar copulas**: if `π` is a planar probability
measure with atom-free marginals whose Sklar copula is `Copula.ofStrictLaplace ψ hψ` for a `C²`
strict Laplace-type generator `ψ`, then
`kendallTau π = 1 - 4 * ∫ s in Set.Ioi 0, s * (ψ' s) ^ 2`. -/
theorem kendallTau_of_sklarCopula_ofStrictLaplace {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {ψ ψ' ψ'' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    (hcop : sklarCopula π = Copula.ofStrictLaplace ψ hψ) :
    kendallTau π = 1 - 4 * ∫ s in Set.Ioi (0 : ℝ), s * (ψ' s) ^ 2 := by
  have _ : IsProbabilityMeasure (archimedeanSurvivalMeasure ψ'') :=
    isProbabilityMeasure_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
  have hsurv := sklarCopula_survival_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
  rw [eq_kendallTau_of_sklarCopula_eq_survival (hcop.trans hsurv.symm),
    kendallTau_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont'']

/-- **Genest–MacKay theorem for strict Archimedean survival copulas**: if `π` is a planar
probability measure with atom-free marginals whose survival copula is
`Copula.ofStrictLaplace ψ hψ` for a `C²` strict Laplace-type generator `ψ`, then
`kendallTau π = 1 - 4 * ∫ s in Set.Ioi 0, s * (ψ' s) ^ 2`. -/
theorem kendallTau_of_sklarCopula_survival_ofStrictLaplace {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {ψ ψ' ψ'' : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'' : ∀ s > 0, HasDerivAt ψ' (ψ'' s) s)
    (hcont'' : ContinuousOn ψ'' (Set.Ioi 0))
    (hcop : (sklarCopula π).survival = Copula.ofStrictLaplace ψ hψ) :
    kendallTau π = 1 - 4 * ∫ s in Set.Ioi (0 : ℝ), s * (ψ' s) ^ 2 := by
  have _ : IsProbabilityMeasure (archimedeanSurvivalMeasure ψ'') :=
    isProbabilityMeasure_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
  have hsurv := sklarCopula_survival_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont''
  rw [eq_kendallTau_of_sklarCopula_survival_eq (hcop.trans hsurv.symm),
    kendallTau_archimedeanSurvivalMeasure hψ hψ' hψ'' hcont'']

/-! ### 4. Explicit Clayton and Independence Evaluations -/

private lemma clayton_eq_ofStrictLaplace {θ : ℝ} (hθ : 0 < θ) :
    Copula.clayton θ hθ =
      Copula.ofStrictLaplace (claytonGen θ) (isStrictLaplaceGenerator_claytonGen hθ) := by
  ext u v
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm; subst hu_eq; simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv_eq : v = 0 := Subtype.ext hv0.symm; subst hv_eq; simp
  rw [Copula.clayton_apply_of_pos hθ hu hv,
    Copula.ofStrictLaplace_apply_of_pos (isStrictLaplaceGenerator_claytonGen hθ) hu hv,
    strictLaplaceInv_claytonGen hθ ⟨hu, u.property.2⟩, strictLaplaceInv_claytonGen hθ ⟨hv,
        v.property.2⟩,
    claytonGen_apply]
  congr 1; field_simp [hθ.ne']; ring

private lemma hasDerivAt_claytonGen {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (claytonGen θ) (-(1 + θ * s) ^ (-1 / θ - 1)) s := by
  have hfun : claytonGen θ = fun t : ℝ ↦ (1 + θ * t) ^ (-1 / θ) := funext (claytonGen_apply θ)
  rw [hfun]
  have hpos : 0 < 1 + θ * s := by nlinarith
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + θ * t) θ s := by
    simpa using ((hasDerivAt_id s).const_mul θ).const_add 1
  have hrpow := hlin.rpow_const (p := -1 / θ) (Or.inl hpos.ne')
  convert hrpow using 1
  field_simp [hθ.ne']

private lemma hasDerivAt_claytonGen_deriv {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ -(1 + θ * t) ^ (-1 / θ - 1))
      ((1 + θ) * (1 + θ * s) ^ (-1 / θ - 2)) s := by
  have hpos : 0 < 1 + θ * s := by nlinarith
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + θ * t) θ s := by
    simpa using ((hasDerivAt_id s).const_mul θ).const_add 1
  have hrpow := (hlin.rpow_const (p := -1 / θ - 1) (Or.inl hpos.ne')).neg
  convert hrpow using 1
  have hexp : -1 / θ - 1 - 1 = -1 / θ - 2 := by ring
  rw [hexp]
  field_simp [hθ.ne']
  ring

private lemma integral_claytonGen_deriv_sq {θ : ℝ} (hθ : 0 < θ) :
    (∫ s in Set.Ioi (0 : ℝ), s * (-(1 + θ * s) ^ (-1 / θ - 1)) ^ 2) = 1 / (2 * (2 + θ)) := by
  let G : ℝ → ℝ := fun s ↦
    (1 / (θ * (2 + θ))) * (1 + θ * s) ^ (-2 / θ - 1) - (1 / (2 * θ)) * (1 + θ * s) ^ (-2 / θ)
  have hθ2 : 0 < 2 + θ := by linarith
  have hG_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (s * (-(1 + θ * s) ^ (-1 / θ - 1)) ^ 2) s := by
    intro s hs
    have hpos : 0 < 1 + θ * s := by nlinarith [mem_Ici.mp hs]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + θ * t) θ s := by
      simpa using ((hasDerivAt_id s).const_mul θ).const_add 1
    have h1 := (hlin.rpow_const (p := -2 / θ - 1) (Or.inl hpos.ne')).const_mul (1 / (θ * (2 + θ)))
    have h2 := (hlin.rpow_const (p := -2 / θ) (Or.inl hpos.ne')).const_mul (1 / (2 * θ))
    convert h1.sub h2 using 1
    have hsq : (-(1 + θ * s) ^ (-1 / θ - 1)) ^ 2 = (1 + θ * s) ^ (-2 / θ - 2) := by
      rw [neg_sq, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 1; push_cast; ring
    have hstep : (1 + θ * s) ^ (-2 / θ - 1) = (1 + θ * s) * (1 + θ * s) ^ (-2 / θ - 2) := by
      conv_lhs => rw [show -2 / θ - 1 = 1 + (-2 / θ - 2) by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hexp : -2 / θ - 1 - 1 = -2 / θ - 2 := by ring
    rw [hsq, hexp, hstep]
    field_simp [hθ.ne', hθ2.ne']
    ring
  have hG_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * (-(1 + θ * s) ^ (-1 / θ - 1)) ^ 2 :=
    fun s hs ↦ mul_nonneg (le_of_lt hs) (sq_nonneg _)
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have haff : Tendsto (fun s : ℝ ↦ 1 + θ * s) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hθ tendsto_id)
    have hp1 : 0 < 2 / θ + 1 := by positivity
    have hp2 : 0 < 2 / θ := by positivity
    have ht1 : Tendsto (fun s : ℝ ↦ (1 + θ * s) ^ (-2 / θ - 1)) atTop (𝓝 0) := by
      have heq : (fun s : ℝ ↦ (1 + θ * s) ^ (-2 / θ - 1)) =
          (fun x : ℝ ↦ x ^ (-(2 / θ + 1))) ∘ fun s : ℝ ↦ 1 + θ * s := by
        ext s; simp only [Function.comp_apply]; congr 1; ring
      rw [heq]; exact (tendsto_rpow_neg_atTop hp1).comp haff
    have ht2 : Tendsto (fun s : ℝ ↦ (1 + θ * s) ^ (-2 / θ)) atTop (𝓝 0) := by
      have heq : (fun s : ℝ ↦ (1 + θ * s) ^ (-2 / θ)) =
          (fun x : ℝ ↦ x ^ (-(2 / θ))) ∘ fun s : ℝ ↦ 1 + θ * s := by
        ext s; simp only [Function.comp_apply]; congr 1; ring
      rw [heq]; exact (tendsto_rpow_neg_atTop hp2).comp haff
    simpa [G] using (ht1.const_mul (1 / (θ * (2 + θ)))).sub (ht2.const_mul (1 / (2 * θ)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG_nonneg hG_top]
  simp only [G, mul_zero, add_zero, Real.one_rpow, mul_one, zero_sub]
  field_simp [hθ.ne', hθ2.ne']
  ring

private lemma continuousOn_claytonGen_deriv2 {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (fun s : ℝ ↦ (1 + θ) * (1 + θ * s) ^ (-1 / θ - 2)) (Set.Ioi 0) :=
  continuousOn_const.mul <|
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const fun s hs ↦
      Or.inl (by nlinarith [mem_Ioi.mp hs] : 0 < 1 + θ * s).ne'

/-- **Clayton Kendall's tau (Sklar copula)**: for every planar probability measure `π` with
atom-free marginals and `sklarCopula π = Copula.clayton θ hθ` (`θ > 0`),
`kendallTau π = θ / (2 + θ)`. -/
theorem kendallTau_of_sklarCopula_clayton {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {θ : ℝ} (hθ : 0 < θ) (hcop : sklarCopula π = Copula.clayton θ hθ) :
    kendallTau π = θ / (2 + θ) := by
  rw [kendallTau_of_sklarCopula_ofStrictLaplace (isStrictLaplaceGenerator_claytonGen hθ)
      (fun _ hs ↦ hasDerivAt_claytonGen hθ hs) (fun _ hs ↦ hasDerivAt_claytonGen_deriv hθ hs)
      (continuousOn_claytonGen_deriv2 hθ) (hcop.trans (clayton_eq_ofStrictLaplace hθ)),
    integral_claytonGen_deriv_sq hθ]
  have hθ2 : (2 : ℝ) + θ ≠ 0 := by linarith
  field_simp [hθ2]
  ring

/-- **Clayton Kendall's tau (survival copula)**: for every planar probability measure `π` with
atom-free marginals and `(sklarCopula π).survival = Copula.clayton θ hθ` (`θ > 0`),
`kendallTau π = θ / (2 + θ)`. -/
theorem kendallTau_of_sklarCopula_survival_clayton {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {θ : ℝ} (hθ : 0 < θ) (hcop : (sklarCopula π).survival = Copula.clayton θ hθ) :
    kendallTau π = θ / (2 + θ) := by
  rw [kendallTau_of_sklarCopula_survival_ofStrictLaplace (isStrictLaplaceGenerator_claytonGen hθ)
      (fun _ hs ↦ hasDerivAt_claytonGen hθ hs) (fun _ hs ↦ hasDerivAt_claytonGen_deriv hθ hs)
      (continuousOn_claytonGen_deriv2 hθ) (hcop.trans (clayton_eq_ofStrictLaplace hθ)),
    integral_claytonGen_deriv_sq hθ]
  have hθ2 : (2 : ℝ) + θ ≠ 0 := by linarith
  field_simp [hθ2]
  ring

/-- **Inverse-parameterized Clayton survival Kendall's tau**: for `γ > 0` and a planar probability
measure `π` with atom-free marginals and survival copula `Copula.clayton (1 / γ) _`,
`kendallTau π = 1 / (1 + 2 * γ)`. -/
theorem kendallTau_of_sklarCopula_survival_clayton_inv {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {γ : ℝ} (hγ : 0 < γ)
    (hcop : (sklarCopula π).survival = Copula.clayton (1 / γ) (one_div_pos.mpr hγ)) :
    kendallTau π = 1 / (1 + 2 * γ) := by
  rw [kendallTau_of_sklarCopula_survival_clayton (one_div_pos.mpr hγ) hcop]
  have hden : (1 : ℝ) + 2 * γ ≠ 0 := by linarith
  field_simp [hγ.ne', hden]
  ring

/-- **Independence verification on `expLaplaceGen`**: evaluating the Genest–MacKay integral for
`ψ(s) = exp(-s)` yields `1 - 4 ∫_0^∞ s (-exp(-s))² ds = 0`, matching `Copula.indep`. -/
theorem one_sub_four_mul_integral_expLaplaceGen_deriv_sq :
    1 - 4 * ∫ s in Set.Ioi (0 : ℝ), s * (-Real.exp (-s)) ^ 2 = 0 := by
  let H : ℝ → ℝ := fun s ↦ -((2 * s + 1) / 4) * Real.exp (-2 * s)
  have hH_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt H (s * (-Real.exp (-s)) ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -((2 * t + 1) / 4)) (-1 / 2) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 s := by
        simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).add_const 1
      convert (hlin.div_const 4).neg using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * s)) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    rw [neg_sq, sq, ← Real.exp_add, show -s + -s = -2 * s by ring]
    ring
  have hH_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * (-Real.exp (-s)) ^ 2 :=
    fun s hs ↦ mul_nonneg (le_of_lt hs) (sq_nonneg _)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ 2 * s) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_id
    have ht1 : Tendsto (fun s : ℝ ↦ (2 * s) * Real.exp (-(2 * s))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2
    have ht2 : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * s))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp h2
    have hcomb : Tendsto (fun s : ℝ ↦
        (-1 / 4) * ((2 * s) * Real.exp (-(2 * s))) + (-1 / 4) * Real.exp (-(2 * s)))
        atTop (𝓝 0) := by
      simpa using (ht1.const_mul (-1 / 4)).add (ht2.const_mul (-1 / 4))
    refine hcomb.congr fun s ↦ ?_
    dsimp [H]
    rw [show -2 * s = -(2 * s) by ring]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hH_deriv hH_nonneg hH_top]
  simp only [H]
  norm_num

end ProbabilityTheory

end

end
