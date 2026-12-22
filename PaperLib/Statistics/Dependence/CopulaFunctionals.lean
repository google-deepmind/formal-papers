/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Concordance.Spearman

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Copula Rank and Regression Dependence Functionals

This module develops copula-level rank concordance and regression dependence functionals on
`unitInterval × unitInterval` (`[0, 1]²`):

1. **Spearman's Footrule**: `Copula.spearmanFootrule`, set-integral representation, concordance
   monotonicity, transpose and survival invariance, sharp range `[-1 / 2, 1]`, and closed-form
   evaluations on `indep`, `frechetUpper`, `frechetLower`, and `fgm`.
2. **Blest's Measure of Rank Correlation**: `Copula.blestMeasure`, centered and uncentered integral
   forms, concordance monotonicity, survival complementarity
   `C.blestMeasure + C.survival.blestMeasure = 2 * C.spearmanRho`, sharp range `[-1, 1]`, and
   exact values on `indep`, `frechetUpper`, `frechetLower`, and `fgm`.
3. **Dette--Siburg--Stoimenov Regression Dependence**: `Copula.detteRegDep`, set-integral
   representation, almost-everywhere Lipschitz differentiability of marginal slices, sharp range
   `[0, 1]`, survival invariance, and exact evaluations on `indep`, `frechetUpper`, `frechetLower`,
   and `fgm`.
4. **Asymmetric Cubic Copula Witness**: `Copula.asymCubic` separating `blestMeasure` from
   `spearmanRho` and illustrating asymmetry under coordinate transposition.

## Main declarations

* `ProbabilityTheory.Copula.spearmanFootrule`,
  `ProbabilityTheory.Copula.spearmanFootrule_mem_Icc`: Spearman's footrule and sharp range.
* `ProbabilityTheory.Copula.blestMeasure`,
  `ProbabilityTheory.Copula.blestMeasure_add_survival`,
  `ProbabilityTheory.Copula.blestMeasure_mem_Icc`: Blest's measure, survival complementarity, and
  sharp range.
* `ProbabilityTheory.Copula.detteRegDep`, `ProbabilityTheory.Copula.detteRegDep_mem_Icc`,
  `ProbabilityTheory.Copula.detteRegDep_survival`: Dette--Siburg--Stoimenov regression dependence.
* `ProbabilityTheory.Copula.asymCubic`, `ProbabilityTheory.copulaFunctionals_witnesses`:
  asymmetric cubic copula and interior/boundary witnesses.

## References

* Ashok Kumar Pathak, Mohd. Arshad, Qazi J. Azhad, Mukti Khetan, Arvind Pandey, *A Novel
  Bivariate Generalized Weibull Distribution with Properties and Applications*, arXiv:2107.11998
  (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

section Helpers

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
    unitInterval.measurableEmbedding_subtypeVal.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_prod_unitInterval_eq_setIntegral (F : ℝ × ℝ → ℝ) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F z := by
  have hmp : MeasurePreserving (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ))
      (volume : Measure (unitInterval × unitInterval))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    exact unitInterval.measurePreserving_subtypeVal.prod unitInterval.measurePreserving_subtypeVal
  rw [← hmp.map_eq, (unitInterval.measurableEmbedding_subtypeVal.prodMap
    unitInterval.measurableEmbedding_subtypeVal).integral_map]; rfl

private lemma integral_unitInterval_symm (f : unitInterval → ℝ) :
    (∫ u : unitInterval, f (unitInterval.symm u)) = ∫ u, f u :=
  (unitInterval.symmMeasurableEquiv.measurableEmbedding.integral_map f).symm.trans
    (by
      rw [show (⇑unitInterval.symmMeasurableEquiv : unitInterval → unitInterval) =
        unitInterval.symm from rfl, unitInterval.measurePreserving_symm.map_eq])

private lemma integral_prod_unitInterval_symm (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (unitInterval.symm p.1, unitInterval.symm p.2)) =
      ∫ p, F p := by
  have hmp : MeasurePreserving (Prod.map unitInterval.symm unitInterval.symm) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm
  have hme : MeasurableEmbedding (Prod.map unitInterval.symm unitInterval.symm) :=
    unitInterval.symmMeasurableEquiv.measurableEmbedding.prodMap
      unitInterval.symmMeasurableEquiv.measurableEmbedding
  exact (hme.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_unitInterval_poly4 {f : unitInterval → ℝ} (a b c d e : ℝ)
    (hf : ∀ u : unitInterval,
      f u = a + b * (u : ℝ) + c * (u : ℝ) ^ 2 + d * (u : ℝ) ^ 3 + e * (u : ℝ) ^ 4) :
    (∫ u : unitInterval, f u) = a + b / 2 + c / 3 + d / 4 + e / 5 := by
  rw [show f = fun u : unitInterval ↦
      a + b * (u : ℝ) + c * (u : ℝ) ^ 2 + d * (u : ℝ) ^ 3 + e * (u : ℝ) ^ 4 from funext hf,
    integral_unitInterval_eq_intervalIntegral
      (fun x : ℝ ↦ a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ a * t + b / 2 * t ^ 2 +
      c / 3 * t ^ 3 + d / 4 * t ^ 4 + e / 5 * t ^ 5)
      (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) x := fun x _ ↦ by
    have h1 := (hasDerivAt_id' x).const_mul a
    have h2 := ((hasDerivAt_id' x).fun_pow 2).const_mul (b / 2)
    have h3 := ((hasDerivAt_id' x).fun_pow 3).const_mul (c / 3)
    have h4 := ((hasDerivAt_id' x).fun_pow 4).const_mul (d / 4)
    have h5 := ((hasDerivAt_id' x).fun_pow 5).const_mul (e / 5)
    refine ((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).congr_deriv ?_
    simp; ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

private lemma integral_prod_unitInterval_sep {F : unitInterval × unitInterval → ℝ}
    (f g : unitInterval → ℝ) (hF : ∀ p : unitInterval × unitInterval, F p = f p.1 * g p.2) :
    (∫ p : unitInterval × unitInterval, F p) =
      (∫ u : unitInterval, f u) * (∫ v : unitInterval, g v) := by
  rw [show F = fun p : unitInterval × unitInterval ↦ f p.1 * g p.2 from funext hF,
    Measure.volume_eq_prod unitInterval unitInterval, integral_prod_mul]

private lemma ae_mem_Ioo_unitInterval :
    ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo 0 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun u (hu : u ∈ {u : unitInterval | (u : ℝ) ∉ Set.Ioo 0 1}) ↦ by
    simp only [mem_Ioo, not_and, not_lt] at hu
    rcases eq_or_lt_of_le u.property.1 with h0 | h0
    · exact Or.inl (Subtype.ext h0.symm)
    · exact Or.inr (Subtype.ext (le_antisymm u.property.2 (hu h0))) :
    {u : unitInterval | (u : ℝ) ∉ Set.Ioo 0 1} ⊆ ({0, 1} : Set unitInterval))
    (measure_union_null (measure_singleton (0 : unitInterval))
      (measure_singleton (1 : unitInterval)))

private lemma ae_prod_mem_Ioo_unitInterval :
    ∀ᵐ p : unitInterval × unitInterval ∂volume,
      (p.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (p.2 : ℝ) ∈ Set.Ioo 0 1 := by
  rw [Measure.volume_eq_prod unitInterval unitInterval]
  exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Ioo_unitInterval).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitInterval)

end Helpers

namespace Copula

/-! ### 1. Spearman's Footrule -/

section SpearmanFootrule

/-- **Copula Spearman's footrule** `ψ(C) = 6 ∫_{[0, 1]} C(u, u) du - 2` on `unitInterval`. -/
def spearmanFootrule (C : Copula) : ℝ := 6 * (∫ u : unitInterval, C u u) - 2

/-- Definitional unfolding of `ProbabilityTheory.Copula.spearmanFootrule`. -/
theorem spearmanFootrule_def (C : Copula) :
    C.spearmanFootrule = 6 * (∫ u : unitInterval, C u u) - 2 := (rfl)

/-- Set-integral representation of `Copula.spearmanFootrule` over `Set.Icc 0 1`. -/
theorem spearmanFootrule_eq_setIntegral (C : Copula) :
    C.spearmanFootrule = 6 * (∫ x in Set.Icc (0 : ℝ) 1, C.cdf x x) - 2 := by
  rw [spearmanFootrule_def, ← integral_unitInterval_eq_setIntegral (fun x ↦ C.cdf x x)]
  simp only [cdf_coe]

private lemma integrable_diag (C : Copula) : Integrable (fun u : unitInterval ↦ C u u) volume :=
  integrable_of_continuous_compact (C.continuous_uncurry.comp (continuous_id.prodMk continuous_id))

/-- Spearman's footrule is monotone with respect to the concordance partial order on copulas. -/
theorem spearmanFootrule_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) :
    C₁.spearmanFootrule ≤ C₂.spearmanFootrule := by
  rw [spearmanFootrule_def, spearmanFootrule_def]
  linarith [integral_mono C₁.integrable_diag C₂.integrable_diag fun u ↦ h u u]

/-- Transpose invariance of Spearman's footrule: `C.swap.spearmanFootrule = C.spearmanFootrule`. -/
@[simp] theorem spearmanFootrule_swap (C : Copula) :
    C.swap.spearmanFootrule = C.spearmanFootrule := by
  simp only [spearmanFootrule_def, swap_apply]

/-- Survival invariance of Spearman's footrule:
`C.survival.spearmanFootrule = C.spearmanFootrule`. -/
@[simp] theorem spearmanFootrule_survival (C : Copula) :
    C.survival.spearmanFootrule = C.spearmanFootrule := by
  rw [spearmanFootrule_def, spearmanFootrule_def]
  have hint_lin : (∫ u : unitInterval, 2 * (u : ℝ) - 1) = 0 := by
    rw [integral_unitInterval_poly4 (-1) 2 0 0 0 (fun _ ↦ by ring)]; norm_num
  rw [show (fun u : unitInterval ↦ C.survival u u) =
        fun u : unitInterval ↦ (2 * (u : ℝ) - 1) + C (unitInterval.symm u) (unitInterval.symm u)
      from funext fun u ↦ by rw [survival_apply]; ring,
    integral_add (f := fun u : unitInterval ↦ 2 * (u : ℝ) - 1)
      (g := fun u : unitInterval ↦ C (unitInterval.symm u) (unitInterval.symm u))
      (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact (C.continuous_uncurry.comp
        (unitInterval.continuous_symm.prodMk unitInterval.continuous_symm))),
    hint_lin, zero_add, integral_unitInterval_symm (fun u : unitInterval ↦ C u u)]

/-- Spearman's footrule of the independence copula `Copula.indep` is `0`. -/
@[simp] theorem spearmanFootrule_indep : indep.spearmanFootrule = 0 := by
  rw [spearmanFootrule_def,
    integral_unitInterval_poly4 0 0 1 0 0 (fun u ↦ by rw [indep_apply]; ring)]; norm_num

/-- Spearman's footrule of the upper Fréchet--Hoeffding copula `Copula.frechetUpper` is `1`. -/
@[simp] theorem spearmanFootrule_frechetUpper : frechetUpper.spearmanFootrule = 1 := by
  rw [spearmanFootrule_def,
    integral_unitInterval_poly4 0 1 0 0 0 (fun u ↦ by rw [frechetUpper_apply, min_self]; ring)]
  norm_num

/-- Spearman's footrule of the lower Fréchet--Hoeffding copula `Copula.frechetLower` is `-1 / 2`.
-/
@[simp] theorem spearmanFootrule_frechetLower : frechetLower.spearmanFootrule = -1 / 2 := by
  rw [spearmanFootrule_def, show (fun u : unitInterval ↦ frechetLower u u) =
      fun u : unitInterval ↦ frechetLower.cdf u u from
      funext fun u ↦ (frechetLower.cdf_coe u u).symm,
    integral_unitInterval_eq_intervalIntegral (fun x ↦ frechetLower.cdf x x)]
  have hcongr : Set.EqOn (fun x : ℝ ↦ frechetLower.cdf x x)
      (fun x : ℝ ↦ max (2 * x - 1) 0) (uIcc 0 1) := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx; dsimp only
    rw [frechetLower.cdf_of_mem_Icc hx hx, frechetLower_apply]
    change max (x + x - 1) 0 = _; ring_nf
  have hm : Continuous fun x : ℝ ↦ max (2 * x - 1) 0 := by fun_prop
  have hlo : EqOn (fun x : ℝ ↦ max (2 * x - 1) 0) (fun _ ↦ 0) (uIcc 0 (1 / 2)) := by
    intro x hx; rw [uIcc_of_le (by norm_num)] at hx; exact max_eq_right (by linarith [hx.2])
  have hhi : EqOn (fun x : ℝ ↦ max (2 * x - 1) 0) (fun x ↦ 2 * x - 1) (uIcc (1 / 2) 1) := by
    intro x hx; rw [uIcc_of_le (by norm_num)] at hx; exact max_eq_left (by linarith [hx.1])
  have hderiv_lin : ∀ x ∈ uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * x - 1) x := fun x _ ↦ by
    refine (((hasDerivAt_id' x).fun_pow 2).fun_sub (hasDerivAt_id' x)).congr_deriv ?_
    simp
  rw [intervalIntegral.integral_congr hcongr,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable 0 (1 / 2)) (hm.intervalIntegrable (1 / 2) 1),
    intervalIntegral.integral_congr hlo, intervalIntegral.integral_congr hhi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_lin
      (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_const]; norm_num

/-- Spearman's footrule of the Farlie--Gumbel--Morgenstern copula `Copula.fgm θ hθ` equals `θ / 5`
for `θ ∈ Set.Icc (-1) 1`. -/
@[simp] theorem spearmanFootrule_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).spearmanFootrule = θ / 5 := by
  rw [spearmanFootrule_def,
    integral_unitInterval_poly4 0 0 (1 + θ) (-2 * θ) θ (fun u ↦ by rw [fgm_apply]; ring)]; ring

/-- Sharp universal range bound for Spearman's footrule:
`C.spearmanFootrule ∈ Set.Icc (-1 / 2) 1` for every bivariate copula `C`. -/
theorem spearmanFootrule_mem_Icc (C : Copula) :
    C.spearmanFootrule ∈ Set.Icc (-1 / 2 : ℝ) 1 :=
  ⟨spearmanFootrule_frechetLower ▸ spearmanFootrule_mono (bot_le : frechetLower ≤ C),
   spearmanFootrule_frechetUpper ▸ spearmanFootrule_mono (le_top : C ≤ frechetUpper)⟩

/-- Absolute bound `|C.spearmanFootrule| ≤ 1` for every bivariate copula `C`. -/
theorem abs_spearmanFootrule_le_one (C : Copula) : |C.spearmanFootrule| ≤ 1 :=
  abs_le.mpr ⟨by linarith [C.spearmanFootrule_mem_Icc.1], C.spearmanFootrule_mem_Icc.2⟩

end SpearmanFootrule

/-! ### 2. Blest's Measure of Rank Correlation -/

section BlestMeasure

/-- **Blest's measure of rank correlation**
`ν(C) = 24 ∫_{[0, 1]²} (1 - u) (C(u, v) - u v) du dv` on `unitInterval²`. -/
def blestMeasure (C : Copula) : ℝ :=
  24 * ∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2)

/-- Definitional unfolding of `ProbabilityTheory.Copula.blestMeasure`. -/
theorem blestMeasure_def (C : Copula) : C.blestMeasure =
    24 * ∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2) :=
  (rfl)

/-- Set-integral representation of `Copula.blestMeasure` over `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem blestMeasure_eq_setIntegral (C : Copula) : C.blestMeasure =
    24 * ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (1 - z.1) * (C.cdf z.1 z.2 - z.1 * z.2) := by
  rw [blestMeasure_def, ← integral_prod_unitInterval_eq_setIntegral
    (fun z ↦ (1 - z.1) * (C.cdf z.1 z.2 - z.1 * z.2))]
  simp only [cdf_coe]

private lemma integrable_blest_kernel (C : Copula) :
    Integrable (fun p : unitInterval × unitInterval ↦
      (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2)) volume :=
  integrable_of_continuous_compact (μ := volume)
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (C.continuous_uncurry.sub
        ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_subtypeVal.comp continuous_snd))))

/-- Uncentered integral identity `C.blestMeasure = 24 * ∫ p, (1 - p.1) * C p.1 p.2 - 2`. -/
theorem blestMeasure_eq_integral (C : Copula) :
    C.blestMeasure = 24 * (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * C p.1 p.2) - 2 := by
  have heval :
      (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * ((p.1 : ℝ) * p.2)) = 1 / 12 := by
    rw [integral_prod_unitInterval_sep (fun u : unitInterval ↦ (u : ℝ) * (1 - u))
        (fun v : unitInterval ↦ (v : ℝ)) (fun _ ↦ by ring),
      integral_unitInterval_poly4 0 1 (-1) 0 0 (fun _ ↦ by ring),
      integral_unitInterval_poly4 0 1 0 0 0 (fun _ ↦ by ring)]; norm_num
  rw [blestMeasure_def, show (fun p : unitInterval × unitInterval ↦
      (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2)) = fun p ↦ (1 - (p.1 : ℝ)) * C p.1 p.2 -
      (1 - (p.1 : ℝ)) * ((p.1 : ℝ) * p.2) from funext fun _ ↦ by ring,
    integral_sub (f := fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * C p.1 p.2)
      (g := fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * ((p.1 : ℝ) * p.2))
      (integrable_of_continuous_compact (μ := volume) ((continuous_const.sub
        (continuous_subtypeVal.comp continuous_fst)).mul C.continuous_uncurry))
      (integrable_of_continuous_compact (by fun_prop)), heval]; ring

/-- Blest's measure is monotone with respect to the concordance partial order on copulas. -/
theorem blestMeasure_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) :
    C₁.blestMeasure ≤ C₂.blestMeasure := by
  rw [blestMeasure_def, blestMeasure_def]
  exact mul_le_mul_of_nonneg_left (integral_mono C₁.integrable_blest_kernel
    C₂.integrable_blest_kernel fun p ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right (h p.1 p.2) _)
      (unitInterval.one_sub_nonneg p.1)) (by norm_num)

/-- Survival complementarity identity for Blest's measure and Spearman's rho:
`C.blestMeasure + C.survival.blestMeasure = 2 * C.spearmanRho`. -/
theorem blestMeasure_add_survival (C : Copula) :
    C.blestMeasure + C.survival.blestMeasure = 2 * C.spearmanRho := by
  have hsurv : C.survival.blestMeasure =
      24 * ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * (C p.1 p.2 - (p.1 : ℝ) * p.2) := by
    rw [blestMeasure_def, show (fun p : unitInterval × unitInterval ↦
        (1 - (p.1 : ℝ)) * (C.survival p.1 p.2 - (p.1 : ℝ) * p.2)) =
        fun p ↦ (unitInterval.symm p.1 : ℝ) * (C (unitInterval.symm p.1) (unitInterval.symm p.2) -
          (unitInterval.symm p.1 : ℝ) * (unitInterval.symm p.2 : ℝ)) from funext fun p ↦ by
        rw [survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]; ring,
      integral_prod_unitInterval_symm (fun q ↦ (q.1 : ℝ) * (C q.1 q.2 - (q.1 : ℝ) * q.2))]
  rw [blestMeasure_def, hsurv, ← mul_add, ← integral_add
      (f := fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2))
      (g := fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * (C p.1 p.2 - (p.1 : ℝ) * p.2))
      C.integrable_blest_kernel (integrable_of_continuous_compact (μ := volume)
        ((continuous_subtypeVal.comp continuous_fst).mul (C.continuous_uncurry.sub
          ((continuous_subtypeVal.comp continuous_fst).mul
            (continuous_subtypeVal.comp continuous_snd))))),
    show (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * (C p.1 p.2 - (p.1 : ℝ) * p.2) +
        (p.1 : ℝ) * (C p.1 p.2 - (p.1 : ℝ) * p.2)) = fun p ↦ C p.1 p.2 - (p.1 : ℝ) * p.2 from
      funext fun _ ↦ by ring, spearmanRho_eq_integral_sub]; ring

/-- Blest's measure of the independence copula `Copula.indep` is `0`. -/
@[simp] theorem blestMeasure_indep : indep.blestMeasure = 0 := by simp [blestMeasure_def]

/-- Blest's measure of the upper Fréchet--Hoeffding copula `Copula.frechetUpper` is `1`. -/
@[simp] theorem blestMeasure_frechetUpper : frechetUpper.blestMeasure = 1 := by
  have hslice (u : unitInterval) : (∫ v : unitInterval, (1 - (u : ℝ)) * frechetUpper u v) =
      (1 - (u : ℝ)) * ((u : ℝ) - (u : ℝ) ^ 2 / 2) := by
    rw [integral_const_mul]; congr 1
    have hm : Continuous fun y : ℝ ↦ min (u : ℝ) y := by fun_prop
    have hle1 : EqOn (fun y : ℝ ↦ min (u : ℝ) y) (fun y : ℝ ↦ y) (uIcc 0 (u : ℝ)) := by
      intro y hy; rw [uIcc_of_le u.property.1] at hy; exact min_eq_right hy.2
    have hle2 : EqOn (fun y : ℝ ↦ min (u : ℝ) y) (fun _ ↦ (u : ℝ)) (uIcc (u : ℝ) 1) := by
      intro y hy; rw [uIcc_of_le u.property.2] at hy; exact min_eq_left hy.1
    have hderiv_id : ∀ y ∈ uIcc (0 : ℝ) (u : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := fun y _ ↦ by
      refine (((hasDerivAt_id' y).fun_pow 2).div_const 2).congr_deriv ?_
      simp
    simp only [frechetUpper_apply]
    rw [integral_unitInterval_eq_intervalIntegral (fun y ↦ min (u : ℝ) y),
      ← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable 0 (u : ℝ))
        (hm.intervalIntegrable (u : ℝ) 1),
      intervalIntegral.integral_congr hle1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_id
        (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_congr hle2, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [blestMeasure_eq_integral, Measure.volume_eq_prod unitInterval unitInterval, integral_prod
    (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * frechetUpper p.1 p.2)
    (by rw [← Measure.volume_eq_prod unitInterval unitInterval]
        exact integrable_of_continuous_compact (μ := volume) ((continuous_const.sub
          (continuous_subtypeVal.comp continuous_fst)).mul frechetUpper.continuous_uncurry))]
  simp_rw [hslice]
  rw [integral_unitInterval_poly4 0 1 (-3 / 2) (1 / 2) 0 (fun _ ↦ by ring)]; norm_num

/-- Blest's measure of the lower Fréchet--Hoeffding copula `Copula.frechetLower` is `-1`. -/
@[simp] theorem blestMeasure_frechetLower : frechetLower.blestMeasure = -1 := by
  have h := blestMeasure_add_survival frechetLower
  rw [survival_frechetLower, spearmanRho_frechetLower] at h; linarith

/-- Blest's measure of the Farlie--Gumbel--Morgenstern copula `Copula.fgm θ hθ` equals `θ / 3` for
`θ ∈ Set.Icc (-1) 1`. -/
@[simp] theorem blestMeasure_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).blestMeasure = θ / 3 := by
  rw [blestMeasure_def, show (fun p : unitInterval × unitInterval ↦
      (1 - (p.1 : ℝ)) * (fgm θ hθ p.1 p.2 - (p.1 : ℝ) * p.2)) = fun p ↦ θ * (((p.1 : ℝ) *
      (1 - p.1) ^ 2) * ((p.2 : ℝ) * (1 - p.2))) from funext fun p ↦ by rw [fgm_apply]; ring,
    integral_const_mul, integral_prod_unitInterval_sep (fun u : unitInterval ↦ (u : ℝ) *
      (1 - u) ^ 2) (fun v : unitInterval ↦ (v : ℝ) * (1 - v)) (fun _ ↦ rfl),
    integral_unitInterval_poly4 0 1 (-2) 1 0 (fun _ ↦ by ring),
    integral_unitInterval_poly4 0 1 (-1) 0 0 (fun _ ↦ by ring)]; ring

/-- Sharp universal range bound for Blest's measure: `C.blestMeasure ∈ Set.Icc (-1) 1` for every
bivariate copula `C`. -/
theorem blestMeasure_mem_Icc (C : Copula) : C.blestMeasure ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨blestMeasure_frechetLower ▸ blestMeasure_mono (bot_le : frechetLower ≤ C),
   blestMeasure_frechetUpper ▸ blestMeasure_mono (le_top : C ≤ frechetUpper)⟩

/-- Sharp absolute bound `|C.blestMeasure| ≤ 1` for every bivariate copula `C`. -/
theorem abs_blestMeasure_le_one (C : Copula) : |C.blestMeasure| ≤ 1 :=
  abs_le.mpr C.blestMeasure_mem_Icc

end BlestMeasure

/-! ### 3. Dette--Siburg--Stoimenov Regression Dependence -/

section DetteRegDep

/-- **Dette--Siburg--Stoimenov regression dependence measure**
`r(C) = 6 ∫_{[0, 1]²} (∂₁ C(u, v))² du dv - 2` on `unitInterval²`. -/
def detteRegDep (C : Copula) : ℝ :=
  6 * (∫ p : unitInterval × unitInterval,
    (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) - 2

/-- Definitional unfolding of `ProbabilityTheory.Copula.detteRegDep`. -/
theorem detteRegDep_def (C : Copula) : C.detteRegDep =
    6 * (∫ p : unitInterval × unitInterval,
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) - 2 := (rfl)

/-- Set-integral representation of `Copula.detteRegDep` over `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem detteRegDep_eq_setIntegral (C : Copula) : C.detteRegDep =
    6 * (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (deriv (fun s : ℝ ↦ C.cdf s z.2) z.1) ^ 2) - 2 := by
  rw [detteRegDep_def, ← integral_prod_unitInterval_eq_setIntegral
    (fun z ↦ (deriv (fun s : ℝ ↦ C.cdf s z.2) z.1) ^ 2)]

private lemma cdf_left_sub_bounds (C : Copula) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (v : unitInterval) :
    0 ≤ C.cdf x₂ v - C.cdf x₁ v ∧ C.cdf x₂ v - C.cdf x₁ v ≤ x₂ - x₁ := by
  have hv : Set.projIcc 0 1 zero_le_one (v : ℝ) = v := Set.projIcc_of_mem zero_le_one v.property
  rw [cdf_def, cdf_def, hv]
  have hu := Set.monotone_projIcc (a := 0) (b := 1) zero_le_one hx
  have hrect := C.rectVol_nonneg hu (unitInterval.le_one' (t := v))
  rw [rectVol_def, one_right, one_right] at hrect
  have habs := Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one (c := x₂) (d := x₁)
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at habs
  exact ⟨sub_nonneg.mpr (C.mono_left hu v), by linarith [(le_abs_self _).trans habs]⟩

private lemma deriv_cdf_mem_Icc (C : Copula) (x : ℝ) (v : unitInterval) :
    deriv (fun s : ℝ ↦ C.cdf s v) x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hd : DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s v) x
  · refine isClosed_Icc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_compl_singleton_iff] at ht; rw [slope_def_field]
    rcases lt_or_gt_of_ne ht with htx | hxt
    · obtain ⟨h0, h1⟩ := cdf_left_sub_bounds C htx.le v
      rw [show (C.cdf t v - C.cdf x v) / (t - x) = (C.cdf x v - C.cdf t v) / (x - t) by
        field_simp; ring]
      exact ⟨div_nonneg h0 (sub_pos.mpr htx).le, (div_le_one (sub_pos.mpr htx)).mpr h1⟩
    · obtain ⟨h0, h1⟩ := cdf_left_sub_bounds C hxt.le v
      exact ⟨div_nonneg h0 (sub_pos.mpr hxt).le, (div_le_one (sub_pos.mpr hxt)).mpr h1⟩
  · rw [deriv_zero_of_not_differentiableAt hd]; exact ⟨le_rfl, zero_le_one⟩

private lemma lipschitzWith_cdf_left (C : Copula) (v : unitInterval) :
    LipschitzWith 1 (fun s : ℝ ↦ C.cdf s v) :=
  LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by simpa [Real.dist_eq] using C.abs_sub_cdf_le s₂ s₁ v v

private lemma intervalIntegral_deriv_cdf (C : Copula) (v : unitInterval) :
    (∫ x in (0 : ℝ)..1, deriv (fun s : ℝ ↦ C.cdf s v) x) = v := by
  have hac :=
    ((lipschitzWith_cdf_left C v).lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
  rw [hac.integral_deriv_eq_sub, C.cdf_of_one_le_left le_rfl v, C.cdf_of_nonpos_left le_rfl v]
  simp

private lemma measurable_deriv_cdf (C : Copula) :
    Measurable (fun p : unitInterval × unitInterval ↦
      deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) := by
  have hcont : Continuous (Function.uncurry fun v s : ℝ ↦ C.cdf s v) :=
    C.continuous_uncurry_cdf.comp (continuous_snd.prodMk continuous_fst)
  simpa only [Function.comp_def] using
    (measurable_deriv_with_param (𝕜 := ℝ) hcont).comp
      ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst)).measurable

private lemma integrable_unitInterval_of_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)

private lemma integrable_deriv_cdf_sq (C : Copula) :
    Integrable (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) volume :=
  integrable_unitInterval_of_bound (C.measurable_deriv_cdf.pow_const 2) fun p ↦
    ⟨sq_nonneg _, by obtain ⟨_, _⟩ := deriv_cdf_mem_Icc C p.1 p.2; nlinarith⟩

private lemma integrable_deriv_cdf (C : Copula) :
    Integrable (fun p : unitInterval × unitInterval ↦
      deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) volume :=
  integrable_unitInterval_of_bound C.measurable_deriv_cdf fun p ↦ deriv_cdf_mem_Icc C p.1 p.2

private lemma integral_deriv_cdf_eq_half (C : Copula) :
    (∫ p : unitInterval × unitInterval,
      deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) = 1 / 2 := by
  rw [Measure.volume_eq_prod unitInterval unitInterval, integral_prod_symm
    (fun p : unitInterval × unitInterval ↦ deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ))
    (by rw [← Measure.volume_eq_prod unitInterval unitInterval]; exact C.integrable_deriv_cdf)]
  simp_rw [fun v : unitInterval ↦ show
    (∫ u : unitInterval, deriv (fun s : ℝ ↦ C.cdf s (v : ℝ)) (u : ℝ)) = v by
    rw [integral_unitInterval_eq_intervalIntegral (fun u ↦ deriv (fun s ↦ C.cdf s v) u),
      intervalIntegral_deriv_cdf C v]]
  rw [integral_unitInterval_poly4 (f := fun v : unitInterval ↦ (v : ℝ)) 0 1 0 0 0
    (fun _ ↦ by ring)]; norm_num

private lemma integral_deriv_cdf_sq_mem_Icc (C : Copula) :
    (∫ p : unitInterval × unitInterval,
        (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) ∈
      Set.Icc (1 / 3 : ℝ) (1 / 2) := by
  have hslice (v : unitInterval) :
      (v : ℝ) ^ 2 ≤ (∫ u : unitInterval, (deriv (fun s : ℝ ↦ C.cdf s (v : ℝ)) (u : ℝ)) ^ 2) ∧
        (∫ u : unitInterval, (deriv (fun s : ℝ ↦ C.cdf s (v : ℝ)) (u : ℝ)) ^ 2) ≤ (v : ℝ) := by
    let g : unitInterval → ℝ := fun u ↦ deriv (fun s : ℝ ↦ C.cdf s (v : ℝ)) (u : ℝ)
    have hgm : Measurable g := C.measurable_deriv_cdf.comp (measurable_id.prodMk measurable_const)
    have hg1 := integrable_unitInterval_of_bound (μ := volume) hgm (fun u ↦ deriv_cdf_mem_Icc C u v)
    have hg2 := integrable_unitInterval_of_bound (μ := volume) (hgm.pow_const 2) fun u ↦
      ⟨sq_nonneg _, by obtain ⟨_, _⟩ := deriv_cdf_mem_Icc C u v; nlinarith⟩
    have hge : (∫ u, g u) = (v : ℝ) := by
      rw [integral_unitInterval_eq_intervalIntegral (fun u ↦ deriv (fun s ↦ C.cdf s v) u),
        intervalIntegral_deriv_cdf C v]
    have hnn : (0 : ℝ) ≤ ∫ u, (g u - (v : ℝ)) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun u ↦ (g u - (v : ℝ)) ^ 2) =
        fun u ↦ (g u ^ 2 - 2 * (v : ℝ) * g u) + (v : ℝ) ^ 2 from funext fun _ ↦ by ring,
      integral_add (f := fun u ↦ g u ^ 2 - 2 * (v : ℝ) * g u) (g := fun _ ↦ (v : ℝ) ^ 2)
        (hg2.sub (hg1.const_mul (2 * (v : ℝ)))) (integrable_const _),
      integral_sub (f := fun u ↦ g u ^ 2) (g := fun u ↦ 2 * (v : ℝ) * g u)
        hg2 (hg1.const_mul (2 * (v : ℝ))),
      integral_const_mul, hge, integral_const] at hnn
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hnn
    exact ⟨by linarith, (integral_mono hg2 hg1 fun u ↦ by
      obtain ⟨_, _⟩ := deriv_cdf_mem_Icc C u v; nlinarith).trans_eq hge⟩
  have hint_sq : Integrable (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod unitInterval unitInterval]; exact C.integrable_deriv_cdf_sq
  rw [Measure.volume_eq_prod unitInterval unitInterval, integral_prod_symm
    (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) hint_sq]
  exact ⟨by
      have h := integral_mono (integrable_of_continuous_compact
        (f := fun v : unitInterval ↦ (v : ℝ) ^ 2) (by fun_prop))
        hint_sq.integral_prod_right (fun v ↦ (hslice v).1)
      rw [integral_unitInterval_poly4 (f := fun v : unitInterval ↦ (v : ℝ) ^ 2) 0 0 1 0 0
        (fun _ ↦ by ring)] at h; linarith,
    by
      have h := integral_mono hint_sq.integral_prod_right
        (integrable_of_continuous_compact continuous_subtypeVal) (fun v ↦ (hslice v).2)
      rw [integral_unitInterval_poly4 (f := fun v : unitInterval ↦ (v : ℝ)) 0 1 0 0 0
        (fun _ ↦ by ring)] at h; linarith⟩

/-- Nonnegativity of Dette--Siburg--Stoimenov's regression dependence: `0 ≤ C.detteRegDep` for
every bivariate copula `C`. -/
theorem detteRegDep_nonneg (C : Copula) : 0 ≤ C.detteRegDep := by
  rw [detteRegDep_def]; linarith [C.integral_deriv_cdf_sq_mem_Icc.1]

/-- Sharp upper bound for Dette--Siburg--Stoimenov's regression dependence: `C.detteRegDep ≤ 1` for
every bivariate copula `C`. -/
theorem detteRegDep_le_one (C : Copula) : C.detteRegDep ≤ 1 := by
  rw [detteRegDep_def]; linarith [C.integral_deriv_cdf_sq_mem_Icc.2]

/-- Universal range inclusion `C.detteRegDep ∈ Set.Icc 0 1` for every bivariate copula `C`. -/
theorem detteRegDep_mem_Icc (C : Copula) : C.detteRegDep ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨C.detteRegDep_nonneg, C.detteRegDep_le_one⟩

private lemma ae_differentiableAt_cdf (C : Copula) :
    ∀ᵐ p : unitInterval × unitInterval ∂volume,
      DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) := by
  have hcont : Continuous (Function.uncurry fun v s : ℝ ↦ C.cdf s v) :=
    C.continuous_uncurry_cdf.comp (continuous_snd.prodMk continuous_fst)
  let E : Set (unitInterval × unitInterval) :=
    (fun p : unitInterval × unitInterval ↦ ((p.2 : ℝ), (p.1 : ℝ))) ⁻¹'
      {q : ℝ × ℝ | DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s q.1) q.2}
  have hm : Measurable (fun p : unitInterval × unitInterval ↦ ((p.2 : ℝ), (p.1 : ℝ))) :=
    (measurable_subtypeVal.comp measurable_snd).prodMk
      (measurable_subtypeVal.comp measurable_fst)
  have hE : MeasurableSet E :=
    (measurableSet_of_differentiableAt_with_param (𝕜 := ℝ) hcont).preimage hm
  rw [ae_iff, Measure.volume_eq_prod unitInterval unitInterval]
  change (volume.prod volume) Eᶜ = 0
  rw [Measure.prod_apply_symm hE.compl]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun v ↦ ?_)
  change (volume : Measure unitInterval) {x : unitInterval | (x, v) ∈ Eᶜ} = 0
  have hae := ((lipschitzWith_cdf_left C v).lipschitzOnWith
    (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval.ae_differentiableAt
  rw [ae_iff, uIcc_of_le zero_le_one] at hae
  let N : Set ℝ := {t : ℝ | ¬ DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s v) t}
  have hN : MeasurableSet N :=
    (measurableSet_of_differentiableAt (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (f := fun s : ℝ ↦ C.cdf s v)).compl
  have hsub : {x : unitInterval | (x, v) ∈ Eᶜ} ⊆ ((↑) : unitInterval → ℝ) ⁻¹' N :=
    fun _ hx ↦ hx
  refine measure_mono_null hsub ?_
  rw [unitInterval.measurePreserving_subtypeVal.measure_preimage hN.nullMeasurableSet,
    Measure.restrict_apply' measurableSet_Icc,
    show N ∩ Set.Icc (0 : ℝ) 1 = {t : ℝ | ¬ (t ∈ Set.Icc (0 : ℝ) 1 →
        DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s v) t)} from by
      ext t; simp [N, not_imp]; tauto]
  exact hae

/-- Survival invariance of Dette--Siburg--Stoimenov's regression dependence:
`C.survival.detteRegDep = C.detteRegDep`. -/
@[simp] theorem detteRegDep_survival (C : Copula) : C.survival.detteRegDep = C.detteRegDep := by
  have hmp : MeasurePreserving (Prod.map unitInterval.symm unitInterval.symm) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm
  let D : unitInterval × unitInterval → ℝ :=
    fun q ↦ deriv (fun t : ℝ ↦ C.cdf t (q.2 : ℝ)) (q.1 : ℝ)
  have hae_eq :
      (fun p : unitInterval × unitInterval ↦
        (deriv (fun s : ℝ ↦ C.survival.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) =ᵐ[volume]
      fun p : unitInterval × unitInterval ↦
        (1 - D (unitInterval.symm p.1, unitInterval.symm p.2)) ^ 2 := by
    filter_upwards [ae_prod_mem_Ioo_unitInterval,
      hmp.quasiMeasurePreserving.ae (ae_differentiableAt_cdf C)] with ⟨u, v⟩ ⟨hu, _⟩ hdiff
    have hev : (fun s : ℝ ↦ C.survival.cdf s (v : ℝ)) =ᶠ[𝓝 (u : ℝ)]
        fun s : ℝ ↦ s + (v : ℝ) - 1 + C.cdf (1 - s) (unitInterval.symm v : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      rw [C.survival.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hs) v.property, survival_apply,
        C.cdf_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
            (unitInterval.symm v).property]; rfl
    have hdiff' : DifferentiableAt ℝ (fun t : ℝ ↦ C.cdf t (unitInterval.symm v : ℝ))
        (1 - (u : ℝ)) := by rw [← unitInterval.coe_symm_eq u]; exact hdiff
    rw [(((((hasDerivAt_id (u : ℝ)).add_const (v : ℝ)).sub_const 1).add (hdiff'.hasDerivAt.comp
      (u : ℝ) (by simpa using (hasDerivAt_id (u : ℝ)).const_sub (1 : ℝ)))).congr_of_eventuallyEq
      hev).deriv]; simp only [D, unitInterval.coe_symm_eq]; ring
  rw [detteRegDep_def, detteRegDep_def, integral_congr_ae hae_eq,
    integral_prod_unitInterval_symm (fun q ↦ (1 - D q) ^ 2),
    show (fun q ↦ (1 - D q) ^ 2) = fun q ↦ (1 - 2 * D q) + D q ^ 2 from funext fun _ ↦ by ring,
    integral_add (f := fun q ↦ 1 - 2 * D q) (g := fun q ↦ D q ^ 2)
      ((integrable_const 1).sub (C.integrable_deriv_cdf.const_mul 2)) C.integrable_deriv_cdf_sq,
    integral_sub (f := fun _ : unitInterval × unitInterval ↦ (1 : ℝ)) (g := fun q ↦ 2 * D q)
      (integrable_const 1) (C.integrable_deriv_cdf.const_mul 2), integral_const_mul,
    C.integral_deriv_cdf_eq_half, integral_const]; simp only [Measure.real, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul]; ring

/-- Dette--Siburg--Stoimenov's regression dependence of the Farlie--Gumbel--Morgenstern copula
`Copula.fgm θ hθ` equals `θ ^ 2 / 15` for `θ ∈ Set.Icc (-1) 1`. -/
@[simp] theorem detteRegDep_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).detteRegDep = θ ^ 2 / 15 := by
  have hae_eq :
      (fun p : unitInterval × unitInterval ↦
        (deriv (fun s : ℝ ↦ (fgm θ hθ).cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) =ᵐ[volume]
      fun p : unitInterval × unitInterval ↦
        ((p.2 : ℝ) + θ * (1 - 2 * p.1) * p.2 * (1 - p.2)) ^ 2 := by
    filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, _⟩
    have hev : (fun s : ℝ ↦ (fgm θ hθ).cdf s (v : ℝ)) =ᶠ[𝓝 (u : ℝ)]
        fun s : ℝ ↦ (v : ℝ) * s + θ * (v : ℝ) * (1 - v) * (s - s ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      rw [(fgm θ hθ).cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hs) v.property, fgm_apply]; ring
    have hsub : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * (u : ℝ)) (u : ℝ) := by
      simpa using (hasDerivAt_id' (u : ℝ)).fun_sub ((hasDerivAt_id' (u : ℝ)).fun_pow 2)
    have hlin : HasDerivAt (fun s : ℝ ↦ (v : ℝ) * s + θ * (v : ℝ) * (1 - v) * (s - s ^ 2))
        ((v : ℝ) + θ * (1 - 2 * (u : ℝ)) * v * (1 - v)) (u : ℝ) := by
      refine (((hasDerivAt_id' (u : ℝ)).const_mul (v : ℝ)).fun_add
        (hsub.const_mul (θ * (v : ℝ) * (1 - v)))).congr_deriv ?_
      ring
    rw [(hlin.congr_of_eventuallyEq hev).deriv]
  rw [detteRegDep_def, integral_congr_ae hae_eq, Measure.volume_eq_prod unitInterval unitInterval,
    integral_prod (fun p : unitInterval × unitInterval ↦
      ((p.2 : ℝ) + θ * (1 - 2 * p.1) * p.2 * (1 - p.2)) ^ 2)
      (by rw [← Measure.volume_eq_prod unitInterval unitInterval]
          exact integrable_of_continuous_compact (by fun_prop))]
  simp_rw [fun u : unitInterval ↦ show (∫ v : unitInterval, ((v : ℝ) + θ * (1 - 2 * u) * v *
      (1 - v)) ^ 2) = (1 / 3 + θ / 6 + θ ^ 2 / 30) + (-θ / 3 - 2 * θ ^ 2 / 15) * (u : ℝ) +
      (2 * θ ^ 2 / 15) * (u : ℝ) ^ 2 + 0 * (u : ℝ) ^ 3 + 0 * (u : ℝ) ^ 4 by
    let c : ℝ := θ * (1 - 2 * (u : ℝ))
    rw [integral_unitInterval_poly4 0 0 ((1 + c) ^ 2) (-2 * c * (1 + c)) (c ^ 2)
      (fun _ ↦ by dsimp only [c]; ring)]; dsimp only [c]; ring]
  rw [integral_unitInterval_poly4 (f := fun u : unitInterval ↦ (1 / 3 + θ / 6 + θ ^ 2 / 30) +
    (-θ / 3 - 2 * θ ^ 2 / 15) * (u : ℝ) + (2 * θ ^ 2 / 15) * (u : ℝ) ^ 2 + 0 * (u : ℝ) ^ 3 +
    0 * (u : ℝ) ^ 4) (1 / 3 + θ / 6 + θ ^ 2 / 30) (-θ / 3 - 2 * θ ^ 2 / 15) (2 * θ ^ 2 / 15)
    0 0 (fun _ ↦ rfl)]; ring

/-- Dette--Siburg--Stoimenov's regression dependence of the independence copula `Copula.indep` is
`0`. -/
@[simp] theorem detteRegDep_indep : indep.detteRegDep = 0 := by
  have hind : indep = fgm 0 (by norm_num) := by ext u v; simp
  rw [hind, detteRegDep_fgm]; norm_num

private lemma ae_prod_ne_unitInterval :
    ∀ᵐ p : unitInterval × unitInterval ∂volume, (p.1 : ℝ) ≠ (p.2 : ℝ) := by
  rw [ae_iff]
  let S : Set (unitInterval × unitInterval) := {p | (p.1 : ℝ) = (p.2 : ℝ)}
  have hS : IsClosed S := isClosed_eq
    (continuous_subtypeVal.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd)
  rw [show {p : unitInterval × unitInterval | ¬ (p.1 : ℝ) ≠ (p.2 : ℝ)} = S from by ext p; simp [S],
    Measure.volume_eq_prod unitInterval unitInterval, Measure.prod_apply hS.measurableSet]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun u ↦ ?_)
  change (volume : Measure unitInterval) (Prod.mk u ⁻¹' S) = 0
  rw [show Prod.mk u ⁻¹' S = {u} from by ext v; simp [S, Subtype.ext_iff, eq_comm],
    measure_singleton]

private lemma hasDerivAt_frechetUpper_cdf {u v : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo 0 1)
    (hne : (u : ℝ) ≠ (v : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ frechetUpper.cdf s (v : ℝ))
      (if (u : ℝ) < (v : ℝ) then (1 : ℝ) else 0) (u : ℝ) := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn huv))]
    refine (hasDerivAt_id (u : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := (v : ℝ))).mem_nhds ⟨hu.1, huv⟩] with s hs
    rw [frechetUpper.cdf_of_mem_Icc ⟨hs.1.le, hs.2.le.trans v.property.2⟩ v.property,
      frechetUpper_apply, min_eq_left hs.2.le]; rfl
  · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (hvu.not_gt hn))]
    refine (hasDerivAt_const (u : ℝ) (v : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo (a := (v : ℝ)) (b := (1 : ℝ))).mem_nhds ⟨hvu, hu.2⟩] with s hs
    rw [frechetUpper.cdf_of_mem_Icc ⟨v.property.1.trans hs.1.le, hs.2.le⟩ v.property,
      frechetUpper_apply, min_eq_right hs.1.le]

/-- Dette--Siburg--Stoimenov's regression dependence of the upper Fréchet--Hoeffding copula
`Copula.frechetUpper` is `1`. -/
@[simp] theorem detteRegDep_frechetUpper : frechetUpper.detteRegDep = 1 := by
  have hae_eq : (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ frechetUpper.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) =ᵐ[volume]
      fun p ↦ if (p.1 : ℝ) < (p.2 : ℝ) then (1 : ℝ) else 0 := by
    filter_upwards [ae_prod_mem_Ioo_unitInterval, ae_prod_ne_unitInterval] with ⟨u, v⟩ ⟨hu, _⟩ hne
    rw [(hasDerivAt_frechetUpper_cdf hu hne).deriv]; split_ifs <;> norm_num
  have hslice (u : unitInterval) :
      (∫ v : unitInterval, if (u : ℝ) < (v : ℝ) then (1 : ℝ) else 0) = 1 - (u : ℝ) := by
    have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Ioi (u : ℝ) = Set.Ioc (u : ℝ) 1 := by
      ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨u.property.1.trans h1.le, h2⟩, h1⟩⟩
    rw [integral_unitInterval_eq_setIntegral (fun y ↦ if (u : ℝ) < y then (1 : ℝ) else 0),
      show (fun y : ℝ ↦ if (u : ℝ) < y then (1 : ℝ) else 0) = (Set.Ioi (u : ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) from funext fun y ↦ by by_cases hy : (u : ℝ) < y <;> simp [hy],
      setIntegral_indicator measurableSet_Ioi, hset,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le u.property.2]
  rw [detteRegDep_def, integral_congr_ae hae_eq, Measure.volume_eq_prod unitInterval unitInterval,
    integral_prod (fun p : unitInterval × unitInterval ↦
        if (p.1 : ℝ) < (p.2 : ℝ) then (1 : ℝ) else 0)
      (by rw [← Measure.volume_eq_prod unitInterval unitInterval]
          exact integrable_unitInterval_of_bound (Measurable.ite (measurableSet_lt
            (continuous_subtypeVal.comp continuous_fst).measurable
            (continuous_subtypeVal.comp continuous_snd).measurable) measurable_const
            measurable_const) fun p ↦ by
              split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩])]
  simp_rw [hslice]; rw [integral_unitInterval_poly4 1 (-1) 0 0 0 (fun _ ↦ by ring)]; norm_num

/-- Dette--Siburg--Stoimenov's regression dependence of the lower Fréchet--Hoeffding copula
`Copula.frechetLower` is `1`. -/
@[simp] theorem detteRegDep_frechetLower : frechetLower.detteRegDep = 1 := by
  have hmp : MeasurePreserving (Prod.map unitInterval.symm (id : unitInterval → unitInterval))
      volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod (MeasurePreserving.id volume)
  have hae_eq : (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ frechetLower.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) =ᵐ[volume]
      fun p ↦ (deriv (fun t : ℝ ↦ frechetUpper.cdf t (p.2 : ℝ))
        (unitInterval.symm p.1 : ℝ)) ^ 2 := by
    filter_upwards [ae_prod_mem_Ioo_unitInterval,
      hmp.quasiMeasurePreserving.ae ae_prod_ne_unitInterval] with ⟨u, v⟩ ⟨hu, _⟩ hne
    have hev : (fun s : ℝ ↦ frechetLower.cdf s (v : ℝ)) =ᶠ[𝓝 (u : ℝ)]
        fun s : ℝ ↦ (v : ℝ) - frechetUpper.cdf (1 - s) (v : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      rw [frechetLower.cdf_of_mem_Icc (Set.Ioo_subset_Icc_self hs) v.property,
        frechetUpper.cdf_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩ v.property,
        frechetLower_apply, frechetUpper_apply]
      rcases le_total (1 - s) (v : ℝ) with hsv | hsv
      · rw [min_eq_left hsv, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hsv, max_eq_right (by linarith)]; ring
    have hu_symm : (unitInterval.symm u : ℝ) ∈ Set.Ioo 0 1 := by
      rw [unitInterval.coe_symm_eq]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hne_symm : (unitInterval.symm u : ℝ) ≠ (v : ℝ) := by simpa using hne
    have hdU := hasDerivAt_frechetUpper_cdf hu_symm hne_symm
    have hsub1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) (u : ℝ) := by
      simpa using (hasDerivAt_const (u : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (u : ℝ))
    have hdU_comp : HasDerivAt (fun s : ℝ ↦ frechetUpper.cdf (1 - s) (v : ℝ))
        (-(if (unitInterval.symm u : ℝ) < (v : ℝ) then (1 : ℝ) else 0)) (u : ℝ) := by
      simpa [Function.comp_def, unitInterval.coe_symm_eq] using hdU.comp (u : ℝ) hsub1
    have hdL : HasDerivAt (fun s : ℝ ↦ frechetLower.cdf s (v : ℝ))
        (if (unitInterval.symm u : ℝ) < (v : ℝ) then (1 : ℝ) else 0) (u : ℝ) := by
      have hsub := ((hasDerivAt_const (u : ℝ) (v : ℝ)).fun_sub hdU_comp).congr_of_eventuallyEq hev
      simpa using hsub
    rw [hdU.deriv, hdL.deriv]
  have hint_eq : (∫ p : unitInterval × unitInterval,
      (deriv (fun t : ℝ ↦ frechetUpper.cdf t (p.2 : ℝ)) (unitInterval.symm p.1 : ℝ)) ^ 2) =
      ∫ q : unitInterval × unitInterval,
        (deriv (fun t : ℝ ↦ frechetUpper.cdf t (q.2 : ℝ)) (q.1 : ℝ)) ^ 2 := by
    have hme := unitInterval.symmMeasurableEquiv.measurableEmbedding.prodMap
      (@MeasurableEmbedding.id unitInterval inferInstance)
    have him := hme.integral_map (μ := volume) (fun q : unitInterval × unitInterval ↦
      (deriv (fun t : ℝ ↦ frechetUpper.cdf t (q.2 : ℝ)) (q.1 : ℝ)) ^ 2)
    have hmp' : MeasurePreserving
        (Prod.map (⇑unitInterval.symmMeasurableEquiv) (id : unitInterval → unitInterval))
        volume volume := hmp
    have hsymm : ∀ u : unitInterval, unitInterval.symmMeasurableEquiv u = unitInterval.symm u :=
      fun _ ↦ rfl
    rw [hmp'.map_eq] at him
    simp_rw [Prod.map_snd, Prod.map_fst, hsymm, id_eq] at him
    exact him.symm
  rw [detteRegDep_def,
    integral_congr_ae (g := fun p : unitInterval × unitInterval ↦
      (deriv (fun t : ℝ ↦ frechetUpper.cdf t (p.2 : ℝ)) (unitInterval.symm p.1 : ℝ)) ^ 2) hae_eq,
    hint_eq, ← detteRegDep_def, detteRegDep_frechetUpper]

end DetteRegDep

/-! ### 4. Asymmetric Cubic Copula and Witnesses -/

section AsymmetricWitness

/-- Asymmetric cubic copula `C(u, v) = u v + u (1 - u) v (1 - v) (1 - 2 u)` on `unitInterval²`. -/
def asymCubic : Copula where
  toFun u v := (u : ℝ) * v + (u : ℝ) * (1 - u) * v * (1 - v) * (1 - 2 * u)
  zero_right' _ := by simp
  zero_left' _ := by simp
  one_right' _ := by simp
  one_left' _ := by simp
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    let P : ℝ := 1 - 3 * ((u₁ : ℝ) + u₂) + 2 * ((u₁ : ℝ) ^ 2 + (u₁ : ℝ) * u₂ + (u₂ : ℝ) ^ 2)
    rw [show ((u₂ : ℝ) * v₂ + (u₂ : ℝ) * (1 - u₂) * v₂ * (1 - v₂) * (1 - 2 * u₂)) -
        ((u₂ : ℝ) * v₁ + (u₂ : ℝ) * (1 - u₂) * v₁ * (1 - v₁) * (1 - 2 * u₂)) -
        ((u₁ : ℝ) * v₂ + (u₁ : ℝ) * (1 - u₁) * v₂ * (1 - v₂) * (1 - 2 * u₁)) +
        ((u₁ : ℝ) * v₁ + (u₁ : ℝ) * (1 - u₁) * v₁ * (1 - v₁) * (1 - 2 * u₁)) =
      ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) * (1 + (1 - (v₁ : ℝ) - v₂) * P) from by
      dsimp only [P]; ring]
    have hP_low : -1 / 2 ≤ P := by
      have : 0 ≤ ((u₁ : ℝ) - u₂) ^ 2 + 3 * ((u₁ : ℝ) + u₂ - 1) ^ 2 := by positivity
      dsimp only [P]; linarith
    have hP_high : P ≤ 1 := by
      have := mul_nonneg u₁.property.1 (unitInterval.one_sub_nonneg u₁)
      have := mul_nonneg u₂.property.1 (unitInterval.one_sub_nonneg u₂)
      have := mul_nonneg u₁.property.1 (unitInterval.one_sub_nonneg u₂)
      have := mul_nonneg u₂.property.1 (unitInterval.one_sub_nonneg u₁); dsimp only [P]; linarith
    have habs : |(1 - (v₁ : ℝ) - v₂) * P| ≤ 1 := by
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [v₁.property.2, v₂.property.2], by linarith
          [v₁.property.1, v₂.property.1]⟩)
        (abs_le.mpr ⟨by linarith, hP_high⟩) (abs_nonneg P) zero_le_one
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
      (by linarith [(abs_le.mp habs).1])

/-- Pointwise evaluation of `Copula.asymCubic`. -/
@[simp, grind =] theorem asymCubic_apply (u v : unitInterval) :
    asymCubic u v = (u : ℝ) * v + (u : ℝ) * (1 - u) * v * (1 - v) * (1 - 2 * u) := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- `Copula.asymCubic` has vanishing Spearman's rho (`spearmanRho = 0`). -/
theorem asymCubic_spearmanRho : asymCubic.spearmanRho = 0 := by
  rw [Copula.spearmanRho_eq_integral_sub, integral_prod_unitInterval_sep (fun u : unitInterval ↦
      (u : ℝ) * (1 - u) * (1 - 2 * u)) (fun v : unitInterval ↦ (v : ℝ) * (1 - v))
      (fun p ↦ by rw [asymCubic_apply]; ring),
    integral_unitInterval_poly4 0 1 (-3) 2 0 (fun _ ↦ by ring)]; norm_num

/-- `Copula.asymCubic` has strictly positive Blest's measure `1 / 15` while its transpose has
`0`, proving that Blest's measure is asymmetric and detects dependence missed by Spearman's rho. -/
theorem asymCubic_blestMeasure :
    asymCubic.blestMeasure = 1 / 15 ∧ asymCubic.swap.blestMeasure = 0 :=
  ⟨by rw [Copula.blestMeasure_def, integral_prod_unitInterval_sep (fun u : unitInterval ↦
        (u : ℝ) * (1 - u) ^ 2 * (1 - 2 * u)) (fun v : unitInterval ↦ (v : ℝ) * (1 - v))
        (fun p ↦ by rw [asymCubic_apply]; ring), integral_unitInterval_poly4 0 1 (-4) 5
        (-2) (fun _ ↦ by ring), integral_unitInterval_poly4 0 1 (-1) 0 0 (fun _ ↦ by ring)]
      norm_num,
   by rw [Copula.blestMeasure_def, integral_prod_unitInterval_sep (fun u : unitInterval ↦ (u : ℝ) *
        (1 - u) ^ 2) (fun v : unitInterval ↦ (v : ℝ) * (1 - v) * (1 - 2 * v))
        (fun p ↦ by rw [Copula.swap_apply, asymCubic_apply]; ring),
      integral_unitInterval_poly4 0 1 (-2) 1 0 (fun _ ↦ by ring),
      integral_unitInterval_poly4 0 1 (-3) 2 0 (fun _ ↦ by ring)]; norm_num⟩

end AsymmetricWitness

end Copula

/-- Concrete interior and negative dependence witnesses for `spearmanFootrule`, `blestMeasure`,
and `detteRegDep`: FGM at `θ = 1 / 2` yields strictly positive values `(1 / 10, 1 / 6, 1 / 60)`,
while `Copula.frechetLower` separates signed concordance `(-1 / 2, -1)` from unsigned regression
dependence `1`. -/
theorem copulaFunctionals_witnesses :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    (Copula.fgm (1 / 2) hhalf).spearmanFootrule = 1 / 10 ∧
      (Copula.fgm (1 / 2) hhalf).blestMeasure = 1 / 6 ∧
      (Copula.fgm (1 / 2) hhalf).detteRegDep = 1 / 60 ∧ Copula.frechetLower.spearmanFootrule < 0 ∧
      Copula.frechetLower.blestMeasure < 0 ∧ Copula.frechetLower.detteRegDep = 1 := by
  intro hhalf; simp only [Copula.spearmanFootrule_fgm, Copula.blestMeasure_fgm,
    Copula.detteRegDep_fgm, Copula.spearmanFootrule_frechetLower, Copula.blestMeasure_frechetLower,
    Copula.detteRegDep_frechetLower]; norm_num

end ProbabilityTheory
end
