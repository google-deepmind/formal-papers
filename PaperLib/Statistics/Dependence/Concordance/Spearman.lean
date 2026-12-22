module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Copula Spearman's Rho and Schweizer–Wolff's Sigma

This module develops the copula-level concordance and dependence functionals
`ProbabilityTheory.Copula.spearmanRho` and `ProbabilityTheory.Copula.schweizerWolffSigma`:

1. **Definitions and Set-Integral Bridges**: Planar unit-square integrals on
   `unitInterval × unitInterval` together with their `[0, 1] × [0, 1]` set-integral
   representations.
2. **Symmetries, Monotonicity, and Universal Bounds**: Centered integral representation
   `C.spearmanRho = 12 * ∫ p, (C p.1 p.2 - p.1 * p.2)`, concordance monotonicity, transpose and
   survival invariance, nonnegativity, `|C.spearmanRho| ≤ C.schweizerWolffSigma`, the sharp
   excursion-kernel upper bound `C.schweizerWolffSigma ≤ 1`, and unit-interval range inclusions.
3. **Closed-Form Evaluations**: Exact values of Spearman's rho and Schweizer–Wolff's sigma on the
   independence copula `Copula.indep`, the Fréchet–Hoeffding bounds `Copula.frechetUpper` and
   `Copula.frechetLower`, and the Farlie–Gumbel–Morgenstern family `Copula.fgm`.

## Main declarations

* `ProbabilityTheory.Copula.spearmanRho`, `ProbabilityTheory.Copula.schweizerWolffSigma`:
  copula Spearman's rho and Schweizer–Wolff's sigma.
* `ProbabilityTheory.Copula.spearmanRho_eq_setIntegral`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_eq_setIntegral`,
  `ProbabilityTheory.Copula.spearmanRho_eq_integral_sub`: set-integral and centered-integral
  identities.
* `ProbabilityTheory.Copula.spearmanRho_mono`, `ProbabilityTheory.Copula.spearmanRho_swap`,
  `ProbabilityTheory.Copula.spearmanRho_survival`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_swap`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_survival`: concordance monotonicity and
  transpose/survival invariance.
* `ProbabilityTheory.Copula.abs_spearmanRho_le_schweizerWolffSigma`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_le_one`,
  `ProbabilityTheory.Copula.spearmanRho_mem_Icc`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_mem_Icc`: universal bounds.
* `ProbabilityTheory.Copula.spearmanRho_indep`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_indep`,
  `ProbabilityTheory.Copula.spearmanRho_frechetUpper`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_frechetUpper`,
  `ProbabilityTheory.Copula.spearmanRho_frechetLower`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_frechetLower`,
  `ProbabilityTheory.Copula.spearmanRho_fgm`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_fgm`: exact values on canonical copulas.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Copula Spearman's Rho and Schweizer–Wolff's Sigma -/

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
  have hme := unitInterval.measurableEmbedding_subtypeVal.prodMap
      unitInterval.measurableEmbedding_subtypeVal
  rw [← hmp.map_eq, hme.integral_map]; rfl

private lemma intervalIntegral_sub_pow (a b c : ℝ) (n : ℕ) :
    (∫ x in a..b, (x - c) ^ n) = ((b - c) ^ (n + 1) - (a - c) ^ (n + 1)) / (n + 1) := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t - c) ^ (n + 1)) (((n : ℝ) + 1) * (x - c) ^ n) x := fun x _ ↦ by
    simpa [id_eq, mul_one, Pi.pow_def] using ((hasDerivAt_id x).sub_const c).pow (n + 1)
  have hc_int : Continuous fun x : ℝ ↦ ((n : ℝ) + 1) * (x - c) ^ n :=
    continuous_const.mul ((continuous_id.sub continuous_const).pow n)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_int.intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hint
  have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hnpos]; linarith

private lemma intervalIntegral_sub_linear (a b c : ℝ) :
    (∫ x in a..b, (x - c)) = ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
  have h := intervalIntegral_sub_pow a b c 1; simp only [pow_one] at h; linarith

private lemma integral_unitInterval_coe : (∫ u : unitInterval, (u : ℝ)) = 1 / 2 := by
  have h := intervalIntegral_sub_linear 0 1 0; simp only [sub_zero] at h
  rw [show (∫ u : unitInterval, (u : ℝ)) = ∫ u : unitInterval, id (u : ℝ) from rfl,
    integral_unitInterval_eq_intervalIntegral id]
  simpa only [id_eq] using h.trans (by norm_num)

private lemma integral_unitInterval_sq : (∫ u : unitInterval, (u : ℝ) ^ 2) = 1 / 3 := by
  have h := intervalIntegral_sub_pow 0 1 0 2; simp only [sub_zero] at h
  rw [show (∫ u : unitInterval, (u : ℝ) ^ 2) = ∫ u : unitInterval, (fun t : ℝ ↦ t ^ 2) u from rfl,
    integral_unitInterval_eq_intervalIntegral (fun t : ℝ ↦ t ^ 2), h]
  norm_num

private lemma integral_unitInterval_mul_one_sub :
    (∫ u : unitInterval, (u : ℝ) * (1 - (u : ℝ))) = 1 / 6 := by
  have heq : (fun u : unitInterval ↦ (u : ℝ) * (1 - (u : ℝ))) =
      fun u : unitInterval ↦ (u : ℝ) - (u : ℝ) ^ 2 := funext fun _ ↦ by ring
  rw [heq, integral_sub (integrable_of_continuous_compact continuous_subtypeVal)
    (integrable_of_continuous_compact (f := fun u : unitInterval ↦ (u : ℝ) ^ 2) (by fun_prop)),
    integral_unitInterval_coe, integral_unitInterval_sq]
  norm_num

namespace Copula

/-- **Copula Spearman's rho** `ρ_S(C) = 12 ∫_{[0, 1]²} C(u, v) du dv - 3` on `unitInterval²`. -/
def spearmanRho (C : Copula) : ℝ := 12 * (∫ p : unitInterval × unitInterval, C p.1 p.2) - 3

/-- Definitional unfolding of `ProbabilityTheory.Copula.spearmanRho`. -/
theorem spearmanRho_def (C : Copula) :
    C.spearmanRho = 12 * (∫ p : unitInterval × unitInterval, C p.1 p.2) - 3 := (rfl)

/-- **Schweizer–Wolff's sigma** `σ(C) = 12 ∫_{[0, 1]²} |C(u, v) - u v| du dv` on `unitInterval²`. -/
def schweizerWolffSigma (C : Copula) : ℝ :=
  12 * ∫ p : unitInterval × unitInterval, |C p.1 p.2 - (p.1 : ℝ) * p.2|

/-- Definitional unfolding of `ProbabilityTheory.Copula.schweizerWolffSigma`. -/
theorem schweizerWolffSigma_def (C : Copula) :
    C.schweizerWolffSigma =
      12 * ∫ p : unitInterval × unitInterval, |C p.1 p.2 - (p.1 : ℝ) * p.2| := (rfl)

/-- Set-integral representation of `Copula.spearmanRho` over `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem spearmanRho_eq_setIntegral (C : Copula) :
    C.spearmanRho = 12 * (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, C.cdf z.1 z.2) - 3 := by
  rw [spearmanRho_def, ← integral_prod_unitInterval_eq_setIntegral (fun z ↦ C.cdf z.1 z.2)]
  simp only [cdf_coe]

/-- Set-integral representation of `Copula.schweizerWolffSigma` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem schweizerWolffSigma_eq_setIntegral (C : Copula) :
    C.schweizerWolffSigma =
      12 * ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |C.cdf z.1 z.2 - z.1 * z.2| := by
  rw [schweizerWolffSigma_def,
    ← integral_prod_unitInterval_eq_setIntegral (fun z ↦ |C.cdf z.1 z.2 - z.1 * z.2|)]
  simp only [cdf_coe]

/-! ### 2. Symmetries, Universal Bounds, and Closed-Form Evaluations -/

private lemma integrable_uncurry (C : Copula) :
    Integrable (fun p : unitInterval × unitInterval ↦ C p.1 p.2) volume :=
  integrable_of_continuous_compact C.continuous_uncurry

private lemma continuous_sub_indep (C : Copula) :
    Continuous (fun p : unitInterval × unitInterval ↦ C p.1 p.2 - (p.1 : ℝ) * p.2) :=
  C.continuous_uncurry.sub
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))

private lemma integrable_abs_sub_indep (C : Copula) :
    Integrable (fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - (p.1 : ℝ) * p.2|) volume :=
  integrable_of_continuous_compact C.continuous_sub_indep.abs

private lemma integral_prod_unitInterval_swap (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F p.swap) = ∫ p, F p := by
  have hmp : MeasurePreserving (Prod.swap : unitInterval × unitInterval → _) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]; exact Measure.measurePreserving_swap
  have hme : MeasurableEmbedding (Prod.swap : unitInterval × unitInterval → _) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  exact (hme.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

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

/-- Centered integral representation `C.spearmanRho = 12 * ∫ p, (C p.1 p.2 - p.1 * p.2)`. -/
theorem spearmanRho_eq_integral_sub (C : Copula) :
    C.spearmanRho = 12 * ∫ p : unitInterval × unitInterval, (C p.1 p.2 - (p.1 : ℝ) * p.2) := by
  have hint_prod : Integrable (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * p.2) volume := by
    simpa only [indep_apply] using indep.integrable_uncurry
  have heval : (∫ p : unitInterval × unitInterval, (p.1 : ℝ) * p.2) = 1 / 4 := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    have hm := integral_prod_mul (μ := volume) (ν := volume)
      (fun u : unitInterval ↦ (u : ℝ)) (fun v : unitInterval ↦ (v : ℝ))
    rw [hm, integral_unitInterval_coe]; norm_num
  rw [spearmanRho_def, integral_sub C.integrable_uncurry hint_prod, heval]; ring

/-- Spearman's rho is monotone with respect to the concordance partial order on copulas. -/
theorem spearmanRho_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) :
    C₁.spearmanRho ≤ C₂.spearmanRho := by
  rw [spearmanRho_def, spearmanRho_def]
  linarith [integral_mono C₁.integrable_uncurry C₂.integrable_uncurry fun p ↦ h p.1 p.2]

/-- Transpose invariance of Spearman's rho: `C.swap.spearmanRho = C.spearmanRho`. -/
@[simp] theorem spearmanRho_swap (C : Copula) : C.swap.spearmanRho = C.spearmanRho := by
  rw [spearmanRho_def, spearmanRho_def]; congr 2; simp_rw [swap_apply]
  exact integral_prod_unitInterval_swap (fun p ↦ C p.1 p.2)

/-- Survival invariance of Spearman's rho: `C.survival.spearmanRho = C.spearmanRho`. -/
@[simp] theorem spearmanRho_survival (C : Copula) : C.survival.spearmanRho = C.spearmanRho := by
  rw [spearmanRho_eq_integral_sub, spearmanRho_eq_integral_sub]; congr 1
  have hpt (p : unitInterval × unitInterval) : C.survival p.1 p.2 - (p.1 : ℝ) * p.2 =
      C (unitInterval.symm p.1) (unitInterval.symm p.2) -
        (unitInterval.symm p.1 : ℝ) * (unitInterval.symm p.2 : ℝ) := by
    rw [survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]; ring
  simp_rw [hpt]
  exact integral_prod_unitInterval_symm (fun q ↦ C q.1 q.2 - (q.1 : ℝ) * q.2)

/-- Transpose invariance of Schweizer–Wolff's sigma:
`C.swap.schweizerWolffSigma = C.schweizerWolffSigma`. -/
@[simp] theorem schweizerWolffSigma_swap (C : Copula) :
    C.swap.schweizerWolffSigma = C.schweizerWolffSigma := by
  rw [schweizerWolffSigma_def, schweizerWolffSigma_def]; congr 1
  have hpt (p : unitInterval × unitInterval) :
      |C.swap p.1 p.2 - (p.1 : ℝ) * p.2| = |C p.2 p.1 - (p.2 : ℝ) * p.1| := by
    rw [swap_apply, mul_comm]
  simp_rw [hpt]
  exact integral_prod_unitInterval_swap (fun q ↦ |C q.1 q.2 - (q.1 : ℝ) * q.2|)

/-- Survival invariance of Schweizer–Wolff's sigma:
`C.survival.schweizerWolffSigma = C.schweizerWolffSigma`. -/
@[simp] theorem schweizerWolffSigma_survival (C : Copula) :
    C.survival.schweizerWolffSigma = C.schweizerWolffSigma := by
  rw [schweizerWolffSigma_def, schweizerWolffSigma_def]; congr 1
  have hpt (p : unitInterval × unitInterval) : |C.survival p.1 p.2 - (p.1 : ℝ) * p.2| =
      |C (unitInterval.symm p.1) (unitInterval.symm p.2) -
        (unitInterval.symm p.1 : ℝ) * (unitInterval.symm p.2 : ℝ)| := by
    congr 1; rw [survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]; ring
  simp_rw [hpt]
  exact integral_prod_unitInterval_symm (fun q ↦ |C q.1 q.2 - (q.1 : ℝ) * q.2|)

/-- Schweizer–Wolff's sigma is nonnegative for every bivariate copula. -/
theorem schweizerWolffSigma_nonneg (C : Copula) : 0 ≤ C.schweizerWolffSigma := by
  rw [schweizerWolffSigma_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- `|C.spearmanRho| ≤ C.schweizerWolffSigma` for every bivariate copula `C`. -/
theorem abs_spearmanRho_le_schweizerWolffSigma (C : Copula) :
    |C.spearmanRho| ≤ C.schweizerWolffSigma := by
  rw [spearmanRho_eq_integral_sub, schweizerWolffSigma_def, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  gcongr
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun p : unitInterval × unitInterval ↦ C p.1 p.2 - (p.1 : ℝ) * p.2)

private lemma intervalIntegral_le_tent {g : ℝ → ℝ} {α β w : ℝ}
    (hαβ : α ≤ β) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hg_cont : Continuous g)
    (h_left : ∀ x ∈ Set.Icc α β, g x ≤ (1 - w) * (x - α))
    (h_right : ∀ x ∈ Set.Icc α β, g x ≤ w * (β - x)) :
    (∫ x in α..β, g x) ≤ w * (1 - w) / 2 * (β - α) ^ 2 := by
  let c : ℝ := α + w * (β - α)
  have hαc : α ≤ c := by dsimp [c]; nlinarith
  have hcβ : c ≤ β := by dsimp [c]; nlinarith
  have hl_cont : Continuous fun x : ℝ ↦ (1 - w) * (x - α) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hr_cont : Continuous fun x : ℝ ↦ w * (β - x) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable α c) (hg_cont.intervalIntegrable c β)]
  have h1 : (∫ x in α..c, g x) ≤ (1 - w) * (c - α) ^ 2 / 2 :=
    (intervalIntegral.integral_mono_on hαc (hg_cont.intervalIntegrable α c)
      (hl_cont.intervalIntegrable α c) fun x hx ↦ h_left x ⟨hx.1, hx.2.trans hcβ⟩).trans_eq
      (by rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_linear α c α]; ring)
  have h2 : (∫ x in c..β, g x) ≤ w * (β - c) ^ 2 / 2 := by
    have heq : (fun x : ℝ ↦ w * (β - x)) = fun x ↦ (-w) * (x - β) := funext fun _ ↦ by ring
    exact (intervalIntegral.integral_mono_on hcβ (hg_cont.intervalIntegrable c β)
      (hr_cont.intervalIntegrable c β) fun x hx ↦ h_right x ⟨hαc.trans hx.1, hx.2⟩).trans_eq
      (by rw [heq, intervalIntegral.integral_const_mul, intervalIntegral_sub_linear c β β]; ring)
  exact (add_le_add h1 h2).trans_eq (by dsimp [c]; ring)

private lemma excursion_pos_integral_le {h : ℝ → ℝ} {α β w : ℝ}
    (hαβ : α < β) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hh_cont : Continuous h)
    (hα0 : h α = 0) (hβ0 : h β = 0) (hno0 : ∀ x ∈ Set.Ioo α β, h x ≠ 0)
    (hm_pos : 0 < h ((α + β) / 2))
    (hinc : ∀ ⦃x₁ x₂⦄, x₁ ∈ Set.Icc α β → x₂ ∈ Set.Icc α β → x₁ ≤ x₂ →
      -w * (x₂ - x₁) ≤ h x₂ - h x₁ ∧ h x₂ - h x₁ ≤ (1 - w) * (x₂ - x₁)) :
    (∫ x in α..β, |h x|) ≤ w * (1 - w) / 2 * (β - α) ^ 2 := by
  have hm_mem : (α + β) / 2 ∈ Set.Ioo α β := ⟨by linarith, by linarith⟩
  have hnonneg : ∀ x ∈ Set.Icc α β, 0 ≤ h x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx1; · exact hα0.ge
    rcases eq_or_lt_of_le hx.2 with rfl | hx2; · exact hβ0.ge
    by_contra hneg; push Not at hneg
    have h0_mem : (0 : ℝ) ∈ uIcc (h x) (h ((α + β) / 2)) := by
      rw [uIcc_of_le (hneg.trans hm_pos).le]; exact ⟨hneg.le, hm_pos.le⟩
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_uIcc hh_cont.continuousOn h0_mem
    exact hno0 z ((ordConnected_Ioo.uIcc_subset ⟨hx1, hx2⟩ hm_mem) hz_mem) hz0
  refine intervalIntegral_le_tent hαβ.le hw0 hw1 hh_cont.abs (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hi := (hinc ⟨le_rfl, hαβ.le⟩ hx hx.1).2
    rw [hα0, sub_zero] at hi; rwa [abs_of_nonneg (hnonneg x hx)]
  · have hi := (hinc hx ⟨hαβ.le, le_rfl⟩ hx.2).1
    rw [hβ0, zero_sub] at hi; rw [abs_of_nonneg (hnonneg x hx)]; linarith

private lemma excursion_abs_integral_le {h : ℝ → ℝ} {α β w : ℝ}
    (hαβ : α < β) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hh_cont : Continuous h)
    (hα0 : h α = 0) (hβ0 : h β = 0) (hno0 : ∀ x ∈ Set.Ioo α β, h x ≠ 0)
    (hinc : ∀ ⦃x₁ x₂⦄, x₁ ∈ Set.Icc α β → x₂ ∈ Set.Icc α β → x₁ ≤ x₂ →
      -w * (x₂ - x₁) ≤ h x₂ - h x₁ ∧ h x₂ - h x₁ ≤ (1 - w) * (x₂ - x₁)) :
    (∫ x in α..β, |h x|) ≤ w * (1 - w) / 2 * (β - α) ^ 2 := by
  have hm_ne : h ((α + β) / 2) ≠ 0 := hno0 _ ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
  · have heq_abs : (fun x ↦ |(-h) x|) = fun x ↦ |h x| := funext fun x ↦ abs_neg (h x)
    have hneg := excursion_pos_integral_le (h := -h) (w := 1 - w) hαβ
      (by linarith) (by linarith) hh_cont.neg (neg_eq_zero.mpr hα0) (neg_eq_zero.mpr hβ0)
      (fun x hx ↦ neg_ne_zero.mpr (hno0 x hx)) (neg_pos.mpr hm_neg)
      (fun x₁ x₂ hx₁ hx₂ hle ↦ ⟨by simp only [Pi.neg_apply]; linarith [(hinc hx₁ hx₂ hle).2],
        by simp only [Pi.neg_apply]; linarith [(hinc hx₁ hx₂ hle).1]⟩)
    rw [heq_abs] at hneg
    linarith [show (1 - w) * (1 - (1 - w)) / 2 * (β - α) ^ 2 =
      w * (1 - w) / 2 * (β - α) ^ 2 by ring]
  · exact excursion_pos_integral_le hαβ hw0 hw1 hh_cont hα0 hβ0 hno0 hm_pos hinc

private lemma slice_abs_sub_indep_integral_le (C : Copula) (v : unitInterval) :
    (∫ u : unitInterval, |C u v - (u : ℝ) * v|) ≤ (v : ℝ) * (1 - v) / 2 := by
  let h : ℝ → ℝ := fun x ↦ C.cdf x v - (Set.projIcc 0 1 zero_le_one x : ℝ) * v
  have hh_coe (u : unitInterval) : h u = C u v - (u : ℝ) * v := by simp [h]
  have hh0 : h 0 = 0 := by simpa [Icc.coe_zero, zero_left] using hh_coe 0
  have hh1 : h 1 = 0 := by simpa [Icc.coe_one, one_left] using hh_coe 1
  have hh_cont : Continuous h :=
    (C.continuous_uncurry_cdf.comp (continuous_id.prodMk continuous_const)).sub
      ((continuous_subtypeVal.comp continuous_projIcc).mul continuous_const)
  have hh_inc {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
      (hle : x₁ ≤ x₂) :
      -(v : ℝ) * (x₂ - x₁) ≤ h x₂ - h x₁ ∧ h x₂ - h x₁ ≤ (1 - (v : ℝ)) * (x₂ - x₁) := by
    have hu : (⟨x₁, hx₁⟩ : unitInterval) ≤ ⟨x₂, hx₂⟩ := hle
    rw [hh_coe ⟨x₁, hx₁⟩, hh_coe ⟨x₂, hx₂⟩]
    exact ⟨by linarith [C.mono_left hu v], by nlinarith [C.sub_le_left hu v]⟩
  let Zl : unitInterval → Set ℝ := fun u ↦ Set.Icc 0 (u : ℝ) ∩ h ⁻¹' {0}
  let Zr : unitInterval → Set ℝ := fun u ↦ Set.Icc (u : ℝ) 1 ∩ h ⁻¹' {0}
  let a : unitInterval → ℝ := fun u ↦ sSup (Zl u)
  let b : unitInterval → ℝ := fun u ↦ sInf (Zr u)
  have hZl_ne (u : unitInterval) : (Zl u).Nonempty := ⟨0, ⟨le_rfl, u.property.1⟩, hh0⟩
  have hZr_ne (u : unitInterval) : (Zr u).Nonempty := ⟨1, ⟨u.property.2, le_rfl⟩, hh1⟩
  have hZl_bdd (u : unitInterval) : BddAbove (Zl u) :=
    isCompact_Icc.bddAbove.mono Set.inter_subset_left
  have hZr_bdd (u : unitInterval) : BddBelow (Zr u) :=
    isCompact_Icc.bddBelow.mono Set.inter_subset_left
  have ha_mem (u : unitInterval) : a u ∈ Zl u :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hh_cont)).sSup_mem (hZl_ne u)
  have hb_mem (u : unitInterval) : b u ∈ Zr u :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hh_cont)).sInf_mem (hZr_ne u)
  have ha_zero (u : unitInterval) : h (a u) = 0 := (ha_mem u).2
  have hb_zero (u : unitInterval) : h (b u) = 0 := (hb_mem u).2
  have hno_zero (u : unitInterval) {x : ℝ} (hx : x ∈ Set.Ioo (a u) (b u)) : h x ≠ 0 := fun hxz ↦ by
    rcases le_total x (u : ℝ) with hxu | hux
    · exact hx.1.not_ge (le_csSup (hZl_bdd u) ⟨⟨(ha_mem u).1.1.trans hx.1.le, hxu⟩, hxz⟩)
    · exact hx.2.not_ge (csInf_le (hZr_bdd u) ⟨⟨hux, hx.2.le.trans (hb_mem u).1.2⟩, hxz⟩)
  have ha_mono : Monotone a := fun u₁ u₂ hu ↦
    csSup_le_csSup (hZl_bdd u₂) (hZl_ne u₁) fun t ht ↦ ⟨⟨ht.1.1, ht.1.2.trans hu⟩, ht.2⟩
  have hb_mono : Monotone b := fun u₁ u₂ hu ↦
    csInf_le_csInf (hZr_bdd u₁) (hZr_ne u₂)
      fun t ht ↦ ⟨⟨(Subtype.coe_le_coe.mpr hu).trans ht.1.1, ht.1.2⟩, ht.2⟩
  have hab_eq {u t : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo (a u) (b u)) :
      a t = a u ∧ b t = b u :=
    ⟨le_antisymm (by by_contra hlt; exact hno_zero u ⟨lt_of_not_ge hlt,
        (ha_mem t).1.2.trans_lt ht.2⟩ (ha_zero t))
      (le_csSup (hZl_bdd t) ⟨⟨(ha_mem u).1.1, ht.1.le⟩, ha_zero u⟩),
      le_antisymm (csInf_le (hZr_bdd t) ⟨⟨ht.2.le, (hb_mem u).1.2⟩, hb_zero u⟩)
      (by by_contra hlt; exact hno_zero u ⟨ht.1.trans_le (hb_mem t).1.1,
        lt_of_not_ge hlt⟩ (hb_zero t))⟩
  have hmem_symm (u t : unitInterval) :
      (t : ℝ) ∈ Set.Ioo (a u) (b u) ↔ (u : ℝ) ∈ Set.Ioo (a t) (b t) := by
    suffices ∀ x y : unitInterval,
        (y : ℝ) ∈ Set.Ioo (a x) (b x) → (x : ℝ) ∈ Set.Ioo (a y) (b y) from ⟨this u t, this t u⟩
    intro x y hy
    have hx_ne : h x ≠ 0 := fun hxz ↦ by
      linarith [hy.1, hy.2, le_csSup (hZl_bdd x) ⟨⟨x.property.1, le_rfl⟩, hxz⟩,
        csInf_le (hZr_bdd x) ⟨⟨le_rfl, x.property.2⟩, hxz⟩]
    exact ⟨(hab_eq hy).1 ▸ ((ha_mem x).1.2.lt_of_ne fun e ↦ hx_ne (e ▸ ha_zero x)),
      (hab_eq hy).2 ▸ ((hb_mem x).1.1.lt_of_ne fun e ↦ hx_ne (e.symm ▸ hb_zero x))⟩
  let S : Set (unitInterval × unitInterval) := {p | a p.1 < p.2 ∧ (p.2 : ℝ) < b p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt (ha_mono.measurable.comp measurable_fst)
      (measurable_subtypeVal.comp measurable_snd)).inter
      (measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
        (hb_mono.measurable.comp measurable_fst))
  let K : unitInterval × unitInterval → ℝ := S.indicator fun p ↦ |h p.1| / (b p.1 - a p.1)
  have hK_meas : Measurable K :=
    (((hh_cont.abs.comp (continuous_subtypeVal.comp continuous_fst)).measurable).div
      ((hb_mono.measurable.comp measurable_fst).sub
        (ha_mono.measurable.comp measurable_fst))).indicator hS_meas
  have hK_int : Integrable K (volume.prod volume) := by
    rw [← Measure.volume_eq_prod unitInterval unitInterval]
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · have hpos : 0 < b p.1 - a p.1 := by linarith [hp.1, hp.2]
      simp only [K, indicator_of_mem hp, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le), div_le_one hpos]
      have hinc := hh_inc ⟨(ha_mem p.1).1.1, (ha_mem p.1).1.2.trans p.1.property.2⟩ p.1.property
          (ha_mem p.1).1.2
      rw [ha_zero p.1, sub_zero] at hinc
      exact abs_le.mpr ⟨by nlinarith [hinc.1, v.property.1, v.property.2, (hb_mem p.1).1.1],
        by nlinarith [hinc.2, v.property.1, v.property.2, (hb_mem p.1).1.1]⟩
    · simp [K, hp]
  have hslice_left (u : unitInterval) : (∫ t : unitInterval, K (u, t)) = |h u| := by
    by_cases hhu : h u = 0
    · have hz : (fun t : unitInterval ↦ K (u, t)) = 0 := by
        ext t; by_cases ht : (u, t) ∈ S <;> simp [K, ht, hhu]
      rw [hz, Pi.zero_def, integral_zero, hhu, abs_zero]
    · have hau_lt : a u < u := (ha_mem u).1.2.lt_of_ne fun e ↦ hhu (e ▸ ha_zero u)
      have hub_lt : (u : ℝ) < b u := (hb_mem u).1.1.lt_of_ne fun e ↦ hhu (e.symm ▸ hb_zero u)
      let α' : unitInterval := ⟨a u, (ha_mem u).1.1, (ha_mem u).1.2.trans u.property.2⟩
      let β' : unitInterval := ⟨b u, u.property.1.trans (hb_mem u).1.1, (hb_mem u).1.2⟩
      let c_val : ℝ := |h u| / (b u - a u)
      have hfun : (fun t : unitInterval ↦ K (u, t)) = (Set.Ioo α' β').indicator fun _ ↦ c_val := by
        ext t; have hiff : (u, t) ∈ S ↔ t ∈ Set.Ioo α' β' := Iff.rfl
        by_cases ht : t ∈ Set.Ioo α' β'
        · exact (indicator_of_mem (hiff.mpr ht) _).trans
            (indicator_of_mem ht fun _ ↦ c_val).symm
        · exact (indicator_of_notMem (mt hiff.mp ht) _).trans (indicator_of_notMem ht _).symm
      have hpos : 0 < b u - a u := by linarith
      rw [hfun, integral_indicator_const _ measurableSet_Ioo, measureReal_def,
        unitInterval.volume_Ioo, ENNReal.toReal_ofReal hpos.le, smul_eq_mul,
        mul_div_cancel₀ _ hpos.ne']
  have hv_nonneg : 0 ≤ (v : ℝ) * (1 - v) / 2 :=
    div_nonneg (mul_nonneg v.property.1 (unitInterval.one_sub_nonneg v)) (by norm_num)
  have hslice_right (t : unitInterval) :
      (∫ u : unitInterval, K (u, t)) ≤ (v : ℝ) * (1 - v) / 2 := by
    have hK_symm (u : unitInterval) :
        K (u, t) = ((Set.Ioo (a t) (b t)).indicator (fun x ↦ |h x|) (u : ℝ)) / (b t - a t) := by
      by_cases ht_mem : (t : ℝ) ∈ Set.Ioo (a u) (b u)
      · have hu_mem : (u : ℝ) ∈ Set.Ioo (a t) (b t) := (hmem_symm u t).mp ht_mem
        have hS_ut : (u, t) ∈ S := ht_mem
        rw [show K (u, t) = |h u| / (b u - a u) from indicator_of_mem hS_ut _,
          indicator_of_mem hu_mem, (hab_eq ht_mem).1, (hab_eq ht_mem).2]
      · have hu_nmem : (u : ℝ) ∉ Set.Ioo (a t) (b t) := mt (hmem_symm u t).mpr ht_mem
        have hS_ut : (u, t) ∉ S := ht_mem
        rw [show K (u, t) = 0 from indicator_of_notMem hS_ut _,
          indicator_of_notMem hu_nmem, zero_div]
    simp_rw [hK_symm]
    rcases eq_or_lt_of_le ((ha_mem t).1.2.trans (hb_mem t).1.1) with hab | hab
    · simp only [hab, Set.Ioo_self, indicator_empty, sub_self, div_zero, integral_zero]
      exact hv_nonneg
    · have hsub_Icc : Set.Ioo (a t) (b t) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun x hx ↦ ⟨(ha_mem t).1.1.trans hx.1.le, hx.2.le.trans (hb_mem t).1.2⟩
      rw [integral_div,
        integral_unitInterval_eq_setIntegral (Set.indicator (Set.Ioo (a t) (b t)) fun x ↦ |h x|),
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_Icc,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        div_le_iff₀ (by linarith : 0 < b t - a t)]
      have hex := excursion_abs_integral_le hab v.property.1 v.property.2 hh_cont (ha_zero t)
          (hb_zero t)
        (fun x hx ↦ hno_zero t hx) fun x₁ x₂ hx₁ hx₂ hle ↦
          hh_inc ⟨(ha_mem t).1.1.trans hx₁.1, hx₁.2.trans (hb_mem t).1.2⟩
            ⟨(ha_mem t).1.1.trans hx₂.1, hx₂.2.trans (hb_mem t).1.2⟩ hle
      have hlen_le : b t - a t ≤ 1 := by linarith [(ha_mem t).1.1, (hb_mem t).1.2]
      have hbpos : 0 ≤ b t - a t := by linarith
      calc (∫ x in a t..b t, |h x|) ≤ ((v : ℝ) * (1 - v) / 2 * (b t - a t)) * (b t - a t) := by
            linarith [hex, show (v : ℝ) * (1 - v) / 2 * (b t - a t) ^ 2 =
              ((v : ℝ) * (1 - v) / 2 * (b t - a t)) * (b t - a t) by ring]
        _ ≤ ((v : ℝ) * (1 - v) / 2 * 1) * (b t - a t) := by gcongr
        _ = (v : ℝ) * (1 - v) / 2 * (b t - a t) := by ring
  calc (∫ u : unitInterval, |C u v - (u : ℝ) * v|)
      = ∫ u : unitInterval, ∫ t : unitInterval, K (u, t) := by simp_rw [← hh_coe, ← hslice_left]
    _ = ∫ t : unitInterval, ∫ u : unitInterval, K (u, t) :=
        (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
    _ ≤ ∫ _ : unitInterval, (v : ℝ) * (1 - v) / 2 :=
        integral_mono hK_int.integral_prod_right (integrable_const _) hslice_right
    _ = (v : ℝ) * (1 - v) / 2 := by simp

/-- **Universal upper bound for Schweizer–Wolff's sigma**: `C.schweizerWolffSigma ≤ 1`. -/
theorem schweizerWolffSigma_le_one (C : Copula) : C.schweizerWolffSigma ≤ 1 := by
  have hint : Integrable (fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - (p.1 : ℝ) * p.2|)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod unitInterval unitInterval]; exact C.integrable_abs_sub_indep
  rw [schweizerWolffSigma_def, Measure.volume_eq_prod unitInterval unitInterval,
    integral_prod_symm _ hint]
  have hbound := integral_mono hint.integral_prod_right
    (integrable_of_continuous_compact (f := fun v : unitInterval ↦ (v : ℝ) * (1 - v) / 2)
      (by fun_prop)) (slice_abs_sub_indep_integral_le C)
  rw [integral_div, integral_unitInterval_mul_one_sub] at hbound
  linarith

/-- Spearman's rho of any bivariate copula lies in `Set.Icc (-1) 1`. -/
theorem spearmanRho_mem_Icc (C : Copula) : C.spearmanRho ∈ Set.Icc (-1) 1 :=
  abs_le.mp ((C.abs_spearmanRho_le_schweizerWolffSigma).trans C.schweizerWolffSigma_le_one)

/-- Schweizer–Wolff's sigma of any bivariate copula lies in `Set.Icc 0 1`. -/
theorem schweizerWolffSigma_mem_Icc (C : Copula) : C.schweizerWolffSigma ∈ Set.Icc 0 1 :=
  ⟨C.schweizerWolffSigma_nonneg, C.schweizerWolffSigma_le_one⟩

/-- Spearman's rho of the independence copula `Copula.indep` is `0`. -/
@[simp] theorem spearmanRho_indep : indep.spearmanRho = 0 := by simp [spearmanRho_eq_integral_sub]

/-- Schweizer–Wolff's sigma of the independence copula `Copula.indep` is `0`. -/
@[simp] theorem schweizerWolffSigma_indep : indep.schweizerWolffSigma = 0 := by
  simp [schweizerWolffSigma_def]

/-- Spearman's rho of the upper Fréchet–Hoeffding copula `Copula.frechetUpper` is `1`. -/
@[simp] theorem spearmanRho_frechetUpper : frechetUpper.spearmanRho = 1 := by
  have hint_prod : Integrable (fun p : unitInterval × unitInterval ↦ frechetUpper p.1 p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod unitInterval unitInterval]; exact frechetUpper.integrable_uncurry
  have hint : (∫ p : unitInterval × unitInterval, frechetUpper p.1 p.2) = 1 / 3 := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, integral_prod _ hint_prod]
    have hslice (u : unitInterval) :
        (∫ v : unitInterval, frechetUpper u v) = (u : ℝ) - (u : ℝ) ^ 2 / 2 := by
      have hm_cont : Continuous fun y : ℝ ↦ min (u : ℝ) y := continuous_const.min continuous_id
      simp only [frechetUpper_apply]
      rw [integral_unitInterval_eq_intervalIntegral (fun y ↦ min (u : ℝ) y),
        ← intervalIntegral.integral_add_adjacent_intervals (hm_cont.intervalIntegrable 0 (u : ℝ))
          (hm_cont.intervalIntegrable (u : ℝ) 1)]
      have h1 : (∫ y in (0 : ℝ)..(u : ℝ), min (u : ℝ) y) = (u : ℝ) ^ 2 / 2 := by
        have hc : EqOn (fun y : ℝ ↦ min (u : ℝ) y) (fun y ↦ y - 0) (uIcc 0 (u : ℝ)) := by
          rw [uIcc_of_le u.property.1]; exact fun y hy ↦ by simp [min_eq_right hy.2]
        rw [intervalIntegral.integral_congr hc, intervalIntegral_sub_linear 0 (u : ℝ) 0]; ring
      have h2 : (∫ y in (u : ℝ)..1, min (u : ℝ) y) = (u : ℝ) * (1 - (u : ℝ)) := by
        have hc : EqOn (fun y : ℝ ↦ min (u : ℝ) y) (fun _ ↦ (u : ℝ)) (uIcc (u : ℝ) 1) := by
          rw [uIcc_of_le u.property.2]; exact fun y hy ↦ min_eq_left hy.1
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1, h2]; ring
    simp_rw [hslice]
    rw [integral_sub (integrable_of_continuous_compact continuous_subtypeVal)
      (integrable_of_continuous_compact (f := fun u : unitInterval ↦ (u : ℝ) ^ 2 / 2)
        (by fun_prop)),
      integral_div, integral_unitInterval_coe, integral_unitInterval_sq]
    norm_num
  rw [spearmanRho_def, hint]; norm_num

/-- Schweizer–Wolff's sigma of the upper Fréchet–Hoeffding copula `Copula.frechetUpper` is `1`. -/
@[simp] theorem schweizerWolffSigma_frechetUpper : frechetUpper.schweizerWolffSigma = 1 := by
  have habs : (fun p : unitInterval × unitInterval ↦ |frechetUpper p.1 p.2 - (p.1 : ℝ) * p.2|) =
      fun p ↦ frechetUpper p.1 p.2 - (p.1 : ℝ) * p.2 :=
    funext fun p ↦ abs_of_nonneg
      (by simpa [indep_apply] using sub_nonneg.mpr (le_top (a := indep) p.1 p.2))
  rw [schweizerWolffSigma_def, habs, ← spearmanRho_eq_integral_sub, spearmanRho_frechetUpper]

/-- Spearman's rho of the lower Fréchet–Hoeffding copula `Copula.frechetLower` is `-1`. -/
@[simp] theorem spearmanRho_frechetLower : frechetLower.spearmanRho = -1 := by
  have hmp : MeasurePreserving (Prod.map unitInterval.symm (id : unitInterval → unitInterval))
      volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod (MeasurePreserving.id volume)
  have hme : MeasurableEmbedding (Prod.map unitInterval.symm (id : unitInterval → unitInterval)) :=
    unitInterval.symmMeasurableEquiv.measurableEmbedding.prodMap
      (MeasurableEmbedding.id (α := unitInterval))
  have hpt (p : unitInterval × unitInterval) :
      frechetLower (unitInterval.symm p.1) p.2 = (p.2 : ℝ) - frechetUpper p.1 p.2 := by
    simp only [frechetLower_apply, frechetUpper_apply, unitInterval.coe_symm_eq]
    rcases le_total (p.1 : ℝ) p.2 with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  let νI : Measure unitInterval := volume
  have hint_snd : (∫ p : unitInterval × unitInterval, (p.2 : ℝ)) = 1 / 2 := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    simpa [νI, integral_unitInterval_coe] using
      integral_fun_snd (μ := νI) (ν := νI) (fun v : unitInterval ↦ (v : ℝ))
  have hint_upper : (∫ p : unitInterval × unitInterval, frechetUpper p.1 p.2) = 1 / 3 := by
    have := spearmanRho_frechetUpper; rw [spearmanRho_def] at this; linarith
  have hint_lower : (∫ p : unitInterval × unitInterval, frechetLower p.1 p.2) = 1 / 6 := by
    rw [← hmp.map_eq, hme.integral_map]
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    simp_rw [hpt]
    rw [integral_sub
      (integrable_of_continuous_compact (f := fun p : unitInterval × unitInterval ↦ (p.2 : ℝ))
        (by fun_prop))
      frechetUpper.integrable_uncurry, hint_snd, hint_upper]
    norm_num
  rw [spearmanRho_def, hint_lower]; norm_num

/-- Schweizer–Wolff's sigma of the lower Fréchet–Hoeffding copula `Copula.frechetLower` is `1`. -/
@[simp] theorem schweizerWolffSigma_frechetLower : frechetLower.schweizerWolffSigma = 1 := by
  have habs : (fun p : unitInterval × unitInterval ↦ |frechetLower p.1 p.2 - (p.1 : ℝ) * p.2|) =
      fun p ↦ -(frechetLower p.1 p.2 - (p.1 : ℝ) * p.2) :=
    funext fun p ↦ abs_of_nonpos
      (by simpa [indep_apply] using sub_nonpos.mpr (bot_le (a := indep) p.1 p.2))
  have hr := spearmanRho_eq_integral_sub frechetLower
  rw [spearmanRho_frechetLower] at hr
  rw [schweizerWolffSigma_def, habs, integral_neg]; linarith

private lemma integral_fgm_kernel :
    (∫ p : unitInterval × unitInterval, ((p.1 : ℝ) * (1 - p.1)) * ((p.2 : ℝ) * (1 - p.2))) =
      1 / 36 := by
  have hmul := integral_prod_mul (μ := volume) (ν := volume)
    (fun u : unitInterval ↦ (u : ℝ) * (1 - u)) (fun v : unitInterval ↦ (v : ℝ) * (1 - v))
  rw [Measure.volume_eq_prod unitInterval unitInterval, hmul, integral_unitInterval_mul_one_sub]
  norm_num

/-- Spearman's rho of the Farlie–Gumbel–Morgenstern copula `Copula.fgm θ hθ` equals `θ / 3` for
`θ ∈ Set.Icc (-1) 1`. -/
@[simp] theorem spearmanRho_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).spearmanRho = θ / 3 := by
  have hpt (p : unitInterval × unitInterval) : fgm θ hθ p.1 p.2 - (p.1 : ℝ) * p.2 =
      θ * (((p.1 : ℝ) * (1 - p.1)) * ((p.2 : ℝ) * (1 - p.2))) := by rw [fgm_apply]; ring
  rw [spearmanRho_eq_integral_sub]; simp_rw [hpt]
  rw [integral_const_mul, integral_fgm_kernel]; ring

/-- Schweizer–Wolff's sigma of the Farlie–Gumbel–Morgenstern copula `Copula.fgm θ hθ` equals
`|θ| / 3` for `θ ∈ Set.Icc (-1) 1`. -/
@[simp] theorem schweizerWolffSigma_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).schweizerWolffSigma = |θ| / 3 := by
  have hpt (p : unitInterval × unitInterval) : |fgm θ hθ p.1 p.2 - (p.1 : ℝ) * p.2| =
      |θ| * (((p.1 : ℝ) * (1 - p.1)) * ((p.2 : ℝ) * (1 - p.2))) := by
    rw [show fgm θ hθ p.1 p.2 - (p.1 : ℝ) * p.2 =
      θ * (((p.1 : ℝ) * (1 - p.1)) * ((p.2 : ℝ) * (1 - p.2))) by rw [fgm_apply]; ring,
      abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg p.1.property.1
          (unitInterval.one_sub_nonneg p.1))
        (mul_nonneg p.2.property.1 (unitInterval.one_sub_nonneg p.2)))]
  rw [schweizerWolffSigma_def]; simp_rw [hpt]
  rw [integral_const_mul, integral_fgm_kernel]; ring

end Copula

end ProbabilityTheory

end

end
