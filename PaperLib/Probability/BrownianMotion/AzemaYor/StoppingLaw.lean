module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import TauCeti.Probability.Distributions.Pareto.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Pareto.Scaling
import TauCeti.Probability.Process.HittingTime

/-!
# Azéma–Yor Stopping Time and Exact Pareto Terminal Law

This module develops the Brownian Azéma–Yor stopping time and derives its exact Pareto terminal
and running-maximum distributions via a harmonic-martingale argument:
1. Sample-path regularity of `processRunningMax`, the stopping time `azemaYorStoppingTime W x₀ α`,
   domination by `levelPassageTime (-W)`, almost-sure finiteness, and `M_{τ_α} = α (x₀ + W_{τ_α})`.
2. The harmonic function `azemaYorHarmonic`, exact crossing probability
   `probReal_levelPassageTime_le_azemaYorStoppingTime`, and Pareto terminal laws
   `hasLaw_azemaYorTerminal` and `hasLaw_processRunningMax_azemaYorStoppingTime`.

## Main declarations

* `ProbabilityTheory.monotone_processRunningMax`, `ProbabilityTheory.continuous_processRunningMax`,
  `ProbabilityTheory.adapted_processRunningMax`, `ProbabilityTheory.azemaYorStoppingTime`,
  `ProbabilityTheory.azemaYorStoppingTime_def`, `ProbabilityTheory.azemaYorStoppingTime_one`,
  `ProbabilityTheory.isStoppingTime_azemaYorStoppingTime`,
  `ProbabilityTheory.measurable_azemaYorStoppingTime`,
  `ProbabilityTheory.azemaYorStoppingTime_le_levelPassageTime_neg`,
  `ProbabilityTheory.processRunningMax_le_mul_of_le_azemaYorStoppingTime`,
  `ProbabilityTheory.processRunningMax_azemaYorStoppingTime_eq`,
  `ProbabilityTheory.div_le_add_of_le_azemaYorStoppingTime`,
  `ProbabilityTheory.div_le_azemaYorTerminal`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.neg`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.prob_azemaYorStoppingTime_lt_top`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.ae_azemaYorStoppingTime_lt_top`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.probReal_levelPassageTime_le_azemaYorStoppingTime`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_azemaYorTerminal`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_processRunningMax_azemaYorStoppingTime`.
* `ProbabilityTheory.azemaYorHarmonic`, `ProbabilityTheory.azemaYorHarmonic_def`,
  `ProbabilityTheory.azemaYorHarmonic_self`, `ProbabilityTheory.azemaYorHarmonic_mul_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

private lemma coe_untopA_eq {x : WithTop ℝ≥0} (hx : x ≠ ⊤) : (x.untopA : WithTop ℝ≥0) = x := by
  cases x with | top => exact False.elim (hx rfl) | coe _ => rfl

private lemma untopD_eq_untopA {x : WithTop ℝ≥0} (hx : x < ⊤) : x.untopD 0 = x.untopA := by
  cases x with | top => exact False.elim (hx.ne rfl) | coe _ => rfl

private lemma coe_untopD_eq {x : WithTop ℝ≥0} (hx : x < ⊤) :
    ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  rw [untopD_eq_untopA hx, coe_untopA_eq hx.ne]

private lemma untopA_eq_coe {x : WithTop ℝ≥0} {u : ℝ≥0} (hx : x = u) : x.untopA = u := by
  subst hx; rfl

private lemma rpow_sub_one_mul {x q : ℝ} (hx : 0 < x) : x ^ (q - 1) * x = x ^ q := by
  simpa [Real.rpow_one] using (Real.rpow_add hx (q - 1) 1).symm

private lemma rpow_le_rpow_add_of_mem_Icc {a b y q : ℝ} (ha : 0 < a) (hy : y ∈ Icc a b) :
    y ^ q ≤ a ^ q + b ^ q := by
  have hb : 0 ≤ b := ha.le.trans (hy.1.trans hy.2)
  rcases le_or_gt 0 q with hq | hq
  · exact (rpow_le_rpow (ha.le.trans hy.1) hy.2 hq).trans
      (le_add_of_nonneg_left (rpow_nonneg ha.le _))
  · exact (rpow_le_rpow_of_nonpos ha hy.1 hq.le).trans
      (le_add_of_nonneg_right (rpow_nonneg hb _))

private lemma le_of_le_levelPassageTime {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a : ℝ} {ω : Ω}
    (hc : Continuous (X · ω)) (h0 : X 0 ω ≤ a) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ levelPassageTime X a ω) : X t ω ≤ a :=
  hc.le_of_le_hittingAfter_Ici bot_le h0 ht

namespace ProbabilityTheory

/-! ### 1. Running-Maximum Regularity and Azéma–Yor Stopping Time -/

section StoppingAPI

variable {Ω : Type*}

/-- Monotonicity of `t ↦ processRunningMax X t ω` along continuous paths. -/
theorem monotone_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (X · ω)) :
    Monotone (fun t ↦ processRunningMax X t ω) := fun s _ hst ↦
  (processRunningMax_le_iff hcont s _).mpr fun v hv ↦
    le_processRunningMax_of_mem_Icc hcont (t := v) ⟨hv.1, hv.2.trans hst⟩

/-- Sample-path continuity of `t ↦ processRunningMax X t ω` whenever `X · ω` is continuous. -/
theorem continuous_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (X · ω)) :
    Continuous (fun t ↦ processRunningMax X t ω) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht ↦ Real.dist_eq _ _ ▸ abs_lt.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, hu_eq⟩ := exists_mem_Icc_eq_processRunningMax hcont t₀
    rcases le_or_gt u t with hut | htu
    · linarith [hu_eq ▸ le_processRunningMax_of_mem_Icc hcont ⟨hu.1, hut⟩]
    · have hut₀ : dist u t₀ < δ := lt_of_le_of_lt (by
        rw [NNReal.dist_eq, NNReal.dist_eq, abs_sub_comm (u : ℝ) t₀, abs_sub_comm (t : ℝ) t₀,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.2)),
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (htu.le.trans hu.2)))]
        linarith [NNReal.coe_le_coe.mpr htu.le]) ht
      have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ hut₀)
      have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ ht)
      linarith [hu_eq, h1.2, h2.1, le_processRunningMax_of_mem_Icc hcont (t := t) ⟨bot_le, le_rfl⟩]
  · obtain ⟨u, hu, hu_eq⟩ := exists_mem_Icc_eq_processRunningMax hcont t
    rcases le_or_gt u t₀ with hut₀ | ht₀u
    · linarith [hu_eq ▸ le_processRunningMax_of_mem_Icc hcont ⟨hu.1, hut₀⟩]
    · have hut₀ : dist u t₀ < δ := lt_of_le_of_lt (by
        rw [NNReal.dist_eq, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀u.le)),
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht₀u.le.trans hu.2)))]
        linarith [NNReal.coe_le_coe.mpr hu.2]) ht
      have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ hut₀)
      linarith [hu_eq, h1.2, le_processRunningMax_of_mem_Icc hcont (t := t₀) ⟨bot_le, le_rfl⟩]

/-- `processRunningMax X` is adapted to `ℱ` whenever `X` is `ℱ`-adapted and continuous. -/
theorem adapted_processRunningMax {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω)) :
    Adapted ℱ (processRunningMax X) := fun t ↦ by
  let X' : ℝ≥0 → Ω → ℝ := fun u ω ↦ X (min u t) ω
  have heq : processRunningMax X t = @processRunningMax Ω X' t := by
    ext ω; simp_rw [processRunningMax_def]; congr 1; ext x
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by dsimp [X']; rwa [min_eq_left hu.2]⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by dsimp [X'] at h; rwa [min_eq_left hu.2] at h⟩⟩
  rw [heq]
  exact @measurable_processRunningMax Ω (ℱ t) X'
    (fun u ↦ (hX (min u t)).mono (ℱ.mono (min_le_right u t)) le_rfl)
    (fun ω ↦ (hcont ω).comp (continuous_id.min continuous_const)) t

/-- **Azéma–Yor stopping time** for `W`, initial level `x₀`, and ratio `α`. -/
noncomputable def azemaYorStoppingTime (W : ℝ≥0 → Ω → ℝ) (x₀ α : ℝ) : Ω → WithTop ℝ≥0 :=
  levelPassageTime
    (fun t ω ↦ processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω / α - (x₀ + W t ω)) 0

/-- Definitional unfolding of `azemaYorStoppingTime`. -/
theorem azemaYorStoppingTime_def (W : ℝ≥0 → Ω → ℝ) (x₀ α : ℝ) :
    azemaYorStoppingTime W x₀ α =
      levelPassageTime
        (fun t ω ↦ processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω / α - (x₀ + W t ω)) 0 := rfl

/-- At ratio `α = 1`, `azemaYorStoppingTime W x₀ 1` stops immediately at `0`. -/
@[simp, grind =]
theorem azemaYorStoppingTime_one (W : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) (ω : Ω) :
    azemaYorStoppingTime W x₀ 1 ω = 0 := by
  rw [azemaYorStoppingTime_def, levelPassageTime_def]
  exact Function.hittingAfter_eq_start (by simp [processRunningMax_zero])

private lemma continuous_azemaYorGap {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (W · ω))
    (x₀ α : ℝ) :
    Continuous (fun t ↦ processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω / α - (x₀ + W t ω)) :=
  ((continuous_processRunningMax (X := fun u ω' ↦ x₀ + W u ω')
    (continuous_const.add hcont)).div_const α).sub (continuous_const.add hcont)

/-- `azemaYorStoppingTime W x₀ α` is a stopping time on any raw filtration `ℱ`. -/
theorem isStoppingTime_azemaYorStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) (x₀ α : ℝ) :
    IsStoppingTime ℱ (azemaYorStoppingTime W x₀ α) :=
  isStoppingTime_levelPassageTime (fun t ↦
    (((adapted_processRunningMax (fun s ↦ (hW s).const_add x₀)
      fun ω ↦ continuous_const.add (hcont ω)) t).div_const α).sub ((hW t).const_add x₀))
    (fun ω ↦ continuous_azemaYorGap (hcont ω) x₀ α) 0

/-- `azemaYorStoppingTime W x₀ α` is Borel measurable when `W t` is measurable and paths are
continuous. -/
@[fun_prop]
theorem measurable_azemaYorStoppingTime {mΩ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (x₀ α : ℝ) :
    Measurable (azemaYorStoppingTime W x₀ α) :=
  measurable_levelPassageTime
    (fun t ↦ ((measurable_processRunningMax (fun s ↦ (hW s).const_add x₀)
      (fun ω ↦ continuous_const.add (hcont ω)) t).div_const α).sub ((hW t).const_add x₀))
    (fun ω ↦ continuous_azemaYorGap (hcont ω) x₀ α) 0

/-- Pathwise comparison `τ_α(ω) ≤ τ^{-W}_{x₀ (1 - 1 / α)}(ω)` for `0 < x₀`, `1 < α`,
`W 0 ω = 0`. -/
theorem azemaYorStoppingTime_le_levelPassageTime_neg {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) :
    azemaYorStoppingTime W x₀ α ω ≤ levelPassageTime (-W) (x₀ * (1 - 1 / α)) ω := by
  cases hτ : levelPassageTime (-W) (x₀ * (1 - 1 / α)) ω with
  | top => exact le_top
  | coe u =>
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hspec := (levelPassageTime_spec_of_lt_top hcont.neg
      (by simp only [Pi.neg_apply, h0, neg_zero]
          exact mul_nonneg hx₀.le (sub_nonneg.mpr ((div_le_one hα0).mpr hα.le)))
      (hτ ▸ WithTop.coe_lt_top u)).1
    rw [show (levelPassageTime (-W) (x₀ * (1 - 1 / α)) ω).untopD 0 = u by rw [hτ]; rfl,
      Pi.neg_apply] at hspec
    have hBu : x₀ + W u ω = x₀ / α := by
      rw [show W u ω = -(x₀ * (1 - 1 / α)) from neg_eq_iff_eq_neg.mp hspec]; ring
    have hM_ge : x₀ ≤ processRunningMax (fun s ω' ↦ x₀ + W s ω') u ω := by
      simpa [h0] using le_processRunningMax_of_mem_Icc (X := fun s ω' ↦ x₀ + W s ω')
        (continuous_const.add hcont) (t := 0) (T := u) ⟨le_rfl, bot_le⟩
    rw [azemaYorStoppingTime_def, levelPassageTime_def]
    exact Function.hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ u)
      (mem_Ici.mpr (by rw [hBu, sub_nonneg]; exact div_le_div_of_nonneg_right hM_ge hα0.le))

private lemma azemaYorGap_zero_nonpos {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) :
    processRunningMax (fun u ω' ↦ x₀ + W u ω') 0 ω / α - (x₀ + W 0 ω) ≤ 0 := by
  rw [processRunningMax_zero, h0, add_zero, sub_nonpos]; exact div_le_self hx₀.le hα

/-- Pathwise bound before and at `τ_α`: for `t ≤ τ_α ω`, `M_t(ω) ≤ α * (x₀ + W_t(ω))`. -/
theorem processRunningMax_le_mul_of_le_azemaYorStoppingTime {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ azemaYorStoppingTime W x₀ α ω) :
    processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω ≤ α * (x₀ + W t ω) :=
  mul_comm _ α ▸ (div_le_iff₀ (zero_lt_one.trans_le hα)).mp <| sub_nonpos.mp <|
    le_of_le_levelPassageTime (continuous_azemaYorGap hcont x₀ α)
      (azemaYorGap_zero_nonpos h0 hx₀ hα) ht

/-- On `{τ_α < ⊤}`, `M_{τ_α}(ω) = α * (x₀ + W_{τ_α}(ω))`. -/
theorem processRunningMax_azemaYorStoppingTime_eq {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α)
    (hfin : azemaYorStoppingTime W x₀ α ω < ⊤) :
    processRunningMax (fun u ω' ↦ x₀ + W u ω') ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω =
      α * (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) :=
  mul_comm _ α ▸ (div_eq_iff (zero_lt_one.trans_le hα).ne').mp <| sub_eq_zero.mp <|
    (levelPassageTime_spec_of_lt_top (continuous_azemaYorGap hcont x₀ α)
      (azemaYorGap_zero_nonpos h0 hx₀ hα) hfin).1

/-- Pathwise positive lower bound `x₀ / α ≤ x₀ + W_t(ω)` for all `t ≤ τ_α(ω)`. -/
theorem div_le_add_of_le_azemaYorStoppingTime {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ azemaYorStoppingTime W x₀ α ω) :
    x₀ / α ≤ x₀ + W t ω := by
  have hM_ge : x₀ ≤ processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω := by
    simpa [h0] using le_processRunningMax_of_mem_Icc (X := fun u ω' ↦ x₀ + W u ω')
      (continuous_const.add hcont) (t := 0) (T := t) ⟨le_rfl, bot_le⟩
  exact (div_le_iff₀ (zero_lt_one.trans_le hα)).mpr (mul_comm _ α ▸ hM_ge.trans
    (processRunningMax_le_mul_of_le_azemaYorStoppingTime hcont h0 hx₀ hα ht))

/-- On `{τ_α < ⊤}`, the terminal stopped value satisfies `x₀ / α ≤ x₀ + W_{τ_α}(ω)`. -/
theorem div_le_azemaYorTerminal {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α)
    (hfin : azemaYorStoppingTime W x₀ α ω < ⊤) :
    x₀ / α ≤ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω :=
  div_le_add_of_le_azemaYorStoppingTime hcont h0 hx₀ hα (coe_untopD_eq hfin).le

end StoppingAPI

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section StoppingFiniteness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Negation symmetry for filtered pre-Brownian motion: `-W` is an `ℱ`-Brownian motion. -/
theorem neg (hW : IsFilteredPreBrownianReal ℱ W P) : IsFilteredPreBrownianReal ℱ (-W) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.neg
  adapted t := (hW.adapted t).neg
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    rw [show (-W) t - (-W) s = (fun x : ℝ ↦ -x) ∘ (W t - W s) by
      ext ω; simp [sub_eq_add_neg, add_comm], ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_neg.comap_le

/-- **Almost-sure finiteness of the Azéma–Yor stopping time**:
`P {ω | azemaYorStoppingTime W x₀ α ω < ⊤} = 1` for `0 < x₀` and `1 ≤ α`. -/
theorem prob_azemaYorStoppingTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) :
    P {ω | azemaYorStoppingTime W x₀ α ω < ⊤} = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hα.eq_or_lt with rfl | hα_gt
  · rw [show {ω | azemaYorStoppingTime W x₀ 1 ω < ⊤} = univ from
      eq_univ_of_forall fun ω ↦ by simp, measure_univ]
  · have ha : 0 < x₀ * (1 - 1 / α) :=
      mul_pos hx₀ (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hα_gt)).mpr hα_gt))
    have hneg := hW.neg.prob_levelPassageTime_driftedBrownian_lt_top
      (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) (le_rfl : (0 : ℝ) ≤ 0) ha
    rw [driftedBrownian_zero_one] at hneg
    exact le_antisymm prob_le_one (hneg ▸ measure_mono fun ω hω ↦
      (azemaYorStoppingTime_le_levelPassageTime_neg (hcont ω) (h0 ω) hx₀ hα_gt).trans_lt hω)

/-- Almost-everywhere finiteness of `azemaYorStoppingTime W x₀ α` for `0 < x₀` and `1 ≤ α`. -/
theorem ae_azemaYorStoppingTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) :
    ∀ᵐ ω ∂P, azemaYorStoppingTime W x₀ α ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt
    (measurable_azemaYorStoppingTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont x₀ α)
    measurable_const)).mpr (hW.prob_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα)

end StoppingFiniteness

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

/-! ### 2. Azéma–Yor Harmonic Function and Exact Pareto Terminal Law -/

/-- **Azéma–Yor harmonic function** `H_r(x, y) = (1 - r) y^r + r y^{r - 1} x`. -/
noncomputable def azemaYorHarmonic (r x y : ℝ) : ℝ := (1 - r) * y ^ r + r * y ^ (r - 1) * x

/-- Definitional unfolding of `azemaYorHarmonic`. -/
theorem azemaYorHarmonic_def (r x y : ℝ) :
    azemaYorHarmonic r x y = (1 - r) * y ^ r + r * y ^ (r - 1) * x := rfl

/-- Along the diagonal `x = y ≥ 0`, `azemaYorHarmonic r x x = x ^ r`. -/
@[simp, grind =]
theorem azemaYorHarmonic_self (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : azemaYorHarmonic r x x = x ^ r := by
  rw [azemaYorHarmonic_def]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases eq_or_ne r 0 with rfl | hr0 <;> simp [zero_rpow, *]
  · rw [mul_assoc r, rpow_sub_one_mul hx_pos]; ring

/-- At `r = α / (α - 1)` (`1 < α`), `azemaYorHarmonic r x (α * x) = 0` for all `x ≥ 0`. -/
theorem azemaYorHarmonic_mul_eq_zero {α x : ℝ} (hα : 1 < α) (hx : 0 ≤ x) :
    azemaYorHarmonic (α / (α - 1)) x (α * x) = 0 := by
  rw [azemaYorHarmonic_def]
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [div_ne_zero hα0.ne' hα1]
  · have hpow : (α * x) ^ (α / (α - 1) - 1) * x = (α * x) ^ (α / (α - 1)) / α :=
      (eq_div_iff hα0.ne').mpr <| by
        rw [mul_assoc, mul_comm x α, rpow_sub_one_mul (mul_pos hα0 hx_pos)]
    rw [mul_assoc (α / (α - 1)), hpow]; field_simp [hα0.ne', hα1]; ring

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section HarmonicProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma hasDerivAt_azemaYorHarmonic {r x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u ↦ azemaYorHarmonic r x u) (r * (r - 1) * y ^ (r - 2) * (x - y)) y := by
  simp_rw [azemaYorHarmonic_def]
  convert ((hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')).const_mul (1 - r)).add
    (((hasDerivAt_rpow_const (p := r - 1) (Or.inl hy.ne')).const_mul r).mul_const x) using 1
  rw [show r - 1 - 1 = r - 2 by ring,
    show y ^ (r - 1) = y ^ (r - 2) * y by
      simpa [show r - 1 - 1 = r - 2 by ring] using (rpow_sub_one_mul (q := r - 1) hy).symm]
  ring

private lemma abs_azemaYorHarmonic_le {r a b x y : ℝ} (ha : 0 < a) (hy : y ∈ Icc a b)
    (hx : |x| ≤ b) :
    |azemaYorHarmonic r x y| ≤
      |1 - r| * (a ^ r + b ^ r) + |r| * (a ^ (r - 1) + b ^ (r - 1)) * b := by
  have hy0 := ha.trans_le hy.1; have hb := ha.le.trans (hy.1.trans hy.2)
  have hyr := rpow_le_rpow_add_of_mem_Icc (q := r) ha hy
  have hyr1 := rpow_le_rpow_add_of_mem_Icc (q := r - 1) ha hy
  have hnn : 0 ≤ |r| * (a ^ (r - 1) + b ^ (r - 1)) :=
    mul_nonneg (abs_nonneg _) (add_nonneg (rpow_nonneg ha.le _) (rpow_nonneg hb _))
  rw [azemaYorHarmonic_def]
  calc |(1 - r) * y ^ r + r * y ^ (r - 1) * x|
      ≤ |(1 - r) * y ^ r| + |r * y ^ (r - 1) * x| := abs_add_le _ _
    _ = |1 - r| * y ^ r + |r| * y ^ (r - 1) * |x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hy0 _),
          abs_of_pos (rpow_pos_of_pos hy0 _)]
    _ ≤ |1 - r| * (a ^ r + b ^ r) + |r| * (a ^ (r - 1) + b ^ (r - 1)) * b := by gcongr

private lemma abs_azemaYorHarmonic_sub_le {r x a b y₁ y₂ δ : ℝ} (ha : 0 < a) (hay₁ : a ≤ y₁)
    (hy₁₂ : y₁ ≤ y₂) (hy₂b : y₂ ≤ b) (hdiff : ∀ y ∈ Icc y₁ y₂, |x - y| ≤ δ) :
    |azemaYorHarmonic r x y₂ - azemaYorHarmonic r x y₁| ≤
      |r * (r - 1)| * (a ^ (r - 2) + b ^ (r - 2)) * δ * (y₂ - y₁) := by
  rcases hy₁₂.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun y ↦ azemaYorHarmonic r x y) (Icc y₁ y₂) := fun y hy ↦
      (hasDerivAt_azemaYorHarmonic (ha.trans_le (hay₁.trans hy.1))).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont fun y hy ↦
      hasDerivAt_azemaYorHarmonic (ha.trans_le (hay₁.trans hy.1.le))
    have hcpow := rpow_le_rpow_add_of_mem_Icc (q := r - 2) ha
      ⟨hay₁.trans hc.1.le, hc.2.le.trans hy₂b⟩
    have hb := ha.le.trans (hay₁.trans (hy₁₂.trans hy₂b))
    rw [show azemaYorHarmonic r x y₂ - azemaYorHarmonic r x y₁ =
        r * (r - 1) * c ^ (r - 2) * (x - c) * (y₂ - y₁) by
          rw [hc_slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
      abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (rpow_pos_of_pos (ha.trans_le (hay₁.trans hc.1.le)) _),
      abs_of_pos (sub_pos.mpr hlt), ← abs_mul r (r - 1)]
    have hC0 : 0 ≤ |r * (r - 1)| * (a ^ (r - 2) + b ^ (r - 2)) :=
      mul_nonneg (abs_nonneg _) (add_nonneg (rpow_nonneg ha.le _) (rpow_nonneg hb _))
    have hxc := hdiff c ⟨hc.1.le, hc.2.le⟩
    have hδ0 := (abs_nonneg _).trans hxc
    gcongr

private lemma martingale_const_add [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (x₀ : ℝ) :
    Martingale (fun t ω ↦ x₀ + W t ω) ℱ P :=
  (martingale_const ℱ P x₀).add hW.martingale

private lemma stoppedProcess_eq_min {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {u : ℝ≥0}
    (hτ : τ ω = u) (t : ℝ≥0) : stoppedProcess X τ t ω = X (min t u) ω := by
  rcases le_or_gt t u with htu | hut
  · rw [min_eq_left htu]; exact stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr htu)
  · rw [min_eq_right hut.le, stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hut.le),
      untopA_eq_coe hτ]

private lemma continuous_stoppedProcess {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (X · ω)) (τ : Ω → WithTop ℝ≥0) :
    Continuous (fun t ↦ stoppedProcess X τ t ω) := by
  cases hτ : τ ω with
  | top => exact (funext fun t ↦ stoppedProcess_eq_of_le (hτ ▸ le_top) :
      (fun t ↦ stoppedProcess X τ t ω) = fun t ↦ X t ω) ▸ hc
  | coe u => exact (funext (stoppedProcess_eq_min hτ) :
      (fun t ↦ stoppedProcess X τ t ω) = fun t ↦ X (min t u) ω) ▸
      hc.comp (continuous_id.min continuous_const)

private lemma processRunningMax_stoppedProcess_coe {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hc : Continuous (X · ω)) {u N : ℝ≥0} (hτ : τ ω = u) (huN : u ≤ N) :
    processRunningMax (stoppedProcess X τ) N ω = processRunningMax X u ω := by
  have hsc := continuous_stoppedProcess hc τ
  refine le_antisymm ((processRunningMax_le_iff hsc N _).mpr fun t _ ↦ ?_)
    ((processRunningMax_le_iff hc u _).mpr fun t ht ↦ ?_)
  · rw [stoppedProcess_eq_min hτ t]
    exact le_processRunningMax_of_mem_Icc hc ⟨bot_le, min_le_right t u⟩
  · have htN : stoppedProcess X τ t ω = X t ω :=
      (stoppedProcess_eq_min hτ t).trans (congrArg (fun s ↦ X s ω) (min_eq_left ht.2))
    exact htN ▸ le_processRunningMax_of_mem_Icc hsc ⟨ht.1, ht.2.trans huN⟩

private lemma stoppedMin_props (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α m : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (hm : x₀ < m) :
    let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ x₀ + W s ω
    let κ : Ω → WithTop ℝ≥0 :=
      fun ω ↦ min (levelPassageTime B m ω) (azemaYorStoppingTime W x₀ α ω)
    let X := stoppedProcess B κ
    Martingale X ℱ P ∧ (∀ ω, Continuous (X · ω)) ∧ (∀ ω, X 0 ω = x₀) ∧
      (∀ s ω, x₀ / α ≤ X s ω ∧ X s ω ≤ m) := by
  intro B κ X
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦ continuous_const.add (hcont ω)
  have hκ_st : IsStoppingTime ℱ κ :=
    (isStoppingTime_levelPassageTime (fun t ↦ (hW.adapted t).const_add x₀) hB_cont m).min
      (isStoppingTime_azemaYorStoppingTime hW.adapted hcont x₀ α)
  refine ⟨(martingale_const_add hW x₀).stoppedProcess_of_continuous hB_cont hκ_st,
    fun ω ↦ continuous_stoppedProcess (hB_cont ω) κ,
    fun ω ↦ by dsimp [X]; rw [stoppedProcess_eq_of_le bot_le]; simp [B, h0 ω], fun s ω ↦ ?_⟩
  let u : ℝ≥0 := (min (s : WithTop ℝ≥0) (κ ω)).untopA
  have hu_eq : (u : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) (κ ω) :=
    coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  exact ⟨div_le_add_of_le_azemaYorStoppingTime (hcont ω) (h0 ω) hx₀ hα.le
      (hu_eq.symm ▸ (min_le_right _ _).trans (min_le_right _ _)),
    le_of_le_levelPassageTime (hB_cont ω) (by simp [B, h0 ω, hm.le])
      (hu_eq.symm ▸ (min_le_right _ _).trans (min_le_left _ _))⟩

private noncomputable def gridPt (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) * T / ((n : ℝ≥0) + 1)

private lemma gridPt_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridPt T n) :=
  fun _ _ hij ↦ by dsimp [gridPt]; gcongr

private noncomputable def azemaYorHarmonicRem (X : ℝ≥0 → Ω → ℝ) (r : ℝ) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (azemaYorHarmonic r (X (gridPt T n (i + 1)) ω) (processRunningMax X (gridPt T n (i + 1)) ω) -
     azemaYorHarmonic r (X (gridPt T n (i + 1)) ω) (processRunningMax X (gridPt T n i) ω))

private lemma harmonic_martingale_step_integral_zero [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) (hc : ∀ ω, Continuous (X · ω))
    (r a b : ℝ) (ha : 0 < a) (hX_bdd : ∀ s ω, a ≤ X s ω ∧ X s ω ≤ b) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, r * processRunningMax X s ω ^ (r - 1) * (X t ω - X s ω) ∂P = 0 := by
  have hM_sa := adapted_processRunningMax hX.stronglyAdapted.adapted hc s
  have hcoeff_sm : StronglyMeasurable[ℱ s] (fun ω ↦ r * processRunningMax X s ω ^ (r - 1)) :=
    ((hM_sa.pow_const (r - 1)).const_mul r).stronglyMeasurable
  have hdiff_int : Integrable (X t - X s) P := (hX.integrable t).sub (hX.integrable s)
  have hprod_int : Integrable
      (fun ω ↦ (r * processRunningMax X s ω ^ (r - 1)) * (X t ω - X s ω)) P :=
    hdiff_int.bdd_mul (hcoeff_sm.mono (ℱ.le s)).aestronglyMeasurable (.of_forall fun ω ↦ by
      have hlo : a ≤ processRunningMax X s ω :=
        (hX_bdd 0 ω).1.trans (le_processRunningMax_of_mem_Icc (hc ω) ⟨bot_le, bot_le⟩)
      have hhi : processRunningMax X s ω ≤ b :=
        (processRunningMax_le_iff (hc ω) s b).mpr fun u _ ↦ (hX_bdd u ω).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos (ha.trans_le hlo) _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_of_mem_Icc ha ⟨hlo, hhi⟩) (abs_nonneg _))
  have hzero :
      (fun ω ↦ r * processRunningMax X s ω ^ (r - 1) * (P[X t - X s | ℱ s] ω)) =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) (hX.integrable t) (hX.integrable s),
      hX.condExp_ae_eq hst] with ω hsub hmg
    rw [Pi.sub_apply] at hsub
    simp [hsub, hmg, condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyAdapted s)
      (hX.integrable s)]
  calc ∫ ω, r * processRunningMax X s ω ^ (r - 1) * (X t ω - X s ω) ∂P
      = ∫ ω, P[(fun ω' ↦ r * processRunningMax X s ω' ^ (r - 1)) * (X t - X s) | ℱ s] ω ∂P :=
        (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, r * processRunningMax X s ω ^ (r - 1) * (P[X t - X s | ℱ s] ω) ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hcoeff_sm hprod_int hdiff_int)
    _ = 0 := by rw [integral_congr_ae hzero, Pi.zero_def, integral_zero]

private lemma harmonic_rem_bound_and_tendsto {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (X · ω)) (r x₀ α m : ℝ) (hx₀ : 0 < x₀) (hα : 1 < α) (hm : x₀ < m)
    (hX0 : ∀ ω, X 0 ω = x₀) (hX_bdd : ∀ s ω, x₀ / α ≤ X s ω ∧ X s ω ≤ m) (T : ℝ≥0) :
    let C := |r * (r - 1)| * (x₀ ^ (r - 2) + m ^ (r - 2))
    (∀ n ω, |azemaYorHarmonicRem X r T n ω| ≤ C * m * (m - x₀)) ∧
      ∀ ω, Tendsto (fun n ↦ azemaYorHarmonicRem X r T n ω) atTop (𝓝 0) := by
  intro C
  let M := processRunningMax X
  have hM_bdd : ∀ t ω, x₀ ≤ M t ω ∧ M t ω ≤ m := fun t ω ↦
    ⟨hX0 ω ▸ le_processRunningMax_of_mem_Icc (hc ω) ⟨bot_le, bot_le⟩,
     (processRunningMax_le_iff (hc ω) t m).mpr fun u _ ↦ (hX_bdd u ω).2⟩
  have hC0 : 0 ≤ C := mul_nonneg (abs_nonneg _)
    (add_nonneg (rpow_nonneg hx₀.le _) (rpow_nonneg (hx₀.le.trans hm.le) _))
  have hgrid_end : ∀ n, gridPt T n (n + 1) = T := fun n ↦ by
    dsimp [gridPt]; push_cast; exact mul_div_cancel_left₀ _ (by positivity)
  have hgrid_le : ∀ n i, i ≤ n + 1 → gridPt T n i ≤ T := fun n i hi ↦
    (gridPt_mono T n hi).trans_eq (hgrid_end n)
  have hrem_bound : ∀ (n : ℕ) (ω : Ω) (δ : ℝ), 0 ≤ δ →
      (∀ i < n + 1, M (gridPt T n i) ω < M (gridPt T n (i + 1)) ω →
        ∀ y ∈ Icc (M (gridPt T n i) ω) (M (gridPt T n (i + 1)) ω),
          |X (gridPt T n (i + 1)) ω - y| ≤ δ) →
      |azemaYorHarmonicRem X r T n ω| ≤ C * δ * (m - x₀) := fun n ω δ hδ0 hδ ↦ by
    have hstep (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        |azemaYorHarmonic r (X (gridPt T n (i + 1)) ω) (M (gridPt T n (i + 1)) ω) -
         azemaYorHarmonic r (X (gridPt T n (i + 1)) ω) (M (gridPt T n i) ω)| ≤
          C * δ * (M (gridPt T n (i + 1)) ω - M (gridPt T n i) ω) := by
      have hmono := monotone_processRunningMax (hc ω) (gridPt_mono T n (Nat.le_succ i))
      rcases hmono.eq_or_lt with heq | hlt
      · simp [M, heq]
      · exact abs_azemaYorHarmonic_sub_le hx₀ (hM_bdd _ ω).1 hmono (hM_bdd _ ω).2
          (hδ i (Finset.mem_range.mp hi) hlt)
    have htel : ∑ i ∈ Finset.range (n + 1),
        (M (gridPt T n (i + 1)) ω - M (gridPt T n i) ω) = M T ω - x₀ := by
      rw [Finset.sum_range_sub (fun i ↦ M (gridPt T n i) ω), hgrid_end,
        show gridPt T n 0 = 0 by simp [gridPt],
        show M 0 ω = X 0 ω from processRunningMax_zero X ω, hX0 ω]
    calc |azemaYorHarmonicRem X r T n ω| ≤ ∑ i ∈ Finset.range (n + 1), _ :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), C * δ * (M (gridPt T n (i + 1)) ω - M (gridPt T n i) ω) :=
          Finset.sum_le_sum hstep
      _ = C * δ * (M T ω - x₀) := by rw [← Finset.mul_sum, htel]
      _ ≤ C * δ * (m - x₀) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hM_bdd T ω).2 x₀) (mul_nonneg hC0 hδ0)
  refine ⟨fun n ω ↦ hrem_bound n ω m (hx₀.le.trans hm.le) fun i _ _ y hy ↦ ?_, fun ω ↦ ?_⟩
  · have hx_nn : 0 ≤ X (gridPt T n (i + 1)) ω :=
      (div_pos hx₀ (zero_lt_one.trans hα)).le.trans (hX_bdd (gridPt T n (i + 1)) ω).1
    have hy_nn : 0 ≤ y := hx₀.le.trans ((hM_bdd (gridPt T n i) ω).1.trans hy.1)
    have hy_le : y ≤ m := hy.2.trans (hM_bdd (gridPt T n (i + 1)) ω).2
    exact abs_le.mpr ⟨by linarith [(hX_bdd (gridPt T n (i + 1)) ω).2, hx_nn, hy_le],
      by linarith [(hX_bdd (gridPt T n (i + 1)) ω).2, hy_nn, hy_le]⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    let D : ℝ := C * (m - x₀) + 1
    have hD_pos : 0 < D := by linarith [mul_nonneg hC0 (sub_nonneg.mpr hm.le)]
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc ω).continuousOn (s := Icc 0 T))
      (ε / D) (div_pos hε hD_pos)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun n : ℕ ↦ (T : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))) δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmesh : (T : ℝ) / ((n : ℝ) + 1) < δ := by
      have h1 := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1
    have hosc : ∀ i < n + 1, M (gridPt T n i) ω < M (gridPt T n (i + 1)) ω →
        ∀ y ∈ Icc (M (gridPt T n i) ω) (M (gridPt T n (i + 1)) ω),
          |X (gridPt T n (i + 1)) ω - y| ≤ ε / D := fun i hi hlt y hy ↦ by
      let t₀ := gridPt T n i; let t₁ := gridPt T n (i + 1)
      have ht₀ : t₀ ∈ Icc 0 T := ⟨bot_le, hgrid_le n i (by omega)⟩
      have ht₁ : t₁ ∈ Icc 0 T := ⟨bot_le, hgrid_le n (i + 1) (by omega)⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := exists_mem_Icc_eq_processRunningMax (hc ω) t₁
      have hs_gt : t₀ < s := by
        by_contra hle
        linarith [hs_eq, le_processRunningMax_of_mem_Icc (hc ω) ⟨hs_mem.1, not_lt.mp hle⟩]
      have ht_diff : (t₁ : ℝ) - t₀ = (T : ℝ) / ((n : ℝ) + 1) := by
        dsimp [t₁, t₀, gridPt]; push_cast; ring
      have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ_uc t₁ ht₁ t₀ ht₀ (by
        rw [NNReal.dist_eq, abs_of_nonneg
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (gridPt_mono T n (Nat.le_succ i))))]; linarith))
      have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ_uc t₁ ht₁ s ⟨hs_mem.1, hs_mem.2.trans ht₁.2⟩ (by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_mem.2))]
        linarith [NNReal.coe_le_coe.mpr hs_gt.le]))
      have hy_low : X t₀ ω ≤ y :=
        (le_processRunningMax_of_mem_Icc (hc ω) ⟨bot_le, le_rfl⟩).trans hy.1
      have hy_hi : y ≤ X s ω := by simpa [M, t₁, hs_eq] using hy.2
      exact abs_le.mpr ⟨by linarith [h2.1, hy_hi], by linarith [h1.2, hy_low]⟩
    have hlt1 : C * (m - x₀) / D < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith)
    rw [Real.dist_eq, sub_zero]
    linarith [hrem_bound n ω (ε / D) (div_pos hε hD_pos).le hosc,
      show C * (ε / D) * (m - x₀) = ε * (C * (m - x₀) / D) by ring,
      mul_lt_mul_of_pos_left hlt1 hε]

private lemma harmonic_stopped_const_horizon_integral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ α m : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (hm : x₀ < m) (T : ℝ≥0) :
    let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ x₀ + W s ω
    let κ : Ω → WithTop ℝ≥0 := fun ω ↦ min (levelPassageTime B m ω) (azemaYorStoppingTime W x₀ α ω)
    let X := stoppedProcess B κ; let r : ℝ := α / (α - 1)
    ∫ ω, azemaYorHarmonic r (X T ω) (processRunningMax X T ω) ∂P = x₀ ^ r := by
  intro B κ X r
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hX_mart, hX_cont, hX0, hX_bdd⟩ := stoppedMin_props hW hcont h0 hx₀ hα hm
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hX_meas : ∀ s, Measurable (X s) :=
    fun s ↦ ((hX_mart.stronglyAdapted s).mono (ℱ.le s)).measurable
  have hM_meas : ∀ s, Measurable (processRunningMax X s) := fun s ↦
    measurable_processRunningMax hX_meas hX_cont s
  have hH_int : ∀ u v,
      Integrable (fun ω ↦ azemaYorHarmonic r (X u ω) (processRunningMax X v ω)) P := fun u v ↦
    Integrable.of_bound
      ((measurable_const.mul ((hM_meas v).pow_const r)).add
        ((measurable_const.mul ((hM_meas v).pow_const (r - 1))).mul
          (hX_meas u))).aestronglyMeasurable
      (|1 - r| * (x₀ ^ r + m ^ r) + |r| * (x₀ ^ (r - 1) + m ^ (r - 1)) * m)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        refine abs_azemaYorHarmonic_le hx₀
          ⟨hX0 ω ▸ le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨bot_le, bot_le⟩,
           (processRunningMax_le_iff (hX_cont ω) v m).mpr fun s _ ↦ (hX_bdd s ω).2⟩ ?_
        rw [abs_of_nonneg ((div_pos hx₀ hα0).le.trans (hX_bdd u ω).1)]; exact (hX_bdd u ω).2)
  have hrem_facts := harmonic_rem_bound_and_tendsto hX_cont r x₀ α m hx₀ hα hm hX0 hX_bdd T
  have hrem_int : ∀ n, Integrable (azemaYorHarmonicRem X r T n) P := fun n ↦
    integrable_finsetSum _ fun _ _ ↦ (hH_int _ _).sub (hH_int _ _)
  have hrem_int_eq : ∀ n, ∫ ω, azemaYorHarmonicRem X r T n ω ∂P =
      ∫ ω, (azemaYorHarmonic r (X T ω) (processRunningMax X T ω) - x₀ ^ r) ∂P := fun n ↦ by
    let g := gridPt T n; let M := processRunningMax X
    have hstep_eq : ∀ i ω, r * M (g i) ω ^ (r - 1) * (X (g (i + 1)) ω - X (g i) ω) =
        azemaYorHarmonic r (X (g (i + 1)) ω) (M (g i) ω) -
          azemaYorHarmonic r (X (g i) ω) (M (g i) ω) := fun i ω ↦ by
      simp only [azemaYorHarmonic_def]; ring
    have htel : ∀ ω, (azemaYorHarmonic r (X T ω) (M T ω) - x₀ ^ r) =
        (∑ i ∈ Finset.range (n + 1), r * M (g i) ω ^ (r - 1) * (X (g (i + 1)) ω - X (g i) ω)) +
          azemaYorHarmonicRem X r T n ω := fun ω ↦ by
      dsimp only [azemaYorHarmonicRem]; rw [← Finset.sum_add_distrib]
      have hterm : ∀ i, r * M (g i) ω ^ (r - 1) * (X (g (i + 1)) ω - X (g i) ω) +
            (azemaYorHarmonic r (X (g (i + 1)) ω) (M (g (i + 1)) ω) -
             azemaYorHarmonic r (X (g (i + 1)) ω) (M (g i) ω)) =
          azemaYorHarmonic r (X (g (i + 1)) ω) (M (g (i + 1)) ω) -
            azemaYorHarmonic r (X (g i) ω) (M (g i) ω) := fun i ↦ by rw [hstep_eq]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      rw [Finset.sum_range_sub (fun i ↦ azemaYorHarmonic r (X (g i) ω) (M (g i) ω)),
        show g (n + 1) = T by
          dsimp [g, gridPt]; push_cast; exact mul_div_cancel_left₀ _ (by positivity),
        show g 0 = 0 by dsimp [g, gridPt]; simp,
        show M 0 ω = X 0 ω from processRunningMax_zero X ω,
        show X 0 ω = x₀ from hX0 ω, azemaYorHarmonic_self r hx₀.le]
    have hmart_int : ∀ i ∈ Finset.range (n + 1),
        Integrable (fun ω ↦ r * M (g i) ω ^ (r - 1) * (X (g (i + 1)) ω - X (g i) ω)) P :=
      fun i _ ↦ (funext (hstep_eq i)).symm ▸ (hH_int _ _).sub (hH_int _ _)
    have hmart_zero : ∫ ω, (∑ i ∈ Finset.range (n + 1),
        r * M (g i) ω ^ (r - 1) * (X (g (i + 1)) ω - X (g i) ω)) ∂P = 0 := by
      rw [integral_finsetSum _ hmart_int]
      exact Finset.sum_eq_zero fun i _ ↦ harmonic_martingale_step_integral_zero hX_mart hX_cont r
        (x₀ / α) m (div_pos hx₀ hα0) hX_bdd (gridPt_mono T n (Nat.le_succ i))
    rw [funext htel, integral_add (integrable_finsetSum _ hmart_int) (hrem_int n),
      hmart_zero, zero_add]
  have hlim : Tendsto (fun n ↦ ∫ ω, azemaYorHarmonicRem X r T n ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ |r * (r - 1)| * (x₀ ^ (r - 2) + m ^ (r - 2)) * m * (m - x₀))
      (fun n ↦ (hrem_int n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hrem_facts.1 n ω)
      (.of_forall hrem_facts.2)
  have hdiff_zero := tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun n ↦ hrem_int_eq n)
  rw [integral_sub (hH_int T T) (integrable_const _), integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hdiff_zero
  linarith

/-- **Exact hitting-before-Azéma–Yor probability**: for `0 < x₀ < m` and `1 < α`,
`P.real {levelPassageTime (x₀ + W) m ≤ τ_α} = (x₀ / m) ^ (α / (α - 1))`. -/
theorem probReal_levelPassageTime_le_azemaYorStoppingTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ α m : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (hm : x₀ < m) :
    P.real {ω | levelPassageTime (fun t ω' ↦ x₀ + W t ω') m ω ≤
        azemaYorStoppingTime W x₀ α ω} = (x₀ / m) ^ (α / (α - 1)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ x₀ + W s ω
  let τm := levelPassageTime B m; let τα := azemaYorStoppingTime W x₀ α
  let κ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τm ω) (τα ω)
  let X := stoppedProcess B κ; let r : ℝ := α / (α - 1)
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦ continuous_const.add (hcont ω)
  have hB_meas : ∀ s, Measurable (B s) :=
    fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).const_add x₀
  have hle_meas : MeasurableSet {ω | τm ω ≤ τα ω} := measurableSet_le
    (measurable_levelPassageTime hB_meas hB_cont m)
    (measurable_azemaYorStoppingTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont x₀ α)
  have hfin_ae := hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα.le
  obtain ⟨hX_mart, hX_cont, hX0, hX_bdd⟩ := stoppedMin_props hW hcont h0 hx₀ hα hm
  have hX_meas : ∀ t, Measurable (X t) :=
    fun t ↦ ((hX_mart.stronglyAdapted t).mono (ℱ.le t)).measurable
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    azemaYorHarmonic r (X (N : ℝ≥0) ω) (processRunningMax X (N : ℝ≥0) ω)
  let g : Ω → ℝ := {ω | τm ω ≤ τα ω}.indicator (fun _ ↦ m ^ r)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hfin_ae] with ω hω_fin
    have hκ_fin : κ ω < ⊤ := (min_le_right _ _).trans_lt hω_fin
    cases hκ_val : κ ω with
    | top => exact False.elim (hκ_fin.ne hκ_val)
    | coe k =>
      have hlimit_val : azemaYorHarmonic r (B k ω) (processRunningMax B k ω) = g ω := by
        dsimp only [g]
        by_cases hle : τm ω ≤ τα ω
        · have hk_eq : κ ω = τm ω := min_eq_left hle
          have huntop : (τm ω).untopD 0 = k := by rw [← hk_eq, hκ_val]; rfl
          have hspec := levelPassageTime_spec_of_lt_top (hB_cont ω)
            (by simp [B, h0 ω, hm.le]) (hk_eq ▸ hκ_fin)
          have hBk : B k ω = m := huntop ▸ hspec.1
          have hMk : processRunningMax B k ω = m := le_antisymm
            ((processRunningMax_le_iff (hB_cont ω) k m).mpr fun u hu ↦
              hspec.2 u (by change (u : WithTop ℝ≥0) ≤ τm ω
                            rw [← hk_eq, hκ_val]; exact WithTop.coe_le_coe.mpr hu.2))
            (hBk ▸ le_processRunningMax_of_mem_Icc (hB_cont ω) ⟨bot_le, le_rfl⟩)
          rw [hBk, hMk, azemaYorHarmonic_self r (hx₀.trans hm).le, indicator_of_mem hle]
        · have hk_eq : κ ω = τα ω := min_eq_right (lt_of_not_ge hle).le
          have huntop : (τα ω).untopD 0 = k := by rw [← hk_eq, hκ_val]; rfl
          have hMk : processRunningMax B k ω = α * B k ω :=
            huntop ▸ processRunningMax_azemaYorStoppingTime_eq (hcont ω) (h0 ω) hx₀ hα.le hω_fin
          have hBk_pos : 0 ≤ B k ω := (div_pos hx₀ (zero_lt_one.trans hα)).le.trans
            (huntop ▸ div_le_azemaYorTerminal (hcont ω) (h0 ω) hx₀ hα.le hω_fin)
          rw [hMk, azemaYorHarmonic_mul_eq_zero hα hBk_pos, indicator_of_notMem hle]
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(k : ℝ)⌉₊) fun N hN ↦ ?_
      have hkN : k ≤ (N : ℝ≥0) :=
        NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
      have hXN : X (N : ℝ≥0) ω = B k ω := by
        have hge := stoppedProcess_eq_of_ge (u := B) (τ := κ)
          (show κ ω ≤ (N : WithTop ℝ≥0) by rw [hκ_val]; exact WithTop.coe_le_coe.mpr hkN)
        rwa [untopA_eq_coe hκ_val] at hge
      dsimp [fn]; rw [hXN, processRunningMax_stoppedProcess_coe (hB_cont ω) hκ_val hkN, hlimit_val]
  let Mbound := |1 - r| * (x₀ ^ r + m ^ r) + |r| * (x₀ ^ (r - 1) + m ^ (r - 1)) * m
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ Mbound)
    (fun N ↦ ((measurable_const.mul ((measurable_processRunningMax hX_meas hX_cont
      (N : ℝ≥0)).pow_const r)).add ((measurable_const.mul ((measurable_processRunningMax hX_meas
        hX_cont (N : ℝ≥0)).pow_const (r - 1))).mul (hX_meas (N : ℝ≥0)))).aestronglyMeasurable)
    (integrable_const _) (fun N ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      refine abs_azemaYorHarmonic_le hx₀
        ⟨hX0 ω ▸ le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨bot_le, bot_le⟩,
         (processRunningMax_le_iff (hX_cont ω) (N : ℝ≥0) m).mpr fun u _ ↦ (hX_bdd u ω).2⟩ ?_
      rw [abs_of_nonneg ((div_pos hx₀ (zero_lt_one.trans hα)).le.trans (hX_bdd (N : ℝ≥0) ω).1)]
      exact (hX_bdd (N : ℝ≥0) ω).2) hlim_ae
  have hint_g : ∫ ω, g ω ∂P = x₀ ^ r := tendsto_nhds_unique
    (hlim_int.congr fun N : ℕ ↦
      harmonic_stopped_const_horizon_integral hW hcont h0 hx₀ hα hm (N : ℝ≥0))
    tendsto_const_nhds
  rw [show ∫ ω, g ω ∂P = P.real {ω | τm ω ≤ τα ω} * m ^ r by
      dsimp [g]; rw [integral_indicator_const (m ^ r) hle_meas, smul_eq_mul]] at hint_g
  rw [Real.div_rpow hx₀.le (hx₀.trans hm).le r, eq_div_iff (rpow_pos_of_pos (hx₀.trans hm) r).ne']
  exact hint_g

private lemma tendsto_stoppedProcess_azemaYor_nat (W : ℝ≥0 → Ω → ℝ) (x₀ α : ℝ)
    {ω : Ω} (hfin : azemaYorStoppingTime W x₀ α ω < ⊤) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦
        stoppedProcess (fun s ω' ↦ x₀ + W s ω') (azemaYorStoppingTime W x₀ α) (t + N) ω)
      atTop (𝓝 (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)) := by
  cases hτ : azemaYorStoppingTime W x₀ α ω with
  | top => exact False.elim (hfin.ne hτ)
  | coe u =>
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
    have huN : u ≤ t + (N : ℝ≥0) :=
      le_trans (NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))) le_add_self
    rw [stoppedProcess_eq_of_ge (show azemaYorStoppingTime W x₀ α ω ≤ (t + (N : ℝ≥0) : WithTop ℝ≥0)
      by rw [hτ]; exact WithTop.coe_le_coe.mpr huN), untopA_eq_coe hτ, WithTop.untopD_coe]

/-- **Exact Pareto terminal law**: `x₀ + W_{τ_α}` has law `paretoMeasure (x₀ / α) (α / (α - 1))`. -/
theorem hasLaw_azemaYorTerminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) :
    HasLaw (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)
      (paretoMeasure (x₀ / α) (α / (α - 1))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < x₀ / α := div_pos hx₀ hα0; have hr : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hα)
  let _ := isProbabilityMeasure_paretoMeasure ht hr
  let τα := azemaYorStoppingTime W x₀ α; let Y : Ω → ℝ := fun ω ↦ x₀ + W ((τα ω).untopD 0) ω
  have hB_cont : ∀ ω, Continuous (fun t ↦ x₀ + W t ω) := fun ω ↦ continuous_const.add (hcont ω)
  have hB_stop := (martingale_const_add hW x₀).stoppedProcess_of_continuous hB_cont
    (isStoppingTime_azemaYorStoppingTime hW.adapted hcont x₀ α)
  have hfin_ae := hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα.le
  have hY_aem : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae (u := atTop)
    (fun n : ℕ ↦ ((hB_stop.stronglyAdapted (n : ℝ≥0)).mono (ℱ.le _)).measurable.aemeasurable)
    (hfin_ae.mono fun ω hω ↦ by
      simpa only [zero_add] using tendsto_stoppedProcess_azemaYor_nat W x₀ α hω 0)
  refine ⟨hY_aem, Measure.ext_of_Ici _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hY_aem measurableSet_Ici]
  change P {ω | y ≤ Y ω} = paretoMeasure (x₀ / α) (α / (α - 1)) (Ici y)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  have hpareto_Ici : (paretoMeasure (x₀ / α) (α / (α - 1))).real (Ici y) =
      if y < x₀ / α then 1 else ((x₀ / α) / y) ^ (α / (α - 1)) := by
    have _ : NullSingletonClass (paretoMeasure (x₀ / α) (α / (α - 1))) := by
      rw [paretoMeasure_eq_withDensity_ofReal]; exact nullSingletonClass_withDensity _
    have hIci_Ioi : paretoMeasure (x₀ / α) (α / (α - 1)) (Ici y) =
        paretoMeasure (x₀ / α) (α / (α - 1)) (Ioi y) := le_antisymm
      ((measure_mono (show Ici y ⊆ {y} ∪ Ioi y from fun _ (hx : y ≤ _) ↦
          hx.eq_or_lt.imp_left eq_comm.mp)).trans
        ((measure_union_le {y} (Ioi y)).trans (by rw [measure_singleton, zero_add])))
      (measure_mono Ioi_subset_Ici_self)
    rw [measureReal_def, hIci_Ioi, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, ← cdf_eq_real, cdf_paretoMeasure_eq ht hr y]
    split_ifs <;> ring
  change P.real {ω | y ≤ Y ω} = (paretoMeasure (x₀ / α) (α / (α - 1))).real (Ici y)
  rw [hpareto_Ici]
  rcases le_or_gt y (x₀ / α) with hy | hy
  · have hae : ({ω | y ≤ Y ω} : Set Ω) =ᵐ[P] univ := ae_eq_univ.mpr <|
      hfin_ae.mono fun ω hω ↦ hy.trans (div_le_azemaYorTerminal (hcont ω) (h0 ω) hx₀ hα.le hω)
    rw [measureReal_congr hae, probReal_univ]
    split_ifs with hlt
    · rfl
    · rw [le_antisymm hy (not_lt.mp hlt), div_self ht.ne', one_rpow]
  · rw [ite_eq_right (not_lt.mpr hy.le)]
    let m := α * y
    have hm : x₀ < m := by simpa [m, mul_div_cancel₀ _ hα0.ne'] using mul_lt_mul_of_pos_left hy hα0
    have hcongr : {ω | y ≤ Y ω} =ᵐ[P]
        {ω | levelPassageTime (fun t ω' ↦ x₀ + W t ω') m ω ≤ τα ω} := by
      filter_upwards [hfin_ae] with ω hω_fin
      have hM_eq := processRunningMax_azemaYorStoppingTime_eq (hcont ω) (h0 ω) hx₀ hα.le hω_fin
      change processRunningMax (fun u ω' ↦ x₀ + W u ω') ((τα ω).untopD 0) ω = α * Y ω at hM_eq
      have hτ_coe : (((τα ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τα ω := coe_untopD_eq hω_fin
      rw [← hτ_coe,
        levelPassageTime_le_iff_le_processRunningMax (X := fun t ω' ↦ x₀ + W t ω')
          (hB_cont ω) ((τα ω).untopD 0) m, hM_eq]
      exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hα0.le, fun h ↦ le_of_mul_le_mul_left h hα0⟩
    rw [measureReal_congr hcongr,
      hW.probReal_levelPassageTime_le_azemaYorStoppingTime hcont h0 hx₀ hα hm]
    congr 1; dsimp [m]; field_simp [hα0.ne']

/-- **Pareto law of the stopped running maximum**: `M_{τ_α}` has law
`paretoMeasure x₀ (α / (α - 1))`. -/
theorem hasLaw_processRunningMax_azemaYorStoppingTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) :
    HasLaw
      (fun ω ↦ processRunningMax (fun u ω' ↦ x₀ + W u ω')
        ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)
      (paretoMeasure x₀ (α / (α - 1))) P := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hscaled := (hW.hasLaw_azemaYorTerminal hcont h0 hx₀ hα).const_mul_paretoMeasure
    (div_pos hx₀ hα0) (div_pos hα0 (sub_pos.mpr hα)) hα0
  rw [mul_div_cancel₀ _ hα0.ne'] at hscaled
  exact hscaled.congr <| (hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα.le).mono
    fun ω hω ↦ processRunningMax_azemaYorStoppingTime_eq (hcont ω) (h0 ω) hx₀ hα.le hω

end HarmonicProof

end TauCeti.Probability.IsFilteredPreBrownianReal

end
