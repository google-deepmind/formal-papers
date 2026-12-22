module

public import PaperLib.Probability.LevyProcess.SkorokhodReflection
public import PaperLib.Probability.LevyProcess.TwoSidedSkorokhod
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import TauCeti.Probability.Process.Progressive

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Canonical Two-Sided Skorokhod Regulators, Solution Problem, and Adaptedness

This module develops the Jordan regulator decomposition `(L, U)` of the Kruk–Lehoczky–Ramanan–Shreve
two-sided Skorokhod shift on `[a, b]`, Tanaka-type existence and uniqueness for
`IsTwoSidedSkorokhodSolution`, raw-filtration strong adaptedness for pathwise continuous
processes, and nontrivial / sharpness witnesses, formalized under standard Lean axioms.

## Main declarations

* Jordan regulators and Stieltjes complementarity: `twoSidedSkorokhodLower`,
  `twoSidedSkorokhodUpper`, `twoSidedSkorokhodLower_def`, `twoSidedSkorokhodLower_apply`,
  `twoSidedSkorokhodUpper_def`, `twoSidedSkorokhodUpper_apply`,
  `twoSidedSkorokhodUpper_sub_lower`, `twoSidedSkorokhodLower_zero`,
  `twoSidedSkorokhodUpper_zero`, `twoSidedSkorokhodLower_eq_of_eqOn`,
  `twoSidedSkorokhodUpper_eq_of_eqOn`, `monotoneOn_twoSidedSkorokhodLower`,
  `monotoneOn_twoSidedSkorokhodUpper`, `continuousOn_twoSidedSkorokhodLower`,
  `continuousOn_twoSidedSkorokhodUpper`,
  `stieltjesProcessIntegral_eq_setIntegral_stieltjesFunction`,
  `stieltjesFunction_measure_restrict_Ioc_eq`.
* Canonical two-sided Skorokhod problem: `IsTwoSidedSkorokhodSolution`,
  `isTwoSidedSkorokhodSolution_iff`, `isTwoSidedSkorokhodSolution_twoSidedSkorokhodReflect`,
  `eqOn_reflect_of_isTwoSidedSkorokhodSolution`, `eqOn_of_isTwoSidedSkorokhodSolution`.
* Raw-filtration strong adaptedness: `stronglyAdapted_twoSidedSkorokhodShift`,
  `stronglyAdapted_twoSidedSkorokhodReflect`, `stronglyAdapted_twoSidedSkorokhodLower`,
  `stronglyAdapted_twoSidedSkorokhodUpper`.
* Witnesses: `exists_twoSidedSkorokhod_bothBarriers_witness`,
  `exists_twoSidedSkorokhodReflect_sharp_lipschitz_witness`,
  `exists_nonUnique_isTwoSidedSkorokhodSolution_eq_endpoints`.

## References

* Bowen Xie, Yijin Gao, *Joint Pricing and Innovation Control in Regulated Recycling-Rate
  Diffusion*, arXiv:2604.01402 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Canonical Jordan Regulators and Stieltjes Bridges -/

section JordanRegulators

/-- Lower-barrier Skorokhod regulator `L(t)` on `[a, b]` obtained from the Jordan total-variation
decomposition of `twoSidedSkorokhodShift a b x`, with initial clamping `max (a - x 0) 0`. -/
def twoSidedSkorokhodLower (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (a - x 0) 0 +
    ((eVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 t)).toReal -
      (twoSidedSkorokhodShift a b x t - twoSidedSkorokhodShift a b x 0)) / 2

/-- Upper-barrier Skorokhod regulator `U(t)` on `[a, b]` obtained from the Jordan total-variation
decomposition of `twoSidedSkorokhodShift a b x`, with initial clamping `max (x 0 - b) 0`. -/
def twoSidedSkorokhodUpper (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (x 0 - b) 0 +
    ((eVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 t)).toReal +
      (twoSidedSkorokhodShift a b x t - twoSidedSkorokhodShift a b x 0)) / 2

/-- Function-level definitional identity for `twoSidedSkorokhodLower`. -/
lemma twoSidedSkorokhodLower_def (a b : ℝ) (x : ℝ → ℝ) :
    twoSidedSkorokhodLower a b x = fun t ↦ max (a - x 0) 0 +
      ((eVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 t)).toReal -
        (twoSidedSkorokhodShift a b x t - twoSidedSkorokhodShift a b x 0)) / 2 := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodLower`. -/
@[simp, grind =]
lemma twoSidedSkorokhodLower_apply (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodLower a b x t = max (a - x 0) 0 +
      ((eVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 t)).toReal -
        (twoSidedSkorokhodShift a b x t - twoSidedSkorokhodShift a b x 0)) / 2 := rfl

/-- Function-level definitional identity for `twoSidedSkorokhodUpper`. -/
lemma twoSidedSkorokhodUpper_def (a b : ℝ) (x : ℝ → ℝ) :
    twoSidedSkorokhodUpper a b x = fun t ↦ max (x 0 - b) 0 +
      ((eVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 t)).toReal +
        (twoSidedSkorokhodShift a b x t - twoSidedSkorokhodShift a b x 0)) / 2 := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodUpper`. -/
@[simp, grind =]
lemma twoSidedSkorokhodUpper_apply (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodUpper a b x t = max (x 0 - b) 0 +
      ((eVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 t)).toReal +
        (twoSidedSkorokhodShift a b x t - twoSidedSkorokhodShift a b x 0)) / 2 := rfl

/-- Regulator reconstruction `U(t) - L(t) = Ξ(t)` whenever `a ≤ b`. -/
theorem twoSidedSkorokhodUpper_sub_lower {a b : ℝ} (hab : a ≤ b) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodUpper a b x t - twoSidedSkorokhodLower a b x t =
      twoSidedSkorokhodShift a b x t := by
  have h0 := twoSidedSkorokhodShift_zero_eq hab x
  have hdiff : max (x 0 - b) 0 - max (a - x 0) 0 = twoSidedSkorokhodShift a b x 0 := by
    rw [h0]
    rcases le_total (x 0) a with hxa | hax
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (hxa.trans hab), max_eq_left hxa]; ring
    · rcases le_total (x 0) b with hxb | hbx
      · rw [max_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_left hxb, max_eq_right hax]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith),
          min_eq_right hbx, max_eq_right hab]; ring
  rw [twoSidedSkorokhodUpper_apply, twoSidedSkorokhodLower_apply]
  linarith

/-- At `t = 0`, `twoSidedSkorokhodLower a b x 0 = 0` when `x 0 ∈ Icc a b`. -/
@[grind =]
theorem twoSidedSkorokhodLower_zero {a b : ℝ} {x : ℝ → ℝ} (hx0 : x 0 ∈ Icc a b) :
    twoSidedSkorokhodLower a b x 0 = 0 := by
  rw [twoSidedSkorokhodLower_apply, Set.Icc_self,
    eVariationOn.subsingleton _ subsingleton_singleton]
  simp [max_eq_right (sub_nonpos.mpr hx0.1)]

/-- At `t = 0`, `twoSidedSkorokhodUpper a b x 0 = 0` when `x 0 ∈ Icc a b`. -/
@[grind =]
theorem twoSidedSkorokhodUpper_zero {a b : ℝ} {x : ℝ → ℝ} (hx0 : x 0 ∈ Icc a b) :
    twoSidedSkorokhodUpper a b x 0 = 0 := by
  rw [twoSidedSkorokhodUpper_apply, Set.Icc_self,
    eVariationOn.subsingleton _ subsingleton_singleton]
  simp [max_eq_right (sub_nonpos.mpr hx0.2)]

/-- Causality of `twoSidedSkorokhodLower`: agreement on `[0, t]` gives identical lower regulator. -/
theorem twoSidedSkorokhodLower_eq_of_eqOn (a b : ℝ) {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (heq : EqOn x₁ x₂ (Icc 0 t)) :
    twoSidedSkorokhodLower a b x₁ t = twoSidedSkorokhodLower a b x₂ t := by
  have h0 : x₁ 0 = x₂ 0 := heq (left_mem_Icc.mpr ht)
  have hs_eq : EqOn (twoSidedSkorokhodShift a b x₁) (twoSidedSkorokhodShift a b x₂) (Icc 0 t) :=
    fun s hs ↦ twoSidedSkorokhodShift_eq_of_eqOn a b (heq.mono (Icc_subset_Icc_right hs.2))
  rw [twoSidedSkorokhodLower_apply, twoSidedSkorokhodLower_apply, h0, eVariationOn.congr hs_eq,
    hs_eq (right_mem_Icc.mpr ht), hs_eq (left_mem_Icc.mpr ht)]

/-- Causality of `twoSidedSkorokhodUpper`: agreement on `[0, t]` gives identical upper regulator. -/
theorem twoSidedSkorokhodUpper_eq_of_eqOn (a b : ℝ) {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (heq : EqOn x₁ x₂ (Icc 0 t)) :
    twoSidedSkorokhodUpper a b x₁ t = twoSidedSkorokhodUpper a b x₂ t := by
  have h0 : x₁ 0 = x₂ 0 := heq (left_mem_Icc.mpr ht)
  have hs_eq : EqOn (twoSidedSkorokhodShift a b x₁) (twoSidedSkorokhodShift a b x₂) (Icc 0 t) :=
    fun s hs ↦ twoSidedSkorokhodShift_eq_of_eqOn a b (heq.mono (Icc_subset_Icc_right hs.2))
  rw [twoSidedSkorokhodUpper_apply, twoSidedSkorokhodUpper_apply, h0, eVariationOn.congr hs_eq,
    hs_eq (right_mem_Icc.mpr ht), hs_eq (left_mem_Icc.mpr ht)]

private lemma eVariationOn_Icc_sub_eq {f : ℝ → ℝ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂)
    (hbv : BoundedVariationOn f (Icc 0 s₂)) :
    (eVariationOn f (Icc 0 s₂)).toReal - (eVariationOn f (Icc 0 s₁)).toReal =
      (eVariationOn f (Icc s₁ s₂)).toReal := by
  have hsplit := eVariationOn.Icc_add_Icc f (s := Icc 0 s₂) hs₁ h12 ⟨hs₁, h12⟩
  rw [inter_eq_right.mpr (Icc_subset_Icc_right h12),
    inter_eq_right.mpr (Icc_subset_Icc_left hs₁), inter_self] at hsplit
  have h1_lt : eVariationOn f (Icc 0 s₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hbv (eVariationOn.mono f (Icc_subset_Icc_right h12))
  have h2_lt : eVariationOn f (Icc s₁ s₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hbv (eVariationOn.mono f (Icc_subset_Icc_left hs₁))
  rw [← hsplit, ENNReal.toReal_add h1_lt h2_lt]
  ring

/-- Monotonicity of `twoSidedSkorokhodLower a b x` on `[0, T]` when `a < b` and `x` is
continuous on `[0, T]`. -/
theorem monotoneOn_twoSidedSkorokhodLower {a b : ℝ} (hab : a < b) {x : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) :
    MonotoneOn (twoSidedSkorokhodLower a b x) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂
  have hbv := boundedVariationOn_twoSidedSkorokhodShift hab ht₂.1
    (hx.mono (Icc_subset_Icc_right ht₂.2))
  have hv_eq := eVariationOn_Icc_sub_eq ht₁.1 h₁₂ hbv
  have hdist := (hbv.mono (Icc_subset_Icc_left ht₁.1)).dist_le
    (left_mem_Icc.mpr h₁₂) (right_mem_Icc.mpr h₁₂)
  rw [Real.dist_eq, abs_sub_comm] at hdist
  have hle : twoSidedSkorokhodShift a b x t₂ - twoSidedSkorokhodShift a b x t₁ ≤
      (eVariationOn (twoSidedSkorokhodShift a b x) (Icc t₁ t₂)).toReal :=
    (le_abs_self _).trans hdist
  rw [twoSidedSkorokhodLower_apply, twoSidedSkorokhodLower_apply]; linarith

/-- Monotonicity of `twoSidedSkorokhodUpper a b x` on `[0, T]` when `a < b` and `x` is
continuous on `[0, T]`. -/
theorem monotoneOn_twoSidedSkorokhodUpper {a b : ℝ} (hab : a < b) {x : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) :
    MonotoneOn (twoSidedSkorokhodUpper a b x) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂
  have hbv := boundedVariationOn_twoSidedSkorokhodShift hab ht₂.1
    (hx.mono (Icc_subset_Icc_right ht₂.2))
  have hv_eq := eVariationOn_Icc_sub_eq ht₁.1 h₁₂ hbv
  have hdist := (hbv.mono (Icc_subset_Icc_left ht₁.1)).dist_le
    (left_mem_Icc.mpr h₁₂) (right_mem_Icc.mpr h₁₂)
  rw [Real.dist_eq] at hdist
  have hle : -(twoSidedSkorokhodShift a b x t₂ - twoSidedSkorokhodShift a b x t₁) ≤
      (eVariationOn (twoSidedSkorokhodShift a b x) (Icc t₁ t₂)).toReal :=
    (le_abs_self _).trans (by rwa [show twoSidedSkorokhodShift a b x t₁ -
      twoSidedSkorokhodShift a b x t₂ = -(twoSidedSkorokhodShift a b x t₂ -
      twoSidedSkorokhodShift a b x t₁) by ring] at hdist)
  rw [twoSidedSkorokhodUpper_apply, twoSidedSkorokhodUpper_apply]; linarith

private lemma continuousOn_eVariationOn_Icc_right {f : ℝ → ℝ} {T : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_bv : BoundedVariationOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ (eVariationOn f (Icc 0 t)).toReal) (Icc 0 T) := by
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hleft := hf_bv.tendsto_eVariationOn_Icc_zero_left ((hf_cont t₀ ht₀).mono inter_subset_left)
  have hright := hf_bv.tendsto_eVariationOn_Icc_zero_right ((hf_cont t₀ ht₀).mono inter_subset_left)
  have hlim_l := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hleft
  have hlim_r := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hright
  rw [ENNReal.toReal_zero, Metric.tendsto_nhdsWithin_nhds] at hlim_l hlim_r
  obtain ⟨δ₁, hδ₁, hl⟩ := hlim_l ε hε; obtain ⟨δ₂, hδ₂, hr⟩ := hlim_r ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t t₀ with hle | hle
  · have hv := eVariationOn_Icc_sub_eq ht.1 hle (hf_bv.mono (Icc_subset_Icc_right ht₀.2))
    have hl' := hl ht (lt_of_lt_of_le hdist (min_le_left _ _))
    dsimp only [Function.comp_apply] at hl'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
      inter_eq_right.mpr (Icc_subset_Icc ht.1 ht₀.2)] at hl'
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (ne_top_of_le_ne_top hf_bv
      (eVariationOn.mono f (Icc_subset_Icc_right ht₀.2)))
      (eVariationOn.mono f (Icc_subset_Icc_right hle)))), hv]; exact hl'
  · have hv := eVariationOn_Icc_sub_eq ht₀.1 hle (hf_bv.mono (Icc_subset_Icc_right ht.2))
    have hr' := hr ht (lt_of_lt_of_le hdist (min_le_right _ _))
    dsimp only [Function.comp_apply] at hr'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
      inter_eq_right.mpr (Icc_subset_Icc ht₀.1 ht.2)] at hr'
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (ne_top_of_le_ne_top hf_bv
      (eVariationOn.mono f (Icc_subset_Icc_right ht.2)))
      (eVariationOn.mono f (Icc_subset_Icc_right hle)))), hv]; exact hr'

/-- Continuity of `twoSidedSkorokhodLower a b x` on `[0, T]` when `a < b` and `x` is
continuous on `[0, T]`. -/
theorem continuousOn_twoSidedSkorokhodLower {a b : ℝ} (hab : a < b) {x : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (twoSidedSkorokhodLower a b x) (Icc 0 T) := by
  have hcs := continuousOn_twoSidedSkorokhodShift a b hab.le hx
  have hcv := continuousOn_eVariationOn_Icc_right hcs
    (boundedVariationOn_twoSidedSkorokhodShift hab hT hx)
  rw [twoSidedSkorokhodLower_def]
  exact continuousOn_const.add ((hcv.sub (hcs.sub continuousOn_const)).div_const 2)

/-- Continuity of `twoSidedSkorokhodUpper a b x` on `[0, T]` when `a < b` and `x` is
continuous on `[0, T]`. -/
theorem continuousOn_twoSidedSkorokhodUpper {a b : ℝ} (hab : a < b) {x : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (twoSidedSkorokhodUpper a b x) (Icc 0 T) := by
  have hcs := continuousOn_twoSidedSkorokhodShift a b hab.le hx
  have hcv := continuousOn_eVariationOn_Icc_right hcs
    (boundedVariationOn_twoSidedSkorokhodShift hab hT hx)
  rw [twoSidedSkorokhodUpper_def]
  exact continuousOn_const.add ((hcv.add (hcs.sub continuousOn_const)).div_const 2)

private def dyadicPart (T : ℝ≥0) (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 :=
  ⟨uniformGrid (T : ℝ) m i, by rw [uniformGrid_apply]; positivity⟩

private lemma dyadicPart_mono (T : ℝ≥0) (m : ℕ) : Monotone (dyadicPart T m) := fun _ _ hij ↦
  NNReal.coe_le_coe.mp (monotone_uniformGrid T.coe_nonneg m hij)

private lemma dyadicPart_zero (T : ℝ≥0) (m : ℕ) : dyadicPart T m 0 = 0 :=
  NNReal.eq (uniformGrid_zero_index (T : ℝ) m)

private lemma dyadicPart_last (T : ℝ≥0) (m : ℕ) : dyadicPart T m (Fin.last (2 ^ m)) = T :=
  NNReal.eq (uniformGrid_last (T : ℝ) m)

private lemma dyadicPart_le (T : ℝ≥0) (m : ℕ) (j : Fin (2 ^ m + 1)) :
    (dyadicPart T m j : ℝ) ≤ (T : ℝ) := by
  simpa [dyadicPart_last] using NNReal.coe_le_coe.mpr (dyadicPart_mono T m (Fin.le_last j))

private lemma dyadicPart_mesh (T : ℝ≥0) (m : ℕ) (i : Fin (2 ^ m)) :
    (dyadicPart T m i.succ : ℝ) - dyadicPart T m i.castSucc ≤ (T : ℝ) * (1 / 2 : ℝ) ^ m := by
  change uniformGrid (T : ℝ) m i.succ - uniformGrid (T : ℝ) m i.castSucc ≤ _
  rw [uniformGrid_succ_sub_castSucc, one_div_pow]; exact le_of_eq (by ring)

private lemma dyadicPart_tendsto (T : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (T : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (T : ℝ)

private def dyadicStepFn (T : ℝ≥0) (h : ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ i : Fin (2 ^ m), (Ioc (dyadicPart T m i.castSucc : ℝ) (dyadicPart T m i.succ : ℝ)).indicator
    (fun _ ↦ h (dyadicPart T m i.castSucc : ℝ)) s

private lemma dyadicStepFn_unique (T : ℝ≥0) (m : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 (T : ℝ)) :
    ∃! i₀ : Fin (2 ^ m),
      s ∈ Ioc (dyadicPart T m i₀.castSucc : ℝ) (dyadicPart T m i₀.succ : ℝ) := by
  have hs0 : (dyadicPart T m 0 : ℝ) < s := by simpa [dyadicPart_zero] using hs.1
  have hsT : s ≤ (dyadicPart T m (Fin.last (2 ^ m)) : ℝ) := by
    simpa [dyadicPart_last] using hs.2
  have hex : ∃ i : Fin (2 ^ m),
      s ∈ Ioc (dyadicPart T m i.castSucc : ℝ) (dyadicPart T m i.succ : ℝ) := by
    by_contra hnone; push Not at hnone
    have hlt : ∀ j : ℕ, (hj : j ≤ 2 ^ m) →
        (dyadicPart T m ⟨j, Nat.lt_succ_of_le hj⟩ : ℝ) < s := fun j ↦ by
      induction j with
      | zero => intro _; exact hs0
      | succ j ih =>
        intro hj; exact lt_of_not_ge fun hge ↦ hnone ⟨j, hj⟩ ⟨ih (Nat.le_of_succ_le hj), hge⟩
    exact not_lt_of_ge hsT (hlt (2 ^ m) le_rfl)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [NNReal.coe_le_coe.mpr (dyadicPart_mono T m (show i.succ ≤ i₀.castSucc from hlt)),
      hi.2, hi₀.1]
  · linarith [NNReal.coe_le_coe.mpr (dyadicPart_mono T m (show i₀.succ ≤ i.castSucc from hgt)),
      hi₀.2, hi.1]

private lemma dyadicStepFn_eq {T : ℝ≥0} {h : ℝ → ℝ} {m : ℕ} {s : ℝ} {i₀ : Fin (2 ^ m)}
    (hi₀ : s ∈ Ioc (dyadicPart T m i₀.castSucc : ℝ) (dyadicPart T m i₀.succ : ℝ)) :
    dyadicStepFn T h m s = h (dyadicPart T m i₀.castSucc : ℝ) := by
  have hs : s ∈ Ioc 0 (T : ℝ) :=
    ⟨(dyadicPart T m i₀.castSucc).coe_nonneg.trans_lt hi₀.1,
      hi₀.2.trans (dyadicPart_le T m i₀.succ)⟩
  dsimp only [dyadicStepFn]
  rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem
      (fun hi ↦ hne ((dyadicStepFn_unique T m hs).unique hi hi₀)) _)
    (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hi₀]

/-- Identification of `stieltjesProcessIntegral Y A T ω` with the Lebesgue–Stieltjes integral
against any `FA : StieltjesFunction ℝ` matching a continuous monotone path `A · ω` on `[0, T]`. -/
theorem stieltjesProcessIntegral_eq_setIntegral_stieltjesFunction {Ω : Type*}
    {Y A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} {FA : StieltjesFunction ℝ}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 T))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hA_mono : MonotoneOn (fun s ↦ A s ω) (Icc 0 T))
    (hFA : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), FA s = A s.toNNReal ω) :
    stieltjesProcessIntegral Y A T ω =
      ∫ s in Ioc 0 (T : ℝ), Y s.toNNReal ω ∂FA.measure := by
  have hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T) :=
    hA_mono.boundedVariationOn (C := max |A 0 ω| |A T ω|) fun s hs ↦
      abs_le.mpr ⟨(neg_abs_le (A 0 ω)).trans (hA_mono ⟨le_rfl, zero_le⟩ hs hs.1)
        |>.trans' (by linarith [le_max_left |A 0 ω| |A T ω|]),
        (hA_mono hs ⟨zero_le, le_rfl⟩ hs.2).trans ((le_abs_self (A T ω)).trans (le_max_right _ _))⟩
  have hYr_cont : ContinuousOn (fun s : ℝ ↦ Y s.toNNReal ω) (Icc 0 (T : ℝ)) :=
    hY.comp continuous_real_toNNReal.continuousOn fun _ hr ↦
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hlim_spi : Tendsto (fun m ↦ ∑ i : Fin (2 ^ m),
      Y (dyadicPart T m i.castSucc) ω *
        (A (dyadicPart T m i.succ) ω - A (dyadicPart T m i.castSucc) ω))
      atTop (𝓝 (stieltjesProcessIntegral Y A T ω)) :=
    (tendsto_leftItoSum_stieltjesProcessIntegral hY hA_cont hA_bv
      (dyadicPart_mono T) (dyadicPart_zero T) (dyadicPart_last T) (dyadicPart_mesh T)
      (dyadicPart_tendsto T)).congr fun m ↦ by simp only [leftItoSum_def]
  let h : ℝ → ℝ := fun s ↦ Y s.toNNReal ω
  have hφ_int (m : ℕ) : ∫ s in Ioc 0 (T : ℝ), dyadicStepFn T h m s ∂FA.measure =
      ∑ i : Fin (2 ^ m), Y (dyadicPart T m i.castSucc) ω *
        (A (dyadicPart T m i.succ) ω - A (dyadicPart T m i.castSucc) ω) := by
    change ∫ s in Ioc 0 (T : ℝ), (∑ i : Fin (2 ^ m),
      (Ioc (dyadicPart T m i.castSucc : ℝ) (dyadicPart T m i.succ : ℝ)).indicator
        (fun _ ↦ h (dyadicPart T m i.castSucc : ℝ)) s) ∂FA.measure = _
    rw [integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : Ioc (dyadicPart T m i.castSucc : ℝ) (dyadicPart T m i.succ : ℝ) ⊆
          Ioc 0 (T : ℝ) := fun s hs ↦
        ⟨(dyadicPart T m i.castSucc).coe_nonneg.trans_lt hs.1,
          hs.2.trans (dyadicPart_le T m i.succ)⟩
      have hle_i : dyadicPart T m i.castSucc ≤ dyadicPart T m i.succ :=
        dyadicPart_mono T m (Fin.castSucc_le_succ i)
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul, mul_comm,
        Measure.real, StieltjesFunction.measure_Ioc,
        hFA _ ⟨(dyadicPart T m i.succ).coe_nonneg, dyadicPart_le T m i.succ⟩,
        hFA _ ⟨(dyadicPart T m i.castSucc).coe_nonneg, dyadicPart_le T m i.castSucc⟩,
        Real.toNNReal_coe, Real.toNNReal_coe,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hA_mono ⟨zero_le, le_trans hle_i
          (by exact_mod_cast dyadicPart_le T m i.succ)⟩
          ⟨zero_le, by exact_mod_cast dyadicPart_le T m i.succ⟩ hle_i))]
      simp [h]
    · have hfin_i : (FA.measure.restrict (Ioc 0 (T : ℝ)))
          (Ioc (dyadicPart T m i.castSucc : ℝ) (dyadicPart T m i.succ : ℝ)) ≠ ⊤ :=
        (lt_of_le_of_lt (Measure.restrict_apply_le _ _)
          (by simp [StieltjesFunction.measure_Ioc])).ne
      exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := hfin_i))
  have hfin : IsFiniteMeasure (FA.measure.restrict (Ioc 0 (T : ℝ))) :=
    ⟨by simp [StieltjesFunction.measure_Ioc]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYr_cont
  have hstep_bd (m : ℕ) (s : ℝ) : |dyadicStepFn T h m s| ≤ max M 0 := by
    by_cases hs : s ∈ Ioc 0 (T : ℝ)
    · obtain ⟨i₀, hi₀, _⟩ := dyadicStepFn_unique T m hs
      rw [dyadicStepFn_eq hi₀]
      have hM_mem := hM _ ⟨(dyadicPart T m i₀.castSucc).coe_nonneg, dyadicPart_le T m i₀.castSucc⟩
      rw [Real.norm_eq_abs, Real.toNNReal_coe] at hM_mem
      change |h (dyadicPart T m i₀.castSucc : ℝ)| ≤ max M 0
      dsimp only [h]
      rw [Real.toNNReal_coe]
      exact hM_mem.trans (le_max_left _ _)
    · have hz : dyadicStepFn T h m s = 0 := Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
        (fun (hi : s ∈ Ioc (dyadicPart T m i.castSucc : ℝ) (dyadicPart T m i.succ : ℝ)) ↦
          hs ⟨(dyadicPart T m i.castSucc).coe_nonneg.trans_lt hi.1,
            hi.2.trans (dyadicPart_le T m i.succ)⟩) _
      rw [hz, abs_zero]; exact le_max_right _ _
  have hstep_lim {s : ℝ} (hs : s ∈ Ioc 0 (T : ℝ)) :
      Tendsto (fun m ↦ dyadicStepFn T h m s) atTop (𝓝 (h s)) := by
    choose i₀ hi₀ using fun m ↦ (dyadicStepFn_unique T m hs).exists
    have hpt : (fun m ↦ dyadicStepFn T h m s) = fun m ↦ h (dyadicPart T m (i₀ m).castSucc : ℝ) :=
      funext fun m ↦ dyadicStepFn_eq (hi₀ m)
    have hdist : Tendsto (fun m ↦ (dyadicPart T m (i₀ m).castSucc : ℝ)) atTop (𝓝 s) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) (dyadicPart_tendsto T))
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hi₀ m).1.le)]
      exact (sub_le_sub_right (hi₀ m).2 _).trans (dyadicPart_mesh T m (i₀ m))
    rw [hpt]
    exact (hYr_cont s ⟨hs.1.le, hs.2⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist (.of_forall fun m ↦
        ⟨(dyadicPart T m (i₀ m).castSucc).coe_nonneg, dyadicPart_le T m (i₀ m).castSucc⟩))
  have hlim_meas := tendsto_integral_of_dominated_convergence
    (μ := FA.measure.restrict (Ioc 0 (T : ℝ))) (fun _ ↦ max M 0)
    (fun m ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (integrable_const _) (fun m ↦ .of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hstep_bd m s)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ hstep_lim hs))
  exact tendsto_nhds_unique hlim_spi (hlim_meas.congr fun m ↦ hφ_int m)

/-- Two `StieltjesFunction`s agreeing on `[0, T]` induce equal restricted measures on `Ioc 0 T`. -/
theorem stieltjesFunction_measure_restrict_Ioc_eq {F G : StieltjesFunction ℝ} {T : ℝ}
    (hFG : ∀ s ∈ Icc 0 T, F s = G s) :
    F.measure.restrict (Ioc 0 T) = G.measure.restrict (Ioc 0 T) := by
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  rcases le_or_gt (min b T) (max a 0) with hle | hlt
  · have h_emp : Ioc a b ∩ Ioc 0 T = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨ha, hb⟩, h0, hT'⟩; linarith [le_min hb hT', max_lt ha h0]
    rw [h_emp, measure_empty, measure_empty]
  · have hinter : Ioc a b ∩ Ioc 0 T = Ioc (max a 0) (min b T) := by
      ext s; simp only [mem_inter_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨max_lt h1.1 h2.1, le_min h1.2 h2.2⟩, fun ⟨h1, h2⟩ ↦
        ⟨⟨(le_max_left a 0).trans_lt h1, h2.trans (min_le_left b T)⟩,
          ⟨(le_max_right a 0).trans_lt h1, h2.trans (min_le_right b T)⟩⟩⟩
    rw [hinter, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
      hFG _ ⟨le_max_right _ _, hlt.le.trans (min_le_right _ _)⟩,
      hFG _ ⟨(le_max_right a 0).trans hlt.le, min_le_right _ _⟩]

end JordanRegulators

/-! ### 2. Canonical Two-Sided Skorokhod Reflection Problem -/

section SkorokhodProblem

/-- Canonical continuous two-sided Skorokhod reflection problem on `[a, b]` with Stieltjes
complementarity at both barriers. -/
def IsTwoSidedSkorokhodSolution (a b : ℝ) (x Z L U : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, Z t ∈ Icc a b) ∧
  L 0 = 0 ∧ U 0 = 0 ∧
  MonotoneOn L (Ici 0) ∧ MonotoneOn U (Ici 0) ∧
  ContinuousOn L (Ici 0) ∧ ContinuousOn U (Ici 0) ∧
  (∀ t ≥ 0, Z t = x t + L t - U t) ∧
  ∀ T : ℝ, 0 ≤ T →
    (∃ FL : StieltjesFunction ℝ, (∀ s ≥ 0, FL s = L s) ∧
      FL.measure {u ∈ Ioc 0 T | a < Z u} = 0) ∧
    (∃ FU : StieltjesFunction ℝ, (∀ s ≥ 0, FU s = U s) ∧
      FU.measure {u ∈ Ioc 0 T | Z u < b} = 0)

/-- Definitional `↔` characterization of `IsTwoSidedSkorokhodSolution`. -/
@[simp, grind =]
lemma isTwoSidedSkorokhodSolution_iff (a b : ℝ) (x Z L U : ℝ → ℝ) :
    IsTwoSidedSkorokhodSolution a b x Z L U ↔
      (∀ t ≥ 0, Z t ∈ Icc a b) ∧
      L 0 = 0 ∧ U 0 = 0 ∧
      MonotoneOn L (Ici 0) ∧ MonotoneOn U (Ici 0) ∧
      ContinuousOn L (Ici 0) ∧ ContinuousOn U (Ici 0) ∧
      (∀ t ≥ 0, Z t = x t + L t - U t) ∧
      ∀ T : ℝ, 0 ≤ T →
        (∃ FL : StieltjesFunction ℝ, (∀ s ≥ 0, FL s = L s) ∧
          FL.measure {u ∈ Ioc 0 T | a < Z u} = 0) ∧
        (∃ FU : StieltjesFunction ℝ, (∀ s ≥ 0, FU s = U s) ∧
          FU.measure {u ∈ Ioc 0 T | Z u < b} = 0) := Iff.rfl

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (hf : ∀ T ≥ 0, ContinuousOn f (Icc 0 T)) : ContinuousOn f (Ici 0) := by
  intro t₀ ht₀
  have ht₀' : 0 ≤ t₀ := mem_Ici.mp ht₀
  have hmem : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact ((hf (t₀ + 1) (by linarith)) t₀ ⟨ht₀', by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma stieltjes_measure_singleton_zero_of_continuousOn {F : StieltjesFunction ℝ}
    {f : ℝ → ℝ} (hFf : ∀ s ≥ 0, F s = f s) (hf : ContinuousOn f (Ici 0)) {u : ℝ} (hu : 0 < u) :
    F.measure {u} = 0 := by
  have hFc : ContinuousAt F u := by
    have hcat : ContinuousWithinAt f (Ici 0) u := hf u hu.le
    exact (hcat.continuousAt (Ici_mem_nhds hu)).congr (Filter.mem_of_superset (Ioi_mem_nhds hu)
      fun s hs ↦ (hFf s hs.le).symm)
  have hlim : Function.leftLim F u = F u :=
    leftLim_eq_of_tendsto (hFc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [StieltjesFunction.measure_singleton, hlim, sub_self, ENNReal.ofReal_zero]

private lemma stieltjes_measure_null_of_locally_const {F : StieltjesFunction ℝ}
    {f : ℝ → ℝ} (hFf : ∀ s ≥ 0, F s = f s) (hf : ContinuousOn f (Ici 0))
    {T : ℝ} (hT : 0 < T) (P : ℝ → Prop)
    (hopen : ∀ u ∈ Ioo 0 T, P u → ∃ δ > 0, ∀ v ∈ Icc 0 T, dist v u < δ → P v)
    (hconst : ∀ q₁ q₂ : ℚ, (0 : ℝ) < q₁ → (q₁ : ℝ) ≤ q₂ → (q₂ : ℝ) ≤ T →
      (∀ v ∈ Icc (q₁ : ℝ) (q₂ : ℝ), P v) → f q₂ = f q₁) :
    F.measure {u ∈ Ioc 0 T | P u} = 0 := by
  classical
  let Sq : ℚ × ℚ → Set ℝ := fun p ↦
    if (0 : ℝ) < p.1 ∧ (p.1 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ T ∧
        ∀ v ∈ Icc (p.1 : ℝ) (p.2 : ℝ), P v then Icc (p.1 : ℝ) (p.2 : ℝ) else ∅
  have hsub : {u ∈ Ioc 0 T | P u} ⊆ {T} ∪ ⋃ p : ℚ × ℚ, Sq p := by
    intro u hu
    rcases eq_or_lt_of_le hu.1.2 with rfl | huT
    · exact Or.inl rfl
    · obtain ⟨δ, hδ, hPδ⟩ := hopen u ⟨hu.1.1, huT⟩ hu.2
      obtain ⟨q₁, hq1_l, hq1_u⟩ := exists_rat_btwn (max_lt hu.1.1 (by linarith : u - δ / 2 < u))
      obtain ⟨q₂, hq2_l, hq2_u⟩ := exists_rat_btwn
        (lt_min huT (by linarith : u < u + δ / 2))
      have hcond : (0 : ℝ) < q₁ ∧ (q₁ : ℝ) ≤ q₂ ∧ (q₂ : ℝ) ≤ T ∧
          ∀ v ∈ Icc (q₁ : ℝ) (q₂ : ℝ), P v := by
        refine ⟨(le_max_left _ _).trans_lt hq1_l, (hq1_u.trans hq2_l).le,
          (hq2_u.trans_le (min_le_left _ _)).le, fun v hv ↦ hPδ v
            ⟨((le_max_left _ _).trans hq1_l.le).trans hv.1,
              hv.2.trans (hq2_u.trans_le (min_le_left _ _)).le⟩ ?_⟩
        rw [Real.dist_eq, abs_lt]
        have h1 : u - δ / 2 < q₁ := (le_max_right _ _).trans_lt hq1_l
        have h2 : (q₂ : ℝ) < u + δ / 2 := hq2_u.trans_le (min_le_right _ _)
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      refine Or.inr (mem_iUnion.mpr ⟨(q₁, q₂), ?_⟩)
      dsimp only [Sq]; split_ifs; exact ⟨hq1_u.le, hq2_l.le⟩
  refine measure_mono_null hsub (measure_union_null
    (stieltjes_measure_singleton_zero_of_continuousOn hFf hf hT) (measure_iUnion_null fun p ↦ ?_))
  dsimp only [Sq]; split_ifs with hc
  · obtain ⟨hp1_pos, hp12, hp2T, hP⟩ := hc
    have hIcc_eq : Icc (p.1 : ℝ) (p.2 : ℝ) = {(p.1 : ℝ)} ∪ Ioc (p.1 : ℝ) (p.2 : ℝ) := by
      ext v; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr ⟨h, h2⟩), by
        rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, hp12⟩
        · exact ⟨h1.le, h2⟩⟩
    rw [hIcc_eq]
    refine measure_union_null (stieltjes_measure_singleton_zero_of_continuousOn hFf hf hp1_pos) ?_
    rw [StieltjesFunction.measure_Ioc, hFf _ (hp1_pos.le.trans hp12), hFf _ hp1_pos.le,
      hconst p.1 p.2 hp1_pos hp12 hp2T hP, sub_self, ENNReal.ofReal_zero]
  · simp

/-- Existence for `IsTwoSidedSkorokhodSolution` for every `a < b` and continuous path `x` on
`[0, ∞)` with `x 0 ∈ [a, b]`. -/
theorem isTwoSidedSkorokhodSolution_twoSidedSkorokhodReflect {a b : ℝ} (hab : a < b) {x : ℝ → ℝ}
    (hx0 : x 0 ∈ Icc a b) (hx : ContinuousOn x (Ici 0)) :
    IsTwoSidedSkorokhodSolution a b x
      (twoSidedSkorokhodReflect a b x)
      (twoSidedSkorokhodLower a b x)
      (twoSidedSkorokhodUpper a b x) := by
  let Z := twoSidedSkorokhodReflect a b x
  let L := twoSidedSkorokhodLower a b x
  let U := twoSidedSkorokhodUpper a b x
  have hZ_mem (t : ℝ) (ht : 0 ≤ t) : Z t ∈ Icc a b :=
    twoSidedSkorokhodReflect_mem_Icc hab.le ht
      (isCompact_Icc.image_of_continuousOn (hx.mono Icc_subset_Ici_self)).isBounded
  have hL0 : L 0 = 0 := twoSidedSkorokhodLower_zero hx0
  have hU0 : U 0 = 0 := twoSidedSkorokhodUpper_zero hx0
  have hLm : MonotoneOn L (Ici 0) := fun s hs t ht hst ↦
    monotoneOn_twoSidedSkorokhodLower hab (hx.mono Icc_subset_Ici_self)
      ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst
  have hUm : MonotoneOn U (Ici 0) := fun s hs t ht hst ↦
    monotoneOn_twoSidedSkorokhodUpper hab (hx.mono Icc_subset_Ici_self)
      ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst
  have hLc : ContinuousOn L (Ici 0) := continuousOn_Ici_of_Icc fun T hT ↦
    continuousOn_twoSidedSkorokhodLower hab hT (hx.mono Icc_subset_Ici_self)
  have hUc : ContinuousOn U (Ici 0) := continuousOn_Ici_of_Icc fun T hT ↦
    continuousOn_twoSidedSkorokhodUpper hab hT (hx.mono Icc_subset_Ici_self)
  have hdecomp (t : ℝ) (_ : 0 ≤ t) : Z t = x t + L t - U t := by
    have hsub := twoSidedSkorokhodUpper_sub_lower hab.le x t
    change twoSidedSkorokhodReflect a b x t = x t + L t - U t
    rw [twoSidedSkorokhodReflect_apply]; linarith
  let FL := stieltjesOfNonnegMono L hL0 hLm fun t ht ↦ (hLc t ht).mono (Ici_subset_Ici.mpr ht)
  let FU := stieltjesOfNonnegMono U hU0 hUm fun t ht ↦ (hUc t ht).mono (Ici_subset_Ici.mpr ht)
  refine ⟨hZ_mem, hL0, hU0, hLm, hUm, hLc, hUc, hdecomp, fun T hT ↦ ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact ⟨⟨FL, fun _ hs ↦ stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs, by simp⟩,
      ⟨FU, fun _ hs ↦ stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs, by simp⟩⟩
  · have hZ_cont : ContinuousOn Z (Icc 0 T) :=
      continuousOn_twoSidedSkorokhodReflect a b hab.le (hx.mono Icc_subset_Ici_self)
    have hFL_eq (s : ℝ) (hs : 0 ≤ s) : FL s = L s := stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs
    have hFU_eq (s : ℝ) (hs : 0 ≤ s) : FU s = U s := stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs
    have hL_flat : FL.measure {u ∈ Ioc 0 T | a < Z u} = 0 := by
      refine stieltjes_measure_null_of_locally_const hFL_eq hLc hT_pos (fun u ↦ a < Z u)
        (fun u hu hZu ↦ ?_) (fun q₁ q₂ hq1 hq12 _ hgt ↦ ?_)
      · obtain ⟨δ, hδ, hZδ⟩ := Metric.continuousWithinAt_iff.mp
          (hZ_cont u ⟨hu.1.le, hu.2.le⟩) (Z u - a) (sub_pos.mpr hZu)
        exact ⟨δ, hδ, fun v hv hdist ↦ by
          have hzv := hZδ hv hdist; rw [Real.dist_eq] at hzv; linarith [(abs_lt.mp hzv).1]⟩
      · have hmono_s := monotoneOn_twoSidedSkorokhodShift_of_gt hab.le hq1.le
          (hx.mono Icc_subset_Ici_self) hgt
        have hbv2 := boundedVariationOn_twoSidedSkorokhodShift hab (hq1.le.trans hq12)
          (hx.mono Icc_subset_Ici_self)
        have hv_diff := eVariationOn_Icc_sub_eq hq1.le hq12 hbv2
        have hv_mono : eVariationOn (twoSidedSkorokhodShift a b x) (Icc (q₁ : ℝ) (q₂ : ℝ)) =
            ENNReal.ofReal
              (twoSidedSkorokhodShift a b x q₂ - twoSidedSkorokhodShift a b x q₁) := by
          simpa only [inter_self] using
            hmono_s.eVariationOn_eq (left_mem_Icc.mpr hq12) (right_mem_Icc.mpr hq12)
        have hnn : 0 ≤ twoSidedSkorokhodShift a b x q₂ - twoSidedSkorokhodShift a b x q₁ :=
          sub_nonneg.mpr (hmono_s (left_mem_Icc.mpr hq12) (right_mem_Icc.mpr hq12) hq12)
        rw [hv_mono, ENNReal.toReal_ofReal hnn] at hv_diff
        change twoSidedSkorokhodLower a b x q₂ = twoSidedSkorokhodLower a b x q₁
        rw [twoSidedSkorokhodLower_apply, twoSidedSkorokhodLower_apply]
        linarith
    have hU_flat : FU.measure {u ∈ Ioc 0 T | Z u < b} = 0 := by
      refine stieltjes_measure_null_of_locally_const hFU_eq hUc hT_pos (fun u ↦ Z u < b)
        (fun u hu hZu ↦ ?_) (fun q₁ q₂ hq1 hq12 _ hlt ↦ ?_)
      · obtain ⟨δ, hδ, hZδ⟩ := Metric.continuousWithinAt_iff.mp
          (hZ_cont u ⟨hu.1.le, hu.2.le⟩) (b - Z u) (sub_pos.mpr hZu)
        exact ⟨δ, hδ, fun v hv hdist ↦ by
          have hzv := hZδ hv hdist; rw [Real.dist_eq] at hzv; linarith [(abs_lt.mp hzv).2]⟩
      · have hanti_s := antitoneOn_twoSidedSkorokhodShift_of_lt hab.le hq1.le
          (hx.mono Icc_subset_Ici_self) hlt
        have hbv2 := boundedVariationOn_twoSidedSkorokhodShift hab (hq1.le.trans hq12)
          (hx.mono Icc_subset_Ici_self)
        have hv_diff := eVariationOn_Icc_sub_eq hq1.le hq12 hbv2
        have hv_neg : eVariationOn (fun t ↦ -twoSidedSkorokhodShift a b x t)
              (Icc (q₁ : ℝ) (q₂ : ℝ)) =
            ENNReal.ofReal (-twoSidedSkorokhodShift a b x q₂ -
              (-twoSidedSkorokhodShift a b x q₁)) := by
          simpa only [inter_self] using
            hanti_s.neg.eVariationOn_eq (left_mem_Icc.mpr hq12) (right_mem_Icc.mpr hq12)
        have hv_anti : eVariationOn (twoSidedSkorokhodShift a b x) (Icc (q₁ : ℝ) (q₂ : ℝ)) =
            ENNReal.ofReal
              (twoSidedSkorokhodShift a b x q₁ - twoSidedSkorokhodShift a b x q₂) := by
          rw [← eVariationOn.neg]
          change eVariationOn (fun t ↦ -twoSidedSkorokhodShift a b x t)
              (Icc (q₁ : ℝ) (q₂ : ℝ)) = _
          rw [hv_neg]
          exact congrArg ENNReal.ofReal (by ring)
        have hnn : 0 ≤ twoSidedSkorokhodShift a b x q₁ - twoSidedSkorokhodShift a b x q₂ :=
          sub_nonneg.mpr (hanti_s (left_mem_Icc.mpr hq12) (right_mem_Icc.mpr hq12) hq12)
        rw [hv_anti, ENNReal.toReal_ofReal hnn] at hv_diff
        change twoSidedSkorokhodUpper a b x q₂ = twoSidedSkorokhodUpper a b x q₁
        rw [twoSidedSkorokhodUpper_apply, twoSidedSkorokhodUpper_apply]
        linarith
    exact ⟨⟨FL, hFL_eq, hL_flat⟩, ⟨FU, hFU_eq, hU_flat⟩⟩

private lemma monotoneOn_nnreal_of_Ici {f : ℝ → ℝ} (hm : MonotoneOn f (Ici 0)) (T : ℝ≥0) :
    MonotoneOn (fun s : ℝ≥0 ↦ f s) (Icc 0 T) :=
  fun s _ t _ hst ↦ hm s.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.mpr hst)

private lemma continuousOn_nnreal_of_Ici {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (T : ℝ≥0) :
    ContinuousOn (fun s : ℝ≥0 ↦ f s) (Icc 0 T) :=
  hc.comp NNReal.continuous_coe.continuousOn fun s _ ↦ s.coe_nonneg

private lemma bv_nnreal_of_mono {f : ℝ → ℝ} (hm : MonotoneOn f (Ici 0)) (T : ℝ≥0) :
    BoundedVariationOn (fun s : ℝ≥0 ↦ f s) (Icc 0 T) :=
  (monotoneOn_nnreal_of_Ici hm T).boundedVariationOn (C := max |f 0| |f T|) fun s hs ↦
    abs_le.mpr ⟨(neg_abs_le (f 0)).trans (hm le_rfl s.coe_nonneg s.coe_nonneg) |>.trans'
      (by linarith [le_max_left |f 0| |f T|]),
      (hm s.coe_nonneg T.coe_nonneg hs.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma stieltjesProcessIntegral_nonpos_of_le_const {D P : ℝ≥0 → Unit → ℝ}
    {f : ℝ → ℝ} {T : ℝ≥0} {F : StieltjesFunction ℝ} {Y₁ Y₂ : ℝ → ℝ} {c : ℝ}
    (hDc : ContinuousOn (fun s ↦ D s ()) (Icc 0 T))
    (hFc : ContinuousOn (fun s ↦ P s ()) (Icc 0 T))
    (hFm : MonotoneOn (fun s ↦ P s ()) (Icc 0 T))
    (hF_eq : ∀ s ≥ 0, F s = f s) (hP_eq : ∀ s : ℝ≥0, P s () = f s)
    (hD_eq : ∀ s : ℝ≥0, D s () = Y₁ s - Y₂ s)
    (hnull : F.measure {u ∈ Ioc 0 (T : ℝ) | c < Y₁ u} = 0)
    (hmem : ∀ u ≥ 0, c ≤ Y₂ u) :
    stieltjesProcessIntegral D P T () ≤ 0 := by
  rw [stieltjesProcessIntegral_eq_setIntegral_stieltjesFunction (FA := F) hDc hFc hFm
    fun s hs ↦ by simpa [hP_eq, Real.coe_toNNReal s hs.1] using hF_eq s hs.1]
  have hae : ∀ᵐ s ∂F.measure, s ∈ Ioc 0 (T : ℝ) → Y₁ s ≤ c := by
    rw [ae_iff]; simp_rw [not_imp, not_le]; exact hnull
  refine setIntegral_nonpos_ae measurableSet_Ioc ?_
  filter_upwards [hae] with s hs hs_mem
  have h1 := hs hs_mem
  have h2 := hmem s hs_mem.1.le
  rw [hD_eq, Real.coe_toNNReal s hs_mem.1.le]
  linarith

/-- Tanaka-type uniqueness of the reflected path `Z` for `IsTwoSidedSkorokhodSolution` whenever
`a ≤ b` (including degenerate single-point intervals `a = b`). -/
theorem eqOn_reflect_of_isTwoSidedSkorokhodSolution {a b : ℝ} {x Z₁ L₁ U₁ Z₂ L₂ U₂ : ℝ → ℝ}
    (h1 : IsTwoSidedSkorokhodSolution a b x Z₁ L₁ U₁)
    (h2 : IsTwoSidedSkorokhodSolution a b x Z₂ L₂ U₂) :
    ∀ t ≥ 0, Z₁ t = Z₂ t := by
  rcases h1 with ⟨hZ1_mem, hL1_0, hU1_0, hL1_m, hU1_m, hL1_c, hU1_c, h1_eq, h1_flat⟩
  rcases h2 with ⟨hZ2_mem, hL2_0, hU2_0, hL2_m, hU2_m, hL2_c, hU2_c, h2_eq, h2_flat⟩
  intro t ht
  let T : ℝ≥0 := ⟨t, ht⟩
  let P_L1 : ℝ≥0 → Unit → ℝ := fun s _ ↦ L₁ s
  let P_L2 : ℝ≥0 → Unit → ℝ := fun s _ ↦ L₂ s
  let P_U1 : ℝ≥0 → Unit → ℝ := fun s _ ↦ U₁ s
  let P_U2 : ℝ≥0 → Unit → ℝ := fun s _ ↦ U₂ s
  let D_L : ℝ≥0 → Unit → ℝ := P_L1 - P_L2
  let D_U : ℝ≥0 → Unit → ℝ := P_U1 - P_U2
  let D : ℝ≥0 → Unit → ℝ := D_L - D_U
  have hL1c : ContinuousOn (fun s ↦ P_L1 s ()) (Icc 0 T) := continuousOn_nnreal_of_Ici hL1_c T
  have hL2c : ContinuousOn (fun s ↦ P_L2 s ()) (Icc 0 T) := continuousOn_nnreal_of_Ici hL2_c T
  have hU1c : ContinuousOn (fun s ↦ P_U1 s ()) (Icc 0 T) := continuousOn_nnreal_of_Ici hU1_c T
  have hU2c : ContinuousOn (fun s ↦ P_U2 s ()) (Icc 0 T) := continuousOn_nnreal_of_Ici hU2_c T
  have hL1b : BoundedVariationOn (fun s ↦ P_L1 s ()) (Icc 0 T) := bv_nnreal_of_mono hL1_m T
  have hL2b : BoundedVariationOn (fun s ↦ P_L2 s ()) (Icc 0 T) := bv_nnreal_of_mono hL2_m T
  have hU1b : BoundedVariationOn (fun s ↦ P_U1 s ()) (Icc 0 T) := bv_nnreal_of_mono hU1_m T
  have hU2b : BoundedVariationOn (fun s ↦ P_U2 s ()) (Icc 0 T) := bv_nnreal_of_mono hU2_m T
  have hDc : ContinuousOn (fun s ↦ D s ()) (Icc 0 T) :=
    (hL1c.sub hL2c).sub (hU1c.sub hU2c)
  have hDb : BoundedVariationOn (fun s ↦ D s ()) (Icc 0 T) :=
    (hL1b.sub hL2b).sub (hU1b.sub hU2b)
  have hD_eq (s : ℝ≥0) : D s () = Z₁ s - Z₂ s := by
    change (L₁ s - L₂ s) - (U₁ s - U₂ s) = Z₁ s - Z₂ s
    rw [h1_eq s s.coe_nonneg, h2_eq s s.coe_nonneg]; ring
  have hD0 : D 0 () = 0 := by
    change (L₁ (0 : ℝ≥0) - L₂ (0 : ℝ≥0)) - (U₁ (0 : ℝ≥0) - U₂ (0 : ℝ≥0)) = 0
    rw [NNReal.coe_zero, hL1_0, hL2_0, hU1_0, hU2_0]; ring
  have hself := stieltjesProcessIntegral_self hDc hDb
  rw [hD0, zero_pow two_ne_zero, sub_zero] at hself
  have hsplit : stieltjesProcessIntegral D D T () =
      (stieltjesProcessIntegral D P_L1 T () - stieltjesProcessIntegral D P_L2 T ()) -
        (stieltjesProcessIntegral D P_U1 T () - stieltjesProcessIntegral D P_U2 T ()) := by
    have h1 := @stieltjesProcessIntegral_sub_right Unit D D_L D_U T () hDc
      (hL1c.sub hL2c) (hL1b.sub hL2b) (hU1c.sub hU2c) (hU1b.sub hU2b)
    have h2 := @stieltjesProcessIntegral_sub_right Unit D P_L1 P_L2 T () hDc hL1c hL1b hL2c hL2b
    have h3 := @stieltjesProcessIntegral_sub_right Unit D P_U1 P_U2 T () hDc hU1c hU1b hU2c hU2b
    rw [show D = D_L - D_U from rfl, h1, show D_L = P_L1 - P_L2 from rfl, h2,
      show D_U = P_U1 - P_U2 from rfl, h3]
  obtain ⟨⟨FL1, hFL1_eq, hFL1_null⟩, ⟨FU1, hFU1_eq, hFU1_null⟩⟩ := h1_flat t ht
  obtain ⟨⟨FL2, hFL2_eq, hFL2_null⟩, ⟨FU2, hFU2_eq, hFU2_null⟩⟩ := h2_flat t ht
  have hi_L1 : stieltjesProcessIntegral D P_L1 T () ≤ 0 :=
    stieltjesProcessIntegral_nonpos_of_le_const (D := D) (Y₁ := Z₁) (Y₂ := Z₂) (c := a)
      hDc hL1c (monotoneOn_nnreal_of_Ici hL1_m T) hFL1_eq (fun _ ↦ rfl) hD_eq hFL1_null
      fun u hu ↦ (hZ2_mem u hu).1
  have hi_L2 : 0 ≤ stieltjesProcessIntegral D P_L2 T () := by
    have hneg := stieltjesProcessIntegral_nonpos_of_le_const (D := -D) (Y₁ := Z₂) (Y₂ := Z₁)
      (c := a) hDc.neg hL2c (monotoneOn_nnreal_of_Ici hL2_m T) hFL2_eq (fun _ ↦ rfl)
      (fun s ↦ by dsimp only [Pi.neg_apply]; rw [hD_eq s]; ring)
      hFL2_null fun u hu ↦ (hZ1_mem u hu).1
    rw [stieltjesProcessIntegral_neg_left] at hneg; linarith
  have hi_U1 : 0 ≤ stieltjesProcessIntegral D P_U1 T () := by
    have hneg := stieltjesProcessIntegral_nonpos_of_le_const (D := -D)
      (Y₁ := fun u ↦ -Z₁ u) (Y₂ := fun u ↦ -Z₂ u) (c := -b) hDc.neg hU1c
      (monotoneOn_nnreal_of_Ici hU1_m T) hFU1_eq (fun _ ↦ rfl)
      (fun s ↦ by dsimp only [Pi.neg_apply]; rw [hD_eq s]; ring)
      (by simp_rw [neg_lt_neg_iff]; exact hFU1_null)
      fun u hu ↦ neg_le_neg (hZ2_mem u hu).2
    rw [stieltjesProcessIntegral_neg_left] at hneg; linarith
  have hi_U2 : stieltjesProcessIntegral D P_U2 T () ≤ 0 :=
    stieltjesProcessIntegral_nonpos_of_le_const (D := D)
      (Y₁ := fun u ↦ -Z₂ u) (Y₂ := fun u ↦ -Z₁ u) (c := -b) hDc hU2c
      (monotoneOn_nnreal_of_Ici hU2_m T) hFU2_eq (fun _ ↦ rfl)
      (fun s ↦ by rw [hD_eq s]; ring)
      (by simp_rw [neg_lt_neg_iff]; exact hFU2_null)
      fun u hu ↦ neg_le_neg (hZ1_mem u hu).2
  have hsq : D T () ^ 2 ≤ 0 := by linarith
  have h0 : D T () = 0 := sq_eq_zero_iff.mp ((sq_nonneg (D T ())).antisymm hsq).symm
  have hDT := hD_eq T
  change D T () = Z₁ t - Z₂ t at hDT
  linarith

/-- Full uniqueness of `(Z, L, U)` for `IsTwoSidedSkorokhodSolution` whenever `a < b`. -/
theorem eqOn_of_isTwoSidedSkorokhodSolution {a b : ℝ} (hab : a < b)
    {x Z₁ L₁ U₁ Z₂ L₂ U₂ : ℝ → ℝ}
    (h1 : IsTwoSidedSkorokhodSolution a b x Z₁ L₁ U₁)
    (h2 : IsTwoSidedSkorokhodSolution a b x Z₂ L₂ U₂) :
    ∀ t ≥ 0, Z₁ t = Z₂ t ∧ L₁ t = L₂ t ∧ U₁ t = U₂ t := by
  have hL_le : ∀ {Z₁' L₁' U₁' Z₂' L₂' U₂' : ℝ → ℝ},
      IsTwoSidedSkorokhodSolution a b x Z₁' L₁' U₁' →
      IsTwoSidedSkorokhodSolution a b x Z₂' L₂' U₂' →
      ∀ t ≥ 0, L₁' t ≤ L₂' t := by
    intro Z₁' L₁' U₁' Z₂' L₂' U₂' ha hb t ht
    have hZ' := eqOn_reflect_of_isTwoSidedSkorokhodSolution ha hb
    rcases ha with ⟨_, hL1_0, _, hL1_m, _, _, _, h1_eq, h1_flat⟩
    rcases hb with ⟨_, hL2_0, _, hL2_m, _, _, _, h2_eq, h2_flat⟩
    obtain ⟨⟨FL1, hFL1_eq, hFL1_null⟩, ⟨FU1, hFU1_eq, hFU1_null⟩⟩ := h1_flat t ht
    obtain ⟨⟨FL2, hFL2_eq, hFL2_null⟩, ⟨FU2, hFU2_eq, hFU2_null⟩⟩ := h2_flat t ht
    obtain ⟨M₁, hM1_sub, hM1_meas, hM1_null⟩ :=
      exists_measurable_superset_of_null hFL1_null
    let E : Set ℝ := Ioc 0 t \ M₁
    have hE_meas : MeasurableSet E := measurableSet_Ioc.diff hM1_meas
    have hE_sub1 : E ⊆ {u ∈ Ioc 0 t | Z₁' u < b} := fun u ⟨hu_ioc, hu_not⟩ ↦
      ⟨hu_ioc, lt_of_le_of_lt (not_lt.mp fun hlt ↦ hu_not (hM1_sub ⟨hu_ioc, hlt⟩)) hab⟩
    have hE_sub2 : E ⊆ {u ∈ Ioc 0 t | Z₂' u < b} := fun u hu ↦
      ⟨(hE_sub1 hu).1, by rw [← hZ' u (hE_sub1 hu).1.1.le]; exact (hE_sub1 hu).2⟩
    have hFU1_E : FU1.measure E = 0 := measure_mono_null hE_sub1 hFU1_null
    have hFU2_E : FU2.measure E = 0 := measure_mono_null hE_sub2 hFU2_null
    have hdiff_sub : Ioc 0 t \ E ⊆ M₁ := fun u ⟨hu_ioc, hu_not⟩ ↦ by
      by_contra hM; exact hu_not ⟨hu_ioc, hM⟩
    have hFL1_compl : FL1.measure (Ioc 0 t \ E) = 0 := measure_mono_null hdiff_sub hM1_null
    have hFL1_E : FL1.measure (Ioc 0 t) = FL1.measure E := by
      have hpart := measure_inter_add_sdiff (Ioc 0 t) hE_meas (μ := FL1.measure)
      rw [inter_eq_right.mpr sdiff_subset, hFL1_compl, add_zero] at hpart
      exact hpart.symm
    have hmeas_eq : (FL1 + FU2).measure.restrict (Ioc 0 t) =
        (FL2 + FU1).measure.restrict (Ioc 0 t) := by
      refine stieltjesFunction_measure_restrict_Ioc_eq fun s hs ↦ ?_
      simp only [add_apply, hFL1_eq s hs.1, hFL2_eq s hs.1,
        hFU1_eq s hs.1, hFU2_eq s hs.1]
      linarith [h1_eq s hs.1, h2_eq s hs.1, hZ' s hs.1]
    have hres_E := congrArg (fun μ : Measure ℝ ↦ μ E) hmeas_eq
    rw [Measure.restrict_apply hE_meas, Measure.restrict_apply hE_meas,
      inter_eq_self_of_subset_left sdiff_subset, StieltjesFunction.measure_add,
      StieltjesFunction.measure_add, add_apply, add_apply,
      hFU2_E, hFU1_E, add_zero, add_zero] at hres_E
    have hofReal_le : ENNReal.ofReal (L₁' t) ≤ ENNReal.ofReal (L₂' t) := by
      have h1 : FL1.measure (Ioc 0 t) = ENNReal.ofReal (L₁' t) := by
        rw [StieltjesFunction.measure_Ioc, hFL1_eq t ht, hFL1_eq 0 le_rfl, hL1_0, sub_zero]
      have h2 : FL2.measure (Ioc 0 t) = ENNReal.ofReal (L₂' t) := by
        rw [StieltjesFunction.measure_Ioc, hFL2_eq t ht, hFL2_eq 0 le_rfl, hL2_0, sub_zero]
      rw [← h1, ← h2, hFL1_E, hres_E]
      exact measure_mono sdiff_subset
    exact (ENNReal.ofReal_le_ofReal_iff (hL2_0 ▸ hL2_m le_rfl ht ht)).mp hofReal_le
  have hZ_eq := eqOn_reflect_of_isTwoSidedSkorokhodSolution h1 h2
  intro t ht
  have hL_eq : L₁ t = L₂ t := le_antisymm (hL_le h1 h2 t ht) (hL_le h2 h1 t ht)
  have hU_eq : U₁ t = U₂ t := by
    linarith [h1.2.2.2.2.2.2.2.1 t ht, h2.2.2.2.2.2.2.2.1 t ht, hZ_eq t ht, hL_eq]
  exact ⟨hZ_eq t ht, hL_eq, hU_eq⟩

end SkorokhodProblem

/-! ### 3. Raw-Filtration Strong Adaptedness -/

section Adaptedness

private lemma continuousOn_twoSidedSkorokhodShift_path {a b : ℝ} (hab : a ≤ b)
    {X : ℝ≥0 → ℝ} (hX : Continuous X) :
    Continuous fun t : ℝ≥0 ↦ twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal) (t : ℝ) := by
  have hXc : ContinuousOn (fun s : ℝ ↦ X s.toNNReal) (Ici 0) :=
    (hX.comp continuous_real_toNNReal).continuousOn
  have hSc : ContinuousOn (twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal)) (Ici 0) :=
    continuousOn_Ici_of_Icc fun T _ ↦
      continuousOn_twoSidedSkorokhodShift a b hab (hXc.mono Icc_subset_Ici_self)
  exact hSc.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodShift` for pathwise continuous
strongly adapted processes. -/
theorem stronglyAdapted_twoSidedSkorokhodShift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (a b : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal ω) (t : ℝ) := by
  intro t
  let P : Ω → C(Icc (0 : ℝ) (t : ℝ), ℝ) := fun ω ↦
    ⟨fun s ↦ X s.val.toNNReal ω,
      ((hX_cont ω).comp continuous_real_toNNReal).comp continuous_subtypeVal⟩
  have hP_meas : Measurable[ℱ t] P := by
    let : MeasurableSpace Ω := ℱ t
    refine ContinuousMap.measurable_iff_eval.mpr fun s ↦ ?_
    have hs : s.val.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr s.property.2
    exact ((hX_sa s.val.toNNReal).mono (ℱ.mono hs)).measurable
  let G : C(Icc (0 : ℝ) (t : ℝ), ℝ) → ℝ := fun f ↦
    twoSidedSkorokhodShift a b (fun s ↦ f (Set.projIcc 0 (t : ℝ) t.coe_nonneg s)) (t : ℝ)
  have hG_lip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hbd (f : C(Icc (0 : ℝ) (t : ℝ), ℝ)) :
        Bornology.IsBounded ((fun s ↦ f (Set.projIcc 0 (t : ℝ) t.coe_nonneg s)) '' Icc 0 t) :=
      (isCompact_Icc.image_of_continuousOn (f.continuous.comp
        (Continuous.subtype_mk (continuous_const.max (continuous_const.min
          continuous_id)) _)).continuousOn).isBounded
    exact abs_twoSidedSkorokhodShift_sub_le a b t.coe_nonneg (hbd f₁) (hbd f₂) fun s _ ↦
      (Real.dist_eq _ _).symm.trans_le
        (ContinuousMap.dist_apply_le_dist (Set.projIcc 0 (t : ℝ) t.coe_nonneg s))
  have hEq : (fun ω ↦ twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal ω) (t : ℝ)) = G ∘ P := by
    ext ω; dsimp only [G, comp_apply, P]
    refine twoSidedSkorokhodShift_eq_of_eqOn a b fun s hs ↦ ?_
    rw [Set.projIcc_of_mem t.coe_nonneg hs]; rfl
  dsimp only
  rw [hEq]
  exact (hG_lip.continuous.measurable.comp hP_meas).stronglyMeasurable

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodReflect` for pathwise continuous
strongly adapted processes. -/
theorem stronglyAdapted_twoSidedSkorokhodReflect {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (a b : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodReflect a b (fun s ↦ X s.toNNReal ω) (t : ℝ) := fun t ↦ by
  have hsub : StronglyMeasurable[ℱ t]
      (fun ω ↦ X t ω - twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal ω) (t : ℝ)) :=
    (hX_sa t).sub (stronglyAdapted_twoSidedSkorokhodShift ℱ a b hX_sa hX_cont t)
  dsimp only
  rw [show (fun ω ↦ twoSidedSkorokhodReflect a b (fun s ↦ X s.toNNReal ω) (t : ℝ)) =
      (fun ω ↦ X t ω - twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal ω) (t : ℝ)) from
    funext fun ω ↦ by rw [twoSidedSkorokhodReflect_apply, Real.toNNReal_coe]]
  exact hsub

private lemma eVariationOn_coe_eq_Icc {f : ℝ → ℝ} (t : ℝ≥0) :
    eVariationOn (fun r : ℝ≥0 ↦ f (r : ℝ)) (Icc (0 : ℝ≥0) t) = eVariationOn f (Icc 0 (t : ℝ)) := by
  have him : (fun r : ℝ≥0 ↦ (r : ℝ)) '' Icc (0 : ℝ≥0) t = Icc (0 : ℝ) (t : ℝ) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr.2⟩
    · intro hx; exact ⟨⟨x, hx.1⟩, ⟨bot_le, NNReal.coe_le_coe.mp hx.2⟩, rfl⟩
  rw [← him]
  exact eVariationOn.comp_eq_of_monotoneOn f (fun r : ℝ≥0 ↦ (r : ℝ))
    (fun _ _ _ _ h ↦ NNReal.coe_le_coe.mpr h)

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodLower` for pathwise continuous
strongly adapted processes. -/
theorem stronglyAdapted_twoSidedSkorokhodLower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {X : ℝ≥0 → Ω → ℝ}
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodLower a b (fun s ↦ X s.toNNReal ω) (t : ℝ) := by
  let S : ℝ≥0 → Ω → ℝ := fun r ω ↦ twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal ω) (r : ℝ)
  have hS_sa : StronglyAdapted ℱ S := stronglyAdapted_twoSidedSkorokhodShift ℱ a b hX_sa hX_cont
  have hS_cont : ∀ ω, Continuous (fun r ↦ S r ω) :=
    fun ω ↦ continuousOn_twoSidedSkorokhodShift_path hab (hX_cont ω)
  intro t
  have h0X := (hX_sa 0).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
  have h0S := (hS_sa 0).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
  have hVt :
      StronglyMeasurable[ℱ t] fun ω ↦ (eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal := by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.eVariationOn_Icc (X := S)
      (fun r hr ↦ ((hS_sa r).mono (ℱ.mono hr.2)).measurable)
      (fun ω ↦ (hS_cont ω).continuousOn)).ennreal_toReal.stronglyMeasurable
  have hdiff : StronglyMeasurable[ℱ t] fun ω ↦
      (eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal - (S t ω - S 0 ω) :=
    hVt.sub ((hS_sa t).sub h0S)
  have hdiv : StronglyMeasurable[ℱ t] fun ω ↦
      ((eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal - (S t ω - S 0 ω)) / 2 :=
    (continuous_id.div_const 2).comp_stronglyMeasurable hdiff
  have hmax : StronglyMeasurable[ℱ t] fun ω ↦ max (a - X 0 ω) 0 :=
    ((continuous_const.sub continuous_id).max continuous_const).comp_stronglyMeasurable h0X
  have hSm : StronglyMeasurable[ℱ t] fun ω ↦ max (a - X 0 ω) 0 +
      ((eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal - (S t ω - S 0 ω)) / 2 :=
    hmax.add hdiv
  dsimp only
  rw [show (fun ω ↦ twoSidedSkorokhodLower a b (fun s ↦ X s.toNNReal ω) (t : ℝ)) =
      fun ω ↦ max (a - X 0 ω) 0 +
        ((eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal - (S t ω - S 0 ω)) / 2 from
    funext fun ω ↦ by
      dsimp only [S]
      rw [twoSidedSkorokhodLower_apply, eVariationOn_coe_eq_Icc (t := t), Real.toNNReal_zero,
        NNReal.coe_zero]]
  exact hSm

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodUpper` for pathwise continuous
strongly adapted processes. -/
theorem stronglyAdapted_twoSidedSkorokhodUpper {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {X : ℝ≥0 → Ω → ℝ}
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodUpper a b (fun s ↦ X s.toNNReal ω) (t : ℝ) := by
  let S : ℝ≥0 → Ω → ℝ := fun r ω ↦ twoSidedSkorokhodShift a b (fun s ↦ X s.toNNReal ω) (r : ℝ)
  have hS_sa : StronglyAdapted ℱ S := stronglyAdapted_twoSidedSkorokhodShift ℱ a b hX_sa hX_cont
  have hS_cont : ∀ ω, Continuous (fun r ↦ S r ω) :=
    fun ω ↦ continuousOn_twoSidedSkorokhodShift_path hab (hX_cont ω)
  intro t
  have h0X := (hX_sa 0).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
  have h0S := (hS_sa 0).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
  have hVt :
      StronglyMeasurable[ℱ t] fun ω ↦ (eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal := by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.eVariationOn_Icc (X := S)
      (fun r hr ↦ ((hS_sa r).mono (ℱ.mono hr.2)).measurable)
      (fun ω ↦ (hS_cont ω).continuousOn)).ennreal_toReal.stronglyMeasurable
  have hsum : StronglyMeasurable[ℱ t] fun ω ↦
      (eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal + (S t ω - S 0 ω) :=
    hVt.add ((hS_sa t).sub h0S)
  have hdiv : StronglyMeasurable[ℱ t] fun ω ↦
      ((eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal + (S t ω - S 0 ω)) / 2 :=
    (continuous_id.div_const 2).comp_stronglyMeasurable hsum
  have hmax : StronglyMeasurable[ℱ t] fun ω ↦ max (X 0 ω - b) 0 :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_stronglyMeasurable h0X
  have hSm : StronglyMeasurable[ℱ t] fun ω ↦ max (X 0 ω - b) 0 +
      ((eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal + (S t ω - S 0 ω)) / 2 :=
    hmax.add hdiv
  dsimp only
  rw [show (fun ω ↦ twoSidedSkorokhodUpper a b (fun s ↦ X s.toNNReal ω) (t : ℝ)) =
      fun ω ↦ max (X 0 ω - b) 0 +
        ((eVariationOn (fun r : ℝ≥0 ↦ S r ω) (Icc 0 t)).toReal + (S t ω - S 0 ω)) / 2 from
    funext fun ω ↦ by
      dsimp only [S]
      rw [twoSidedSkorokhodUpper_apply, eVariationOn_coe_eq_Icc (t := t), Real.toNNReal_zero,
        NNReal.coe_zero]]
  exact hSm

end Adaptedness

/-! ### 4. Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Nontrivial two-sided Skorokhod witness on `[0, 1]` where both barriers activate (`0 < L 1` and
`0 < U 2`). -/
theorem exists_twoSidedSkorokhod_bothBarriers_witness :
    ∃ (x Z L U : ℝ → ℝ), Continuous x ∧ x 0 ∈ Icc (0 : ℝ) 1 ∧
      IsTwoSidedSkorokhodSolution 0 1 x Z L U ∧ 0 < L 1 ∧ 0 < U 2 := by
  let x : ℝ → ℝ := fun t ↦ max (1 / 2 - t) (-1 / 2 + 2 * (t - 1))
  have hx : Continuous x :=
    (continuous_const.sub continuous_id).max
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := by simp only [x]; norm_num
  have hsol := isTwoSidedSkorokhodSolution_twoSidedSkorokhodReflect (a := 0) (b := 1)
    zero_lt_one hx0 hx.continuousOn
  have hL_mono := monotoneOn_twoSidedSkorokhodLower (a := 0) (b := 1) zero_lt_one
    (T := 2) hx.continuousOn
  have hU_mono := monotoneOn_twoSidedSkorokhodUpper (a := 0) (b := 1) zero_lt_one
    (T := 2) hx.continuousOn
  have hL0 : twoSidedSkorokhodLower 0 1 x 0 = 0 := twoSidedSkorokhodLower_zero hx0
  have hU0 : twoSidedSkorokhodUpper 0 1 x 0 = 0 := twoSidedSkorokhodUpper_zero hx0
  have hL1 : 0 < twoSidedSkorokhodLower 0 1 x 1 := by
    have hz1 := (hsol.1 1 zero_le_one).1
    have hsub := twoSidedSkorokhodUpper_sub_lower (a := 0) (b := 1) zero_le_one x 1
    have hU1 : 0 ≤ twoSidedSkorokhodUpper 0 1 x 1 := by
      have hm := hU_mono (show (0 : ℝ) ∈ Icc 0 2 by norm_num)
        (show (1 : ℝ) ∈ Icc 0 2 by norm_num) zero_le_one
      linarith
    have hx1 : x 1 = -1 / 2 := by simp only [x]; norm_num
    change 0 ≤ twoSidedSkorokhodReflect 0 1 x 1 at hz1
    rw [twoSidedSkorokhodReflect_apply, hx1] at hz1; linarith
  have hU2 : 0 < twoSidedSkorokhodUpper 0 1 x 2 := by
    have hz2 := (hsol.1 2 (by norm_num)).2
    have hsub := twoSidedSkorokhodUpper_sub_lower (a := 0) (b := 1) zero_le_one x 2
    have hL2 : 0 ≤ twoSidedSkorokhodLower 0 1 x 2 := by
      have hm := hL_mono (show (0 : ℝ) ∈ Icc 0 2 by norm_num)
        (show (2 : ℝ) ∈ Icc 0 2 by norm_num) (by norm_num)
      linarith
    have hx2 : x 2 = 3 / 2 := by simp only [x]; norm_num
    change twoSidedSkorokhodReflect 0 1 x 2 ≤ 1 at hz2
    rw [twoSidedSkorokhodReflect_apply, hx2] at hz2; linarith
  exact ⟨x, _, _, _, hx, hx0, hsol, hL1, hU2⟩

/-- Sharpness witness for the factor `2` in `abs_twoSidedSkorokhodReflect_sub_le`:
continuous paths `x₁, x₂` on `[0, 2]` with `|x₁ u - x₂ u| ≤ 1 / 4` everywhere satisfy
`|Γ_{0, 1}(x₁)(2) - Γ_{0, 1}(x₂)(2)| = 2 * (1 / 4)`. -/
theorem exists_twoSidedSkorokhodReflect_sharp_lipschitz_witness :
    ∃ (x₁ x₂ : ℝ → ℝ), Continuous x₁ ∧ Continuous x₂ ∧
      (∀ u ∈ Icc (0 : ℝ) 2, |x₁ u - x₂ u| ≤ 1 / 4) ∧
      |twoSidedSkorokhodReflect 0 1 x₁ 2 - twoSidedSkorokhodReflect 0 1 x₂ 2| = 2 * (1 / 4) := by
  let x₁ : ℝ → ℝ := fun t ↦ max (1 / 2 - t) (-1 / 2 + 3 / 4 * (t - 1))
  let x₂ : ℝ → ℝ := fun t ↦ max (1 / 2 - 3 / 4 * t) (-1 / 4 + 1 / 4 * (t - 1))
  have hx₁ : Continuous x₁ := (continuous_const.sub continuous_id).max
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hx₂ : Continuous x₂ := (continuous_const.sub (continuous_const.mul continuous_id)).max
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hx₁_le1 {u : ℝ} (hu : u ≤ 1) : x₁ u = 1 / 2 - u := max_eq_left (by linarith)
  have hx₁_ge1 {u : ℝ} (hu : 1 ≤ u) : x₁ u = -1 / 2 + 3 / 4 * (u - 1) := max_eq_right (by linarith)
  have hx₂_le1 {u : ℝ} (hu : u ≤ 1) : x₂ u = 1 / 2 - 3 / 4 * u := max_eq_left (by linarith)
  have hx₂_ge1 {u : ℝ} (hu : 1 ≤ u) : x₂ u = -1 / 4 + 1 / 4 * (u - 1) := max_eq_right (by linarith)
  have hdiff : ∀ u ∈ Icc (0 : ℝ) 2, |x₁ u - x₂ u| ≤ 1 / 4 := fun u hu ↦ by
    rcases le_total u 1 with h1 | h1
    · rw [hx₁_le1 h1, hx₂_le1 h1, abs_le]; constructor <;> linarith [hu.1]
    · rw [hx₁_ge1 h1, hx₂_ge1 h1, abs_le]; constructor <;> linarith [hu.2]
  have hS1_1 : twoSidedSkorokhodShift 0 1 x₁ 1 = -1 / 2 := by
    rw [twoSidedSkorokhodShift_apply]
    have h0 : x₁ 0 - 1 = -1 / 2 := by rw [hx₁_le1 zero_le_one]; norm_num
    have hinf : sInf ((fun u ↦ x₁ u - 0) '' Icc 0 1) = -1 / 2 := by
      refine le_antisymm
        (csInf_le ⟨-1 / 2, fun _ ⟨u, hu, h⟩ ↦ by
            dsimp only at h; rw [← h, hx₁_le1 hu.2]; linarith [hu.1, hu.2]⟩
          ⟨1, ⟨zero_le_one, le_rfl⟩, by dsimp only; rw [hx₁_le1 le_rfl]; norm_num⟩)
        (le_csInf ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨u, hu, h⟩ ↦ by
          dsimp only at h; rw [← h, hx₁_le1 hu.2]; linarith [hu.1, hu.2])
    have hsup : sSup ((fun s ↦ min (x₁ s - 1) (sInf ((fun u ↦ x₁ u - 0) '' Icc s 1))) ''
        Icc 0 1) ≤ -1 / 2 :=
      csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨s, hs, h⟩ ↦
        h ▸ (min_le_left _ _).trans (by rw [hx₁_le1 hs.2]; linarith [hs.1])
    rw [h0, hinf, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0), min_eq_right (by norm_num)]
    exact max_eq_left hsup
  have hS2_1 : twoSidedSkorokhodShift 0 1 x₂ 1 = -1 / 4 := by
    rw [twoSidedSkorokhodShift_apply]
    have h0 : x₂ 0 - 1 = -1 / 2 := by rw [hx₂_le1 zero_le_one]; norm_num
    have hinf : sInf ((fun u ↦ x₂ u - 0) '' Icc 0 1) = -1 / 4 := by
      refine le_antisymm
        (csInf_le ⟨-1 / 4, fun _ ⟨u, hu, h⟩ ↦ by
            dsimp only at h; rw [← h, hx₂_le1 hu.2]; linarith [hu.1, hu.2]⟩
          ⟨1, ⟨zero_le_one, le_rfl⟩, by dsimp only; rw [hx₂_le1 le_rfl]; norm_num⟩)
        (le_csInf ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨u, hu, h⟩ ↦ by
          dsimp only at h; rw [← h, hx₂_le1 hu.2]; linarith [hu.1, hu.2])
    have hsup : sSup ((fun s ↦ min (x₂ s - 1) (sInf ((fun u ↦ x₂ u - 0) '' Icc s 1))) ''
        Icc 0 1) ≤ -1 / 4 :=
      csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨s, hs, h⟩ ↦
        h ▸ (min_le_left _ _).trans (by rw [hx₂_le1 hs.2]; linarith [hs.1])
    rw [h0, hinf, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0), min_eq_right (by norm_num)]
    exact max_eq_left hsup
  have hG1_1 : twoSidedSkorokhodReflect 0 1 x₁ 1 = 0 := by
    rw [twoSidedSkorokhodReflect_apply, hS1_1, hx₁_le1 le_rfl]; norm_num
  have hG2_1 : twoSidedSkorokhodReflect 0 1 x₂ 1 = 0 := by
    rw [twoSidedSkorokhodReflect_apply, hS2_1, hx₂_le1 le_rfl]; norm_num
  have hadd1 := twoSidedSkorokhodReflect_add (a := 0) (b := 1) zero_le_one zero_le_one zero_le_one
    (isCompact_Icc.image_of_continuousOn hx₁.continuousOn).isBounded (t₀ := 1) (s := 1)
  have hadd2 := twoSidedSkorokhodReflect_add (a := 0) (b := 1) zero_le_one zero_le_one zero_le_one
    (isCompact_Icc.image_of_continuousOn hx₂.continuousOn).isBounded (t₀ := 1) (s := 1)
  have hshift_zero_of_Icc {y : ℝ → ℝ} (hy : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ Icc (0 : ℝ) 1) :
      twoSidedSkorokhodShift 0 1 y 1 = 0 := by
    rw [twoSidedSkorokhodShift_apply]
    have h0 : max (y 0 - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr (hy 0 ⟨le_rfl, zero_le_one⟩).2)
    have hinf : 0 ≤ sInf ((fun u ↦ y u - 0) '' Icc 0 1) :=
      le_csInf ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨u, hu, h⟩ ↦ by
        dsimp only at h; rw [← h, sub_zero]; exact (hy u hu).1
    have hsup_le : sSup ((fun s ↦ min (y s - 1) (sInf ((fun u ↦ y u - 0) '' Icc s 1))) ''
        Icc 0 1) ≤ 0 :=
      csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨s, hs, h⟩ ↦ by
        dsimp only at h; rw [← h]
        exact (min_le_left _ _).trans (sub_nonpos.mpr (hy s hs).2)
    rw [h0, min_eq_left hinf]
    exact max_eq_left hsup_le
  have hxt1 : ∀ u ∈ Icc (0 : ℝ) 1,
      twoSidedSkorokhodReflect 0 1 x₁ 1 + x₁ (1 + u) - x₁ 1 ∈ Icc (0 : ℝ) 1 := fun u hu ↦ by
    rw [hG1_1, hx₁_ge1 (by linarith [hu.1]), hx₁_le1 le_rfl]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hxt2 : ∀ u ∈ Icc (0 : ℝ) 1,
      twoSidedSkorokhodReflect 0 1 x₂ 1 + x₂ (1 + u) - x₂ 1 ∈ Icc (0 : ℝ) 1 := fun u hu ↦ by
    rw [hG2_1, hx₂_ge1 (by linarith [hu.1]), hx₂_le1 le_rfl]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hG1_2 : twoSidedSkorokhodReflect 0 1 x₁ 2 = 3 / 4 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, hadd1, twoSidedSkorokhodReflect_apply,
      hshift_zero_of_Icc hxt1, sub_zero, hG1_1, hx₁_ge1 (by norm_num), hx₁_le1 le_rfl]
    norm_num
  have hG2_2 : twoSidedSkorokhodReflect 0 1 x₂ 2 = 1 / 4 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, hadd2, twoSidedSkorokhodReflect_apply,
      hshift_zero_of_Icc hxt2, sub_zero, hG2_1, hx₂_ge1 (by norm_num), hx₂_le1 le_rfl]
    norm_num
  refine ⟨x₁, x₂, hx₁, hx₂, hdiff, ?_⟩
  rw [hG1_2, hG2_2]; norm_num

/-- Sharpness witness for `eqOn_of_isTwoSidedSkorokhodSolution`: at the degenerate single-point
interval `[0, 0]`, `(0, id, id)` and `(0, 0, 0)` are distinct solutions. -/
theorem exists_nonUnique_isTwoSidedSkorokhodSolution_eq_endpoints :
    ∃ (x Z L₁ U₁ L₂ U₂ : ℝ → ℝ),
      IsTwoSidedSkorokhodSolution 0 0 x Z L₁ U₁ ∧
      IsTwoSidedSkorokhodSolution 0 0 x Z L₂ U₂ ∧
      L₁ 1 ≠ L₂ 1 := by
  let x : ℝ → ℝ := fun _ ↦ 0
  let F₀ : StieltjesFunction ℝ := 0
  let Fid : StieltjesFunction ℝ := stieltjesOfNonnegMono (fun t ↦ max t 0)
    (by simp) (fun _ _ _ _ h ↦ max_le_max h le_rfl)
    fun _ _ ↦ (continuous_id.max continuous_const).continuousWithinAt
  have h1 : IsTwoSidedSkorokhodSolution 0 0 x x x x :=
    ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, rfl, rfl, monotoneOn_const, monotoneOn_const,
      continuousOn_const, continuousOn_const, fun _ _ ↦ by simp [x], fun T _ ↦
        ⟨⟨F₀, fun _ _ ↦ rfl, by simp [x]⟩, ⟨F₀, fun _ _ ↦ rfl, by simp [x]⟩⟩⟩
  have h2 : IsTwoSidedSkorokhodSolution 0 0 x x id id :=
    ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, rfl, rfl, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h,
      continuousOn_id, continuousOn_id, fun _ _ ↦ by simp [x], fun T _ ↦
        ⟨⟨Fid, fun s hs ↦
            (stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs).trans (max_eq_left hs), by simp [x]⟩,
         ⟨Fid, fun s hs ↦
            (stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs).trans (max_eq_left hs), by simp [x]⟩⟩⟩
  exact ⟨x, x, x, x, id, id, h1, h2, by norm_num [x]⟩

end Witnesses

end ProbabilityTheory
