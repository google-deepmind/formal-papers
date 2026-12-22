/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.BridgeSupremum

import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# One-Sided Supremum Distribution and Expectation of the Brownian Bridge

This module establishes the exact Rayleigh-type one-sided supremum distribution and expectation for
the standard Brownian bridge on `[0, 1]`, both under the canonical path-space bridge measure
`stdBrownianBridgeMeasure` on `C(unitInterval, ℝ)` and for `sup_{t ∈ [0, 1]} brownianBridge 1 W t`
driven by any continuous real Brownian motion `W`:

1. **One-sided path supremum and Rayleigh-type bridge CDF**:
   the continuous `1`-Lipschitz functional `bridgePathSup γ = sup_{t ∈ [0, 1]} γ(t)` on
   `C(unitInterval, ℝ)` (bridged directly to `ContinuousMap.supVal`), and the one-sided supremum
   CDF `bridgeOneSidedCdf x = 1 - Real.exp (-2 * x ^ 2)` for `0 < x` (and `0` for `x ≤ 0`).
2. **Distributional invariance**:
   under any `IsBrownianReal W P`, `sup_{t ∈ [0, 1]} brownianBridge 1 W t` has the pushforward law
   `(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgePathSup`.
3. **Exact one-sided supremum law via projective time-change duality**:
   the projective transform `projectiveBrownian 1 gluedWienerProcess` equates the event
   `{y ≤ sup_{t ∈ [0, 1]} B_t}` (`0 < y`) with the drifted Brownian first-passage event
   `{levelPassageTime (driftedBrownian (-y) 1 B') y < ⊤}`, yielding
   `P {sup_{t ∈ [0, 1]} B_t > x} = Real.exp (-2 * x ^ 2)` for `x ≥ 0` and
   `P {sup_{t ∈ [0, 1]} B_t ≤ x} = bridgeOneSidedCdf x` for all `x : ℝ`.
4. **Integrability and exact expectation**:
   Cavalieri's layer-cake formula together with `integral_gaussian_Ioi` yields
   `∫ ω, sup_{t ∈ [0, 1]} brownianBridge 1 W t ω ∂P = √(π / 8)`.

## Main definitions

* `ProbabilityTheory.bridgePathSup`: one-sided supremum `sup_{t ∈ [0, 1]} γ(t)` on
  `C(unitInterval, ℝ)`.
* `ProbabilityTheory.bridgeOneSidedCdf`: Rayleigh-type one-sided Brownian bridge supremum CDF
  `x ↦ if 0 < x then 1 - Real.exp (-2 * x ^ 2) else 0`.

## Main results

* `ProbabilityTheory.bridgePathSup_def`, `ProbabilityTheory.le_bridgePathSup`,
  `ProbabilityTheory.exists_mem_eq_bridgePathSup`, `ProbabilityTheory.bridgePathSup_le_iff`,
  `ProbabilityTheory.le_bridgePathSup_iff`, `ProbabilityTheory.bridgePathSup_le_norm`,
  `ProbabilityTheory.bridgePathSup_nonneg_of_eval_zero`,
  `ProbabilityTheory.abs_bridgePathSup_sub_le`, `ProbabilityTheory.continuous_bridgePathSup`:
  compact attainment, threshold characterizations, `1`-Lipschitz bound, and continuity of
  `bridgePathSup`.
* `ProbabilityTheory.bridgeOneSidedCdf_def`, `ProbabilityTheory.bridgeOneSidedCdf_of_pos`,
  `ProbabilityTheory.bridgeOneSidedCdf_of_nonpos`, `ProbabilityTheory.bridgeOneSidedCdf_zero`,
  `ProbabilityTheory.bridgeOneSidedCdf_nonneg`, `ProbabilityTheory.bridgeOneSidedCdf_lt_one`,
  `ProbabilityTheory.continuous_bridgeOneSidedCdf`: evaluation, range bounds, and global
  continuity of `bridgeOneSidedCdf`.
* `ProbabilityTheory.IsBrownianReal.hasLaw_sSup_brownianBridge`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_sSup_brownianBridge`: path-space pushforward law
  and `IdentDistrib` invariance for arbitrary `IsBrownianReal W P`.
* `ProbabilityTheory.stdBrownianBridgeMeasure_bridgePathSup_le`,
  `ProbabilityTheory.stdBrownianBridgeMeasure_bridgePathSup_gt`,
  `ProbabilityTheory.IsBrownianReal.measureReal_sSup_brownianBridge_le`,
  `ProbabilityTheory.IsBrownianReal.measureReal_sSup_brownianBridge_gt`: exact one-sided bridge
  supremum CDF and upper tail formulas.
* `ProbabilityTheory.IsBrownianReal.integrable_sSup_brownianBridge`,
  `ProbabilityTheory.IsBrownianReal.integral_sSup_brownianBridge`: integrability and exact
  expectation `√(π / 8)`.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed.,
  John Wiley & Sons, Inc., New York, Ch. 2 & Ch. 3 (§14), doi:10.1002/9780470316962,
  ISBN 0-471-19745-9, MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 8 & Ch. 19,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 5, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* Moses Charikar, Prasanna Ramakrishnan, Kangning Wang, *Pessimal Elections for Approximately
  Dominating Sets*, arXiv:2608.06872 (2026) (source licensed under CC BY 4.0).

## Tags

Brownian bridge, one-sided supremum, Rayleigh distribution, projective time change,
layer-cake formula
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. One-Sided Path Supremum Functional and Rayleigh Bridge CDF -/

section OneSidedSupDefs

/-- One-sided supremum `sup_{t ∈ [0, 1]} γ(t)` of a continuous path `γ : C(unitInterval, ℝ)`. -/
@[expose]
def bridgePathSup (γ : C(unitInterval, ℝ)) : ℝ :=
  sSup ((fun t : unitInterval ↦ γ t) '' Set.univ)

/-- Definitional unfolding of `bridgePathSup`. -/
theorem bridgePathSup_def (γ : C(unitInterval, ℝ)) :
    bridgePathSup γ = sSup ((fun t : unitInterval ↦ γ t) '' Set.univ) := rfl

private lemma bridgePathSup_eq_supVal (γ : C(unitInterval, ℝ)) :
    bridgePathSup γ = γ.supVal := by
  rw [bridgePathSup_def, Set.image_univ, ← ContinuousMap.supVal_def]

/-- Pointwise upper bound `γ t ≤ bridgePathSup γ` for `t : unitInterval`. -/
theorem le_bridgePathSup (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    γ t ≤ bridgePathSup γ :=
  (bridgePathSup_eq_supVal γ).symm ▸ γ.apply_le_supVal t

/-- Compact attainment of `bridgePathSup γ` at some time `t : unitInterval`. -/
theorem exists_mem_eq_bridgePathSup (γ : C(unitInterval, ℝ)) :
    ∃ t : unitInterval, γ t = bridgePathSup γ :=
  (bridgePathSup_eq_supVal γ).symm ▸ γ.exists_apply_eq_supVal

/-- Upper-bound characterization `bridgePathSup γ ≤ x ↔ ∀ t : unitInterval, γ t ≤ x`. -/
theorem bridgePathSup_le_iff (γ : C(unitInterval, ℝ)) (x : ℝ) :
    bridgePathSup γ ≤ x ↔ ∀ t : unitInterval, γ t ≤ x :=
  (bridgePathSup_eq_supVal γ).symm ▸ γ.supVal_le_iff x

/-- Lower-bound characterization `x ≤ bridgePathSup γ ↔ ∃ t : unitInterval, x ≤ γ t`. -/
theorem le_bridgePathSup_iff (γ : C(unitInterval, ℝ)) (x : ℝ) :
    x ≤ bridgePathSup γ ↔ ∃ t : unitInterval, x ≤ γ t :=
  ⟨fun h ↦ let ⟨t, ht⟩ := exists_mem_eq_bridgePathSup γ; ⟨t, h.trans ht.symm.le⟩,
    fun ⟨t, ht⟩ ↦ ht.trans (le_bridgePathSup γ t)⟩

/-- Comparison with the uniform norm: `bridgePathSup γ ≤ ‖γ‖`. -/
theorem bridgePathSup_le_norm (γ : C(unitInterval, ℝ)) :
    bridgePathSup γ ≤ ‖γ‖ :=
  (bridgePathSup_eq_supVal γ).symm ▸ (le_max_left _ _).trans_eq γ.max_supVal_neg_infVal_eq_norm

/-- Any path anchored at `γ 0 = 0` has nonnegative `bridgePathSup γ`. -/
theorem bridgePathSup_nonneg_of_eval_zero {γ : C(unitInterval, ℝ)} (h0 : γ 0 = 0) :
    0 ≤ bridgePathSup γ :=
  h0 ▸ le_bridgePathSup γ 0

/-- `1`-Lipschitz continuity of `bridgePathSup` on `C(unitInterval, ℝ)`. -/
theorem abs_bridgePathSup_sub_le (γ₁ γ₂ : C(unitInterval, ℝ)) :
    |bridgePathSup γ₁ - bridgePathSup γ₂| ≤ ‖γ₁ - γ₂‖ := by
  have h := ContinuousMap.lipschitzWith_one_supVal.dist_le_mul γ₁ γ₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
    ← bridgePathSup_eq_supVal, ← bridgePathSup_eq_supVal] at h
  exact h

/-- Global continuity of `bridgePathSup` on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem continuous_bridgePathSup : Continuous bridgePathSup := by
  simpa only [funext bridgePathSup_eq_supVal] using
    ContinuousMap.continuous_supVal (T := unitInterval)

/-- **One-sided Brownian bridge supremum CDF**:
`1 - Real.exp (-2 * x ^ 2)` for `0 < x`, and `0` for `x ≤ 0`. -/
@[expose]
def bridgeOneSidedCdf (x : ℝ) : ℝ :=
  if 0 < x then 1 - Real.exp (-2 * x ^ 2) else 0

/-- Definitional unfolding of `bridgeOneSidedCdf`. -/
theorem bridgeOneSidedCdf_def (x : ℝ) :
    bridgeOneSidedCdf x = if 0 < x then 1 - Real.exp (-2 * x ^ 2) else 0 := rfl

/-- Evaluation of `bridgeOneSidedCdf x` for `0 < x`. -/
theorem bridgeOneSidedCdf_of_pos {x : ℝ} (hx : 0 < x) :
    bridgeOneSidedCdf x = 1 - Real.exp (-2 * x ^ 2) := by
  rw [bridgeOneSidedCdf_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `bridgeOneSidedCdf x` for `x ≤ 0`. -/
theorem bridgeOneSidedCdf_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    bridgeOneSidedCdf x = 0 := by
  rw [bridgeOneSidedCdf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- `bridgeOneSidedCdf` vanishes at `0`. -/
@[simp, grind =]
theorem bridgeOneSidedCdf_zero : bridgeOneSidedCdf 0 = 0 :=
  bridgeOneSidedCdf_of_nonpos le_rfl

/-- `bridgeOneSidedCdf` is everywhere nonnegative. -/
theorem bridgeOneSidedCdf_nonneg (x : ℝ) : 0 ≤ bridgeOneSidedCdf x := by
  by_cases hx : 0 < x
  · rw [bridgeOneSidedCdf_of_pos hx, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  · rw [bridgeOneSidedCdf_of_nonpos (le_of_not_gt hx)]

/-- `bridgeOneSidedCdf` is strictly less than `1` everywhere. -/
theorem bridgeOneSidedCdf_lt_one (x : ℝ) : bridgeOneSidedCdf x < 1 := by
  by_cases hx : 0 < x
  · rw [bridgeOneSidedCdf_of_pos hx, sub_lt_self_iff]
    exact Real.exp_pos _
  · rw [bridgeOneSidedCdf_of_nonpos (le_of_not_gt hx)]
    exact zero_lt_one

/-- Global continuity of `bridgeOneSidedCdf` on `ℝ`. -/
@[fun_prop]
theorem continuous_bridgeOneSidedCdf : Continuous bridgeOneSidedCdf := by
  have heq :
      bridgeOneSidedCdf = fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1 - Real.exp (-2 * x ^ 2) :=
    funext fun x ↦ by
      by_cases hx : 0 < x
      · rw [bridgeOneSidedCdf_of_pos hx, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
      · rw [bridgeOneSidedCdf_of_nonpos (le_of_not_gt hx),
          ite_eq_left_iff.mpr fun h ↦ absurd (le_of_not_gt hx) h]
  rw [heq]
  refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn
    (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).continuousOn
    fun x hx ↦ ?_
  rw [hx]
  norm_num

end OneSidedSupDefs

/-! ### 2. Path-Space Law of the One-Sided Bridge Supremum -/

section PathLaw

private lemma unitInterval_one_mk_nnreal :
    (⟨(1 : unitInterval).val, (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 :=
  Nonneg.ext rfl

/-- **Law of `sup_{t ∈ [0, 1]} brownianBridge 1 W t` under any `IsBrownianReal W P`**:
the pathwise one-sided supremum over `[0, 1]` has the pushforward law of `bridgePathSup` under
`stdBrownianBridgeMeasure`. -/
theorem IsBrownianReal.hasLaw_sSup_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    HasLaw
      (fun ω ↦ sSup ((fun t : Set.Icc
          (0 : ℝ) 1 ↦ brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ))
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgePathSup) P := by
  classical
  -- Step 1: regularize `W` off its null set of discontinuous paths without changing its law.
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (fun s ↦ W s ω) then W t ω else 0
  have hW'_cont : ∀ ω, Continuous (fun t ↦ W' t ω) := fun ω ↦ by
    by_cases h : Continuous (fun s ↦ W s ω)
    · simp [W', h]
    · simp only [W', h, ↓reduceIte]
      exact continuous_const
  have hW'_pre : IsPreBrownianReal W' P :=
    hW.toIsPreBrownianReal.congr fun t ↦ by
      filter_upwards [hW.cont] with ω hcont
      simp [W', hcont]
  -- Step 2: push forward the unit-interval restriction along `bridgePathSup ∘ bridgeProjCLM`.
  let R' : Ω → C(unitInterval, ℝ) := unitIntervalRestrict W' hW'_cont
  have hR'_law : HasLaw R' stdWienerMeasure P :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure hW'_pre hW'_cont
  have hbridge_law : HasLaw ((bridgePathSup ∘ bridgeProjCLM) ∘ R')
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgePathSup) P := by
    refine ⟨(continuous_bridgePathSup.comp bridgeProjCLM.continuous).measurable.comp_aemeasurable
      hR'_law.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable
      (continuous_bridgePathSup.comp bridgeProjCLM.continuous).measurable.aemeasurable
      hR'_law.aemeasurable, hR'_law.map_eq, coe_stdBrownianBridgeMeasure,
      Measure.map_map continuous_bridgePathSup.measurable bridgeProjCLM.continuous.measurable]
  -- Step 3: match pathwise suprema on the full-measure set of continuous `W`-paths.
  refine hbridge_law.congr ?_
  filter_upwards [hW.cont] with ω hcont
  simp only [Function.comp_apply, bridgePathSup_def]
  refine congrArg sSup (Set.image_congr fun t _ ↦ ?_)
  have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
      NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
  simp only [bridgeProjCLM_apply, R', unitIntervalRestrict_apply, W', hcont, ↓reduceIte]
  rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le, unitInterval_one_mk_nnreal]
  simp [NNReal.coe_one]
  rfl

/-- `IdentDistrib` form of `IsBrownianReal.hasLaw_sSup_brownianBridge`. -/
theorem IsBrownianReal.identDistrib_sSup_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    IdentDistrib
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ))
      bridgePathSup P stdBrownianBridgeMeasure :=
  ⟨hW.hasLaw_sSup_brownianBridge.aemeasurable, continuous_bridgePathSup.measurable.aemeasurable,
    hW.hasLaw_sSup_brownianBridge.map_eq⟩

end PathLaw

/-! ### 3. Projective Time-Change Duality and Exact One-Sided Supremum Distribution -/

section ExactDistribution

private def projectiveTime (u : ℝ≥0) : ℝ≥0 :=
  ⟨(u : ℝ) / (1 + (u : ℝ)), by positivity⟩

private lemma projectiveTime_eq (u : ℝ≥0) :
    (⟨((1 : ℝ≥0) : ℝ) * (u : ℝ) / (((1 : ℝ≥0) : ℝ) + (u : ℝ)), by positivity⟩ : ℝ≥0) =
      projectiveTime u := by
  ext
  simp [projectiveTime]

private lemma projectiveTime_zero : projectiveTime 0 = 0 := by
  ext
  change ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = ((0 : ℝ≥0) : ℝ)
  simp

private lemma projectiveTime_lt_one (u : ℝ≥0) : projectiveTime u < 1 := by
  rw [← NNReal.coe_lt_coe]
  change (u : ℝ) / (1 + (u : ℝ)) < 1
  rw [div_lt_one (by positivity)]
  linarith [u.coe_nonneg]

private lemma continuous_projectiveTime : Continuous projectiveTime :=
  Continuous.nonnegMk
    (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
      fun u ↦ (add_pos_of_pos_of_nonneg one_pos u.coe_nonneg).ne') _

private lemma projectiveTime_div_one_sub {t : ℝ≥0} (ht : t < 1) :
    projectiveTime
      ⟨(t : ℝ) / (1 - (t : ℝ)),
        div_nonneg t.coe_nonneg (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)).le⟩ = t := by
  have hsub_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  ext
  change ((t : ℝ) / (1 - (t : ℝ))) / (1 + (t : ℝ) / (1 - (t : ℝ))) = (t : ℝ)
  field_simp [hsub_pos.ne']
  ring

private lemma projectiveBrownian_one_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    projectiveBrownian 1 W u ω = (1 + (u : ℝ)) * brownianBridge 1 W (projectiveTime u) ω := by
  rw [projectiveBrownian_of_pos (zero_lt_one : (0 : ℝ≥0) < 1), projectiveTime_eq, NNReal.coe_one,
    div_one]

private lemma continuous_brownianBridge_glued (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ brownianBridge 1 gluedWienerProcess t ω) := by
  simp_rw [brownianBridge_eq_min (zero_lt_one : (0 : ℝ≥0) < 1)]
  have hmin_cont : Continuous (fun t : ℝ≥0 ↦ min t 1) := continuous_id.min continuous_const
  exact ((continuous_gluedWienerProcess ω).comp hmin_cont).sub
    (((NNReal.continuous_coe.comp hmin_cont).div_const (1 : ℝ)).mul continuous_const)

private lemma continuous_projectiveBrownian_glued (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun u : ℝ≥0 ↦ projectiveBrownian 1 gluedWienerProcess u ω) := by
  simp_rw [projectiveBrownian_one_apply]
  exact (continuous_const.add NNReal.continuous_coe).mul
    ((continuous_brownianBridge_glued ω).comp continuous_projectiveTime)

private lemma projectiveBrownian_glued_zero (ω : ℕ → C(unitInterval, ℝ)) :
    projectiveBrownian 1 gluedWienerProcess 0 ω = 0 := by
  rw [projectiveBrownian_one_apply, projectiveTime_zero,
    brownianBridge_of_lt (zero_lt_one : (0 : ℝ≥0) < 1), gluedWienerProcess_zero]
  simp

private lemma measurable_projectiveBrownian_glued (u : ℝ≥0) :
    Measurable (projectiveBrownian 1 gluedWienerProcess u) := by
  have heq : projectiveBrownian 1 gluedWienerProcess u =
      fun ω ↦ (1 + (u : ℝ)) * brownianBridge 1 gluedWienerProcess (projectiveTime u) ω :=
    funext (projectiveBrownian_one_apply gluedWienerProcess u)
  rw [heq]
  refine Measurable.const_mul ?_ _
  have hbb : brownianBridge 1 gluedWienerProcess (projectiveTime u) =
      fun ω ↦ gluedWienerProcess (projectiveTime u) ω -
        (projectiveTime u : ℝ) / ((1 : ℝ≥0) : ℝ) * gluedWienerProcess 1 ω :=
    funext (brownianBridge_of_lt (projectiveTime_lt_one u) gluedWienerProcess)
  rw [hbb]
  exact (measurable_gluedWienerProcess (projectiveTime u)).sub
    ((measurable_gluedWienerProcess 1).const_mul _)

private lemma le_sSup_brownianBridge_glued_iff_levelPassageTime_lt_top
    {y : ℝ} (hy : 0 < y) (ω : ℕ → C(unitInterval, ℝ)) :
    y ≤ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω) '' Set.univ) ↔
      levelPassageTime
        (driftedBrownian (-y) 1 (projectiveBrownian 1 gluedWienerProcess)) y ω < ⊤ := by
  let g : C(unitInterval, ℝ) :=
    ⟨fun t ↦ brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω,
      (continuous_brownianBridge_glued ω).comp
        (Continuous.nonnegMk continuous_subtypeVal _)⟩
  have hsup_eq :
      sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
          brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω) '' Set.univ) =
        bridgePathSup g := rfl
  rw [hsup_eq, le_bridgePathSup_iff]
  -- Step 1: exclude `t = 1` where the bridge vanishes (`0 < y`).
  have step1 : (∃ t : unitInterval, y ≤ g t) ↔
      ∃ t : ℝ≥0, t < 1 ∧ y ≤ brownianBridge 1 gluedWienerProcess t ω := by
    constructor
    · rintro ⟨t, ht⟩
      have hne1 : t ≠ 1 := by
        rintro rfl
        have hg1 : g 1 = 0 :=
          (congrArg (fun s : ℝ≥0 ↦ brownianBridge 1 gluedWienerProcess s ω)
            unitInterval_one_mk_nnreal).trans (brownianBridge_self 1 gluedWienerProcess ω)
        linarith
      have hlt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h ↦ hne1 (Subtype.ext h))
      exact ⟨⟨t.val, t.property.1⟩, NNReal.coe_lt_coe.mp hlt1, ht⟩
    · rintro ⟨t, hlt1, ht⟩
      exact ⟨⟨t.val, t.val_nonneg, (NNReal.coe_lt_coe.mpr hlt1).le⟩, ht⟩
  -- Step 2: apply the Möbius time change `u = t / (1 - t)` to the drifted projective Brownian.
  have step2 : (∃ t : ℝ≥0, t < 1 ∧ y ≤ brownianBridge 1 gluedWienerProcess t ω) ↔
      ∃ u : ℝ≥0, y ≤ driftedBrownian (-y) 1 (projectiveBrownian 1 gluedWienerProcess) u ω := by
    constructor
    · rintro ⟨t, hlt1, ht⟩
      have hsub_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt1)
      let u : ℝ≥0 := ⟨(t : ℝ) / (1 - (t : ℝ)), div_nonneg t.coe_nonneg hsub_pos.le⟩
      have hB' : projectiveBrownian 1 gluedWienerProcess u ω =
          (1 + (u : ℝ)) * brownianBridge 1 gluedWienerProcess t ω := by
        rw [projectiveBrownian_one_apply, projectiveTime_div_one_sub hlt1]
      refine ⟨u, ?_⟩
      rw [driftedBrownian_apply, one_mul, hB']
      have hmul := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 1 + (u : ℝ) by positivity)
      linarith
    · rintro ⟨u, hu⟩
      have hpos : (0 : ℝ) < 1 + (u : ℝ) := by positivity
      rw [driftedBrownian_apply, one_mul, projectiveBrownian_one_apply] at hu
      refine ⟨projectiveTime u, projectiveTime_lt_one u, ?_⟩
      have hle :
          y * (1 + (u : ℝ)) ≤ (1 + (u : ℝ)) * brownianBridge 1 gluedWienerProcess
            (projectiveTime u) ω := by
        linarith
      rw [mul_comm (1 + (u : ℝ)) _] at hle
      exact (mul_le_mul_iff_left₀ hpos).mp hle
  -- Step 3: convert hitting of `[y, ∞)` on `[0, ∞)` to finiteness of `levelPassageTime`.
  have step3 :
      (∃ u : ℝ≥0, y ≤ driftedBrownian (-y) 1 (projectiveBrownian 1 gluedWienerProcess) u ω) ↔
        levelPassageTime
          (driftedBrownian (-y) 1 (projectiveBrownian 1 gluedWienerProcess)) y ω < ⊤ := by
    let X := driftedBrownian (-y) 1 (projectiveBrownian 1 gluedWienerProcess)
    have hX_cont : Continuous (X · ω) :=
      continuous_driftedBrownian (-y) 1 (continuous_projectiveBrownian_glued ω)
    constructor
    · rintro ⟨u, hu⟩
      have hτ_le : levelPassageTime X y ω ≤ (u : WithTop ℝ≥0) := by
        rw [levelPassageTime_le_iff_le_processRunningMax hX_cont u y]
        exact hu.trans (le_processRunningMax_of_mem_Icc hX_cont ⟨bot_le, le_rfl⟩)
      exact lt_of_le_of_lt hτ_le (WithTop.coe_lt_top u)
    · intro hlt
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      have hτ_le : levelPassageTime X y ω ≤ (u : WithTop ℝ≥0) := hu.symm.le
      rw [levelPassageTime_le_iff_le_processRunningMax hX_cont u y] at hτ_le
      obtain ⟨s, _, hs⟩ := exists_mem_Icc_eq_processRunningMax hX_cont u
      exact ⟨s, hτ_le.trans hs.symm.le⟩
  exact step1.trans (step2.trans step3)

private lemma stdBrownianBridgeMeasure_bridgePathSup_ge_of_pos {y : ℝ} (hy : 0 < y) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | y ≤ bridgePathSup γ} =
      Real.exp (-2 * y ^ 2) := by
  have hlaw := isBrownianReal_gluedWienerProcess.hasLaw_sSup_brownianBridge
  have hmeas_set : MeasurableSet (Set.Ici y) := measurableSet_Ici
  have hbridge_pre :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | y ≤ bridgePathSup γ} =
        ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgePathSup).real
          (Set.Ici y) := by
    simp_rw [measureReal_def]
    rw [Measure.map_apply continuous_bridgePathSup.measurable hmeas_set]
    rfl
  rw [hbridge_pre, ← hlaw.map_eq, measureReal_def,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set, ← measureReal_def]
  have hset_eq :
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
          brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω) '' Set.univ)) ⁻¹' Set.Ici y =
        {ω | levelPassageTime
          (driftedBrownian (-y) 1 (projectiveBrownian 1 gluedWienerProcess)) y ω < ⊤} := by
    ext ω
    exact le_sSup_brownianBridge_glued_iff_levelPassageTime_lt_top hy ω
  rw [hset_eq]
  let B' := projectiveBrownian 1 gluedWienerProcess
  have hB'_pre : IsPreBrownianReal B' stdWienerInfinitePi :=
    isPreBrownianReal_projectiveBrownian isPreBrownianReal_gluedWienerProcess
      (zero_lt_one : (0 : ℝ≥0) < 1)
  have hB'_smeas : ∀ t, StronglyMeasurable (B' t) := fun t ↦
    (measurable_projectiveBrownian_glued t).stronglyMeasurable
  have hB'_filt : IsFilteredPreBrownianReal (Filtration.natural B' hB'_smeas) B'
      stdWienerInfinitePi :=
    hB'_pre.isFilteredPreBrownianReal_natural hB'_smeas
  have hprob := hB'_filt.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg
    continuous_projectiveBrownian_glued projectiveBrownian_glued_zero
    (neg_lt_zero.mpr hy) hy
  dsimp only [B'] at hprob
  rwa [show 2 * (-y) * y = -2 * y ^ 2 by ring] at hprob

/-- **Exact one-sided upper tail of `bridgePathSup` under `stdBrownianBridgeMeasure`**:
for every `x ≥ 0`, `(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
{γ | x < bridgePathSup γ} = Real.exp (-2 * x ^ 2)`. -/
theorem stdBrownianBridgeMeasure_bridgePathSup_gt {x : ℝ} (hx : 0 ≤ x) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | x < bridgePathSup γ} =
      Real.exp (-2 * x ^ 2) := by
  let S : ℕ → Set C(unitInterval, ℝ) := fun n ↦
    {γ | x + 1 / ((n : ℝ) + 1) ≤ bridgePathSup γ}
  have hS_mono : Monotone S := fun m n hmn γ hγ ↦ by
    dsimp only [S, mem_ofPred_eq] at hγ ⊢
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hmn) le_rfl)
    linarith
  have hS_union : ⋃ n : ℕ, S n = {γ | x < bridgePathSup γ} := by
    ext γ
    simp only [Set.mem_iUnion, S, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by linarith⟩
  have htend : Tendsto
      (fun n : ℕ ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) (S n))
      atTop
      (𝓝 ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) {γ | x < bridgePathSup γ})) := by
    rw [← hS_union]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hS_mono
  have htend_real : Tendsto
      (fun n : ℕ ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real (S n))
      atTop (𝓝 ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
        {γ | x < bridgePathSup γ})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  have hval : ∀ n : ℕ,
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real (S n) =
        Real.exp (-2 * (x + 1 / ((n : ℝ) + 1)) ^ 2) := fun n ↦
    stdBrownianBridgeMeasure_bridgePathSup_ge_of_pos (by positivity)
  have htend_exp : Tendsto
      (fun n : ℕ ↦ Real.exp (-2 * (x + 1 / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 (Real.exp (-2 * x ^ 2))) := by
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have harg : Tendsto (fun n : ℕ ↦ -2 * (x + (1 : ℝ) / ((n : ℝ) + 1)) ^ 2)
        atTop (𝓝 (-2 * x ^ 2)) := by
      simpa using (tendsto_const_nhds.mul
        (((tendsto_const_nhds.add hseq).pow 2) : Tendsto _ _ (𝓝 ((x + 0) ^ 2))))
    exact (Real.continuous_exp.tendsto _).comp harg
  exact tendsto_nhds_unique (htend_real.congr fun n ↦ hval n) htend_exp

/-- **Exact one-sided CDF theorem for `stdBrownianBridgeMeasure`**: for every `x : ℝ`,
`(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | bridgePathSup γ ≤ x} =
  bridgeOneSidedCdf x`. -/
theorem stdBrownianBridgeMeasure_bridgePathSup_le (x : ℝ) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | bridgePathSup γ ≤ x} =
      bridgeOneSidedCdf x := by
  have hcomp : ∀ y : ℝ,
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | bridgePathSup γ ≤ y} +
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | y < bridgePathSup γ} =
          1 := fun y ↦ by
    have hmeas : MeasurableSet {γ : C(unitInterval, ℝ) | bridgePathSup γ ≤ y} :=
      (isClosed_le continuous_bridgePathSup continuous_const).measurableSet
    have hEq : {γ : C(unitInterval, ℝ) | bridgePathSup γ ≤ y}ᶜ =
        {γ : C(unitInterval, ℝ) | y < bridgePathSup γ} := by
      ext γ
      simp [not_le]
    simpa [hEq] using measureReal_add_measureReal_compl
      (μ := (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) hmeas
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hsub : {γ : C(unitInterval, ℝ) | bridgePathSup γ ≤ x} ⊆
        {γ : C(unitInterval, ℝ) | bridgePathSup γ ≤ 0} :=
      fun γ hγ ↦ (show bridgePathSup γ ≤ x from hγ).trans hx_neg.le
    have h0_gt := stdBrownianBridgeMeasure_bridgePathSup_gt (le_rfl : (0 : ℝ) ≤ 0)
    rw [zero_pow two_ne_zero, mul_zero, Real.exp_zero] at h0_gt
    have h0_le :
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
          {γ | bridgePathSup γ ≤ 0} = 0 := by linarith [hcomp 0]
    have hx_le0 :
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
          {γ | bridgePathSup γ ≤ x} ≤ 0 :=
      (measureReal_mono hsub).trans_eq h0_le
    rw [bridgeOneSidedCdf_of_nonpos hx_neg.le]
    exact le_antisymm hx_le0 measureReal_nonneg
  · have h0_gt := stdBrownianBridgeMeasure_bridgePathSup_gt (le_rfl : (0 : ℝ) ≤ 0)
    rw [zero_pow two_ne_zero, mul_zero, Real.exp_zero] at h0_gt
    rw [bridgeOneSidedCdf_zero]
    linarith [hcomp 0]
  · have hgt := stdBrownianBridgeMeasure_bridgePathSup_gt hx_pos.le
    rw [bridgeOneSidedCdf_of_pos hx_pos]
    linarith [hcomp x]

private lemma IsBrownianReal.measureReal_sSup_brownianBridge_mem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) ∈ s} =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
        {γ | bridgePathSup γ ∈ s} := by
  have hlaw := hW.hasLaw_sSup_brownianBridge
  rw [measureReal_def,
    show {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) ∈ s} =
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ)) ⁻¹' s from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hs, hlaw.map_eq,
    Measure.map_apply continuous_bridgePathSup.measurable hs, ← measureReal_def]
  rfl

/-- **One-sided bridge supremum CDF for any continuous real Brownian motion**:
for any `IsBrownianReal W P` and any `x : ℝ`,
`P.real {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
  brownianBridge 1 W ⟨t.1, t.2.1⟩ ω) '' Set.univ) ≤ x} = bridgeOneSidedCdf x`. -/
theorem IsBrownianReal.measureReal_sSup_brownianBridge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (x : ℝ) :
    P.real {ω | sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) ≤ x} =
      bridgeOneSidedCdf x :=
  (hW.measureReal_sSup_brownianBridge_mem measurableSet_Iic).trans
    (stdBrownianBridgeMeasure_bridgePathSup_le x)

/-- **One-sided bridge supremum upper tail for any continuous real Brownian motion**:
for any `IsBrownianReal W P` and any `x ≥ 0`,
`P.real {ω | x < sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
  brownianBridge 1 W ⟨t.1, t.2.1⟩ ω) '' Set.univ)} = Real.exp (-2 * x ^ 2)`. -/
theorem IsBrownianReal.measureReal_sSup_brownianBridge_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ)} =
      Real.exp (-2 * x ^ 2) :=
  (hW.measureReal_sSup_brownianBridge_mem measurableSet_Ioi).trans
    (stdBrownianBridgeMeasure_bridgePathSup_gt hx)

end ExactDistribution

/-! ### 4. Integrability and Exact Expectation `√(π / 8)` -/

section ExactExpectation

private lemma IsBrownianReal.ae_nonneg_sSup_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, 0 ≤ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
      brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) := by
  filter_upwards [hW.cont, ae_brownianBridge_zero hW.toIsPreBrownianReal 1] with ω hcont h0
  have hbdd : BddAbove ((fun t : Set.Icc (0 : ℝ) 1 ↦
      brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) := by
    have hbb_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) := by
      have heq : (fun t : Set.Icc (0 : ℝ) 1 ↦ brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) =
          fun t ↦ W ⟨t.val, t.property.1⟩ ω - t.val * W 1 ω := funext fun t ↦ by
        have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
            NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
        rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le, NNReal.coe_one, div_one]
        rfl
      rw [heq]
      exact (hcont.comp (Continuous.nonnegMk continuous_subtypeVal _)).sub
        (continuous_subtypeVal.mul continuous_const)
    exact (isCompact_univ.image hbb_cont).bddAbove
  have hzero_val :
      brownianBridge 1 W ⟨(0 : unitInterval).val, (0 : unitInterval).property.1⟩ ω = 0 := by
    have hz : (⟨(0 : unitInterval).val, (0 : unitInterval).property.1⟩ : ℝ≥0) = 0 := Nonneg.ext rfl
    exact (congrArg (fun s : ℝ≥0 ↦ brownianBridge 1 W s ω) hz).trans h0
  calc (0 : ℝ)
    _ = brownianBridge 1 W ⟨(0 : unitInterval).val, (0 : unitInterval).property.1⟩ ω :=
        hzero_val.symm
    _ ≤ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
          brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) :=
        le_csSup hbdd ⟨(0 : unitInterval), Set.mem_univ _, rfl⟩

/-- **Integrability of the one-sided Brownian bridge supremum** under any `IsBrownianReal W P`. -/
theorem IsBrownianReal.integrable_sSup_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    Integrable (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
      brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ)) P := by
  have : IsProbabilityMeasure P := ⟨by
    have hl := hW.toIsPreBrownianReal.hasLaw_eval 0
    rw [← Set.preimage_univ (f := W 0),
      ← Measure.map_apply_of_aemeasurable hl.aemeasurable MeasurableSet.univ,
      hl.map_eq, measure_univ]⟩
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
    brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ)
  let Spos : Ω → ℝ := fun ω ↦ max (S ω) 0
  have hS_aem : AEMeasurable S P := hW.hasLaw_sSup_brownianBridge.aemeasurable
  have hS_nn : 0 ≤ᵐ[P] S := hW.ae_nonneg_sSup_brownianBridge
  have hS_eq : S =ᵐ[P] Spos := hS_nn.mono fun ω hω ↦ (max_eq_left hω).symm
  have hSpos_aem : AEMeasurable Spos P := hS_aem.max aemeasurable_const
  have hSpos_nn : 0 ≤ᵐ[P] Spos := Eventually.of_forall fun ω ↦ le_max_right _ _
  have hkey := lintegral_eq_lintegral_meas_lt P hSpos_nn hSpos_aem
  have hmeas_eq : ∀ t : ℝ, 0 < t → P {ω | t < Spos ω} = ENNReal.ofReal (Real.exp (-2 * t ^ 2)) :=
    fun t ht ↦ by
      have hset : {ω | t < Spos ω} = {ω | t < S ω} := by
        ext ω
        simp only [mem_ofPred_eq, Spos, lt_max_iff]
        exact ⟨fun h ↦ h.resolve_right (not_lt.mpr ht.le), Or.inl⟩
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
        hW.measureReal_sSup_brownianBridge_gt ht.le]
  have hlint_lt : ∫⁻ ω, ‖Spos ω‖ₑ ∂P < ⊤ := by
    have hnorm : (fun ω ↦ ‖Spos ω‖ₑ) = fun ω ↦ ENNReal.ofReal (Spos ω) :=
      funext fun ω ↦ Real.eNorm_eq_ofReal (le_max_right _ _)
    rw [hnorm, hkey]
    have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) (Set.Ioi 0) :=
      integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 2)
    have hcongr : ∫⁻ t in Set.Ioi 0, P {ω | t < Spos ω} =
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-2 * t ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hmeas_eq t ht
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  exact (Integrable.congr ⟨hSpos_aem.aestronglyMeasurable, hlint_lt⟩ hS_eq.symm)

/-- **Exact expected one-sided supremum of the standard Brownian bridge**:
for any `IsBrownianReal W P`,
`∫ ω, sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ brownianBridge 1 W ⟨t.1, t.2.1⟩ ω) '' Set.univ) ∂P =
  Real.sqrt (Real.pi / 8)`. -/
theorem IsBrownianReal.integral_sSup_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    ∫ ω, sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨t.val, t.property.1⟩ ω) '' Set.univ) ∂P =
      Real.sqrt (Real.pi / 8) := by
  have hint := hW.integrable_sSup_brownianBridge
  rw [hint.integral_eq_integral_meas_lt hW.ae_nonneg_sSup_brownianBridge]
  have hcongr : (fun t : ℝ ↦ P.real {ω | t < sSup ((fun s : Set.Icc (0 : ℝ) 1 ↦
        brownianBridge 1 W ⟨s.val, s.property.1⟩ ω) '' Set.univ)}) =ᶠ[ae (volume.restrict
            (Set.Ioi 0))]
      fun t : ℝ ↦ Real.exp (-2 * t ^ 2) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      hW.measureReal_sSup_brownianBridge_gt (le_of_lt ht)
  rw [integral_congr_ae hcongr, integral_gaussian_Ioi 2, div_eq_mul_inv]
  have hhalf : (2 : ℝ)⁻¹ = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hhalf, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

end ExactExpectation

end ProbabilityTheory
