module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Short-Time Ball Retention and Tube Positivity for Euclidean Brownian Motion

This module develops quantitative short-time exit bounds, independent unit-exponential killing
asymptotics, and uniform positive-tube lower bounds for one-dimensional (`IsBrownianReal`) and
multidimensional (`IsBrownianVector`) Euclidean Brownian motions:

1. **Rational-time measurability and one-dimensional two-sided supremum tail bound**:
   for any `IsBrownianReal B P` (without assuming everywhere continuity or a pre-specified
   filtration), the closed-ball retention and strict-exit events on `[0, h]` coincide `P`-almost
   surely with countable rational-time events (hence are `NullMeasurableSet`), and Bachelier's
   reflection law together with the Chernoff Gaussian tail bound gives for all `0 < a`, `0 < h`:
   `P.real {ω | ∃ s ≤ h, a < |B s ω|} ≤ 4 * P.real {ω | a ≤ B h ω} ≤ 4 * exp (-a^2 / (2 * h))`.
2. **Multidimensional short-time ball exit bound and $o(h)$ decay**:
   for `IsBrownianVector W P` on `EuclideanSpace ℝ ι` (`[Fintype ι]`), `0 < ρ`, `0 < h`, the
   coordinate union bound yields
   `P.real {ω | ∃ s ≤ h, ρ < ‖W s ω‖} ≤ 4 * d * exp (-ρ^2 / (2 * d * h))`
   (when `Nonempty ι`, and `= 0` when `IsEmpty ι`), hence
   `P.real {exit ball ρ on [0, h]} / h → 0` as `h → 0+`.
3. **Independent `Exp(1)` lifetime with ball retention**:
   for `E : Ω → ℝ` with `HasLaw E (expMeasure 1) P` independent of `W`, the survival-and-stay
   probability `P.real {h < E ∧ ∀ s ≤ h, ‖W_s‖ ≤ ρ}` factors as `exp (-h) * P.real {stay}` and
   satisfies `(1 - P.real {survive ∧ stay}) / h → 1` as `h → 0+`, while for `κ ∈ [0, 1]` the
   death-in-`(κ h, h]`-and-stay probability factors as `(exp (-κ h) - exp (-h)) * P.real {stay}`
   and satisfies `P.real {death in (κ h, h] ∧ stay} / h → 1 - κ` as `h → 0+`.
4. **Small-ball corridor positivity and uniform tube positivity**:
   an `N`-step corridor induction proves `0 < P.real {∀ s ≤ T, |B s| ≤ δ}` for every
   `δ > 0`, `T : ℝ≥0`, yielding uniform target-tube lower bounds for 1D `IsBrownianReal`,
   multidimensional `IsBrownianVector`, and `IsBrownianVector` paired with an independent `Exp(1)`
   lifetime.
5. **Domain-authentic `[Nontrivial]` positive and negative witnesses**:
   explicit realization on `piGluedWienerMeasure (Fin 2)` and its product with `expMeasure 1`,
   together with a sharp degenerate-radius (`ρ = 0`, `T > 0`) zero-probability witness.

## Main declarations

* `ProbabilityTheory.ratGridIcc`, `ProbabilityTheory.ratGridIcc_def`,
  `ProbabilityTheory.IsBrownianReal.ae_eq_rat_stay_Icc`,
  `ProbabilityTheory.IsBrownianReal.nullMeasurableSet_stay_Icc`,
  `ProbabilityTheory.IsBrownianReal.nullMeasurableSet_exit_Icc`,
  `ProbabilityTheory.IsBrownianReal.probReal_exit_Icc_le_four_mul`,
  `ProbabilityTheory.IsBrownianReal.probReal_exit_Icc_le_four_mul_exp`,
  `ProbabilityTheory.IsBrownianReal.tendsto_probReal_exit_Icc_div_zero`.
* `TauCeti.Probability.IsBrownianVector.ae_eq_rat_stay_ball`,
  `TauCeti.Probability.IsBrownianVector.nullMeasurableSet_stay_ball`,
  `TauCeti.Probability.IsBrownianVector.nullMeasurableSet_exit_ball`,
  `ProbabilityTheory.probReal_exit_ball_eq_zero_of_isEmpty`,
  `TauCeti.Probability.IsBrownianVector.probReal_exit_ball_le_four_mul_card_mul_exp`,
  `TauCeti.Probability.IsBrownianVector.tendsto_probReal_exit_ball_div_zero`.
* `TauCeti.Probability.IsBrownianVector.probReal_survive_and_stay_ball_eq`,
  `TauCeti.Probability.IsBrownianVector.tendsto_one_sub_probReal_survive_and_stay_ball_div`,
  `TauCeti.Probability.IsBrownianVector.probReal_death_Ioc_and_stay_ball_eq`,
  `TauCeti.Probability.IsBrownianVector.tendsto_probReal_death_Ioc_and_stay_ball_div`.
* `ProbabilityTheory.IsBrownianReal.probReal_stay_Icc_pos`,
  `ProbabilityTheory.IsBrownianReal.exists_pos_le_probReal_tube`,
  `TauCeti.Probability.IsBrownianVector.probReal_stay_ball_pos`,
  `TauCeti.Probability.IsBrownianVector.exists_pos_le_probReal_tube`,
  `TauCeti.Probability.IsBrownianVector.exists_pos_le_probReal_survive_and_tube`.
* `ProbabilityTheory.exists_nontrivial_euclideanStayBall_witness`,
  `TauCeti.Probability.IsBrownianVector.probReal_stay_ball_zero_eq_zero`.

## References

* Xi Wang, Victor Solo, *Geometry-preserving Numerical Scheme for Riemannian Stochastic
  Differential Equations*, arXiv:2504.12631 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Clean Continuous Version and Rational-Time Characterization -/

section CleanVersionAndRational

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Countable dense subset of `[a, b] ⊆ ℝ≥0` consisting of endpoints `a, b` together with
nonnegative rationals in `[a, b]`. -/
def ratGridIcc (a b : ℝ≥0) : Set ℝ≥0 :=
  ({a, b} ∪ Set.range (fun q : ℚ ↦ Real.toNNReal (q : ℝ))) ∩ Icc a b

/-- Definitional unfolding of `ratGridIcc`. -/
theorem ratGridIcc_def (a b : ℝ≥0) :
    ratGridIcc a b = ({a, b} ∪ Set.range (fun q : ℚ ↦ Real.toNNReal (q : ℝ))) ∩ Icc a b := rfl

/-- Membership characterization for `ratGridIcc`. -/
@[simp, grind =]
theorem mem_ratGridIcc_iff {a b s : ℝ≥0} :
    s ∈ ratGridIcc a b ↔
      (s = a ∨ s = b ∨ ∃ q : ℚ, Real.toNNReal (q : ℝ) = s) ∧ a ≤ s ∧ s ≤ b := by
  simp only [ratGridIcc_def, mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff,
    mem_range, mem_Icc, or_assoc]

/-- `ratGridIcc a b` is countable. -/
theorem countable_ratGridIcc (a b : ℝ≥0) : (ratGridIcc a b).Countable :=
  (((Set.to_countable _).union (Set.countable_range _)).mono inter_subset_left)

private lemma dense_ratGridIcc_in_Icc {a b : ℝ≥0} (hab : a ≤ b) :
    Icc a b ⊆ closure (ratGridIcc a b) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · exact subset_closure (mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩)
  rcases eq_or_lt_of_le hs.2 with rfl | hsb
  · exact subset_closure (mem_ratGridIcc_iff.mpr ⟨Or.inr (Or.inl rfl), hab, le_rfl⟩)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (max_lt (NNReal.coe_lt_coe.mpr has) (sub_lt_self (s : ℝ) hε))
  have hq_nn : 0 ≤ (q : ℝ) :=
    (NNReal.coe_nonneg a).trans (le_of_lt ((le_max_left _ _).trans_lt hq1))
  have hq_le_s : Real.toNNReal (q : ℝ) ≤ s := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]; exact hq2.le
  have ha_le_q : a ≤ Real.toNNReal (q : ℝ) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]
    exact ((le_max_left _ _).trans_lt hq1).le
  refine ⟨Real.toNNReal (q : ℝ),
    mem_ratGridIcc_iff.mpr ⟨Or.inr (Or.inr ⟨q, rfl⟩), ha_le_q, hq_le_s.trans hs.2⟩, ?_⟩
  rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_nonneg (sub_nonneg.mpr hq2.le)]
  have h1 : (s : ℝ) - ε < (q : ℝ) := (le_max_right _ _).trans_lt hq1
  linarith

private lemma forall_Icc_le_iff_forall_ratGridIcc {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {a b : ℝ≥0} (hab : a ≤ b) (r : ℝ) :
    (∀ s : ℝ≥0, a ≤ s → s ≤ b → g s ≤ r) ↔ ∀ s ∈ ratGridIcc a b, g s ≤ r := by
  refine ⟨fun h s hs ↦ h s (mem_ratGridIcc_iff.mp hs).2.1 (mem_ratGridIcc_iff.mp hs).2.2,
    fun h s has hsb ↦ ?_⟩
  have hsub : ratGridIcc a b ⊆ {t : ℝ≥0 | g t ≤ r} := h
  exact closure_minimal hsub (isClosed_le hg continuous_const)
    (dense_ratGridIcc_in_Icc hab ⟨has, hsb⟩)

/-- Every `IsBrownianReal B P` admits a `P`-indistinguishable version `W` with everywhere-continuous
sample paths, `W 0 = 0` everywhere, and measurable coordinates `W t`. -/
private lemma isBrownianReal_exists_clean_version (hB : IsBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W P ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ ω, W 0 ω = 0) ∧ (∀ t, Measurable (W t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  have hN₀_null : P N₀ = 0 := (measure_toMeasurable _).trans (ae_iff.mp hB.cont)
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ := compl_mem_ae_iff.mpr hN₀_null
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else B t ω
  have hW₀_cont (ω : Ω) : Continuous (W₀ · ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [W₀, ite_eq_left hω] using continuous_const
    · have hc : Continuous (B · ω) := by
        by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      simpa only [W₀, ite_eq_right hω] using hc
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W₀ t ω, hW₀_cont ω⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      (hB.aemeasurable t).congr (hN₀_ae.mono fun ω hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ≥0, ℝ) := hf_ae.mk f
  have hN₁_null : P (toMeasurable P {ω | f' ω 0 ≠ 0}) = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hN₀_ae, hB.eval_zero_ae_eq_zero, hf_ae.ae_eq_mk] with ω hω h0 hmk
    have hval : f ω 0 = f' ω 0 := congrFun (congrArg DFunLike.coe hmk) 0
    have hfw : f ω 0 = B 0 ω := ite_eq_right hω
    simpa only [not_not, ← hval, hfw] using h0
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₁ then 0 else f' ω t
  have hW_cont (ω : Ω) : Continuous (W · ω) := by
    by_cases hω : ω ∈ N₁
    · simpa only [W, ite_eq_left hω] using continuous_const
    · simpa only [W, ite_eq_right hω] using (f' ω).continuous
  have hW_zero (ω : Ω) : W 0 ω = 0 := by
    by_cases hω : ω ∈ N₁
    · exact ite_eq_left hω
    · rw [show W 0 ω = f' ω 0 from ite_eq_right hω]
      by_contra hne; exact hω (subset_toMeasurable P _ hne)
  have hW_meas (t : ℝ≥0) : Measurable (W t) :=
    Measurable.ite (measurableSet_toMeasurable P _) measurable_const
      ((ContinuousMap.measurable_eval t).comp hf_ae.measurable_mk)
  have hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := by
    filter_upwards [hN₀_ae, compl_mem_ae_iff.mpr hN₁_null, hf_ae.ae_eq_mk] with ω h0 h1 hmk t
    have hval : f ω t = f' ω t := congrFun (congrArg DFunLike.coe hmk) t
    have h1' : ω ∉ N₁ := h1
    change B t ω = if ω ∈ N₁ then 0 else f' ω t
    rw [ite_eq_right h1', ← hval]
    exact (ite_eq_right h0).symm
  exact ⟨W, ⟨hB.toIsPreBrownianReal.congr fun t ↦ hBW.mono fun _ h ↦ h t,
    Eventually.of_forall hW_cont⟩, hW_cont, hW_zero, hW_meas, hBW⟩

/-- For a one-dimensional Brownian motion `B`, staying in `[-r, r]` on `[0, h]` coincides
`P`-almost surely with the countable rational-time intersection over `ratGridIcc 0 h`. -/
theorem IsBrownianReal.ae_eq_rat_stay_Icc (hB : IsBrownianReal B P) (h : ℝ≥0) (r : ℝ) :
    {ω | ∀ s : ℝ≥0, s ≤ h → |B s ω| ≤ r} =ᵐ[P]
      ⋂ s : ratGridIcc 0 h, {ω | |B s.val ω| ≤ r} := by
  filter_upwards [hB.cont] with ω hω
  have hiff := forall_Icc_le_iff_forall_ratGridIcc (g := fun s ↦ |B s ω|)
    (continuous_abs.comp hω) (zero_le (a := h)) r
  simp only [zero_le, true_imp_iff] at hiff
  simpa only [mem_ofPred_eq, mem_iInter, Subtype.forall] using hiff

/-- Null-measurability of the closed-corridor retention event `{∀ s ≤ h, |B s| ≤ r}`. -/
theorem IsBrownianReal.nullMeasurableSet_stay_Icc (hB : IsBrownianReal B P) (h : ℝ≥0) (r : ℝ) :
    NullMeasurableSet {ω | ∀ s : ℝ≥0, s ≤ h → |B s ω| ≤ r} P := by
  have : Countable (ratGridIcc 0 h) := (countable_ratGridIcc 0 h).to_subtype
  have hmeas : NullMeasurableSet (⋂ s : ratGridIcc 0 h, {ω | |B s.val ω| ≤ r}) P :=
    NullMeasurableSet.iInter fun s ↦
      (continuous_abs.measurable.comp_aemeasurable
          (hB.aemeasurable s.val)).nullMeasurableSet_preimage
        measurableSet_Iic
  exact hmeas.congr (hB.ae_eq_rat_stay_Icc h r).symm

/-- Null-measurability of the strict-exit event `{∃ s ≤ h, r < |B s|}`. -/
theorem IsBrownianReal.nullMeasurableSet_exit_Icc (hB : IsBrownianReal B P) (h : ℝ≥0) (r : ℝ) :
    NullMeasurableSet {ω | ∃ s : ℝ≥0, s ≤ h ∧ r < |B s ω|} P := by
  have hcompl : {ω | ∃ s : ℝ≥0, s ≤ h ∧ r < |B s ω|} =
      {ω | ∀ s : ℝ≥0, s ≤ h → |B s ω| ≤ r}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl]
  exact (hB.nullMeasurableSet_stay_Icc h r).compl

end CleanVersionAndRational

/-! ### 2. Short-Time Supremum Exit Bounds (1D and $d$-Dimensional) -/

section ShortTimeExitBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma gaussianReal_real_Ici_le_exp {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Ici a) ≤ Real.exp (-a ^ 2 / (2 * (v : ℝ))) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv.ne'
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hQ : (gaussianReal 0 v).real (Ici a) = gaussianQ (a / Real.sqrt (v : ℝ)) := by
    rw [measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_gaussianReal_eq_cdf 0 hv.ne' a,
      zero_sub, neg_div, gaussianQ_eq_cdf_neg]
  rw [hQ]
  have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg ha hsqrt_pos.le)
  have hexp_eq : -((a / Real.sqrt (v : ℝ)) ^ 2) / 2 = -a ^ 2 / (2 * (v : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hv_pos.le]; field_simp [hv_pos.ne']
  rw [hexp_eq] at hch
  linarith [Real.exp_pos (-a ^ 2 / (2 * (v : ℝ)))]

/-- **One-dimensional two-sided Brownian reflection bound**: for any `IsBrownianReal B P`,
`0 < a`, and `0 < h`,
`P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} ≤ 4 * P.real {ω | a ≤ B h ω}`. -/
theorem IsBrownianReal.probReal_exit_Icc_le_four_mul (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {h : ℝ≥0} (hh : 0 < h) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} ≤ 4 * P.real {ω | a ≤ B h ω} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := isBrownianReal_exists_clean_version hB
  let hms : ∀ t, StronglyMeasurable (W t) := fun t ↦ (hW_meas t).stronglyMeasurable
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  have hWneg_filt :=
    hW_bm.toIsPreBrownianReal.neg.isFilteredPreBrownianReal_natural fun t ↦ (hms t).neg
  have hWneg_cont : ∀ ω, Continuous ((-W) · ω) := fun ω ↦ (hW_cont ω).neg
  have hWneg_zero : ∀ ω, (-W) 0 ω = 0 := fun ω ↦ by simp [hW_zero ω]
  have hpos_refl := hW_filt.measure_le_processRunningMax_eq_two_mul hW_cont hW_zero hh ha.le
  have hneg_refl :=
    hWneg_filt.measure_le_processRunningMax_eq_two_mul hWneg_cont hWneg_zero hh ha.le
  have hset_ae : {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} =ᵐ[P]
      {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |W s ω|} :=
    hBW.mono fun _ hω ↦ by simp only [mem_ofPred_eq, hω]
  have hsub : {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |W s ω|} ⊆
      {ω | a ≤ processRunningMax W h ω} ∪ {ω | a ≤ processRunningMax (-W) h ω} := by
    rintro ω ⟨s, hsh, hs⟩
    rcases lt_or_ge 0 (W s ω) with hWs | hWs
    · left; rw [abs_of_pos hWs] at hs
      exact hs.le.trans (le_processRunningMax_of_mem_Icc (hW_cont ω) ⟨zero_le, hsh⟩)
    · right; rw [abs_of_nonpos hWs] at hs
      exact hs.le.trans (le_processRunningMax_of_mem_Icc (hWneg_cont ω) ⟨zero_le, hsh⟩)
  have hsymm : P {ω | a ≤ (-W) h ω} = P {ω | a ≤ W h ω} := by
    rw [(hWneg_filt.hasLaw_eval h).measure_eq measurableSet_Ici,
      (hW_filt.hasLaw_eval h).measure_eq measurableSet_Ici]
  have hBW_tail : P {ω | a ≤ W h ω} = P {ω | a ≤ B h ω} :=
    measure_congr (hBW.mono fun _ hω ↦ by simp only [mem_ofPred_eq, hω h])
  have hle_enn : P {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} ≤ 4 * P {ω | a ≤ B h ω} := by
    calc P {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|}
        = P {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |W s ω|} := measure_congr hset_ae
      _ ≤ P ({ω | a ≤ processRunningMax W h ω} ∪ {ω | a ≤ processRunningMax (-W) h ω}) :=
          measure_mono hsub
      _ ≤ P {ω | a ≤ processRunningMax W h ω} + P {ω | a ≤ processRunningMax (-W) h ω} :=
          measure_union_le _ _
      _ = 2 * P {ω | a ≤ W h ω} + 2 * P {ω | a ≤ (-W) h ω} := by rw [hpos_refl, hneg_refl]
      _ = 4 * P {ω | a ≤ B h ω} := by rw [hsymm, hBW_tail]; ring
  rw [measureReal_def, measureReal_def]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top P _)) hle_enn
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using htoReal

/-- **One-dimensional exponential short-time exit bound**: for any `IsBrownianReal B P`,
`0 < a`, and `0 < h`,
`P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} ≤ 4 * Real.exp (-a ^ 2 / (2 * (h : ℝ)))`. -/
theorem IsBrownianReal.probReal_exit_Icc_le_four_mul_exp (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {h : ℝ≥0} (hh : 0 < h) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} ≤
      4 * Real.exp (-a ^ 2 / (2 * (h : ℝ))) := by
  have h1 := hB.probReal_exit_Icc_le_four_mul ha hh
  have h2 : P.real {ω | a ≤ B h ω} = (gaussianReal 0 h).real (Ici a) :=
    (hB.hasLaw_eval h).measureReal_eq measurableSet_Ici
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (gaussianReal_real_Ici_le_exp hh ha.le) (by norm_num))

private lemma tendsto_exp_neg_div_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℝ≥0 ↦ Real.exp (-c / (h : ℝ)) / (h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hle : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,
      0 ≤ Real.exp (-c / (h : ℝ)) / (h : ℝ) ∧
        Real.exp (-c / (h : ℝ)) / (h : ℝ) ≤ 2 * (h : ℝ) / c ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    refine ⟨by positivity, ?_⟩
    set x : ℝ := c / (h : ℝ) with hx_def
    have hx_pos : 0 < x := div_pos hc hh_pos
    have hq : x ^ 2 / 2 ≤ Real.exp x := by
      linarith [Real.quadratic_le_exp_of_nonneg hx_pos.le]
    have hexp_inv : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx_pos)]
      nlinarith
    rw [show -c / (h : ℝ) = -x by rw [hx_def, neg_div]]
    calc Real.exp (-x) / (h : ℝ)
        ≤ (2 / x ^ 2) / (h : ℝ) := div_le_div_of_nonneg_right hexp_inv hh_pos.le
      _ = 2 * (h : ℝ) / c ^ 2 := by rw [hx_def]; field_simp [hc.ne', hh_pos.ne']
  have hupper : Tendsto (fun h : ℝ≥0 ↦ 2 * (h : ℝ) / c ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = 2 * ((0 : ℝ≥0) : ℝ) / c ^ 2 by simp]
    exact (((NNReal.continuous_coe.tendsto 0).const_mul 2).div_const (c ^ 2)).mono_left
      nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- **One-dimensional short-time exit probability is `o(h)`**: for `0 < a`,
`P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} / h → 0` as `h → 0+`. -/
theorem IsBrownianReal.tendsto_probReal_exit_Icc_div_zero (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℝ≥0 ↦ P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} / (h : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun h : ℝ≥0 ↦ 4 * (Real.exp (-(a ^ 2 / 2) / (h : ℝ)) / (h : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_exp_neg_div_div_nhdsGT_zero (by positivity : 0 < a ^ 2 / 2)).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_nhdsWithin_of_forall fun h _ ↦ div_nonneg measureReal_nonneg (NNReal.coe_nonneg h))
    ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
  have hbd := hB.probReal_exit_Icc_le_four_mul_exp ha hh
  rw [show -a ^ 2 / (2 * (h : ℝ)) = -(a ^ 2 / 2) / (h : ℝ) by ring] at hbd
  calc P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ a < |B s ω|} / (h : ℝ)
      ≤ (4 * Real.exp (-(a ^ 2 / 2) / (h : ℝ))) / (h : ℝ) :=
        div_le_div_of_nonneg_right hbd hh_pos.le
    _ = 4 * (Real.exp (-(a ^ 2 / 2) / (h : ℝ)) / (h : ℝ)) := mul_div_assoc _ _ _

variable {ι : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ}

/-- When `ι` is empty, the Euclidean displaced process is identically `0`, so the exit probability
outside any positive radius `ρ > 0` vanishes. -/
theorem probReal_exit_ball_eq_zero_of_isEmpty [IsEmpty ι]
    (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω) {ρ : ℝ} (hρ : 0 < ρ) (h : ℝ≥0) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} = 0 := by
  have hempty : {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    intro s _
    have hzero : euclideanDisplacedProcess 0 W s ω = 0 := by ext i; exact isEmptyElim i
    rw [hzero, norm_zero]
    exact hρ.le
  rw [hempty, measureReal_empty]

end ShortTimeExitBounds

end ProbabilityTheory

namespace TauCeti.Probability

section ShortTimeExitBoundsVec

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ι : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ}

/-- For a multidimensional independent Brownian motion `W`, staying inside the closed Euclidean
ball of radius `ρ` on `[0, h]` coincides `P`-almost surely with the countable rational-time
intersection over `ratGridIcc 0 h`. -/
theorem IsBrownianVector.ae_eq_rat_stay_ball (hW : IsBrownianVector W P) (h : ℝ≥0) (ρ : ℝ) :
    {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =ᵐ[P]
      ⋂ s : ratGridIcc 0 h, {ω | ‖euclideanDisplacedProcess 0 W s.val ω‖ ≤ ρ} := by
  filter_upwards [ae_all_iff.mpr fun i ↦ hW.ae_continuous i] with ω hω
  have hcont_vec : Continuous (fun s : ℝ≥0 ↦ euclideanDisplacedProcess 0 W s ω) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuous_const.add (hω i))
  have hiff := forall_Icc_le_iff_forall_ratGridIcc hcont_vec.norm (zero_le (a := h)) ρ
  simp only [zero_le, true_imp_iff] at hiff
  simpa only [mem_ofPred_eq, mem_iInter, Subtype.forall] using hiff

/-- Null-measurability of the multidimensional closed-ball retention event on `[0, h]`. -/
theorem IsBrownianVector.nullMeasurableSet_stay_ball (hW : IsBrownianVector W P)
    (h : ℝ≥0) (ρ : ℝ) :
    NullMeasurableSet {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} P := by
  have : Countable (ratGridIcc 0 h) := (countable_ratGridIcc 0 h).to_subtype
  have hmeas : NullMeasurableSet
      (⋂ s : ratGridIcc 0 h, {ω | ‖euclideanDisplacedProcess 0 W s.val ω‖ ≤ ρ}) P := by
    refine NullMeasurableSet.iInter fun s ↦ ?_
    have hpi : AEMeasurable (fun ω (i : ι) ↦ (0 : EuclideanSpace ℝ ι) i + W i s.val ω) P :=
      AEMeasurable.of_eval fun i ↦
        aemeasurable_const.add (hW.aemeasurable i s.val)
    have hnorm : AEMeasurable (fun ω ↦ ‖euclideanDisplacedProcess 0 W s.val ω‖) P :=
      continuous_norm.measurable.comp_aemeasurable
        ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable hpi)
    exact hnorm.nullMeasurableSet_preimage measurableSet_Iic
  exact hmeas.congr (hW.ae_eq_rat_stay_ball h ρ).symm

/-- Null-measurability of the multidimensional strict ball-exit event on `[0, h]`. -/
theorem IsBrownianVector.nullMeasurableSet_exit_ball (hW : IsBrownianVector W P)
    (h : ℝ≥0) (ρ : ℝ) :
    NullMeasurableSet {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} P := by
  have hcompl : {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} =
      {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl]
  exact (hW.nullMeasurableSet_stay_ball h ρ).compl

/-- **Multidimensional exponential short-time exit bound**: for `IsBrownianVector W P` with
`[Nonempty ι]`, `0 < ρ`, and `0 < h`,
`P.real {ω | ∃ s ≤ h, ρ < ‖W s ω‖} ≤ 4 * d * Real.exp (-ρ ^ 2 / (2 * d * h))`. -/
theorem IsBrownianVector.probReal_exit_ball_le_four_mul_card_mul_exp [Nonempty ι]
    (hW : IsBrownianVector W P) {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ≥0} (hh : 0 < h) :
    P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} ≤
      4 * (Fintype.card ι : ℝ) * Real.exp (-ρ ^ 2 / (2 * (Fintype.card ι : ℝ) * (h : ℝ))) := by
  have := hW.isProbabilityMeasure
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha_pos : 0 < ρ / Real.sqrt (Fintype.card ι : ℝ) := div_pos hρ (Real.sqrt_pos.mpr hd_pos)
  have hsub : {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} ⊆
      ⋃ i : ι, {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ / Real.sqrt (Fintype.card ι : ℝ) < |W i s ω|} := by
    rintro ω ⟨s, hsh, hs⟩
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    have hsq : ‖euclideanDisplacedProcess 0 W s ω‖ ^ 2 ≤ ρ ^ 2 := by
      rw [norm_sq_euclideanDisplacedProcess, squaredBesselProcess_apply]
      calc ∑ i : ι, ((0 : EuclideanSpace ℝ ι) i + W i s ω) ^ 2
          = ∑ i : ι, |W i s ω| ^ 2 := by simp [sq_abs]
        _ ≤ ∑ _i : ι, (ρ / Real.sqrt (Fintype.card ι : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hnot i s hsh) 2
        _ = (Fintype.card ι : ℝ) * (ρ ^ 2 / (Fintype.card ι : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
        _ = ρ ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
    have hle : ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ := by
      nlinarith [norm_nonneg (euclideanDisplacedProcess 0 W s ω)]
    exact hs.not_ge hle
  have hexp_eq : -(ρ / Real.sqrt (Fintype.card ι : ℝ)) ^ 2 / (2 * (h : ℝ)) =
      -ρ ^ 2 / (2 * (Fintype.card ι : ℝ) * (h : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hd_pos.ne', (NNReal.coe_pos.mpr hh).ne']
  calc P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖}
      ≤ P.real (⋃ i : ι,
          {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ / Real.sqrt (Fintype.card ι : ℝ) < |W i s ω|}) :=
        measureReal_mono hsub
    _ ≤ ∑ i : ι,
          P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ / Real.sqrt (Fintype.card ι : ℝ) < |W i s ω|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 4 * Real.exp (-ρ ^ 2 / (2 * (Fintype.card ι : ℝ) * (h : ℝ))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← hexp_eq]
        exact (hW.isBrownianReal i).probReal_exit_Icc_le_four_mul_exp ha_pos hh
    _ = 4 * (Fintype.card ι : ℝ) * Real.exp (-ρ ^ 2 / (2 * (Fintype.card ι : ℝ) * (h : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Multidimensional short-time ball exit probability is `o(h)`**: for `IsBrownianVector W P`
and any `ρ > 0`,
`P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} / h → 0` as `h → 0+`. -/
theorem IsBrownianVector.tendsto_probReal_exit_ball_div_zero (hW : IsBrownianVector W P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun h : ℝ≥0 ↦
        P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} / (h : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine tendsto_const_nhds.congr fun h ↦ ?_
    rw [probReal_exit_ball_eq_zero_of_isEmpty W P hρ h, zero_div]
  · have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hc : 0 < ρ ^ 2 / (2 * (Fintype.card ι : ℝ)) := by positivity
    have hupper : Tendsto
        (fun h : ℝ≥0 ↦
          (4 * (Fintype.card ι : ℝ)) *
            (Real.exp (-(ρ ^ 2 / (2 * (Fintype.card ι : ℝ))) / (h : ℝ)) / (h : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_div_nhdsGT_zero hc).const_mul (4 * (Fintype.card ι : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_nhdsWithin_of_forall fun h _ ↦
        div_nonneg measureReal_nonneg (NNReal.coe_nonneg h)) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    have hbd := hW.probReal_exit_ball_le_four_mul_card_mul_exp hρ hh
    rw [show -ρ ^ 2 / (2 * (Fintype.card ι : ℝ) * (h : ℝ)) =
        -(ρ ^ 2 / (2 * (Fintype.card ι : ℝ))) / (h : ℝ) by ring] at hbd
    calc P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} / (h : ℝ)
        ≤ (4 * (Fintype.card ι : ℝ) *
            Real.exp (-(ρ ^ 2 / (2 * (Fintype.card ι : ℝ))) / (h : ℝ))) / (h : ℝ) :=
          div_le_div_of_nonneg_right hbd hh_pos.le
      _ = 4 * (Fintype.card ι : ℝ) *
            (Real.exp (-(ρ ^ 2 / (2 * (Fintype.card ι : ℝ))) / (h : ℝ)) / (h : ℝ)) :=
          mul_div_assoc _ _ _

end ShortTimeExitBoundsVec

/-! ### 3. Independent Unit-Exponential Lifetime and Ball-Retention Asymptotics -/

section ExponentialLifetimeRetention

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ι → ℝ≥0 → Ω → ℝ} {E : Ω → ℝ}

private lemma probReal_inter_stay_ball_eq_mul (hW : IsBrownianVector W P)
    (hIndep : IndepFun (fun ω i t ↦ W i t ω) E P) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ℝ≥0) (ρ : ℝ) :
    P.real {ω | E ω ∈ S ∧ ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =
      P.real (E ⁻¹' S) *
        P.real {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} := by
  have := hW.isProbabilityMeasure
  have : Countable (ratGridIcc 0 h) := (countable_ratGridIcc 0 h).to_subtype
  let Bset : Set (ι → ℝ≥0 → ℝ) :=
    ⋂ s : ratGridIcc 0 h,
      {f | ‖WithLp.toLp 2 (fun i : ι ↦ (0 : EuclideanSpace ℝ ι) i + f i s.val)‖ ≤ ρ}
  have hBset_meas : MeasurableSet Bset := by
    refine MeasurableSet.iInter fun s ↦ ?_
    have hmap : Measurable (fun f : ι → ℝ≥0 → ℝ ↦
        ‖WithLp.toLp 2 (fun i : ι ↦ (0 : EuclideanSpace ℝ ι) i + f i s.val)‖) :=
      continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun i ↦ measurable_const.add
          ((measurable_pi_apply s.val).comp (measurable_pi_apply i))))
    exact measurableSet_Iic.preimage hmap
  have hpre_eq : (fun ω i t ↦ W i t ω) ⁻¹' Bset =
      ⋂ s : ratGridIcc 0 h, {ω | ‖euclideanDisplacedProcess 0 W s.val ω‖ ≤ ρ} := by
    ext ω; simp [Bset, euclideanDisplacedProcess_def]
  have hstay_ae : {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =ᵐ[P]
      (fun ω i t ↦ W i t ω) ⁻¹' Bset := by
    rw [hpre_eq]; exact hW.ae_eq_rat_stay_ball h ρ
  have hinter_ae :
      {ω | E ω ∈ S ∧ ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =ᵐ[P]
        ((fun ω i t ↦ W i t ω) ⁻¹' Bset) ∩ (E ⁻¹' S) := by
    filter_upwards [hstay_ae] with ω hω
    simp [hω, and_comm]
  rw [measureReal_congr hinter_ae, measureReal_congr hstay_ae, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul Bset S hBset_meas hS, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, mul_comm]

/-- **Survival-and-stay probability factorization**: for `IsBrownianVector W P` and an independent
`Exp(1)` lifetime `E`,
`P.real {ω | (h : ℝ) < E ω ∧ ∀ s ≤ h, ‖W s ω‖ ≤ ρ}` equals
`Real.exp (-(h : ℝ)) * P.real {ω | ∀ s ≤ h, ‖W s ω‖ ≤ ρ}`. -/
theorem IsBrownianVector.probReal_survive_and_stay_ball_eq (hW : IsBrownianVector W P)
    (hE : HasLaw E (expMeasure 1) P) (hIndep : IndepFun (fun ω i t ↦ W i t ω) E P)
    (h : ℝ≥0) (ρ : ℝ) :
    P.real {ω | (h : ℝ) < E ω ∧ ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =
      Real.exp (-(h : ℝ)) *
        P.real {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} := by
  have hfac := probReal_inter_stay_ball_eq_mul hW hIndep measurableSet_Ioi (S := Ioi (h : ℝ)) h ρ
  have htail : P.real (E ⁻¹' Ioi (h : ℝ)) = Real.exp (-(h : ℝ)) := by
    rw [show E ⁻¹' Ioi (h : ℝ) = {ω | E ω ∈ Ioi (h : ℝ)} from rfl,
      hE.measureReal_eq (p := (· ∈ Ioi (h : ℝ))) measurableSet_Ioi,
      show {x : ℝ | x ∈ Ioi (h : ℝ)} = Ioi (h : ℝ) from rfl,
      measureReal_Ioi_expMeasure one_pos (h : ℝ), ite_eq_left (NNReal.coe_nonneg h), one_mul]
  simpa only [mem_Ioi, htail] using hfac

private lemma tendsto_one_sub_exp_neg_mul_div (c : ℝ) :
    Tendsto (fun h : ℝ≥0 ↦ (1 - Real.exp (-c * (h : ℝ))) / (h : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-c * x)) c 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (-c) 0 := by
      simpa [Real.exp_zero] using h1.exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2 using 1
    ring
  have hslope : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-c * x)) / x) (𝓝[>] 0) (𝓝 c) := by
    refine hd.tendsto_slope_zero_right.congr fun x ↦ ?_
    simp [Real.exp_zero, div_eq_inv_mul]
  have hcoe : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hh ↦ NNReal.coe_pos.mpr hh)
  exact hslope.comp hcoe

/-- **Short-time survival-and-stay asymptotic `s_h(ρ) = 1 - h + o(h)`**: for `IsBrownianVector W P`,
an independent `Exp(1)` lifetime `E`, and any `ρ > 0`,
`(1 - P.real {h < E ∧ ∀ s ≤ h, ‖W_s‖ ≤ ρ}) / h → 1` as `h → 0+`. -/
theorem IsBrownianVector.tendsto_one_sub_probReal_survive_and_stay_ball_div
    (hW : IsBrownianVector W P) (hE : HasLaw E (expMeasure 1) P)
    (hIndep : IndepFun (fun ω i t ↦ W i t ω) E P) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun h : ℝ≥0 ↦
        (1 - P.real
          {ω | (h : ℝ) < E ω ∧ ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ}) /
          (h : ℝ))
      (𝓝[>] 0) (𝓝 1) := by
  have := hW.isProbabilityMeasure
  have hstay_compl (h : ℝ≥0) :
      P.real {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =
        1 - P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} := by
    have hcompl : {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} =
        {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ}ᶜ := by
      ext ω; simp [not_le]
    rw [hcompl, measureReal_compl₀ (hW.nullMeasurableSet_stay_ball h ρ), probReal_univ]
    ring
  have h1 : Tendsto (fun h : ℝ≥0 ↦ (1 - Real.exp (-(h : ℝ))) / (h : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [neg_one_mul] using tendsto_one_sub_exp_neg_mul_div 1
  have hexp : Tendsto (fun h : ℝ≥0 ↦ Real.exp (-(h : ℝ))) (𝓝[>] 0) (𝓝 1) := by
    rw [show (1 : ℝ) = Real.exp (-((0 : ℝ≥0) : ℝ)) by simp]
    exact (Real.continuous_exp.comp NNReal.continuous_coe.neg).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto
      (fun h : ℝ≥0 ↦
        Real.exp (-(h : ℝ)) *
          (P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} / (h : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hexp.mul (hW.tendsto_probReal_exit_ball_div_zero hρ)
  have hsum : Tendsto
      (fun h : ℝ≥0 ↦
        (1 - Real.exp (-(h : ℝ))) / (h : ℝ) +
          Real.exp (-(h : ℝ)) *
            (P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} / (h : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.add h2
  refine hsum.congr fun h ↦ ?_
  rw [hW.probReal_survive_and_stay_ball_eq hE hIndep h ρ, hstay_compl h]
  ring

/-- **Death-in-`(κ h, h]`-and-stay probability factorization**: for `IsBrownianVector W P`, an
independent `Exp(1)` lifetime `E`, and `κ ∈ [0, 1]`,
`P.real {ω | κ * (h : ℝ) < E ω ∧ E ω ≤ (h : ℝ) ∧ ∀ s ≤ h, ‖W_s‖ ≤ ρ}` equals
`(Real.exp (-κ * (h : ℝ)) - Real.exp (-(h : ℝ))) * P.real {ω | ∀ s ≤ h, ‖W_s‖ ≤ ρ}`. -/
theorem IsBrownianVector.probReal_death_Ioc_and_stay_ball_eq (hW : IsBrownianVector W P)
    (hE : HasLaw E (expMeasure 1) P) (hIndep : IndepFun (fun ω i t ↦ W i t ω) E P)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : ℝ≥0) (ρ : ℝ) :
    P.real {ω | κ * (h : ℝ) < E ω ∧ E ω ≤ (h : ℝ) ∧
        ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =
      (Real.exp (-κ * (h : ℝ)) - Real.exp (-(h : ℝ))) *
        P.real {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} := by
  have hfac := probReal_inter_stay_ball_eq_mul hW hIndep measurableSet_Ioc
    (S := Ioc (κ * (h : ℝ)) (h : ℝ)) h ρ
  have hle : κ * (h : ℝ) ≤ (h : ℝ) := by nlinarith [NNReal.coe_nonneg h]
  have hIoc : P.real (E ⁻¹' Ioc (κ * (h : ℝ)) (h : ℝ)) =
      Real.exp (-κ * (h : ℝ)) - Real.exp (-(h : ℝ)) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [show E ⁻¹' Ioc (κ * (h : ℝ)) (h : ℝ) = {ω | E ω ∈ Ioc (κ * (h : ℝ)) (h : ℝ)} from rfl,
      hE.measureReal_eq (p := (· ∈ Ioc (κ * (h : ℝ)) (h : ℝ))) measurableSet_Ioc,
      show {x : ℝ | x ∈ Ioc (κ * (h : ℝ)) (h : ℝ)} = Ioc (κ * (h : ℝ)) (h : ℝ) from rfl]
    have hdiff : Ioc (κ * (h : ℝ)) (h : ℝ) = Ioi (κ * (h : ℝ)) \ Ioi (h : ℝ) := by
      ext x; simp [and_comm]
    rw [hdiff, measureReal_sdiff (Ioi_subset_Ioi hle) measurableSet_Ioi,
      measureReal_Ioi_expMeasure one_pos (κ * (h : ℝ)),
      measureReal_Ioi_expMeasure one_pos (h : ℝ),
      ite_eq_left (mul_nonneg hκ0 (NNReal.coe_nonneg h)),
      ite_eq_left (NNReal.coe_nonneg h)]
    simp [neg_mul]
  have hset : {ω | κ * (h : ℝ) < E ω ∧ E ω ≤ (h : ℝ) ∧
      ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} =
      {ω | E ω ∈ Ioc (κ * (h : ℝ)) (h : ℝ) ∧
        ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} := by
    ext ω; simp [and_assoc]
  rw [hset, hfac, hIoc]

/-- **Short-time death-in-`(κ h, h]`-and-stay asymptotic `c_h(κ, ρ) = (1 - κ) h + o(h)`**:
for `IsBrownianVector W P`, independent `Exp(1)` lifetime `E`, `κ ∈ [0, 1]`, and `ρ > 0`,
`P.real {κ h < E ≤ h ∧ ∀ s ≤ h, ‖W_s‖ ≤ ρ} / h → 1 - κ` as `h → 0+`. -/
theorem IsBrownianVector.tendsto_probReal_death_Ioc_and_stay_ball_div
    (hW : IsBrownianVector W P) (hE : HasLaw E (expMeasure 1) P)
    (hIndep : IndepFun (fun ω i t ↦ W i t ω) E P)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun h : ℝ≥0 ↦
        P.real {ω | κ * (h : ℝ) < E ω ∧ E ω ≤ (h : ℝ) ∧
            ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} / (h : ℝ))
      (𝓝[>] 0) (𝓝 (1 - κ)) := by
  have := hW.isProbabilityMeasure
  have h1 : Tendsto (fun h : ℝ≥0 ↦ (1 - Real.exp (-(h : ℝ))) / (h : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [neg_one_mul] using tendsto_one_sub_exp_neg_mul_div 1
  have hκ : Tendsto (fun h : ℝ≥0 ↦ (1 - Real.exp (-κ * (h : ℝ))) / (h : ℝ)) (𝓝[>] 0) (𝓝 κ) :=
    tendsto_one_sub_exp_neg_mul_div κ
  have hdiff : Tendsto
      (fun h : ℝ≥0 ↦ (Real.exp (-κ * (h : ℝ)) - Real.exp (-(h : ℝ))) / (h : ℝ))
      (𝓝[>] 0) (𝓝 (1 - κ)) :=
    (h1.sub hκ).congr fun _ ↦ by ring
  have hstay_one : Tendsto
      (fun h : ℝ≥0 ↦ P.real {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ})
      (𝓝[>] 0) (𝓝 1) := by
    have hexit_zero : Tendsto
        (fun h : ℝ≥0 ↦ P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖})
        (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto
          (fun h : ℝ≥0 ↦
            (P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} / (h : ℝ)) *
              (h : ℝ))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hW.tendsto_probReal_exit_ball_div_zero hρ).mul
          ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds)
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
      exact div_mul_cancel₀ _ (NNReal.coe_pos.mpr hh).ne'
    have hsub : Tendsto
        (fun h : ℝ≥0 ↦
          1 - P.real {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖})
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexit_zero
    refine hsub.congr fun h ↦ ?_
    have hcompl : {ω | ∃ s : ℝ≥0, s ≤ h ∧ ρ < ‖euclideanDisplacedProcess 0 W s ω‖} =
        {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ}ᶜ := by
      ext ω; simp [not_le]
    rw [hcompl, measureReal_compl₀ (hW.nullMeasurableSet_stay_ball h ρ), probReal_univ]
    ring
  have hprod : Tendsto
      (fun h : ℝ≥0 ↦
        ((Real.exp (-κ * (h : ℝ)) - Real.exp (-(h : ℝ))) / (h : ℝ)) *
          P.real {ω | ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ})
      (𝓝[>] 0) (𝓝 (1 - κ)) := by
    simpa using hdiff.mul hstay_one
  refine hprod.congr fun h ↦ ?_
  rw [hW.probReal_death_Ioc_and_stay_ball_eq hE hIndep hκ0 hκ1 h ρ, mul_div_right_comm]

end ExponentialLifetimeRetention

end TauCeti.Probability

namespace ProbabilityTheory

/-! ### 4. Small-Ball Corridor Positivity and Uniform Tube Positivity -/

section CorridorAndTubePositivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma measureReal_mono_ae' [IsFiniteMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) :
    P.real s ≤ P.real t := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma gaussianReal_Icc_zero_ge {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    1 / 2 - Real.exp (-a ^ 2 / (2 * (v : ℝ))) ≤ (gaussianReal 0 v).real (Icc 0 a) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv.ne'
  have hhalf : (gaussianReal 0 v).real (Ioi 0) = 1 / 2 := by
    have hq0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      have h := gaussianQ_eq_cdf_neg 0
      rw [neg_zero, gaussianQ_zero] at h
      exact h.symm
    rw [measureReal_Ioi_gaussianReal_eq_cdf 0 hv.ne' 0, sub_zero, zero_div, hq0]
  have hdecomp : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x a with hxa | hxa
      · exact Or.inl ⟨hx, hxa⟩
      · exact Or.inr hxa
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact ha.trans_lt hx
  have hsum : (gaussianReal 0 v).real (Ioi 0) =
      (gaussianReal 0 v).real (Ioc 0 a) + (gaussianReal 0 v).real (Ioi a) := by
    rw [hdecomp, measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have htail : (gaussianReal 0 v).real (Ioi a) ≤ Real.exp (-a ^ 2 / (2 * (v : ℝ))) :=
    (measureReal_mono Ioi_subset_Ici_self).trans (gaussianReal_real_Ici_le_exp hv ha)
  have hmono : (gaussianReal 0 v).real (Ioc 0 a) ≤ (gaussianReal 0 v).real (Icc 0 a) :=
    measureReal_mono Ioc_subset_Icc_self
  linarith

private lemma gaussianReal_Icc_neg_zero_ge {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    1 / 2 - Real.exp (-a ^ 2 / (2 * (v : ℝ))) ≤ (gaussianReal 0 v).real (Icc (-a) 0) := by
  have hneg : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 a = Icc (-a) 0 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heq : (gaussianReal 0 v).real (Icc (-a) 0) = (gaussianReal 0 v).real (Icc 0 a) := by
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Icc, hneg]
  rw [heq]
  exact gaussianReal_Icc_zero_ge hv ha

private lemma one_step_corridor_lower_bounds (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hsmall : 5 * Real.exp (-a ^ 2 / (2 * (Δ : ℝ))) ≤ 1 / 3) :
    (1 / 6 : ℝ) ≤
        P.real {ω | B Δ ω ∈ Icc 0 a ∧ ∀ u : ℝ≥0, u ≤ Δ → |B u ω| ≤ a} ∧
      (1 / 6 : ℝ) ≤
        P.real {ω | B Δ ω ∈ Icc (-a) 0 ∧ ∀ u : ℝ≥0, u ≤ Δ → |B u ω| ≤ a} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hexit : P.real {ω | ∃ u : ℝ≥0, u ≤ Δ ∧ a < |B u ω|} ≤
      4 * Real.exp (-a ^ 2 / (2 * (Δ : ℝ))) :=
    hB.probReal_exit_Icc_le_four_mul_exp ha hΔ
  have haux : ∀ S : Set ℝ, MeasurableSet S →
      1 / 2 - Real.exp (-a ^ 2 / (2 * (Δ : ℝ))) ≤ (gaussianReal 0 Δ).real S →
      (1 / 6 : ℝ) ≤ P.real {ω | B Δ ω ∈ S ∧ ∀ u : ℝ≥0, u ≤ Δ → |B u ω| ≤ a} := by
    intro S hS hS_ge
    have hsub : {ω | B Δ ω ∈ S} ⊆
        {ω | B Δ ω ∈ S ∧ ∀ u : ℝ≥0, u ≤ Δ → |B u ω| ≤ a} ∪
          {ω | ∃ u : ℝ≥0, u ≤ Δ ∧ a < |B u ω|} := by
      intro ω hω
      by_cases hstay : ∀ u : ℝ≥0, u ≤ Δ → |B u ω| ≤ a
      · exact Or.inl ⟨hω, hstay⟩
      · push Not at hstay; exact Or.inr hstay
    have hunion : P.real {ω | B Δ ω ∈ S} ≤
        P.real {ω | B Δ ω ∈ S ∧ ∀ u : ℝ≥0, u ≤ Δ → |B u ω| ≤ a} +
          P.real {ω | ∃ u : ℝ≥0, u ≤ Δ ∧ a < |B u ω|} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hlaw : P.real {ω | B Δ ω ∈ S} = (gaussianReal 0 Δ).real S :=
      (hB.hasLaw_eval Δ).measureReal_eq hS
    linarith
  exact ⟨haux (Icc 0 a) measurableSet_Icc (gaussianReal_Icc_zero_ge hΔ ha.le),
    haux (Icc (-a) 0) measurableSet_Icc (gaussianReal_Icc_neg_zero_ge hΔ ha.le)⟩

private lemma probReal_corridor_step_induction (hB : IsBrownianReal B P)
    {δ : ℝ} (hδ : 0 < δ) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hsmall : 5 * Real.exp (-(δ / 2) ^ 2 / (2 * (Δ : ℝ))) ≤ 1 / 3) :
    ∀ n : ℕ, (1 / 6 : ℝ) ^ n ≤
      P.real {ω | |B ((n : ℝ≥0) * Δ) ω| ≤ δ / 2 ∧
        ∀ s : ℝ≥0, s ≤ (n : ℝ≥0) * Δ → |B s ω| ≤ δ} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro n
  induction n with
  | zero =>
    have hae : {ω | |B ((0 : ℕ) * Δ) ω| ≤ δ / 2 ∧
        ∀ s : ℝ≥0, s ≤ ((0 : ℕ) : ℝ≥0) * Δ → |B s ω| ≤ δ} =ᵐ[P] univ := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
      simp only [Nat.cast_zero, zero_mul, mem_univ, iff_true]
      refine ⟨by rw [h0, abs_zero]; linarith, fun s hs ↦ ?_⟩
      rw [le_antisymm hs zero_le, h0, abs_zero]; exact hδ.le
    rw [pow_zero, measureReal_congr hae, probReal_univ]
  | succ n ih =>
    set t₀ : ℝ≥0 := (n : ℝ≥0) * Δ
    set t₁ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) * Δ
    have ht₁_eq : t₁ = t₀ + Δ := by
      simp only [t₁, t₀, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    let past : Ω → Set.Iic t₀ → ℝ := fun ω u ↦ B u.val ω
    let fut : Ω → ℝ≥0 → ℝ := fun ω u ↦ B (t₀ + u) ω - B t₀ ω
    have hind : IndepFun fut past P := hB.toIsPreBrownianReal.indepFun_shift t₀
    have hfut_bm : IsBrownianReal (fun u ω ↦ B (t₀ + u) ω - B t₀ ω) P := hB.shift t₀
    have : Countable (ratGridIcc 0 t₀) := (countable_ratGridIcc 0 t₀).to_subtype
    have : Countable (ratGridIcc 0 Δ) := (countable_ratGridIcc 0 Δ).to_subtype
    let Aplus : Set (Set.Iic t₀ → ℝ) :=
      {f | 0 ≤ f ⟨t₀, le_rfl⟩ ∧ f ⟨t₀, le_rfl⟩ ≤ δ / 2} ∩
        ⋂ s : ratGridIcc 0 t₀, {f | |f ⟨s.val, (mem_ratGridIcc_iff.mp s.property).2.2⟩| ≤ δ}
    let Aminus : Set (Set.Iic t₀ → ℝ) :=
      {f | -(δ / 2) ≤ f ⟨t₀, le_rfl⟩ ∧ f ⟨t₀, le_rfl⟩ < 0} ∩
        ⋂ s : ratGridIcc 0 t₀, {f | |f ⟨s.val, (mem_ratGridIcc_iff.mp s.property).2.2⟩| ≤ δ}
    let Fneg : Set (ℝ≥0 → ℝ) :=
      {g | g Δ ∈ Icc (-(δ / 2)) 0} ∩ ⋂ u : ratGridIcc 0 Δ, {g | |g u.val| ≤ δ / 2}
    let Fpos : Set (ℝ≥0 → ℝ) :=
      {g | g Δ ∈ Icc 0 (δ / 2)} ∩ ⋂ u : ratGridIcc 0 Δ, {g | |g u.val| ≤ δ / 2}
    have hAplus_m : MeasurableSet Aplus :=
      ((measurableSet_Ici.preimage (measurable_pi_apply _)).inter
        (measurableSet_Iic.preimage (measurable_pi_apply _))).inter
        (MeasurableSet.iInter fun _ ↦
          measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply _)))
    have hAminus_m : MeasurableSet Aminus :=
      ((measurableSet_Ici.preimage (measurable_pi_apply _)).inter
        (measurableSet_Iio.preimage (measurable_pi_apply _))).inter
        (MeasurableSet.iInter fun _ ↦
          measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply _)))
    have hFneg_m : MeasurableSet Fneg :=
      (measurableSet_Icc.preimage (measurable_pi_apply Δ)).inter
        (MeasurableSet.iInter fun u ↦
          measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply u.val)))
    have hFpos_m : MeasurableSet Fpos :=
      (measurableSet_Icc.preimage (measurable_pi_apply Δ)).inter
        (MeasurableSet.iInter fun u ↦
          measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply u.val)))
    have hstep := one_step_corridor_lower_bounds hfut_bm (half_pos hδ) hΔ hsmall
    have hFneg_p : (1 / 6 : ℝ) ≤ P.real (fut ⁻¹' Fneg) := by
      have hae : (fut ⁻¹' Fneg) =ᵐ[P]
          {ω | (B (t₀ + Δ) ω - B t₀ ω) ∈ Icc (-(δ / 2)) 0 ∧
            ∀ u : ℝ≥0, u ≤ Δ → |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2} := by
        filter_upwards [hfut_bm.ae_eq_rat_stay_Icc Δ (δ / 2)] with ω hω
        have hiff : (∀ u : ℝ≥0, u ≤ Δ → |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2) ↔
            ∀ u : ratGridIcc 0 Δ, |B (t₀ + u.val) ω - B t₀ ω| ≤ δ / 2 := by
          simpa only [mem_ofPred_eq, mem_iInter] using hω
        simpa only [mem_preimage, Fneg, mem_inter_iff, mem_ofPred_eq, mem_iInter, fut] using
          and_congr_right fun _ ↦ hiff.symm
      rw [measureReal_congr hae]; exact hstep.2
    have hFpos_p : (1 / 6 : ℝ) ≤ P.real (fut ⁻¹' Fpos) := by
      have hae : (fut ⁻¹' Fpos) =ᵐ[P]
          {ω | (B (t₀ + Δ) ω - B t₀ ω) ∈ Icc 0 (δ / 2) ∧
            ∀ u : ℝ≥0, u ≤ Δ → |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2} := by
        filter_upwards [hfut_bm.ae_eq_rat_stay_Icc Δ (δ / 2)] with ω hω
        have hiff : (∀ u : ℝ≥0, u ≤ Δ → |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2) ↔
            ∀ u : ratGridIcc 0 Δ, |B (t₀ + u.val) ω - B t₀ ω| ≤ δ / 2 := by
          simpa only [mem_ofPred_eq, mem_iInter] using hω
        simpa only [mem_preimage, Fpos, mem_inter_iff, mem_ofPred_eq, mem_iInter, fut] using
          and_congr_right fun _ ↦ hiff.symm
      rw [measureReal_congr hae]; exact hstep.1
    have hdisj : Disjoint ((fut ⁻¹' Fneg) ∩ (past ⁻¹' Aplus))
        ((fut ⁻¹' Fpos) ∩ (past ⁻¹' Aminus)) := by
      rw [Set.disjoint_left]; intro ω h1 h2; linarith [h1.2.1.1, h2.2.1.2]
    have hunion_sub_ae :
        (((fut ⁻¹' Fneg) ∩ (past ⁻¹' Aplus)) ∪ ((fut ⁻¹' Fpos) ∩ (past ⁻¹' Aminus))) ≤ᵐ[P]
        {ω | |B t₁ ω| ≤ δ / 2 ∧ ∀ s : ℝ≥0, s ≤ t₁ → |B s ω| ≤ δ} := by
      filter_upwards [hB.cont] with ω hω hmem
      have hstay_past (hgrid : ∀ s ∈ ratGridIcc 0 t₀, |B s ω| ≤ δ) :
          ∀ s : ℝ≥0, s ≤ t₀ → |B s ω| ≤ δ := by
        have hiff := forall_Icc_le_iff_forall_ratGridIcc (g := fun s ↦ |B s ω|)
          (continuous_abs.comp hω) (zero_le (a := t₀)) δ
        simp only [zero_le, true_imp_iff] at hiff; exact hiff.mpr hgrid
      have hstay_fut (hgrid : ∀ u ∈ ratGridIcc 0 Δ, |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2) :
          ∀ u : ℝ≥0, u ≤ Δ → |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2 := by
        have hcf : Continuous (fun u : ℝ≥0 ↦ |B (t₀ + u) ω - B t₀ ω|) :=
          continuous_abs.comp ((hω.comp (continuous_const.add continuous_id)).sub continuous_const)
        have hiff := forall_Icc_le_iff_forall_ratGridIcc hcf (zero_le (a := Δ)) (δ / 2)
        simp only [zero_le, true_imp_iff] at hiff; exact hiff.mpr hgrid
      have hcombine (hBt0_abs : |B t₀ ω| ≤ δ / 2)
          (hp : ∀ s : ℝ≥0, s ≤ t₀ → |B s ω| ≤ δ)
          (hf : ∀ u : ℝ≥0, u ≤ Δ → |B (t₀ + u) ω - B t₀ ω| ≤ δ / 2) :
          ∀ s : ℝ≥0, s ≤ t₁ → |B s ω| ≤ δ := fun s hs ↦ by
        rcases le_or_gt s t₀ with hst₀ | ht₀s
        · exact hp s hst₀
        · have hsu : s = t₀ + (s - t₀) := (add_tsub_cancel_of_le ht₀s.le).symm
          have hfu := hf (s - t₀) (tsub_le_iff_left.mpr (ht₁_eq ▸ hs))
          rw [hsu]
          have htri : |B (t₀ + (s - t₀)) ω| ≤ |B t₀ ω| + |B (t₀ + (s - t₀)) ω - B t₀ ω| := by
            simpa [add_sub_cancel] using
              abs_add_le (B t₀ ω) (B (t₀ + (s - t₀)) ω - B t₀ ω)
          linarith
      rcases hmem with ⟨hF, hA⟩ | ⟨hF, hA⟩
      · refine ⟨by rw [ht₁_eq, abs_le]; constructor <;> linarith [hA.1.1, hA.1.2, hF.1.1, hF.1.2],
          hcombine (by rw [abs_of_nonneg hA.1.1]; exact hA.1.2)
            (hstay_past fun s hs ↦ mem_iInter.mp hA.2 ⟨s, hs⟩)
            (hstay_fut fun u hu ↦ mem_iInter.mp hF.2 ⟨u, hu⟩)⟩
      · refine ⟨by rw [ht₁_eq, abs_le]; constructor <;> linarith [hA.1.1, hA.1.2, hF.1.1, hF.1.2],
          hcombine (abs_le.mpr ⟨hA.1.1, by linarith [hA.1.2]⟩)
            (hstay_past fun s hs ↦ mem_iInter.mp hA.2 ⟨s, hs⟩)
            (hstay_fut fun u hu ↦ mem_iInter.mp hF.2 ⟨u, hu⟩)⟩
    have hA_union_ae :
        (past ⁻¹' Aplus) ∪ (past ⁻¹' Aminus) =ᵐ[P]
          {ω | |B t₀ ω| ≤ δ / 2 ∧ ∀ s : ℝ≥0, s ≤ t₀ → |B s ω| ≤ δ} := by
      filter_upwards [hB.cont] with ω hω
      have hiff := forall_Icc_le_iff_forall_ratGridIcc (g := fun s ↦ |B s ω|)
        (continuous_abs.comp hω) (zero_le (a := t₀)) δ
      simp only [zero_le, true_imp_iff] at hiff
      simp only [mem_union, mem_preimage, Aplus, Aminus, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, Subtype.forall, past]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨abs_le.mpr ⟨by linarith, h2⟩, hiff.mpr h3⟩
        · exact ⟨abs_le.mpr ⟨h1, by linarith⟩, hiff.mpr h3⟩
      · rintro ⟨hab, h3⟩
        rcases le_or_gt 0 (B t₀ ω) with h0 | h0
        · exact Or.inl ⟨⟨h0, (abs_le.mp hab).2⟩, hiff.mp h3⟩
        · exact Or.inr ⟨⟨(abs_le.mp hab).1, h0⟩, hiff.mp h3⟩
    have hdisj_A : Disjoint (past ⁻¹' Aplus) (past ⁻¹' Aminus) := by
      rw [Set.disjoint_left]; intro ω h1 h2; linarith [h1.1.1, h2.1.2]
    have hAminus_nm : NullMeasurableSet (past ⁻¹' Aminus) P := by
      have hpre : past ⁻¹' Aminus =
          ({ω | -(δ / 2) ≤ B t₀ ω} ∩ {ω | B t₀ ω < 0}) ∩
            ⋂ s : ratGridIcc 0 t₀, {ω | |B s.val ω| ≤ δ} := by
        ext ω; simp [Aminus, past]
      rw [hpre]
      exact (((hB.aemeasurable t₀).nullMeasurableSet_preimage measurableSet_Ici).inter
        ((hB.aemeasurable t₀).nullMeasurableSet_preimage measurableSet_Iio)).inter
        (NullMeasurableSet.iInter fun s ↦
          (continuous_abs.measurable.comp_aemeasurable
            (hB.aemeasurable s.val)).nullMeasurableSet_preimage measurableSet_Iic)
    have hFpos_nm : NullMeasurableSet (fut ⁻¹' Fpos) P := by
      have hpre : fut ⁻¹' Fpos =
          {ω | B (t₀ + Δ) ω - B t₀ ω ∈ Icc 0 (δ / 2)} ∩
            ⋂ u : ratGridIcc 0 Δ, {ω | |B (t₀ + u.val) ω - B t₀ ω| ≤ δ / 2} := by
        ext ω; simp [Fpos, fut]
      rw [hpre]
      exact (((hB.aemeasurable (t₀ + Δ)).sub (hB.aemeasurable t₀)).nullMeasurableSet_preimage
        measurableSet_Icc).inter
        (NullMeasurableSet.iInter fun u ↦
          (continuous_abs.measurable.comp_aemeasurable
            ((hB.aemeasurable (t₀ + u.val)).sub (hB.aemeasurable t₀))).nullMeasurableSet_preimage
            measurableSet_Iic)
    have hm2 : NullMeasurableSet ((fut ⁻¹' Fpos) ∩ (past ⁻¹' Aminus)) P := hFpos_nm.inter hAminus_nm
    have hprod1 : P.real ((fut ⁻¹' Fneg) ∩ (past ⁻¹' Aplus)) =
        P.real (fut ⁻¹' Fneg) * P.real (past ⁻¹' Aplus) := by
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul Fneg Aplus hFneg_m hAplus_m,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hprod2 : P.real ((fut ⁻¹' Fpos) ∩ (past ⁻¹' Aminus)) =
        P.real (fut ⁻¹' Fpos) * P.real (past ⁻¹' Aminus) := by
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul Fpos Aminus hFpos_m hAminus_m,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hsumA : P.real (past ⁻¹' Aplus) + P.real (past ⁻¹' Aminus) =
        P.real {ω | |B t₀ ω| ≤ δ / 2 ∧ ∀ s : ℝ≥0, s ≤ t₀ → |B s ω| ≤ δ} := by
      rw [← measureReal_union₀ hAminus_nm hdisj_A.aedisjoint, measureReal_congr hA_union_ae]
    calc (1 / 6 : ℝ) ^ (n + 1)
        = (1 / 6 : ℝ) * (1 / 6 : ℝ) ^ n := by rw [pow_succ']
      _ ≤ (1 / 6 : ℝ) *
            P.real {ω | |B t₀ ω| ≤ δ / 2 ∧ ∀ s : ℝ≥0, s ≤ t₀ → |B s ω| ≤ δ} :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 6 : ℝ) * P.real (past ⁻¹' Aplus) + (1 / 6 : ℝ) * P.real (past ⁻¹' Aminus) := by
          rw [← hsumA, mul_add]
      _ ≤ P.real (fut ⁻¹' Fneg) * P.real (past ⁻¹' Aplus) +
            P.real (fut ⁻¹' Fpos) * P.real (past ⁻¹' Aminus) :=
          add_le_add (mul_le_mul_of_nonneg_right hFneg_p measureReal_nonneg)
            (mul_le_mul_of_nonneg_right hFpos_p measureReal_nonneg)
      _ = P.real (((fut ⁻¹' Fneg) ∩ (past ⁻¹' Aplus)) ∪ ((fut ⁻¹' Fpos) ∩ (past ⁻¹' Aminus))) := by
          rw [measureReal_union₀ hm2 hdisj.aedisjoint, hprod1, hprod2]
      _ ≤ P.real {ω | |B t₁ ω| ≤ δ / 2 ∧ ∀ s : ℝ≥0, s ≤ t₁ → |B s ω| ≤ δ} :=
          measureReal_mono_ae' hunion_sub_ae

/-- **One-dimensional Brownian small-ball corridor positivity**: for any `IsBrownianReal B P`,
`δ > 0`, and horizon `T : ℝ≥0`, `0 < P.real {ω | ∀ s : ℝ≥0, s ≤ T → |B s ω| ≤ δ}`. -/
theorem IsBrownianReal.probReal_stay_Icc_pos (hB : IsBrownianReal B P)
    {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    0 < P.real {ω | ∀ s : ℝ≥0, s ≤ T → |B s ω| ≤ δ} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT_pos
  · have hae : {ω | ∀ s : ℝ≥0, s ≤ 0 → |B s ω| ≤ δ} =ᵐ[P] univ := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
      simp only [mem_univ, iff_true]
      intro s hs; rw [le_antisymm hs zero_le, h0, abs_zero]; exact hδ.le
    rw [measureReal_congr hae, probReal_univ]; exact zero_lt_one
  · have hT_real : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT_pos
    have ha_pos : 0 < δ / 2 := half_pos hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (T : ℝ) * Real.log 15 / (δ / 2) ^ 2)
    have hN_pos : 0 < N + 1 := Nat.succ_pos N
    set M : ℕ := N + 1
    set Δ : ℝ≥0 := T / (M : ℝ≥0)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hN_pos
    have hΔ_pos : 0 < Δ := div_pos hT_pos (Nat.cast_pos.mpr hN_pos)
    have hMΔ : (M : ℝ≥0) * Δ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN_pos.ne')
    have hsmall : 5 * Real.exp (-(δ / 2) ^ 2 / (2 * (Δ : ℝ))) ≤ 1 / 3 := by
      have hM_gt : 2 * (T : ℝ) * Real.log 15 / (δ / 2) ^ 2 < (M : ℝ) :=
        hN.trans (by exact_mod_cast Nat.lt_succ_self N)
      have hlog : Real.log 15 < (δ / 2) ^ 2 / (2 * (Δ : ℝ)) := by
        rw [show (Δ : ℝ) = (T : ℝ) / (M : ℝ) by simp [Δ]]
        rw [div_lt_iff₀ (sq_pos_of_pos ha_pos)] at hM_gt
        rw [lt_div_iff₀ (by positivity : 0 < 2 * ((T : ℝ) / (M : ℝ)))]
        have hmul : Real.log 15 * (2 * ((T : ℝ) / (M : ℝ))) =
            (2 * (T : ℝ) * Real.log 15) / (M : ℝ) := by ring
        rw [hmul, div_lt_iff₀ hM_pos]; linarith
      have hexp : Real.exp (-(δ / 2) ^ 2 / (2 * (Δ : ℝ))) ≤ (15 : ℝ)⁻¹ := by
        rw [neg_div, Real.exp_neg]
        refine inv_anti₀ (by norm_num) ?_
        calc (15 : ℝ) = Real.exp (Real.log 15) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp ((δ / 2) ^ 2 / (2 * (Δ : ℝ))) := Real.exp_le_exp.mpr hlog.le
      linarith
    have hind := probReal_corridor_step_induction hB hδ hΔ_pos hsmall M
    rw [hMΔ] at hind
    exact lt_of_lt_of_le (by positivity) (hind.trans (measureReal_mono fun _ hω ↦ hω.2))

private lemma gaussianReal_Icc_uniform_ge {h : ℝ≥0} (hh : 0 < h)
    {R δ c : ℝ} (hδ : 0 < δ) (hc : |c| ≤ R) :
    δ * gaussianPDFReal 0 h (R + δ / 2) ≤
      (gaussianReal 0 h).real (Icc (c - δ / 2) (c + δ / 2)) := by
  have hle : c - δ / 2 ≤ c + δ / 2 := by linarith
  have hpt : ∀ x ∈ Icc (c - δ / 2) (c + δ / 2),
      gaussianPDFReal 0 h (R + δ / 2) ≤ gaussianPDFReal 0 h x := by
    intro x hx
    have hx_abs : |x| ≤ R + δ / 2 := by
      have h1 : |x - c| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc |x| = |(x - c) + c| := by ring_nf
        _ ≤ |x - c| + |c| := abs_add_le _ _
        _ ≤ δ / 2 + R := add_le_add h1 hc
        _ = R + δ / 2 := add_comm _ _
    simp only [gaussianPDFReal_def, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ (R + δ / 2) ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  calc δ * gaussianPDFReal 0 h (R + δ / 2)
      = gaussianPDFReal 0 h (R + δ / 2) * volume.real (Icc (c - δ / 2) (c + δ / 2)) := by
        rw [Real.volume_real_Icc_of_le hle]; ring
    _ ≤ ∫ x in Icc (c - δ / 2) (c + δ / 2), gaussianPDFReal 0 h x :=
        setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne hpt
          (integrable_gaussianPDFReal 0 h).integrableOn
    _ = (gaussianReal 0 h).real (Icc (c - δ / 2) (c + δ / 2)) := by
        rw [measureReal_def, gaussianReal_apply_eq_integral 0 hh.ne',
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
            fun x _ ↦ gaussianPDFReal_nonneg 0 h x)]

/-- **One-dimensional uniform target-tube positivity**: for `IsBrownianReal B P`, `R : ℝ`,
`δ > 0`, `h > 0`, and `T : ℝ≥0`, there exists `p > 0` such that for all `x, y ∈ ℝ` with
`|x - y| ≤ R`, `p ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x + B s ω - y| ≤ δ}`. -/
theorem IsBrownianReal.exists_pos_le_probReal_tube (hB : IsBrownianReal B P)
    {R δ : ℝ} (hδ : 0 < δ) {h : ℝ≥0} (hh : 0 < h) (T : ℝ≥0) :
    ∃ p > 0, ∀ x y : ℝ, |x - y| ≤ R →
      p ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x + B s ω - y| ≤ δ} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Bsh : ℝ≥0 → Ω → ℝ := fun u ω ↦ B (h + u) ω - B h ω
  have hBsh : IsBrownianReal Bsh P := hB.shift h
  have hq_pos : 0 < P.real {ω | ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2} :=
    hBsh.probReal_stay_Icc_pos (half_pos hδ) (T - h)
  have hpdf_pos : 0 < δ * gaussianPDFReal 0 h (R + δ / 2) :=
    mul_pos hδ (gaussianPDFReal_pos 0 h (R + δ / 2) hh.ne')
  refine ⟨(δ * gaussianPDFReal 0 h (R + δ / 2)) *
      P.real {ω | ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2},
    mul_pos hpdf_pos hq_pos, fun x y hxy ↦ ?_⟩
  have hind : IndepFun (fun ω u ↦ Bsh u ω) (B h) P := by
    have hcomp := (hB.toIsPreBrownianReal.indepFun_shift h).comp measurable_id
      (measurable_pi_apply (⟨h, le_rfl⟩ : Set.Iic h))
    exact hcomp
  have : Countable (ratGridIcc 0 (T - h)) := (countable_ratGridIcc 0 (T - h)).to_subtype
  let Gset : Set (ℝ≥0 → ℝ) := ⋂ u : ratGridIcc 0 (T - h), {g | |g u.val| ≤ δ / 2}
  have hGset_meas : MeasurableSet Gset :=
    MeasurableSet.iInter fun u ↦
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply u.val))
  let Ixy : Set ℝ := Icc ((y - x) - δ / 2) ((y - x) + δ / 2)
  have hG_pre : (fun ω u ↦ Bsh u ω) ⁻¹' Gset =
      ⋂ s : ratGridIcc 0 (T - h), {ω | |Bsh s.val ω| ≤ δ / 2} := by
    ext ω; simp [Gset]
  have hG_ae : ((fun ω u ↦ Bsh u ω) ⁻¹' Gset) =ᵐ[P]
      {ω | ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2} := by
    rw [hG_pre]; exact (hBsh.ae_eq_rat_stay_Icc (T - h) (δ / 2)).symm
  have hsub_ae : (((fun ω u ↦ Bsh u ω) ⁻¹' Gset) ∩ (B h ⁻¹' Ixy)) ≤ᵐ[P]
      {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x + B s ω - y| ≤ δ} := by
    filter_upwards [hG_ae] with ω hω ⟨hGω, hBω⟩ s hhs hsT
    have hstay : ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2 := hω.mp hGω
    have hsh := hstay (s - h) (tsub_le_tsub_right hsT h)
    have hBsh_val : Bsh (s - h) ω = B s ω - B h ω := by
      simp [Bsh, add_tsub_cancel_of_le hhs]
    rw [hBsh_val] at hsh
    have hBh : |x + B h ω - y| ≤ δ / 2 :=
      abs_le.mpr ⟨by linarith [hBω.1], by linarith [hBω.2]⟩
    have htri : |x + B s ω - y| ≤ |x + B h ω - y| + |B s ω - B h ω| := by
      have heq : x + B s ω - y = (x + B h ω - y) + (B s ω - B h ω) := by ring
      rw [heq]; exact abs_add_le _ _
    linarith
  have hprod : P.real (((fun ω u ↦ Bsh u ω) ⁻¹' Gset) ∩ (B h ⁻¹' Ixy)) =
      P.real (B h ⁻¹' Ixy) * P.real {ω | ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2} := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul Gset Ixy hGset_meas measurableSet_Icc,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, measureReal_congr hG_ae, mul_comm]
  have hBh_ge : δ * gaussianPDFReal 0 h (R + δ / 2) ≤ P.real (B h ⁻¹' Ixy) := by
    rw [show B h ⁻¹' Ixy = {ω | B h ω ∈ Ixy} from rfl,
      (hB.hasLaw_eval h).measureReal_eq (p := (· ∈ Ixy)) measurableSet_Icc,
      show {z : ℝ | z ∈ Ixy} = Ixy from rfl]
    exact gaussianReal_Icc_uniform_ge hh hδ (by rwa [abs_sub_comm])
  calc (δ * gaussianPDFReal 0 h (R + δ / 2)) *
        P.real {ω | ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2}
      ≤ P.real (B h ⁻¹' Ixy) * P.real {ω | ∀ u : ℝ≥0, u ≤ T - h → |Bsh u ω| ≤ δ / 2} :=
        mul_le_mul_of_nonneg_right hBh_ge measureReal_nonneg
    _ = P.real (((fun ω u ↦ Bsh u ω) ⁻¹' Gset) ∩ (B h ⁻¹' Ixy)) := hprod.symm
    _ ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x + B s ω - y| ≤ δ} :=
        measureReal_mono_ae' hsub_ae

end CorridorAndTubePositivity

end ProbabilityTheory

namespace TauCeti.Probability

section CorridorAndTubePositivityVec

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ι : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ} {E : Ω → ℝ}

private lemma probReal_iInter_coord_tube_eq_prod (hW : IsBrownianVector W P)
    (a b : ℝ≥0) (hab : a ≤ b) (x y : EuclideanSpace ℝ ι) (δ : ℝ) :
    P.real (⋂ i : ι, {ω | ∀ s : ℝ≥0, a ≤ s → s ≤ b → |x i + W i s ω - y i| ≤ δ}) =
      ∏ i : ι, P.real {ω | ∀ s : ℝ≥0, a ≤ s → s ≤ b → |x i + W i s ω - y i| ≤ δ} := by
  have := hW.isProbabilityMeasure
  have : Countable (ratGridIcc a b) := (countable_ratGridIcc a b).to_subtype
  let Si : ι → Set (ℝ≥0 → ℝ) := fun i ↦
    ⋂ s : ratGridIcc a b, {f | |x i + f s.val - y i| ≤ δ}
  have hSi_meas (i : ι) : MeasurableSet (Si i) :=
    MeasurableSet.iInter fun s ↦
      measurableSet_Iic.preimage
        (continuous_abs.measurable.comp
          ((measurable_const.add (measurable_pi_apply s.val)).sub measurable_const))
  have hae_coord (i : ι) :
      {ω | ∀ s : ℝ≥0, a ≤ s → s ≤ b → |x i + W i s ω - y i| ≤ δ} =ᵐ[P]
        (fun ω t ↦ W i t ω) ⁻¹' (Si i) := by
    filter_upwards [hW.ae_continuous i] with ω hω
    have hcont : Continuous (fun s : ℝ≥0 ↦ |x i + W i s ω - y i|) :=
      continuous_abs.comp ((continuous_const.add hω).sub continuous_const)
    have hiff := forall_Icc_le_iff_forall_ratGridIcc hcont hab δ
    simpa [Si] using hiff
  have hae_inter :
      (⋂ i : ι, {ω | ∀ s : ℝ≥0, a ≤ s → s ≤ b → |x i + W i s ω - y i| ≤ δ}) =ᵐ[P]
        ⋂ i : ι, (fun ω t ↦ W i t ω) ⁻¹' (Si i) :=
    EventuallyEqSet.countable_iInter hae_coord
  rw [measureReal_congr hae_inter, measureReal_def,
    hW.iIndepFun.meas_iInter (fun i ↦ ⟨Si i, hSi_meas i, rfl⟩),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, measureReal_congr (hae_coord i)]

/-- **Multidimensional Brownian small-ball retention positivity**: for any `IsBrownianVector W P`,
`ρ > 0`, and horizon `T : ℝ≥0`,
`0 < P.real {ω | ∀ s : ℝ≥0, s ≤ T → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ}`. -/
theorem IsBrownianVector.probReal_stay_ball_pos (hW : IsBrownianVector W P)
    {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ≥0) :
    0 < P.real {ω | ∀ s : ℝ≥0, s ≤ T → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} := by
  have := hW.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have huniv : {ω | ∀ s : ℝ≥0, s ≤ T → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro s _
      have hzero : euclideanDisplacedProcess 0 W s ω = 0 := by ext i; exact isEmptyElim i
      rw [hzero, norm_zero]; exact hρ.le
    rw [huniv, probReal_univ]; exact zero_lt_one
  · have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    set δ : ℝ := ρ / Real.sqrt (Fintype.card ι : ℝ)
    have hδ_pos : 0 < δ := div_pos hρ (Real.sqrt_pos.mpr hd_pos)
    have hsub :
        (⋂ i : ι, {ω | ∀ s : ℝ≥0, 0 ≤ s → s ≤ T →
          |(0 : EuclideanSpace ℝ ι) i + W i s ω - (0 : EuclideanSpace ℝ ι) i| ≤ δ}) ⊆
        {ω | ∀ s : ℝ≥0, s ≤ T → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ ρ} := by
      intro ω hω s hs
      have hsq : ‖euclideanDisplacedProcess 0 W s ω‖ ^ 2 ≤ ρ ^ 2 := by
        rw [norm_sq_euclideanDisplacedProcess, squaredBesselProcess_apply]
        calc ∑ i : ι, ((0 : EuclideanSpace ℝ ι) i + W i s ω) ^ 2
            = ∑ i : ι, |W i s ω| ^ 2 := by simp [sq_abs]
          _ ≤ ∑ _i : ι, δ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := mem_iInter.mp hω i s zero_le hs
              simp only [PiLp.zero_apply, zero_add, sub_zero] at hi
              exact pow_le_pow_left₀ (abs_nonneg _) hi 2
          _ = (Fintype.card ι : ℝ) * (ρ ^ 2 / (Fintype.card ι : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
          _ = ρ ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
      nlinarith [norm_nonneg (euclideanDisplacedProcess 0 W s ω)]
    have hprod_pos :
        0 < ∏ i : ι, P.real {ω | ∀ s : ℝ≥0, 0 ≤ s → s ≤ T →
          |(0 : EuclideanSpace ℝ ι) i + W i s ω - (0 : EuclideanSpace ℝ ι) i| ≤ δ} := by
      refine Finset.prod_pos fun i _ ↦ ?_
      have heq : {ω | ∀ s : ℝ≥0, 0 ≤ s → s ≤ T →
          |(0 : EuclideanSpace ℝ ι) i + W i s ω - (0 : EuclideanSpace ℝ ι) i| ≤ δ} =
          {ω | ∀ s : ℝ≥0, s ≤ T → |W i s ω| ≤ δ} := by ext ω; simp
      rw [heq]
      exact (hW.isBrownianReal i).probReal_stay_Icc_pos hδ_pos T
    rw [← probReal_iInter_coord_tube_eq_prod hW 0 T (zero_le (a := T)) 0 0 δ] at hprod_pos
    exact hprod_pos.trans_le (measureReal_mono hsub)

/-- **Multidimensional uniform target-tube positivity**: for `IsBrownianVector W P`, `R : ℝ`,
`ρ > 0`, and `0 < h ≤ T`, there exists `p > 0` such that for all `x, y : EuclideanSpace ℝ ι`
with `‖x - y‖ ≤ R`,
`p ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ}`. -/
theorem IsBrownianVector.exists_pos_le_probReal_tube (hW : IsBrownianVector W P)
    {R ρ : ℝ} (hρ : 0 < ρ) {h T : ℝ≥0} (hh : 0 < h) (hhT : h ≤ T) :
    ∃ p > 0, ∀ x y : EuclideanSpace ℝ ι, ‖x - y‖ ≤ R →
      p ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T →
        ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} := by
  have := hW.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, zero_lt_one, fun x y _ ↦ ?_⟩
    have huniv : {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T →
        ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro s _ _
      have hzero : euclideanDisplacedProcess x W s ω - y = 0 := by ext i; exact isEmptyElim i
      rw [hzero, norm_zero]; exact hρ.le
    rw [huniv, probReal_univ]
  · have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    set δ : ℝ := ρ / Real.sqrt (Fintype.card ι : ℝ)
    have hδ_pos : 0 < δ := div_pos hρ (Real.sqrt_pos.mpr hd_pos)
    have h1d : ∀ i : ι, ∃ p > 0, ∀ a b : ℝ, |a - b| ≤ R →
        p ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |a + W i s ω - b| ≤ δ} :=
      fun i ↦ (hW.isBrownianReal i).exists_pos_le_probReal_tube hδ_pos hh T
    choose p hp_pos hp_le using h1d
    refine ⟨∏ i : ι, p i, Finset.prod_pos fun i _ ↦ hp_pos i, fun x y hxy ↦ ?_⟩
    have hsub : (⋂ i : ι, {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x i + W i s ω - y i| ≤ δ}) ⊆
        {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} := by
      intro ω hω s hhs hsT
      have hsq : ‖euclideanDisplacedProcess x W s ω - y‖ ^ 2 ≤ ρ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : ι, ‖(euclideanDisplacedProcess x W s ω - y) i‖ ^ 2
            = ∑ i : ι, |x i + W i s ω - y i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
                simp [euclideanDisplacedProcess_apply, Real.norm_eq_abs]
          _ ≤ ∑ _i : ι, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (mem_iInter.mp hω i s hhs hsT) 2
          _ = (Fintype.card ι : ℝ) * (ρ ^ 2 / (Fintype.card ι : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
          _ = ρ ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
      nlinarith [norm_nonneg (euclideanDisplacedProcess x W s ω - y)]
    have hcoord_le (i : ι) : |x i - y i| ≤ R := by
      calc |x i - y i| = ‖(x - y) i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
        _ ≤ R := hxy
    have hprod_le :
        ∏ i : ι, p i ≤
          ∏ i : ι, P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x i + W i s ω - y i| ≤ δ} :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hp_pos i).le) fun i _ ↦ hp_le i (x i) (y i) (hcoord_le i)
    calc ∏ i : ι, p i
        ≤ ∏ i : ι, P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x i + W i s ω - y i| ≤ δ} := hprod_le
      _ = P.real (⋂ i : ι, {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → |x i + W i s ω - y i| ≤ δ}) :=
          (probReal_iInter_coord_tube_eq_prod hW h T hhT x y δ).symm
      _ ≤ P.real {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T →
            ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} := measureReal_mono hsub

/-- **Multidimensional uniform target-tube + `Exp(1)` survival positivity**: for
`IsBrownianVector W P`, an independent `Exp(1)` lifetime `E`, `R : ℝ`, `ρ > 0`, and `0 < h ≤ T`,
there exists `p > 0` such that for all `x, y : EuclideanSpace ℝ ι` with `‖x - y‖ ≤ R`,
`p ≤ P.real {ω | (T : ℝ) < E ω ∧ ∀ s : ℝ≥0, h ≤ s → s ≤ T → ‖x + W s ω - y‖ ≤ ρ}`. -/
theorem IsBrownianVector.exists_pos_le_probReal_survive_and_tube (hW : IsBrownianVector W P)
    (hE : HasLaw E (expMeasure 1) P) (hIndep : IndepFun (fun ω i t ↦ W i t ω) E P)
    {R ρ : ℝ} (hρ : 0 < ρ) {h T : ℝ≥0} (hh : 0 < h) (hhT : h ≤ T) :
    ∃ p > 0, ∀ x y : EuclideanSpace ℝ ι, ‖x - y‖ ≤ R →
      p ≤ P.real {ω | (T : ℝ) < E ω ∧ ∀ s : ℝ≥0, h ≤ s → s ≤ T →
        ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} := by
  have := hW.isProbabilityMeasure
  obtain ⟨p₀, hp₀_pos, hp₀_le⟩ := hW.exists_pos_le_probReal_tube (R := R) hρ hh hhT
  refine ⟨Real.exp (-(T : ℝ)) * p₀, mul_pos (Real.exp_pos _) hp₀_pos, fun x y hxy ↦ ?_⟩
  have : Countable (ratGridIcc h T) := (countable_ratGridIcc h T).to_subtype
  let Bset : Set (ι → ℝ≥0 → ℝ) :=
    ⋂ s : ratGridIcc h T, {f | ‖WithLp.toLp 2 (fun i : ι ↦ x i + f i s.val) - y‖ ≤ ρ}
  have hBset_meas : MeasurableSet Bset := by
    refine MeasurableSet.iInter fun s ↦ ?_
    have hmap : Measurable (fun f : ι → ℝ≥0 → ℝ ↦
        ‖WithLp.toLp 2 (fun i : ι ↦ x i + f i s.val) - y‖) :=
      continuous_norm.measurable.comp
        (((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ measurable_const.add
            ((measurable_pi_apply s.val).comp (measurable_pi_apply i)))).sub measurable_const)
    exact measurableSet_Iic.preimage hmap
  have htube_ae :
      {ω | ∀ s : ℝ≥0, h ≤ s → s ≤ T → ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} =ᵐ[P]
        (fun ω i t ↦ W i t ω) ⁻¹' Bset := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hW.ae_continuous i] with ω hω
    have hcont : Continuous (fun s : ℝ≥0 ↦ ‖euclideanDisplacedProcess x W s ω - y‖) :=
      (((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
        (continuous_pi fun i ↦ continuous_const.add (hω i))).sub continuous_const).norm
    have hiff := forall_Icc_le_iff_forall_ratGridIcc hcont hhT ρ
    simpa [Bset, euclideanDisplacedProcess_def] using hiff
  have hinter_ae :
      {ω | (T : ℝ) < E ω ∧ ∀ s : ℝ≥0, h ≤ s → s ≤ T →
          ‖euclideanDisplacedProcess x W s ω - y‖ ≤ ρ} =ᵐ[P]
        ((fun ω i t ↦ W i t ω) ⁻¹' Bset) ∩ (E ⁻¹' Ioi (T : ℝ)) := by
    filter_upwards [htube_ae] with ω hω
    simp [hω, and_comm]
  have htail : P.real (E ⁻¹' Ioi (T : ℝ)) = Real.exp (-(T : ℝ)) := by
    rw [show E ⁻¹' Ioi (T : ℝ) = {ω | E ω ∈ Ioi (T : ℝ)} from rfl,
      hE.measureReal_eq (p := (· ∈ Ioi (T : ℝ))) measurableSet_Ioi,
      show {z : ℝ | z ∈ Ioi (T : ℝ)} = Ioi (T : ℝ) from rfl,
      measureReal_Ioi_expMeasure one_pos (T : ℝ), ite_eq_left (NNReal.coe_nonneg T), one_mul]
  rw [measureReal_congr hinter_ae, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul Bset (Ioi (T : ℝ)) hBset_meas measurableSet_Ioi,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, htail,
    ← measureReal_congr htube_ae, mul_comm (P.real _)]
  exact mul_le_mul_of_nonneg_left (hp₀_le x y hxy) (Real.exp_pos _).le

end CorridorAndTubePositivityVec

/-! ### 5. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section WitnessesVec

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- **Negative sharpness witness (radius `ρ = 0`)**: when `Nonempty ι` and `0 < T`, staying inside
the closed ball of radius `0` on `[0, T]` has probability `0`. -/
theorem IsBrownianVector.probReal_stay_ball_zero_eq_zero [Nonempty ι]
    (hW : IsBrownianVector W P) {T : ℝ≥0} (hT : 0 < T) :
    P.real {ω | ∀ s : ℝ≥0, s ≤ T → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ 0} = 0 := by
  have := hW.isProbabilityMeasure
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsub : {ω | ∀ s : ℝ≥0, s ≤ T → ‖euclideanDisplacedProcess 0 W s ω‖ ≤ 0} ⊆
      {ω | W i₀ T ω = 0} := by
    intro ω hω
    have hnorm0 : ‖euclideanDisplacedProcess 0 W T ω‖ = 0 :=
      le_antisymm (hω T le_rfl) (norm_nonneg _)
    have hvec0 : euclideanDisplacedProcess 0 W T ω = 0 := norm_eq_zero.mp hnorm0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) hvec0
    simpa only [mem_ofPred_eq, euclideanDisplacedProcess_apply, PiLp.zero_apply, zero_add] using
      hcoord
  have hzero : P.real {ω | W i₀ T ω = 0} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hT.ne'
    rw [((hW.isPreBrownianReal i₀).hasLaw_eval T).measureReal_eq
      (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0),
      show {x : ℝ | x = 0} = {(0 : ℝ)} from rfl, measureReal_def, measure_singleton,
      ENNReal.toReal_zero]
  exact le_antisymm ((measureReal_mono hsub).trans hzero.le) measureReal_nonneg

end WitnessesVec

end TauCeti.Probability

namespace ProbabilityTheory

section Witnesses

/-- **Domain-authentic `[Nontrivial]` witness for short-time ball retention, independent `Exp(1)`
killing asymptotics, uniform tube positivity, and sharp radius-zero collapse** on the product
space `(Fin 2 → ℕ → C(unitInterval, ℝ)) × ℝ` equipped with
`(piGluedWienerMeasure (Fin 2)).prod (expMeasure 1)`. -/
theorem exists_nontrivial_euclideanStayBall_witness :
    let Ω₀ := (Fin 2 → ℕ → C(unitInterval, ℝ)) × ℝ
    let P₀ : Measure Ω₀ := (piGluedWienerMeasure (Fin 2)).prod (expMeasure 1)
    let W₀ : Fin 2 → ℝ≥0 → Ω₀ → ℝ := fun i t p ↦ piGluedWienerProcess (Fin 2) i t p.1
    let E₀ : Ω₀ → ℝ := Prod.snd
    Nontrivial Ω₀ ∧
      IsBrownianVector W₀ P₀ ∧
      HasLaw E₀ (expMeasure 1) P₀ ∧
      IndepFun (fun p i t ↦ W₀ i t p) E₀ P₀ ∧
      Tendsto
        (fun h : ℝ≥0 ↦
          P₀.real {p | ∃ s : ℝ≥0, s ≤ h ∧ 1 < ‖euclideanDisplacedProcess 0 W₀ s p‖} / (h : ℝ))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun h : ℝ≥0 ↦
          (1 - P₀.real {p | (h : ℝ) < E₀ p ∧
            ∀ s : ℝ≥0, s ≤ h → ‖euclideanDisplacedProcess 0 W₀ s p‖ ≤ 1}) / (h : ℝ))
        (𝓝[>] 0) (𝓝 1) ∧
      0 < P₀.real {p | ∀ s : ℝ≥0, s ≤ 1 → ‖euclideanDisplacedProcess 0 W₀ s p‖ ≤ 1} ∧
      P₀.real {p | ∀ s : ℝ≥0, s ≤ 1 → ‖euclideanDisplacedProcess 0 W₀ s p‖ ≤ 0} = 0 := by
  intro Ω₀ P₀ W₀ E₀
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure P₀ := by dsimp [P₀]; infer_instance
  have hW_base := isBrownianVector_piGluedWienerProcess (Fin 2)
  have hfst : MeasurePreserving (Prod.fst : Ω₀ → Fin 2 → ℕ → C(unitInterval, ℝ)) P₀
      (piGluedWienerMeasure (Fin 2)) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Ω₀ → ℝ) P₀ (expMeasure 1) := measurePreserving_snd
  have hE₀ : HasLaw E₀ (expMeasure 1) P₀ := hsnd.hasLaw
  have hW₀_pre : IsPreBrownianVector W₀ P₀ := by
    refine ⟨fun i ↦ ⟨fun I ↦ ((hW_base.isPreBrownianReal i).hasLaw I).comp hfst.hasLaw⟩, ?_⟩
    have hind_base := hW_base.iIndepFun
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_base ⊢
    intro S sets hsets
    have hm (i : Fin 2) : Measurable (fun ω t ↦ piGluedWienerProcess (Fin 2) i t ω) :=
      Measurable.of_eval fun t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)
    have hpre : (⋂ i ∈ S, (fun p t ↦ W₀ i t p) ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun ω t ↦ piGluedWienerProcess (Fin 2) i t ω) ⁻¹' sets i) := by
      ext p; simp [W₀]
    have hI_meas : MeasurableSet
        (⋂ i ∈ S, (fun ω t ↦ piGluedWienerProcess (Fin 2) i t ω) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (hm i)
    rw [hpre, hfst.measure_preimage hI_meas.nullMeasurableSet, hind_base S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [show (fun p t ↦ W₀ i t p) ⁻¹' sets i =
        Prod.fst ⁻¹' ((fun ω t ↦ piGluedWienerProcess (Fin 2) i t ω) ⁻¹' sets i) from rfl,
      hfst.measure_preimage ((hsets i hi).preimage (hm i)).nullMeasurableSet]
  have hW₀ : IsBrownianVector W₀ P₀ :=
    ⟨hW₀_pre, fun i ↦ Eventually.of_forall fun p ↦ continuous_gluedWienerProcess (p.1 i)⟩
  have hIndep : IndepFun (fun p i t ↦ W₀ i t p) E₀ P₀ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let f : (Fin 2 → ℕ → C(unitInterval, ℝ)) → Fin 2 → ℝ≥0 → ℝ :=
      fun ω i t ↦ piGluedWienerProcess (Fin 2) i t ω
    have hf_meas : Measurable f :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun u ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)
    have heq : (fun p i t ↦ W₀ i t p) ⁻¹' s ∩ E₀ ⁻¹' t = (f ⁻¹' s) ×ˢ t := by
      ext p; rfl
    rw [heq, Measure.prod_prod,
      show (fun p i t ↦ W₀ i t p) ⁻¹' s = Prod.fst ⁻¹' (f ⁻¹' s) from rfl,
      show E₀ ⁻¹' t = Prod.snd ⁻¹' t from rfl,
      hfst.measure_preimage (hs.preimage hf_meas).nullMeasurableSet,
      hsnd.measure_preimage ht.nullMeasurableSet]
  refine ⟨inferInstance, hW₀, hE₀, hIndep,
    hW₀.tendsto_probReal_exit_ball_div_zero one_pos,
    hW₀.tendsto_one_sub_probReal_survive_and_stay_ball_div hE₀ hIndep one_pos,
    hW₀.probReal_stay_ball_pos one_pos 1,
    hW₀.probReal_stay_ball_zero_eq_zero zero_lt_one⟩

end Witnesses

end ProbabilityTheory
