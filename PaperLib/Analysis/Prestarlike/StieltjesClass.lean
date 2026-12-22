module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import Mathlib.Analysis.Complex.CauchyIntegral

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.Complex.RealIdentity

/-!
# The Ruscheweyh–Salinas–Sugawa Stieltjes Class on the Slit Half-Plane

This module develops the complex-analytic, Hausdorff-moment, and Pick / complete-Bernstein theory
of the Ruscheweyh–Salinas–Sugawa Stieltjes class $\mathcal{T}$ on the cut plane
$\mathbb{\Lambda} = \{z \in \mathbb{C} : \mathrm{Im}\, z \neq 0 \lor \mathrm{Re}\, z < 1\}$.

## Main declarations

* `Complex.unitStieltjesTransform`: the unit-interval Stieltjes transform
  $z \mapsto \int_{[0, 1]} (1 - z x)^{-1}\, \rho(\mathrm{d}x)$ of a measure $\rho$ on
  `unitInterval`.
* `Complex.InUnitStieltjesClass`: membership in the Stieltjes class $\mathcal{T}$ on
  $\{z \in \mathbb{C} : \mathrm{Im}\, z \neq 0 \lor \mathrm{Re}\, z < 1\}$.
* `Complex.inUnitStieltjesClass_iff_exists_measure_Icc`: direct `Measure ℝ` characterization via
  probability measures supported on `Set.Icc (0 : ℝ) 1`.
* `Complex.differentiableOn_unitStieltjesTransform`,
  `Complex.analyticOnNhd_unitStieltjesTransform`, `Complex.deriv_unitStieltjesTransform`:
  holomorphy and differentiation under the integral sign on $\mathbb{\Lambda}$.
* `Complex.hasSum_unitStieltjesTransform_ball`,
  `Complex.iteratedDeriv_unitStieltjesTransform_zero_div_factorial`,
  `Complex.eq_of_eqOn_unitStieltjesTransform_ball`: Taylor moment expansion on `Metric.ball 0 1`
  and uniqueness of the representing measure.
* `Complex.inUnitStieltjesClass_iff_isCompletelyMonotoneSeq`,
  `Complex.inUnitStieltjesClass_unitStieltjesTransform_hausdorffMeasure`,
  `Complex.exists_inUnitStieltjesClass_taylor_mul`: Hausdorff completely-monotone-sequence
  characterization and Hadamard-coefficient product closure of $\mathcal{T}$.
* `Complex.inUnitStieltjesClass_iff_pick`: Pick / complete-Bernstein characterization of
  $\mathcal{T}$ on $\mathbb{\Lambda}$.
* `Complex.one_half_le_re_of_inUnitStieltjesClass`,
  `Complex.one_half_lt_re_of_inUnitStieltjesClass`,
  `Complex.inUnitStieltjesClass_const_one`, `Complex.inUnitStieltjesClass_inv_one_sub`,
  `Complex.not_inUnitStieltjesClass_one_add`, `Complex.not_inUnitStieltjesClass_cayley`:
  half-plane real-part bounds on the unit disk and concrete positive and negative witnesses.

## References

* Pierre Mergny, *Stability of the Markov-Krein Transform Under Classical Convolutions*,
  arXiv:2610.18436 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped unitInterval ENNReal NNReal Topology

namespace Complex

private abbrev slitOne : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re < 1}

private lemma isOpen_slitOne : IsOpen slitOne :=
  (isOpen_ne.preimage continuous_im).union (isOpen_lt continuous_re continuous_const)

private lemma zero_mem_slitOne : (0 : ℂ) ∈ slitOne := Or.inr (by simp)

private lemma ball_zero_one_subset_slitOne : Metric.ball (0 : ℂ) 1 ⊆ slitOne := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz
  exact Or.inr ((re_le_norm z).trans_lt hz)

private lemma sub_inv_mem_slitOne_of_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) :
    1 - w⁻¹ ∈ slitOne := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  rcases mem_slitPlane_iff.mp hw with hre | him
  · right
    rw [sub_re, one_re, inv_re]
    have hpos : 0 < w.re / normSq w := div_pos hre (normSq_pos.mpr hw0)
    linarith
  · left
    rw [sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
    exact div_ne_zero him (normSq_pos.mpr hw0).ne'

private lemma one_sub_mem_slitPlane_of_mem_slitOne {z : ℂ} (hz : z ∈ slitOne) :
    1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hz with him | hre
  · right; rw [sub_im, one_im, zero_sub]; exact neg_ne_zero.mpr him
  · left; rw [sub_re, one_re]; linarith

private lemma isPreconnected_slitOne : IsPreconnected slitOne := by
  have himg : (fun w : ℂ ↦ 1 - w) '' slitPlane = slitOne := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases mem_slitPlane_iff.mp hw with hre | him
      · right; rw [sub_re, one_re]; linarith
      · left; rw [sub_im, one_im, zero_sub]; exact neg_ne_zero.mpr him
    · intro hz
      exact ⟨1 - z, one_sub_mem_slitPlane_of_mem_slitOne hz, by ring⟩
  rw [← himg]
  have hpath := starConvex_one_slitPlane.isPathConnected one_mem_slitPlane
  exact hpath.isConnected.isPreconnected.image _ (continuous_const.sub continuous_id).continuousOn

private lemma eqOn_slitOne_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ slitOne) (hf₂ : AnalyticOnNhd ℂ f₂ slitOne)
    (hball : EqOn f₁ f₂ (Metric.ball 0 1)) : EqOn f₁ f₂ slitOne :=
  hf₁.eqOn_of_preconnected_of_eventuallyEq hf₂ isPreconnected_slitOne zero_mem_slitOne
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hball)

private lemma eqOn_slitOne_of_ofReal_lt_one_eq {f₁ f₂ : ℂ → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ slitOne) (hf₂ : AnalyticOnNhd ℂ f₂ slitOne)
    (hreal : ∀ r : ℝ, r < 1 → f₁ r = f₂ r) : EqOn f₁ f₂ slitOne := by
  refine hf₁.eqOn_of_preconnected_of_frequently_eq hf₂ isPreconnected_slitOne zero_mem_slitOne ?_
  have htend : Tendsto (fun n : ℕ ↦ ((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        simpa using h0.neg
      simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp h1
    · simp only [mem_compl_iff, mem_singleton_iff, ← ofReal_zero, ofReal_inj]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith))

private lemma exists_pos_ball_le_norm_one_sub_mul {z : ℂ} (hz : z ∈ slitOne) :
    ∃ δ > 0, ∃ c > 0, ∀ w ∈ Metric.ball z δ, ∀ x : unitInterval,
      c ≤ ‖1 - w * (x : ℝ)‖ := by
  have h1 : ∃ c > 0, ∀ x : unitInterval, c ≤ ‖1 - z * (x : ℝ)‖ := by
    rcases hz with him | hre
    · by_cases hre0 : z.re ≤ 1 / 2
      · refine ⟨1 / 2, by norm_num, fun x ↦ ?_⟩
        have hx0 : 0 ≤ (x : ℝ) := x.property.1
        have hx1 : (x : ℝ) ≤ 1 := x.property.2
        have hre_le : 1 / 2 ≤ (1 - z * (x : ℝ)).re := by
          simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
          rcases le_or_gt z.re 0 with hz0 | hz0 <;> nlinarith
        exact hre_le.trans (re_le_norm _)
      · push Not at hre0
        have hz_ne : z ≠ 0 := by rintro rfl; simp at him
        let c₀ := min (1 / 2) (|z.im| / (2 * ‖z‖))
        have hc₀ : 0 < c₀ := lt_min (by norm_num) (div_pos (abs_pos.mpr him) (by positivity))
        refine ⟨c₀, hc₀, fun x ↦ ?_⟩
        rcases le_or_gt (x : ℝ) (1 / (2 * ‖z‖)) with hx | hx
        · have htri : 1 - ‖z * (x : ℝ)‖ ≤ ‖1 - z * (x : ℝ)‖ := by
            have := norm_sub_norm_le (1 : ℂ) (z * (x : ℝ))
            simpa using this
          have hzx : ‖z * (x : ℝ)‖ ≤ 1 / 2 := by
            rw [norm_mul, norm_real, Real.norm_of_nonneg x.property.1]
            exact (mul_le_mul_of_nonneg_left hx (norm_nonneg z)).trans_eq
              (by field_simp [norm_ne_zero_iff.mpr hz_ne])
          exact (min_le_left _ _).trans (by linarith)
        · have him_eq : |(1 - z * (x : ℝ)).im| = |z.im| * (x : ℝ) := by
            simp only [sub_im, one_im, zero_sub, abs_neg, mul_im, ofReal_re, ofReal_im,
              mul_zero, zero_add, abs_mul, abs_of_nonneg x.property.1]
          have him_le : |z.im| / (2 * ‖z‖) ≤ ‖1 - z * (x : ℝ)‖ := by
            calc |z.im| / (2 * ‖z‖)
                = |z.im| * (1 / (2 * ‖z‖)) := by ring
              _ ≤ |z.im| * (x : ℝ) :=
                  mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
              _ = |(1 - z * (x : ℝ)).im| := him_eq.symm
              _ ≤ ‖1 - z * (x : ℝ)‖ := abs_im_le_norm _
          exact (min_le_right _ _).trans him_le
    · refine ⟨min 1 (1 - z.re), lt_min one_pos (sub_pos.mpr hre), fun x ↦ ?_⟩
      have hx0 : 0 ≤ (x : ℝ) := x.property.1
      have hx1 : (x : ℝ) ≤ 1 := x.property.2
      have hre_le : min 1 (1 - z.re) ≤ (1 - z * (x : ℝ)).re := by
        simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        rcases le_or_gt z.re 0 with hz0 | hz0
        · exact (min_le_left _ _).trans (by nlinarith)
        · exact (min_le_right _ _).trans (by nlinarith)
      exact hre_le.trans (re_le_norm _)
  obtain ⟨c, hc, hzc⟩ := h1
  refine ⟨c / 2, half_pos hc, c / 2, half_pos hc, fun w hw x ↦ ?_⟩
  have hwz : ‖w - z‖ < c / 2 := by rwa [← dist_eq_norm]
  have hdiff : ‖(1 - z * (x : ℝ)) - (1 - w * (x : ℝ))‖ ≤ ‖w - z‖ := by
    have heq : (1 : ℂ) - z * (x : ℝ) - (1 - w * (x : ℝ)) = (w - z) * (x : ℝ) := by ring
    rw [heq, norm_mul, norm_real, Real.norm_of_nonneg x.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) x.property.2
  have htri : ‖1 - z * (x : ℝ)‖ ≤
      ‖1 - w * (x : ℝ)‖ + ‖(1 - z * (x : ℝ)) - (1 - w * (x : ℝ))‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (1 - w * (x : ℝ)) ((1 - z * (x : ℝ)) - (1 - w * (x : ℝ)))
  linarith [hzc x]

private lemma one_sub_mul_ne_zero {z : ℂ} (hz : z ∈ slitOne) (x : unitInterval) :
    1 - z * (x : ℝ) ≠ 0 := by
  obtain ⟨δ, hδ, c, hc, hb⟩ := exists_pos_ball_le_norm_one_sub_mul hz
  exact norm_pos_iff.mp (hc.trans_le (hb z (Metric.mem_ball_self hδ) x))

/-! ### 1. Unit-interval Stieltjes transform and the Stieltjes class `𝒯` -/

/-- The unit-interval Stieltjes transform `z ↦ ∫ x : unitInterval, (1 - z * x)⁻¹ ∂ρ`. -/
def unitStieltjesTransform (ρ : Measure unitInterval) (z : ℂ) : ℂ :=
  ∫ x : unitInterval, (1 - z * (x : ℝ))⁻¹ ∂ρ

theorem unitStieltjesTransform_def (ρ : Measure unitInterval) (z : ℂ) :
    unitStieltjesTransform ρ z = ∫ x : unitInterval, (1 - z * (x : ℝ))⁻¹ ∂ρ := rfl

@[simp, grind =]
theorem unitStieltjesTransform_apply (ρ : Measure unitInterval) (z : ℂ) :
    unitStieltjesTransform ρ z = ∫ x : unitInterval, (1 - z * (x : ℝ))⁻¹ ∂ρ := rfl

/-- Evaluating `unitStieltjesTransform ρ` at `0` yields the total real mass `ρ.real Set.univ`. -/
@[grind =]
theorem unitStieltjesTransform_zero (ρ : Measure unitInterval) :
    unitStieltjesTransform ρ 0 = ρ.real Set.univ := by
  simp [unitStieltjesTransform_apply]

/-- For a probability measure `ρ` on `unitInterval`, `unitStieltjesTransform ρ 0 = 1`. -/
theorem unitStieltjesTransform_zero_of_isProbabilityMeasure (ρ : Measure unitInterval)
    [IsProbabilityMeasure ρ] : unitStieltjesTransform ρ 0 = 1 := by
  simp

/-- A function `g : ℂ → ℂ` belongs to the Ruscheweyh–Salinas–Sugawa Stieltjes class `𝒯` if it
agrees on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}` with `unitStieltjesTransform ρ` for some Borel
probability measure `ρ` on `unitInterval`. -/
def InUnitStieltjesClass (g : ℂ → ℂ) : Prop :=
  ∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
    EqOn g (unitStieltjesTransform ρ) {z : ℂ | z.im ≠ 0 ∨ z.re < 1}

theorem inUnitStieltjesClass_def (g : ℂ → ℂ) :
    InUnitStieltjesClass g =
      (∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
        EqOn g (unitStieltjesTransform ρ) {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) := rfl

@[simp, grind =]
theorem inUnitStieltjesClass_iff {g : ℂ → ℂ} :
    InUnitStieltjesClass g ↔
      ∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
        EqOn g (unitStieltjesTransform ρ) {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := Iff.rfl

/-- Membership in `InUnitStieltjesClass` depends only on the values of `g` on
`{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem InUnitStieltjesClass.congr {g₁ g₂ : ℂ → ℂ} (hg₁ : InUnitStieltjesClass g₁)
    (hEq : EqOn g₂ g₁ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) : InUnitStieltjesClass g₂ := by
  obtain ⟨ρ, hprob, hρ⟩ := hg₁
  exact ⟨ρ, hprob, hEq.trans hρ⟩

/-- Characterization of `InUnitStieltjesClass` via Borel probability measures on `ℝ` supported in
`Set.Icc (0 : ℝ) 1`. -/
theorem inUnitStieltjesClass_iff_exists_measure_Icc {g : ℂ → ℂ} :
    InUnitStieltjesClass g ↔
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0 ∧
        EqOn g (fun z ↦ ∫ x : ℝ, (1 - z * x)⁻¹ ∂μ) {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := by
  constructor
  · rintro ⟨ρ, hprob, hEq⟩
    let μ : Measure ℝ := ρ.map (Subtype.val : unitInterval → ℝ)
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr hprob
    have hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
      have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
        ext x; simp
      simp [hpre]
    refine ⟨μ, hμ_prob, hsupp, hEq.trans fun z _ ↦ ?_⟩
    rw [unitStieltjesTransform_apply, unitInterval.measurableEmbedding_subtypeVal.integral_map]
  · rintro ⟨μ, hprob, hsupp, hEq⟩
    let ρ : Measure unitInterval := μ.comap (Subtype.val : unitInterval → ℝ)
    have hmap : ρ.map (Subtype.val : unitInterval → ℝ) = μ := by
      rw [map_comap_subtypeVal measurableSet_Icc]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
    have hρ_prob : IsProbabilityMeasure ρ := ⟨by
      rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply, image_univ,
        Subtype.range_coe]
      have hu : μ Set.univ = μ (Set.Icc 0 1) + μ (Set.Icc 0 1)ᶜ :=
        (measure_add_measure_compl measurableSet_Icc).symm
      rw [hsupp, add_zero] at hu
      rw [← hu, measure_univ]⟩
    refine ⟨ρ, hρ_prob, hEq.trans fun z _ ↦ ?_⟩
    dsimp only
    rw [← hmap, unitInterval.measurableEmbedding_subtypeVal.integral_map, ←
        unitStieltjesTransform_apply]

/-- For a finite measure `ρ` on `unitInterval` and `z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}`, the
Stieltjes kernel `x ↦ (1 - z * x)⁻¹` is `ρ`-integrable. -/
theorem integrable_inv_one_sub_mul_unitInterval (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) :
    Integrable (fun x : unitInterval ↦ (1 - z * (x : ℝ))⁻¹) ρ := by
  have hcont : Continuous (fun x : unitInterval ↦ (1 - z * (x : ℝ))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (one_sub_mul_ne_zero hz)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiation under the integral sign for `unitStieltjesTransform ρ` at every point of
`{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem hasDerivAt_unitStieltjesTransform (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) :
    HasDerivAt (unitStieltjesTransform ρ)
      (∫ x : unitInterval, (x : ℝ) * (1 - z * (x : ℝ)) ^ (-2 : ℤ) ∂ρ) z := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_pos_ball_le_norm_one_sub_mul hz
  have hne (w : ℂ) (hw : w ∈ Metric.ball z δ) (x : unitInterval) : 1 - w * (x : ℝ) ≠ 0 :=
    norm_pos_iff.mp (hc.trans_le (hbound w hw x))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : unitInterval) ↦ (1 - w * (x : ℝ))⁻¹)
    (F' := fun (w : ℂ) (x : unitInterval) ↦ (x : ℝ) * (1 - w * (x : ℝ)) ^ (-2 : ℤ))
    (bound := fun _ : unitInterval ↦ (c ^ 2)⁻¹) (μ := ρ)
    (Metric.ball_mem_nhds z hδ)
    (Eventually.of_forall fun _ ↦ by fun_prop)
    (integrable_inv_one_sub_mul_unitInterval ρ hz)
    (by fun_prop)
    (ae_of_all _ fun x w hw ↦ ?_)
    (integrable_const _)
    (ae_of_all _ fun x w hw ↦ ?_)
  · exact key.2
  · have hle := hbound w hw x
    have hpow : (1 - w * (x : ℝ)) ^ (-2 : ℤ) = ((1 - w * (x : ℝ)) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [hpow, norm_mul, norm_real, Real.norm_of_nonneg x.property.1, norm_inv, norm_pow]
    calc (x : ℝ) * (‖1 - w * (x : ℝ)‖ ^ 2)⁻¹
        ≤ 1 * (‖1 - w * (x : ℝ)‖ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right x.property.2 (by positivity)
      _ = (‖1 - w * (x : ℝ)‖ ^ 2)⁻¹ := one_mul _
      _ ≤ (c ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  · have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w * (x : ℝ)) (-(x : ℝ)) w := by
      simpa using ((hasDerivAt_id w).mul_const ((x : ℝ) : ℂ)).const_sub (1 : ℂ)
    refine (hd1.inv (hne w hw x)).congr_deriv ?_
    have hpow : (1 - w * (x : ℝ)) ^ (-2 : ℤ) = ((1 - w * (x : ℝ)) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [hpow, neg_neg, div_eq_mul_inv]

/-- Formula for the complex derivative of `unitStieltjesTransform ρ` on
`{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem deriv_unitStieltjesTransform (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) :
    deriv (unitStieltjesTransform ρ) z =
      ∫ x : unitInterval, (x : ℝ) * (1 - z * (x : ℝ)) ^ (-2 : ℤ) ∂ρ :=
  (hasDerivAt_unitStieltjesTransform ρ hz).deriv

/-- Quotient form of `deriv (unitStieltjesTransform ρ) z` on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem deriv_unitStieltjesTransform_eq_div (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < 1}) :
    deriv (unitStieltjesTransform ρ) z =
      ∫ x : unitInterval, ((x : ℝ) : ℂ) / (1 - z * (x : ℝ)) ^ 2 ∂ρ := by
  rw [deriv_unitStieltjesTransform ρ hz]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-- `unitStieltjesTransform ρ` is complex differentiable on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem differentiableOn_unitStieltjesTransform (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
    DifferentiableOn ℂ (unitStieltjesTransform ρ) {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := fun _ hz ↦
  (hasDerivAt_unitStieltjesTransform ρ hz).differentiableAt.differentiableWithinAt

/-- `unitStieltjesTransform ρ` is complex analytic on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem analyticOnNhd_unitStieltjesTransform (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
    AnalyticOnNhd ℂ (unitStieltjesTransform ρ) {z : ℂ | z.im ≠ 0 ∨ z.re < 1} :=
  (differentiableOn_unitStieltjesTransform ρ).analyticOnNhd isOpen_slitOne

/-- Every function in `InUnitStieltjesClass` is holomorphic on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem InUnitStieltjesClass.differentiableOn {g : ℂ → ℂ} (hg : InUnitStieltjesClass g) :
    DifferentiableOn ℂ g {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := by
  obtain ⟨ρ, hprob, hEq⟩ := hg
  exact (differentiableOn_unitStieltjesTransform ρ).congr hEq

/-- Every function in `InUnitStieltjesClass` is complex analytic on
`{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`. -/
theorem InUnitStieltjesClass.analyticOnNhd {g : ℂ → ℂ} (hg : InUnitStieltjesClass g) :
    AnalyticOnNhd ℂ g {z : ℂ | z.im ≠ 0 ∨ z.re < 1} :=
  hg.differentiableOn.analyticOnNhd isOpen_slitOne

/-- Every function in `InUnitStieltjesClass` evaluates to `1` at `0`. -/
theorem InUnitStieltjesClass.apply_zero {g : ℂ → ℂ} (hg : InUnitStieltjesClass g) :
    g 0 = 1 := by
  obtain ⟨ρ, hprob, hEq⟩ := hg
  rw [hEq zero_mem_slitOne, unitStieltjesTransform_zero_of_isProbabilityMeasure]

private lemma norm_integral_pow_unitInterval_le (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    (n : ℕ) : ‖∫ x : unitInterval, (x : ℝ) ^ n ∂ρ‖ ≤ ρ.real Set.univ := by
  have hnonneg : 0 ≤ ∫ x : unitInterval, (x : ℝ) ^ n ∂ρ :=
    integral_nonneg fun x ↦ pow_nonneg x.property.1 n
  have hle : ∫ x : unitInterval, (x : ℝ) ^ n ∂ρ ≤ ∫ _ : unitInterval, (1 : ℝ) ∂ρ := by
    refine integral_mono ?_ (integrable_const _) fun x ↦ pow_le_one₀ x.property.1 x.property.2
    exact (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.norm_of_nonneg hnonneg]
  simpa using hle

/-- On the open unit disk `Metric.ball 0 1`, `unitStieltjesTransform ρ` expands into the power
series whose `n`-th coefficient is the `n`-th Hausdorff moment `∫ x : unitInterval, x ^ n ∂ρ`. -/
theorem hasSum_unitStieltjesTransform_ball (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ : ℝ) : ℂ) * z ^ n)
      (unitStieltjesTransform ρ z) := by
  rw [mem_ball_zero_iff] at hz
  have hsum_norm : Summable (fun n : ℕ ↦ ρ.real Set.univ * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
  have hint (n : ℕ) : Integrable (fun x : unitInterval ↦ (z * (x : ℝ)) ^ n) ρ :=
    ((continuous_const.mul (continuous_ofReal.comp continuous_subtypeVal)).pow
      n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : Summable (fun n : ℕ ↦ ∫ x : unitInterval, ‖(z * (x : ℝ)) ^ n‖ ∂ρ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hsum_norm
    calc ∫ x : unitInterval, ‖(z * (x : ℝ)) ^ n‖ ∂ρ
        ≤ ∫ _ : unitInterval, ‖z‖ ^ n ∂ρ := by
          refine integral_mono (hint n).norm (integrable_const _) fun x ↦ ?_
          dsimp only
          rw [norm_pow, norm_mul, norm_real, Real.norm_of_nonneg x.property.1]
          exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) x.property.1)
            (mul_le_of_le_one_right (norm_nonneg z) x.property.2) n
      _ = ρ.real Set.univ * ‖z‖ ^ n := by simp [smul_eq_mul]
  have hgeom (x : unitInterval) :
      HasSum (fun n : ℕ ↦ (z * (x : ℝ)) ^ n) ((1 - z * (x : ℝ))⁻¹) := by
    refine hasSum_geometric_of_norm_lt_one ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg x.property.1]
    exact (mul_le_of_le_one_right (norm_nonneg z) x.property.2).trans_lt hz
  have hterm (n : ℕ) :
      ((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ : ℝ) : ℂ) * z ^ n =
        ∫ x : unitInterval, (z * (x : ℝ)) ^ n ∂ρ := by
    have hpow : (fun x : unitInterval ↦ (z * (x : ℝ)) ^ n) =
        fun x : unitInterval ↦ z ^ n * (((x : ℝ) ^ n : ℝ) : ℂ) := by
      ext x; rw [mul_pow, ofReal_pow]
    rw [hpow, integral_const_mul, integral_complex_ofReal, mul_comm]
  have hconv : Summable (fun n : ℕ ↦ ∫ x : unitInterval, (z * (x : ℝ)) ^ n ∂ρ) :=
    Summable.of_norm_bounded hbound (fun n ↦ norm_integral_le_integral_norm _)
  have htsum : ∑' n : ℕ, ∫ x : unitInterval, (z * (x : ℝ)) ^ n ∂ρ =
      unitStieltjesTransform ρ z := by
    rw [← (integral_tsum_of_summable_integral_norm hint hbound).symm, unitStieltjesTransform_apply]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hgeom x).tsum_eq)
  simpa only [hterm] using htsum ▸ hconv.hasSum

private lemma hasFPowerSeriesOnBall_unitStieltjesTransform (ρ : Measure unitInterval)
    [IsFiniteMeasure ρ] :
    HasFPowerSeriesOnBall (unitStieltjesTransform ρ)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ ((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ : ℝ) : ℂ))) 0 1 := by
  refine ⟨?_, zero_lt_one, fun {y} hy ↦ ?_⟩
  · simpa using FormalMultilinearSeries.le_radius_of_bound _ (ρ.real Set.univ) (r := 1) fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one, norm_real]
      exact norm_integral_pow_unitInterval_le ρ n
  · have hy' : y ∈ Metric.ball (0 : ℂ) 1 := by
      have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
      rw [h1, Metric.eball_coe] at hy
      simpa using hy
    rw [zero_add]
    refine (hasSum_unitStieltjesTransform_ball ρ hy').congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- The `n`-th Taylor coefficient `iteratedDeriv n (unitStieltjesTransform ρ) 0 / n!` equals the
`n`-th Hausdorff moment `∫ x : unitInterval, (x : ℝ) ^ n ∂ρ`. -/
theorem iteratedDeriv_unitStieltjesTransform_zero_div_factorial (ρ : Measure unitInterval)
    [IsFiniteMeasure ρ] (n : ℕ) :
    iteratedDeriv n (unitStieltjesTransform ρ) 0 / (n.factorial : ℂ) =
      ∫ x : unitInterval, (x : ℝ) ^ n ∂ρ := by
  have hp₁ : HasFPowerSeriesAt (unitStieltjesTransform ρ)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ ((∫ x : unitInterval, (x : ℝ) ^ k ∂ρ : ℝ) : ℂ))) 0 :=
    ⟨1, hasFPowerSeriesOnBall_unitStieltjesTransform ρ⟩
  have hp₂ : HasFPowerSeriesAt (unitStieltjesTransform ρ)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ iteratedDeriv k (unitStieltjesTransform ρ) 0 / (k.factorial : ℂ))) 0 :=
    ((analyticOnNhd_unitStieltjesTransform ρ) 0 zero_mem_slitOne).hasFPowerSeriesAt
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hp₂.eq_formalMultilinearSeries hp₁)
  exact congrFun heq n

/-- Uniqueness of the representing measure: if two finite Borel measures on `unitInterval` have
equal Stieltjes transforms on `Metric.ball 0 1`, then the measures are equal. -/
theorem eq_of_eqOn_unitStieltjesTransform_ball {ρ₁ ρ₂ : Measure unitInterval}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : EqOn (unitStieltjesTransform ρ₁) (unitStieltjesTransform ρ₂) (Metric.ball 0 1)) :
    ρ₁ = ρ₂ := by
  have hev : unitStieltjesTransform ρ₁ =ᶠ[𝓝 0] unitStieltjesTransform ρ₂ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) h
  have hrep₁ : TauCeti.RepresentsHausdorffMoment ρ₁
      (fun n ↦ ∫ x : unitInterval, (x : ℝ) ^ n ∂ρ₁) :=
    TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun _ ↦ rfl⟩
  have hrep₂ : TauCeti.RepresentsHausdorffMoment ρ₂
      (fun n ↦ ∫ x : unitInterval, (x : ℝ) ^ n ∂ρ₁) := by
    refine TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun n ↦ ?_⟩
    have hc : (((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ₂ : ℝ) : ℂ)) =
        (((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ₁ : ℝ) : ℂ)) := by
      rw [← iteratedDeriv_unitStieltjesTransform_zero_div_factorial ρ₂ n,
        ← iteratedDeriv_unitStieltjesTransform_zero_div_factorial ρ₁ n,
        hev.symm.iteratedDeriv_eq n]
    exact ofReal_inj.mp hc
  exact hrep₁.unique hrep₂

/-! ### 2. Hausdorff completely monotone sequence equivalence and Hadamard product closure -/

/-- For any completely monotone sequence `a : ℕ → ℝ` with `a 0 = 1`, the Stieltjes transform of
`TauCeti.hausdorffMeasure a` belongs to `InUnitStieltjesClass`. -/
theorem inUnitStieltjesClass_unitStieltjesTransform_hausdorffMeasure {a : ℕ → ℝ}
    (ha : TauCeti.IsCompletelyMonotoneSeq a) (ha0 : a 0 = 1) :
    InUnitStieltjesClass (unitStieltjesTransform (TauCeti.hausdorffMeasure a)) :=
  ⟨TauCeti.hausdorffMeasure a, (TauCeti.isProbabilityMeasure_hausdorffMeasure_iff ha).mpr ha0,
    eqOn_refl _ _⟩

/-- For any completely monotone sequence `a : ℕ → ℝ`, the `n`-th Taylor coefficient at `0` of
`unitStieltjesTransform (TauCeti.hausdorffMeasure a)` recovers `a n`. -/
theorem iteratedDeriv_unitStieltjesTransform_hausdorffMeasure_zero_div_factorial {a : ℕ → ℝ}
    (ha : TauCeti.IsCompletelyMonotoneSeq a) (n : ℕ) :
    iteratedDeriv n (unitStieltjesTransform (TauCeti.hausdorffMeasure a)) 0 / (n.factorial : ℂ) =
      a n := by
  rw [iteratedDeriv_unitStieltjesTransform_zero_div_factorial,
    TauCeti.integral_pow_hausdorffMeasure ha n]

/-- **Hausdorff moment characterization of `InUnitStieltjesClass`**: `g ∈ 𝒯` if and only if `g` is
holomorphic on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`, `g 0 = 1`, and its Taylor coefficients at `0` are
real and form a completely monotone sequence. -/
theorem inUnitStieltjesClass_iff_isCompletelyMonotoneSeq {g : ℂ → ℂ} :
    InUnitStieltjesClass g ↔
      DifferentiableOn ℂ g {z : ℂ | z.im ≠ 0 ∨ z.re < 1} ∧ g 0 = 1 ∧
        (∀ n : ℕ, (iteratedDeriv n g 0 / (n.factorial : ℂ)).im = 0) ∧
        TauCeti.IsCompletelyMonotoneSeq
          (fun n ↦ (iteratedDeriv n g 0 / (n.factorial : ℂ)).re) := by
  constructor
  · intro hg
    obtain ⟨ρ, hprob, hEq⟩ := hg
    have hev : g =ᶠ[𝓝 0] unitStieltjesTransform ρ :=
      Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne) hEq
    have hcoeff (n : ℕ) :
        iteratedDeriv n g 0 / (n.factorial : ℂ) =
          ((∫ x : unitInterval, (x : ℝ) ^ n ∂ρ : ℝ) : ℂ) := by
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_unitStieltjesTransform_zero_div_factorial]
    have hrep : TauCeti.RepresentsHausdorffMoment ρ
        (fun n ↦ (iteratedDeriv n g 0 / (n.factorial : ℂ)).re) := by
      refine TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun n ↦ ?_⟩
      rw [hcoeff n, ofReal_re]
    refine ⟨(differentiableOn_unitStieltjesTransform ρ).congr hEq, ?_, ?_,
      hrep.isCompletelyMonotoneSeq⟩
    · rw [hEq zero_mem_slitOne, unitStieltjesTransform_zero_of_isProbabilityMeasure]
    · intro n; rw [hcoeff n, ofReal_im]
  · rintro ⟨hdiff, hg0, him, hcm⟩
    let a : ℕ → ℝ := fun n ↦ (iteratedDeriv n g 0 / (n.factorial : ℂ)).re
    have ha0 : a 0 = 1 := by
      simp [a, hg0]
    let ρ : Measure unitInterval := TauCeti.hausdorffMeasure a
    have hρ_prob : IsProbabilityMeasure ρ :=
      (TauCeti.isProbabilityMeasure_hausdorffMeasure_iff hcm).mpr ha0
    refine ⟨ρ, hρ_prob, ?_⟩
    refine eqOn_slitOne_of_eqOn_ball (hdiff.analyticOnNhd isOpen_slitOne)
      (analyticOnNhd_unitStieltjesTransform ρ) fun z hz ↦ ?_
    have hsum_g : HasSum (fun n : ℕ ↦ ((a n : ℂ) * z ^ n)) (g z) := by
      have ht := hasSum_taylorSeries_on_ball (hdiff.mono ball_zero_one_subset_slitOne) hz
      refine ht.congr_fun fun n ↦ ?_
      have hreal : iteratedDeriv n g 0 / (n.factorial : ℂ) = (a n : ℂ) := by
        apply Complex.ext
        · rfl
        · rw [him n, ofReal_im]
      simp only [sub_zero, smul_eq_mul]
      rw [← hreal, div_eq_mul_inv]
      ring
    have hsum_ρ : HasSum (fun n : ℕ ↦ ((a n : ℂ) * z ^ n)) (unitStieltjesTransform ρ z) := by
      refine (hasSum_unitStieltjesTransform_ball ρ hz).congr_fun fun n ↦ ?_
      dsimp only [ρ]
      rw [TauCeti.integral_pow_hausdorffMeasure hcm n]
    exact hsum_g.unique hsum_ρ

/-- **Hadamard-coefficient product closure of `InUnitStieltjesClass`**: if `g₁, g₂ ∈ 𝒯`, there
exists a function `h ∈ 𝒯` (unique up to equality on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`) whose Taylor
coefficients at `0` are the pointwise product of those of `g₁` and `g₂`. -/
theorem exists_inUnitStieltjesClass_taylor_mul {g₁ g₂ : ℂ → ℂ}
    (hg₁ : InUnitStieltjesClass g₁) (hg₂ : InUnitStieltjesClass g₂) :
    ∃ h : ℂ → ℂ, InUnitStieltjesClass h ∧
      (∀ n : ℕ, iteratedDeriv n h 0 / (n.factorial : ℂ) =
        (iteratedDeriv n g₁ 0 / (n.factorial : ℂ)) *
          (iteratedDeriv n g₂ 0 / (n.factorial : ℂ))) ∧
      ∀ h' : ℂ → ℂ, DifferentiableOn ℂ h' {z : ℂ | z.im ≠ 0 ∨ z.re < 1} →
        (∀ n : ℕ, iteratedDeriv n h' 0 / (n.factorial : ℂ) =
          (iteratedDeriv n g₁ 0 / (n.factorial : ℂ)) *
            (iteratedDeriv n g₂ 0 / (n.factorial : ℂ))) →
        EqOn h' h {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := by
  obtain ⟨_, hg₁0, him₁, hcm₁⟩ := inUnitStieltjesClass_iff_isCompletelyMonotoneSeq.mp hg₁
  obtain ⟨_, hg₂0, him₂, hcm₂⟩ := inUnitStieltjesClass_iff_isCompletelyMonotoneSeq.mp hg₂
  let a₁ : ℕ → ℝ := fun n ↦ (iteratedDeriv n g₁ 0 / (n.factorial : ℂ)).re
  let a₂ : ℕ → ℝ := fun n ↦ (iteratedDeriv n g₂ 0 / (n.factorial : ℂ)).re
  have hc₁ (n : ℕ) : iteratedDeriv n g₁ 0 / (n.factorial : ℂ) = (a₁ n : ℂ) :=
    Complex.ext rfl (by rw [him₁ n, ofReal_im])
  have hc₂ (n : ℕ) : iteratedDeriv n g₂ 0 / (n.factorial : ℂ) = (a₂ n : ℂ) :=
    Complex.ext rfl (by rw [him₂ n, ofReal_im])
  have hcm : TauCeti.IsCompletelyMonotoneSeq (a₁ * a₂) := hcm₁.mul hcm₂
  have ha0 : (a₁ * a₂) 0 = 1 := by
    simp [Pi.mul_apply, a₁, a₂, hg₁0, hg₂0]
  let h : ℂ → ℂ := unitStieltjesTransform (TauCeti.hausdorffMeasure (a₁ * a₂))
  have hh_mem : InUnitStieltjesClass h :=
    inUnitStieltjesClass_unitStieltjesTransform_hausdorffMeasure hcm ha0
  have hh_coeff (n : ℕ) : iteratedDeriv n h 0 / (n.factorial : ℂ) =
      (iteratedDeriv n g₁ 0 / (n.factorial : ℂ)) *
        (iteratedDeriv n g₂ 0 / (n.factorial : ℂ)) := by
    rw [iteratedDeriv_unitStieltjesTransform_hausdorffMeasure_zero_div_factorial hcm n,
      Pi.mul_apply, ofReal_mul, ← hc₁ n, ← hc₂ n]
  refine ⟨h, hh_mem, hh_coeff, fun h' hh'diff hh'coeff ↦ ?_⟩
  refine eqOn_slitOne_of_eqOn_ball (hh'diff.analyticOnNhd isOpen_slitOne) hh_mem.analyticOnNhd
    fun z hz ↦ ?_
  have ht₁ := hasSum_taylorSeries_on_ball (hh'diff.mono ball_zero_one_subset_slitOne) hz
  have ht₂ :=
    hasSum_taylorSeries_on_ball (hh_mem.differentiableOn.mono ball_zero_one_subset_slitOne) hz
  refine ht₁.unique (ht₂.congr_fun fun n ↦ ?_)
  have heq : iteratedDeriv n h 0 = iteratedDeriv n h' 0 := by
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    exact (div_left_inj₀ hfac).mp ((hh_coeff n).trans (hh'coeff n).symm)
  simp [heq]

/-- For a finite measure `ρ` on `unitInterval`, `unitStieltjesTransform ρ` belongs to
`InUnitStieltjesClass` if and only if `ρ` is a probability measure. -/
theorem inUnitStieltjesClass_unitStieltjesTransform_iff (ρ : Measure unitInterval)
    [IsFiniteMeasure ρ] :
    InUnitStieltjesClass (unitStieltjesTransform ρ) ↔ IsProbabilityMeasure ρ := by
  refine ⟨fun ⟨ν, hprob, hEq⟩ ↦ ?_, fun hprob ↦ ⟨ρ, hprob, eqOn_refl _ _⟩⟩
  rwa [eq_of_eqOn_unitStieltjesTransform_ball (hEq.mono ball_zero_one_subset_slitOne)]

/-! ### 3. Pick / complete-Bernstein characterization and unit-disk estimates -/

private lemma im_inv_one_sub_mul_nonneg {z : ℂ} (hz : 0 < z.im) (x : unitInterval) :
    0 ≤ ((1 - z * (x : ℝ))⁻¹).im := by
  rw [inv_im, neg_div]
  have him : (1 - z * (x : ℝ)).im = -z.im * (x : ℝ) := by
    simp [sub_im, mul_im]
  rw [him, neg_mul, neg_div, neg_neg]
  exact div_nonneg (mul_nonneg hz.le x.property.1) (normSq_nonneg _)

private lemma inv_one_sub_ofReal_mul {r : ℝ} (x : unitInterval) :
    (1 - (r : ℂ) * (x : ℝ))⁻¹ = (((1 - r * (x : ℝ))⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

/-- Every function in `InUnitStieltjesClass` maps the open upper half-plane into the closed upper
half-plane. -/
theorem InUnitStieltjesClass.im_nonneg {g : ℂ → ℂ} (hg : InUnitStieltjesClass g) {z : ℂ}
    (hz : 0 < z.im) : 0 ≤ (g z).im := by
  obtain ⟨ρ, hprob, hEq⟩ := hg
  have hmem : z ∈ slitOne := Or.inl hz.ne'
  rw [hEq hmem, unitStieltjesTransform_apply]
  have hint := integrable_inv_one_sub_mul_unitInterval ρ hmem
  have him : (∫ x : unitInterval, (1 - z * (x : ℝ))⁻¹ ∂ρ).im =
      ∫ x : unitInterval, ((1 - z * (x : ℝ))⁻¹).im ∂ρ :=
    (integral_im hint).symm
  rw [him]
  exact integral_nonneg fun x ↦ im_inv_one_sub_mul_nonneg hz x

/-- Every function in `InUnitStieltjesClass` takes nonnegative real values on `(-∞, 1)`. -/
theorem InUnitStieltjesClass.im_eq_zero_and_re_nonneg_of_lt_one {g : ℂ → ℂ}
    (hg : InUnitStieltjesClass g) {r : ℝ} (hr : r < 1) :
    (g r).im = 0 ∧ 0 ≤ (g r).re := by
  obtain ⟨ρ, hprob, hEq⟩ := hg
  have hmem : (r : ℂ) ∈ slitOne := Or.inr (by simpa using hr)
  have hval : g r = (((∫ x : unitInterval, (1 - r * (x : ℝ))⁻¹ ∂ρ : ℝ)) : ℂ) := by
    rw [hEq hmem, unitStieltjesTransform_apply, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ inv_one_sub_ofReal_mul x)
  rw [hval, ofReal_im, ofReal_re]
  refine ⟨rfl, integral_nonneg fun x ↦ inv_nonneg.mpr ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · nlinarith [x.property.1]
  · nlinarith [x.property.2]

private lemma unitStieltjes_measure_of_representsCompleteBernstein {μ : Measure ℝ≥0}
    {a b : ℝ≥0} {φ : ℝ → ℝ} (hrep : TauCeti.RepresentsCompleteBernstein μ a b φ)
    (hφ1 : φ 1 = 1) :
    ∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
      ∀ r : ℝ, r < 1 →
        unitStieltjesTransform ρ r = (φ ((1 - r)⁻¹) : ℂ) := by
  obtain ⟨_, hμ_int, hφ_eq⟩ := TauCeti.representsCompleteBernstein_iff.mp hrep
  let w : ℝ≥0 → ℝ≥0 := fun s ↦ (1 + s)⁻¹
  have hw_meas : Measurable w := by fun_prop
  have hw_coe (s : ℝ≥0) : (w s : ℝ) = TauCeti.stieltjesWeight s := by
    simp [w, TauCeti.stieltjesWeight_apply]
  let ν : Measure ℝ≥0 := μ.withDensity (fun s ↦ (w s : ℝ≥0∞))
  let ψ : ℝ≥0 → unitInterval := fun s ↦
    ⟨(s : ℝ) / (1 + (s : ℝ)),
      div_nonneg s.coe_nonneg (by positivity),
      div_le_one_of_le₀ (by linarith [s.coe_nonneg]) (by positivity)⟩
  have hψ_cont : Continuous ψ :=
    Continuous.subtype_mk
      (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
        fun s ↦ (by positivity : (0 : ℝ) < 1 + (s : ℝ)).ne') _
  let ρ : Measure unitInterval :=
    (a : ℝ≥0∞) • Measure.dirac 0 + (b : ℝ≥0∞) • Measure.dirac 1 + ν.map ψ
  have hν_univ : ν Set.univ = ENNReal.ofReal (∫ s : ℝ≥0, TauCeti.stieltjesWeight s ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlint : ∫⁻ s : ℝ≥0, (w s : ℝ≥0∞) ∂μ =
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (TauCeti.stieltjesWeight s) ∂μ := by
      refine lintegral_congr fun s ↦ ?_
      rw [← hw_coe s, ENNReal.ofReal_coe_nnreal]
    rw [hlint, ofReal_integral_eq_lintegral_ofReal hμ_int
      (ae_of_all _ fun s ↦ by rw [TauCeti.stieltjesWeight_apply]; positivity)]
  have hsum1 : (a : ℝ) + (b : ℝ) + ∫ s : ℝ≥0, TauCeti.stieltjesWeight s ∂μ = 1 := by
    have h1 := hφ_eq (mem_Ici.mpr zero_le_one)
    rw [hφ1, TauCeti.stieltjesBernsteinTransform_apply, mul_one] at h1
    have hint1 : (∫ s : ℝ≥0, (1 : ℝ) / (1 + (s : ℝ)) ∂μ) =
        ∫ s : ℝ≥0, TauCeti.stieltjesWeight s ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp [TauCeti.stieltjesWeight_apply]
    linarith
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      Measure.map_apply hψ_cont.measurable MeasurableSet.univ, preimage_univ, hν_univ]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add a.coe_nonneg b.coe_nonneg,
      ← ENNReal.ofReal_add (add_nonneg a.coe_nonneg b.coe_nonneg)
        (integral_nonneg fun s ↦ by rw [TauCeti.stieltjesWeight_apply]; positivity),
      hsum1, ENNReal.ofReal_one]⟩
  refine ⟨ρ, hρ_prob, fun r hr ↦ ?_⟩
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  have ht_pos : 0 < (1 - r)⁻¹ := inv_pos.mpr h1r_pos
  have h_eval : unitStieltjesTransform ρ r =
      (((a : ℝ) + (b : ℝ) * (1 - r)⁻¹ +
        ∫ s : ℝ≥0, (1 - r)⁻¹ / ((1 - r)⁻¹ + (s : ℝ)) ∂μ : ℝ) : ℂ) := by
    have hcont_k : Continuous (fun x : unitInterval ↦ (1 - (r : ℂ) * (x : ℝ))⁻¹) :=
      Continuous.inv₀ (by fun_prop) (one_sub_mul_ne_zero (Or.inr (by simpa using hr)))
    have hint_a : Integrable (fun x : unitInterval ↦ (1 - (r : ℂ) * (x : ℝ))⁻¹)
        ((a : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hint_b : Integrable (fun x : unitInterval ↦ (1 - (r : ℂ) * (x : ℝ))⁻¹)
        ((b : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hmap_fin : IsFiniteMeasure (ν.map ψ) :=
      ⟨by rw [Measure.map_apply hψ_cont.measurable MeasurableSet.univ, preimage_univ, hν_univ]
          exact ENNReal.ofReal_lt_top⟩
    have hint_m : Integrable (fun x : unitInterval ↦ (1 - (r : ℂ) * (x : ℝ))⁻¹) (ν.map ψ) :=
      hcont_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [unitStieltjesTransform_apply,
      integral_add_measure (hint_a.add_measure hint_b) hint_m,
      integral_add_measure hint_a hint_b,
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.coe_toReal, ENNReal.coe_toReal,
      integral_map hψ_cont.aemeasurable hcont_k.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hw_meas]
    have hreal_int : (∫ s : ℝ≥0, w s • (1 - (r : ℂ) * (ψ s : ℝ))⁻¹ ∂μ) =
        (((∫ s : ℝ≥0, (1 - r)⁻¹ / ((1 - r)⁻¹ + (s : ℝ)) ∂μ : ℝ)) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [NNReal.smul_def, Complex.real_smul, inv_one_sub_ofReal_mul]
      dsimp only [w, ψ]
      push_cast
      have hs1 : (0 : ℝ) < 1 + (s : ℝ) := by positivity
      have hts : (0 : ℝ) < (1 - r)⁻¹ + (s : ℝ) := by positivity
      have h1sr : (0 : ℝ) < 1 + (s : ℝ) * (1 - r) := by positivity
      have hkey : ((1 + (s : ℝ))⁻¹ : ℝ) * (1 - r * ((s : ℝ) / (1 + (s : ℝ))))⁻¹ =
          (1 - r)⁻¹ / ((1 - r)⁻¹ + (s : ℝ)) := by
        have hlhs : ((1 + (s : ℝ))⁻¹ : ℝ) * (1 - r * ((s : ℝ) / (1 + (s : ℝ))))⁻¹ =
            (1 + (s : ℝ) * (1 - r))⁻¹ := by
          rw [← mul_inv]
          congr 1
          field_simp [hs1.ne']
          ring
        have hrhs : (1 - r)⁻¹ / ((1 - r)⁻¹ + (s : ℝ)) = (1 + (s : ℝ) * (1 - r))⁻¹ := by
          rw [div_eq_iff hts.ne']
          field_simp [h1r_pos.ne', h1sr.ne']
        rw [hlhs, hrhs]
      exact_mod_cast hkey
    rw [hreal_int]
    have h0_val : (((0 : unitInterval) : ℝ) : ℂ) = 0 := by simp
    have h1_val : (((1 : unitInterval) : ℝ) : ℂ) = 1 := by simp
    rw [h0_val, h1_val, mul_zero, sub_zero, inv_one, mul_one, Complex.real_smul, Complex.real_smul,
      mul_one]
    have hinv_cast : (1 - (r : ℂ))⁻¹ = (((1 - r)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv_cast]
    push_cast
    rfl
  rw [h_eval, hφ_eq (mem_Ici.mpr ht_pos.le), TauCeti.stieltjesBernsteinTransform_apply]

/-- **Pick / Complete Bernstein Characterization of `InUnitStieltjesClass`**: `g ∈ 𝒯` if and only
if `g` is holomorphic on `{z : ℂ | z.im ≠ 0 ∨ z.re < 1}`, `g 0 = 1`, `0 ≤ (g z).im` on the open
upper half-plane `{z : ℂ | 0 < z.im}`, and `g` takes nonnegative real values on `(-∞, 1)`. -/
theorem inUnitStieltjesClass_iff_pick {g : ℂ → ℂ} :
    InUnitStieltjesClass g ↔
      DifferentiableOn ℂ g {z : ℂ | z.im ≠ 0 ∨ z.re < 1} ∧ g 0 = 1 ∧
        (∀ z : ℂ, 0 < z.im → 0 ≤ (g z).im) ∧
        (∀ x : ℝ, x < 1 → (g x).im = 0 ∧ 0 ≤ (g x).re) := by
  constructor
  · intro hg
    exact ⟨hg.differentiableOn, hg.apply_zero, fun _ hz ↦ hg.im_nonneg hz,
      fun _ hx ↦ hg.im_eq_zero_and_re_nonneg_of_lt_one hx⟩
  · rintro ⟨hdiff, hg0, him, hreal⟩
    have hana : AnalyticOnNhd ℂ g slitOne := hdiff.analyticOnNhd isOpen_slitOne
    let F : ℂ → ℂ := fun w ↦ g (1 - w⁻¹)
    let f : ℝ → ℝ := fun t ↦ (g ((1 - t⁻¹ : ℝ) : ℂ)).re
    have hF_diff : DifferentiableOn ℂ F slitPlane := by
      intro w hw
      have hw0 : w ≠ 0 := slitPlane_ne_zero hw
      have hmap : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u⁻¹) w :=
        (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.inv hw0)
      have hg_at : DifferentiableAt ℂ g (1 - w⁻¹) :=
        (hana (1 - w⁻¹) (sub_inv_mem_slitOne_of_mem_slitPlane hw)).differentiableAt
      exact (hg_at.comp w hmap).differentiableWithinAt
    have hF_ana : AnalyticOnNhd ℂ F slitPlane := hF_diff.analyticOnNhd isOpen_slitPlane
    have hFf : ∀ t : ℝ, 0 < t → F t = f t := by
      intro t ht
      have hlt : 1 - t⁻¹ < 1 := by linarith [inv_pos.mpr ht]
      have hsub : (1 : ℂ) - (t : ℂ)⁻¹ = ((1 - t⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      dsimp only [F, f]
      rw [hsub]
      apply Complex.ext
      · rfl
      · rw [(hreal _ hlt).1, ofReal_im]
    have hF_im : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F w).im := by
      intro w hw
      have hw_pos : 0 < w.im := hw
      have hw0 : w ≠ 0 := by intro h; simp [h] at hw_pos
      have him_sub : 0 < (1 - w⁻¹).im := by
        rw [sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
        exact div_pos hw_pos (normSq_pos.mpr hw0)
      exact him _ him_sub
    have hf_pos : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t ht ↦
      (hreal (1 - t⁻¹) (by linarith [inv_pos.mpr ht])).2
    obtain ⟨φ, hφ_cbf, hφ_eq⟩ :=
      TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd hF_ana hFf hF_im hf_pos
    obtain ⟨a, b, μ, hrep⟩ := TauCeti.isCompleteBernsteinFunction_iff.mp hφ_cbf
    have hφ1 : φ 1 = 1 := by
      rw [hφ_eq (mem_Ioi.mpr one_pos)]
      simp [f, hg0]
    obtain ⟨ρ, hρ_prob, hρ_real⟩ := unitStieltjes_measure_of_representsCompleteBernstein hrep hφ1
    refine ⟨ρ, hρ_prob, eqOn_slitOne_of_ofReal_lt_one_eq hana
      (analyticOnNhd_unitStieltjesTransform ρ) fun r hr ↦ ?_⟩
    have ht_pos : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
    have hφ_t : φ ((1 - r)⁻¹) = f ((1 - r)⁻¹) := hφ_eq ht_pos
    rw [hρ_real r hr, hφ_t]
    dsimp only [f]
    rw [inv_inv, sub_sub_cancel]
    apply Complex.ext
    · rfl
    · rw [(hreal r hr).1, ofReal_im]

/-- Strict real-part bound on the open unit disk: every `g ∈ InUnitStieltjesClass` satisfies
`1 / 2 < (g z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem one_half_lt_re_of_inUnitStieltjesClass {g : ℂ → ℂ} (hg : InUnitStieltjesClass g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 < (g z).re := by
  obtain ⟨ρ, hprob, hEq⟩ := hg
  have hz_slit : z ∈ slitOne := ball_zero_one_subset_slitOne hz
  rw [hEq hz_slit, unitStieltjesTransform_apply]
  have hint := integrable_inv_one_sub_mul_unitInterval ρ hz_slit
  have hre : (∫ x : unitInterval, (1 - z * (x : ℝ))⁻¹ ∂ρ).re =
      ∫ x : unitInterval, ((1 - z * (x : ℝ))⁻¹).re ∂ρ :=
    (integral_re hint).symm
  rw [hre]
  have hcont : Continuous (fun x : unitInterval ↦ ((1 - z * (x : ℝ))⁻¹).re - 1 / 2) :=
    (continuous_re.comp (Continuous.inv₀ (by fun_prop) (one_sub_mul_ne_zero hz_slit))).sub
      continuous_const
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos₀ : 0 < ((1 - z * (x₀ : ℝ))⁻¹).re - 1 / 2 := by
    have hzx : z * (x₀ : ℝ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg x₀.property.1]
      exact (mul_le_of_le_one_right (norm_nonneg z) x₀.property.2).trans_lt hz
    linarith [one_half_lt_re_inv_one_sub hzx]
  have hle : ∫ _ : unitInterval, (1 / 2 + (((1 - z * (x₀ : ℝ))⁻¹).re - 1 / 2)) ∂ρ ≤
      ∫ x : unitInterval, ((1 - z * (x : ℝ))⁻¹).re ∂ρ := by
    refine integral_mono (integrable_const _) hint.re fun x ↦ ?_
    have hmin : ((1 - z * (x₀ : ℝ))⁻¹).re - 1 / 2 ≤ ((1 - z * (x : ℝ))⁻¹).re - 1 / 2 :=
      hx₀ (mem_univ x)
    linarith
  have hconst : ∫ _ : unitInterval, (1 / 2 + (((1 - z * (x₀ : ℝ))⁻¹).re - 1 / 2)) ∂ρ =
      1 / 2 + (((1 - z * (x₀ : ℝ))⁻¹).re - 1 / 2) := by
    simp
  linarith

/-- Every function `g ∈ InUnitStieltjesClass` satisfies `1 / 2 ≤ (g z).re` on the open unit disk
`Metric.ball (0 : ℂ) 1`. -/
theorem one_half_le_re_of_inUnitStieltjesClass {g : ℂ → ℂ} (hg : InUnitStieltjesClass g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 ≤ (g z).re :=
  (one_half_lt_re_of_inUnitStieltjesClass hg hz).le

/-! ### 4. Concrete positive and negative witnesses -/

/-- The constant function `z ↦ 1` belongs to `InUnitStieltjesClass` (represented by `δ_0`). -/
theorem inUnitStieltjesClass_const_one : InUnitStieltjesClass (fun _ : ℂ ↦ 1) := by
  refine ⟨Measure.dirac 0, inferInstance, fun z _ ↦ ?_⟩
  simp [unitStieltjesTransform_apply]

/-- The geometric Stieltjes kernel `z ↦ (1 - z)⁻¹` belongs to `InUnitStieltjesClass` (represented
by `δ_1`). -/
theorem inUnitStieltjesClass_inv_one_sub : InUnitStieltjesClass (fun z : ℂ ↦ (1 - z)⁻¹) := by
  refine ⟨Measure.dirac 1, inferInstance, fun z _ ↦ ?_⟩
  simp [unitStieltjesTransform_apply]

/-- The affine function `z ↦ 1 + z` does not belong to `InUnitStieltjesClass` (it takes negative
real values on `(-∞, -1)`). -/
theorem not_inUnitStieltjesClass_one_add : ¬ InUnitStieltjesClass (fun z : ℂ ↦ 1 + z) := by
  intro hg
  have h := (hg.im_eq_zero_and_re_nonneg_of_lt_one (r := -2) (by norm_num)).2
  norm_num at h

/-- The Cayley transform `z ↦ (1 + z) / (1 - z)` does not belong to `InUnitStieltjesClass` (its
real part approaches `0 < 1 / 2` near `-1`, and its Taylor coefficient at `n = 1` is `2 > 1`). -/
theorem not_inUnitStieltjesClass_cayley :
    ¬ InUnitStieltjesClass (fun z : ℂ ↦ (1 + z) / (1 - z)) := by
  intro hg
  have h := (hg.im_eq_zero_and_re_nonneg_of_lt_one (r := -2) (by norm_num)).2
  have heval : ((1 + (-2 : ℝ) : ℂ) / (1 - (-2 : ℝ) : ℂ)).re = -1 / 3 := by
    norm_num
  linarith

/-- Non-vacuity witness: there exists a nonconstant function in `InUnitStieltjesClass`. -/
theorem exists_inUnitStieltjesClass_nonconst :
    ∃ g : ℂ → ℂ, InUnitStieltjesClass g ∧ g (1 / 2 : ℂ) ≠ g 0 := by
  refine ⟨fun z ↦ (1 - z)⁻¹, inUnitStieltjesClass_inv_one_sub, ?_⟩
  norm_num

/-- Non-tautology witness: there exists an entire function `g` with `g 0 = 1` that does not belong
to `InUnitStieltjesClass`. -/
theorem exists_differentiable_apply_zero_eq_one_not_inUnitStieltjesClass :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧ ¬ InUnitStieltjesClass g :=
  ⟨fun z ↦ 1 + z, differentiable_const (1 : ℂ) |>.add differentiable_id, by simp,
    not_inUnitStieltjesClass_one_add⟩

end Complex

end
