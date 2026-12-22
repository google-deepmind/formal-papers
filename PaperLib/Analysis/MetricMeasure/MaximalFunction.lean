module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Lp
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Integral.Prod.Support
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Integral.Prod.WeightedSeries

/-!
# Hardy–Littlewood Maximal Theory on Doubling Metric Measure Spaces

This module extends `TauCeti.maximalFunction` and `TauCeti.uncenteredMaximalFunction` to general
pseudometric spaces and globally doubling metric measure spaces
(`MeasureTheory.IsDoublingMeasureWith` and `MeasureTheory.IsDoublingMeasure`). We establish the
rational-radius reduction of the centered maximal operator, measurability under $s$-finite measures
on second-countable opens-measurable spaces and without $s$-finiteness under globally doubling
measures on separable opens-measurable spaces, positive homogeneity and $L^\infty$ endpoint bounds
for the uncentered maximal operator, pointwise $C^3$-comparability between centered and uncentered
maximal operators, the weak-type $(1, 1)$ Hardy–Littlewood maximal inequalities via bounded-radius
Vitali $4r$-covering and monotone exhaustion, and the Marcinkiewicz strong-type $(p, p)$ integral,
`eLpNorm`, and `MemLp` bounds for $1 < p \le \infty$.

## Main declarations

* `TauCeti.maximalFunction_eq_iSup_rat`, `TauCeti.measurable_maximalFunction_of_sFinite`,
  `TauCeti.aemeasurable_maximalFunction_of_sFinite`: rational-radius supremum formula on arbitrary
  pseudometric measure spaces and measurability of `TauCeti.maximalFunction` for $s$-finite
  measures on second-countable opens-measurable spaces.
* `TauCeti.uncenteredMaximalFunction_const_smul`, `TauCeti.uncenteredMaximalFunction_zero`:
  positive homogeneity and zero vanishing for `TauCeti.uncenteredMaximalFunction`.
* `MeasureTheory.IsDoublingMeasureWith.uncenteredMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.measurable_maximalFunction`,
  `MeasureTheory.IsDoublingMeasureWith.aemeasurable_maximalFunction`: pointwise comparability
  `M_μ^u f(x) ≤ C ^ 3 * M_μ f(x)` without local finiteness and $s$-finiteness-free measurability of
  `TauCeti.maximalFunction` on separable opens-measurable doubling spaces.
* `MeasureTheory.IsDoublingMeasureWith.mul_measure_lt_maximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.measure_lt_maximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.mul_measure_lt_uncenteredMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.measure_lt_uncenteredMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.ae_uncenteredMaximalFunction_lt_top`,
  `MeasureTheory.IsDoublingMeasureWith.ae_maximalFunction_lt_top`,
  `MeasureTheory.ae_uncenteredMaximalFunction_lt_top_of_isDoublingMeasure`,
  `MeasureTheory.ae_maximalFunction_lt_top_of_isDoublingMeasure`: weak-type $(1, 1)$ maximal
  inequalities and almost-everywhere finiteness on separable opens-measurable doubling spaces.
* `TauCeti.eLpNorm_uncenteredMaximalFunction_top_le`,
  `TauCeti.eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction`,
  `TauCeti.eLpNorm_maximalFunction_top_le_of_sFinite`,
  `MeasureTheory.IsDoublingMeasureWith.eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction`
  and `MeasureTheory.IsDoublingMeasureWith.eLpNorm_maximalFunction_top_le`: `eLpNorm` monotonicity
  and $L^\infty$ seminorm endpoints on opens-measurable $s$-finite and doubling spaces.
* `MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_uncenteredMaximalFunction_ennreal_le`,
  `MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_uncenteredMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_maximalFunction_le_of_opensMeasurable`,
  `MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_maximalFunction_ennreal_le`,
  `MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_maximalFunction_le`: strong-type $(p, p)$
  lower Lebesgue integral inequalities for $1 < p < \infty$ on separable opens-measurable doubling
  spaces.
* `MeasureTheory.IsDoublingMeasureWith.eLpNorm_uncenteredMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.eLpNorm_uncenteredMaximalFunction_le_of_one_lt`,
  `MeasureTheory.IsDoublingMeasureWith.eLpNorm_maximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.eLpNorm_maximalFunction_le_of_one_lt`,
  `MeasureTheory.MemLp.uncenteredMaximalFunction`,
  `MeasureTheory.MemLp.maximalFunction`: strong-type $(p, p)$ `eLpNorm` bounds and `MemLp`
  preservation for $1 < p \le \infty$ on separable opens-measurable doubling spaces.

## References

* Cong Hoang, Kabe Moen, Carlos Pérez, *A new look at subrepresentation formulas*,
  arXiv:2406.13772 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### 1. Rational-Radius Reduction, Measurability, and Uncentered Homogeneity -/

section RationalReduction

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- Rational-radius reduction of the centered Hardy–Littlewood maximal operator: on any pseudometric
measure space `(X, μ)`, the supremum over all `r > 0` equals the supremum over positive rationals
`q : ℚ` (`0 < q`). -/
theorem maximalFunction_eq_iSup_rat (μ : Measure X) (f : X → F) (x : X) :
    maximalFunction μ f x = ⨆ (q : ℚ) (_ : 0 < q), ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ := by
  let S : ℝ≥0∞ := ⨆ (q : ℚ) (_ : 0 < q), ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_)
    (iSup₂_le fun q hq ↦ setLAverage_le_maximalFunction μ f x (Rat.cast_pos.mpr hq))
  obtain ⟨r, hr, hSr⟩ := lt_maximalFunction_iff.mp hlt
  rw [setLAverage_eq] at hSr
  have hμr_top : μ (ball x r) ≠ ∞ := by
    intro htop
    simp [htop] at hSr
  have hmul : S * μ (ball x r) < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := ENNReal.mul_lt_of_lt_div hSr
  let I := {q : ℚ // 0 < q ∧ (q : ℝ) < r}
  have hball : ball x r = ⋃ q : I, ball x (q.val : ℝ) := by
    ext y
    simp only [mem_ball, mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨q, hq⟩ ↦ hq.trans q.property.2⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hr hy)
    exact ⟨⟨q, Rat.cast_pos.mp ((le_max_left 0 _).trans_lt hq_lo), hq_hi⟩,
      (le_max_right 0 _).trans_lt hq_lo⟩
  have hdir : Directed (· ⊆ ·) (fun q : I ↦ ball x (q.val : ℝ)) := fun q₁ q₂ ↦
    ⟨⟨max q₁.val q₂.val, lt_max_of_lt_left q₁.property.1, by
        rw [Rat.cast_max]
        exact max_lt q₁.property.2 q₂.property.2⟩,
      ball_subset_ball (by exact_mod_cast le_max_left q₁.val q₂.val),
      ball_subset_ball (by exact_mod_cast le_max_right q₁.val q₂.val)⟩
  have hmul' : S * μ (ball x r) < ⨆ q : I, ∫⁻ y in ball x (q.val : ℝ), ‖f y‖ₑ ∂μ :=
    hmul.trans_eq (by rw [hball, setLIntegral_iUnion_of_directed _ hdir])
  obtain ⟨q, hq_int⟩ := lt_iSup_iff.mp hmul'
  have hsub_q : ball x (q.val : ℝ) ⊆ ball x r := ball_subset_ball q.property.2.le
  have hμq_top : μ (ball x (q.val : ℝ)) ≠ ∞ := ne_top_of_le_ne_top hμr_top (measure_mono hsub_q)
  have hmul_q : S * μ (ball x (q.val : ℝ)) < ∫⁻ y in ball x (q.val : ℝ), ‖f y‖ₑ ∂μ :=
    (mul_le_mul_right (measure_mono hsub_q) S).trans_lt hq_int
  have hμq_zero : μ (ball x (q.val : ℝ)) ≠ 0 := by
    intro hzero
    rw [setLIntegral_measure_zero _ _ hzero] at hmul_q
    exact not_lt_zero hmul_q
  have hlt_avg : S < ⨍⁻ y in ball x (q.val : ℝ), ‖f y‖ₑ ∂μ := by
    rw [setLAverage_eq]
    exact (ENNReal.lt_div_iff_mul_lt (.inl hμq_zero) (.inl hμq_top)).mpr hmul_q
  exact hlt_avg.not_ge (le_iSup₂ (f := fun (r : ℚ) (_ : 0 < r) ↦
    ⨍⁻ y in ball x (r : ℝ), ‖f y‖ₑ ∂μ) q.val q.property.1)

end RationalReduction

section OpensMeasurable

variable {X F : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [ENorm F] {μ : Measure X}

/-- Measurability of `TauCeti.maximalFunction` on a second-countable opens-measurable pseudometric
space equipped with an $s$-finite measure `μ`, whenever `y ↦ ‖f y‖ₑ` is `μ`-almost everywhere
measurable. -/
@[fun_prop]
theorem measurable_maximalFunction_of_sFinite [SFinite μ] {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (maximalFunction μ f) := by
  have hrat : maximalFunction μ f =
      fun x ↦ ⨆ (q : ℚ) (_ : 0 < q), ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ :=
    funext fun x ↦ maximalFunction_eq_iSup_rat μ f x
  rw [hrat]
  refine Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ ?_
  have havg : (fun x ↦ ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ) =
      fun x ↦ (∫⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ) /
        (∫⁻ _ in ball x (q : ℝ), (1 : ℝ≥0∞) ∂μ) := by
    ext x
    simp [setLAverage_eq]
  rw [havg]
  have hball : MeasurableSet {p : X × X | dist p.2 p.1 < (q : ℝ)} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact (measurable_setLIntegral_of_measurableSet hball hf).div
    (measurable_setLIntegral_of_measurableSet hball aemeasurable_const)

/-- Almost-everywhere measurability of `TauCeti.maximalFunction` on a second-countable
opens-measurable pseudometric space with an $s$-finite measure `μ`. -/
@[fun_prop]
theorem aemeasurable_maximalFunction_of_sFinite [SFinite μ] {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    AEMeasurable (maximalFunction μ f) μ :=
  (measurable_maximalFunction_of_sFinite hf).aemeasurable

end OpensMeasurable

section UncenteredHomogeneity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Positive homogeneity of `uncenteredMaximalFunction` under scalar multiplication. -/
@[simp]
theorem uncenteredMaximalFunction_const_smul {F : Type*} [ENorm F] {𝕜 : Type*} [NNNorm 𝕜]
    [SMul 𝕜 F] [ENormSMulClass 𝕜 F] (μ : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    uncenteredMaximalFunction μ (c • f) x = ‖c‖ₑ * uncenteredMaximalFunction μ f x := by
  rw [uncenteredMaximalFunction_def, uncenteredMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ by
    rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

/-- The uncentered maximal function of the zero map vanishes everywhere. -/
@[simp]
theorem uncenteredMaximalFunction_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (μ : Measure X) (x : X) :
    uncenteredMaximalFunction μ (0 : X → G) x = 0 :=
  le_antisymm (uncenteredMaximalFunction_le fun _ _ _ ↦ by simp) zero_le

end UncenteredHomogeneity

section EndpointTop

/-- Strong $L^\infty$ `eLpNorm` endpoint for `uncenteredMaximalFunction` on an opens-measurable
pseudometric space. -/
theorem eLpNorm_uncenteredMaximalFunction_top_le {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace F] [ENorm F] (μ : Measure X)
    (f : X → F) :
    eLpNorm (uncenteredMaximalFunction μ f) ⊤ μ ≤ eLpNorm f ⊤ μ := by
  by_cases hfm : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable,
      eLpNorm_exponent_top hfm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    rw [eNorm_eq_self]
    exact uncenteredMaximalFunction_le_eLpNormEssSup μ f x
  · rw [eLpNorm_of_not_aestronglyMeasurable hfm]
    exact le_top

/-- On a second-countable opens-measurable pseudometric space with an $s$-finite measure `μ`, the
`eLpNorm` of `maximalFunction μ f` is bounded above by that of `uncenteredMaximalFunction μ f` for
every exponent `p : ℝ≥0∞`. -/
theorem eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction {X F : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [ENorm F] {μ : Measure X} [SFinite μ] {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    (p : ℝ≥0∞) :
    eLpNorm (maximalFunction μ f) p μ ≤ eLpNorm (uncenteredMaximalFunction μ f) p μ :=
  eLpNorm_mono_eNorm (measurable_maximalFunction_of_sFinite hf).aestronglyMeasurable fun x ↦ by
    simpa only [eNorm_eq_self] using maximalFunction_le_uncenteredMaximalFunction μ f x

/-- Strong $L^\infty$ `eLpNorm` endpoint for `maximalFunction` on a second-countable
opens-measurable pseudometric space with an $s$-finite measure `μ`. -/
theorem eLpNorm_maximalFunction_top_le_of_sFinite {X F : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace F]
    [ENorm F] {μ : Measure X} [SFinite μ] {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    eLpNorm (maximalFunction μ f) ⊤ μ ≤ eLpNorm f ⊤ μ :=
  (eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction hf ⊤).trans
    (eLpNorm_uncenteredMaximalFunction_top_le μ f)

end EndpointTop

end TauCeti

namespace MeasureTheory

/-! ### 2. Centered–Uncentered Comparability and Doubling Measurability
(`prop:mm-maximal-comparability`) -/

section Comparability

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] {C : ℝ≥0}
  {μ : Measure X}

/-- Pointwise centered–uncentered comparability: if `IsDoublingMeasureWith C μ`, then
`uncenteredMaximalFunction μ f x ≤ C ^ 3 * maximalFunction μ f x` for every `x : X`, without
assuming local finiteness or positivity of ball measures. -/
theorem IsDoublingMeasureWith.uncenteredMaximalFunction_le (h : IsDoublingMeasureWith C μ)
    (f : X → F) (x : X) :
    TauCeti.uncenteredMaximalFunction μ f x ≤
      (C : ℝ≥0∞) ^ 3 * TauCeti.maximalFunction μ f x := by
  refine TauCeti.uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  rcases eq_or_ne (μ (ball y r)) 0 with h0 | h0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ h0]
  rcases eq_or_ne (μ (ball y r)) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have hsub₁ : ball y r ⊆ ball x (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hx hz ⊢
    linarith [dist_triangle z y x, dist_comm x y]
  have hsub₂ : ball x (2 * r) ⊆ closedBall y (4 * r) := fun w hw ↦ by
    rw [mem_ball] at hx hw
    rw [mem_closedBall]
    linarith [dist_triangle w x y]
  have hvol : μ (ball x (2 * r)) ≤ (C : ℝ≥0∞) ^ 3 * μ (ball y r) :=
    (measure_mono hsub₂).trans (h.measure_closedBall_four_mul_le_ball y hr)
  have h2r_top : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) htop) hvol
  calc ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ
    _ ≤ μ (ball x (2 * r)) / μ (ball y r) * ⨍⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ :=
      TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub₁ h2r_top
    _ ≤ (C : ℝ≥0∞) ^ 3 * TauCeti.maximalFunction μ f x := by
      gcongr
      · exact ENNReal.div_le_of_le_mul hvol
      · exact TauCeti.setLAverage_le_maximalFunction μ f x (by positivity)

end Comparability

section DoublingMeasurable

variable {X F : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F] {C : ℝ≥0} {μ : Measure X}

/-- Measurability of `TauCeti.maximalFunction` on a separable opens-measurable pseudometric space
with `IsDoublingMeasureWith C μ`, whenever `y ↦ ‖f y‖ₑ` is `μ`-almost everywhere measurable
(without assuming `[SFinite μ]` or `[BorelSpace X]`). -/
theorem IsDoublingMeasureWith.measurable_maximalFunction (h : IsDoublingMeasureWith C μ)
    {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (TauCeti.maximalFunction μ f) := by
  by_cases hfin : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ ∞
  · obtain ⟨x₀, r₀, hr₀, hball_fin⟩ := hfin
    set ρ : ℝ := r₀ / 2
    have hρ : 0 < ρ := half_pos hr₀
    have hcb_fin : μ (closedBall x₀ ρ) ≠ ∞ :=
      ne_top_of_le_ne_top hball_fin (measure_mono (closedBall_subset_ball (half_lt_self hr₀)))
    have : SigmaFinite μ := ⟨⟨⟨fun k : ℕ ↦ closedBall x₀ ((2 : ℝ) ^ k * ρ), fun _ ↦ mem_univ _,
      fun k ↦ (h.measure_closedBall_two_pow_mul_le k x₀ hρ).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hcb_fin.lt_top),
      iUnion_eq_univ_iff.mpr fun x ↦ by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x x₀ / ρ) one_lt_two
        exact ⟨k, mem_closedBall.mpr ((div_lt_iff₀ hρ).mp hk).le⟩⟩⟩⟩
    exact TauCeti.measurable_maximalFunction_of_sFinite hf
  · push Not at hfin
    have hzero : TauCeti.maximalFunction μ f = 0 := by
      ext x
      refine le_antisymm (TauCeti.maximalFunction_le fun r hr ↦ ?_) zero_le
      simp [setLAverage_eq, hfin x r hr]
    rw [hzero]
    exact measurable_const

/-- Almost-everywhere measurability of `TauCeti.maximalFunction` on a separable opens-measurable
pseudometric space with `IsDoublingMeasureWith C μ`. -/
theorem IsDoublingMeasureWith.aemeasurable_maximalFunction (h : IsDoublingMeasureWith C μ)
    {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    AEMeasurable (TauCeti.maximalFunction μ f) μ :=
  (h.measurable_maximalFunction hf).aemeasurable

end DoublingMeasurable

/-! ### 3. Weak-Type `(1, 1)` Maximal Inequalities (`thm:mm-maximal-weak-l1`) -/

section WeakType

variable {X F : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F] {C : ℝ≥0} {μ : Measure X}

/-- Weak-type `(1, 1)` Hardy–Littlewood maximal inequality for the centered operator on a separable
opens-measurable space with `IsDoublingMeasureWith C μ`:
`t * μ {x | t < maximalFunction μ f x} ≤ C ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem IsDoublingMeasureWith.mul_measure_lt_maximalFunction_le (h : IsDoublingMeasureWith C μ)
    (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < TauCeti.maximalFunction μ f x} ≤ (C : ℝ≥0∞) ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  let S : ℕ → Set X := fun N ↦ {x | ∃ r ∈ Ioc 0 (N : ℝ), t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ}
  have hS : {x | t < TauCeti.maximalFunction μ f x} = ⋃ N : ℕ, S N := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, r, hr, hlt⟩ ↦ TauCeti.lt_maximalFunction_iff.mpr ⟨r, hr.1, hlt⟩⟩
    obtain ⟨r, hr, hlt⟩ := TauCeti.lt_maximalFunction_iff.mp hx
    obtain ⟨N, hN⟩ := exists_nat_ge r
    exact ⟨N, r, ⟨hr, hN⟩, hlt⟩
  have hmono : Monotone S := fun _ _ hle _ ⟨r, hr, hlt⟩ ↦
    ⟨r, ⟨hr.1, hr.2.trans (by exact_mod_cast hle)⟩, hlt⟩
  have hC3_top : (C : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup, ← lintegral_const_mul' _ _ hC3_top]
  refine iSup_le fun N ↦ TauCeti.mul_measure_le_lintegral_of_forall_exists_ball
    fun x ⟨r, hr, hlt⟩ ↦ ⟨r, hr, ?_⟩
  rw [setLAverage_eq] at hlt
  calc t * μ (closedBall x (4 * r))
    _ ≤ t * ((C : ℝ≥0∞) ^ 3 * μ (ball x r)) :=
      mul_le_mul_right (h.measure_closedBall_four_mul_le_ball x hr.1) t
    _ = (C : ℝ≥0∞) ^ 3 * (t * μ (ball x r)) := by ring
    _ ≤ (C : ℝ≥0∞) ^ 3 * ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ :=
      mul_le_mul_right (ENNReal.mul_lt_of_lt_div hlt).le _
    _ = ∫⁻ y in ball x r, (C : ℝ≥0∞) ^ 3 * ‖f y‖ₑ ∂μ :=
      (lintegral_const_mul' _ _ hC3_top).symm

/-- Weak-type `(1, 1)` Hardy–Littlewood maximal inequality in quotient form for the centered
operator (`t ≠ 0`). -/
theorem IsDoublingMeasureWith.measure_lt_maximalFunction_le (h : IsDoublingMeasureWith C μ)
    (f : X → F) {t : ℝ≥0∞} (ht : t ≠ 0) :
    μ {x | t < TauCeti.maximalFunction μ f x} ≤ (C : ℝ≥0∞) ^ 3 * (∫⁻ y, ‖f y‖ₑ ∂μ) / t := by
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  refine (ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top)).mpr ?_
  rw [mul_comm]
  exact h.mul_measure_lt_maximalFunction_le f t

/-- Weak-type `(1, 1)` Hardy–Littlewood maximal inequality for the uncentered operator on a
separable opens-measurable space with `IsDoublingMeasureWith C μ`:
`t * μ {x | t < uncenteredMaximalFunction μ f x} ≤ C ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem IsDoublingMeasureWith.mul_measure_lt_uncenteredMaximalFunction_le
    (h : IsDoublingMeasureWith C μ) (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < TauCeti.uncenteredMaximalFunction μ f x} ≤
      (C : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  rcases eq_or_ne C 0 with rfl | hC0
  · have hempty : {x | t < TauCeti.uncenteredMaximalFunction μ f x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ((h.uncenteredMaximalFunction_le f x).trans_eq (by simp)).trans zero_le
    simp [hempty]
  · let c3 : ℝ≥0∞ := (C : ℝ≥0∞) ^ 3
    have hc3_0 : c3 ≠ 0 := pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hC0)
    have hc3_top : c3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hsub : {x | t < TauCeti.uncenteredMaximalFunction μ f x} ⊆
        {x | c3⁻¹ * t < TauCeti.maximalFunction μ f x} := fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      have hlt : t < c3 * TauCeti.maximalFunction μ f x :=
        hx.trans_le (h.uncenteredMaximalFunction_le f x)
      by_contra! hge
      refine hlt.not_ge ?_
      calc c3 * TauCeti.maximalFunction μ f x
        _ ≤ c3 * (c3⁻¹ * t) := mul_le_mul_right hge c3
        _ = t := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc3_0 hc3_top, one_mul]
    calc t * μ {x | t < TauCeti.uncenteredMaximalFunction μ f x}
      _ = c3 * ((c3⁻¹ * t) * μ {x | t < TauCeti.uncenteredMaximalFunction μ f x}) := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hc3_0 hc3_top, one_mul]
      _ ≤ c3 * ((c3⁻¹ * t) * μ {x | c3⁻¹ * t < TauCeti.maximalFunction μ f x}) :=
        mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
      _ ≤ c3 * (c3 * ∫⁻ y, ‖f y‖ₑ ∂μ) :=
        mul_le_mul_right (h.mul_measure_lt_maximalFunction_le f (c3⁻¹ * t)) _
      _ = (C : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ := by dsimp [c3]; ring

/-- Weak-type `(1, 1)` Hardy–Littlewood maximal inequality in quotient form for the uncentered
operator (`t ≠ 0`). -/
theorem IsDoublingMeasureWith.measure_lt_uncenteredMaximalFunction_le
    (h : IsDoublingMeasureWith C μ) (f : X → F) {t : ℝ≥0∞} (ht : t ≠ 0) :
    μ {x | t < TauCeti.uncenteredMaximalFunction μ f x} ≤
      (C : ℝ≥0∞) ^ 6 * (∫⁻ y, ‖f y‖ₑ ∂μ) / t := by
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  refine (ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top)).mpr ?_
  rw [mul_comm]
  exact h.mul_measure_lt_uncenteredMaximalFunction_le f t

/-- Almost-everywhere finiteness of `uncenteredMaximalFunction` when `∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞` under
`IsDoublingMeasureWith C μ`. -/
theorem IsDoublingMeasureWith.ae_uncenteredMaximalFunction_lt_top (h : IsDoublingMeasureWith C μ)
    {f : X → F} (hf : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ f x < ∞ := by
  have hB : (C : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf
  have hsub : ∀ t : ℝ≥0∞, t ≠ ∞ →
      t * μ {x | TauCeti.uncenteredMaximalFunction μ f x = ∞} ≤
        (C : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ := fun t ht ↦
    (mul_le_mul_right (measure_mono fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      exact hx ▸ lt_top_iff_ne_top.mpr ht) t).trans
      (h.mul_measure_lt_uncenteredMaximalFunction_le f t)
  have hm : μ {x | TauCeti.uncenteredMaximalFunction μ f x = ∞} = 0 := by
    by_contra hm'
    rcases eq_or_ne (μ {x | TauCeti.uncenteredMaximalFunction μ f x = ∞}) ∞ with hm_top | hm_top
    · exact hB (top_le_iff.mp (by simpa [hm_top] using hsub 1 ENNReal.one_ne_top))
    · have hle := hsub (((C : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ + 1) /
        μ {x | TauCeti.uncenteredMaximalFunction μ f x = ∞})
        (ENNReal.div_ne_top (by simp [hB]) hm')
      rw [ENNReal.div_mul_cancel hm' hm_top] at hle
      exact (not_le.mpr (ENNReal.lt_add_right hB one_ne_zero)) hle
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using hm

/-- Almost-everywhere finiteness of `maximalFunction` when `∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞` under
`IsDoublingMeasureWith C μ`. -/
theorem IsDoublingMeasureWith.ae_maximalFunction_lt_top (h : IsDoublingMeasureWith C μ)
    {f : X → F} (hf : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, TauCeti.maximalFunction μ f x < ∞ :=
  (h.ae_uncenteredMaximalFunction_lt_top hf).mono fun x hx ↦
    (TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x).trans_lt hx

/-- Almost-everywhere finiteness of `uncenteredMaximalFunction` for any `[IsDoublingMeasure μ]`
when `∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞`. -/
theorem ae_uncenteredMaximalFunction_lt_top_of_isDoublingMeasure [IsDoublingMeasure μ]
    {f : X → F} (hf : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ f x < ∞ :=
  (isDoublingMeasureWith_doublingMeasureConstant μ).ae_uncenteredMaximalFunction_lt_top hf

/-- Almost-everywhere finiteness of `maximalFunction` for any `[IsDoublingMeasure μ]` when
`∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞`. -/
theorem ae_maximalFunction_lt_top_of_isDoublingMeasure [IsDoublingMeasure μ]
    {f : X → F} (hf : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, TauCeti.maximalFunction μ f x < ∞ :=
  (isDoublingMeasureWith_doublingMeasureConstant μ).ae_maximalFunction_lt_top hf

end WeakType

/-! ### 4. Strong-Type `(p, p)` Maximal Theorem (`thm:mm-maximal-strong-lp`) -/

section StrongHelpers

/-- Simplification of the Marcinkiewicz splitting constant at height `t / 2` into
`ENNReal.ofReal (p * 2 ^ p / (p - 1)) * A`. -/
private lemma ofReal_marcinkiewicz_const_eq (p : ℝ) (A : ℝ≥0∞) :
    ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) * (ENNReal.ofReal (2 : ℝ)⁻¹⁻¹ * A) =
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * A := by
  have h2p : (2 : ℝ) * 2 ^ (p - 1) = 2 ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have hmul : 2 * p * 2 ^ (p - 1) / (p - 1) = p * 2 ^ p / (p - 1) := by
    rw [show 2 * p * 2 ^ (p - 1) = p * ((2 : ℝ) * 2 ^ (p - 1)) by ring, h2p]
  rw [inv_inv, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul, hmul]

/-- Reusable extraction of finite-exponent `eLpNorm` bounds from `lintegral` `rpow` bounds. -/
private lemma eLpNorm_le_of_lintegral_rpow_le {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ENorm F] {μ : Measure X} {T : X → ℝ≥0∞} {f : X → F} {A : ℝ≥0∞}
    {p : ℝ≥0∞} (hT : AEStronglyMeasurable T μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hint : ∫⁻ x, T x ^ p.toReal ∂μ ≤
      ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) * A *
        ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) :
    eLpNorm T p μ ≤
      (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) * A) ^ (1 / p.toReal) *
        eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hfle : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ eLpNorm f p μ := by
    by_cases hfm : AEStronglyMeasurable f μ
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hfm).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hT]
  calc (∫⁻ x, ‖T x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
    _ ≤ (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) * A *
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      simpa only [eNorm_eq_self] using hint
    _ = (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) * A) ^ (1 / p.toReal) *
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) * A) ^ (1 / p.toReal) *
          eLpNorm f p μ := by gcongr

end StrongHelpers

section StrongUncentered

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {C : ℝ≥0} {μ : Measure X}

/-- Strong-type `(p, p)` lower Lebesgue integral inequality (`1 < p < ∞`) for
`uncenteredMaximalFunction` applied to an `ℝ≥0∞`-valued almost everywhere measurable map `g`. -/
theorem IsDoublingMeasureWith.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
    (h : IsDoublingMeasureWith C μ) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (C : ℝ≥0∞) ^ 6 * ∫⁻ x, g x ^ p ∂μ := by
  have hT := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun u : X → ℝ≥0∞ ↦ TauCeti.uncenteredMaximalFunction μ u)
    (A := (C : ℝ≥0∞) ^ 6) (b := 1) (c := 2⁻¹) (d := 2⁻¹) hg
    (TauCeti.measurable_uncenteredMaximalFunction μ g).aemeasurable hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u₁ u₂ hu₁ _ ↦ .of_forall fun y ↦
      TauCeti.uncenteredMaximalFunction_add_le (by simpa only [eNorm_eq_self] using hu₁) y)
    (fun u _ s ↦ by
      simpa only [eNorm_eq_self] using h.mul_measure_lt_uncenteredMaximalFunction_le u s)
    (fun u _ ↦ .of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ u y)
  have hgpow : (fun x ↦ ‖g x‖ₑ ^ p) = fun x ↦ g x ^ p := by
    ext x
    simp
  rwa [ofReal_marcinkiewicz_const_eq, hgpow] at hT

/-- Strong-type `(p, p)` lower Lebesgue integral inequality (`1 < p < ∞`) for
`uncenteredMaximalFunction` on a separable opens-measurable doubling metric measure space. -/
theorem IsDoublingMeasureWith.lintegral_rpow_uncenteredMaximalFunction_le
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [ESeminormedAddMonoid G] (h : IsDoublingMeasureWith C μ) {f : X → G} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (C : ℝ≥0∞) ^ 6 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← TauCeti.uncenteredMaximalFunction_enorm μ f]
  exact h.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hf.eNorm hp

/-- Strong-type `(p, p)` lower Lebesgue integral inequality (`1 < p < ∞`) for `maximalFunction`
on a separable opens-measurable doubling metric measure space with constant `C ^ 6`, deduced via
pointwise domination by `uncenteredMaximalFunction`. -/
theorem IsDoublingMeasureWith.lintegral_rpow_maximalFunction_le_of_opensMeasurable
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [ESeminormedAddMonoid G] (h : IsDoublingMeasureWith C μ) {f : X → G} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (C : ℝ≥0∞) ^ 6 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x) (zero_lt_one.trans hp).le).trans
    (h.lintegral_rpow_uncenteredMaximalFunction_le hf hp)

/-- Strong-type `(p, p)` `eLpNorm` inequality (`1 < p < ∞`) for `uncenteredMaximalFunction` on a
separable opens-measurable doubling metric measure space. -/
theorem IsDoublingMeasureWith.eLpNorm_uncenteredMaximalFunction_le
    {G : Type*} [TopologicalSpace G] [ContinuousENorm G] (h : IsDoublingMeasureWith C μ)
    (f : X → G) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (TauCeti.uncenteredMaximalFunction μ f) p μ ≤
      (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) *
        (C : ℝ≥0∞) ^ 6) ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  rcases eq_or_ne C 0 with rfl | hC0
  · have hzero : TauCeti.uncenteredMaximalFunction μ f = 0 := by
      ext x
      exact le_antisymm ((h.uncenteredMaximalFunction_le f x).trans_eq (by simp)) zero_le
    simp [hzero]
  · by_cases hfm : AEStronglyMeasurable f μ
    · refine eLpNorm_le_of_lintegral_rpow_le
        (TauCeti.measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable hp hp_top ?_
      rw [← TauCeti.uncenteredMaximalFunction_enorm μ f]
      exact h.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hfm.eNorm hpr
    · have hK_pos : 0 < ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) *
          (C : ℝ≥0∞) ^ 6 := by
        have hpos_real : 0 < p.toReal * 2 ^ p.toReal / (p.toReal - 1) :=
          div_pos (mul_pos (zero_lt_one.trans hpr) (Real.rpow_pos_of_pos zero_lt_two _))
            (sub_pos.mpr hpr)
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpos_real).ne'
          (pow_ne_zero 6 (ENNReal.coe_ne_zero.mpr hC0))
      have hK_rpow_ne : (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) *
          (C : ℝ≥0∞) ^ 6) ^ (1 / p.toReal) ≠ 0 :=
        (ENNReal.rpow_pos hK_pos (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.pow_ne_top ENNReal.coe_ne_top))).ne'
      rw [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top hK_rpow_ne]
      exact le_top

/-- Unified strong-type `(p, p)` `eLpNorm` inequality (`1 < p ≤ ∞`) for `uncenteredMaximalFunction`
with explicit constant `1` at `p = ⊤`. -/
theorem IsDoublingMeasureWith.eLpNorm_uncenteredMaximalFunction_le_of_one_lt
    {G : Type*} [TopologicalSpace G] [ContinuousENorm G] (h : IsDoublingMeasureWith C μ)
    (f : X → G) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (TauCeti.uncenteredMaximalFunction μ f) p μ ≤
      (if p = ⊤ then 1 else
        (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) *
          (C : ℝ≥0∞) ^ 6) ^ (1 / p.toReal)) * eLpNorm f p μ := by
  split_ifs with hp_top
  · subst hp_top
    simpa only [one_mul] using TauCeti.eLpNorm_uncenteredMaximalFunction_top_le μ f
  · exact h.eLpNorm_uncenteredMaximalFunction_le f hp hp_top

/-- `MemLp` preservation for `uncenteredMaximalFunction` on a separable opens-measurable doubling
metric measure space for every `1 < p ≤ ∞`. -/
theorem MemLp.uncenteredMaximalFunction {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    [IsDoublingMeasure μ] {f : X → G} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 < p) :
    MemLp (TauCeti.uncenteredMaximalFunction μ f) p μ := by
  let hC := isDoublingMeasureWith_doublingMeasureConstant μ
  refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).mpr
    ((hC.eLpNorm_uncenteredMaximalFunction_le_of_one_lt f hp).trans_lt ?_)
  refine ENNReal.mul_lt_top ?_ hf.eLpNorm_lt_top
  split_ifs with hp_top
  · exact ENNReal.one_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))

end StrongUncentered

section StrongCentered

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {C : ℝ≥0} {μ : Measure X}

/-- On a separable opens-measurable pseudometric space with `IsDoublingMeasureWith C μ`, the
`eLpNorm` of `maximalFunction μ f` is bounded above by that of `uncenteredMaximalFunction μ f` for
every exponent `p : ℝ≥0∞` whenever `y ↦ ‖f y‖ₑ` is `μ`-almost everywhere measurable. -/
theorem IsDoublingMeasureWith.eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction
    {F : Type*} [ENorm F] (h : IsDoublingMeasureWith C μ) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (p : ℝ≥0∞) :
    eLpNorm (TauCeti.maximalFunction μ f) p μ ≤
      eLpNorm (TauCeti.uncenteredMaximalFunction μ f) p μ :=
  eLpNorm_mono_eNorm (h.measurable_maximalFunction hf).aestronglyMeasurable fun x ↦ by
    simpa only [eNorm_eq_self] using TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x

/-- Strong $L^\infty$ `eLpNorm` endpoint for `maximalFunction` on a separable opens-measurable
pseudometric space with `IsDoublingMeasureWith C μ`. -/
theorem IsDoublingMeasureWith.eLpNorm_maximalFunction_top_le
    {G : Type*} [TopologicalSpace G] [ContinuousENorm G] (h : IsDoublingMeasureWith C μ)
    (f : X → G) :
    eLpNorm (TauCeti.maximalFunction μ f) ⊤ μ ≤ eLpNorm f ⊤ μ := by
  by_cases hfm : AEStronglyMeasurable f μ
  · exact (h.eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction hfm.eNorm ⊤).trans
      (TauCeti.eLpNorm_uncenteredMaximalFunction_top_le μ f)
  · rw [eLpNorm_of_not_aestronglyMeasurable hfm]
    exact le_top

/-- Sharper strong-type `(p, p)` lower Lebesgue integral inequality (`1 < p < ∞`, constant `C ^ 3`)
for `maximalFunction` applied to an `ℝ≥0∞`-valued almost everywhere measurable map `g` on a
separable opens-measurable doubling metric measure space. -/
theorem IsDoublingMeasureWith.lintegral_rpow_maximalFunction_ennreal_le
    (h : IsDoublingMeasureWith C μ) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction μ g x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (C : ℝ≥0∞) ^ 3 * ∫⁻ x, g x ^ p ∂μ := by
  have hMg : AEMeasurable (TauCeti.maximalFunction μ g) μ :=
    h.aemeasurable_maximalFunction (by simpa only [eNorm_eq_self] using hg)
  have hT := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun u : X → ℝ≥0∞ ↦ TauCeti.maximalFunction μ u)
    (A := (C : ℝ≥0∞) ^ 3) (b := 1) (c := 2⁻¹) (d := 2⁻¹) hg hMg hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u₁ u₂ hu₁ _ ↦ .of_forall fun y ↦
      TauCeti.maximalFunction_add_le (by simpa only [eNorm_eq_self] using hu₁) y)
    (fun u _ s ↦ by
      simpa only [eNorm_eq_self] using h.mul_measure_lt_maximalFunction_le u s)
    (fun u _ ↦ .of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        TauCeti.maximalFunction_le_eLpNormEssSup μ u y)
  have hgpow : (fun x ↦ ‖g x‖ₑ ^ p) = fun x ↦ g x ^ p := by
    ext x
    simp
  rwa [ofReal_marcinkiewicz_const_eq, hgpow] at hT

/-- Sharper strong-type `(p, p)` lower Lebesgue integral inequality (`1 < p < ∞`, constant `C ^ 3`)
for `maximalFunction` on a separable opens-measurable doubling metric measure space. -/
theorem IsDoublingMeasureWith.lintegral_rpow_maximalFunction_le
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [ESeminormedAddMonoid G] (h : IsDoublingMeasureWith C μ) {f : X → G} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, TauCeti.maximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (C : ℝ≥0∞) ^ 3 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← TauCeti.maximalFunction_enorm μ f]
  exact h.lintegral_rpow_maximalFunction_ennreal_le hf.eNorm hp

/-- Sharper strong-type `(p, p)` `eLpNorm` inequality (`1 < p < ∞`, constant `C ^ 3`) for
`maximalFunction` on a separable opens-measurable doubling metric measure space. -/
theorem IsDoublingMeasureWith.eLpNorm_maximalFunction_le
    {F : Type*} [TopologicalSpace F] [ENorm F] (h : IsDoublingMeasureWith C μ) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (TauCeti.maximalFunction μ f) p μ ≤
      (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) *
        (C : ℝ≥0∞) ^ 3) ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  refine eLpNorm_le_of_lintegral_rpow_le
    (h.measurable_maximalFunction hf).aestronglyMeasurable hp hp_top ?_
  rw [← TauCeti.maximalFunction_enorm μ f]
  exact h.lintegral_rpow_maximalFunction_ennreal_le hf hpr

/-- Unified strong-type `(p, p)` `eLpNorm` inequality (`1 < p ≤ ∞`, constant `C ^ 3` for `p < ∞`
and `1` at `p = ⊤`) for `maximalFunction` on a separable opens-measurable doubling metric measure
space. -/
theorem IsDoublingMeasureWith.eLpNorm_maximalFunction_le_of_one_lt
    {F : Type*} [TopologicalSpace F] [ENorm F] (h : IsDoublingMeasureWith C μ) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (TauCeti.maximalFunction μ f) p μ ≤
      (if p = ⊤ then 1 else
        (ENNReal.ofReal (p.toReal * 2 ^ p.toReal / (p.toReal - 1)) *
          (C : ℝ≥0∞) ^ 3) ^ (1 / p.toReal)) * eLpNorm f p μ := by
  split_ifs with hp_top
  · subst hp_top
    simpa only [one_mul] using
      (h.eLpNorm_maximalFunction_le_eLpNorm_uncenteredMaximalFunction hf ⊤).trans
        (TauCeti.eLpNorm_uncenteredMaximalFunction_top_le μ f)
  · exact h.eLpNorm_maximalFunction_le hf hp hp_top

/-- `MemLp` preservation for `maximalFunction` on a separable opens-measurable doubling metric
measure space for every `1 < p ≤ ∞`. -/
theorem MemLp.maximalFunction {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    [IsDoublingMeasure μ] {f : X → G} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 < p) :
    MemLp (TauCeti.maximalFunction μ f) p μ := by
  have hfe : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := hf.aestronglyMeasurable.eNorm
  let hC := isDoublingMeasureWith_doublingMeasureConstant μ
  refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).mpr
    ((hC.eLpNorm_maximalFunction_le_of_one_lt hfe hp).trans_lt ?_)
  refine ENNReal.mul_lt_top ?_ hf.eLpNorm_lt_top
  split_ifs with hp_top
  · exact ENNReal.one_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))

end StrongCentered

end MeasureTheory
