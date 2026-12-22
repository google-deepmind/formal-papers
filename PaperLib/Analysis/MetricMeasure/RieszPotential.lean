module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Analysis.MetricMeasure.MaximalFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Metric Riesz Potentials and the Ahlfors `Q`-Regular Hardy–Littlewood–Sobolev Theorem

This module develops the extended-real and Bochner Riesz potential operators on pseudometric
measure spaces, proves dyadic inner and exterior estimates under upper Ahlfors `Q`-regularity,
establishes Hedberg's pointwise inequality controlling the metric Riesz potential by a geometric
mean of the Hardy–Littlewood maximal function and the `L^p` seminorm, and derives the full
Ahlfors `Q`-regular Hardy–Littlewood–Sobolev (HLS) theorem, its signed Bochner `L^p → L^q`
version, and the symmetric bilinear HLS inequality.

## Main declarations

* `MeasureTheory.metricRieszPotential` (with `_def`, `_apply`, monotonicity, sublinearity,
  measurability, and `IsUpperAhlforsRegularWith.sigmaFinite`).
* `MeasureTheory.IsUpperAhlforsRegularWith.measure_singleton_eq_zero`,
  `MeasureTheory.rieszInnerConst`, `MeasureTheory.lintegral_ball_rieszKernel_mul_le`: vanishing
  point masses (`Q > 0`) and dyadic shell inner bound on `Metric.ball x R`.
* `MeasureTheory.rieszExtKernelConst`, `MeasureTheory.lintegral_compl_ball_dist_rpow_le`,
  `MeasureTheory.rieszOuterConst`, `MeasureTheory.lintegral_compl_ball_rieszKernel_mul_le`:
  exterior kernel integral bound and exterior Hölder bound on `(Metric.ball x R)ᶜ`.
* `MeasureTheory.rieszHedbergConst`, `MeasureTheory.metricRieszPotential_le_hedberg`: Hedberg
  pointwise inequality.
* `MeasureTheory.exists_eLpNorm_metricRieszPotential_ennreal_le`,
  `MeasureTheory.exists_eLpNorm_metricRieszPotential_le`,
  `MeasureTheory.ae_metricRieszPotential_ne_top`: Ahlfors `Q`-regular HLS theorem and a.e.
  finiteness.
* `MeasureTheory.metricRieszBochner`, `MeasureTheory.ae_integrable_metricRieszKernel_mul`,
  `MeasureTheory.exists_eLpNorm_metricRieszBochner_le`, `MeasureTheory.memLp_metricRieszBochner`,
  `MeasureTheory.exists_hls_bilinear_metricRieszBochner`,
  `MeasureTheory.integral_mul_metricRieszBochner_symm`: signed Bochner Riesz potential, `L^p → L^q`
  HLS, symmetric bilinear HLS inequality, and Fubini symmetry.
* `MeasureTheory.metricRieszPotential_indicator_ball_pos_real`,
  `MeasureTheory.integral_indicator_mul_metricRieszBochner_pos_real`,
  `MeasureTheory.metricRieszPotential_zero_indicator_ball_eq_top_real`,
  `MeasureTheory.not_exists_eLpNorm_metricRieszPotential_zero_real`: positive and endpoint-failure
  witnesses on `ℝ`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Metric Riesz Potential: Definition, Sublinearity, and Measurability
(`def:mm-riesz-potential`) -/

section Definition

variable {X E E' : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The extended-real metric Riesz potential of homogeneous dimension `Q` and order `α`:
`I_{Q, α} f(x) = ∫⁻ y, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ`. -/
noncomputable def metricRieszPotential (μ : Measure X) (Q α : ℝ) [ENorm E] (f : X → E)
    (x : X) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ

/-- Definitional unfolding of `MeasureTheory.metricRieszPotential`. -/
theorem metricRieszPotential_def (μ : Measure X) (Q α : ℝ) [ENorm E] (f : X → E) :
    metricRieszPotential μ Q α f =
      fun x ↦ ∫⁻ y, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ := rfl

/-- Pointwise evaluation of `MeasureTheory.metricRieszPotential`. -/
theorem metricRieszPotential_apply (μ : Measure X) (Q α : ℝ) [ENorm E] (f : X → E) (x : X) :
    metricRieszPotential μ Q α f x =
      ∫⁻ y, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ := rfl

/-- Monotonicity of `metricRieszPotential` under almost-everywhere `enorm` domination. -/
theorem metricRieszPotential_mono_ae [ENorm E] [ENorm E'] {μ : Measure X} {Q α : ℝ}
    {f : X → E} {g : X → E'} {x : X} (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    metricRieszPotential μ Q α f x ≤ metricRieszPotential μ Q α g x :=
  lintegral_mono_ae (h.mono fun _ hy ↦ mul_le_mul_right hy _)

/-- Functions whose extended norms agree `μ`-almost everywhere have identical metric Riesz
potentials everywhere. -/
theorem metricRieszPotential_congr_ae [ENorm E] [ENorm E'] {μ : Measure X} {Q α : ℝ}
    {f : X → E} {g : X → E'} {x : X} (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    metricRieszPotential μ Q α f x = metricRieszPotential μ Q α g x :=
  le_antisymm (metricRieszPotential_mono_ae (h.mono fun _ hy ↦ hy.le))
    (metricRieszPotential_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- Replacing `f` by its pointwise extended norm leaves `metricRieszPotential` unchanged. -/
@[simp]
theorem metricRieszPotential_enorm [ENorm E] (μ : Measure X) (Q α : ℝ) (f : X → E) :
    metricRieszPotential μ Q α (fun y ↦ ‖f y‖ₑ) = metricRieszPotential μ Q α f :=
  funext fun _ ↦ metricRieszPotential_congr_ae (.of_forall fun _ ↦ by simp)

/-- Positive homogeneity of `metricRieszPotential` under scalar multiplication. -/
@[simp]
theorem metricRieszPotential_const_smul {𝕜 : Type*} [NNNorm 𝕜] [ENorm E] [SMul 𝕜 E]
    [ENormSMulClass 𝕜 E] (μ : Measure X) (Q α : ℝ) (c : 𝕜) (f : X → E) (x : X) :
    metricRieszPotential μ Q α (c • f) x = ‖c‖ₑ * metricRieszPotential μ Q α f x := by
  rw [metricRieszPotential_def, metricRieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_congr fun y ↦ by rw [Pi.smul_apply, eNorm_smul, mul_left_comm]

/-- The metric Riesz potential of the zero function vanishes everywhere. -/
@[simp]
theorem metricRieszPotential_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (μ : Measure X) (Q α : ℝ) (x : X) :
    metricRieszPotential μ Q α (0 : X → G) x = 0 := by
  simp [metricRieszPotential_def]

/-- Subadditivity of `metricRieszPotential` on an opens-measurable pseudometric space; only
`y ↦ ‖f y‖ₑ` need be `μ`-almost everywhere measurable. -/
theorem metricRieszPotential_add_le [OpensMeasurableSpace X] {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] {μ : Measure X} {Q α : ℝ} {f g : X → G}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : X) :
    metricRieszPotential μ Q α (f + g) x ≤
      metricRieszPotential μ Q α f x + metricRieszPotential μ Q α g x := by
  have hk : Measurable fun y : X ↦ ENNReal.ofReal (dist x y) ^ (α - Q) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.dist continuous_id)).measurable.pow_const _
  calc metricRieszPotential μ Q α (f + g) x
    _ ≤ ∫⁻ y, (ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ +
          ENNReal.ofReal (dist x y) ^ (α - Q) * ‖g y‖ₑ) ∂μ := by
      rw [metricRieszPotential_def]
      refine lintegral_mono fun y ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_right (eNorm_add_le (f y) (g y)) _
    _ = metricRieszPotential μ Q α f x + metricRieszPotential μ Q α g x :=
      lintegral_add_left' (hk.aemeasurable.mul hf) _

end Definition

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Every upper Ahlfors `Q`-regular measure on a pseudometric space is `σ`-finite. -/
theorem IsUpperAhlforsRegularWith.sigmaFinite {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) : SigmaFinite μ := by
  rcases isEmpty_or_nonempty X with hE | hne
  · exact ⟨⟨⟨fun _ ↦ ∅, fun _ ↦ mem_univ _, fun _ ↦ by simp, by ext x; exact hE.elim x⟩⟩⟩
  · obtain ⟨x₀⟩ := hne
    refine ⟨⟨⟨fun n : ℕ ↦ closedBall x₀ ((n : ℝ) + 1), fun _ ↦ mem_univ _,
      fun n ↦ h.measure_closedBall_lt_top x₀ (by positivity),
      iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
    exact ⟨n, mem_closedBall.mpr (by linarith)⟩

variable [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]

private lemma measurable_ofReal_dist_rpow (Q α : ℝ) :
    Measurable fun p : X × X ↦ ENNReal.ofReal (dist p.1 p.2) ^ (α - Q) :=
  (ENNReal.continuous_ofReal.comp continuous_dist).measurable.pow_const (α - Q)

/-- Measurability of `metricRieszPotential μ Q α f` on a separable opens-measurable pseudometric
space with an `s`-finite measure `μ`, whenever `y ↦ ‖f y‖ₑ` is measurable. -/
theorem measurable_metricRieszPotential {E : Type*} [ENorm E] {μ : Measure X} [SFinite μ]
    {Q α : ℝ} {f : X → E} (hf : Measurable (fun y ↦ ‖f y‖ₑ)) :
    Measurable (metricRieszPotential μ Q α f) :=
  ((measurable_ofReal_dist_rpow Q α).mul (hf.comp measurable_snd)).lintegral_prod_right'

/-- Almost-everywhere measurability of `metricRieszPotential μ Q α f` on a separable
opens-measurable pseudometric space with an `s`-finite measure `μ`, whenever `y ↦ ‖f y‖ₑ` is
`μ`-almost everywhere measurable. -/
theorem aemeasurable_metricRieszPotential {E : Type*} [ENorm E] {μ : Measure X} [SFinite μ]
    {Q α : ℝ} {f : X → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    AEMeasurable (metricRieszPotential μ Q α f) μ :=
  ((measurable_ofReal_dist_rpow Q α).aemeasurable.mul hf.comp_snd).lintegral_prod_right'

end Measurability

/-! ### 2. Vanishing Point Masses and Dyadic Shell Inner Bound (`prop:mm-riesz-inner-bound`) -/

section DyadicGeometry

variable {X : Type*} [PseudoMetricSpace X]

private lemma ofReal_rpow_mul_ofReal_two_mul_rpow {r : ℝ} (hr : 0 < r) (γ Q : ℝ) :
    ENNReal.ofReal r ^ γ * ENNReal.ofReal (2 * r) ^ Q =
      ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal r ^ (γ + Q) := by
  have h2r : ENNReal.ofReal (2 * r) ^ Q = ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal r ^ Q := by
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos two_pos hr), ENNReal.ofReal_rpow_of_pos hr,
      Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (by positivity)]
  rw [h2r, mul_left_comm, ← ENNReal.rpow_add γ Q (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top]

/-- Dyadic decomposition of a punctured open ball `ball x R \ closedBall x 0` (`R > 0`). -/
private lemma ball_diff_closedBall_zero_eq_iUnion (x : X) {R : ℝ} (hR : 0 < R) :
    ball x R \ closedBall x 0 =
      ⋃ k : ℕ, ball x (R * (2 : ℝ) ^ (-(k : ℤ))) \ ball x (R * (2 : ℝ) ^ (-((k : ℤ) + 1))) := by
  ext y; simp only [Set.mem_sdiff, mem_ball, mem_closedBall, not_le, mem_iUnion, not_lt]
  constructor
  · rintro ⟨hyR, hy0⟩
    have hgt : 1 < R / dist y x := (one_lt_div hy0).mpr hyR
    have hex : ∃ m : ℕ, R / dist y x ≤ (2 : ℝ) ^ m :=
      let ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / dist y x) one_lt_two; ⟨m, hm.le⟩
    classical
    let m := Nat.find hex
    have hm_spec : R / dist y x ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : (2 : ℝ) ^ k < R / dist y x := not_le.mp (Nat.find_min hex (by omega : k < m))
    rw [hk] at hm_spec
    refine ⟨k, ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
      rwa [lt_div_iff₀ hy0, mul_comm] at hmin
    · rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rwa [div_le_iff₀ hy0, mul_comm] at hm_spec
  · rintro ⟨k, hlt, hge⟩
    have hpow_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    exact ⟨hlt.trans_le (mul_le_of_le_one_right hR.le hpow_le),
      (mul_pos hR (zpow_pos zero_lt_two _)).trans_le hge⟩

/-- Dyadic decomposition of `(ball x R)ᶜ` (`R > 0`) into expanding annuli. -/
private lemma compl_ball_eq_iUnion (x : X) {R : ℝ} (hR : 0 < R) :
    (ball x R)ᶜ = ⋃ k : ℕ, ball x ((2 : ℝ) ^ (k + 1) * R) \ ball x ((2 : ℝ) ^ k * R) := by
  ext y; simp only [mem_compl_iff, mem_ball, not_lt, mem_iUnion, Set.mem_sdiff]
  constructor
  · intro hyR
    have hge1 : 1 ≤ dist y x / R := (one_le_div hR).mpr hyR
    have hex : ∃ m : ℕ, dist y x / R < (2 : ℝ) ^ m := pow_unbounded_of_one_lt _ one_lt_two
    classical
    let m := Nat.find hex
    have hm_spec : dist y x / R < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : (2 : ℝ) ^ k ≤ dist y x / R := not_lt.mp (Nat.find_min hex (by omega : k < m))
    rw [hk] at hm_spec
    exact ⟨k, (div_lt_iff₀ hR).mp hm_spec, (le_div_iff₀ hR).mp hmin⟩
  · rintro ⟨k, -, hge⟩; exact (le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two)).trans hge

end DyadicGeometry

section InnerBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Annulus kernel upper bound for nonpositive radial exponents `γ ≤ 0`. -/
private lemma setLIntegral_annulus_dist_rpow_mul_le [OpensMeasurableSpace X] {μ : Measure X}
    {γ r : ℝ} (hγ : γ ≤ 0) (hr : 0 < r) (g : X → ℝ≥0∞) (x : X) :
    ∫⁻ y in ball x (2 * r) \ ball x r, ENNReal.ofReal (dist x y) ^ γ * g y ∂μ ≤
      ENNReal.ofReal r ^ γ * ∫⁻ y in ball x (2 * r), g y ∂μ := by
  calc ∫⁻ y in ball x (2 * r) \ ball x r, ENNReal.ofReal (dist x y) ^ γ * g y ∂μ
    _ ≤ ∫⁻ y in ball x (2 * r) \ ball x r, ENNReal.ofReal r ^ γ * g y ∂μ := by
      refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
      have hdist : r ≤ dist x y := by rw [dist_comm]; exact not_lt.mp hy.2
      refine mul_le_mul_left ?_ _
      rw [ENNReal.ofReal_rpow_of_pos (hr.trans_le hdist), ENNReal.ofReal_rpow_of_pos hr]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr hdist hγ)
    _ = ENNReal.ofReal r ^ γ * ∫⁻ y in ball x (2 * r) \ ball x r, g y ∂μ :=
      lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal r ^ γ * ∫⁻ y in ball x (2 * r), g y ∂μ :=
      mul_le_mul_right (lintegral_mono_set sdiff_subset) _

/-- For an upper Ahlfors `Q`-regular measure with `0 < Q`, every zero-radius closed ball
`Metric.closedBall x 0` has measure zero. -/
theorem IsUpperAhlforsRegularWith.measure_closedBall_zero_eq_zero {Q : ℝ} {C₂ : ℝ≥0}
    {μ : Measure X} (h : IsUpperAhlforsRegularWith Q C₂ μ) (hQ : 0 < Q) (x : X) :
    μ (closedBall x 0) = 0 := by
  have hle := (h.isFrostmanMeasure (r₀ := 1) one_pos).measure_closedEBall_le x
    (zero_le : (0 : ℝ≥0∞) ≤ 1)
  have heq : closedEBall x 0 = closedBall x 0 := by
    ext y; simp [mem_closedEBall, mem_closedBall, edist_dist]
  rw [heq, ENNReal.zero_rpow_of_pos hQ, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- For an upper Ahlfors `Q`-regular measure with `0 < Q`, every singleton has measure zero. -/
theorem IsUpperAhlforsRegularWith.measure_singleton_eq_zero {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (hQ : 0 < Q) (x : X) :
    μ {x} = 0 :=
  measure_mono_null (singleton_subset_iff.mpr (mem_closedBall_self le_rfl))
    (h.measure_closedBall_zero_eq_zero hQ x)

/-- Explicit inner dyadic constant `C₂ * 2 ^ Q / (2 ^ α - 1)` for the Riesz potential estimate
on `Metric.ball x R`. -/
noncomputable def rieszInnerConst (C₂ : ℝ≥0) (Q α : ℝ) : ℝ :=
  (C₂ : ℝ) * (2 : ℝ) ^ Q / ((2 : ℝ) ^ α - 1)

/-- Positivity of `rieszInnerConst C₂ Q α` for `0 < C₂` and `0 < α`. -/
theorem rieszInnerConst_pos {C₂ : ℝ≥0} {Q α : ℝ} (hC₂ : 0 < C₂) (hα : 0 < α) :
    0 < rieszInnerConst C₂ Q α :=
  div_pos (mul_pos (NNReal.coe_pos.mpr hC₂) (Real.rpow_pos_of_pos zero_lt_two Q))
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two hα))

/-- **Dyadic shell inner bound** on `Metric.ball x R`: for an upper Ahlfors `Q`-regular measure
`μ` (`0 < α ≤ Q`), any radius `R > 0`, any function `f : X → E`, and any center `x : X`,
`∫⁻ y in ball x R, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ ≤
  ENNReal.ofReal (rieszInnerConst C₂ Q α) * ENNReal.ofReal R ^ α * maximalFunction μ f x`. -/
theorem lintegral_ball_rieszKernel_mul_le [OpensMeasurableSpace X] {E : Type*} [ENorm E]
    {Q α R : ℝ} {C₂ : ℝ≥0} {μ : Measure X} (h : IsUpperAhlforsRegularWith Q C₂ μ)
    (hα : 0 < α) (hαQ : α ≤ Q) (hR : 0 < R) (f : X → E) (x : X) :
    ∫⁻ y in ball x R, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (rieszInnerConst C₂ Q α) * ENNReal.ofReal R ^ α *
        TauCeti.maximalFunction μ f x := by
  have hQ : 0 < Q := hα.trans_le hαQ
  have hnull : (ball x R \ closedBall x 0 : Set X) =ᵐ[μ] ball x R :=
    sdiff_ae_eq_self.mpr
      (measure_mono_null inter_subset_right (h.measure_closedBall_zero_eq_zero hQ x))
  have hshell : ∀ k : ℕ,
      ∫⁻ y in ball x (R * (2 : ℝ) ^ (-(k : ℤ))) \ ball x (R * (2 : ℝ) ^ (-((k : ℤ) + 1))),
        ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ ≤
        ((C₂ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal R ^ α *
          TauCeti.maximalFunction μ f x) * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ (k + 1) := by
    intro k
    set r : ℝ := R * (2 : ℝ) ^ (-((k : ℤ) + 1)) with hr_def
    have hr_pos : 0 < r := mul_pos hR (zpow_pos zero_lt_two _)
    have h2r : 2 * r = R * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [hr_def, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
    have h2r_pos : 0 < 2 * r := mul_pos two_pos hr_pos
    have hball_lt_top : μ (ball x (2 * r)) ≠ ∞ :=
      ((measure_mono ball_subset_closedBall).trans_lt (h.measure_closedBall_lt_top x h2r_pos)).ne
    rw [← h2r]
    calc ∫⁻ y in ball x (2 * r) \ ball x r, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ
      _ ≤ ENNReal.ofReal r ^ (α - Q) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ :=
        setLIntegral_annulus_dist_rpow_mul_le (sub_nonpos.mpr hαQ) hr_pos (fun y ↦ ‖f y‖ₑ) x
      _ ≤ ENNReal.ofReal r ^ (α - Q) * (μ (ball x (2 * r)) * TauCeti.maximalFunction μ f x) :=
        mul_le_mul_right
          (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hball_lt_top) _
      _ ≤ ENNReal.ofReal r ^ (α - Q) *
            ((C₂ : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ Q * TauCeti.maximalFunction μ f x) := by
        gcongr; exact h.measure_ball_le x h2r_pos
      _ = ((C₂ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal R ^ α *
            TauCeti.maximalFunction μ f x) * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ (k + 1) := by
        have hr_split : ENNReal.ofReal r ^ α =
            ENNReal.ofReal R ^ α * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ (k + 1) := by
          rw [ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos hR,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hr_def, Real.mul_rpow hR.le (by positivity), ← Real.rpow_intCast (2 : ℝ),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul_natCast zero_le_two]
          congr 2; push_cast; ring
        have hcomb := ofReal_rpow_mul_ofReal_two_mul_rpow hr_pos (α - Q) Q
        rw [sub_add_cancel] at hcomb
        rw [← mul_assoc, mul_left_comm (ENNReal.ofReal r ^ (α - Q)), hcomb, hr_split]; ring
  have hgeom : ENNReal.ofReal ((2 : ℝ) ^ (-α)) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ =
      ENNReal.ofReal (((2 : ℝ) ^ α - 1)⁻¹) := by
    have h2α_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
    have hlt1 : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt1), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.rpow_neg zero_le_two]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two α).ne', (sub_pos.mpr h2α_gt).ne']
  calc ∫⁻ y in ball x R, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ
    _ = ∫⁻ y in ⋃ k : ℕ, ball x (R * (2 : ℝ) ^ (-(k : ℤ))) \
          ball x (R * (2 : ℝ) ^ (-((k : ℤ) + 1))),
          ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ := by
      rw [← setLIntegral_congr hnull, ball_diff_closedBall_zero_eq_iUnion x hR]
    _ ≤ ∑' k : ℕ, ((C₂ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal R ^ α *
          TauCeti.maximalFunction μ f x) * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ (k + 1) :=
      (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)
    _ = ENNReal.ofReal (rieszInnerConst C₂ Q α) * ENNReal.ofReal R ^ α *
          TauCeti.maximalFunction μ f x := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, hgeom, rieszInnerConst,
        div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C₂.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]; ring

end InnerBound

/-! ### 3. Exterior Kernel Integral and Hölder Bounds (`prop:mm-riesz-exterior-bound`) -/

section ExteriorBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Explicit exterior kernel integral constant `C₂ * 2 ^ Q / (1 - 2 ^ (Q - s))` for `Q < s`. -/
noncomputable def rieszExtKernelConst (C₂ : ℝ≥0) (Q s : ℝ) : ℝ :=
  (C₂ : ℝ) * (2 : ℝ) ^ Q / (1 - (2 : ℝ) ^ (Q - s))

/-- Positivity of `rieszExtKernelConst C₂ Q s` for `0 < C₂` and `Q < s`. -/
theorem rieszExtKernelConst_pos {C₂ : ℝ≥0} {Q s : ℝ} (hC₂ : 0 < C₂) (hs : Q < s) :
    0 < rieszExtKernelConst C₂ Q s :=
  div_pos (mul_pos (NNReal.coe_pos.mpr hC₂) (Real.rpow_pos_of_pos zero_lt_two Q))
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs)))

/-- **Exterior kernel integral bound**: for an upper Ahlfors `Q`-regular measure `μ`, `0 ≤ s`,
`Q < s`, and `0 < R`,
`∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (-s) ∂μ ≤
  ENNReal.ofReal (rieszExtKernelConst C₂ Q s) * ENNReal.ofReal R ^ (Q - s)`. -/
theorem lintegral_compl_ball_dist_rpow_le [OpensMeasurableSpace X] {Q s R : ℝ} {C₂ : ℝ≥0}
    {μ : Measure X} (h : IsUpperAhlforsRegularWith Q C₂ μ) (hs0 : 0 ≤ s) (hs : Q < s)
    (hR : 0 < R) (x : X) :
    ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (-s) ∂μ ≤
      ENNReal.ofReal (rieszExtKernelConst C₂ Q s) * ENNReal.ofReal R ^ (Q - s) := by
  have hann : ∀ k : ℕ,
      ∫⁻ y in ball x ((2 : ℝ) ^ (k + 1) * R) \ ball x ((2 : ℝ) ^ k * R),
        ENNReal.ofReal (dist x y) ^ (-s) ∂μ ≤
        ((C₂ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal R ^ (Q - s)) *
          ENNReal.ofReal ((2 : ℝ) ^ (Q - s)) ^ k := by
    intro k
    set r : ℝ := (2 : ℝ) ^ k * R with hr_def
    have hr_pos : 0 < r := mul_pos (by positivity) hR
    rw [show (2 : ℝ) ^ (k + 1) * R = 2 * r by rw [hr_def, pow_succ]; ring]
    calc ∫⁻ y in ball x (2 * r) \ ball x r, ENNReal.ofReal (dist x y) ^ (-s) ∂μ
      _ = ∫⁻ y in ball x (2 * r) \ ball x r, ENNReal.ofReal (dist x y) ^ (-s) * 1 ∂μ := by
        simp_rw [mul_one]
      _ ≤ ENNReal.ofReal r ^ (-s) * ∫⁻ _ in ball x (2 * r), (1 : ℝ≥0∞) ∂μ :=
        setLIntegral_annulus_dist_rpow_mul_le (neg_nonpos.mpr hs0) hr_pos (fun _ ↦ 1) x
      _ ≤ ENNReal.ofReal r ^ (-s) * ((C₂ : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ Q) := by
        rw [setLIntegral_one]; gcongr; exact h.measure_ball_le x (mul_pos two_pos hr_pos)
      _ = ((C₂ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal R ^ (Q - s)) *
            ENNReal.ofReal ((2 : ℝ) ^ (Q - s)) ^ k := by
        have hr_split : ENNReal.ofReal r ^ (Q - s) =
            ENNReal.ofReal R ^ (Q - s) * ENNReal.ofReal ((2 : ℝ) ^ (Q - s)) ^ k := by
          rw [ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos hR,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hr_def, Real.mul_rpow (by positivity) hR.le, mul_comm,
            ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul_natCast zero_le_two]
          congr 2; ring
        have hcomb := ofReal_rpow_mul_ofReal_two_mul_rpow hr_pos (-s) Q
        rw [neg_add_eq_sub] at hcomb
        rw [mul_left_comm, hcomb, hr_split]; ring
  have hgeom : (1 - ENNReal.ofReal ((2 : ℝ) ^ (Q - s)))⁻¹ =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (Q - s))⁻¹) := by
    have hlt1 : (2 : ℝ) ^ (Q - s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt1)]
  calc ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (-s) ∂μ
    _ = ∫⁻ y in ⋃ k : ℕ, ball x ((2 : ℝ) ^ (k + 1) * R) \ ball x ((2 : ℝ) ^ k * R),
          ENNReal.ofReal (dist x y) ^ (-s) ∂μ := by rw [compl_ball_eq_iUnion x hR]
    _ ≤ ∑' k : ℕ, ((C₂ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ Q) * ENNReal.ofReal R ^ (Q - s)) *
          ENNReal.ofReal ((2 : ℝ) ^ (Q - s)) ^ k :=
      (lintegral_iUnion_le _ _).trans (tsum_le_tsum hann)
    _ = ENNReal.ofReal (rieszExtKernelConst C₂ Q s) * ENNReal.ofReal R ^ (Q - s) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hgeom, rieszExtKernelConst, div_eq_mul_inv,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C₂.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]; ring

/-- Explicit exterior Hölder constant for the metric Riesz potential on `(Metric.ball x R)ᶜ`. -/
noncomputable def rieszOuterConst (C₂ : ℝ≥0) (Q α p : ℝ) : ℝ :=
  rieszExtKernelConst C₂ Q ((Q - α) * (p / (p - 1))) ^ ((p - 1) / p)

/-- Positivity of `rieszOuterConst C₂ Q α p` for `0 < C₂`, `1 < p`, and `α * p < Q`. -/
theorem rieszOuterConst_pos {C₂ : ℝ≥0} {Q α p : ℝ} (hC₂ : 0 < C₂) (hp : 1 < p)
    (hαp : α * p < Q) : 0 < rieszOuterConst C₂ Q α p := by
  have hs : Q < (Q - α) * (p / (p - 1)) := by
    rw [mul_div_assoc', lt_div_iff₀ (sub_pos.mpr hp)]
    linarith
  exact Real.rpow_pos_of_pos (rieszExtKernelConst_pos hC₂ hs) _

/-- **Exterior Hölder bound** on `(Metric.ball x R)ᶜ`: for an upper Ahlfors `Q`-regular measure
`μ` (`0 < Q`, `1 < p`, `α * p < Q`), any radius `R > 0`, any function `f : X → E`, and any center
`x : X`,
`∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ ≤
  ENNReal.ofReal (rieszOuterConst C₂ Q α p) * ENNReal.ofReal R ^ (α - Q / p) *
    eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem lintegral_compl_ball_rieszKernel_mul_le [OpensMeasurableSpace X] {E : Type*}
    [TopologicalSpace E] [ContinuousENorm E] {Q α p R : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (hQ : 0 < Q) (hp : 1 < p) (hαp : α * p < Q)
    (hR : 0 < R) (f : X → E) (x : X) :
    ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (rieszOuterConst C₂ Q α p) * ENNReal.ofReal R ^ (α - Q / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set p' : ℝ := p / (p - 1) with hp'_def
  have hp_conj : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    rw [hp'_def]; field_simp [hp0.ne', hp1.ne']; ring
  have hp'0 : 0 < p' := div_pos hp0 hp1
  set s : ℝ := (Q - α) * p' with hs_def
  have hs : Q < s := by rw [hs_def, hp'_def, mul_div_assoc', lt_div_iff₀ hp1]; linarith
  have hCout_pos : 0 < rieszOuterConst C₂ Q α p := rieszOuterConst_pos h.pos hp hαp
  by_cases hfm : AEStronglyMeasurable f μ
  · have hker_meas : AEMeasurable (fun y : X ↦ ENNReal.ofReal (dist x y) ^ (α - Q))
        (μ.restrict (ball x R)ᶜ) :=
      ((ENNReal.continuous_ofReal.comp
        (continuous_const.dist continuous_id)).measurable.pow_const _).aemeasurable
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball x R)ᶜ) hp_conj.symm
      hker_meas hfm.eNorm.restrict
    have hinv_eq : 1 / p' = (p - 1) / p := by rw [hp'_def, one_div_div]
    have hker_pow : (fun y : X ↦ (ENNReal.ofReal (dist x y) ^ (α - Q)) ^ p') =
        fun y : X ↦ ENNReal.ofReal (dist x y) ^ (-s) := by
      ext y; rw [← ENNReal.rpow_mul, hs_def]; congr 1; ring
    have hexp : (Q - s) * (1 / p') = α - Q / p := by
      rw [hs_def, sub_mul, mul_assoc, mul_one_div_cancel hp'0.ne', mul_one, hinv_eq]
      field_simp [hp0.ne']; ring
    have hLp : (∫⁻ y in (ball x R)ᶜ, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
        eLpNorm f (ENNReal.ofReal p) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    calc ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ
      _ ≤ (∫⁻ y in (ball x R)ᶜ, (ENNReal.ofReal (dist x y) ^ (α - Q)) ^ p' ∂μ) ^ (1 / p') *
            (∫⁻ y in (ball x R)ᶜ, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := hholder
      _ = (∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (-s) ∂μ) ^ (1 / p') *
            (∫⁻ y in (ball x R)ᶜ, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by rw [hker_pow]
      _ ≤ (ENNReal.ofReal (rieszExtKernelConst C₂ Q s) * ENNReal.ofReal R ^ (Q - s)) ^ (1 / p') *
            eLpNorm f (ENNReal.ofReal p) μ := by
        gcongr
        exact lintegral_compl_ball_dist_rpow_le h (hQ.trans hs).le hs hR x
      _ = ENNReal.ofReal (rieszOuterConst C₂ Q α p) * ENNReal.ofReal R ^ (α - Q / p) *
            eLpNorm f (ENNReal.ofReal p) μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hexp,
          ENNReal.ofReal_rpow_of_nonneg (rieszExtKernelConst_pos h.pos hs).le (by positivity),
          hinv_eq, rieszOuterConst]
  · have hcoeff_ne : ENNReal.ofReal (rieszOuterConst C₂ Q α p) *
        ENNReal.ofReal R ^ (α - Q / p) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hCout_pos).ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hR) ENNReal.ofReal_ne_top).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top hcoeff_ne]
    exact le_top

end ExteriorBound

/-! ### 4. Hedberg Pointwise Bound (`thm:mm-riesz-hedberg`) -/

section Hedberg

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Explicit constant `rieszInnerConst C₂ Q α + rieszOuterConst C₂ Q α p` in Hedberg's pointwise
inequality. -/
noncomputable def rieszHedbergConst (C₂ : ℝ≥0) (Q α p : ℝ) : ℝ :=
  rieszInnerConst C₂ Q α + rieszOuterConst C₂ Q α p

/-- Positivity of `rieszHedbergConst C₂ Q α p` for `0 < C₂`, `0 < α`, `1 < p`, and `α * p < Q`. -/
theorem rieszHedbergConst_pos {C₂ : ℝ≥0} {Q α p : ℝ} (hC₂ : 0 < C₂) (hα : 0 < α) (hp : 1 < p)
    (hαp : α * p < Q) : 0 < rieszHedbergConst C₂ Q α p :=
  add_pos (rieszInnerConst_pos hC₂ hα) (rieszOuterConst_pos hC₂ hp hαp)

/-- **Hedberg's pointwise inequality** for an upper Ahlfors `Q`-regular measure `μ`: for `0 < α`,
`1 < p`, and `α * p < Q`,
`metricRieszPotential μ Q α f x ≤
  ENNReal.ofReal (rieszHedbergConst C₂ Q α p) *
    (maximalFunction μ f x) ^ (1 - α * p / Q) *
    (eLpNorm f (ENNReal.ofReal p) μ) ^ (α * p / Q)`. -/
theorem metricRieszPotential_le_hedberg {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {Q α p : ℝ} {C₂ : ℝ≥0} {μ : Measure X} (h : IsUpperAhlforsRegularWith Q C₂ μ)
    (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q) (f : X → E) (x : X) :
    metricRieszPotential μ Q α f x ≤
      ENNReal.ofReal (rieszHedbergConst C₂ Q α p) *
        TauCeti.maximalFunction μ f x ^ (1 - α * p / Q) *
        eLpNorm f (ENNReal.ofReal p) μ ^ (α * p / Q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := (mul_pos hα hp0).trans hαp
  have hαQ : α ≤ Q := (le_mul_of_one_le_right hα.le hp.le).trans hαp.le
  set θ : ℝ := α * p / Q with hθ_def
  have hθ0 : 0 < θ := div_pos (mul_pos hα hp0) hQ
  have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hQ).mpr hαp)
  set C_hed : ℝ≥0∞ := ENNReal.ofReal (rieszHedbergConst C₂ Q α p) with hC_def
  have hC0 : C_hed ≠ 0 := (ENNReal.ofReal_pos.mpr (rieszHedbergConst_pos h.pos hα hp hαp)).ne'
  set M : ℝ≥0∞ := TauCeti.maximalFunction μ f x
  set N : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) μ
  rcases eq_or_ne M 0 with hM0 | hM0
  · have huniv : (univ : Set X) = ⋃ n : ℕ, ball x ((n : ℝ) + 1) :=
      (iUnion_eq_univ_iff.mpr fun y ↦
        let ⟨n, hn⟩ := exists_nat_ge (dist y x); ⟨n, mem_ball.mpr (by linarith)⟩).symm
    have hzero : metricRieszPotential μ Q α f x = 0 := le_antisymm (calc
      metricRieszPotential μ Q α f x
        = ∫⁻ y in ⋃ n : ℕ, ball x ((n : ℝ) + 1), ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ :=
          by rw [← huniv, setLIntegral_univ, metricRieszPotential_def]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (rieszInnerConst C₂ Q α) *
            ENNReal.ofReal ((n : ℝ) + 1) ^ α * M := (lintegral_iUnion_le _ _).trans <|
          tsum_le_tsum fun n ↦ lintegral_ball_rieszKernel_mul_le h hα hαQ (by positivity) f x
      _ = 0 := by simp [hM0]) zero_le
    rw [hzero]; exact zero_le
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨hm, _⟩ | ⟨_, hneg⟩) <;> [exact hM0 hm; linarith]
  rcases eq_or_ne N ∞ with hNtop | hNtop
  · rw [hNtop, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top (mul_ne_zero hC0 hMθ)]; exact le_top
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hNtop
  rcases eq_or_ne N 0 with hN0 | hN0
  · have hfn : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖(0 : X → ℝ≥0∞) y‖ₑ := by
      have hz := (eLpNorm_eq_zero_iff (f := fun y ↦ ‖f y‖ₑ) (p := ENNReal.ofReal p)
        (ENNReal.ofReal_pos.mpr hp0).ne').mp (by rw [eLpNorm_eNorm _ hfm]; exact hN0)
      filter_upwards [hz] with y hy; simpa using hy
    rw [metricRieszPotential_congr_ae hfn, metricRieszPotential_zero]; exact zero_le
  rcases eq_or_ne M ∞ with hMtop | hMtop
  · have hNθ : N ^ θ ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨hn, _⟩ | ⟨_, hneg⟩) <;> [exact hN0 hn; linarith]
    rw [hMtop, ENNReal.top_rpow_of_pos hθ1, ENNReal.mul_top hC0, ENNReal.top_mul hNθ]; exact le_top
  have hMr : 0 < M.toReal := ENNReal.toReal_pos hM0 hMtop
  have hNr : 0 < N.toReal := ENNReal.toReal_pos hN0 hNtop
  set R : ℝ := (N.toReal / M.toReal) ^ (p / Q) with hR_def
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hNr hMr) _
  have hval : ENNReal.ofReal ((N.toReal / M.toReal) ^ θ * M.toReal) = M ^ (1 - θ) * N ^ θ := by
    have hreal : (N.toReal / M.toReal) ^ θ * M.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
      rw [Real.div_rpow hNr.le hMr.le, Real.rpow_sub hMr, Real.rpow_one]; field_simp [hMr.ne']
    rw [hreal, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hMr.le hθ1.le,
      ← ENNReal.ofReal_rpow_of_nonneg hNr.le hθ0.le,
      ENNReal.ofReal_toReal hMtop, ENNReal.ofReal_toReal hNtop]
  have hnear : ENNReal.ofReal R ^ α * M = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ENNReal.ofReal_rpow_of_pos hR_pos]; nth_rw 1 [← ENNReal.ofReal_toReal hMtop]
    rw [← ENNReal.ofReal_mul (by positivity), hR_def, ← Real.rpow_mul (div_nonneg hNr.le hMr.le)]
    congr 3; rw [hθ_def]; ring
  have hfar : ENNReal.ofReal R ^ (α - Q / p) * N = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ENNReal.ofReal_rpow_of_pos hR_pos]; nth_rw 1 [← ENNReal.ofReal_toReal hNtop]
    rw [← ENNReal.ofReal_mul (by positivity), hR_def, ← Real.rpow_mul (div_nonneg hNr.le hMr.le),
      show p / Q * (α - Q / p) = θ - 1 by rw [hθ_def]; field_simp [hQ.ne', hp0.ne'],
      Real.rpow_sub_one (div_pos hNr hMr).ne']
    congr 1; field_simp [hMr.ne', hNr.ne']
  calc metricRieszPotential μ Q α f x
    _ = (∫⁻ y in ball x R, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ) +
          ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ ∂μ := by
      rw [metricRieszPotential_apply, ← lintegral_add_compl _ measurableSet_ball]
    _ ≤ ENNReal.ofReal (rieszInnerConst C₂ Q α) * ENNReal.ofReal R ^ α * M +
          ENNReal.ofReal (rieszOuterConst C₂ Q α p) * ENNReal.ofReal R ^ (α - Q / p) * N :=
      add_le_add (lintegral_ball_rieszKernel_mul_le h hα hαQ hR_pos f x)
        (lintegral_compl_ball_rieszKernel_mul_le h hQ hp hαp hR_pos f x)
    _ = C_hed * M ^ (1 - θ) * N ^ θ := by
      rw [mul_assoc (ENNReal.ofReal (rieszInnerConst C₂ Q α)), hnear,
        mul_assoc (ENNReal.ofReal (rieszOuterConst C₂ Q α p)), hfar, ← add_mul,
        ← ENNReal.ofReal_add (rieszInnerConst_pos h.pos hα).le
          (rieszOuterConst_pos h.pos hp hαp).le, ← rieszHedbergConst, ← hC_def, mul_assoc]

end Hedberg

/-! ### 5. Ahlfors `Q`-Regular Hardy–Littlewood–Sobolev Theorem (`thm:mm-riesz-hls`) -/

section HLSTheorem

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Ahlfors `Q`-regular Hardy–Littlewood–Sobolev theorem (extended-real form)**: for an Ahlfors
`Q`-regular measure `μ` (`IsAhlforsRegularWith Q C₁ C₂ μ`), `0 < α`, `1 < p`, `α * p < Q`, and
`1 / q = 1 / p - α / Q`, there exists `C > 0` such that for every `f : X → E`,
`eLpNorm (metricRieszPotential μ Q α f) (ENNReal.ofReal q) μ ≤
  ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem exists_eLpNorm_metricRieszPotential_ennreal_le {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {Q α p q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q)
    (hpq : 1 / q = 1 / p - α / Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → E,
      eLpNorm (metricRieszPotential μ Q α f) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := (mul_pos hα hp0).trans hαp
  set θ : ℝ := α * p / Q with hθ_def
  have hθ0 : 0 < θ := div_pos (mul_pos hα hp0) hQ
  have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hQ).mpr hαp)
  have hq0 : 0 < q := one_div_pos.mp <| by
    rw [hpq]; have := (div_lt_div_iff₀ hQ hp0).mpr (by linarith : α * p < 1 * Q); linarith
  have hqp : ENNReal.ofReal q * ENNReal.ofReal (1 - θ) = ENNReal.ofReal p := by
    have h2 : q * (1 - θ) = p := by
      have h1 : 1 - θ = p * (1 / q) := by rw [hpq, hθ_def]; field_simp [hQ.ne', hp0.ne']
      rw [h1]; field_simp [hq0.ne']
    rw [← ENNReal.ofReal_mul hq0.le, h2]
  have hdoub := hAhl.isDoublingMeasureWith
  set K_d : ℝ≥0 := max 1 ((2 : ℝ≥0) ^ Q * C₂ / C₁)
  set A_max : ℝ≥0∞ := ENNReal.ofReal (p * (2 : ℝ) ^ p / (p - 1)) * (K_d : ℝ≥0∞) ^ 3
  have hAmax_pos : 0 < A_max := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hp0 (Real.rpow_pos_of_pos zero_lt_two p))
      (sub_pos.mpr hp))).ne'
    (pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le (le_max_left _ _)).ne'))
  have hAmax_top : A_max ≠ ∞ := by finiteness
  set K_max : ℝ≥0∞ := A_max ^ (1 / p)
  have hKmax_pos : 0 < K_max := ENNReal.rpow_pos hAmax_pos hAmax_top
  have hKmax_top : K_max ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hAmax_pos.ne' hAmax_top
  set C_hed : ℝ≥0∞ := ENNReal.ofReal (rieszHedbergConst C₂ Q α p)
  set C_enn : ℝ≥0∞ := C_hed * K_max ^ (1 - θ)
  have hCenn_pos : 0 < C_enn := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (rieszHedbergConst_pos hAhl.right_pos hα hp hαp)).ne'
    (ENNReal.rpow_pos hKmax_pos hKmax_top).ne'
  have hCenn_top : C_enn ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hKmax_pos.ne' hKmax_top)
  refine ⟨C_enn.toReal, ENNReal.toReal_pos hCenn_pos.ne' hCenn_top, fun f ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hCenn_top]
  by_cases hfm : AEStronglyMeasurable f μ
  · have : SigmaFinite μ := hAhl.isUpperAhlforsRegularWith.sigmaFinite
    have hpot_meas := (aemeasurable_metricRieszPotential (Q := Q) (α := α)
      hfm.eNorm).aestronglyMeasurable
    have hM_meas := (hdoub.measurable_maximalFunction hfm.eNorm).aestronglyMeasurable (μ := μ)
    have hmax_bd : eLpNorm (TauCeti.maximalFunction μ f) (ENNReal.ofReal p) μ ≤
        K_max * eLpNorm f (ENNReal.ofReal p) μ := by
      have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        hdoub.eLpNorm_maximalFunction_le hfm.eNorm h1lt ENNReal.ofReal_ne_top
    set N : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) μ
    calc eLpNorm (metricRieszPotential μ Q α f) (ENNReal.ofReal q) μ
      _ ≤ eLpNorm (fun x ↦ C_hed * N ^ θ * ‖TauCeti.maximalFunction μ f x‖ₑ ^ (1 - θ))
            (ENNReal.ofReal q) μ := by
        refine eLpNorm_mono_eNorm hpot_meas fun x ↦ ?_
        simp only [eNorm_eq_self]
        refine (metricRieszPotential_le_hedberg
          hAhl.isUpperAhlforsRegularWith hα hp hαp f x).trans_eq ?_
        rw [← hθ_def]; ring
      _ = C_hed * N ^ θ * eLpNorm (TauCeti.maximalFunction μ f) (ENNReal.ofReal p) μ ^ (1 - θ) := by
        rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hq0),
          eLpNorm_eNorm_rpow _ hM_meas hθ1, hqp]
      _ ≤ C_hed * N ^ θ * (K_max * N) ^ (1 - θ) := by gcongr
      _ = C_enn * (N ^ θ * N ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ1.le]; dsimp only [C_enn]; ring
      _ = C_enn * N := by
        rw [← ENNReal.rpow_add_of_nonneg (x := N) θ (1 - θ) hθ0.le hθ1.le, add_sub_cancel,
          ENNReal.rpow_one]
  · rw [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top hCenn_pos.ne']; exact le_top

/-- **Ahlfors `Q`-regular Hardy–Littlewood–Sobolev theorem (`toReal` form)**: for an Ahlfors
`Q`-regular measure `μ` (`IsAhlforsRegularWith Q C₁ C₂ μ`), `0 < α`, `1 < p`, `α * p < Q`, and
`1 / q = 1 / p - α / Q`, there exists `C > 0` such that for every `f : X → E` with
`AEStronglyMeasurable f μ`,
`eLpNorm (fun x ↦ (metricRieszPotential μ Q α f x).toReal) (ENNReal.ofReal q) μ ≤
  ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem exists_eLpNorm_metricRieszPotential_le {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {Q α p q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q)
    (hpq : 1 / q = 1 / p - α / Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → E, AEStronglyMeasurable f μ →
      eLpNorm (fun x ↦ (metricRieszPotential μ Q α f x).toReal) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_eLpNorm_metricRieszPotential_ennreal_le (E := E) hAhl hα hp hαp hpq
  have : SigmaFinite μ := hAhl.isUpperAhlforsRegularWith.sigmaFinite
  refine ⟨C, hCpos, fun f hf ↦ (eLpNorm_mono_eNorm
    (aemeasurable_metricRieszPotential hf.eNorm).ennreal_toReal.aestronglyMeasurable fun x ↦ by
      rw [eNorm_eq_self, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
    ).trans (hC f)⟩

/-- Almost-everywhere finiteness of `metricRieszPotential μ Q α f` when
`MemLp f (ENNReal.ofReal p) μ` for an Ahlfors `Q`-regular measure `μ` (`0 < α`, `1 < p`,
`α * p < Q`). -/
theorem ae_metricRieszPotential_ne_top {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {Q α p : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X} (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ)
    (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q) {f : X → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, metricRieszPotential μ Q α f x ≠ ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := (mul_pos hα hp0).trans hαp
  set q : ℝ := (1 / p - α / Q)⁻¹ with hq_def
  have hq0 : 0 < q := inv_pos.mpr <| by
    have := (div_lt_div_iff₀ hQ hp0).mpr (by linarith : α * p < 1 * Q); linarith
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_metricRieszPotential_ennreal_le (E := E) (q := q)
    hAhl hα hp hαp (by rw [hq_def, one_div, inv_inv])
  have : SigmaFinite μ := hAhl.isUpperAhlforsRegularWith.sigmaFinite
  have hpot_meas := aemeasurable_metricRieszPotential (Q := Q) (α := α)
    hf.aestronglyMeasurable.eNorm
  have hlin_lt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hpot_meas.aestronglyMeasurable).mp
    ((hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))
  rw [ENNReal.toReal_ofReal hq0.le] at hlin_lt
  filter_upwards [ae_lt_top' (hpot_meas.pow_const q)
    (by simpa only [eNorm_eq_self] using hlin_lt.ne)] with x hx htop
  rw [htop, ENNReal.top_rpow_of_pos hq0] at hx; exact hx.false

end HLSTheorem

/-! ### 6. Signed Bochner Riesz Potential and Symmetric Bilinear HLS (`thm:mm-riesz-bochner-hls`) -/

section BochnerRiesz

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The signed Bochner metric Riesz potential of homogeneous dimension `Q` and order `α`:
`I_{Q, α}^{\mathrm{B}} f(x) = ∫ y, dist x y ^ (α - Q) * f y ∂μ`. -/
noncomputable def metricRieszBochner (μ : Measure X) (Q α : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, dist x y ^ (α - Q) * f y ∂μ

/-- Definitional unfolding of `MeasureTheory.metricRieszBochner`. -/
theorem metricRieszBochner_def (μ : Measure X) (Q α : ℝ) (f : X → ℝ) :
    metricRieszBochner μ Q α f = fun x ↦ ∫ y, dist x y ^ (α - Q) * f y ∂μ := rfl

/-- Pointwise evaluation of `MeasureTheory.metricRieszBochner`. -/
theorem metricRieszBochner_apply (μ : Measure X) (Q α : ℝ) (f : X → ℝ) (x : X) :
    metricRieszBochner μ Q α f x = ∫ y, dist x y ^ (α - Q) * f y ∂μ := rfl

/-- The Bochner metric Riesz potential of the zero function vanishes everywhere. -/
@[simp]
theorem metricRieszBochner_zero (μ : Measure X) (Q α : ℝ) (x : X) :
    metricRieszBochner μ Q α 0 x = 0 := by
  simp [metricRieszBochner_def]

/-- Scalar homogeneity of `metricRieszBochner`. -/
@[simp]
theorem metricRieszBochner_smul (μ : Measure X) (Q α c : ℝ) (f : X → ℝ) (x : X) :
    metricRieszBochner μ Q α (c • f) x = c * metricRieszBochner μ Q α f x := by
  simp only [metricRieszBochner_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- Nonnegativity of `metricRieszBochner` for almost-everywhere nonnegative functions. -/
theorem metricRieszBochner_nonneg {μ : Measure X} {Q α : ℝ} {f : X → ℝ}
    (hf : ∀ᵐ y ∂μ, 0 ≤ f y) (x : X) : 0 ≤ metricRieszBochner μ Q α f x :=
  integral_nonneg_of_ae (hf.mono fun _ hy ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg _) hy)

/-- Additivity of `metricRieszBochner` at a point `x` under integrability of both summands. -/
theorem metricRieszBochner_add {μ : Measure X} {Q α : ℝ} {f₁ f₂ : X → ℝ} {x : X}
    (h₁ : Integrable (fun y ↦ dist x y ^ (α - Q) * f₁ y) μ)
    (h₂ : Integrable (fun y ↦ dist x y ^ (α - Q) * f₂ y) μ) :
    metricRieszBochner μ Q α (f₁ + f₂) x =
      metricRieszBochner μ Q α f₁ x + metricRieszBochner μ Q α f₂ x := by
  simp only [metricRieszBochner_def, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

/-- Functions agreeing `μ`-almost everywhere have identical Bochner metric Riesz potentials. -/
theorem metricRieszBochner_congr_ae {μ : Measure X} {Q α : ℝ} {f₁ f₂ : X → ℝ}
    (h : f₁ =ᵐ[μ] f₂) (x : X) :
    metricRieszBochner μ Q α f₁ x = metricRieszBochner μ Q α f₂ x :=
  integral_congr_ae (h.mono fun _ hy ↦ by dsimp only; rw [hy])

omit [MeasurableSpace X] in
/-- Pointwise extended-norm comparison between `dist x y ^ (α - Q) * f y` and the extended-real
Riesz integrand `ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ`. -/
private lemma enorm_dist_rpow_mul_le (Q α : ℝ) (f : X → ℝ) (x y : X) :
    ‖dist x y ^ (α - Q) * f y‖ₑ ≤ ENNReal.ofReal (dist x y) ^ (α - Q) * ‖f y‖ₑ := by
  rw [eNorm_mul]; refine mul_le_mul_left ?_ _
  rcases lt_or_ge (α - Q) 0 with hγ | hγ
  · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hγ]; exact le_top
    · rw [Real.eNorm_of_nonneg (Real.rpow_nonneg dist_nonneg _), ENNReal.ofReal_rpow_of_pos hpos]
  · rw [Real.eNorm_of_nonneg (Real.rpow_nonneg dist_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ]

/-- Pointwise domination of `‖metricRieszBochner μ Q α f x‖ₑ` by `metricRieszPotential μ Q α f x`.
-/
theorem enorm_metricRieszBochner_le (μ : Measure X) (Q α : ℝ) (f : X → ℝ) (x : X) :
    ‖metricRieszBochner μ Q α f x‖ₑ ≤ metricRieszPotential μ Q α f x :=
  (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun y ↦ enorm_dist_rpow_mul_le Q α f x y)

end BochnerRiesz

section BochnerHLS

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Almost-everywhere strong measurability of `metricRieszBochner μ Q α f` under `[SFinite μ]`. -/
theorem aestronglyMeasurable_metricRieszBochner {μ : Measure X} [SFinite μ] {Q α : ℝ}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (metricRieszBochner μ Q α f) μ :=
  AEStronglyMeasurable.integral_prod_right'
    (f := fun p : X × X ↦ dist p.1 p.2 ^ (α - Q) * f p.2)
    ((continuous_dist.measurable.pow_const (α - Q)).aestronglyMeasurable.mul hf.comp_snd)

/-- For an Ahlfors `Q`-regular measure `μ` (`0 < α`, `1 < p`, `α * p < Q`) and
`MemLp f (ENNReal.ofReal p) μ`, the Bochner Riesz integrand `y ↦ dist x y ^ (α - Q) * f y` is
`μ`-integrable for `μ`-almost every `x`. -/
theorem ae_integrable_metricRieszKernel_mul {Q α p : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q)
    {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ dist x y ^ (α - Q) * f y) μ := by
  filter_upwards [ae_metricRieszPotential_ne_top hAhl hα hp hαp hf] with x hx
  refine ⟨((continuous_const.dist continuous_id).measurable.pow_const
    (α - Q)).aestronglyMeasurable.mul hf.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr <|
    (lintegral_mono fun y ↦ enorm_dist_rpow_mul_le Q α f x y).trans_lt (lt_top_iff_ne_top.mpr hx)⟩

/-- **Signed Bochner Hardy–Littlewood–Sobolev inequality** on Ahlfors `Q`-regular spaces: for
`0 < α`, `1 < p`, `α * p < Q`, and `1 / q = 1 / p - α / Q`, there exists `C > 0` such that for
every `f : X → ℝ`,
`eLpNorm (metricRieszBochner μ Q α f) (ENNReal.ofReal q) μ ≤
  ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem exists_eLpNorm_metricRieszBochner_le {Q α p q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q)
    (hpq : 1 / q = 1 / p - α / Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℝ,
      eLpNorm (metricRieszBochner μ Q α f) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_eLpNorm_metricRieszPotential_ennreal_le (E := ℝ) hAhl hα hp hαp hpq
  have : SigmaFinite μ := hAhl.isUpperAhlforsRegularWith.sigmaFinite
  refine ⟨C, hCpos, fun f ↦ ?_⟩
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_mono_eNorm (aestronglyMeasurable_metricRieszBochner hf) fun x ↦ by
      rw [eNorm_eq_self]; exact enorm_metricRieszBochner_le μ Q α f x).trans (hC f)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top

/-- `MemLp` mapping property of the signed Bochner metric Riesz potential:
`MemLp f (ENNReal.ofReal p) μ → MemLp (metricRieszBochner μ Q α f) (ENNReal.ofReal q) μ`. -/
theorem memLp_metricRieszBochner {Q α p q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hp : 1 < p) (hαp : α * p < Q)
    (hpq : 1 / q = 1 / p - α / Q) {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (metricRieszBochner μ Q α f) (ENNReal.ofReal q) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := (mul_pos hα hp0).trans hαp
  have hq0 : 0 < q := one_div_pos.mp <| by
    rw [hpq]; have := (div_lt_div_iff₀ hQ hp0).mpr (by linarith : α * p < 1 * Q); linarith
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_metricRieszBochner_le hAhl hα hp hαp hpq
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq0)).mpr
    ((hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

/-- Algebraic properties of the symmetric HLS exponent pair `p = 2Q/(Q+α)` and `q = 2Q/(Q-α)`. -/
private lemma symmetric_hls_exponents {Q α : ℝ} (hα : 0 < α) (hαQ : α < Q) :
    1 < 2 * Q / (Q + α) ∧
    α * (2 * Q / (Q + α)) < Q ∧
    1 / (2 * Q / (Q - α)) = 1 / (2 * Q / (Q + α)) - α / Q ∧
    (2 * Q / (Q + α)).HolderConjugate (2 * Q / (Q - α)) := by
  have hQ : 0 < Q := hα.trans hαQ
  have hadd : 0 < Q + α := add_pos hQ hα
  have hsub : 0 < Q - α := sub_pos.mpr hαQ
  have hp1 : 1 < 2 * Q / (Q + α) := (one_lt_div hadd).mpr (by linarith)
  refine ⟨hp1, by rw [mul_div_assoc', div_lt_iff₀ hadd]; nlinarith,
    by field_simp [hQ.ne', hadd.ne', hsub.ne']; ring,
    Real.holderConjugate_iff.mpr ⟨hp1, by field_simp [hQ.ne', hadd.ne', hsub.ne']; ring⟩⟩

omit [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X] in
/-- Hölder pairing bound in `eLpNorm` form for conjugate real exponents `p, q`. -/
private lemma lintegral_enorm_mul_le_eLpNorm_mul {E F : Type*} [TopologicalSpace E]
    [ContinuousENorm E] [TopologicalSpace F] [ContinuousENorm F] {μ : Measure X} {p q : ℝ}
    (hconj : p.HolderConjugate q) {f : X → E} {g : X → F} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.eNorm hg.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hconj.pos).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hconj.pos.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hconj.symm.pos).ne'
      ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hconj.symm.pos.le]
  exact hmul

/-- **Symmetric bilinear Hardy–Littlewood–Sobolev inequality** on Ahlfors `Q`-regular spaces: for
`0 < α < Q` and `p = 2 * Q / (Q + α)`, there exists `C > 0` such that for all `f, g : X → ℝ` with
`MemLp f (ENNReal.ofReal p) μ` and `MemLp g (ENNReal.ofReal p) μ`,
`x ↦ f x * metricRieszBochner μ Q α g x` is `μ`-integrable and
`|∫ x, f x * metricRieszBochner μ Q α g x ∂μ| ≤
  C * (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal`. -/
theorem exists_hls_bilinear_metricRieszBochner {Q α : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hαQ : α < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : X → ℝ,
      MemLp f (ENNReal.ofReal (2 * Q / (Q + α))) μ →
      MemLp g (ENNReal.ofReal (2 * Q / (Q + α))) μ →
      Integrable (fun x ↦ f x * metricRieszBochner μ Q α g x) μ ∧
        |∫ x, f x * metricRieszBochner μ Q α g x ∂μ| ≤
          C * (eLpNorm f (ENNReal.ofReal (2 * Q / (Q + α))) μ).toReal *
            (eLpNorm g (ENNReal.ofReal (2 * Q / (Q + α))) μ).toReal := by
  obtain ⟨hp1, hαp, hpq, hconj⟩ := symmetric_hls_exponents hα hαQ
  set p : ℝ := 2 * Q / (Q + α); set q : ℝ := 2 * Q / (Q - α)
  obtain ⟨C, hCpos, hC⟩ := exists_eLpNorm_metricRieszBochner_le hAhl hα hp1 hαp hpq
  have : SigmaFinite μ := hAhl.isUpperAhlforsRegularWith.sigmaFinite
  refine ⟨C, hCpos, fun f g hf hg ↦ ?_⟩
  have hTg_meas := aestronglyMeasurable_metricRieszBochner (Q := Q) (α := α)
    hg.aestronglyMeasurable
  have hlin : ∫⁻ x, ‖f x * metricRieszBochner μ Q α g x‖ₑ ∂μ ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal p) μ := by
    calc ∫⁻ x, ‖f x * metricRieszBochner μ Q α g x‖ₑ ∂μ
      _ = ∫⁻ x, ‖f x‖ₑ * ‖metricRieszBochner μ Q α g x‖ₑ ∂μ := by simp_rw [eNorm_mul]
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
            eLpNorm (metricRieszBochner μ Q α g) (ENNReal.ofReal q) μ :=
        lintegral_enorm_mul_le_eLpNorm_mul hconj hf.aestronglyMeasurable hTg_meas
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
            (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) μ) := by gcongr; exact hC g
      _ = ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ *
            eLpNorm g (ENNReal.ofReal p) μ := by ring
  refine ⟨⟨hf.aestronglyMeasurable.mul hTg_meas, hasFiniteIntegral_iff_eNorm.mpr <|
    hlin.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top)⟩, ?_⟩
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hCpos.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)).mp ?_
  calc ENNReal.ofReal |∫ x, f x * metricRieszBochner μ Q α g x ∂μ|
    _ ≤ ∫⁻ x, ‖f x * metricRieszBochner μ Q α g x‖ₑ ∂μ := by
      rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal p) μ := hlin
    _ = ENNReal.ofReal (C * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hCpos.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul
        hCpos.le, ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]

/-- Symmetry of the bilinear Hardy–Littlewood–Sobolev pairing for `f, g ∈ L^{2Q/(Q+α)}(μ)` on an
Ahlfors `Q`-regular space (`0 < α < Q`). -/
theorem integral_mul_metricRieszBochner_symm {Q α : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (hAhl : IsAhlforsRegularWith Q C₁ C₂ μ) (hα : 0 < α) (hαQ : α < Q) {f g : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2 * Q / (Q + α))) μ)
    (hg : MemLp g (ENNReal.ofReal (2 * Q / (Q + α))) μ) :
    ∫ x, f x * metricRieszBochner μ Q α g x ∂μ =
      ∫ x, g x * metricRieszBochner μ Q α f x ∂μ := by
  obtain ⟨hp1, hαp, hpq, hconj⟩ := symmetric_hls_exponents hα hαQ
  set p : ℝ := 2 * Q / (Q + α); set q : ℝ := 2 * Q / (Q - α)
  have : SigmaFinite μ := hAhl.isUpperAhlforsRegularWith.sigmaFinite
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_metricRieszPotential_ennreal_le (E := ℝ) hAhl hα hp1 hαp hpq
  let F : X × X → ℝ := fun z ↦ dist z.1 z.2 ^ (α - Q) * (f z.1 * g z.2)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (continuous_dist.measurable.pow_const (α - Q)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)
  have hF_int : Integrable F (μ.prod μ) := by
    refine ⟨hF_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hpot_meas := (aemeasurable_metricRieszPotential (Q := Q) (α := α)
      hg.aestronglyMeasurable.eNorm).aestronglyMeasurable
    calc ∫⁻ z, ‖F z‖ₑ ∂(μ.prod μ)
      _ = ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ∂μ ∂μ := lintegral_prod _ hF_meas.eNorm
      _ ≤ ∫⁻ x, ‖f x‖ₑ * ‖metricRieszPotential μ Q α g x‖ₑ ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [eNorm_eq_self, metricRieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [show F (x, y) = f x * (dist x y ^ (α - Q) * g y) by dsimp only [F]; ring, eNorm_mul]
        exact mul_le_mul_right (enorm_dist_rpow_mul_le Q α g x y) _
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
            eLpNorm (metricRieszPotential μ Q α g) (ENNReal.ofReal q) μ :=
        lintegral_enorm_mul_le_eLpNorm_mul hconj hf.aestronglyMeasurable hpot_meas
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
            (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) μ) := by gcongr; exact hC g
      _ < ∞ := ENNReal.mul_lt_top hf.eLpNorm_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
  have hL : ∫ z, F z ∂(μ.prod μ) = ∫ x, f x * metricRieszBochner μ Q α g x ∂μ := by
    rw [integral_prod _ hF_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [metricRieszBochner_def, ← integral_const_mul]; congr 1; ext y; ring
  have hR : ∫ z, F z ∂(μ.prod μ) = ∫ y, g y * metricRieszBochner μ Q α f y ∂μ := by
    rw [integral_prod_symm _ hF_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]; rw [metricRieszBochner_def, ← integral_const_mul]
    congr 1; ext x; rw [dist_comm]; ring
  exact hL.symm.trans hR

end BochnerHLS

/-! ### 7. Domain-Authentic Positive and Endpoint Witnesses on `ℝ` (`ex:mm-riesz-witnesses`) -/

section RealWitnesses

/-- Positive witness on `(ℝ, volume)` (`Q = 1`, `α = 1/2`): the extended-real metric Riesz
potential of the unit-ball indicator at the origin is strictly positive (`≥ 2`). -/
theorem metricRieszPotential_indicator_ball_pos_real :
    0 < metricRieszPotential (volume : Measure ℝ) 1 (1 / 2)
      ((ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 0 := by
  refine (by positivity : (0 : ℝ≥0∞) < 2).trans_le <| calc (2 : ℝ≥0∞)
    _ = ∫⁻ _ in ball (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by simp [Real.volume_ball]
    _ ≤ ∫⁻ y in ball (0 : ℝ) 1, ENNReal.ofReal (dist (0 : ℝ) y) ^ ((1 / 2 : ℝ) - 1) *
          ‖(ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ ∂volume := by
      refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
      rw [indicator_of_mem hy, eNorm_one, mul_one]
      have hlt1 : dist (0 : ℝ) y < 1 := by simpa [mem_ball, dist_comm] using hy
      rcases (dist_nonneg (x := (0 : ℝ)) (y := y)).eq_or_lt with h0 | hpos
      · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]; exact le_top
      · rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hlt1.le (by norm_num))
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Positive bilinear witness on `(ℝ, volume)` (`Q = 1`, `α = 1/2`): the symmetric bilinear HLS
pairing of `f = (ball 0 1).indicator 1` with itself is strictly positive, with `f ∈ L^{4/3}(ℝ)`. -/
theorem integral_indicator_mul_metricRieszBochner_pos_real :
    let f : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    MemLp f (ENNReal.ofReal (4 / 3)) (volume : Measure ℝ) ∧
    0 < ∫ x, f x * metricRieszBochner (volume : Measure ℝ) 1 (1 / 2) f x ∂volume := by
  intro f
  have hvol1_lt : (volume : Measure ℝ) (ball (0 : ℝ) 1) < ∞ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top
  have hmem : MemLp f (ENNReal.ofReal (4 / 3)) (volume : Measure ℝ) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet (1 : ℝ) (Or.inr hvol1_lt.ne)
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ by by_cases hy : y ∈ ball (0 : ℝ) 1 <;> simp [f, hy]
  refine ⟨hmem, ?_⟩
  have hmem' : MemLp f (ENNReal.ofReal (2 * (1 : ℝ) / (1 + 1 / 2))) (volume : Measure ℝ) := by
    rwa [show (2 * (1 : ℝ) / (1 + 1 / 2)) = 4 / 3 by norm_num]
  have hint_prod := ((exists_hls_bilinear_metricRieszBochner isAhlforsRegularWith_one_volume_real
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).choose_spec.2
    f f hmem' hmem').1
  have hpt : ∀ᵐ x ∂(volume.restrict (ball (0 : ℝ) 1)),
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 ≤
        f x * metricRieszBochner (volume : Measure ℝ) 1 (1 / 2) f x := by
    have hae_int := ae_integrable_metricRieszKernel_mul isAhlforsRegularWith_one_volume_real
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) < 4 / 3)
      (by norm_num : (1 / 2 : ℝ) * (4 / 3) < 1) hmem
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_int] with x hx hB_int
    rw [show f x = 1 from indicator_of_mem hx _, one_mul, metricRieszBochner_def]
    have hnull : (ball (0 : ℝ) 1 \ {x} : Set ℝ) =ᵐ[volume] ball (0 : ℝ) 1 :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (by simp))
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2
      _ = ∫ _ in ball (0 : ℝ) 1 \ {x}, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∂volume := by
        rw [setIntegral_congr_set hnull, setIntegral_const, smul_eq_mul, mul_comm,
          Real.volume_real_ball zero_le_one, mul_one]
      _ ≤ ∫ y in ball (0 : ℝ) 1 \ {x}, dist x y ^ ((1 / 2 : ℝ) - 1) * f y ∂volume := by
        refine setIntegral_mono_on
          (integrableOn_const ((measure_mono sdiff_subset).trans_lt hvol1_lt).ne)
          hB_int.integrableOn (measurableSet_ball.diff (measurableSet_singleton x)) ?_
        rintro y ⟨hy, hyx⟩
        rw [show f y = 1 from indicator_of_mem hy _, mul_one,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_nonpos (dist_pos.mpr (Ne.symm hyx))
          (by linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right x y (0 : ℝ)])
          (by norm_num)
      _ ≤ ∫ y, dist x y ^ ((1 / 2 : ℝ) - 1) * f y ∂volume := by
        rw [setIntegral_congr_set hnull]
        exact setIntegral_le_integral hB_int
          (.of_forall fun y ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hf_nn y))
  calc (0 : ℝ)
    _ < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 * 2 := by positivity
    _ = ∫ _ in ball (0 : ℝ) 1, ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Real.volume_real_ball zero_le_one, mul_one]
    _ ≤ ∫ x in ball (0 : ℝ) 1,
          f x * metricRieszBochner (volume : Measure ℝ) 1 (1 / 2) f x ∂volume :=
      integral_mono_ae (integrableOn_const hvol1_lt.ne) hint_prod.integrableOn hpt
    _ ≤ ∫ x, f x * metricRieszBochner (volume : Measure ℝ) 1 (1 / 2) f x ∂volume :=
      setIntegral_le_integral hint_prod (.of_forall fun x ↦
        mul_nonneg (hf_nn x) (metricRieszBochner_nonneg (.of_forall hf_nn) x))

/-- Endpoint divergence witness at `α = 0` on `(ℝ, volume)` (`Q = 1`): for every `x ∈ ball 0 (1/2)`,
the `α = 0` metric Riesz potential of the unit-ball indicator is `⊤`. -/
theorem metricRieszPotential_zero_indicator_ball_eq_top_real {x : ℝ}
    (hx : x ∈ ball (0 : ℝ) (1 / 2)) :
    metricRieszPotential (volume : Measure ℝ) 1 0
      ((ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x = ⊤ := by
  let A : ℕ → Set ℝ := fun k ↦ Ico (x + (1 / 2 : ℝ) ^ (k + 2)) (x + (1 / 2 : ℝ) ^ (k + 1))
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine disjoint_left.mpr fun y hyi hyj ↦ ?_
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hyi.1, hyj.2]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ ∫⁻ y in A k,
      ENNReal.ofReal (dist x y) ^ ((0 : ℝ) - 1) *
        ‖(ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ ∂volume := fun k ↦ by
    set Rk : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have hRk_pos : 0 < Rk := by positivity
    have hvol : (volume : Measure ℝ) (A k) = ENNReal.ofReal (Rk / 2) := by
      rw [Real.volume_Ico]; congr 1; simp only [Rk, pow_succ]; ring
    calc ENNReal.ofReal (1 / 2)
      _ = ENNReal.ofReal Rk ^ (-1 : ℝ) * ENNReal.ofReal (Rk / 2) := by
        rw [ENNReal.ofReal_rpow_of_pos hRk_pos, ← ENNReal.ofReal_mul (by positivity),
          Real.rpow_neg_one]; congr 1; field_simp [hRk_pos.ne']
      _ = ∫⁻ _ in A k, ENNReal.ofReal Rk ^ (-1 : ℝ) ∂volume := by rw [setLIntegral_const, hvol]
      _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ico fun y ⟨hy1, hy2⟩ ↦ ?_
        have hRk1 : Rk ≤ 1 / 2 := by
          simpa [Rk] using
            pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_pos k)
        have hxy : x < y := lt_of_lt_of_le (lt_add_of_pos_right x (by positivity)) hy1
        have hlt' : y < x + Rk := hy2
        have hsub : y ∈ ball (0 : ℝ) 1 := by
          rw [mem_ball, Real.dist_eq, sub_zero]
          have hxabs : |x| < 1 / 2 := by simpa [mem_ball, Real.dist_eq] using hx
          rw [abs_lt] at hxabs ⊢; constructor <;> linarith
        rw [indicator_of_mem hsub, eNorm_one, mul_one, zero_sub]
        have hdist : dist x y = y - x := by rw [Real.dist_eq, abs_of_neg (by linarith)]; ring
        have hpos : 0 < dist x y := by linarith
        have hlt : dist x y < Rk := by linarith
        rw [ENNReal.ofReal_rpow_of_pos hRk_pos, ENNReal.ofReal_rpow_of_pos hpos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hlt.le (by norm_num))
  refine eq_top_iff.mpr <| calc (⊤ : ℝ≥0∞)
    _ = ∑' _k : ℕ, ENNReal.ofReal (1 / 2) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne').symm
    _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (dist x y) ^ ((0 : ℝ) - 1) *
          ‖(ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ ∂volume := tsum_le_tsum hterm
    _ = ∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal (dist x y) ^ ((0 : ℝ) - 1) *
          ‖(ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ ∂volume :=
      (lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Sharpness witness at `α = 0` on `(ℝ, volume)`: for every `0 < p`, no `L^p → L^p` bound holds
for `metricRieszPotential volume 1 0`. -/
theorem not_exists_eLpNorm_metricRieszPotential_zero_real {p : ℝ} (hp : 0 < p) :
    ¬ ∃ C : ℝ, ∀ f : ℝ → ℝ,
      eLpNorm (metricRieszPotential (volume : Measure ℝ) 1 0 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  rintro ⟨C, hC⟩
  let f : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hf_mem : MemLp f (ENNReal.ofReal p) (volume : Measure ℝ) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top))
  have hpot_meas := aemeasurable_metricRieszPotential (Q := 1) (α := 0)
    hf_mem.aestronglyMeasurable.eNorm
  have hlhs_top : eLpNorm (metricRieszPotential (volume : Measure ℝ) 1 0 f)
      (ENNReal.ofReal p) volume = ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hpot_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    have hvol_pos : (volume : Measure ℝ) (ball (0 : ℝ) (1 / 2)) ≠ 0 := by
      rw [Real.volume_ball]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hlin_top : ∫⁻ x, ‖metricRieszPotential (volume : Measure ℝ) 1 0 f x‖ₑ ^ p ∂volume = ⊤ :=
      eq_top_iff.mpr <| calc (⊤ : ℝ≥0∞)
        _ = ∫⁻ _ in ball (0 : ℝ) (1 / 2), (⊤ : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_const, ENNReal.top_mul hvol_pos]
        _ = ∫⁻ x in ball (0 : ℝ) (1 / 2),
              ‖metricRieszPotential (volume : Measure ℝ) 1 0 f x‖ₑ ^ p ∂volume :=
          setLIntegral_congr_fun measurableSet_ball fun x hx ↦ by
            rw [eNorm_eq_self, metricRieszPotential_zero_indicator_ball_eq_top_real hx,
              ENNReal.top_rpow_of_pos hp]
        _ ≤ _ := setLIntegral_le_lintegral _ _
    rw [hlin_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)]
  exact (hlhs_top ▸ hC f).not_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem.eLpNorm_lt_top)

end RealWitnesses

end MeasureTheory
