/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Complex Cauchy Transform of Finite and Signed Borel Measures on `ℂ`

This module develops the Cauchy transform
`C^μ(z) = ∫ y, (z - y)⁻¹ ∂μ = -resolventTransform μ z`
for finite positive and signed Borel measures on `ℂ`: algebraic identities, bridging to
`PaperLib.ProbabilityTheory.cauchyTransform`, holomorphy and differentiation off the support,
Laurent moment series expansions and cobounded asymptotics at infinity, Hahn–Banach convex-hull
nonvanishing, uniform modulus bounds on exterior disks for probability measures, and the Jordan
decomposition extension to finite signed measures.

## Main declarations

* `MeasureTheory.complexCauchyTransform`, `MeasureTheory.complexMoment`,
  `MeasureTheory.complexCauchyTransform_map_ofReal`: Cauchy transform, complex moments, and
  pushforward bridge to `PaperLib.ProbabilityTheory.cauchyTransform`.
* `MeasureTheory.analyticOnNhd_complexCauchyTransform`,
  `MeasureTheory.differentiableOn_complexCauchyTransform`,
  `MeasureTheory.hasDerivAt_complexCauchyTransform`, `MeasureTheory.deriv_complexCauchyTransform`:
  complex analyticity and derivative off `μ.support`.
* `MeasureTheory.hasSum_complexCauchyTransform`,
  `MeasureTheory.tendsto_mul_complexCauchyTransform_cobounded`: Laurent moment expansion on
  `‖z‖ > r` and total-mass asymptotic `z * C^μ(z) → μ(ℂ)` as `‖z‖ → ∞`.
* `MeasureTheory.complexCauchyTransform_ne_zero_of_convex`: nonvanishing of `C^μ(z)` outside any
  compact `ℝ`-convex set containing `μ.support` for nonzero finite measures.
* `MeasureTheory.two_div_nine_lt_sub_div_add_sq`,
  `MeasureTheory.le_norm_mul_complexCauchyTransform`,
  `MeasureTheory.norm_mul_complexCauchyTransform_le`,
  `MeasureTheory.le_norm_sq_mul_deriv_complexCauchyTransform`,
  `MeasureTheory.norm_sq_mul_deriv_complexCauchyTransform_le`,
  `MeasureTheory.norm_sq_mul_deriv_complexCauchyTransform_lt_four`: uniform exterior-disk bounds
  for compactly supported probability measures.
* `MeasureTheory.SignedMeasure.cauchyTransform`, `SignedMeasure.analyticOnNhd_cauchyTransform`,
  `SignedMeasure.hasDerivAt_cauchyTransform`, `SignedMeasure.deriv_cauchyTransform`,
  `SignedMeasure.hasSum_cauchyTransform`, `SignedMeasure.cauchyTransform_ne_zero_of_norm_gt`:
  signed-measure extension via Jordan decomposition and exterior-disk nonvanishing.

## References

* Ali Nassar, *Rational Probes of Spectral Geometry in Hermitian Matrix Models*,
  arXiv:2609.32497 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Definition, basic algebraic identities, and moments -/

/-- The Cauchy transform of a Borel measure `μ` on `ℂ`,
`C^μ(z) = ∫ y, (z - y)⁻¹ ∂μ = -resolventTransform μ z`. -/
def complexCauchyTransform (μ : Measure ℂ) (z : ℂ) : ℂ :=
  -resolventTransform μ z

/-- Definitional unfolding of `complexCauchyTransform`. -/
theorem complexCauchyTransform_def (μ : Measure ℂ) (z : ℂ) :
    complexCauchyTransform μ z = -resolventTransform μ z := by
  rw [complexCauchyTransform]

/-- Integral representation `C^μ(z) = ∫ y, (z - y)⁻¹ ∂μ`. -/
theorem complexCauchyTransform_eq_integral (μ : Measure ℂ) (z : ℂ) :
    complexCauchyTransform μ z = ∫ y, (z - y)⁻¹ ∂μ := by
  rw [complexCauchyTransform_def, resolventTransform_apply, ← integral_neg]
  congr 1; ext y
  rw [resolvent, Ring.inverse_eq_inv', Algebra.algebraMap_self, RingHom.id_apply, ← inv_neg,
    neg_sub]

/-- The Cauchy transform of the zero measure vanishes identically. -/
@[simp, grind =]
theorem complexCauchyTransform_zero (z : ℂ) :
    complexCauchyTransform (0 : Measure ℂ) z = 0 := by
  simp [complexCauchyTransform_def]

/-- For a finite measure `μ` on `ℂ` and `z ∉ μ.support`, the kernel `y ↦ (z - y)⁻¹` is
`μ`-integrable. -/
theorem integrable_inv_sub_of_notMem_support {μ : Measure ℂ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∉ μ.support) :
    Integrable (fun y : ℂ ↦ (z - y)⁻¹) μ := by
  refine (integrable_resolvent (by simpa using hz)).neg.congr (ae_of_all _ fun y ↦ ?_)
  simp [resolvent, Ring.inverse_eq_inv', ← inv_neg, neg_sub]

/-- Additivity of `complexCauchyTransform` when the Cauchy kernel is integrable for both
measures. -/
theorem complexCauchyTransform_add_of_integrable {μ ν : Measure ℂ} {z : ℂ}
    (hμ : Integrable (fun y : ℂ ↦ (z - y)⁻¹) μ)
    (hν : Integrable (fun y : ℂ ↦ (z - y)⁻¹) ν) :
    complexCauchyTransform (μ + ν) z =
      complexCauchyTransform μ z + complexCauchyTransform ν z := by
  simp_rw [complexCauchyTransform_eq_integral]
  exact integral_add_measure hμ hν

/-- Additivity of `complexCauchyTransform` for finite measures away from their supports. -/
theorem complexCauchyTransform_add {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hzμ : z ∉ μ.support) (hzν : z ∉ ν.support) :
    complexCauchyTransform (μ + ν) z =
      complexCauchyTransform μ z + complexCauchyTransform ν z :=
  complexCauchyTransform_add_of_integrable (integrable_inv_sub_of_notMem_support hzμ)
    (integrable_inv_sub_of_notMem_support hzν)

/-- Scaling of `complexCauchyTransform` under `ℝ≥0∞`-scalar multiplication of measures. -/
@[simp, grind =]
theorem complexCauchyTransform_smul (c : ℝ≥0∞) (μ : Measure ℂ) (z : ℂ) :
    complexCauchyTransform (c • μ) z = (c.toReal : ℂ) * complexCauchyTransform μ z := by
  rw [complexCauchyTransform_eq_integral, complexCauchyTransform_eq_integral,
    integral_smul_measure, Complex.real_smul]

/-- Scaling of `complexCauchyTransform` under `ℝ≥0`-scalar multiplication of measures. -/
@[simp, grind =]
theorem complexCauchyTransform_smul_nnreal (c : ℝ≥0) (μ : Measure ℂ) (z : ℂ) :
    complexCauchyTransform (c • μ) z = (c : ℂ) * complexCauchyTransform μ z := by
  simpa using complexCauchyTransform_smul (c : ℝ≥0∞) μ z

/-- Cauchy transform of a Dirac point mass `δ_a` on `ℂ`. -/
@[simp, grind =]
theorem complexCauchyTransform_dirac (a z : ℂ) :
    complexCauchyTransform (Measure.dirac a) z = (z - a)⁻¹ := by
  rw [complexCauchyTransform_eq_integral, integral_dirac]

/-- Bridging identity between `MeasureTheory.complexCauchyTransform` on `ℂ` and
`PaperLib.ProbabilityTheory.cauchyTransform` on `ℝ` via pushforward along `Complex.ofReal`. -/
@[simp, grind =]
theorem complexCauchyTransform_map_ofReal (μ : Measure ℝ) (z : ℂ) :
    complexCauchyTransform (μ.map Complex.ofReal) z =
      PaperLib.ProbabilityTheory.cauchyTransform μ z := by
  rw [complexCauchyTransform_eq_integral, PaperLib.ProbabilityTheory.cauchyTransform_eq_integral,
    integral_map Complex.measurable_ofReal.aemeasurable (by fun_prop)]

/-- The `k`-th complex moment `∫ y, y ^ k ∂μ` of a Borel measure `μ` on `ℂ`. -/
def complexMoment (μ : Measure ℂ) (k : ℕ) : ℂ :=
  ∫ y, y ^ k ∂μ

/-- Definitional unfolding of `complexMoment`. -/
theorem complexMoment_def (μ : Measure ℂ) (k : ℕ) :
    complexMoment μ k = ∫ y, y ^ k ∂μ := by
  rw [complexMoment]

/-- All complex moments of the zero measure vanish. -/
@[simp, grind =]
theorem complexMoment_zero (k : ℕ) :
    complexMoment (0 : Measure ℂ) k = 0 := by
  simp [complexMoment_def]

/-- The `k`-th complex moment of a Dirac point mass `δ_a` on `ℂ` is `a ^ k`. -/
@[simp, grind =]
theorem complexMoment_dirac (a : ℂ) (k : ℕ) :
    complexMoment (Measure.dirac a) k = a ^ k := by
  simp [complexMoment_def]

/-- The zeroth complex moment equals the total mass `μ(ℂ)` as a complex number. -/
theorem complexMoment_zero_right (μ : Measure ℂ) :
    complexMoment μ 0 = (μ.real Set.univ : ℂ) := by
  simp [complexMoment_def, Complex.real_smul]

/-! ### Analyticity and derivative off the support -/

/-- For a finite measure `μ` on `ℂ` and `z ∉ μ.support`, `complexCauchyTransform μ` has
complex derivative `-∫ y, ((z - y) ^ 2)⁻¹ ∂μ` at `z`. -/
theorem hasDerivAt_complexCauchyTransform {μ : Measure ℂ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∉ μ.support) :
    HasDerivAt (complexCauchyTransform μ) (-∫ y, ((z - y) ^ 2)⁻¹ ∂μ) z := by
  have hd := (hasDerivAt_resolventTransform (μ := μ) z (by simpa using hz)).neg
  have hfun : -resolventTransform μ = complexCauchyTransform μ :=
    funext fun w ↦ (complexCauchyTransform_def μ w).symm
  rw [hfun] at hd
  convert hd using 2
  congr 1; funext y
  rw [resolvent, Ring.inverse_eq_inv', Algebra.algebraMap_self, RingHom.id_apply, inv_pow]
  ring

/-- Formula for the complex derivative of `complexCauchyTransform μ` off `μ.support`. -/
theorem deriv_complexCauchyTransform {μ : Measure ℂ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∉ μ.support) :
    deriv (complexCauchyTransform μ) z = -∫ y, ((z - y) ^ 2)⁻¹ ∂μ :=
  (hasDerivAt_complexCauchyTransform hz).deriv

/-- For a finite measure `μ` on `ℂ`, `complexCauchyTransform μ` is complex differentiable on
`(μ.support)ᶜ`. -/
theorem differentiableOn_complexCauchyTransform (μ : Measure ℂ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (complexCauchyTransform μ) (μ.support)ᶜ :=
  fun _ hz ↦ (hasDerivAt_complexCauchyTransform hz).differentiableAt.differentiableWithinAt

/-- For a finite measure `μ` on `ℂ`, `complexCauchyTransform μ` is complex analytic on every
neighborhood in `(μ.support)ᶜ`. -/
theorem analyticOnNhd_complexCauchyTransform (μ : Measure ℂ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (complexCauchyTransform μ) (μ.support)ᶜ :=
  (analyticOnNhd_iff_differentiableOn Measure.isOpen_compl_support).2
    (differentiableOn_complexCauchyTransform μ)

/-! ### Laurent moment series expansion and cobounded asymptotic at infinity -/

private lemma hasSum_pow_div_pow_succ {y z : ℂ} (hyz : ‖y‖ < ‖z‖) :
    HasSum (fun k : ℕ ↦ y ^ k / z ^ (k + 1)) (z - y)⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg y).trans_lt hyz)
  have hratio : ‖y / z‖ < 1 := by
    rw [norm_div, div_lt_one ((norm_nonneg y).trans_lt hyz)]; exact hyz
  have hgeom := (hasSum_geometric_of_norm_lt_one hratio).mul_left z⁻¹
  have hsum_eq : (fun k : ℕ ↦ z⁻¹ * (y / z) ^ k) = fun k : ℕ ↦ y ^ k / z ^ (k + 1) := by
    ext k; rw [div_pow, pow_succ]; ring
  have hval_eq : z⁻¹ * (1 - y / z)⁻¹ = (z - y)⁻¹ := by
    rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hz0]
  rwa [hsum_eq, hval_eq] at hgeom

/-- **Laurent (moment) series expansion at infinity.**
If `μ` is a finite measure on `ℂ` with `μ.support ⊆ Metric.closedBall 0 r`, then for every
`z : ℂ` with `r < ‖z‖`,
`complexCauchyTransform μ z = ∑' k : ℕ, complexMoment μ k / z ^ (k + 1)`. -/
theorem hasSum_complexCauchyTransform {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) {z : ℂ} (hz : r < ‖z‖) :
    HasSum (fun k : ℕ ↦ complexMoment μ k / z ^ (k + 1)) (complexCauchyTransform μ z) := by
  by_cases hμ : μ = 0
  · subst hμ; simp [hasSum_zero]
  obtain ⟨y₀, hy₀⟩ := Measure.nonempty_support hμ
  have hr0 : 0 ≤ r := (norm_nonneg y₀).trans (mem_closedBall_zero_iff.1 (hsupp hy₀))
  have hz_pos : 0 < ‖z‖ := hr0.trans_lt hz
  have hbound_sum : Summable (fun k : ℕ ↦ (r / ‖z‖) ^ k * ‖z‖⁻¹) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hz_pos.le) ((div_lt_one hz_pos).2 hz)).mul_right
      ‖z‖⁻¹
  have hint_eq : ∀ k : ℕ, complexMoment μ k / z ^ (k + 1) = ∫ y, y ^ k / z ^ (k + 1) ∂μ :=
    fun k ↦ by rw [complexMoment_def, integral_div]
  simp_rw [hint_eq]
  rw [complexCauchyTransform_eq_integral]
  refine hasSum_integral_of_dominated_convergence (fun k _ ↦ (r / ‖z‖) ^ k * ‖z‖⁻¹)
    (fun k ↦ by fun_prop) (fun k ↦ ?_) (ae_of_all _ fun _ ↦ hbound_sum)
    (integrable_const _) ?_
  · filter_upwards [Measure.support_mem_ae] with y hy
    have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
    rw [norm_div, norm_pow, norm_pow, pow_succ, div_mul_eq_div_div, div_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hyr k) (by positivity))
      (by positivity)
  · filter_upwards [Measure.support_mem_ae] with y hy
    exact hasSum_pow_div_pow_succ ((mem_closedBall_zero_iff.1 (hsupp hy)).trans_lt hz)

private lemma mul_complexCauchyTransform_eq_add_integral {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) {z : ℂ} (hz : r < ‖z‖) :
    z * complexCauchyTransform μ z = (μ.real Set.univ : ℂ) + ∫ y, y * (z - y)⁻¹ ∂μ := by
  have hz_notMem : z ∉ μ.support := fun h ↦ hz.not_ge (mem_closedBall_zero_iff.1 (hsupp h))
  have hint1 : Integrable (fun _ : ℂ ↦ (1 : ℂ)) μ := integrable_const 1
  have hpt : ∀ᵐ y ∂μ, z * (z - y)⁻¹ = 1 + y * (z - y)⁻¹ := by
    filter_upwards [Measure.support_mem_ae] with y hy
    have hzy : z - y ≠ 0 := sub_ne_zero.2 fun h ↦ hz_notMem (h ▸ hy)
    field_simp [hzy]; ring
  have hint2 : Integrable (fun y : ℂ ↦ y * (z - y)⁻¹) μ := by
    refine ((integrable_inv_sub_of_notMem_support hz_notMem).const_mul z).sub hint1 |>.congr ?_
    filter_upwards [hpt] with y hy
    simp only [Pi.sub_apply]; rw [hy, add_sub_cancel_left]
  rw [complexCauchyTransform_eq_integral, ← integral_const_mul, integral_congr_ae hpt,
    integral_add hint1 hint2]
  simp [Complex.real_smul]

private lemma norm_integral_mul_inv_sub_le {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    {z : ℂ} (hz : r < ‖z‖) :
    ‖∫ y, y * (z - y)⁻¹ ∂μ‖ ≤ (r / (‖z‖ - r)) * μ.real Set.univ := by
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [Measure.support_mem_ae] with y hy
  have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
  have hzy_ge : ‖z‖ - r ≤ ‖z - y‖ :=
    (by linarith : ‖z‖ - r ≤ ‖z‖ - ‖y‖).trans (norm_sub_norm_le z y)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  exact div_le_div₀ hr0 hyr (sub_pos.2 hz) hzy_ge

/-- Quantitative error bound for `z * complexCauchyTransform μ z - μ(ℂ)` on `‖z‖ > r` when
`μ.support ⊆ Metric.closedBall 0 r`. -/
theorem norm_mul_complexCauchyTransform_sub_le {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    {z : ℂ} (hz : r < ‖z‖) :
    ‖z * complexCauchyTransform μ z - (μ.real Set.univ : ℂ)‖ ≤
      (r / (‖z‖ - r)) * μ.real Set.univ := by
  rw [mul_complexCauchyTransform_eq_add_integral hsupp hz, add_sub_cancel_left]
  exact norm_integral_mul_inv_sub_le hr0 hsupp hz

/-- For any finite measure `μ` supported in `Metric.closedBall 0 r`,
`z * complexCauchyTransform μ z → μ(ℂ)` as `‖z‖ → ∞` (`cobounded ℂ`). -/
theorem tendsto_mul_complexCauchyTransform_cobounded_of_subset_closedBall
    {μ : Measure ℂ} [IsFiniteMeasure μ] {r : ℝ}
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) :
    Tendsto (fun z : ℂ ↦ z * complexCauchyTransform μ z)
      (cobounded ℂ) (𝓝 (μ.real Set.univ : ℂ)) := by
  set r' := max r 0
  have hsupp' : μ.support ⊆ Metric.closedBall 0 r' :=
    hsupp.trans (closedBall_subset_closedBall (le_max_left r 0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun z : ℂ ↦ (r' / (‖z‖ - r')) * μ.real Set.univ)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop r'] with z hz
    exact norm_mul_complexCauchyTransform_sub_le (le_max_right r 0) hsupp' hz
  · have hsub_top : Tendsto (fun z : ℂ ↦ ‖z‖ - r') (cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds.div_atTop hsub_top).mul_const (μ.real Set.univ)

/-- For any compactly supported finite measure `μ` on `ℂ`,
`z * complexCauchyTransform μ z → μ(ℂ)` as `‖z‖ → ∞` (`cobounded ℂ`). -/
theorem tendsto_mul_complexCauchyTransform_cobounded (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) :
    Tendsto (fun z : ℂ ↦ z * complexCauchyTransform μ z)
      (cobounded ℂ) (𝓝 (μ.real Set.univ : ℂ)) := by
  obtain ⟨r, _, hr⟩ := hsupp.isBounded.subset_closedBall_lt 0 0
  exact tendsto_mul_complexCauchyTransform_cobounded_of_subset_closedBall hr

/-! ### Convex-hull nonvanishing (Gauss–Lucas / Hahn–Banach) -/

/-- **Convex-hull nonvanishing of the Cauchy transform.**
If `μ` is a nonzero finite measure on `ℂ` whose support is contained in a compact `ℝ`-convex
set `S ⊆ ℂ`, then `complexCauchyTransform μ z ≠ 0` for every `z ∉ S`. -/
theorem complexCauchyTransform_ne_zero_of_convex {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {S : Set ℂ} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hsupp : μ.support ⊆ S) {z : ℂ} (hz : z ∉ S) :
    complexCauchyTransform μ z ≠ 0 := by
  obtain ⟨f, u, hfz, hfS⟩ := geometric_hahn_banach_point_closed hS_conv hS_comp.isClosed hz
  set α : ℂ := ⟨f 1, -f I⟩
  have hf_eq (w : ℂ) : f w = (α * w).re := by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [α, mul_re]; ring
  obtain ⟨M, hM_pos, hM⟩ :=
    (hS_comp.image (continuous_const.sub continuous_id)).isBounded.subset_closedBall_lt 0 0
  set δ : ℝ := u - f z
  have hδ_pos : 0 < δ := sub_pos.2 hfz
  have hint_prod : Integrable (fun y : ℂ ↦ starRingEnd ℂ α * (z - y)⁻¹) μ :=
    (integrable_inv_sub_of_notMem_support fun h ↦ hz (hsupp h)).const_mul (starRingEnd ℂ α)
  have hre_bound : ∀ y ∈ S, (starRingEnd ℂ α * (z - y)⁻¹).re ≤ -δ / M ^ 2 := by
    intro y hy
    have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz (h ▸ hy))
    have hzy_sq_le : ‖z - y‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ hzy_pos.le (mem_closedBall_zero_iff.1 (hM ⟨y, hy, rfl⟩)) 2
    have hf_zy : f (z - y) < -δ := by rw [map_sub]; linarith [hfS y hy]
    have hinv_eq : (starRingEnd ℂ α * (z - y)⁻¹).re = f (z - y) / ‖z - y‖ ^ 2 := by
      rw [Complex.inv_def, ← mul_assoc, ← map_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re, ← hf_eq,
        Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    rw [hinv_eq]
    have hneg_lt : f (z - y) / ‖z - y‖ ^ 2 < -δ / ‖z - y‖ ^ 2 :=
      div_lt_div_of_pos_right hf_zy (sq_pos_of_pos hzy_pos)
    have hdiv_le : -δ / ‖z - y‖ ^ 2 ≤ -δ / M ^ 2 := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hδ_pos.le (sq_pos_of_pos hzy_pos) hzy_sq_le
    exact hneg_lt.le.trans hdiv_le
  have hint_mono :
      ∫ y, (starRingEnd ℂ α * (z - y)⁻¹).re ∂μ ≤ ∫ _ : ℂ, -δ / M ^ 2 ∂μ := by
    refine integral_mono_ae hint_prod.re (integrable_const (-δ / M ^ 2)) ?_
    filter_upwards [Measure.support_mem_ae] with y hy
    exact hre_bound y (hsupp hy)
  have hre_prod : (starRingEnd ℂ α * complexCauchyTransform μ z).re ≤
      (-δ / M ^ 2) * μ.real Set.univ := by
    rw [complexCauchyTransform_eq_integral, ← integral_const_mul,
      ← RCLike.re_eq_complex_re, ← integral_re hint_prod]
    simpa [integral_const, smul_eq_mul, mul_comm] using hint_mono
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.2 hμ).ne' (measure_ne_top μ Set.univ)
  have hrhs_neg : (-δ / M ^ 2) * μ.real Set.univ < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (neg_neg_of_pos hδ_pos) (sq_pos_of_pos hM_pos)) hμ_pos
  intro hzero
  have hre_zero : (starRingEnd ℂ α * complexCauchyTransform μ z).re = 0 := by simp [hzero]
  linarith

/-! ### Uniform exterior-disk bounds for compactly supported probability measures -/

/-- Pure real inequality: for `0 < r` and `2 * r < R`,
`2 / 9 < (1 - r / R) / (1 + r / R) ^ 2`. -/
theorem two_div_nine_lt_sub_div_add_sq {r R : ℝ} (hr : 0 < r) (hR : 2 * r < R) :
    2 / 9 < (1 - r / R) / (1 + r / R) ^ 2 := by
  have hR_pos : 0 < R := by linarith
  set t := r / R
  have ht_pos : 0 < t := div_pos hr hR_pos
  have ht_half : t < 1 / 2 := (div_lt_div_iff₀ hR_pos two_pos).2 (by linarith)
  rw [lt_div_iff₀ (by positivity)]
  have hpoly : 0 < (1 - 2 * t) * (7 + t) := mul_pos (by linarith) (by linarith)
  linarith

/-- Pure real inequality: for `0 < r` and `2 * r < R`, `1 / (1 - r / R) ^ 2 < 4`. -/
theorem one_div_one_sub_sq_lt_four {r R : ℝ} (hr : 0 < r) (hR : 2 * r < R) :
    1 / (1 - r / R) ^ 2 < 4 := by
  have hR_pos : 0 < R := by linarith
  set t := r / R
  have ht_half : t < 1 / 2 := (div_lt_div_iff₀ hR_pos two_pos).2 (by linarith)
  rw [div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - t))]
  have hpoly : 0 < (1 - 2 * t) * (3 - 2 * t) := mul_pos (by linarith) (by linarith)
  linarith

private lemma integrable_sq_inv_sub_of_notMem_support {μ : Measure ℂ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∉ μ.support) :
    Integrable (fun y : ℂ ↦ ((z - y) ^ 2)⁻¹) μ := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  obtain ⟨y₀, hy₀⟩ := Measure.nonempty_support hμ
  have hdist_pos : 0 < Metric.infDist z μ.support :=
    (Measure.isClosed_support.notMem_iff_infDist_pos ⟨y₀, hy₀⟩).1 hz
  refine Integrable.of_bound (by fun_prop) ((Metric.infDist z μ.support)⁻¹ ^ 2) ?_
  filter_upwards [Measure.support_mem_ae] with y hy
  rw [norm_inv, norm_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) (inv_anti₀ hdist_pos ?_) 2
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hy

private lemma one_sub_div_ne_zero {y z : ℂ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hyr : ‖y‖ ≤ r) (hR : r < R) (hz : R ≤ ‖z‖) :
    1 - y / z ≠ 0 := by
  have hR_pos : 0 < R := hr0.trans_lt hR
  have hw_lt : ‖y / z‖ < 1 := by
    rw [norm_div]
    exact (div_le_div₀ hr0 hyr hR_pos hz).trans_lt ((div_lt_one hR_pos).2 hR)
  exact sub_ne_zero.2 fun h ↦ by rw [← h, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt

private lemma norm_one_sub_div_le {y z : ℂ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hyr : ‖y‖ ≤ r) (hR_pos : 0 < R) (hz : R ≤ ‖z‖) :
    ‖1 - y / z‖ ≤ 1 + r / R := by
  have hw_le : ‖y / z‖ ≤ r / R := by rw [norm_div]; exact div_le_div₀ hr0 hyr hR_pos hz
  calc ‖1 - y / z‖ ≤ ‖(1 : ℂ)‖ + ‖y / z‖ := norm_sub_le 1 (y / z)
    _ = 1 + ‖y / z‖ := by rw [norm_one]
    _ ≤ 1 + r / R := by linarith

/-- Uniform lower bound on `‖z * complexCauchyTransform μ z‖` for a compactly supported
probability measure: if `0 < r`, `μ.support ⊆ Metric.closedBall 0 r`, `2 * r < R`, and
`R ≤ ‖z‖`, then `(1 - r / R) / (1 + r / R) ^ 2 ≤ ‖z * complexCauchyTransform μ z‖`. -/
theorem le_norm_mul_complexCauchyTransform {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {r R : ℝ} (hr : 0 < r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : 2 * r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    (1 - r / R) / (1 + r / R) ^ 2 ≤ ‖z * complexCauchyTransform μ z‖ := by
  have hR_pos : 0 < R := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR_pos.trans_le hz)
  have hz_notMem : z ∉ μ.support := fun h ↦ by
    have := mem_closedBall_zero_iff.1 (hsupp h); linarith
  have hint : Integrable (fun y : ℂ ↦ z * (z - y)⁻¹) μ :=
    (integrable_inv_sub_of_notMem_support hz_notMem).const_mul z
  have hpoint : ∀ y ∈ μ.support, (1 - r / R) / (1 + r / R) ^ 2 ≤ (z * (z - y)⁻¹).re := by
    intro y hy
    have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
    have hzy_ne : z - y ≠ 0 := sub_ne_zero.2 fun h ↦ hz_notMem (h ▸ hy)
    have h1w_pos : 0 < ‖1 - y / z‖ :=
      norm_pos_iff.2 (one_sub_div_ne_zero hr.le hyr (by linarith) hz)
    have h1w_le : ‖1 - y / z‖ ≤ 1 + r / R := norm_one_sub_div_le hr.le hyr hR_pos hz
    have hw_le : ‖y / z‖ ≤ r / R := by rw [norm_div]; exact div_le_div₀ hr.le hyr hR_pos hz
    have hre_ge : 1 - r / R ≤ (1 - y / z).re := by
      have : (y / z).re ≤ r / R := (Complex.re_le_norm _).trans hw_le
      simp only [sub_re, one_re]; linarith
    have hzw_eq : z * (z - y)⁻¹ = (1 - y / z)⁻¹ := by field_simp [hz0, hzy_ne]
    have hsub_nn : 0 ≤ 1 - r / R := by rw [sub_nonneg, div_le_one hR_pos]; linarith
    rw [hzw_eq, Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div₀ (hsub_nn.trans hre_ge) hre_ge (sq_pos_of_pos h1w_pos)
      (pow_le_pow_left₀ h1w_pos.le h1w_le 2)
  have hint_mono :
      ∫ _ : ℂ, (1 - r / R) / (1 + r / R) ^ 2 ∂μ ≤ ∫ y, (z * (z - y)⁻¹).re ∂μ := by
    refine integral_mono_ae (integrable_const _) hint.re ?_
    filter_upwards [Measure.support_mem_ae] with y hy
    exact hpoint y hy
  have hre_le : (1 - r / R) / (1 + r / R) ^ 2 ≤ (z * complexCauchyTransform μ z).re := by
    rw [complexCauchyTransform_eq_integral, ← integral_const_mul,
      ← RCLike.re_eq_complex_re, ← integral_re hint]
    simpa [integral_const, probReal_univ, one_smul] using hint_mono
  exact hre_le.trans (Complex.re_le_norm _)

/-- Strict numerical lower bound `2 / 9 < ‖z * complexCauchyTransform μ z‖` for a compactly
supported probability measure when `0 < r`, `μ.support ⊆ Metric.closedBall 0 r`, `2 * r < R`,
and `R ≤ ‖z‖`. -/
theorem two_div_nine_lt_norm_mul_complexCauchyTransform {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {r R : ℝ} (hr : 0 < r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : 2 * r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    2 / 9 < ‖z * complexCauchyTransform μ z‖ :=
  (two_div_nine_lt_sub_div_add_sq hr hR).trans_le
    (le_norm_mul_complexCauchyTransform hr hsupp hR hz)

/-- Uniform upper bound on `‖z * complexCauchyTransform μ z‖` for a compactly supported
probability measure: if `0 < r`, `μ.support ⊆ Metric.closedBall 0 r`, `2 * r < R`, and
`R ≤ ‖z‖`, then `‖z * complexCauchyTransform μ z‖ ≤ R / (R - r)`. -/
theorem norm_mul_complexCauchyTransform_le {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {r R : ℝ} (hr : 0 < r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : 2 * r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖z * complexCauchyTransform μ z‖ ≤ R / (R - r) := by
  have hRr_pos : 0 < R - r := by linarith
  have h1 := norm_mul_complexCauchyTransform_sub_le hr.le hsupp (by linarith : r < ‖z‖)
  rw [probReal_univ, Complex.ofReal_one, mul_one] at h1
  have hnorm_le : ‖z * complexCauchyTransform μ z‖ ≤ 1 + r / (‖z‖ - r) := by
    calc ‖z * complexCauchyTransform μ z‖
        = ‖(z * complexCauchyTransform μ z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z * complexCauchyTransform μ z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ r / (‖z‖ - r) + 1 := by simpa using h1
      _ = 1 + r / (‖z‖ - r) := add_comm _ _
  have hdiv_le : r / (‖z‖ - r) ≤ r / (R - r) :=
    div_le_div_of_nonneg_left hr.le hRr_pos (by linarith)
  have hrhs_eq : 1 + r / (R - r) = R / (R - r) := by field_simp [hRr_pos.ne']; ring
  linarith

/-- Uniform lower bound on `‖z ^ 2 * deriv (complexCauchyTransform μ) z‖` for a compactly
supported probability measure: if `0 < r`, `μ.support ⊆ Metric.closedBall 0 r`, `2 * r < R`,
and `R ≤ ‖z‖`, then
`(1 - 2 * r / R) / (1 + r / R) ^ 4 ≤ ‖z ^ 2 * deriv (complexCauchyTransform μ) z‖`. -/
theorem le_norm_sq_mul_deriv_complexCauchyTransform {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {r R : ℝ} (hr : 0 < r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : 2 * r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    (1 - 2 * r / R) / (1 + r / R) ^ 4 ≤ ‖z ^ 2 * deriv (complexCauchyTransform μ) z‖ := by
  have hR_pos : 0 < R := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR_pos.trans_le hz)
  have hz_notMem : z ∉ μ.support := fun h ↦ by
    have := mem_closedBall_zero_iff.1 (hsupp h); linarith
  have hint : Integrable (fun y : ℂ ↦ z ^ 2 * ((z - y) ^ 2)⁻¹) μ :=
    (integrable_sq_inv_sub_of_notMem_support hz_notMem).const_mul (z ^ 2)
  have h12_nn : 0 ≤ 1 - 2 * r / R := by rw [sub_nonneg, div_le_one hR_pos]; exact hR.le
  have hpoint : ∀ y ∈ μ.support,
      (1 - 2 * r / R) / (1 + r / R) ^ 4 ≤ (z ^ 2 * ((z - y) ^ 2)⁻¹).re := by
    intro y hy
    have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
    have hzy_ne : z - y ≠ 0 := sub_ne_zero.2 fun h ↦ hz_notMem (h ▸ hy)
    have h1w_pos : 0 < ‖1 - y / z‖ :=
      norm_pos_iff.2 (one_sub_div_ne_zero hr.le hyr (by linarith) hz)
    have h1w_le : ‖1 - y / z‖ ≤ 1 + r / R := norm_one_sub_div_le hr.le hyr hR_pos hz
    have hw_le : ‖y / z‖ ≤ r / R := by rw [norm_div]; exact div_le_div₀ hr.le hyr hR_pos hz
    have hre_ge : 1 - 2 * r / R ≤ ((1 - y / z) ^ 2).re := by
      have hw_re : (y / z).re ≤ r / R := (Complex.re_le_norm _).trans hw_le
      have hw_im_sq : (y / z).im ^ 2 ≤ (r / R) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_im_le_norm _).trans hw_le) 2
      have h1w_re_sq : (1 - r / R) ^ 2 ≤ (1 - (y / z).re) ^ 2 :=
        pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hR_pos]; linarith) (by linarith) 2
      have hsq_re : ((1 - y / z) ^ 2).re = (1 - (y / z).re) ^ 2 - (y / z).im ^ 2 := by
        rw [sq, mul_re]; simp only [sub_re, one_re, sub_im, one_im, zero_sub]; ring
      rw [hsq_re]
      linarith [show (1 - r / R) ^ 2 - (r / R) ^ 2 = 1 - 2 * r / R by ring]
    have hzw_eq : z ^ 2 * ((z - y) ^ 2)⁻¹ = ((1 - y / z) ^ 2)⁻¹ := by field_simp [hz0, hzy_ne]
    have hnsq_eq : Complex.normSq ((1 - y / z) ^ 2) = ‖1 - y / z‖ ^ 4 := by
      rw [Complex.normSq_eq_norm_sq, norm_pow]; ring
    rw [hzw_eq, Complex.inv_re, hnsq_eq]
    exact div_le_div₀ (h12_nn.trans hre_ge) hre_ge (pow_pos h1w_pos 4)
      (pow_le_pow_left₀ h1w_pos.le h1w_le 4)
  have hint_mono : ∫ _ : ℂ, (1 - 2 * r / R) / (1 + r / R) ^ 4 ∂μ ≤
      ∫ y, (z ^ 2 * ((z - y) ^ 2)⁻¹).re ∂μ := by
    refine integral_mono_ae (integrable_const _) hint.re ?_
    filter_upwards [Measure.support_mem_ae] with y hy
    exact hpoint y hy
  have hre_le : (1 - 2 * r / R) / (1 + r / R) ^ 4 ≤
      (∫ y, z ^ 2 * ((z - y) ^ 2)⁻¹ ∂μ).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    simpa [integral_const, probReal_univ, one_smul] using hint_mono
  rw [deriv_complexCauchyTransform hz_notMem, mul_neg, ← integral_const_mul, norm_neg]
  exact hre_le.trans (Complex.re_le_norm _)

/-- Uniform upper bound on `‖z ^ 2 * deriv (complexCauchyTransform μ) z‖` for a compactly
supported probability measure: if `0 < r`, `μ.support ⊆ Metric.closedBall 0 r`, `2 * r < R`,
and `R ≤ ‖z‖`, then
`‖z ^ 2 * deriv (complexCauchyTransform μ) z‖ ≤ 1 / (1 - r / R) ^ 2`. -/
theorem norm_sq_mul_deriv_complexCauchyTransform_le {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {r R : ℝ} (hr : 0 < r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : 2 * r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖z ^ 2 * deriv (complexCauchyTransform μ) z‖ ≤ 1 / (1 - r / R) ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hRr_pos : 0 < R - r := by linarith
  have hzr_pos : 0 < ‖z‖ - r := by linarith
  have hz_notMem : z ∉ μ.support := fun h ↦ by
    have := mem_closedBall_zero_iff.1 (hsupp h); linarith
  rw [deriv_complexCauchyTransform hz_notMem, mul_neg, ← integral_const_mul, norm_neg]
  have hbound : ‖∫ y, z ^ 2 * ((z - y) ^ 2)⁻¹ ∂μ‖ ≤
      (1 / (1 - r / R) ^ 2) * μ.real Set.univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [Measure.support_mem_ae] with y hy
    have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
    have hzy_ge : ‖z‖ - r ≤ ‖z - y‖ :=
      (by linarith : ‖z‖ - r ≤ ‖z‖ - ‖y‖).trans (norm_sub_norm_le z y)
    have hratio1 : ‖z‖ / ‖z - y‖ ≤ ‖z‖ / (‖z‖ - r) :=
      div_le_div_of_nonneg_left (norm_nonneg z) hzr_pos hzy_ge
    have hratio2 : ‖z‖ / (‖z‖ - r) ≤ R / (R - r) :=
      (div_le_div_iff₀ hzr_pos hRr_pos).2 (by nlinarith)
    have hratio3 : R / (R - r) = 1 / (1 - r / R) := by field_simp [hR_pos.ne', hRr_pos.ne']
    have hratio_le : ‖z‖ / ‖z - y‖ ≤ 1 / (1 - r / R) :=
      (hratio1.trans hratio2).trans_eq hratio3
    rw [norm_mul, norm_inv, norm_pow, norm_pow, ← div_eq_mul_inv, ← div_pow]
    simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hratio_le 2
  simpa [probReal_univ] using hbound

/-- Strict numerical upper bound `‖z ^ 2 * deriv (complexCauchyTransform μ) z‖ < 4` for a
compactly supported probability measure when `0 < r`, `μ.support ⊆ Metric.closedBall 0 r`,
`2 * r < R`, and `R ≤ ‖z‖`. -/
theorem norm_sq_mul_deriv_complexCauchyTransform_lt_four {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {r R : ℝ} (hr : 0 < r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hR : 2 * r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖z ^ 2 * deriv (complexCauchyTransform μ) z‖ < 4 :=
  (norm_sq_mul_deriv_complexCauchyTransform_le hr hsupp hR hz).trans_lt
    (one_div_one_sub_sq_lt_four hr hR)

/-! ### Cauchy transform of finite signed Borel measures -/

/-- The Cauchy transform of a finite signed Borel measure `s` on `ℂ`, defined via its Jordan
decomposition `s = s⁺ - s⁻`. -/
def SignedMeasure.cauchyTransform (s : SignedMeasure ℂ) (z : ℂ) : ℂ :=
  complexCauchyTransform s.toJordanDecomposition.posPart z -
    complexCauchyTransform s.toJordanDecomposition.negPart z

/-- Definitional unfolding of `SignedMeasure.cauchyTransform`. -/
theorem SignedMeasure.cauchyTransform_def (s : SignedMeasure ℂ) (z : ℂ) :
    s.cauchyTransform z =
      complexCauchyTransform s.toJordanDecomposition.posPart z -
        complexCauchyTransform s.toJordanDecomposition.negPart z := by
  rw [SignedMeasure.cauchyTransform]

private lemma totalVariation_eq_posPart_add_negPart (s : SignedMeasure ℂ) :
    s.totalVariation = s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart :=
  rfl

private lemma notMem_posPart_support {s : SignedMeasure ℂ} {z : ℂ}
    (hz : z ∉ s.totalVariation.support) :
    z ∉ s.toJordanDecomposition.posPart.support :=
  fun h ↦ hz (Measure.support_mono (totalVariation_eq_posPart_add_negPart s ▸
    Measure.le_add_right le_rfl) h)

private lemma notMem_negPart_support {s : SignedMeasure ℂ} {z : ℂ}
    (hz : z ∉ s.totalVariation.support) :
    z ∉ s.toJordanDecomposition.negPart.support :=
  fun h ↦ hz (Measure.support_mono (totalVariation_eq_posPart_add_negPart s ▸
    Measure.le_add_left le_rfl) h)

/-- The Cauchy transform of the zero signed measure vanishes identically. -/
@[simp, grind =]
theorem SignedMeasure.cauchyTransform_zero (z : ℂ) :
    (0 : SignedMeasure ℂ).cauchyTransform z = 0 := by
  simp [SignedMeasure.cauchyTransform_def, SignedMeasure.toJordanDecomposition_zero]

private lemma measure_add_sub_comm {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ + (ν - μ) = ν + (μ - ν) := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition μ ν
  have h1 : (μ - ν).restrict A = 0 := by
    rw [Measure.restrict_sub_eq_restrict_sub_restrict hA.measurableSet]
    exact Measure.sub_eq_zero_of_le hA.le_on
  have h2 : (ν - μ).restrict Aᶜ = 0 := by
    rw [Measure.restrict_sub_eq_restrict_sub_restrict hA.measurableSet.compl]
    exact Measure.sub_eq_zero_of_le hA.ge_on_compl
  have hA_eq : (μ + (ν - μ)).restrict A = (ν + (μ - ν)).restrict A := by
    rw [Measure.restrict_add, Measure.restrict_add, h1, add_zero,
      Measure.restrict_sub_eq_restrict_sub_restrict hA.measurableSet, add_comm,
      Measure.sub_add_cancel_of_le hA.le_on]
  have hAc_eq : (μ + (ν - μ)).restrict Aᶜ = (ν + (μ - ν)).restrict Aᶜ := by
    rw [Measure.restrict_add, Measure.restrict_add, h2, add_zero,
      Measure.restrict_sub_eq_restrict_sub_restrict hA.measurableSet.compl, add_comm,
      Measure.sub_add_cancel_of_le hA.ge_on_compl]
  rw [← Measure.restrict_add_restrict_compl (μ := μ + (ν - μ)) hA.measurableSet,
    ← Measure.restrict_add_restrict_compl (μ := ν + (μ - ν)) hA.measurableSet, hA_eq, hAc_eq]

/-- Cauchy transform of the difference `μ.toSignedMeasure - ν.toSignedMeasure` of two finite
measures away from their supports. -/
theorem SignedMeasure.cauchyTransform_toSignedMeasure_sub
    {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hzμ : z ∉ μ.support) (hzν : z ∉ ν.support) :
    (μ.toSignedMeasure - ν.toSignedMeasure).cauchyTransform z =
      complexCauchyTransform μ z - complexCauchyTransform ν z := by
  rw [SignedMeasure.cauchyTransform_def, Measure.toJordanDecomposition_toSignedMeasure_sub]
  change complexCauchyTransform (μ - ν) z - complexCauchyTransform (ν - μ) z =
    complexCauchyTransform μ z - complexCauchyTransform ν z
  have hzμν : z ∉ (μ - ν).support := fun h ↦ hzμ (Measure.support_mono Measure.sub_le h)
  have hzνμ : z ∉ (ν - μ).support := fun h ↦ hzν (Measure.support_mono Measure.sub_le h)
  have hadd := congrArg (fun τ ↦ complexCauchyTransform τ z)
    (measure_add_sub_comm (μ := μ) (ν := ν))
  rw [complexCauchyTransform_add hzμ hzνμ, complexCauchyTransform_add hzν hzμν] at hadd
  linear_combination -hadd

/-- The Cauchy transform of `μ.toSignedMeasure` coincides with `complexCauchyTransform μ`
everywhere on `ℂ`. -/
@[simp, grind =]
theorem SignedMeasure.cauchyTransform_toSignedMeasure
    (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) :
    μ.toSignedMeasure.cauchyTransform z = complexCauchyTransform μ z := by
  have hsub : μ.toSignedMeasure = μ.toSignedMeasure - (0 : Measure ℂ).toSignedMeasure := by simp
  rw [hsub, SignedMeasure.cauchyTransform_def, Measure.toJordanDecomposition_toSignedMeasure_sub]
  change complexCauchyTransform (μ - 0) z - complexCauchyTransform (0 - μ) z =
    complexCauchyTransform μ z
  simp

/-- Additivity of `SignedMeasure.cauchyTransform` away from the total-variation supports. -/
theorem SignedMeasure.cauchyTransform_add {s t : SignedMeasure ℂ} {z : ℂ}
    (hzs : z ∉ s.totalVariation.support) (hzt : z ∉ t.totalVariation.support) :
    (s + t).cauchyTransform z = s.cauchyTransform z + t.cauchyTransform z := by
  set μ₁ := s.toJordanDecomposition.posPart
  set ν₁ := s.toJordanDecomposition.negPart
  set μ₂ := t.toJordanDecomposition.posPart
  set ν₂ := t.toJordanDecomposition.negPart
  have hzμ₁ : z ∉ μ₁.support := notMem_posPart_support hzs
  have hzν₁ : z ∉ ν₁.support := notMem_negPart_support hzs
  have hzμ₂ : z ∉ μ₂.support := notMem_posPart_support hzt
  have hzν₂ : z ∉ ν₂.support := notMem_negPart_support hzt
  have hst_eq : s + t = (μ₁ + μ₂).toSignedMeasure - (ν₁ + ν₂).toSignedMeasure := by
    have hs : s = μ₁.toSignedMeasure - ν₁.toSignedMeasure :=
      s.toSignedMeasure_toJordanDecomposition.symm
    have ht : t = μ₂.toSignedMeasure - ν₂.toSignedMeasure :=
      t.toSignedMeasure_toJordanDecomposition.symm
    conv_lhs => rw [hs, ht]
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    abel
  have hzμ : z ∉ (μ₁ + μ₂).support := by
    rw [Measure.support_add]; exact not_or.2 ⟨hzμ₁, hzμ₂⟩
  have hzν : z ∉ (ν₁ + ν₂).support := by
    rw [Measure.support_add]; exact not_or.2 ⟨hzν₁, hzν₂⟩
  rw [hst_eq, SignedMeasure.cauchyTransform_toSignedMeasure_sub hzμ hzν,
    complexCauchyTransform_add hzμ₁ hzμ₂, complexCauchyTransform_add hzν₁ hzν₂,
    SignedMeasure.cauchyTransform_def s z, SignedMeasure.cauchyTransform_def t z]
  ring

/-- Negation symmetry `(-s).cauchyTransform z = -s.cauchyTransform z`. -/
@[simp, grind =]
theorem SignedMeasure.cauchyTransform_neg (s : SignedMeasure ℂ) (z : ℂ) :
    (-s).cauchyTransform z = -s.cauchyTransform z := by
  rw [SignedMeasure.cauchyTransform_def, SignedMeasure.cauchyTransform_def,
    SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
    JordanDecomposition.neg_negPart]
  ring

/-- Subtraction of `SignedMeasure.cauchyTransform` away from the total-variation supports. -/
theorem SignedMeasure.cauchyTransform_sub {s t : SignedMeasure ℂ} {z : ℂ}
    (hzs : z ∉ s.totalVariation.support) (hzt : z ∉ t.totalVariation.support) :
    (s - t).cauchyTransform z = s.cauchyTransform z - t.cauchyTransform z := by
  rw [sub_eq_add_neg, SignedMeasure.cauchyTransform_add hzs
    (by simpa [SignedMeasure.totalVariation_neg] using hzt),
    SignedMeasure.cauchyTransform_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity `(c • s).cauchyTransform z = (c : ℂ) * s.cauchyTransform z`. -/
@[simp, grind =]
theorem SignedMeasure.cauchyTransform_smul (c : ℝ) (s : SignedMeasure ℂ) (z : ℂ) :
    (c • s).cauchyTransform z = (c : ℂ) * s.cauchyTransform z := by
  rw [SignedMeasure.cauchyTransform_def, SignedMeasure.cauchyTransform_def,
    SignedMeasure.toJordanDecomposition_smul_real]
  by_cases hc : 0 ≤ c
  · rw [JordanDecomposition.real_smul_posPart_nonneg _ c hc,
      JordanDecomposition.real_smul_negPart_nonneg _ c hc,
      complexCauchyTransform_smul_nnreal, complexCauchyTransform_smul_nnreal,
      Real.coe_toNNReal c hc]
    ring
  · have hlt : c < 0 := lt_of_not_ge hc
    rw [JordanDecomposition.real_smul_posPart_neg _ c hlt,
      JordanDecomposition.real_smul_negPart_neg _ c hlt,
      complexCauchyTransform_smul_nnreal, complexCauchyTransform_smul_nnreal,
      Real.coe_toNNReal (-c) (neg_nonneg.2 hlt.le)]
    push_cast; ring

/-- Complex derivative of `SignedMeasure.cauchyTransform` off `s.totalVariation.support`. -/
theorem SignedMeasure.hasDerivAt_cauchyTransform {s : SignedMeasure ℂ}
    {z : ℂ} (hz : z ∉ s.totalVariation.support) :
    HasDerivAt s.cauchyTransform
      (∫ y, ((z - y) ^ 2)⁻¹ ∂s.toJordanDecomposition.negPart -
        ∫ y, ((z - y) ^ 2)⁻¹ ∂s.toJordanDecomposition.posPart) z := by
  have hd := (hasDerivAt_complexCauchyTransform (notMem_posPart_support hz)).sub
    (hasDerivAt_complexCauchyTransform (notMem_negPart_support hz))
  have hfun : complexCauchyTransform s.toJordanDecomposition.posPart -
      complexCauchyTransform s.toJordanDecomposition.negPart = s.cauchyTransform :=
    funext fun w ↦ (SignedMeasure.cauchyTransform_def s w).symm
  rw [hfun] at hd
  convert hd using 1; ring

/-- Formula for the complex derivative of `SignedMeasure.cauchyTransform` off
`s.totalVariation.support`. -/
theorem SignedMeasure.deriv_cauchyTransform {s : SignedMeasure ℂ}
    {z : ℂ} (hz : z ∉ s.totalVariation.support) :
    deriv s.cauchyTransform z =
      ∫ y, ((z - y) ^ 2)⁻¹ ∂s.toJordanDecomposition.negPart -
        ∫ y, ((z - y) ^ 2)⁻¹ ∂s.toJordanDecomposition.posPart :=
  (SignedMeasure.hasDerivAt_cauchyTransform hz).deriv

/-- For a finite signed Borel measure `s` on `ℂ`, `s.cauchyTransform` is complex differentiable
on `(s.totalVariation.support)ᶜ`. -/
theorem SignedMeasure.differentiableOn_cauchyTransform (s : SignedMeasure ℂ) :
    DifferentiableOn ℂ s.cauchyTransform (s.totalVariation.support)ᶜ :=
  fun _ hz ↦ (SignedMeasure.hasDerivAt_cauchyTransform hz).differentiableAt.differentiableWithinAt

/-- For a finite signed Borel measure `s` on `ℂ`, `s.cauchyTransform` is complex analytic on every
neighborhood in `(s.totalVariation.support)ᶜ`. -/
theorem SignedMeasure.analyticOnNhd_cauchyTransform (s : SignedMeasure ℂ) :
    AnalyticOnNhd ℂ s.cauchyTransform (s.totalVariation.support)ᶜ :=
  (analyticOnNhd_iff_differentiableOn Measure.isOpen_compl_support).2
    (SignedMeasure.differentiableOn_cauchyTransform s)

/-- **Laurent (moment) series expansion for signed measures** on `‖z‖ > r` when
`s.totalVariation.support ⊆ Metric.closedBall 0 r`. -/
theorem SignedMeasure.hasSum_cauchyTransform {s : SignedMeasure ℂ}
    {r : ℝ} (hsupp : s.totalVariation.support ⊆ Metric.closedBall 0 r)
    {z : ℂ} (hz : r < ‖z‖) :
    HasSum (fun k : ℕ ↦
      (complexMoment s.toJordanDecomposition.posPart k -
        complexMoment s.toJordanDecomposition.negPart k) / z ^ (k + 1))
      (s.cauchyTransform z) := by
  have hpos : s.toJordanDecomposition.posPart.support ⊆ Metric.closedBall 0 r :=
    (Measure.support_mono (totalVariation_eq_posPart_add_negPart s ▸
      Measure.le_add_right le_rfl)).trans hsupp
  have hneg : s.toJordanDecomposition.negPart.support ⊆ Metric.closedBall 0 r :=
    (Measure.support_mono (totalVariation_eq_posPart_add_negPart s ▸
      Measure.le_add_left le_rfl)).trans hsupp
  rw [SignedMeasure.cauchyTransform_def]
  simpa [sub_div] using
    (hasSum_complexCauchyTransform hpos hz).sub (hasSum_complexCauchyTransform hneg hz)

/-- **Exterior-disk nonvanishing for normalized signed measures.**
If `s Set.univ = 1`, `0 < r`, `s.totalVariation.support ⊆ Metric.closedBall 0 r`, and
`r * (1 + s.totalVariation.real Set.univ) < ‖z‖`, then `s.cauchyTransform z ≠ 0`. -/
theorem SignedMeasure.cauchyTransform_ne_zero_of_norm_gt {s : SignedMeasure ℂ}
    (hs : s Set.univ = 1) {r : ℝ} (hr : 0 < r)
    (hsupp : s.totalVariation.support ⊆ Metric.closedBall 0 r)
    {z : ℂ} (hz : r * (1 + s.totalVariation.real Set.univ) < ‖z‖) :
    s.cauchyTransform z ≠ 0 := by
  set μ := s.toJordanDecomposition.posPart
  set ν := s.toJordanDecomposition.negPart
  have hμ_supp : μ.support ⊆ Metric.closedBall 0 r :=
    (Measure.support_mono (totalVariation_eq_posPart_add_negPart s ▸
      Measure.le_add_right le_rfl)).trans hsupp
  have hν_supp : ν.support ⊆ Metric.closedBall 0 r :=
    (Measure.support_mono (totalVariation_eq_posPart_add_negPart s ▸
      Measure.le_add_left le_rfl)).trans hsupp
  have htv_nn : 0 ≤ s.totalVariation.real Set.univ := measureReal_nonneg
  have hrz : r < ‖z‖ := by nlinarith
  have hs_sub : μ.real Set.univ - ν.real Set.univ = 1 := by
    rw [← s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, hs]
  have htv_add : s.totalVariation.real Set.univ = μ.real Set.univ + ν.real Set.univ := by
    rw [totalVariation_eq_posPart_add_negPart, measureReal_add_apply]
  set err : ℂ := (∫ y, y * (z - y)⁻¹ ∂μ) - ∫ y, y * (z - y)⁻¹ ∂ν
  have hmul_eq : z * s.cauchyTransform z = (1 : ℂ) + err := by
    rw [SignedMeasure.cauchyTransform_def, mul_sub,
      mul_complexCauchyTransform_eq_add_integral hμ_supp hrz,
      mul_complexCauchyTransform_eq_add_integral hν_supp hrz]
    have hcast : ((μ.real Set.univ : ℝ) : ℂ) - ((ν.real Set.univ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sub, hs_sub, Complex.ofReal_one]
    dsimp only [err]; linear_combination hcast
  have herr_le : ‖err‖ ≤ (r / (‖z‖ - r)) * s.totalVariation.real Set.univ := by
    have h1 := norm_integral_mul_inv_sub_le hr.le hμ_supp hrz
    have h2 := norm_integral_mul_inv_sub_le hr.le hν_supp hrz
    have h3 := norm_sub_le (∫ y, y * (z - y)⁻¹ ∂μ) (∫ y, y * (z - y)⁻¹ ∂ν)
    rw [htv_add, mul_add]; linarith
  have herr_lt : ‖err‖ < 1 := by
    have hdiv_lt : (r * s.totalVariation.real Set.univ) / (‖z‖ - r) < 1 :=
      (div_lt_one (sub_pos.2 hrz)).2 (by linarith)
    exact herr_le.trans_lt ((by ring : (r / (‖z‖ - r)) * s.totalVariation.real Set.univ =
      (r * s.totalVariation.real Set.univ) / (‖z‖ - r)) ▸ hdiv_lt)
  intro hzero
  rw [hzero, mul_zero] at hmul_eq
  have herr_eq : err = -1 := by linear_combination -hmul_eq
  rw [herr_eq, norm_neg, norm_one] at herr_lt
  exact lt_irrefl 1 herr_lt

/-! ### Non-vacuity and sharpness witnesses -/

private lemma notMem_support_smul_dirac (c : ℝ≥0) {a y : ℂ} (hy : y ≠ a) :
    y ∉ (c • Measure.dirac a).support :=
  Measure.notMem_support_iff_exists.2
    ⟨{a}ᶜ, isOpen_compl_singleton.mem_nhds hy,
      by simp [Measure.dirac_apply' _ isOpen_compl_singleton.measurableSet]⟩

private def signedDiracWitness : SignedMeasure ℂ :=
  (2 : ℝ) • (Measure.dirac (0 : ℂ)).toSignedMeasure -
    (Measure.dirac (1 : ℂ)).toSignedMeasure

private lemma signedDiracWitness_eq :
    signedDiracWitness =
      ((2 : ℝ≥0) • Measure.dirac (0 : ℂ)).toSignedMeasure -
        (Measure.dirac (1 : ℂ)).toSignedMeasure := by
  have h : (2 : ℝ) • (Measure.dirac (0 : ℂ)).toSignedMeasure =
      ((2 : ℝ≥0) • Measure.dirac (0 : ℂ)).toSignedMeasure := by
    rw [Measure.toSignedMeasure_smul]; rfl
  rw [signedDiracWitness, h]

private lemma signedDiracWitness_univ : signedDiracWitness Set.univ = 1 := by
  rw [signedDiracWitness_eq, Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; norm_num

private lemma signedDiracWitness_tv_le :
    signedDiracWitness.totalVariation ≤
      (2 : ℝ≥0) • Measure.dirac (0 : ℂ) + Measure.dirac (1 : ℂ) := by
  rw [signedDiracWitness_eq, totalVariation_eq_posPart_add_negPart,
    Measure.toJordanDecomposition_toSignedMeasure_sub]
  exact add_le_add Measure.sub_le Measure.sub_le

private lemma signedDiracWitness_support_subset :
    signedDiracWitness.totalVariation.support ⊆ Metric.closedBall 0 1 := by
  refine (Measure.support_mono signedDiracWitness_tv_le).trans ?_
  rw [Measure.support_add]
  rintro y (hy0 | hy1)
  · have : y = 0 := by by_contra h; exact notMem_support_smul_dirac 2 h hy0
    simp [this]
  · have : y = 1 := by by_contra h; exact notMem_support_smul_dirac 1 h (by simpa using hy1)
    simp [this]

/-- Positive witness: a probability measure in `Metric.closedBall 0 1` with `C^μ(3) ≠ 0`. -/
theorem exists_isProbabilityMeasure_complexCauchyTransform_ne_zero :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
      μ.support ⊆ Metric.closedBall 0 1 ∧ complexCauchyTransform μ 3 ≠ 0 := by
  refine ⟨Measure.dirac 0, inferInstance, fun y hy ↦ ?_, by simp⟩
  have hy0 : y = 0 := by by_contra h; exact notMem_support_smul_dirac 1 h (by simpa using hy)
  simp [hy0]

/-- Sharpness witness for convex-hull nonvanishing: a probability measure on `{-1, 1}` whose
Cauchy transform vanishes at `0 ∉ μ.support` (inside the convex hull `[-1, 1]`). -/
theorem exists_isProbabilityMeasure_notMem_support_complexCauchyTransform_eq_zero :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
      (0 : ℂ) ∉ μ.support ∧ complexCauchyTransform μ 0 = 0 := by
  set c : ℝ≥0 := 2⁻¹
  set μ : Measure ℂ := c • Measure.dirac (-1 : ℂ) + c • Measure.dirac (1 : ℂ)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change (c : ℝ≥0∞) * Measure.dirac (-1 : ℂ) Set.univ +
      (c : ℝ≥0∞) * Measure.dirac (1 : ℂ) Set.univ = 1
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one, c]
    have h2 : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [← ENNReal.coe_add, h2, ENNReal.coe_one]
  have hz1 : (0 : ℂ) ∉ (c • Measure.dirac (-1 : ℂ)).support :=
    notMem_support_smul_dirac c (by norm_num)
  have hz2 : (0 : ℂ) ∉ (c • Measure.dirac (1 : ℂ)).support :=
    notMem_support_smul_dirac c (by norm_num)
  refine ⟨μ, hprob, by rw [Measure.support_add]; exact not_or.2 ⟨hz1, hz2⟩, ?_⟩
  rw [complexCauchyTransform_add hz1 hz2, complexCauchyTransform_smul_nnreal,
    complexCauchyTransform_smul_nnreal, complexCauchyTransform_dirac,
    complexCauchyTransform_dirac]
  norm_num

/-- Explicit signed-measure vanishing witness: `(2 δ_0 - δ_1).cauchyTransform 2 = 0`. -/
theorem signedMeasure_dirac_sub_dirac_cauchyTransform_two :
    ((2 : ℝ) • (Measure.dirac (0 : ℂ)).toSignedMeasure -
      (Measure.dirac (1 : ℂ)).toSignedMeasure).cauchyTransform 2 = 0 := by
  change signedDiracWitness.cauchyTransform 2 = 0
  rw [signedDiracWitness_eq,
    SignedMeasure.cauchyTransform_toSignedMeasure_sub
      (notMem_support_smul_dirac 2 (by norm_num))
      (by simpa using notMem_support_smul_dirac 1 (by norm_num : (2 : ℂ) ≠ 1)),
    complexCauchyTransform_smul_nnreal, complexCauchyTransform_dirac,
    complexCauchyTransform_dirac]
  norm_num

/-- Sharpness witness for `SignedMeasure.cauchyTransform_ne_zero_of_norm_gt`: `2 δ_0 - δ_1` has
total mass `1`, support in `Metric.closedBall 0 1`, and vanishes at `2` outside its convex hull. -/
theorem exists_signedMeasure_univ_eq_one_cauchyTransform_eq_zero :
    ∃ s : SignedMeasure ℂ, s Set.univ = 1 ∧
      s.totalVariation.support ⊆ Metric.closedBall 0 1 ∧
      (2 : ℂ) ∉ convexHull ℝ (Metric.closedBall (0 : ℂ) 1) ∧
      s.cauchyTransform 2 = 0 :=
  ⟨signedDiracWitness, signedDiracWitness_univ, signedDiracWitness_support_subset,
    by rw [(convex_closedBall (0 : ℂ) 1).convexHull_eq]; simp,
    signedMeasure_dirac_sub_dirac_cauchyTransform_two⟩

/-- Active positive witness for `SignedMeasure.cauchyTransform_ne_zero_of_norm_gt`: `2 δ_0 - δ_1`
satisfies the radius bound at `z = 5` and has `s.cauchyTransform 5 ≠ 0`. -/
theorem exists_signedMeasure_univ_eq_one_cauchyTransform_ne_zero :
    ∃ s : SignedMeasure ℂ, s Set.univ = 1 ∧
      s.totalVariation.support ⊆ Metric.closedBall 0 1 ∧
      1 * (1 + s.totalVariation.real Set.univ) < ‖(5 : ℂ)‖ ∧
      s.cauchyTransform 5 ≠ 0 := by
  set τ : Measure ℂ := (2 : ℝ≥0) • Measure.dirac (0 : ℂ) + Measure.dirac (1 : ℂ)
  have htv_real : signedDiracWitness.totalVariation.real Set.univ ≤ 3 :=
    (ENNReal.toReal_mono (measure_ne_top τ Set.univ)
      (signedDiracWitness_tv_le Set.univ)).trans_eq
      (by simp [τ]; norm_num)
  have hnorm : 1 * (1 + signedDiracWitness.totalVariation.real Set.univ) < ‖(5 : ℂ)‖ := by
    have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    linarith
  exact ⟨signedDiracWitness, signedDiracWitness_univ, signedDiracWitness_support_subset, hnorm,
    SignedMeasure.cauchyTransform_ne_zero_of_norm_gt signedDiracWitness_univ one_pos
      signedDiracWitness_support_subset hnorm⟩

end MeasureTheory


