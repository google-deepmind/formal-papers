module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Critical Beurling Density Thresholds in Bargmann–Fock Space

Critical planar Beurling density threshold `α / π` in `Complex.BargmannFockSpace α` (`α > 0`):
Seip–Jensen zero-density bounds and supercritical uniqueness sets, Ramanathan–Steger sampling and
interpolation density necessity, and the coherent-state Riesz-basis critical pinch.

## Main declarations

- Seip–Jensen (`Complex`): `finite_inter_closedBall_of_subset_zeroSet`,
  `ncard_closedBall_zero_ratio_bounded_of_subset_zeroSet`, `liminf_ncard_closedBall_zero_le_div_pi`,
  `lowerBeurlingDensity_le_div_pi_of_subset_zeroSet`, `eq_zero_of_div_pi_lt_lowerBeurlingDensity`.
- Ramanathan–Steger & Riesz pinch (`Complex`):
  `hasBoundedDiskCounts_of_isSamplingSet_bargmannFock`,
  `div_pi_le_lowerBeurlingDensity_of_isSamplingSet_bargmannFock`,
  `hasBoundedDiskCounts_of_isInterpolatingSet_bargmannFock`,
  `upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock`,
  `exists_isRieszBasis_fockNormKernel_iff_sampling_and_interpolating`,
  `beurlingDensity_eq_div_pi_of_sampling_and_interpolating`,
  `beurlingDensity_eq_div_pi_of_isRieszBasis_fockNormKernel`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace InnerProductSpace MeromorphicOn
open scoped Real ENNReal NNReal Topology ComplexConjugate lp

namespace Complex

/-! ### 1. Seip–Jensen Zero-Density Bound and Uniqueness Sets -/

section JensenUniqueness

private lemma analyticOnNhd_univ_bargmannFock {α : ℝ} [Fact (0 < α)] (f : BargmannFockSpace α) :
    AnalyticOnNhd ℂ (f : ℂ → ℂ) univ :=
  f.differentiable.differentiableOn.analyticOnNhd isOpen_univ

private lemma analyticOrderAt_ne_top_of_ne_zero {α : ℝ} [Fact (0 < α)] {f : BargmannFockSpace α}
    (hf : f ≠ 0) (z : ℂ) : analyticOrderAt (f : ℂ → ℂ) z ≠ ⊤ := by
  intro htop
  have han := analyticOnNhd_univ_bargmannFock f
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact hf (RKHS.ext fun w ↦ by simpa using hzero (mem_univ w))

private lemma one_le_divisor_closedBall_of_zero {α : ℝ} [Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {r : ℝ} {u : ℂ} (hu_zero : f u = 0)
    (hu_mem : u ∈ closedBall (0 : ℂ) r) :
    (1 : ℤ) ≤ divisor (f : ℂ → ℂ) (closedBall (0 : ℂ) r) u := by
  have han := analyticOnNhd_univ_bargmannFock f
  have han_r : AnalyticOnNhd ℂ (f : ℂ → ℂ) (closedBall 0 r) := han.mono (subset_univ _)
  rw [han_r.meromorphicOn.divisor_eq_analyticOrderNatAt (han u (mem_univ u)) hu_mem]
  have hne := analyticOrderAt_ne_top_of_ne_zero hf u
  have h0 : analyticOrderAt (f : ℂ → ℂ) u ≠ 0 := by
    rw [ne_eq, (han u (mem_univ u)).analyticOrderAt_eq_zero]; exact not_not.mpr hu_zero
  rw [← Nat.cast_analyticOrderNatAt hne] at h0
  have h0' : analyticOrderNatAt (f : ℂ → ℂ) u ≠ 0 := mod_cast h0
  omega

/-- For any nonzero `f : BargmannFockSpace α` and any subset `Λ` of its zero set, every centered
closed disk `closedBall 0 r` meets `Λ` in a finite set. -/
theorem finite_inter_closedBall_of_subset_zeroSet {α : ℝ} [Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) (r : ℝ) :
    (Λ ∩ Metric.closedBall 0 r).Finite :=
  ((divisor (f : ℂ → ℂ) (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).subset
    fun u ⟨huΛ, hur⟩ ↦ by
      rw [Function.mem_support]; have := one_le_divisor_closedBall_of_zero hf (hΛ u huΛ) hur; omega

private lemma ncard_inter_closedBall_le_finsum_divisor {α : ℝ} [Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) (r : ℝ) :
    ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) ≤
      ((∑ᶠ u, divisor (f : ℂ → ℂ) (closedBall (0 : ℂ) r) u : ℤ) : ℝ) := by
  classical
  let D := divisor (f : ℂ → ℂ) (closedBall (0 : ℂ) r)
  have hD_fin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall 0 r)
  have hfin := finite_inter_closedBall_of_subset_zeroSet hf hΛ r
  have han_r : AnalyticOnNhd ℂ (f : ℂ → ℂ) (closedBall 0 r) :=
    (analyticOnNhd_univ_bargmannFock f).mono (subset_univ _)
  have hsub : hfin.toFinset ⊆ hD_fin.toFinset := fun u hu ↦
    let ⟨huΛ, hur⟩ := hfin.mem_toFinset.mp hu
    hD_fin.mem_toFinset.mpr
      (zero_lt_one.trans_le (one_le_divisor_closedBall_of_zero hf (hΛ u huΛ) hur)).ne'
  have hint : (hfin.toFinset.card : ℤ) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum _ hD_fin]
    exact (by simp : (hfin.toFinset.card : ℤ) = ∑ _ ∈ hfin.toFinset, (1 : ℤ)).trans_le
      ((Finset.sum_le_sum fun u hu ↦ let ⟨huΛ, hur⟩ := hfin.mem_toFinset.mp hu
        one_le_divisor_closedBall_of_zero hf (hΛ u huΛ) hur).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ han_r.divisor_nonneg u))
  rw [Set.ncard_eq_toFinset_card _ hfin]; exact_mod_cast hint

private lemma isBoundedUnder_ge_ncard_closedBall_zero (Λ : Set ℂ) :
    IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun r ↦
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg Real.pi_pos.le (sq_nonneg r)))

private lemma isCoboundedUnder_le_ncard_closedBall_zero (Λ : Set ℂ) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) :=
  (isBoundedUnder_ge_ncard_closedBall_zero Λ).isCobounded_flip

/-- Upper filter boundedness of `#(Λ ∩ closedBall 0 r) / (π r²)` at `atTop` when `Λ` lies in the
zero set of a nonzero `f : BargmannFockSpace α`, proved via Jensen's inequality at radius `2 r`. -/
theorem isBoundedUnder_le_ncard_closedBall_zero_of_subset_zeroSet {α : ℝ} [hα : Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) :
    IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) := by
  have hpos : 0 < α := hα.out
  let g : ℂ → ℂ := (f : ℂ → ℂ)
  have han := analyticOnNhd_univ_bargmannFock f
  have hord := analyticOrderAt_ne_top_of_ne_zero hf 0
  set m : ℕ := analyticOrderNatAt g 0
  set a : ℂ := meromorphicTrailingCoeffAt g 0
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr
    ((han 0 (mem_univ 0)).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
      (by simpa [(han 0 (mem_univ 0)).meromorphicOrderAt_eq] using hord))
  let M₀ : ℝ := max 1 ‖f‖
  have hM₀ : 1 ≤ M₀ := le_max_left 1 ‖f‖
  let K : ℝ := (m : ℝ) + (|Real.log (M₀ / ‖a‖)| + 2 * α) / Real.log 2
  refine isBoundedUnder_of_eventually_le (a := K / π) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let M : ℝ := Real.exp (α / 2 * (2 * r) ^ 2) * M₀
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hM₀
  have hbound : ∀ z ∈ sphere (0 : ℂ) (2 * r), ‖g z‖ ≤ M := fun z hz ↦ by
    have hzn : ‖z‖ = 2 * r := by simpa [mem_sphere_zero_iff_norm] using hz
    exact (f.norm_apply_le z).trans (hzn ▸
      mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ‖f‖) (Real.exp_pos _).le)
  have hjensen := AnalyticOnNhd.sum_divisor_le_analyticOrderNatAt_add hr0 (by linarith : r < 2 * r)
    hM1 (han.mono (subset_univ _)) hord hbound
  have hlog_M : Real.log (M / ‖a‖) = 2 * α * r ^ 2 + Real.log (M₀ / ‖a‖) := by
    rw [show M / ‖a‖ = Real.exp (2 * α * r ^ 2) * (M₀ / ‖a‖) by
      dsimp only [M]; rw [mul_div_assoc]; congr 1; congr 1; ring,
      Real.log_mul (Real.exp_pos _).ne' (div_pos (zero_lt_one.trans_le hM₀) ha_pos).ne',
      Real.log_exp]
  have h1 := (ncard_inter_closedBall_le_finsum_divisor hf hΛ r).trans hjensen
  rw [show (2 * r) / r = 2 by field_simp [hr0.ne'], hlog_M] at h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnum : 2 * α * r ^ 2 + Real.log (M₀ / ‖a‖) - (m : ℝ) * Real.log (2 * r) ≤
      (|Real.log (M₀ / ‖a‖)| + 2 * α) * r ^ 2 := by
    have hm_nn : 0 ≤ (m : ℝ) * Real.log (2 * r) :=
      mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by linarith))
    have habs : Real.log (M₀ / ‖a‖) ≤ |Real.log (M₀ / ‖a‖)| * r ^ 2 :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))
    linarith
  have hncard_le : ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) ≤ K * r ^ 2 := by
    calc ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ)
        ≤ (m : ℝ) + ((|Real.log (M₀ / ‖a‖)| + 2 * α) * r ^ 2) / Real.log 2 :=
          h1.trans (add_le_add_right (div_le_div_of_nonneg_right hnum hlog2.le) _)
      _ ≤ (m : ℝ) * r ^ 2 + ((|Real.log (M₀ / ‖a‖)| + 2 * α) / Real.log 2) * r ^ 2 := by
          have hm_le : (m : ℝ) ≤ (m : ℝ) * r ^ 2 :=
            le_mul_of_one_le_right (Nat.cast_nonneg m) (by nlinarith)
          linarith [mul_div_right_comm (|Real.log (M₀ / ‖a‖)| + 2 * α) (r ^ 2) (Real.log 2)]
      _ = K * r ^ 2 := by dsimp only [K]; ring
  rw [div_le_iff₀ (by positivity)]
  exact hncard_le.trans_eq (by field_simp [Real.pi_pos.ne'])

/-- Upper filter coboundedness of `#(Λ ∩ closedBall 0 r) / (π r²)` at `atTop` when `Λ` lies in the
zero set of a nonzero `f : BargmannFockSpace α`. -/
theorem isCoboundedUnder_ge_ncard_closedBall_zero_of_subset_zeroSet {α : ℝ} [Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) :
    IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) :=
  (isBoundedUnder_le_ncard_closedBall_zero_of_subset_zeroSet hf hΛ).isCobounded_flip

/-- Four-way `Filter.atTop` boundedness and coboundedness guard for `#(Λ ∩ closedBall 0 r) / (π r²)`
when `Λ` lies in the zero set of a nonzero `f : BargmannFockSpace α`. -/
theorem ncard_closedBall_zero_ratio_bounded_of_subset_zeroSet {α : ℝ} [Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) :
    IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) ∧
      IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) ∧
      IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) ∧
      IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2)) :=
  ⟨isBoundedUnder_le_ncard_closedBall_zero_of_subset_zeroSet hf hΛ,
    isCoboundedUnder_le_ncard_closedBall_zero Λ,
    isBoundedUnder_ge_ncard_closedBall_zero Λ,
    isCoboundedUnder_ge_ncard_closedBall_zero_of_subset_zeroSet hf hΛ⟩

private lemma sum_log_div_norm_le_of_subset_zeroSet {α : ℝ} [hα : Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∑ u ∈ ((finite_inter_closedBall_of_subset_zeroSet hf hΛ R).sdiff (t := {0})).toFinset,
        Real.log (R / ‖u‖) ≤ (α / 2) * R ^ 2 + C := by
  classical
  have hpos : 0 < α := hα.out
  let g : ℂ → ℂ := (f : ℂ → ℂ)
  have han := analyticOnNhd_univ_bargmannFock f
  have hord := analyticOrderAt_ne_top_of_ne_zero hf 0
  set a : ℂ := meromorphicTrailingCoeffAt g 0
  let M₀ : ℝ := max 1 ‖f‖
  have hM₀ : 1 ≤ M₀ := le_max_left 1 ‖f‖
  refine ⟨Real.log M₀ - Real.log ‖a‖, fun R hR1 ↦ ?_⟩
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have han_R : AnalyticOnNhd ℂ g (closedBall 0 R) := han.mono (subset_univ _)
  have hjensen := (abs_of_pos hR ▸ han_R.meromorphicOn).circleAverage_log_norm hR.ne'
  rw [abs_of_pos hR, han_R.meromorphicOn.divisor_eq_analyticOrderNatAt (han 0 (mem_univ 0))
    (mem_closedBall_self hR.le), Int.cast_natCast] at hjensen
  let M : ℝ := Real.exp (α / 2 * R ^ 2) * M₀
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hM₀
  have hsphere : sphere (0 : ℂ) |R| ⊆ closedBall 0 R := by
    rw [abs_of_pos hR]; exact sphere_subset_closedBall
  have havg0 : Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 R ≤ Real.log M :=
    Real.circleAverage_mono_on_of_le_circle
      (han_R.mono hsphere).meromorphicOn.circleIntegrable_log_norm fun z hz ↦ by
      rcases eq_or_ne (g z) 0 with hz0 | hzne
      · simpa [hz0] using Real.log_nonneg hM1
      · have hzn : ‖z‖ = R := by simpa [abs_of_pos hR, mem_sphere_zero_iff_norm] using hz
        exact Real.log_le_log (norm_pos_iff.mpr hzne) ((f.norm_apply_le z).trans
          (hzn ▸ mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ‖f‖) (Real.exp_pos _).le))
  have havg : Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 R ≤ (α / 2) * R ^ 2 + Real.log M₀ :=
    havg0.trans_eq (by dsimp only [M]; rw [Real.log_mul (Real.exp_pos _).ne'
      (zero_lt_one.trans_le hM₀).ne', Real.log_exp])
  let D := divisor g (closedBall 0 R)
  have hD_fin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall 0 R)
  have hsupp : (fun u : ℂ ↦ (D u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹)).support ⊆
      hD_fin.toFinset := fun u hu ↦ by
    rw [Finset.mem_coe, Finite.mem_toFinset, Function.mem_support]; intro hDu; simp [hDu] at hu
  let hS_fin := (finite_inter_closedBall_of_subset_zeroSet hf hΛ R).sdiff (t := {0})
  have hsub : hS_fin.toFinset ⊆ hD_fin.toFinset := fun u hu ↦
    let ⟨⟨huΛ, hur⟩, _⟩ := hS_fin.mem_toFinset.mp hu
    hD_fin.mem_toFinset.mpr
      (zero_lt_one.trans_le (one_le_divisor_closedBall_of_zero hf (hΛ u huΛ) hur)).ne'
  have hsum_le : ∑ u ∈ hS_fin.toFinset, Real.log (R / ‖u‖) ≤
      ∑ᶠ u, (D u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine (Finset.sum_le_sum fun u hu ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ ?_)
    · obtain ⟨⟨huΛ, hur⟩, hu0⟩ := hS_fin.mem_toFinset.mp hu
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hu0)
      have hur_le : ‖u‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hur
      have hD1 : (1 : ℝ) ≤ D u := mod_cast one_le_divisor_closedBall_of_zero hf (hΛ u huΛ) hur
      rw [zero_sub, norm_neg, ← div_eq_mul_inv]
      exact (one_mul (Real.log (R / ‖u‖))).symm.trans_le
        (mul_le_mul_of_nonneg_right hD1 (Real.log_nonneg ((one_le_div hun).mpr hur_le)))
    · by_cases hu0 : u = 0
      · simp [hu0]
      · have hur : u ∈ closedBall (0 : ℂ) R := by
          by_contra hnot
          exact (hD_fin.mem_toFinset.mp hu)
            (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
        have hur_le : ‖u‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hur
        rw [zero_sub, norm_neg, ← div_eq_mul_inv]
        exact mul_nonneg (mod_cast han_R.divisor_nonneg u)
          (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hu0)).mpr hur_le))
  have hm_nn : 0 ≤ (analyticOrderNatAt g 0 : ℝ) * Real.log R :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hR1)
  linarith

private lemma card_filter_geom_mul_log_le {q r₀ : ℝ} (hq : 1 < q) (N : ℕ)
    {u : ℂ} (hu0 : u ≠ 0) (huR : ‖u‖ ≤ q ^ N * r₀) :
    (((Finset.range N).filter fun k ↦ ‖u‖ ≤ q ^ k * r₀).card : ℝ) * Real.log q ≤
      Real.log ((q ^ N * r₀) / ‖u‖) := by
  set K := (Finset.range N).filter fun k ↦ ‖u‖ ≤ q ^ k * r₀
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  by_cases hK : K.Nonempty
  · let k₀ := K.min' hK
    have hk₀_mem : k₀ ∈ K := Finset.min'_mem K hK
    have hk₀_lt : k₀ < N := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
    have hu_k₀ : ‖u‖ ≤ q ^ k₀ * r₀ := (Finset.mem_filter.mp hk₀_mem).2
    have hcard : K.card ≤ N - k₀ := (Finset.card_le_card fun k hk ↦ Finset.mem_Ico.mpr
      ⟨Finset.min'_le K k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩).trans_eq
      (Nat.card_Ico k₀ N)
    have hpow : q ^ (N - k₀) ≤ (q ^ N * r₀) / ‖u‖ := by
      have hq_pos : 0 < q := zero_lt_one.trans hq
      rw [le_div_iff₀ hun]
      calc q ^ (N - k₀) * ‖u‖ ≤ q ^ (N - k₀) * (q ^ k₀ * r₀) :=
            mul_le_mul_of_nonneg_left hu_k₀ (by positivity)
        _ = q ^ N * r₀ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk₀_lt.le]
    calc (K.card : ℝ) * Real.log q
        ≤ ((N - k₀ : ℕ) : ℝ) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.log_pos hq).le
      _ = Real.log (q ^ (N - k₀)) := (Real.log_pow q (N - k₀)).symm
      _ ≤ Real.log ((q ^ N * r₀) / ‖u‖) :=
          Real.log_le_log (pow_pos (zero_lt_one.trans hq) _) hpow
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact Real.log_nonneg ((one_le_div hun).mpr huR)

private lemma quadratic_bernoulli_le_pow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    1 + (n : ℝ) * η + (n : ℝ) * ((n : ℝ) - 1) / 2 * η ^ 2 ≤ (1 + η) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | m
      · simp
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hcube : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * (η ^ 2 * η) :=
      mul_nonneg (div_nonneg hk_nn zero_le_two) (mul_nonneg (sq_nonneg η) hη)
    calc 1 + ((k : ℝ) + 1) * η + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * η ^ 2
        ≤ (1 + (k : ℝ) * η + (k : ℝ) * ((k : ℝ) - 1) / 2 * η ^ 2) * (1 + η) := by linarith
      _ ≤ (1 + η) ^ k * (1 + η) := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma exists_ratio_gt_one_for_jensen {α D₀ : ℝ} (hpos : 0 < α) (hD₀_gt : α / π < D₀) :
    ∃ q : ℝ, 1 < q ∧ α / 2 < D₀ * π * (Real.log q / (q ^ 2 - 1)) := by
  have hD₀_pos : 0 < D₀ := (div_pos hpos Real.pi_pos).trans hD₀_gt
  have hD₀_pi : α < D₀ * π := (div_lt_iff₀ Real.pi_pos).mp hD₀_gt
  let δ : ℝ := min (1 / 2) ((D₀ * π - α) / (4 * α))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hD₀_pi) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bound : 4 * α * δ ≤ D₀ * π - α := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * α)).mp
      (min_le_right (1 / 2) ((D₀ * π - α) / (4 * α)))
    linarith
  let q : ℝ := 1 + δ
  have hq_gt1 : 1 < q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hq2_gt1 : 1 < q ^ 2 := by nlinarith
  refine ⟨q, hq_gt1, ?_⟩
  have hlog_q_ge : (q - 1) / q ≤ Real.log q := by
    have hexp := Real.add_one_le_exp (-Real.log q)
    rw [Real.exp_neg, Real.exp_log hq_pos] at hexp
    exact (show (q - 1) / q = 1 - q⁻¹ by field_simp [hq_pos.ne']).trans_le (by linarith)
  have hqq1 : q * (q + 1) * α < 2 * D₀ * π := by
    have hsq : δ ^ 2 < δ := by nlinarith
    have hexp : q * (q + 1) * α = (2 + 3 * δ + δ ^ 2) * α := by dsimp only [q]; ring
    nlinarith
  have hinv : α / (2 * D₀ * π) < 1 / (q * (q + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity : 0 < q * (q + 1))]; linarith
  have hrat_ge : 1 / (q * (q + 1)) ≤ Real.log q / (q ^ 2 - 1) := by
    calc 1 / (q * (q + 1)) = ((q - 1) / q) / (q ^ 2 - 1) := by
          field_simp [hq_pos.ne', (by linarith : q + 1 ≠ 0), (by linarith : q - 1 ≠ 0)]; ring
      _ ≤ Real.log q / (q ^ 2 - 1) :=
          div_le_div_of_nonneg_right hlog_q_ge (sub_pos.mpr hq2_gt1).le
  calc α / 2 = (D₀ * π) * (α / (2 * D₀ * π)) := by field_simp [hD₀_pos.ne', Real.pi_pos.ne']
    _ < D₀ * π * (Real.log q / (q ^ 2 - 1)) :=
        mul_lt_mul_of_pos_left (hinv.trans_le hrat_ge) (mul_pos hD₀_pos Real.pi_pos)

/-- **Seip–Jensen zero-density bound**: for any nonzero `f : BargmannFockSpace α` (`α > 0`) and any
subset `Λ` of its zero set,
`liminf_{r → ∞} #(Λ ∩ closedBall 0 r) / (π r²) ≤ α / π`. -/
theorem liminf_ncard_closedBall_zero_le_div_pi {α : ℝ} [hα : Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0) :
    Filter.liminf
      (fun r : ℝ ↦ (Set.ncard (Λ ∩ Metric.closedBall (0 : ℂ) r) : ℝ) / (Real.pi * r ^ 2))
      Filter.atTop ≤ α / Real.pi := by
  classical
  have hpos : 0 < α := hα.out
  by_contra! hgt
  obtain ⟨D₀, hD₀_gt, hD₀_lt⟩ := exists_between hgt
  have hD₀_pos : 0 < D₀ := (div_pos hpos Real.pi_pos).trans hD₀_gt
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf hD₀_lt (isBoundedUnder_ge_ncard_closedBall_zero Λ))
  let r₀ : ℝ := max r₁ 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r₁ 1
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_ge1
  have hcount : ∀ s : ℝ, r₀ ≤ s → D₀ * π * s ^ 2 - 1 ≤
      (((Λ ∩ closedBall (0 : ℂ) s) \ {0}).ncard : ℝ) := fun s hs ↦ by
    have hs_pos : 0 < s := hr₀_pos.trans_le hs
    have hncard_ge : D₀ * π * s ^ 2 ≤ ((Λ ∩ closedBall (0 : ℂ) s).ncard : ℝ) := by
      linarith [((lt_div_iff₀ (by positivity : 0 < π * s ^ 2)).mp
        (hr₁ s ((le_max_left r₁ 1).trans hs))).le]
    have hnat : (Λ ∩ closedBall (0 : ℂ) s).ncard ≤ ((Λ ∩ closedBall (0 : ℂ) s) \ {0}).ncard + 1 :=
      (Set.ncard_le_ncard (subset_sdiff_union _ _)
        (((finite_inter_closedBall_of_subset_zeroSet hf hΛ s).sdiff).union
          (finite_singleton 0))).trans ((Set.ncard_union_le _ _).trans (by simp))
    have hreal : ((Λ ∩ closedBall (0 : ℂ) s).ncard : ℝ) ≤
        (((Λ ∩ closedBall (0 : ℂ) s) \ {0}).ncard : ℝ) + 1 := mod_cast hnat
    linarith
  obtain ⟨C_f, hC_f⟩ := sum_log_div_norm_le_of_subset_zeroSet hf hΛ
  obtain ⟨q, hq_gt1, hratio_gt⟩ := exists_ratio_gt_one_for_jensen hpos hD₀_gt
  have hq2_gt1 : 1 < q ^ 2 := by nlinarith
  let θ : ℝ := D₀ * π * (Real.log q / (q ^ 2 - 1)) - α / 2
  have hθ_pos : 0 < θ := sub_pos.mpr hratio_gt
  have hstep : ∀ N : ℕ, θ * r₀ ^ 2 * (q ^ 2) ^ N ≤
      Real.log q * (N : ℝ) + D₀ * π * r₀ ^ 2 * (Real.log q / (q ^ 2 - 1)) + C_f := fun N ↦ by
    let R : ℝ := q ^ N * r₀
    have hR1 : 1 ≤ R := (mul_one (1 : ℝ)).symm.trans_le
      (mul_le_mul (one_le_pow₀ hq_gt1.le) hr₀_ge1 zero_le_one (pow_nonneg (by linarith) N))
    let hS_R := (finite_inter_closedBall_of_subset_zeroSet hf hΛ R).sdiff (t := {0})
    set F_R := hS_R.toFinset
    have hupper := hC_f R hR1
    have hlower : Real.log q * ∑ k ∈ Finset.range N, (D₀ * π * (q ^ k * r₀) ^ 2 - 1) ≤
        ∑ u ∈ F_R, Real.log (R / ‖u‖) := by
      have hterm : ∀ u ∈ F_R,
          (((Finset.range N).filter fun k ↦ ‖u‖ ≤ q ^ k * r₀).card : ℝ) * Real.log q ≤
            Real.log (R / ‖u‖) := fun u hu ↦ by
        obtain ⟨⟨_, hur⟩, hu0⟩ := hS_R.mem_toFinset.mp hu
        exact card_filter_geom_mul_log_le hq_gt1 N (mem_singleton_iff.not.mp hu0)
          (by simpa [mem_closedBall_zero_iff] using hur)
      have hswap : (∑ u ∈ F_R,
          (((Finset.range N).filter fun k ↦ ‖u‖ ≤ q ^ k * r₀).card : ℝ) * Real.log q) =
          Real.log q * ∑ k ∈ Finset.range N,
            ((F_R.filter fun u ↦ ‖u‖ ≤ q ^ k * r₀).card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
        (Real.log_pos hq_gt1).le).trans (hswap ▸ Finset.sum_le_sum hterm)
      let sk : ℝ := q ^ k * r₀
      have hsk_ge : r₀ ≤ sk := le_mul_of_one_le_left hr₀_pos.le (one_le_pow₀ hq_gt1.le)
      have hsk_le : sk ≤ R := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq_gt1.le (Finset.mem_range.mp hk).le) hr₀_pos.le
      let hS_k := (finite_inter_closedBall_of_subset_zeroSet hf hΛ sk).sdiff (t := {0})
      have hfeq : F_R.filter (fun u ↦ ‖u‖ ≤ sk) = hS_k.toFinset := by
        ext u; constructor
        · intro hu
          obtain ⟨huF, husk⟩ := Finset.mem_filter.mp hu
          obtain ⟨⟨huΛ, _⟩, hu0⟩ := hS_R.mem_toFinset.mp huF
          exact hS_k.mem_toFinset.mpr ⟨⟨huΛ, mem_closedBall_zero_iff.mpr husk⟩, hu0⟩
        · intro hu
          obtain ⟨⟨huΛ, husk⟩, hu0⟩ := hS_k.mem_toFinset.mp hu
          have husk' : ‖u‖ ≤ sk := mem_closedBall_zero_iff.mp husk
          exact Finset.mem_filter.mpr
            ⟨hS_R.mem_toFinset.mpr ⟨⟨huΛ, mem_closedBall_zero_iff.mpr (husk'.trans hsk_le)⟩, hu0⟩,
              husk'⟩
      rw [hfeq, ← Set.ncard_eq_toFinset_card _ hS_k]
      exact hcount sk hsk_ge
    have hgeom : ∑ k ∈ Finset.range N, (D₀ * π * (q ^ k * r₀) ^ 2 - 1) =
        D₀ * π * r₀ ^ 2 * (((q ^ 2) ^ N - 1) / (q ^ 2 - 1)) - (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      congr 1
      have hrew : ∀ k : ℕ, D₀ * π * (q ^ k * r₀) ^ 2 = (D₀ * π * r₀ ^ 2) * (q ^ 2) ^ k :=
        fun k ↦ by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; ring
      simp_rw [hrew, ← Finset.mul_sum, geom_sum_eq hq2_gt1.ne']
    have hcomb := (hgeom ▸ hlower).trans hupper
    rw [show R ^ 2 = r₀ ^ 2 * (q ^ 2) ^ N by
      dsimp only [R]; rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]; ring] at hcomb
    have hlin : Real.log q * (D₀ * π * r₀ ^ 2 * (((q ^ 2) ^ N - 1) / (q ^ 2 - 1)) - (N : ℝ)) =
        D₀ * π * (Real.log q / (q ^ 2 - 1)) * r₀ ^ 2 * (q ^ 2) ^ N -
          D₀ * π * r₀ ^ 2 * (Real.log q / (q ^ 2 - 1)) - Real.log q * (N : ℝ) := by
      field_simp [(sub_pos.mpr hq2_gt1).ne']
    dsimp only [θ]; linarith
  let η : ℝ := q ^ 2 - 1
  have hη_pos : 0 < η := sub_pos.mpr hq2_gt1
  let c₂ : ℝ := θ * r₀ ^ 2 * (η ^ 2 / 2)
  have hc₂_pos : 0 < c₂ := by positivity
  let A₀ : ℝ := D₀ * π * r₀ ^ 2 * (Real.log q / (q ^ 2 - 1)) + |C_f|
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log q + c₂ + A₀ + 1) / c₂)
  let N : ℕ := m + 1
  have hbern := quadratic_bernoulli_le_pow hη_pos.le N
  rw [show 1 + η = q ^ 2 by dsimp only [η]; ring] at hbern
  have hlow_N : c₂ * (N : ℝ) * (m : ℝ) ≤ θ * r₀ ^ 2 * (q ^ 2) ^ N := by
    have hmul := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ θ * r₀ ^ 2)
    rw [show (N : ℝ) - 1 = (m : ℝ) by dsimp only [N]; push_cast; ring] at hmul
    have hnn : 0 ≤ θ * r₀ ^ 2 * (1 + (N : ℝ) * η) := by positivity
    calc c₂ * (N : ℝ) * (m : ℝ)
        = θ * r₀ ^ 2 * ((N : ℝ) * (m : ℝ) / 2 * η ^ 2) := by dsimp only [c₂]; ring
      _ ≤ θ * r₀ ^ 2 * (1 + (N : ℝ) * η + (N : ℝ) * (m : ℝ) / 2 * η ^ 2) := by linarith
      _ ≤ θ * r₀ ^ 2 * (q ^ 2) ^ N := hmul
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm_gt : Real.log q + c₂ + A₀ + 1 < c₂ * (m : ℝ) := by
    have := (div_lt_iff₀ hc₂_pos).mp hm; linarith
  have hcontra : Real.log q * (N : ℝ) + A₀ + 1 < c₂ * (N : ℝ) * (m : ℝ) := by
    have h1 : (Real.log q + c₂ + A₀ + 1) * (N : ℝ) ≤ (c₂ * (m : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hm_gt.le (by positivity)
    have hA₀_nn : 0 ≤ A₀ := add_nonneg (mul_nonneg (by positivity)
      (div_nonneg (Real.log_pos hq_gt1).le hη_pos.le)) (abs_nonneg C_f)
    nlinarith [Real.log_pos hq_gt1]
  have hstep_N := hstep N
  have hCf_le : C_f ≤ |C_f| := le_abs_self C_f
  dsimp only [A₀] at hcontra
  linarith

/-- If `Λ` lies in the zero set of a nonzero `f : BargmannFockSpace α` and has bounded closed-disk
counts, then `lowerBeurlingDensity Λ ≤ α / π`. -/
theorem lowerBeurlingDensity_le_div_pi_of_subset_zeroSet {α : ℝ} [Fact (0 < α)]
    {f : BargmannFockSpace α} (hf : f ≠ 0) {Λ : Set ℂ} (hΛ : ∀ z ∈ Λ, f z = 0)
    (hB : HasBoundedDiskCounts Λ) :
    lowerBeurlingDensity Λ ≤ α / Real.pi :=
  (lowerBeurlingDensity_le_liminf_closedBall_zero hB).2.2.2.2.trans
    (liminf_ncard_closedBall_zero_le_div_pi hf hΛ)

/-- **Uniqueness sets above the critical density**: if `Λ ⊆ ℂ` has bounded closed-disk counts and
`α / π < lowerBeurlingDensity Λ`, then any `f : BargmannFockSpace α` vanishing on `Λ` is zero. -/
theorem eq_zero_of_div_pi_lt_lowerBeurlingDensity {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hB : HasBoundedDiskCounts Λ) (hd : α / Real.pi < lowerBeurlingDensity Λ)
    {f : BargmannFockSpace α} (hf : ∀ z ∈ Λ, f z = 0) : f = 0 := by
  by_contra hne
  exact (lowerBeurlingDensity_le_div_pi_of_subset_zeroSet hne hf hB).not_gt hd

end JensenUniqueness

/-! ### 2. Ramanathan–Steger Critical Nyquist–Beurling Necessity and Riesz Pinch -/

section RamanathanSteger

private lemma isSamplingSet_bargmannFock_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} {A B : ℝ} :
    RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun x : Λ ↦ fockNormKernel α x) A B := by
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel α x := funext fun x ↦ normKerFun_bargmannFockSpace α x
  rw [RKHS.isSamplingSet_iff_isHilbertFrame (fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero α z),
    hfun]

private lemma norm_sq_sub_norm_sub_sq_le_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : Submodule ℂ H) [U.HasOrthogonalProjection] {x u : H}
    (hu : u ∈ U) : ‖x‖ ^ 2 - ‖x - u‖ ^ 2 ≤ ‖U.starProjection x‖ ^ 2 := by
  set p := U.starProjection x
  have hp_mem : p ∈ U := Submodule.starProjection_apply_mem U x
  have horth1 : ⟪p, x - p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero x p hp_mem)
  have horth2 : ⟪p - u, x - p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero x (p - u) (U.sub_mem hp_mem hu))
  have hpyth1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) horth1
  have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p - u) (x - p) horth2
  rw [add_sub_cancel] at hpyth1
  rw [show (p - u) + (x - p) = x - u by abel] at hpyth2
  simp only [← sq] at hpyth1 hpyth2
  nlinarith [sq_nonneg ‖p - u‖]

private lemma lp_sum_single_apply {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (c : lp (fun _ : ι ↦ ℂ) 2) (x : ι) :
    ((∑ y ∈ F, lp.single 2 y (c y) : lp (fun _ : ι ↦ ℂ) 2) : ι → ℂ) x =
      if x ∈ F then (c : ι → ℂ) x else 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, FunLike.coe_add, Pi.add_apply, lp.coeFn_single, ih]
    by_cases hxa : x = a
    · subst hxa; simp [has]
    · simp [hxa]

private lemma lp_norm_sub_sum_single_sq {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (c : lp (fun _ : ι ↦ ℂ) 2) :
    ‖c - ∑ x ∈ F, lp.single 2 x (c x)‖ ^ 2 =
      ∑' x : ι, if x ∈ F then (0 : ℝ) else ‖(c : ι → ℂ) x‖ ^ 2 := by
  set d : lp (fun _ : ι ↦ ℂ) 2 := c - ∑ x ∈ F, lp.single 2 x (c x)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) d
  rw [h2, Real.rpow_two] at hn; rw [hn]
  refine tsum_congr fun x ↦ ?_
  rw [Real.rpow_two, show (d : ι → ℂ) x = (c : ι → ℂ) x -
    ((∑ y ∈ F, lp.single 2 y (c y) : lp (fun _ : ι ↦ ℂ) 2) : ι → ℂ) x from rfl,
    lp_sum_single_apply]
  split_ifs <;> simp

private lemma finite_subtype_closedBall {Λ : Set ℂ} (hB : HasBoundedDiskCounts Λ) (z : ℂ)
    (r : ℝ) : {x : Λ | (x : ℂ) ∈ closedBall z r}.Finite :=
  ((hB.finite_inter_closedBall z r).preimage Subtype.val_injective.injOn).subset
    fun x hx ↦ ⟨x.property, hx⟩

private lemma card_subtype_closedBall {Λ : Set ℂ} (hB : HasBoundedDiskCounts Λ) (z : ℂ) (r : ℝ) :
    (finite_subtype_closedBall hB z r).toFinset.card = (Λ ∩ closedBall z r).ncard := by
  classical
  let hfin := hB.finite_inter_closedBall z r
  let F := (finite_subtype_closedBall hB z r).toFinset
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Finset.card_image_of_injective F Subtype.val_injective]
  congr 1; ext u
  simp only [F, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ ⟨x.property, hx⟩, fun ⟨huΛ, hur⟩ ↦ ⟨⟨u, huΛ⟩, hur, rfl⟩⟩

private lemma tendsto_exp_neg_mul_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ Real.exp (-c * ρ ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ρ : ℝ ↦ c * ρ ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun ρ : ℝ ↦ -c * ρ ^ 2) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

private lemma volume_real_closedBall_complex {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    volume.real (closedBall z r) = π * r ^ 2 := by
  rw [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma integrable_exp_neg_mul_norm_sub_sq {α : ℝ} (hα : 0 < α) (x : ℂ) :
    Integrable (fun w : ℂ ↦ Real.exp (-α * ‖w - x‖ ^ 2)) volume := by
  have h1 := (integrable_gaussianPlanarMeasure_iff hα.le).mp
    (integrable_norm_pow_gaussianPlanarMeasure hα 0)
  have h0 : Integrable (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2)) volume :=
    (h1.const_mul ((α / π)⁻¹)).congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)])
  exact h0.comp_sub_right x

/-- Every `(A, B)`-sampling set `Λ` for `BargmannFockSpace α` has bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_of_isSamplingSet_bargmannFock {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    HasBoundedDiskCounts Λ := by
  have htfae := (isBesselFamily_fockNormKernel_tfae (α := α) Λ).out 1 3
  exact htfae.mp ⟨B, (isSamplingSet_bargmannFock_iff.mp hs).isBesselFamily⟩

private lemma sampling_ncard_closedBall_ge {α : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun x : Λ ↦ fockNormKernel α x) A B)
    (hB_cnt : HasBoundedDiskCounts Λ) {K : ℕ}
    (hK : ∀ ζ : ℂ, (Λ ∩ closedBall ζ 1).Finite ∧ (Λ ∩ closedBall ζ 1).ncard ≤ K)
    {ρ r : ℝ} (hρ : 2 ≤ ρ) (hr : ρ < r) (z : ℂ) :
    let η := (B / A ^ 2) * ((2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2))
    (1 - η) * α * (r - ρ) ^ 2 ≤ ((Λ ∩ closedBall z r).ncard : ℝ) := by
  classical
  intro η
  have hpos : 0 < α := hα.out
  have hrρ : 0 < r - ρ := sub_pos.mpr hr
  have hA : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have hB_nn : 0 ≤ B := (hA.trans_le (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1).le
  let hb := hf.isBesselFamily
  let hF_fin := finite_subtype_closedBall hB_cnt z r
  let F : Finset Λ := hF_fin.toFinset
  have hF_card : F.card = (Λ ∩ closedBall z r).ncard := card_subtype_closedBall hB_cnt z r
  set U : Submodule ℂ (BargmannFockSpace α) := Submodule.span ℂ (hf.dualFamily '' (F : Set Λ))
  have : FiniteDimensional ℂ U :=
    FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image hf.dualFamily)
  have hdim_le : (Module.finrank ℂ U : ℝ) ≤ (F.card : ℝ) := by
    have h1 : Module.finrank ℂ U ≤ (hf.dualFamily '' (F : Set Λ)).toFinset.card :=
      finrank_span_le_card _
    rw [Set.toFinset_image, Finset.toFinset_coe] at h1
    exact_mod_cast h1.trans Finset.card_image_le
  have hproj_ge : ∀ w ∈ closedBall z (r - ρ),
      1 - η ≤ ‖U.starProjection (fockNormKernel α w)‖ ^ 2 := fun w hw ↦ by
    let kw := fockNormKernel α w
    let c := hb.analysisCLM kw
    let cF : lp (fun _ : Λ ↦ ℂ) 2 := ∑ x ∈ F, lp.single 2 x (c x)
    let uw : BargmannFockSpace α := hf.frameEquiv.symm (hb.synthesisCLM cF)
    have huw_mem : uw ∈ U := by
      dsimp only [uw, cF]
      rw [hb.synthesisCLM_sum_single, map_sum]
      refine Submodule.sum_mem U fun x hx ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem U _
        (Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, hf.dualFamily_apply x⟩)
    have hdiff_eq : kw - uw = hf.frameEquiv.symm (hb.synthesisCLM (c - cF)) := by
      have hkw : kw = hf.frameEquiv.symm (hb.synthesisCLM c) := by
        simpa [IsBesselFamily.frameCLM_apply, c] using (hf.frameEquiv_symm_frameCLM kw).symm
      calc kw - uw = hf.frameEquiv.symm (hb.synthesisCLM c) -
            hf.frameEquiv.symm (hb.synthesisCLM cF) := by rw [← hkw]
        _ = hf.frameEquiv.symm (hb.synthesisCLM (c - cF)) := by rw [← map_sub, ← map_sub]
    have htail_dist : ∀ x : Λ, x ∉ F → ρ ≤ ‖(x : ℂ) - w‖ := fun x hxF ↦ by
      have hx_not : (x : ℂ) ∉ closedBall z r := fun h ↦ hxF (hF_fin.mem_toFinset.mpr h)
      have hxr : r < ‖(x : ℂ) - z‖ := by simpa [mem_closedBall, dist_eq_norm] using hx_not
      have hwz : ‖w - z‖ ≤ r - ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
      have htri : ‖(x : ℂ) - z‖ ≤ ‖(x : ℂ) - w‖ + ‖w - z‖ :=
        (congrArg norm (by ring : (x : ℂ) - z = ((x : ℂ) - w) + (w - z))).trans_le (norm_add_le _ _)
      linarith
    have htail_sq : ‖c - cF‖ ^ 2 ≤
        (2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2) := by
      rw [lp_norm_sub_sum_single_sq F c]
      have hterm_eq : ∀ x : Λ, ‖(c : Λ → ℂ) x‖ ^ 2 = Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2) := fun x ↦ by
        rw [hb.analysisCLM_apply, norm_inner_fockNormKernel, ← Real.exp_natCast_mul, Nat.cast_ofNat]
        congr 1; ring
      simp_rw [hterm_eq]
      let f_ite : Λ → ℝ := fun x ↦ if x ∈ F then 0 else Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)
      have hf_fin : ∀ s : Finset Λ, ∑ x ∈ s, f_ite x ≤
          (2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2) := fun s ↦ by
        let emb : {x // x ∈ s.filter (· ∉ F)} ↪ {x : Λ // ρ ≤ ‖(x : ℂ) - w‖} :=
          ⟨fun u ↦ ⟨u.val, htail_dist u.val (Finset.mem_filter.mp u.property).2⟩, fun u₁ u₂ h ↦
            Subtype.ext (congrArg (Subtype.val : {x : Λ // ρ ≤ ‖(x : ℂ) - w‖} → Λ) h)⟩
        have hsum_eq : ∑ x ∈ s, f_ite x =
            ∑ y ∈ (s.filter (· ∉ F)).attach.map emb, Real.exp (-α * ‖(y : ℂ) - w‖ ^ 2) := by
          rw [Finset.sum_map, ← Finset.sum_filter_add_sum_filter_not s (· ∈ F)]
          have h1 : ∑ x ∈ s.filter (· ∈ F), f_ite x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2
          have h2 : ∑ x ∈ s.filter (· ∉ F), f_ite x =
              ∑ x ∈ (s.filter (· ∉ F)).attach, Real.exp (-α * ‖(x.val : ℂ) - w‖ ^ 2) := by
            rw [← Finset.sum_attach]
            exact Finset.sum_congr rfl fun x _ ↦ ite_eq_right (Finset.mem_filter.mp x.property).2
          rw [h1, zero_add, h2]; rfl
        rw [hsum_eq]
        exact ((summable_exp_neg_mul_sq_tail hpos hK w hρ).sum_le_tsum _
          fun _ _ ↦ (Real.exp_pos _).le).trans (tsum_exp_neg_mul_sq_tail_le hpos hK w hρ)
      exact (summable_of_sum_le (fun x ↦ by dsimp only [f_ite]; split_ifs <;> positivity)
        hf_fin).tsum_le_of_sum_le hf_fin
    let Sinv : BargmannFockSpace α →L[ℂ] BargmannFockSpace α := hf.frameEquiv.symm
    have hnorm_diff : ‖kw - uw‖ ≤ A⁻¹ * (√B * ‖c - cF‖) := by
      rw [hdiff_eq]
      exact (Sinv.le_opNorm (hb.synthesisCLM (c - cF))).trans
        ((mul_le_mul hf.norm_frameEquiv_symm_le (hb.synthesisCLM.le_opNorm _) (norm_nonneg _)
          (inv_nonneg.mpr hA.le)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb.norm_synthesisCLM_le (norm_nonneg _))
          (inv_nonneg.mpr hA.le)))
    have hsq_diff : ‖kw - uw‖ ^ 2 ≤ η := by
      calc ‖kw - uw‖ ^ 2 ≤ (A⁻¹ * (√B * ‖c - cF‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
        _ = (B / A ^ 2) * ‖c - cF‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hB_nn, inv_pow, div_eq_inv_mul]; ring
        _ ≤ η := mul_le_mul_of_nonneg_left htail_sq (by positivity)
    have hpy := norm_sq_sub_norm_sub_sq_le_starProjection U huw_mem (x := kw)
    rw [norm_fockNormKernel w, one_pow] at hpy
    linarith
  have hint_U := BargmannFockSpace.integrable_norm_starProjection_fockNormKernel_sq U
  have hset_le : (1 - η) * (π * (r - ρ) ^ 2) ≤
      ∫ w in closedBall z (r - ρ), ‖U.starProjection (fockNormKernel α w)‖ ^ 2 := by
    calc (1 - η) * (π * (r - ρ) ^ 2)
        = ∫ _ in closedBall z (r - ρ), (1 - η) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_complex hrρ.le z, mul_comm]
      _ ≤ ∫ w in closedBall z (r - ρ), ‖U.starProjection (fockNormKernel α w)‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            hint_U.integrableOn measurableSet_closedBall hproj_ge
  calc (1 - η) * α * (r - ρ) ^ 2
      = (α / π) * ((1 - η) * (π * (r - ρ) ^ 2)) := by field_simp [Real.pi_pos.ne']
    _ ≤ (α / π) * ∫ w : ℂ, ‖U.starProjection (fockNormKernel α w)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hset_le.trans
          (setIntegral_le_integral hint_U (ae_of_all _ fun _ ↦ sq_nonneg _))) (by positivity)
    _ = (Module.finrank ℂ U : ℝ) :=
        BargmannFockSpace.mul_integral_norm_starProjection_fockNormKernel_sq U
    _ ≤ ((Λ ∩ closedBall z r).ncard : ℝ) := hdim_le.trans_eq (by rw [hF_card])

/-- **Ramanathan–Steger sampling necessity**: every `(A, B)`-sampling set `Λ` for
`BargmannFockSpace α` (`α > 0`) satisfies `α / π ≤ lowerBeurlingDensity Λ`. -/
theorem div_pi_le_lowerBeurlingDensity_of_isSamplingSet_bargmannFock {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    α / Real.pi ≤ lowerBeurlingDensity Λ := by
  have hpos : 0 < α := hα.out
  have hB_cnt := hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs
  obtain ⟨K, hK⟩ := hB_cnt.forall_radius zero_lt_one
  have hf := isSamplingSet_bargmannFock_iff.mp hs
  let η : ℝ → ℝ := fun ρ ↦
    (B / A ^ 2) * ((2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2))
  have hρ_bound : ∀ ρ : ℝ, 2 ≤ ρ → (1 - η ρ) * (α / π) ≤ lowerBeurlingDensity Λ := fun ρ hρ ↦ by
    refine hB_cnt.le_lowerBeurlingDensity_of_eventually_le (a := -ρ) ?_
    filter_upwards [eventually_gt_atTop ρ] with r hr
    obtain ⟨z₀, -, hz₀⟩ := Nat.sInf_mem
      (s := (fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ) (univ_nonempty.image _)
    have hmin_ge : (1 - η ρ) * α * (r - ρ) ^ 2 ≤ (minDiskCount Λ r : ℝ) := by
      rw [minDiskCount_def, ← hz₀]; exact sampling_ncard_closedBall_ge hf hB_cnt hK hρ hr z₀
    exact (show (1 - η ρ) * (α / π) * (π * (r + -ρ) ^ 2) =
      (1 - η ρ) * α * (r - ρ) ^ 2 by field_simp [Real.pi_pos.ne']; ring).trans_le hmin_ge
  have hη0 : Tendsto η atTop (𝓝 0) := by
    have hexp : Tendsto (fun ρ : ℝ ↦ Real.exp (-(α / 2) * (ρ - 1) ^ 2)) atTop (𝓝 0) :=
      (tendsto_exp_neg_mul_sq_atTop (by positivity : 0 < α / 2)).comp
        (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    dsimp only [η]
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hexp)
  have htend_η : Tendsto (fun ρ : ℝ ↦ (1 - η ρ) * (α / π)) atTop (𝓝 (α / π)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη0).mul tendsto_const_nhds
  exact le_of_tendsto htend_η ((eventually_ge_atTop (2 : ℝ)).mono hρ_bound)

private lemma mul_integral_exp_neg_mul_sq_exterior {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (x : ℂ) :
    (α / π) * (∫ w in {w : ℂ | ρ ≤ ‖w - x‖}, Real.exp (-α * ‖w - x‖ ^ 2)) =
      Real.exp (-α * ρ ^ 2) := by
  let S : Set ℂ := {z : ℂ | ρ ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hSx_meas : MeasurableSet {w : ℂ | ρ ≤ ‖w - x‖} :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right x))).measurableSet
  have htrans : (∫ w in {w : ℂ | ρ ≤ ‖w - x‖}, Real.exp (-α * ‖w - x‖ ^ 2)) =
      ∫ z in S, Real.exp (-α * ‖z‖ ^ 2) := by
    rw [← integral_indicator hSx_meas, ← integral_indicator hS_meas,
      ← integral_sub_right_eq_self (S.indicator fun z ↦ Real.exp (-α * ‖z‖ ^ 2)) x]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [S, indicator_apply])
  have hint : Integrable (S.indicator fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2)) volume :=
    (by simpa using integrable_exp_neg_mul_norm_sub_sq hα 0 :
      Integrable (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2)) volume).indicator hS_meas
  rw [htrans, ← integral_indicator hS_meas, hint.integral_eq_integral_circleMap 0]
  have hslice : ∀ r > (0 : ℝ),
      r • (∫ θ in -π..π, S.indicator (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2)) (circleMap 0 r θ)) =
        (Ici ρ).indicator (fun r : ℝ ↦ 2 * π * (r * Real.exp (-α * r ^ 2))) r := fun r hr ↦ by
    have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
    by_cases hrρ : ρ ≤ r
    · have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ S := fun θ ↦ by simp [S, hn θ, hrρ]
      simp_rw [indicator_of_mem (hmem _), hn, intervalIntegral.integral_const,
        show π - -π = 2 * π by ring, smul_eq_mul, indicator_of_mem (mem_Ici.mpr hrρ)]
      ring
    · have hnmem : ∀ θ : ℝ, circleMap 0 r θ ∉ S := fun θ ↦ by simp [S, hn θ, hrρ]
      have hrρ' : r ∉ Ici ρ := by simpa using hrρ
      simp [indicator_of_notMem (hnmem _), indicator_of_notMem hrρ']
  rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hslice r (mem_Ioi.mp hr),
    setIntegral_indicator measurableSet_Ici,
    show Ioi (0 : ℝ) ∩ Ici ρ = Ici ρ from inter_eq_right.mpr (Ici_subset_Ioi.mpr hρ),
    integral_Ici_eq_integral_Ioi, integral_const_mul]
  let G : ℝ → ℝ := fun r ↦ -(1 / (2 * α)) * Real.exp (-α * r ^ 2)
  have hderiv : ∀ r ∈ Ici ρ, HasDerivAt G (r * Real.exp (-α * r ^ 2)) r := fun r _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -α * t ^ 2) (-α * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (-α)
    convert hd.exp.const_mul (-(1 / (2 * α))) using 1
    field_simp [hα.ne']
  have htend : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (tendsto_exp_neg_mul_sq_atTop hα).const_mul (-(1 / (2 * α)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg (hρ.trans (mem_Ioi.mp hr)).le (Real.exp_pos _).le) htend]
  dsimp only [G]; field_simp [hα.ne', Real.pi_pos.ne']; ring

/-- Every `M`-interpolating set `Λ` for `BargmannFockSpace α` has bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_of_isInterpolatingSet_bargmannFock {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) :
    HasBoundedDiskCounts Λ :=
  (isUniformlyDiscrete_of_isInterpolatingSet_bargmannFock hi).hasBoundedDiskCounts

private lemma interpolating_ncard_closedBall_le {α : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ} {M B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun x : Λ ↦ fockNormKernel α x) (M⁻¹ ^ 2) B)
    (hB_cnt : HasBoundedDiskCounts Λ) {ρ r : ℝ} (hρ : 0 < ρ) (hr_pos : 0 < r) (z : ℂ) :
    (1 - M ^ 2 * Real.exp (-α * ρ ^ 2)) * ((Λ ∩ closedBall z r).ncard : ℝ) ≤
      α * (r + ρ) ^ 2 := by
  classical
  have hpos : 0 < α := hα.out
  let v : Λ → BargmannFockSpace α := fun x ↦ fockNormKernel α x
  let hF_fin := finite_subtype_closedBall hB_cnt z r
  let F : Finset Λ := hF_fin.toFinset
  have hF_card : F.card = (Λ ∩ closedBall z r).ncard := card_subtype_closedBall hB_cnt z r
  set V : Submodule ℂ (BargmannFockSpace α) := Submodule.span ℂ (v '' (F : Set Λ))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image v)
  have hdim : (Module.finrank ℂ V : ℝ) = ((Λ ∩ closedBall z r).ncard : ℝ) := by
    rw [hr.finrank_span_image_eq_card F, hF_card]
  have hint_V := BargmannFockSpace.integrable_norm_starProjection_fockNormKernel_sq V
  have htrace := BargmannFockSpace.mul_integral_norm_starProjection_fockNormKernel_sq V
  let B_in : Set ℂ := closedBall z (r + ρ)
  have hin_le : (α / π) * (∫ w in B_in, ‖V.starProjection (fockNormKernel α w)‖ ^ 2) ≤
      α * (r + ρ) ^ 2 := by
    have hpt : ∀ w ∈ B_in, ‖V.starProjection (fockNormKernel α w)‖ ^ 2 ≤ 1 := fun w _ ↦ by
      have h1 := (Submodule.norm_starProjection_apply_le V (fockNormKernel α w)).trans_eq
        (norm_fockNormKernel w)
      nlinarith [norm_nonneg (V.starProjection (fockNormKernel α w))]
    calc (α / π) * (∫ w in B_in, ‖V.starProjection (fockNormKernel α w)‖ ^ 2)
        ≤ (α / π) * (∫ _ in B_in, (1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_V.integrableOn
            (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            measurableSet_closedBall hpt) (by positivity)
      _ = α * (r + ρ) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_one,
            volume_real_closedBall_complex (by positivity) z]
          field_simp [Real.pi_pos.ne']
  have hout_le : (α / π) * (∫ w in B_inᶜ, ‖V.starProjection (fockNormKernel α w)‖ ^ 2) ≤
      ((Λ ∩ closedBall z r).ncard : ℝ) * (M ^ 2 * Real.exp (-α * ρ ^ 2)) := by
    have hpt : ∀ w ∈ B_inᶜ, ‖V.starProjection (fockNormKernel α w)‖ ^ 2 ≤
        M ^ 2 * ∑ x ∈ F, Real.exp (-α * ‖w - (x : ℂ)‖ ^ 2) := fun w _ ↦ by
      have hpr := hr.norm_starProjection_span_image_sq_le F (fockNormKernel α w)
      rw [inv_pow, inv_inv] at hpr
      refine hpr.trans_eq (congrArg (M ^ 2 * ·) (Finset.sum_congr rfl fun x _ ↦ ?_))
      rw [norm_inner_fockNormKernel, norm_sub_rev, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      congr 1; ring
    have hsum_int : IntegrableOn
        (fun w : ℂ ↦ M ^ 2 * ∑ x ∈ F, Real.exp (-α * ‖w - (x : ℂ)‖ ^ 2)) B_inᶜ volume :=
      ((integrable_finsetSum F fun x _ ↦
        integrable_exp_neg_mul_norm_sub_sq hpos (x : ℂ)).const_mul (M ^ 2)).integrableOn
    have hext_sub : ∀ x ∈ F, B_inᶜ ⊆ {w : ℂ | ρ ≤ ‖w - (x : ℂ)‖} := fun x hx w hw ↦ by
      have hw_gt : r + ρ < ‖w - z‖ := by
        simpa [B_in, mem_compl_iff, mem_closedBall, dist_eq_norm] using hw
      have hxz : ‖(x : ℂ) - z‖ ≤ r := by
        simpa [mem_closedBall, dist_eq_norm] using hF_fin.mem_toFinset.mp hx
      change ρ ≤ ‖w - (x : ℂ)‖
      have htri : ‖w - z‖ ≤ ‖w - (x : ℂ)‖ + ‖(x : ℂ) - z‖ :=
        (congrArg norm (by ring : w - z = (w - (x : ℂ)) + ((x : ℂ) - z))).trans_le (norm_add_le _ _)
      linarith
    calc (α / π) * (∫ w in B_inᶜ, ‖V.starProjection (fockNormKernel α w)‖ ^ 2)
        ≤ (α / π) * ∫ w in B_inᶜ, M ^ 2 * ∑ x ∈ F, Real.exp (-α * ‖w - (x : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_V.integrableOn hsum_int
            measurableSet_closedBall.compl hpt) (by positivity)
      _ = M ^ 2 * ∑ x ∈ F, (α / π) * ∫ w in B_inᶜ, Real.exp (-α * ‖w - (x : ℂ)‖ ^ 2) := by
          rw [integral_const_mul, integral_finsetSum F fun x _ ↦
            (integrable_exp_neg_mul_norm_sub_sq hpos (x : ℂ)).integrableOn,
            ← mul_assoc, mul_comm (α / π) (M ^ 2), mul_assoc, Finset.mul_sum]
      _ ≤ M ^ 2 * ∑ x ∈ F, (α / π) *
            ∫ w in {w : ℂ | ρ ≤ ‖w - (x : ℂ)‖}, Real.exp (-α * ‖w - (x : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (setIntegral_mono_set
              (integrable_exp_neg_mul_norm_sub_sq hpos (x : ℂ)).integrableOn
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hext_sub x hx).eventuallySubset)
              (by positivity)) (sq_nonneg M)
      _ = ((Λ ∩ closedBall z r).ncard : ℝ) * (M ^ 2 * Real.exp (-α * ρ ^ 2)) := by
          simp_rw [mul_integral_exp_neg_mul_sq_exterior hpos hρ]
          rw [Finset.sum_const, nsmul_eq_mul, hF_card]; ring
  have htot : ((Λ ∩ closedBall z r).ncard : ℝ) =
      (α / π) * (∫ w in B_in, ‖V.starProjection (fockNormKernel α w)‖ ^ 2) +
        (α / π) * (∫ w in B_inᶜ, ‖V.starProjection (fockNormKernel α w)‖ ^ 2) := by
    rw [← mul_add, integral_add_compl (s := B_in) measurableSet_closedBall hint_V, htrace, hdim]
  linarith

/-- **Ramanathan–Steger interpolation necessity**: every `M`-interpolating set `Λ` for
`BargmannFockSpace α` (`α > 0`) satisfies `upperBeurlingDensity Λ ≤ α / π`. -/
theorem upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock
    {α : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ} {M : ℝ}
    (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) :
    upperBeurlingDensity Λ ≤ α / Real.pi := by
  have hpos : 0 < α := hα.out
  have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
  have hB_cnt := hasBoundedDiskCounts_of_isInterpolatingSet_bargmannFock hi
  let v : Λ → BargmannFockSpace α := fun x ↦ fockNormKernel α x
  obtain ⟨B₀, hB₀⟩ := exists_isBesselFamily_of_isInterpolatingSet_bargmannFock hi
  let B := max B₀ (M⁻¹ ^ 2)
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) (x : ℂ)) = v :=
    funext fun x ↦ normKerFun_bargmannFockSpace α x
  have hB : InnerProductSpace.IsBesselFamily ℂ
      (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) x) B := by
    rw [hfun]; exact hB₀.mono (le_max_left _ _)
  have hr : InnerProductSpace.IsRieszSequence ℂ v (M⁻¹ ^ 2) B := by
    rw [← hfun]
    exact (RKHS.isInterpolatingSet_iff_isRieszSequence
      (fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero α z) hB hM (le_max_right _ _)).mp hi
  have hρ_bound : ∀ ρ : ℝ, 0 < ρ → M ^ 2 * Real.exp (-α * ρ ^ 2) < 1 →
      upperBeurlingDensity Λ ≤ (α / π) / (1 - M ^ 2 * Real.exp (-α * ρ ^ 2)) :=
    fun ρ hρ hM_exp ↦ by
      have h1m_pos : 0 < 1 - M ^ 2 * Real.exp (-α * ρ ^ 2) := sub_pos.mpr hM_exp
      refine hB_cnt.upperBeurlingDensity_le_of_eventually_le (a := ρ) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr_pos
      have hfl : maxDiskCount Λ r ≤ ⌊α * (r + ρ) ^ 2 / (1 - M ^ 2 * Real.exp (-α * ρ ^ 2))⌋₊ :=
        (maxDiskCount_le_iff hB_cnt hr_pos).mpr fun z ↦ Nat.le_floor
          ((le_div_iff₀ h1m_pos).mpr
            (by linarith [interpolating_ncard_closedBall_le hr hB_cnt hρ hr_pos z]))
      have hmax_le : (maxDiskCount Λ r : ℝ) ≤
          α * (r + ρ) ^ 2 / (1 - M ^ 2 * Real.exp (-α * ρ ^ 2)) :=
        (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by positivity))
      exact hmax_le.trans_eq (by field_simp [Real.pi_pos.ne', h1m_pos.ne'])
  have htend_exp : Tendsto (fun ρ : ℝ ↦ M ^ 2 * Real.exp (-α * ρ ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_sq_atTop hpos).const_mul (M ^ 2)
  have htend_rhs : Tendsto (fun ρ : ℝ ↦ (α / π) / (1 - M ^ 2 * Real.exp (-α * ρ ^ 2)))
      atTop (𝓝 (α / π)) := by
    have h0 : Tendsto (fun ρ : ℝ ↦ (α / π) / (1 - M ^ 2 * Real.exp (-α * ρ ^ 2)))
        atTop (𝓝 ((α / π) / (1 - 0))) :=
      Filter.Tendsto.div tendsto_const_nhds (tendsto_const_nhds.sub htend_exp) (by norm_num)
    simpa using h0
  have hev_lt : ∀ᶠ ρ : ℝ in atTop, M ^ 2 * Real.exp (-α * ρ ^ 2) < 1 :=
    htend_exp.eventually (gt_mem_nhds zero_lt_one)
  exact ge_of_tendsto htend_rhs
    ((eventually_gt_atTop (0 : ℝ)).and hev_lt |>.mono fun ρ ⟨hρ, hlt⟩ ↦ hρ_bound ρ hρ hlt)

/-- **Coherent-state Riesz-basis characterization**: `(fockNormKernel α x)_{x ∈ Λ}` is a Riesz
basis of `BargmannFockSpace α` iff `Λ` is simultaneously a sampling set and an interpolating set
for `BargmannFockSpace α`. -/
theorem exists_isRieszBasis_fockNormKernel_iff_sampling_and_interpolating
    {α : ℝ} [Fact (0 < α)] (Λ : Set ℂ) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun x : Λ ↦ fockNormKernel α x) A B) ↔
      (∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) ∧
        (∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) := by
  let v : Λ → BargmannFockSpace α := fun x ↦ fockNormKernel α x
  refine ⟨fun ⟨A, B, hb⟩ ↦ ⟨⟨A, B, isSamplingSet_bargmannFock_iff.mpr hb.isHilbertFrame⟩,
      (exists_isInterpolatingSet_bargmannFock_iff_exists_isRieszSequence Λ).mpr
        ⟨A, B, (InnerProductSpace.isRieszBasis_iff.mp hb).1⟩⟩,
    fun ⟨⟨A₁, B₁, hs⟩, hi⟩ ↦ ?_⟩
  obtain ⟨A, B, hr⟩ := (exists_isInterpolatingSet_bargmannFock_iff_exists_isRieszSequence Λ).mp hi
  have hf : InnerProductSpace.IsHilbertFrame ℂ v A₁ B₁ := isSamplingSet_bargmannFock_iff.mp hs
  let W : Submodule ℂ (BargmannFockSpace α) := Submodule.span ℂ (Set.range v)
  have hbot : Wᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun g hg ↦
    hf.eq_zero_of_forall_inner_eq_zero fun x ↦
      (Submodule.mem_orthogonal W g).mp hg (v x) (Submodule.subset_span ⟨x, rfl⟩)
  have hd : Dense (W : Set (BargmannFockSpace α)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
    simp [hbot]
  exact ⟨A, B, InnerProductSpace.isRieszBasis_iff.mpr ⟨hr, hd⟩⟩

/-- **Critical Nyquist–Beurling pinch**: if `Λ ⊆ ℂ` is simultaneously an `(A, B)`-sampling set and
an `M`-interpolating set for `BargmannFockSpace α`, then
`lowerBeurlingDensity Λ = α / π` and `upperBeurlingDensity Λ = α / π`. -/
theorem beurlingDensity_eq_div_pi_of_sampling_and_interpolating {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} {A B M : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B)
    (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) :
    lowerBeurlingDensity Λ = α / Real.pi ∧ upperBeurlingDensity Λ = α / Real.pi := by
  have hlow := div_pi_le_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs
  have hupp := upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock hi
  have hmid := lowerBeurlingDensity_le_upperBeurlingDensity
    (hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs)
  exact ⟨le_antisymm (hmid.trans hupp) hlow, le_antisymm hupp (hlow.trans hmid)⟩

/-- **Critical Beurling density of coherent-state Riesz bases**: if `(fockNormKernel α x)_{x ∈ Λ}`
is an `(A, B)`-Riesz basis of `BargmannFockSpace α`, then
`lowerBeurlingDensity Λ = α / π` and `upperBeurlingDensity Λ = α / π`. -/
theorem beurlingDensity_eq_div_pi_of_isRieszBasis_fockNormKernel {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℂ (fun x : Λ ↦ fockNormKernel α x) A B) :
    lowerBeurlingDensity Λ = α / Real.pi ∧ upperBeurlingDensity Λ = α / Real.pi := by
  obtain ⟨⟨_, _, hs⟩, ⟨_, hi⟩⟩ :=
    (exists_isRieszBasis_fockNormKernel_iff_sampling_and_interpolating Λ).mp ⟨A, B, hb⟩
  exact beurlingDensity_eq_div_pi_of_sampling_and_interpolating hs hi

end RamanathanSteger

end Complex
