module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PaperLib.Analysis.Convex.HessianTaylor

/-!
# Interval Jensen Inequalities, Second-Order Uniform Convexity, and Probability Power Means

This module extends Mathlib's integral Jensen inequalities (`Mathlib.Analysis.Convex.Integral`) to
arbitrary convex subsets (intervals) `I ⊆ ℝ` without closedness or endpoint continuity
hypotheses, establishes 1D second-order quadratic lower bounds from
`Convex.quadratic_le_taylorRemainder_of_convex`, and proves probability-measure power-mean
(Lyapunov) monotonicity with its exact equality characterization.

## Main declarations

* `PaperLib.Convex.average_mem_real`, `PaperLib.Convex.integral_mem_real`: the mean of an
  integrable real function taking values a.e. in an arbitrary convex set `I : Set ℝ` lies in `I`.
* `PaperLib.ConvexOn.exists_affine_le_of_mem_interior`,
  `PaperLib.StrictConvexOn.exists_affine_lt_of_mem_interior`: supporting affine minorants at
  interior points of `I` without continuity assumptions.
* `PaperLib.ConvexOn.map_average_le_real`, `PaperLib.ConvexOn.map_integral_le_real`,
  `PaperLib.ConcaveOn.le_map_average_real`, `PaperLib.ConcaveOn.le_map_integral_real`: 1D interval
  Jensen inequalities on arbitrary intervals `I ⊆ ℝ`.
* `PaperLib.StrictConvexOn.ae_eq_const_or_map_average_lt_real`,
  `PaperLib.StrictConvexOn.ae_eq_const_or_map_integral_lt_real`,
  `PaperLib.StrictConvexOn.map_average_eq_iff_real`,
  `PaperLib.StrictConvexOn.map_integral_eq_iff_real`,
  `PaperLib.StrictConcaveOn.ae_eq_const_or_lt_map_average_real`,
  `PaperLib.StrictConcaveOn.map_average_eq_iff_real`,
  `PaperLib.StrictConcaveOn.map_integral_eq_iff_real`: strict interval Jensen inequalities and
  a.e. constancy characterizations of equality.
* `PaperLib.ContDiffOn.le_add_deriv_add_half_sq_of_second_deriv_ge`: quadratic lower bound from a
  uniform lower bound `α ≤ deriv (deriv f)` on a convex subinterval.
* `PaperLib.MeasureTheory.integral_rpow_le_rpow_of_le`,
  `PaperLib.MeasureTheory.integral_rpow_lt_rpow_of_lt`,
  `PaperLib.MeasureTheory.integral_rpow_eq_rpow_iff`: probability-measure power-mean monotonicity
  for `0 < q ≤ p` and exact strictness/equality characterization.

## References

* D. S. Mitrinović, J. E. Pečarić, A. M. Fink, *Classical and New Inequalities in Analysis*,
  Mathematics and Its Applications, Vol. 61, Springer Netherlands, 1993,
  doi:10.1007/978-94-017-1043-5.
* P. S. Bullen, *Handbook of Means and Their Inequalities*, Mathematics and Its Applications,
  Vol. 560, Springer Netherlands, 2003, doi:10.1007/978-94-017-0399-4.
* P. D. Johnson, R. N. Mohapatra, Shankhadeep Mondal, *Inequalities for Pairs of Measure Spaces
  and Applications*, arXiv:2603.06241 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib

section IntervalContainment

private lemma ae_eq_const_of_ae_le_and_average {V : Type*} [MeasurableSpace V] {μ : Measure V}
    [IsFiniteMeasure μ] {f : V → ℝ} (hf_int : Integrable f μ)
    (h_le : ∀ᵐ v ∂μ, (⨍ x, f x ∂μ) ≤ f v) :
    f =ᵐ[μ] Function.const V (⨍ x, f x ∂μ) := by
  set m := ⨍ x, f x ∂μ
  have h_nn : 0 ≤ᵐ[μ] fun v ↦ f v - m := h_le.mono fun _ hv ↦ sub_nonneg.mpr hv
  have h_sub_int : Integrable (fun v ↦ f v - m) μ := hf_int.sub (integrable_const m)
  have h_int_zero : ∫ v, (f v - m) ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const m), integral_const, smul_eq_mul]
    have h_avg : μ.real Set.univ * m = ∫ a, f a ∂μ := by
      simpa only [smul_eq_mul] using (measure_smul_average (μ := μ) f)
    linarith
  have h_ae := (integral_eq_zero_iff_of_nonneg_ae h_nn h_sub_int).mp h_int_zero
  exact h_ae.mono fun _ hv ↦ sub_eq_zero.mp hv

private lemma ae_eq_const_of_le_ae_and_average {V : Type*} [MeasurableSpace V] {μ : Measure V}
    [IsFiniteMeasure μ] {f : V → ℝ} (hf_int : Integrable f μ)
    (h_ge : ∀ᵐ v ∂μ, f v ≤ ⨍ x, f x ∂μ) :
    f =ᵐ[μ] Function.const V (⨍ x, f x ∂μ) := by
  have h_le : ∀ᵐ v ∂μ, (⨍ x, (-f) x ∂μ) ≤ (-f) v := by
    filter_upwards [h_ge] with v hv
    simpa [average_neg] using neg_le_neg hv
  have h_neg := ae_eq_const_of_ae_le_and_average hf_int.neg h_le
  filter_upwards [h_neg] with v hv
  simpa [average_neg] using congrArg Neg.neg hv

private lemma mem_interior_of_lt_of_lt_convex_real {I : Set ℝ} (hI : Convex ℝ I) {x a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hax : a < x) (hxb : x < b) : x ∈ interior I :=
  mem_interior.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans (hI.ordConnected.out ha hb),
    isOpen_Ioo, ⟨hax, hxb⟩⟩

private lemma convex_real_endpoint_trichotomy {I : Set ℝ} (hI : Convex ℝ I) {x : ℝ} :
    x ∈ interior I ∨ (∀ y ∈ I, x ≤ y) ∨ (∀ y ∈ I, y ≤ x) := by
  by_cases hx_int : x ∈ interior I
  · exact Or.inl hx_int
  by_cases h_left : ∃ a ∈ I, a < x
  · by_cases h_right : ∃ b ∈ I, x < b
    · rcases h_left with ⟨a, ha, hax⟩
      rcases h_right with ⟨b, hb, hxb⟩
      exact absurd (mem_interior_of_lt_of_lt_convex_real hI ha hb hax hxb) hx_int
    · push Not at h_right
      exact Or.inr (Or.inr h_right)
  · push Not at h_left
    exact Or.inr (Or.inl h_left)

/-- The average of an integrable real-valued function taking values `μ`-a.e. in an arbitrary
convex set `I : Set ℝ` (not necessarily closed) belongs to `I`. -/
theorem Convex.average_mem_real {V : Type*} [MeasurableSpace V] {μ : Measure V}
    [IsFiniteMeasure μ] [NeZero μ] {I : Set ℝ} (hI : Convex ℝ I) {f : V → ℝ}
    (hf_mem : ∀ᵐ v ∂μ, f v ∈ I) (hf_int : Integrable f μ) :
    (⨍ v, f v ∂μ) ∈ I := by
  by_contra hm
  set m := ⨍ v, f v ∂μ
  have h_trich := convex_real_endpoint_trichotomy hI (x := m)
  rcases h_trich with hm_int | h_lower | h_upper
  · exact hm (interior_subset hm_int)
  · have h_lt : ∀ y ∈ I, m < y := fun y hy ↦ lt_of_le_of_ne (h_lower y hy) (fun heq ↦ hm (heq ▸ hy))
    have h_ae_const := ae_eq_const_of_ae_le_and_average hf_int
      (hf_mem.mono fun _ hv ↦ (h_lt _ hv).le)
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := (hf_mem.and h_ae_const).exists
    exact (h_lt _ hv₀).ne' hv₀_eq
  · have h_gt : ∀ y ∈ I, y < m := fun y hy ↦ lt_of_le_of_ne (h_upper y hy) (fun heq ↦ hm (heq ▸ hy))
    have h_ae_const := ae_eq_const_of_le_ae_and_average hf_int
      (hf_mem.mono fun _ hv ↦ (h_gt _ hv).le)
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := (hf_mem.and h_ae_const).exists
    exact (h_gt _ hv₀).ne hv₀_eq

/-- The integral of an integrable real-valued function on a probability space taking values a.e.
in an arbitrary convex set `I : Set ℝ` belongs to `I`. -/
theorem Convex.integral_mem_real {V : Type*} [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {f : V → ℝ}
    (hf_mem : ∀ᵐ v ∂μ, f v ∈ I) (hf_int : Integrable f μ) :
    (∫ v, f v ∂μ) ∈ I := by
  simpa only [average_eq_integral] using Convex.average_mem_real hI hf_mem hf_int

end IntervalContainment

section SupportingLines

private lemma exists_left_right_mem_of_mem_interior {I : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) :
    ∃ r > 0, x₀ - r ∈ I ∧ x₀ + r ∈ I := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  refine ⟨ε / 2, by positivity, ?_, ?_⟩
  · exact interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x₀ - ε / 2 - x₀ = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith))
  · exact interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x₀ + ε / 2 - x₀ = ε / 2 by ring,
        abs_of_pos (by positivity)]
      linarith))

private lemma convexOn_leftSlope_le_rightSlope {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {x₀ x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxx₀ : x < x₀) (hx₀y : x₀ < y) :
    (f x₀ - f x) / (x₀ - x) ≤ (f y - f x₀) / (y - x₀) :=
  hf.slope_mono_adjacent hx hy hxx₀ hx₀y

/-- A convex function `f : ℝ → ℝ` on an arbitrary convex set `I` admits a supporting affine
minorant at every interior point `x₀ ∈ interior I`, without requiring continuity. -/
theorem ConvexOn.exists_affine_le_of_mem_interior {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) :
    ∃ m : ℝ, ∀ y ∈ I, f x₀ + m * (y - x₀) ≤ f y := by
  obtain ⟨r, hr, h_left, h_right⟩ := exists_left_right_mem_of_mem_interior hx₀
  let S : Set ℝ := { s : ℝ | ∃ x ∈ I, x < x₀ ∧ s = (f x₀ - f x) / (x₀ - x) }
  have hS_ne : S.Nonempty :=
    ⟨(f x₀ - f (x₀ - r)) / (x₀ - (x₀ - r)), x₀ - r, h_left, by linarith, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(f (x₀ + r) - f x₀) / ((x₀ + r) - x₀), ?_⟩
    rintro s ⟨x, hx, hxx₀, rfl⟩
    exact convexOn_leftSlope_le_rightSlope hf hx h_right hxx₀ (by linarith)
  refine ⟨sSup S, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hyx₀ | rfl | hx₀y
  · have hmem : (f x₀ - f y) / (x₀ - y) ∈ S := ⟨y, hy, hyx₀, rfl⟩
    have hle : (f x₀ - f y) / (x₀ - y) ≤ sSup S := le_csSup hS_bdd hmem
    have hpos : 0 < x₀ - y := sub_pos.mpr hyx₀
    rw [div_le_iff₀ hpos] at hle
    linarith
  · simp
  · have hle : sSup S ≤ (f y - f x₀) / (y - x₀) := by
      refine csSup_le hS_ne ?_
      rintro s ⟨x, hx, hxx₀, rfl⟩
      exact convexOn_leftSlope_le_rightSlope hf hx hy hxx₀ hx₀y
    have hpos : 0 < y - x₀ := sub_pos.mpr hx₀y
    rw [le_div_iff₀ hpos] at hle
    linarith

/-- A strictly convex function `f : ℝ → ℝ` on an arbitrary convex set `I` lies strictly above a
supporting affine line at every interior point `x₀ ∈ interior I` away from `x₀`, without
requiring continuity. -/
theorem StrictConvexOn.exists_affine_lt_of_mem_interior {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) :
    ∃ m : ℝ, ∀ y ∈ I, y ≠ x₀ → f x₀ + m * (y - x₀) < f y := by
  obtain ⟨r, hr, h_left, h_right⟩ := exists_left_right_mem_of_mem_interior hx₀
  let S : Set ℝ := { s : ℝ | ∃ x ∈ I, x < x₀ ∧ s = (f x₀ - f x) / (x₀ - x) }
  have hS_ne : S.Nonempty :=
    ⟨(f x₀ - f (x₀ - r)) / (x₀ - (x₀ - r)), x₀ - r, h_left, by linarith, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(f (x₀ + r) - f x₀) / ((x₀ + r) - x₀), ?_⟩
    rintro s ⟨x, hx, hxx₀, rfl⟩
    exact convexOn_leftSlope_le_rightSlope hf.convexOn hx h_right hxx₀ (by linarith)
  refine ⟨sSup S, fun y hy hy_ne ↦ ?_⟩
  rcases lt_or_gt_of_ne hy_ne with hyx₀ | hx₀y
  · let z := (y + x₀) / 2
    have hz : z ∈ I := hf.1.ordConnected.out hy (interior_subset hx₀)
      ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hyz : y < z := by dsimp [z]; linarith
    have hzx₀ : z < x₀ := by dsimp [z]; linarith
    have hstrict := hf.secant_strict_mono (interior_subset hx₀) hy hz hyx₀.ne hzx₀.ne hyz
    have hslope_eq : (f y - f x₀) / (y - x₀) = (f x₀ - f y) / (x₀ - y) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have hslope_eq' : (f z - f x₀) / (z - x₀) = (f x₀ - f z) / (x₀ - z) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have hz_mem : (f x₀ - f z) / (x₀ - z) ∈ S := ⟨z, hz, hzx₀, rfl⟩
    have hlt : (f x₀ - f y) / (x₀ - y) < sSup S := by
      rw [← hslope_eq]
      exact hstrict.trans_le (hslope_eq' ▸ le_csSup hS_bdd hz_mem)
    have hpos : 0 < x₀ - y := sub_pos.mpr hyx₀
    rw [div_lt_iff₀ hpos] at hlt
    linarith
  · let z := (x₀ + y) / 2
    have hz : z ∈ I := hf.1.ordConnected.out (interior_subset hx₀) hy
      ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hx₀z : x₀ < z := by dsimp [z]; linarith
    have hzy : z < y := by dsimp [z]; linarith
    have hle : sSup S ≤ (f z - f x₀) / (z - x₀) := by
      refine csSup_le hS_ne ?_
      rintro s ⟨x, hx, hxx₀, rfl⟩
      exact convexOn_leftSlope_le_rightSlope hf.convexOn hx hz hxx₀ hx₀z
    have hstrict := hf.secant_strict_mono (interior_subset hx₀) hz hy hx₀z.ne' hx₀y.ne' hzy
    have hlt : sSup S < (f y - f x₀) / (y - x₀) := hle.trans_lt hstrict
    have hpos : 0 < y - x₀ := sub_pos.mpr hx₀y
    rw [lt_div_iff₀ hpos] at hlt
    linarith

end SupportingLines

section IntervalJensen

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} {I : Set ℝ} {δ : V → ℝ}

/-- **1D interval Jensen inequality (average form)**: for a finite nonzero measure `μ`, a convex
function `g : ℝ → ℝ` on an arbitrary convex set `I : Set ℝ` (not necessarily closed or with `g`
continuous at endpoints), and integrable `δ` and `g ∘ δ` with `δ v ∈ I` a.e., we have
`g (⨍ v, δ v ∂μ) ≤ ⨍ v, g (δ v) ∂μ`. -/
theorem ConvexOn.map_average_le_real [IsFiniteMeasure μ] [NeZero μ] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    g (⨍ v, δ v ∂μ) ≤ ⨍ v, g (δ v) ∂μ := by
  set m := ⨍ v, δ v ∂μ
  rcases convex_real_endpoint_trichotomy hg.1 (x := m) with hm_int | h_lower | h_upper
  · obtain ⟨slope, h_aff⟩ := ConvexOn.exists_affine_le_of_mem_interior hg hm_int
    have h_ae : ∀ᵐ v ∂μ, g m + slope * (δ v - m) ≤ g (δ v) :=
      hmem.mono fun _ hv ↦ h_aff _ hv
    have h_aff_int : Integrable (fun v ↦ g m + slope * (δ v - m)) μ :=
      (integrable_const _).add ((hδ.sub (integrable_const m)).const_mul slope)
    have h_avg_le : ⨍ v, (g m + slope * (δ v - m)) ∂μ ≤ ⨍ v, g (δ v) ∂μ := by
      rw [average_eq, average_eq]
      exact smul_le_smul_of_nonneg_left (integral_mono_ae h_aff_int hgδ h_ae)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)
    have h_avg_eq : ⨍ v, (g m + slope * (δ v - m)) ∂μ = g m := by
      have h_lin : ∀ v, g m + slope * (δ v - m) = slope * δ v + (g m - slope * m) :=
        fun _ ↦ by ring
      simp_rw [h_lin, average_eq, smul_eq_mul]
      rw [integral_add (hδ.const_mul slope) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, mul_add]
      have hm_eq : m = (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ := by
        simp only [m, average_eq, smul_eq_mul]
      have hμ_ne : μ.real Set.univ ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨NeZero.ne _, measure_ne_top μ _⟩
      calc (μ.real Set.univ)⁻¹ * (slope * ∫ v, δ v ∂μ) +
            (μ.real Set.univ)⁻¹ * (μ.real Set.univ * (g m - slope * m))
          = slope * ((μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ) + (g m - slope * m) := by
            field_simp [hμ_ne]
        _ = g m := by rw [← hm_eq]; ring
    exact h_avg_eq ▸ h_avg_le
  · have h_const := ae_eq_const_of_ae_le_and_average hδ (hmem.mono fun _ hv ↦ h_lower _ hv)
    have h_comp : (fun v ↦ g (δ v)) =ᵐ[μ] fun _ ↦ g m :=
      h_const.mono fun _ hv ↦ congrArg g hv
    rw [average_congr h_comp, average_const]
  · have h_const := ae_eq_const_of_le_ae_and_average hδ (hmem.mono fun _ hv ↦ h_upper _ hv)
    have h_comp : (fun v ↦ g (δ v)) =ᵐ[μ] fun _ ↦ g m :=
      h_const.mono fun _ hv ↦ congrArg g hv
    rw [average_congr h_comp, average_const]

/-- **1D interval Jensen inequality (probability-integral form)**. -/
theorem ConvexOn.map_integral_le_real [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    g (∫ v, δ v ∂μ) ≤ ∫ v, g (δ v) ∂μ := by
  simpa only [average_eq_integral] using ConvexOn.map_average_le_real hg hmem hδ hgδ

/-- **1D interval Jensen inequality for concave functions (average form)**. -/
theorem ConcaveOn.le_map_average_real [IsFiniteMeasure μ] [NeZero μ] {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    ⨍ v, g (δ v) ∂μ ≤ g (⨍ v, δ v ∂μ) := by
  have h := ConvexOn.map_average_le_real hg.neg hmem hδ hgδ.neg
  have h_neg : (⨍ v, (-g) (δ v) ∂μ) = -(⨍ v, g (δ v) ∂μ) := average_neg μ (fun v ↦ g (δ v))
  change -g (⨍ v, δ v ∂μ) ≤ ⨍ v, (-g) (δ v) ∂μ at h
  rw [h_neg] at h
  exact neg_le_neg_iff.mp h

/-- **1D interval Jensen inequality for concave functions (probability-integral form)**. -/
theorem ConcaveOn.le_map_integral_real [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    ∫ v, g (δ v) ∂μ ≤ g (∫ v, δ v ∂μ) := by
  simpa only [average_eq_integral] using ConcaveOn.le_map_average_real hg hmem hδ hgδ

/-- **Strict 1D interval Jensen inequality (average form)**: for a strictly convex function
`g : ℝ → ℝ` on an arbitrary convex set `I : Set ℝ`, either `δ` is `μ`-a.e. constant equal to its
average or `g (⨍ v, δ v ∂μ) < ⨍ v, g (δ v) ∂μ`. -/
theorem StrictConvexOn.ae_eq_const_or_map_average_lt_real [IsFiniteMeasure μ] [NeZero μ]
    {g : ℝ → ℝ} (hg : StrictConvexOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    δ =ᵐ[μ] Function.const V (⨍ v, δ v ∂μ) ∨ g (⨍ v, δ v ∂μ) < ⨍ v, g (δ v) ∂μ := by
  set m := ⨍ v, δ v ∂μ
  rcases convex_real_endpoint_trichotomy hg.1 (x := m) with hm_int | h_lower | h_upper
  · by_cases hlt : g m < ⨍ v, g (δ v) ∂μ
    · exact Or.inr hlt
    · refine Or.inl ?_
      have hle : ⨍ v, g (δ v) ∂μ ≤ g m := not_lt.mp hlt
      have heq : ⨍ v, g (δ v) ∂μ = g m :=
        le_antisymm hle (ConvexOn.map_average_le_real hg.convexOn hmem hδ hgδ)
      obtain ⟨slope, h_aff⟩ := StrictConvexOn.exists_affine_lt_of_mem_interior hg hm_int
      let diff : V → ℝ := fun v ↦ g (δ v) - (g m + slope * (δ v - m))
      have h_nn : 0 ≤ᵐ[μ] diff := hmem.mono fun v hv ↦ by
        rcases eq_or_ne (δ v) m with heq_v | hne_v
        · simp [diff, heq_v]
        · exact sub_nonneg.mpr (h_aff _ hv hne_v).le
      have h_diff_int : Integrable diff μ :=
        hgδ.sub ((integrable_const _).add ((hδ.sub (integrable_const m)).const_mul slope))
      have h_int_aff : ∫ v, (g m + slope * (δ v - m)) ∂μ = μ.real Set.univ * g m := by
        have h_lin : ∀ v, g m + slope * (δ v - m) = slope * δ v + (g m - slope * m) :=
          fun _ ↦ by ring
        simp_rw [h_lin]
        rw [integral_add (hδ.const_mul slope) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        have hm_eq : ∫ a, δ a ∂μ = μ.real Set.univ * m := by
          simpa only [smul_eq_mul] using (measure_smul_average (μ := μ) δ).symm
        rw [hm_eq]
        ring
      have h_int_eq : ∫ v, diff v ∂μ = 0 := by
        have h_sub : ∫ v, diff v ∂μ =
            ∫ v, g (δ v) ∂μ - ∫ v, (g m + slope * (δ v - m)) ∂μ :=
          integral_sub hgδ
            ((integrable_const _).add ((hδ.sub (integrable_const m)).const_mul slope))
        have hg_eq : ∫ v, g (δ v) ∂μ = μ.real Set.univ * g m := by
          simpa only [smul_eq_mul, heq] using
            (measure_smul_average (μ := μ) (fun v ↦ g (δ v))).symm
        linarith [h_sub, h_int_aff, hg_eq]
      have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_nn h_diff_int).mp h_int_eq
      filter_upwards [hmem, h_ae_zero] with v hv_mem hv_zero
      by_contra hne
      exact (sub_pos.mpr (h_aff _ hv_mem hne)).ne' hv_zero
  · exact Or.inl (ae_eq_const_of_ae_le_and_average hδ (hmem.mono fun _ hv ↦ h_lower _ hv))
  · exact Or.inl (ae_eq_const_of_le_ae_and_average hδ (hmem.mono fun _ hv ↦ h_upper _ hv))

/-- **Equality case of 1D interval Jensen (average form)** for strictly convex functions. -/
theorem StrictConvexOn.map_average_eq_iff_real [IsFiniteMeasure μ] [NeZero μ]
    {g : ℝ → ℝ} (hg : StrictConvexOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    ⨍ v, g (δ v) ∂μ = g (⨍ v, δ v ∂μ) ↔ δ =ᵐ[μ] Function.const V (⨍ v, δ v ∂μ) := by
  constructor
  · intro heq
    rcases StrictConvexOn.ae_eq_const_or_map_average_lt_real hg hmem hδ hgδ with hconst | hlt
    · exact hconst
    · exact absurd heq hlt.ne'
  · intro hconst
    have hcomp : (fun v ↦ g (δ v)) =ᵐ[μ] fun _ ↦ g (⨍ v, δ v ∂μ) :=
      hconst.mono fun _ hv ↦ congrArg g hv
    rw [average_congr hcomp, average_const]

/-- **Strict 1D interval Jensen inequality (probability-integral form)**. -/
theorem StrictConvexOn.ae_eq_const_or_map_integral_lt_real [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : StrictConvexOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    δ =ᵐ[μ] Function.const V (∫ v, δ v ∂μ) ∨ g (∫ v, δ v ∂μ) < ∫ v, g (δ v) ∂μ := by
  simpa only [average_eq_integral] using
    StrictConvexOn.ae_eq_const_or_map_average_lt_real hg hmem hδ hgδ

/-- **Equality case of 1D interval Jensen (probability-integral form)** for strictly convex
functions. -/
theorem StrictConvexOn.map_integral_eq_iff_real [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : StrictConvexOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    ∫ v, g (δ v) ∂μ = g (∫ v, δ v ∂μ) ↔ δ =ᵐ[μ] Function.const V (∫ v, δ v ∂μ) := by
  simpa only [average_eq_integral] using
    StrictConvexOn.map_average_eq_iff_real hg hmem hδ hgδ

/-- **Strict 1D interval Jensen inequality for strictly concave functions (average form)**. -/
theorem StrictConcaveOn.ae_eq_const_or_lt_map_average_real [IsFiniteMeasure μ] [NeZero μ]
    {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    δ =ᵐ[μ] Function.const V (⨍ v, δ v ∂μ) ∨ ⨍ v, g (δ v) ∂μ < g (⨍ v, δ v ∂μ) := by
  have h := StrictConvexOn.ae_eq_const_or_map_average_lt_real hg.neg hmem hδ hgδ.neg
  refine h.imp_right fun hlt ↦ ?_
  have h_neg : (⨍ v, (-g) (δ v) ∂μ) = -(⨍ v, g (δ v) ∂μ) := average_neg μ (fun v ↦ g (δ v))
  change (-g) (⨍ v, δ v ∂μ) < ⨍ v, (-g) (δ v) ∂μ at hlt
  rw [h_neg] at hlt
  exact neg_lt_neg_iff.mp hlt

/-- **Equality case of 1D interval Jensen (average form)** for strictly concave functions. -/
theorem StrictConcaveOn.map_average_eq_iff_real [IsFiniteMeasure μ] [NeZero μ]
    {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    ⨍ v, g (δ v) ∂μ = g (⨍ v, δ v ∂μ) ↔ δ =ᵐ[μ] Function.const V (⨍ v, δ v ∂μ) := by
  have h := StrictConvexOn.map_average_eq_iff_real hg.neg hmem hδ hgδ.neg
  have h_neg : (⨍ v, (-g) (δ v) ∂μ) = -(⨍ v, g (δ v) ∂μ) := average_neg μ (fun v ↦ g (δ v))
  change (⨍ v, (-g) (δ v) ∂μ) = (-g) (⨍ v, δ v ∂μ) ↔ _ at h
  rw [h_neg, Pi.neg_apply, neg_inj] at h
  exact h

/-- **Equality case of 1D interval Jensen (probability-integral form)** for strictly concave
functions. -/
theorem StrictConcaveOn.map_integral_eq_iff_real [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ I g) (hmem : ∀ᵐ v ∂μ, δ v ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (fun v ↦ g (δ v)) μ) :
    ∫ v, g (δ v) ∂μ = g (∫ v, δ v ∂μ) ↔ δ =ᵐ[μ] Function.const V (∫ v, δ v ∂μ) := by
  simpa only [average_eq_integral] using
    StrictConcaveOn.map_average_eq_iff_real hg hmem hδ hgδ

end IntervalJensen

section UniformConvexityTaylor

/-- **Uniform convexity second-order Taylor lower bound** on a convex subset `K ⊆ U` of an open
set `U ⊆ ℝ`: if `f : ℝ → ℝ` is `C²` on `U` and `α ≤ deriv (deriv f) z` for all `z ∈ K`, then
`f t + deriv f t * (x - t) + (α / 2) * (x - t) ^ 2 ≤ f x` for all `x, t ∈ K`. -/
theorem ContDiffOn.le_add_deriv_add_half_sq_of_second_deriv_ge {f : ℝ → ℝ} {U K : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hK : Convex ℝ K) (hKU : K ⊆ U) {α : ℝ}
    (hα : ∀ z ∈ K, α ≤ deriv (deriv f) z) {x t : ℝ} (hx : x ∈ K) (ht : t ∈ K) :
    f t + deriv f t * (x - t) + (α / 2) * (x - t) ^ 2 ≤ f x := by
  have h_hess : ∀ z ∈ K, ∀ v : ℝ,
      α * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) z v v := by
    intro z hz v
    have hzU : z ∈ U := hKU hz
    have hf2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
      ((hf.contDiffAt (hU.mem_nhds hzU)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    have h_fderiv_eq : ∀ᶠ y in 𝓝 z, fderiv ℝ f y 1 = deriv f y := by
      filter_upwards [hU.mem_nhds hzU] with y _hy
      simp [fderiv_eq_smul_deriv]
    have h_deriv2 : fderiv ℝ (fderiv ℝ f) z 1 1 = deriv (deriv f) z := by
      have h1 : HasDerivAt (fun y ↦ fderiv ℝ f y 1) (fderiv ℝ (fderiv ℝ f) z 1 1) z := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp z hf2.hasFDerivAt).hasDerivAt
      have h2 : HasDerivAt (fun y ↦ fderiv ℝ f y 1) (deriv (fun y ↦ fderiv ℝ f y 1) z) z :=
        h1.differentiableAt.hasDerivAt
      rw [Filter.EventuallyEq.deriv_eq h_fderiv_eq] at h2
      exact h1.unique h2
    have h_bilin : fderiv ℝ (fderiv ℝ f) z v v = deriv (deriv f) z * v ^ 2 := by
      have h1 : fderiv ℝ (fderiv ℝ f) z v = v • fderiv ℝ (fderiv ℝ f) z 1 := by
        calc fderiv ℝ (fderiv ℝ f) z v = fderiv ℝ (fderiv ℝ f) z (v • 1) := by simp
          _ = v • fderiv ℝ (fderiv ℝ f) z 1 := (fderiv ℝ (fderiv ℝ f) z).map_smul v 1
      have h2 : fderiv ℝ (fderiv ℝ f) z v v = v * (v * fderiv ℝ (fderiv ℝ f) z 1 1) := by
        rw [h1, smul_apply, smul_eq_mul]
        calc v * fderiv ℝ (fderiv ℝ f) z 1 v =
              v * fderiv ℝ (fderiv ℝ f) z 1 (v • 1) := by simp
          _ = v * (v * fderiv ℝ (fderiv ℝ f) z 1 1) := by
              rw [(fderiv ℝ (fderiv ℝ f) z 1).map_smul v 1, smul_eq_mul]
      rw [h2, h_deriv2]
      ring
    rw [h_bilin, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hα z hz) (sq_nonneg v)
  have h_quad := _root_.Convex.quadratic_le_taylorRemainder_of_convex hU hf hK hKU h_hess hx ht
  rw [_root_.Convex.taylorRemainder_def, Real.norm_eq_abs, sq_abs] at h_quad
  have h_lin : fderiv ℝ f t (x - t) = deriv f t * (x - t) := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [h_lin] at h_quad
  linarith

end UniformConvexityTaylor

namespace MeasureTheory

variable {V : Type*} [MeasurableSpace V] {ρ : Measure V}

/-- **Lyapunov (power-mean) inequality on a probability space**: for `0 < q ≤ p` and a
nonnegative measurable function `X` with `X ^ q` and `X ^ p` integrable on `(V, ρ)`,
`(∫ v, X v ^ q ∂ρ) ^ (1 / q) ≤ (∫ v, X v ^ p ∂ρ) ^ (1 / p)`. -/
theorem integral_rpow_le_rpow_of_le [IsProbabilityMeasure ρ] {X : V → ℝ} {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (hX : ∀ᵐ v ∂ρ, 0 ≤ X v)
    (hXq : Integrable (fun v ↦ X v ^ q) ρ) (hXp : Integrable (fun v ↦ X v ^ p) ρ) :
    (∫ v, X v ^ q ∂ρ) ^ (1 / q) ≤ (∫ v, X v ^ p ∂ρ) ^ (1 / p) := by
  have hp : 0 < p := hq.trans_le hqp
  rcases eq_or_lt_of_le hqp with rfl | hqp_lt
  · exact le_rfl
  have hr_gt_one : 1 < p / q := (one_lt_div hq).mpr hqp_lt
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (p / q)) :=
    convexOn_rpow hr_gt_one.le
  have hmem : ∀ᵐ v ∂ρ, X v ^ q ∈ Set.Ici (0 : ℝ) :=
    hX.mono fun _ hv ↦ Real.rpow_nonneg hv q
  have hcomp_ae : (fun v ↦ (X v ^ q) ^ (p / q)) =ᵐ[ρ] fun v ↦ X v ^ p :=
    hX.mono fun v hv ↦ by
      dsimp only
      rw [← Real.rpow_mul hv, mul_div_cancel₀ _ hq.ne']
  have hcomp_int : Integrable (fun v ↦ (X v ^ q) ^ (p / q)) ρ :=
    hXp.congr hcomp_ae.symm
  have hjen := ConvexOn.map_integral_le_real hconv hmem hXq hcomp_int
  rw [integral_congr_ae hcomp_ae] at hjen
  have hq_int_nn : 0 ≤ ∫ v, X v ^ q ∂ρ :=
    integral_nonneg_of_ae (hX.mono fun _ hv ↦ Real.rpow_nonneg hv q)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hq_int_nn _) hjen (one_div_nonneg.mpr hp.le)
  have hexp_eq : p / q * (1 / p) = 1 / q := by field_simp [hp.ne', hq.ne']
  rwa [← Real.rpow_mul hq_int_nn, hexp_eq] at hpow

/-- **Equality characterization of Lyapunov's power-mean inequality on a probability space**: for
`0 < q < p`, equality holds if and only if `X` is `ρ`-a.e. constant. -/
theorem integral_rpow_eq_rpow_iff [IsProbabilityMeasure ρ] {X : V → ℝ} {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) (hX : ∀ᵐ v ∂ρ, 0 ≤ X v)
    (hXq : Integrable (fun v ↦ X v ^ q) ρ) (hXp : Integrable (fun v ↦ X v ^ p) ρ) :
    (∫ v, X v ^ q ∂ρ) ^ (1 / q) = (∫ v, X v ^ p ∂ρ) ^ (1 / p) ↔
      ∃ c : ℝ, X =ᵐ[ρ] Function.const V c := by
  have hp : 0 < p := hq.trans hqp
  have hr_gt_one : 1 < p / q := (one_lt_div hq).mpr hqp
  have hstrict : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (p / q)) :=
    strictConvexOn_rpow hr_gt_one
  have hmem : ∀ᵐ v ∂ρ, X v ^ q ∈ Set.Ici (0 : ℝ) :=
    hX.mono fun _ hv ↦ Real.rpow_nonneg hv q
  have hcomp_ae : (fun v ↦ (X v ^ q) ^ (p / q)) =ᵐ[ρ] fun v ↦ X v ^ p :=
    hX.mono fun v hv ↦ by
      dsimp only
      rw [← Real.rpow_mul hv, mul_div_cancel₀ _ hq.ne']
  have hcomp_int : Integrable (fun v ↦ (X v ^ q) ^ (p / q)) ρ := hXp.congr hcomp_ae.symm
  have hq_int_nn : 0 ≤ ∫ v, X v ^ q ∂ρ :=
    integral_nonneg_of_ae (hX.mono fun _ hv ↦ Real.rpow_nonneg hv q)
  have hp_int_nn : 0 ≤ ∫ v, X v ^ p ∂ρ :=
    integral_nonneg_of_ae (hX.mono fun _ hv ↦ Real.rpow_nonneg hv p)
  constructor
  · intro heq
    have hpow := congrArg (fun t : ℝ ↦ t ^ p) heq
    rw [← Real.rpow_mul hq_int_nn, ← Real.rpow_mul hp_int_nn, one_div_mul_cancel hp.ne',
      Real.rpow_one, one_div_mul_eq_div] at hpow
    rw [← integral_congr_ae hcomp_ae] at hpow
    have hconst_q : (fun v ↦ X v ^ q) =ᵐ[ρ] Function.const V (∫ v, X v ^ q ∂ρ) :=
      (StrictConvexOn.map_integral_eq_iff_real hstrict hmem hXq hcomp_int).mp hpow.symm
    refine ⟨(∫ v, X v ^ q ∂ρ) ^ (1 / q), ?_⟩
    filter_upwards [hX, hconst_q] with v hv hvq
    calc X v = (X v ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hv, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ = (∫ v, X v ^ q ∂ρ) ^ (1 / q) := by rw [hvq]; rfl
  · rintro ⟨c, hc⟩
    have hc_nn : 0 ≤ c := by
      obtain ⟨v₀, hv₀, hv₀c⟩ := (hX.and hc).exists
      change X v₀ = c at hv₀c
      rw [← hv₀c]
      exact hv₀
    have hq_ae : (fun v ↦ X v ^ q) =ᵐ[ρ] fun _ ↦ c ^ q :=
      hc.mono fun _ hv ↦ by simp [hv]
    have hp_ae : (fun v ↦ X v ^ p) =ᵐ[ρ] fun _ ↦ c ^ p :=
      hc.mono fun _ hv ↦ by simp [hv]
    rw [integral_congr_ae hq_ae, integral_congr_ae hp_ae, integral_const, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul]
    rw [← Real.rpow_mul hc_nn, ← Real.rpow_mul hc_nn, mul_one_div_cancel hq.ne',
      mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Strict Lyapunov (power-mean) inequality on a probability space**: for `0 < q < p`, if `X ≥ 0`
a.e. is not `ρ`-a.e. constant, then `(∫ v, X v ^ q ∂ρ) ^ (1 / q) < (∫ v, X v ^ p ∂ρ) ^ (1 / p)`. -/
theorem integral_rpow_lt_rpow_of_lt [IsProbabilityMeasure ρ] {X : V → ℝ} {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) (hX : ∀ᵐ v ∂ρ, 0 ≤ X v)
    (hXq : Integrable (fun v ↦ X v ^ q) ρ) (hXp : Integrable (fun v ↦ X v ^ p) ρ)
    (hnc : ¬ ∃ c : ℝ, X =ᵐ[ρ] Function.const V c) :
    (∫ v, X v ^ q ∂ρ) ^ (1 / q) < (∫ v, X v ^ p ∂ρ) ^ (1 / p) := by
  refine lt_of_le_of_ne (integral_rpow_le_rpow_of_le hq hqp.le hX hXq hXp) ?_
  rwa [ne_eq, integral_rpow_eq_rpow_iff hq hqp hX hXq hXp]

end MeasureTheory

section Witnesses

/-- Non-closed open interval witness: on `([0, 1], volume)` with `X v = v + 1 ∈ (0, ∞)` and
`g(t) = -log t` (strictly convex on the non-closed interval `Ioi 0`), interval Jensen applies
without closedness of `Ioi 0` and gives `-log (3 / 2) < ∫ v in Icc 0 1, -log (v + 1)`. -/
private theorem strict_interval_jensen_open_Ioi_witness :
    -Real.log (∫ v in Set.Icc (0 : ℝ) 1, (v + 1) ∂volume) <
      ∫ v in Set.Icc (0 : ℝ) 1, (-Real.log (v + 1)) ∂volume := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hstrict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.neg
  have hmem : ∀ᵐ v ∂μ, v + 1 ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by simp only [Set.mem_Ioi]; linarith [hv.1]
  have hid_int : Integrable (fun v : ℝ ↦ v + 1) μ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hlog_int : Integrable (fun v : ℝ ↦ -Real.log (v + 1)) μ := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const)
      fun v hv ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hv.1]
  rcases StrictConvexOn.ae_eq_const_or_map_integral_lt_real hstrict hmem hid_int hlog_int with
    hconst | hlt
  · exfalso
    have h_eq : ∀ᵐ v ∂μ, v + 1 = ∫ x, (x + 1) ∂μ := hconst
    rw [ae_restrict_iff' measurableSet_Icc] at h_eq
    have h_meas : volume {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ v + 1 ≠ ∫ x, (x + 1) ∂μ} = 0 := by
      simpa only [ae_iff, not_imp, mem_Icc] using h_eq
    have h_compl : volume (Set.Icc (0 : ℝ) 1 \ {∫ x, (x + 1) ∂μ - 1}) ≤ 0 := by
      refine (measure_mono fun v hv ↦ ?_).trans h_meas.le
      refine ⟨hv.1, fun heq ↦ hv.2 ?_⟩
      simp only [Set.mem_singleton_iff]
      linarith
    have h_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1 \ {∫ x, (x + 1) ∂μ - 1}) := by
      rw [measure_sdiff_null (measure_singleton _)]
      simp
    exact absurd (le_antisymm h_compl bot_le) h_pos.ne'
  · exact hlt

/-- Discontinuous-endpoint convex witness: `f(t) = if t = 0 then 1 else t ^ 2` is convex on
`[0, 1]` despite being discontinuous at `0`, and interval Jensen applies without `ContinuousOn`. -/
private theorem convexOn_discontinuous_endpoint_Icc_witness :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ if t = 0 then 1 else t ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy0 : a * x + b * y = 0
  · have hax : a * x = 0 := by nlinarith [hx.1, hy.1]
    have hby : b * y = 0 := by nlinarith [hx.1, hy.1]
    have hax_val : a * (if x = 0 then (1 : ℝ) else x ^ 2) = a := by
      rcases mul_eq_zero.mp hax with rfl | rfl <;> simp
    have hby_val : b * (if y = 0 then (1 : ℝ) else y ^ 2) = b := by
      rcases mul_eq_zero.mp hby with rfl | rfl <;> simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy0 h), hax_val, hby_val, hab]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy0)]
    have h_sq_conv := convexOn_pow (𝕜 := ℝ) 2
    have h_le : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      simpa only [smul_eq_mul] using
        h_sq_conv.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
    refine h_le.trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ ha
      split_ifs with hx0
      · simp [hx0]
      · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ hb
      split_ifs with hy0
      · simp [hy0]
      · exact le_rfl

/-- Sharpness of strictness in Lyapunov's power-mean inequality: for `q = 1 < p = 2`, the
non-constant random variable `v ↦ v` on `([0, 1], volume)` satisfies strict inequality
`1 / 2 < √(1 / 3)`. -/
private theorem integral_rpow_lt_witness_unit :
    (∫ v in Set.Icc (0 : ℝ) 1, v ^ (1 : ℝ) ∂volume) ^ (1 / (1 : ℝ)) <
      (∫ v in Set.Icc (0 : ℝ) 1, v ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hX : ∀ᵐ v ∂μ, (0 : ℝ) ≤ v := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun _ hv ↦ hv.1
  have hX1 : Integrable (fun v : ℝ ↦ v ^ (1 : ℝ)) μ :=
    ContinuousOn.integrableOn_Icc (by fun_prop)
  have hX2 : Integrable (fun v : ℝ ↦ v ^ (2 : ℝ)) μ :=
    ContinuousOn.integrableOn_Icc (by fun_prop)
  refine MeasureTheory.integral_rpow_lt_rpow_of_lt zero_lt_one one_lt_two hX hX1 hX2 ?_
  rintro ⟨c, hc⟩
  have hc' : ∀ᵐ v ∂μ, v = c := hc
  rw [ae_restrict_iff' measurableSet_Icc] at hc'
  have h_meas : volume {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ v ≠ c} = 0 := by
    simpa only [ae_iff, not_imp, mem_Icc] using hc'
  have h_compl : volume (Set.Icc (0 : ℝ) 1 \ {c}) ≤ 0 := by
    refine (measure_mono fun v hv ↦ ?_).trans h_meas.le
    exact ⟨hv.1, fun heq ↦ hv.2 heq⟩
  have h_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1 \ {c}) := by
    rw [measure_sdiff_null (measure_singleton c)]
    simp
  exact absurd (le_antisymm h_compl bot_le) h_pos.ne'

end Witnesses

end PaperLib
