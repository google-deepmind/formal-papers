/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# 1D Semilinear Dirichlet BVPs, Green's Operator, and Whole-Line Compactness

Domain-agnostic calculus and functional-analytic infrastructure for second-order two-point
Dirichlet BVPs on `[-L, L]` and their exhausting-interval `C²(ℝ, E)` limits.

## Main declarations

* Interior extrema: `ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax`,
  `ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin`,
  `ODE.exists_mem_Ioo_isMaxOn_of_zero_endpoints`,
  `ODE.exists_mem_Ioo_isMaxOn_deriv_eq_zero_deriv2_nonpos`,
  `ODE.exists_mem_Ioo_isMinOn_of_zero_endpoints`,
  `ODE.exists_mem_Ioo_isMinOn_deriv_eq_zero_deriv2_nonneg`.
* Landau–Hadamard: `ODE.norm_derivWithin_le_of_contDiffOn_two_Icc`,
  `ODE.norm_deriv_le_of_contDiffOn_two_Icc`, `ODE.norm_deriv_le_two_mul_sqrt_of_contDiff_two`,
  `ODE.norm_deriv_le_of_contDiff_two`.
* Green's operator: `ODE.dirichletGreenOp`, `ODE.dirichletGreenOpDeriv`, sharp `C⁰`/`C¹` bounds,
  `C²` regularity, and uniqueness (`ODE.eqOn_dirichletGreenOp_of_deriv2_eq`).
* Existence, compactness & witnesses: `ODE.exists_contDiffOn_dirichletBVP_of_apriori`,
  `ODE.exists_contDiff_wholeLine_of_exhausting_dirichlet`, `ODE.dirichletGreenOp_const_one`,
  `ODE.exists_dirichletBVP_nontrivial`, `ODE.not_exists_contDiffOn_dirichletBVP_resonant`.
-/

@[expose] public section

namespace ODE

open Filter Metric Set Topology

private lemma contDiffOn_two_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b t : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt u (deriv u t) t :=
  ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

private lemma contDiffOn_two_deriv_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b t : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t :=
  ((((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt

/-! ### 1. Interior Extremum Second-Derivative Sign -/

/-- First- and second-derivative test at a local maximum `t₀`: `u' t₀ = 0` and `u''₀ ≤ 0`. -/
theorem deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax {u u' : ℝ → ℝ} {t₀ u''₀ : ℝ}
    (hmax : IsLocalMax u t₀) (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t)
    (hu' : HasDerivAt u' u''₀ t₀) : u' t₀ = 0 ∧ u''₀ ≤ 0 := by
  have hzero : u' t₀ = 0 := hmax.hasDerivAt_eq_zero hu.self_of_nhds
  refine ⟨hzero, ?_⟩
  by_contra hpos; push Not at hpos
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hu.and hmax)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hu'.tendsto_slope_zero_right u''₀ hpos
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ₁' : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ₂' : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
  have hu_Icc : ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivAt u (u' t) t := fun t ht ↦
    (hball₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])).1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : t₀ < t₀ + δ)
    (fun t ht ↦ (hu_Icc t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hu_Icc t (Ioo_subset_Icc_self ht))
  have hcd : 0 < c - t₀ := sub_pos.mpr hc.1
  have hlt := hball₂ hcd (by rw [Real.dist_eq, sub_zero, abs_of_pos hcd]; linarith [hc.2])
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hzero, sub_zero] at hlt
  have huc : 0 < u' c :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hcd)).mp (by linarith [(abs_lt.mp hlt).1])
  have hle : u (t₀ + δ) ≤ u t₀ :=
    (hball₁ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ₁')).2
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith : 0 ≤ t₀ + δ - t₀)]

/-- First- and second-derivative test at a local minimum `t₀`: `u' t₀ = 0` and `0 ≤ u''₀`. -/
theorem deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin {u u' : ℝ → ℝ} {t₀ u''₀ : ℝ}
    (hmin : IsLocalMin u t₀) (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t)
    (hu' : HasDerivAt u' u''₀ t₀) : u' t₀ = 0 ∧ 0 ≤ u''₀ := by
  have h := deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax (u := fun t ↦ -u t)
    (u' := fun t ↦ -u' t) (u''₀ := -u''₀) hmin.neg (hu.mono fun _ ht ↦ ht.neg) hu'.neg
  exact ⟨neg_eq_zero.mp h.1, neg_nonpos.mp h.2⟩

/-- A continuous function on `[-L, L]` vanishing at `±L` and positive somewhere attains a positive
maximum at an interior point `t₀ ∈ (-L, L)`. -/
theorem exists_mem_Ioo_isMaxOn_of_zero_endpoints {u : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn u (Icc (-L) L)) (hneg : u (-L) = 0) (hpos : u L = 0)
    (hex : ∃ t ∈ Icc (-L) L, 0 < u t) :
    ∃ t₀ ∈ Ioo (-L) L, IsMaxOn u (Icc (-L) L) t₀ ∧ 0 < u t₀ := by
  obtain ⟨t₁, ht₁, hu₁⟩ := hex
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, ht₁⟩ hcont
  have hu₀ : 0 < u t₀ := lt_of_lt_of_le hu₁ (hmax ht₁)
  exact ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 fun h ↦ by rw [← h, hneg] at hu₀; exact lt_irrefl 0 hu₀,
    lt_of_le_of_ne ht₀.2 fun h ↦ by rw [h, hpos] at hu₀; exact lt_irrefl 0 hu₀⟩, hmax, hu₀⟩

/-- A `C²` function on `[-L, L]` vanishing at `±L` and positive somewhere attains a positive
interior maximum `t₀ ∈ (-L, L)` with `deriv u t₀ = 0` and `deriv (deriv u) t₀ ≤ 0`. -/
theorem exists_mem_Ioo_isMaxOn_deriv_eq_zero_deriv2_nonpos {u : ℝ → ℝ} {L : ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (-L) L)) (hneg : u (-L) = 0) (hpos : u L = 0)
    (hex : ∃ t ∈ Icc (-L) L, 0 < u t) :
    ∃ t₀ ∈ Ioo (-L) L, IsMaxOn u (Icc (-L) L) t₀ ∧ 0 < u t₀ ∧
      deriv u t₀ = 0 ∧ deriv (deriv u) t₀ ≤ 0 := by
  obtain ⟨t₀, ht₀, hmax, hu₀⟩ :=
    exists_mem_Ioo_isMaxOn_of_zero_endpoints hu.continuousOn hneg hpos hex
  have ht := deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
    (hmax.isLocalMax (Icc_mem_nhds ht₀.1 ht₀.2))
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun _ h ↦ contDiffOn_two_hasDerivAt hu h)
    (contDiffOn_two_deriv_hasDerivAt hu ht₀)
  exact ⟨t₀, ht₀, hmax, hu₀, ht.1, ht.2⟩

/-- A continuous function on `[-L, L]` vanishing at `±L` and negative somewhere attains a negative
minimum at an interior point `t₀ ∈ (-L, L)`. -/
theorem exists_mem_Ioo_isMinOn_of_zero_endpoints {u : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn u (Icc (-L) L)) (hneg : u (-L) = 0) (hpos : u L = 0)
    (hex : ∃ t ∈ Icc (-L) L, u t < 0) :
    ∃ t₀ ∈ Ioo (-L) L, IsMinOn u (Icc (-L) L) t₀ ∧ u t₀ < 0 := by
  obtain ⟨t₁, ht₁, hu₁⟩ := hex
  obtain ⟨t₀, ht₀, hmax, hu₀⟩ := exists_mem_Ioo_isMaxOn_of_zero_endpoints hcont.neg
    (by simp [hneg]) (by simp [hpos]) ⟨t₁, ht₁, neg_pos.mpr hu₁⟩
  exact ⟨t₀, ht₀, fun _ ht ↦ neg_le_neg_iff.mp (hmax ht), neg_pos.mp hu₀⟩

/-- A `C²` function on `[-L, L]` vanishing at `±L` and negative somewhere attains a negative
interior minimum `t₀ ∈ (-L, L)` with `deriv u t₀ = 0` and `0 ≤ deriv (deriv u) t₀`. -/
theorem exists_mem_Ioo_isMinOn_deriv_eq_zero_deriv2_nonneg {u : ℝ → ℝ} {L : ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (-L) L)) (hneg : u (-L) = 0) (hpos : u L = 0)
    (hex : ∃ t ∈ Icc (-L) L, u t < 0) :
    ∃ t₀ ∈ Ioo (-L) L, IsMinOn u (Icc (-L) L) t₀ ∧ u t₀ < 0 ∧
      deriv u t₀ = 0 ∧ 0 ≤ deriv (deriv u) t₀ := by
  obtain ⟨t₁, ht₁, hu₁⟩ := hex
  obtain ⟨t₀, ht₀, hmax, hu₀, hd1, hd2⟩ := exists_mem_Ioo_isMaxOn_deriv_eq_zero_deriv2_nonpos hu.neg
    (by simp [hneg]) (by simp [hpos]) ⟨t₁, ht₁, neg_pos.mpr hu₁⟩
  rw [show deriv (fun t ↦ -u t) = fun t ↦ -deriv u t from funext fun _ ↦ deriv.neg] at hd1 hd2
  rw [show deriv (fun t ↦ -deriv u t) t₀ = -deriv (deriv u) t₀ from deriv.neg] at hd2
  exact ⟨t₀, ht₀, fun _ ht ↦ neg_le_neg_iff.mp (hmax ht), neg_pos.mp hu₀,
    neg_eq_zero.mp hd1, neg_nonpos.mp hd2⟩

/-! ### 2. Taylor Integral Remainder and Landau–Hadamard `C¹` Interpolation -/

section LandauHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_sub_left_eq (a b : ℝ) : ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x : ℝ ↦ x ^ 2 / 2 - a * x) (f' := fun x : ℝ ↦ x - a) (fun x _ ↦ by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_id x).const_mul a))
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)
  linarith

private lemma integral_sub_right_eq (a b : ℝ) : ∫ x in a..b, (b - x) = (b - a) ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x : ℝ ↦ b * x - x ^ 2 / 2) (f' := fun x : ℝ ↦ b - x) (fun x _ ↦ by
      simpa using ((hasDerivAt_id x).const_mul b).fun_sub ((hasDerivAt_pow 2 x).div_const 2))
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  linarith

private lemma taylor_remainder_bound_Icc {u : ℝ → E} {a b x₀ x M₂ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (hM₂ : ∀ s ∈ Ioo a b, ‖deriv (deriv u) s‖ ≤ M₂) :
    ‖u x - (u x₀ + (x - x₀) • derivWithin u (Icc a b) x₀)‖ ≤ M₂ * (x - x₀) ^ 2 / 2 := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ ((a + b) / 2) ⟨by linarith, by linarith⟩)
  rcases eq_or_ne x₀ x with rfl | hne; · simp
  have hsub : uIcc x₀ x ⊆ Icc a b := uIcc_subset_Icc hx₀ hx
  have hu_sub : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) u (uIcc x₀ x) := hu.mono hsub
  have htay := taylor_integral_remainder (n := 1) hu_sub
  rw [show taylorWithinEval u 1 (uIcc x₀ x) x₀ x = u x₀ + (x - x₀) • derivWithin u (Icc a b) x₀ by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
      Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul, pow_one]
    congr 2; exact derivWithin_subset hsub (uniqueDiffOn_uIcc hne x₀ left_mem_uIcc)
      (hu.differentiableOn (by decide) x₀ hx₀)] at htay
  rw [htay]
  have hpt : ∀ s ∈ uIoo x₀ x,
      ‖((x - s) ^ 1 / (Nat.factorial 1 : ℝ)) • iteratedDerivWithin (1 + 1) u (uIcc x₀ x) s‖ ≤
        M₂ * |x - s| := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hu_sub.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Ioo_subset_Icc_self hs),
      show (1 + 1 : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_one, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM₂ s ⟨lt_of_le_of_lt (le_min hx₀.1 hx.1) hs.1, lt_of_lt_of_le hs.2 (max_le hx₀.2 hx.2)⟩)
      (abs_nonneg _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ M₂ * (x - s)) hlt.le ?_
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_sub_right_eq]; ring)
    filter_upwards [MeasureTheory.volume.ae_ne x] with s hs_ne hs
    have h := hpt s (by rw [uIoo_of_le hlt.le]; exact ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
  · rw [intervalIntegral.integral_symm x x₀, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ M₂ * (s - x)) hgt.le ?_
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_sub_left_eq]; ring)
    filter_upwards [MeasureTheory.volume.ae_ne x₀] with s hs_ne hs
    have h := hpt s (by rw [uIoo_of_ge hgt.le]; exact ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩)
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at h

/-- **Landau–Hadamard `C¹` interpolation (`derivWithin` form)** on `[a, b]`: for `0 < h ≤ b - a`,
`‖derivWithin u (Icc a b) t‖ ≤ (2 / h) * M₀ + (h / 2) * M₂`. -/
theorem norm_derivWithin_le_of_contDiffOn_two_Icc {u : ℝ → E} {a b h M₀ M₂ : ℝ}
    (hab : a < b) (hh : 0 < h) (hh_le : h ≤ b - a) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hM₀ : ∀ t ∈ Icc a b, ‖u t‖ ≤ M₀) (hM₂ : ∀ t ∈ Ioo a b, ‖deriv (deriv u) t‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖derivWithin u (Icc a b) t‖ ≤ (2 / h) * M₀ + (h / 2) * M₂ := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ ((a + b) / 2) ⟨by linarith, by linarith⟩)
  let c : ℝ := min t (b - h); let d : E := derivWithin u (Icc a b) t
  have hc : c ∈ Icc a b := ⟨le_min ht.1 (by linarith), (min_le_right _ _).trans (by linarith)⟩
  have hch : c + h ∈ Icc a b := ⟨by linarith [hc.1], by linarith [min_le_right t (b - h)]⟩
  have hα : 0 ≤ t - c := sub_nonneg.mpr (min_le_left t (b - h))
  have hβ : 0 ≤ c + h - t := by
    rcases le_total t (b - h) with hle | hge
    · simp only [c, min_eq_left hle]; linarith
    · simp only [c, min_eq_right hge]; linarith [ht.2]
  have hdiff : h • d = (u (c + h) - u c) -
      ((u (c + h) - (u t + (c + h - t) • d)) - (u c - (u t + (c - t) • d))) := by
    rw [← show ((c + h - t) - (c - t)) • d = h • d by congr 1; ring, sub_smul]; abel
  have htri : h * ‖d‖ ≤ (‖u (c + h)‖ + ‖u c‖) +
      (‖u (c + h) - (u t + (c + h - t) • d)‖ + ‖u c - (u t + (c - t) • d)‖) := by
    have heq : h * ‖d‖ = ‖h • d‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
    rw [heq, hdiff]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  have hmul : h * ‖d‖ ≤ 2 * M₀ + M₂ * h ^ 2 / 2 := by
    nlinarith [hM₀ _ hch, hM₀ _ hc, taylor_remainder_bound_Icc hab hu ht hch hM₂,
      taylor_remainder_bound_Icc hab hu ht hc hM₂,
      show (c + h - t) ^ 2 + (t - c) ^ 2 ≤ h ^ 2 by nlinarith]
  refine ((le_div_iff₀' hh).mpr hmul).trans_eq ?_; field_simp [hh.ne']

/-- **Landau–Hadamard `C¹` interpolation on `(a, b)`**:
`‖deriv u t‖ ≤ (2 / h) * M₀ + (h / 2) * M₂` for `t ∈ Ioo a b` and `0 < h ≤ b - a`. -/
theorem norm_deriv_le_of_contDiffOn_two_Icc {u : ℝ → E} {a b h M₀ M₂ : ℝ}
    (hab : a < b) (hh : 0 < h) (hh_le : h ≤ b - a) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hM₀ : ∀ t ∈ Icc a b, ‖u t‖ ≤ M₀) (hM₂ : ∀ t ∈ Ioo a b, ‖deriv (deriv u) t‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Ioo a b) : ‖deriv u t‖ ≤ (2 / h) * M₀ + (h / 2) * M₂ := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact norm_derivWithin_le_of_contDiffOn_two_Icc hab hh hh_le hu hM₀ hM₂ (Ioo_subset_Icc_self ht)

/-- **Sharp whole-line Landau–Hadamard inequality**:
`‖deriv u t‖ ≤ 2 * Real.sqrt (M₀ * M₂)` for `C²` functions on `ℝ` with `‖u‖ ≤ M₀, ‖u''‖ ≤ M₂`. -/
theorem norm_deriv_le_two_mul_sqrt_of_contDiff_two {u : ℝ → E} {M₀ M₂ : ℝ}
    (hu : ContDiff ℝ 2 u) (hM₀ : ∀ t, ‖u t‖ ≤ M₀) (hM₂ : ∀ t, ‖deriv (deriv u) t‖ ≤ M₂)
    (t : ℝ) : ‖deriv u t‖ ≤ 2 * Real.sqrt (M₀ * M₂) := by
  have hstep : ∀ h > 0, ‖deriv u t‖ ≤ (2 / h) * M₀ + (h / 2) * M₂ := fun h hh ↦
    norm_deriv_le_of_contDiffOn_two_Icc (a := t - h) (b := t + h) (by linarith) hh (by linarith)
      hu.contDiffOn (fun s _ ↦ hM₀ s) (fun s _ ↦ hM₂ s) ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le ((norm_nonneg (u 0)).trans (hM₀ 0)) with rfl | hM₀_pos
  · simp [show u = 0 from funext fun s ↦ norm_le_zero_iff.mp (hM₀ s)]
  rcases eq_or_lt_of_le ((norm_nonneg (deriv (deriv u) 0)).trans (hM₂ 0)) with rfl | hM₂_pos
  · rw [mul_zero, Real.sqrt_zero, mul_zero]; by_contra hpos; push Not at hpos
    have hle := hstep (4 * M₀ / ‖deriv u t‖) (by positivity)
    rw [mul_zero, add_zero, show 2 / (4 * M₀ / ‖deriv u t‖) * M₀ = ‖deriv u t‖ / 2 by
      field_simp [hpos.ne', hM₀_pos.ne']; ring] at hle; linarith
  · have hle := hstep (2 * Real.sqrt (M₀ / M₂)) (by positivity)
    have hsq : Real.sqrt (M₀ / M₂) * Real.sqrt M₂ = Real.sqrt M₀ := by
      rw [← Real.sqrt_mul (div_nonneg hM₀_pos.le hM₂_pos.le), div_mul_cancel₀ M₀ hM₂_pos.ne']
    have : 2 / (2 * Real.sqrt (M₀ / M₂)) * M₀ + (2 * Real.sqrt (M₀ / M₂)) / 2 * M₂ =
        2 * Real.sqrt (M₀ * M₂) := by
      rw [Real.sqrt_mul hM₀_pos.le M₂]
      field_simp [(Real.sqrt_pos.mpr (div_pos hM₀_pos hM₂_pos)).ne']
      nlinarith [hsq, Real.mul_self_sqrt hM₂_pos.le, Real.mul_self_sqrt hM₀_pos.le]
    linarith

/-- **Whole-line Landau–Hadamard linear bound**: `‖deriv u t‖ ≤ 2 * M₀ + M₂ / 2`. -/
theorem norm_deriv_le_of_contDiff_two {u : ℝ → E} {M₀ M₂ : ℝ}
    (hu : ContDiff ℝ 2 u) (hM₀ : ∀ t, ‖u t‖ ≤ M₀) (hM₂ : ∀ t, ‖deriv (deriv u) t‖ ≤ M₂)
    (t : ℝ) : ‖deriv u t‖ ≤ 2 * M₀ + M₂ / 2 := by
  linarith [norm_deriv_le_of_contDiffOn_two_Icc (a := t - 1) (b := t + 1) (h := 1)
    (by linarith) zero_lt_one (by linarith) hu.contDiffOn
    (fun s _ ↦ hM₀ s) (fun s _ ↦ hM₂ s) ⟨by linarith, by linarith⟩]

end LandauHadamard

/-! ### 3. Explicit 1D Dirichlet Green's Operator on `[-L, L]` -/

section DirichletGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit 1D Dirichlet Green's operator on `[-L, L]`. -/
noncomputable def dirichletGreenOp (L : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  ((t - L) / (2 * L)) • (∫ s in (-L)..t, (s + L) • h s) +
    ((t + L) / (2 * L)) • (∫ s in t..L, (s - L) • h s)

/-- Definitional formula for `ODE.dirichletGreenOp`. -/
lemma dirichletGreenOp_def (L : ℝ) (h : ℝ → E) (t : ℝ) :
    dirichletGreenOp L h t = ((t - L) / (2 * L)) • (∫ s in (-L)..t, (s + L) • h s) +
      ((t + L) / (2 * L)) • (∫ s in t..L, (s - L) • h s) := rfl

/-- Explicit first-derivative integral formula associated with `ODE.dirichletGreenOp`. -/
noncomputable def dirichletGreenOpDeriv (L : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  (1 / (2 * L)) • (∫ s in (-L)..t, (s + L) • h s) +
    (1 / (2 * L)) • (∫ s in t..L, (s - L) • h s)

/-- Definitional formula for `ODE.dirichletGreenOpDeriv`. -/
lemma dirichletGreenOpDeriv_def (L : ℝ) (h : ℝ → E) (t : ℝ) :
    dirichletGreenOpDeriv L h t = (1 / (2 * L)) • (∫ s in (-L)..t, (s + L) • h s) +
      (1 / (2 * L)) • (∫ s in t..L, (s - L) • h s) := rfl

/-- `ODE.dirichletGreenOp L h` vanishes unconditionally at `-L`. -/
@[simp, grind =] lemma dirichletGreenOp_neg (L : ℝ) (h : ℝ → E) :
    dirichletGreenOp L h (-L) = 0 := by simp [dirichletGreenOp_def]

/-- `ODE.dirichletGreenOp L h` vanishes unconditionally at `L`. -/
@[simp, grind =] lemma dirichletGreenOp_self (L : ℝ) (h : ℝ → E) :
    dirichletGreenOp L h L = 0 := by simp [dirichletGreenOp_def]

/-- `ODE.dirichletGreenOp` maps the zero function to zero. -/
@[simp, grind =] lemma dirichletGreenOp_zero (L t : ℝ) :
    dirichletGreenOp L (0 : ℝ → E) t = 0 := by simp [dirichletGreenOp_def]

/-- `ODE.dirichletGreenOpDeriv` maps the zero function to zero. -/
@[simp, grind =] lemma dirichletGreenOpDeriv_zero (L t : ℝ) :
    dirichletGreenOpDeriv L (0 : ℝ → E) t = 0 := by simp [dirichletGreenOpDeriv_def]

/-- Scalar homogeneity of `ODE.dirichletGreenOp`. -/
@[simp] lemma dirichletGreenOp_smul (L c : ℝ) (h : ℝ → E) (t : ℝ) :
    dirichletGreenOp L (fun s ↦ c • h s) t = c • dirichletGreenOp L h t := by
  simp only [dirichletGreenOp_def, smul_add]; congr 1
  · rw [show (fun s : ℝ ↦ (s + L) • (c • h s)) = fun s ↦ c • ((s + L) • h s) from
      funext fun _ ↦ smul_comm _ _ _, intervalIntegral.integral_smul, smul_comm]
  · rw [show (fun s : ℝ ↦ (s - L) • (c • h s)) = fun s ↦ c • ((s - L) • h s) from
      funext fun _ ↦ smul_comm _ _ _, intervalIntegral.integral_smul, smul_comm]

/-- Additivity of `ODE.dirichletGreenOp` on continuous functions on `[-L, L]`. -/
lemma dirichletGreenOp_add {L : ℝ} {h₁ h₂ : ℝ → E}
    (hh₁ : ContinuousOn h₁ (Icc (-L) L)) (hh₂ : ContinuousOn h₂ (Icc (-L) L))
    {t : ℝ} (ht : t ∈ Icc (-L) L) :
    dirichletGreenOp L (fun s ↦ h₁ s + h₂ s) t =
      dirichletGreenOp L h₁ t + dirichletGreenOp L h₂ t := by
  have hI (f : ℝ → E) (hf : ContinuousOn f (Icc (-L) L)) :
      IntervalIntegrable (fun s ↦ (s + L) • f s) MeasureTheory.volume (-L) t ∧
      IntervalIntegrable (fun s ↦ (s - L) • f s) MeasureTheory.volume t L :=
    ⟨(((continuousOn_id.add continuousOn_const).smul hf).mono
        (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable,
     (((continuousOn_id.sub continuousOn_const).smul hf).mono
        (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable⟩
  simp only [dirichletGreenOp_def, smul_add]
  rw [intervalIntegral.integral_add (hI h₁ hh₁).1 (hI h₂ hh₂).1,
    intervalIntegral.integral_add (hI h₁ hh₁).2 (hI h₂ hh₂).2, smul_add, smul_add]; abel

/-- Subtractivity of `ODE.dirichletGreenOp` on continuous functions on `[-L, L]`. -/
lemma dirichletGreenOp_sub {L : ℝ} {h₁ h₂ : ℝ → E}
    (hh₁ : ContinuousOn h₁ (Icc (-L) L)) (hh₂ : ContinuousOn h₂ (Icc (-L) L))
    {t : ℝ} (ht : t ∈ Icc (-L) L) :
    dirichletGreenOp L (fun s ↦ h₁ s - h₂ s) t =
      dirichletGreenOp L h₁ t - dirichletGreenOp L h₂ t := by
  rw [show (fun s ↦ h₁ s - h₂ s) = fun s ↦ h₁ s + (-h₂ s) from funext fun _ ↦ sub_eq_add_neg _ _,
    dirichletGreenOp_add (h₂ := fun s ↦ -h₂ s) hh₁ hh₂.neg ht,
    show dirichletGreenOp L (fun s ↦ -h₂ s) t = -dirichletGreenOp L h₂ t by
      simpa using dirichletGreenOp_smul L (-1) h₂ t, sub_eq_add_neg]

/-- Congruence of `ODE.dirichletGreenOp` on `[-L, L]`. -/
lemma dirichletGreenOp_congr {L : ℝ} {h₁ h₂ : ℝ → E} (hEq : EqOn h₁ h₂ (Icc (-L) L))
    {t : ℝ} (ht : t ∈ Icc (-L) L) : dirichletGreenOp L h₁ t = dirichletGreenOp L h₂ t := by
  simp only [dirichletGreenOp_def]; congr 2
  · exact intervalIntegral.integral_congr fun _ hs ↦ by
      rw [hEq ((uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2) hs)]
  · exact intervalIntegral.integral_congr fun _ hs ↦ by
      rw [hEq ((uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1) hs)]

private lemma dirichletGreenOp_integral_bounds {L M : ℝ} {h : ℝ → E}
    (hM : ∀ s ∈ Icc (-L) L, ‖h s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    ‖∫ s in (-L)..t, (s + L) • h s‖ ≤ M * (t + L) ^ 2 / 2 ∧
      ‖∫ s in t..L, (s - L) • h s‖ ≤ M * (L - t) ^ 2 / 2 := by
  refine ⟨(intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ M * (s - (-L))) ht.1 ?_
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_sub_left_eq]; ring),
    (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ M * (L - s)) ht.2 ?_
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_sub_right_eq]; ring)⟩
  · filter_upwards with s hs
    have hs' : s ∈ Icc (-L) L := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [sub_neg_eq_add, norm_smul, Real.norm_of_nonneg (by linarith [hs'.1]), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s hs') (by linarith [hs'.1])
  · filter_upwards with s hs
    have hs' : s ∈ Icc (-L) L := ⟨ht.1.trans hs.1.le, hs.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hs'.2]), neg_sub, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s hs') (by linarith [hs'.2])

/-- Sharp `C⁰` norm estimate: `‖dirichletGreenOp L h t‖ ≤ (L ^ 2 / 2) * M` on `[-L, L]`. -/
theorem norm_dirichletGreenOp_le {L M : ℝ} (hL : 0 < L) {h : ℝ → E}
    (hM : ∀ s ∈ Icc (-L) L, ‖h s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    ‖dirichletGreenOp L h t‖ ≤ (L ^ 2 / 2) * M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 ⟨by linarith, hL.le⟩)
  obtain ⟨hI₁, hI₂⟩ := dirichletGreenOp_integral_bounds hM ht
  have hsum : ‖dirichletGreenOp L h t‖ ≤ ((L ^ 2 - t ^ 2) / 2) * M := by
    rw [show ((L ^ 2 - t ^ 2) / 2) * M = ((L - t) / (2 * L)) * (M * (t + L) ^ 2 / 2) +
        ((t + L) / (2 * L)) * (M * (L - t) ^ 2 / 2) by field_simp [hL.ne']; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonpos (by linarith [ht.2]),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * L), neg_sub]
      exact mul_le_mul_of_nonneg_left hI₁ (div_nonneg (by linarith [ht.2]) (by positivity))
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [ht.1]) (by positivity))]
      exact mul_le_mul_of_nonneg_left hI₂ (div_nonneg (by linarith [ht.1]) (by positivity))
  exact hsum.trans (by nlinarith)

/-- Sharp `C¹` derivative norm estimate: `‖dirichletGreenOpDeriv L h t‖ ≤ L * M` on `[-L, L]`. -/
theorem norm_dirichletGreenOpDeriv_le {L M : ℝ} (hL : 0 < L) {h : ℝ → E}
    (hM : ∀ s ∈ Icc (-L) L, ‖h s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    ‖dirichletGreenOpDeriv L h t‖ ≤ L * M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 ⟨by linarith, hL.le⟩)
  obtain ⟨hI₁, hI₂⟩ := dirichletGreenOp_integral_bounds hM ht
  have hsum : ‖dirichletGreenOpDeriv L h t‖ ≤ ((t ^ 2 + L ^ 2) / (2 * L)) * M := by
    rw [show ((t ^ 2 + L ^ 2) / (2 * L)) * M =
        (1 / (2 * L)) * (M * (t + L) ^ 2 / 2) + (1 / (2 * L)) * (M * (L - t) ^ 2 / 2) by
      field_simp [hL.ne']; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by assumption) (by positivity)
  exact hsum.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by nlinarith [ht.1, ht.2])) hM_nn)

section Complete

variable [CompleteSpace E]

private lemma dirichletGreenOp_hasDerivWithinAt_integrals {L : ℝ} {h : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    HasDerivWithinAt (fun x ↦ ∫ s in (-L)..x, (s + L) • h s) ((t + L) • h t) (Icc (-L) L) t ∧
      HasDerivWithinAt (fun x ↦ ∫ s in x..L, (s - L) • h s) (-((t - L) • h t)) (Icc (-L) L) t := by
  have : Fact (t ∈ Icc (-L) L) := ⟨ht⟩
  have hf₁ : ContinuousOn (fun s ↦ (s + L) • h s) (Icc (-L) L) :=
    (continuousOn_id.add continuousOn_const).smul hh
  have hf₂ : ContinuousOn (fun s ↦ (s - L) • h s) (Icc (-L) L) :=
    (continuousOn_id.sub continuousOn_const).smul hh
  exact ⟨intervalIntegral.integral_hasDerivWithinAt_right
      (hf₁.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
      (hf₁.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf₁ t ht),
    intervalIntegral.integral_hasDerivWithinAt_left
      (hf₂.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
      (hf₂.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf₂ t ht)⟩

/-- First derivative within `[-L, L]` of `ODE.dirichletGreenOp L h`. -/
theorem hasDerivWithinAt_dirichletGreenOp {L : ℝ} {h : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    HasDerivWithinAt (dirichletGreenOp L h) (dirichletGreenOpDeriv L h t) (Icc (-L) L) t := by
  obtain ⟨hI₁, hI₂⟩ := dirichletGreenOp_hasDerivWithinAt_integrals hh ht
  convert ((((hasDerivWithinAt_id t (Icc (-L) L)).sub_const L).div_const (2 * L)).smul hI₁).fun_add
    ((((hasDerivWithinAt_id t (Icc (-L) L)).add_const L).div_const (2 * L)).smul hI₂) using 1
  · funext x; rfl
  · simp only [dirichletGreenOpDeriv_def, id_eq, smul_neg, smul_smul]
    rw [show (t + L) / (2 * L) * (t - L) = (t - L) / (2 * L) * (t + L) by ring]; abel

/-- Second derivative within `[-L, L]` of `ODE.dirichletGreenOp L h` (`0 < L`). -/
theorem hasDerivWithinAt_dirichletGreenOpDeriv {L : ℝ} (hL : 0 < L) {h : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    HasDerivWithinAt (dirichletGreenOpDeriv L h) (h t) (Icc (-L) L) t := by
  obtain ⟨hI₁, hI₂⟩ := dirichletGreenOp_hasDerivWithinAt_integrals hh ht
  convert (hI₁.const_smul (1 / (2 * L))).fun_add (hI₂.const_smul (1 / (2 * L))) using 1
  · funext x; rfl
  · rw [smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul,
      show 1 / (2 * L) * (t + L) - 1 / (2 * L) * (t - L) = 1 by field_simp [hL.ne']; ring, one_smul]

/-- `ODE.dirichletGreenOp L h` is `C²` on `[-L, L]` for `0 < L` and continuous `h`. -/
theorem contDiffOn_two_dirichletGreenOp {L : ℝ} (hL : 0 < L) {h : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) : ContDiffOn ℝ 2 (dirichletGreenOp L h) (Icc (-L) L) := by
  have hud := uniqueDiffOn_Icc (by linarith : -L < L)
  have hcd1 : ContDiffOn ℝ 1 (dirichletGreenOpDeriv L h) (Icc (-L) L) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun _ ht ↦ (hasDerivWithinAt_dirichletGreenOpDeriv hL hh ht).differentiableWithinAt,
       hh.congr fun _ ht ↦ (hasDerivWithinAt_dirichletGreenOpDeriv hL hh ht).derivWithin (hud _ ht)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ ht ↦ (hasDerivWithinAt_dirichletGreenOp hh ht).differentiableWithinAt,
    fun htop ↦ by simp at htop,
    hcd1.congr fun _ ht ↦ (hasDerivWithinAt_dirichletGreenOp hh ht).derivWithin (hud _ ht)⟩

/-- Exact second `iteratedDerivWithin` identity for `ODE.dirichletGreenOp L h` on `[-L, L]`. -/
theorem iteratedDerivWithin_two_dirichletGreenOp {L : ℝ} (hL : 0 < L) {h : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    iteratedDerivWithin 2 (dirichletGreenOp L h) (Icc (-L) L) t = h t := by
  have hud := uniqueDiffOn_Icc (by linarith : -L < L)
  have hd1 : EqOn (derivWithin (dirichletGreenOp L h) (Icc (-L) L)) (dirichletGreenOpDeriv L h)
      (Icc (-L) L) := fun _ hs ↦ (hasDerivWithinAt_dirichletGreenOp hh hs).derivWithin (hud _ hs)
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ht)]
  exact (hasDerivWithinAt_dirichletGreenOpDeriv hL hh ht).derivWithin (hud t ht)

/-- Exact interior second-derivative equation `deriv (deriv (dirichletGreenOp L h)) t = h t`. -/
theorem deriv_deriv_dirichletGreenOp {L : ℝ} (hL : 0 < L) {h : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
    deriv (deriv (dirichletGreenOp L h)) t = h t := by
  have hid := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    ((contDiffOn_two_dirichletGreenOp hL hh).contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (Ioo_subset_Icc_self ht)
  rw [iteratedDerivWithin_two_dirichletGreenOp hL hh (Ioo_subset_Icc_self ht),
    iteratedDeriv_succ, iteratedDeriv_one] at hid
  exact hid.symm

/-- Uniqueness for the 1D Dirichlet problem on `[-L, L]`: any `C²` function `u` vanishing at `±L`
with `u'' = h` on `(-L, L)` coincides with `dirichletGreenOp L h` on `[-L, L]`. -/
theorem eqOn_dirichletGreenOp_of_deriv2_eq {L : ℝ} (hL : 0 < L) {h u : ℝ → E}
    (hh : ContinuousOn h (Icc (-L) L)) (hu : ContDiffOn ℝ 2 u (Icc (-L) L))
    (hneg : u (-L) = 0) (hpos : u L = 0)
    (hode : ∀ t ∈ Ioo (-L) L, deriv (deriv u) t = h t) :
    EqOn u (dirichletGreenOp L h) (Icc (-L) L) := by
  let g := dirichletGreenOp L h; have hg := contDiffOn_two_dirichletGreenOp hL hh
  let w : ℝ → E := fun t ↦ u t - g t; have hw := hu.sub hg
  have hw'_const : ∀ t ∈ Ioo (-L) L, deriv w t = deriv w 0 := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (contDiffOn_two_deriv_hasDerivAt hw hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hd1 : deriv w =ᶠ[𝓝 s] fun x ↦ deriv u x - deriv g x :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hx ↦
            ((contDiffOn_two_hasDerivAt hu hx).fun_sub (contDiffOn_two_hasDerivAt hg hx)).deriv
        rw [hd1.deriv_eq, ((contDiffOn_two_deriv_hasDerivAt hu hs).fun_sub
          (contDiffOn_two_deriv_hasDerivAt hg hs)).deriv,
          hode s hs, deriv_deriv_dirichletGreenOp hL hh hs, sub_self]; rfl) ht ⟨by linarith, hL⟩
  let c : E := deriv w 0; let φ : ℝ → E := fun t ↦ w t - (t + L) • c
  have hφ_d : ∀ t ∈ Ioo (-L) L, HasDerivAt φ 0 t := fun t ht ↦ by
    have hw_at : HasDerivAt w c t := by
      have h := contDiffOn_two_hasDerivAt hw ht; rwa [hw'_const t ht] at h
    convert hw_at.fun_sub (by simpa using ((hasDerivAt_id t).add_const L).smul_const c) using 1
    exact (sub_self c).symm
  have hφ_Icc : ∀ t ∈ Icc (-L) L, φ t = φ 0 := fun t ht ↦
    ((closure_Ioo (by linarith : -L ≠ L)).symm.trans_subset (c := Icc (-L) L ∩ φ ⁻¹' {φ 0})
      (closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs,
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun x hx ↦ (hφ_d x hx).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ (hφ_d x hx).deriv) hs ⟨by linarith, hL⟩⟩)
        ((hw.continuousOn.sub ((continuousOn_id.add continuousOn_const).smul
          continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)) ht).2
  have hφ0 : φ 0 = 0 := by rw [← hφ_Icc (-L) ⟨le_rfl, by linarith⟩]; simp [φ, w, g, hneg]
  have hφL : φ L = 0 := by rw [hφ_Icc L ⟨by linarith, le_rfl⟩, hφ0]
  have hc0 : c = 0 := by
    simp only [φ, w, g, hpos, dirichletGreenOp_self, sub_self, zero_sub, neg_eq_zero] at hφL
    exact (smul_eq_zero.mp (by rwa [show L + L = 2 * L by ring] at hφL)).resolve_left
      (by positivity)
  intro t ht; simpa [φ, hc0, w, sub_eq_zero] using (hφ_Icc t ht).trans hφ0

end Complete

end DirichletGreen

/-! ### 4. Unconditional Schaefer Existence and Exhausting-Interval Compactness -/

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_bound_uncurry_Icc_closedBall {F : ℝ → E → E} {K R : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc (-K) K ×ˢ univ)) :
    ∃ M ≥ 0, ∀ s ∈ Icc (-K) K, ∀ x ∈ closedBall (0 : E) R, ‖F s x‖ ≤ M := by
  have hKc : IsCompact (Icc (-K) K ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 _)
  obtain ⟨M, hM⟩ := (hKc.image_of_continuousOn
    ((hF.mono (prod_mono Subset.rfl (subset_univ _))).norm)).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 0, le_max_right M 0, fun s hs x hx ↦ ?_⟩
  have hm := hM ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm
  exact hm.trans (le_max_left M 0)

private lemma exists_delta_uncurry_Icc_closedBall {F : ℝ → E → E} {K R ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (Function.uncurry F) (Icc (-K) K ×ˢ univ)) :
    ∃ δ > 0, ∀ s ∈ Icc (-K) K, ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      dist x y < δ → dist (F s x) (F s y) < ε := by
  have hKc : IsCompact (Icc (-K) K ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 _)
  obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous (hF.mono (prod_mono Subset.rfl (subset_univ _)))) ε hε
  exact ⟨δ, hδ, fun s hs x hx y hy hxy ↦ hδs (s, x) ⟨hs, hx⟩ (s, y) ⟨hs, hy⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg])⟩

/-- **Unconditional Schaefer existence theorem for 1D semilinear Dirichlet BVPs**: on a
finite-dimensional real normed space `E`, if every `C²` solution of `u'' = θ • F(t, u)`
(`θ ∈ [0, 1]`) with `u(±L) = 0` satisfies `‖u t‖ ≤ R` on `[-L, L]`, then `u'' = F(t, u)` has a
`C²` solution with `u(±L) = 0` and `‖u t‖ ≤ R`. -/
theorem exists_contDiffOn_dirichletBVP_of_apriori {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    {F : ℝ → E → E} (hF : ContinuousOn (Function.uncurry F) (Icc (-L) L ×ˢ univ))
    (hapriori : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u : ℝ → E,
      ContDiffOn ℝ 2 u (Icc (-L) L) → u (-L) = 0 → u L = 0 →
      (∀ t ∈ Ioo (-L) L, deriv (deriv u) t = θ • F t (u t)) →
      ∀ t ∈ Icc (-L) L, ‖u t‖ ≤ R) :
    ∃ u : ℝ → E,
      ContDiffOn ℝ 2 u (Icc (-L) L) ∧ u (-L) = 0 ∧ u L = 0 ∧
      (∀ t ∈ Ioo (-L) L, deriv (deriv u) t = F t (u t)) ∧
      (∀ t ∈ Icc (-L) L, iteratedDerivWithin 2 u (Icc (-L) L) t = F t (u t)) ∧
      (∀ t ∈ Icc (-L) L, ‖u t‖ ≤ R) := by
  let clamp : ℝ → Icc (-L) L := fun t ↦
    ⟨max (-L) (min t L), le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcl : ∀ {t : ℝ} (ht : t ∈ Icc (-L) L), clamp t = ⟨t, ht⟩ := fun ht ↦ by
    ext; simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let rhs : C(Icc (-L) L, E) → ℝ → E := fun v s ↦ F s (v (clamp s))
  have hrhs : ∀ v : C(Icc (-L) L, E), ContinuousOn (rhs v) (Icc (-L) L) := fun v ↦
    hF.comp (continuousOn_id.prodMk (v.continuous.comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)).continuousOn)
      fun _ hs ↦ ⟨hs, trivial⟩
  let V : C(Icc (-L) L, E) → C(Icc (-L) L, E) := fun v ↦
    ⟨fun t ↦ dirichletGreenOp L (rhs v) t.val,
      ((contDiffOn_two_dirichletGreenOp hL (hrhs v)).continuousOn).comp_continuous
        continuous_subtypeVal fun t ↦ t.property⟩
  have hS : SchaeferBounded V R := fun v θ hθ0 hθ1 hv ↦ by
    have hhθ : ContinuousOn (fun s ↦ θ • rhs v s) (Icc (-L) L) := continuousOn_const.smul (hrhs v)
    let u : ℝ → E := dirichletGreenOp L (fun s ↦ θ • rhs v s)
    have hu_eq : ∀ {t : ℝ} (ht : t ∈ Icc (-L) L), u t = v ⟨t, ht⟩ := fun {t} ht ↦ by
      rw [congrArg (fun f : C(Icc (-L) L, E) ↦ f ⟨t, ht⟩) hv]; exact dirichletGreenOp_smul L θ _ t
    have hb := hapriori θ ⟨hθ0, hθ1⟩ u (contDiffOn_two_dirichletGreenOp hL hhθ)
      (dirichletGreenOp_neg L _) (dirichletGreenOp_self L _) fun t ht ↦ by
        rw [deriv_deriv_dirichletGreenOp hL hhθ ht]
        simp [rhs, hcl (Ioo_subset_Icc_self ht), hu_eq (Ioo_subset_Icc_self ht)]
    exact (ContinuousMap.norm_le _ hR).mpr fun t ↦
      by rw [← hu_eq t.property]; exact hb t.val t.property
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]; intro v₀ ε hε
    let c : ℝ := L ^ 2 / 2 + 1; have hc_pos : 0 < c := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁s⟩ :=
      exists_delta_uncurry_Icc_closedBall (R := ‖v₀‖ + 1) (ε := ε / c) (by positivity) hF
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun v hv ↦ ?_⟩
    have hv₁ : dist v v₀ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv₂ : dist v v₀ < δ₁ := lt_of_lt_of_le hv (min_le_right _ _)
    have hdiff : ∀ s ∈ Icc (-L) L, ‖rhs v s - rhs v₀ s‖ ≤ ε / c := fun s hs ↦ by
      have hd_pt : ‖v ⟨s, hs⟩ - v₀ ⟨s, hs⟩‖ ≤ dist v v₀ := by
        rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (v - v₀) ⟨s, hs⟩
      have hv_ball : v ⟨s, hs⟩ ∈ closedBall 0 (‖v₀‖ + 1) :=
        mem_closedBall_zero_iff.mpr <| by
          linarith [norm_le_insert' (v ⟨s, hs⟩) (v₀ ⟨s, hs⟩),
            ContinuousMap.norm_coe_le_norm v₀ ⟨s, hs⟩]
      have hv₀_ball : v₀ ⟨s, hs⟩ ∈ closedBall 0 (‖v₀‖ + 1) :=
        mem_closedBall_zero_iff.mpr
          ((ContinuousMap.norm_coe_le_norm v₀ ⟨s, hs⟩).trans (by linarith))
      simpa [rhs, hcl hs, dist_eq_norm] using
        (hδ₁s s hs (v ⟨s, hs⟩) hv_ball (v₀ ⟨s, hs⟩) hv₀_ball
          (by rw [dist_eq_norm]; exact hd_pt.trans_lt hv₂)).le
    rw [dist_eq_norm]
    have hnorm : ‖V v - V v₀‖ ≤ (L ^ 2 / 2) * (ε / c) :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
        have heq : (V v - V v₀) t = dirichletGreenOp L (fun s ↦ rhs v s - rhs v₀ s) t.val :=
          (dirichletGreenOp_sub (hrhs v) (hrhs v₀) t.property).symm
        rw [heq]; exact norm_dirichletGreenOp_le hL hdiff t.property
    exact hnorm.trans_lt (by
      rw [← mul_div_assoc, mul_comm (L ^ 2 / 2) ε, mul_div_assoc]
      exact mul_lt_of_lt_one_right hε ((div_lt_one hc_pos).mpr (by dsimp [c]; linarith)))
  obtain ⟨M', hM'_nn, hM'⟩ := exists_bound_uncurry_Icc_closedBall (R := R + 1) hF
  let B : Set C(Icc (-L) L, E) := closedBall 0 (R + 1)
  have hF_M' : ∀ v ∈ B, ∀ s ∈ Icc (-L) L, ‖rhs v s‖ ≤ M' := fun v hv s hs ↦ by
    simpa [rhs, hcl hs] using hM' s hs (v ⟨s, hs⟩) (mem_closedBall_zero_iff.mpr
      ((ContinuousMap.norm_coe_le_norm v ⟨s, hs⟩).trans (mem_closedBall_zero_iff.mp hv)))
  let Kl : NNReal := ⟨L * M', by positivity⟩
  have hLip : ∀ v : B, LipschitzWith Kl (V v.val) := fun v ↦
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := dirichletGreenOp L (rhs v.val)) (f' := dirichletGreenOpDeriv L (rhs v.val)) (C :=
          L * M')
        (fun _ hs ↦ hasDerivWithinAt_dirichletGreenOp (hrhs v.val) hs)
        (fun _ hs ↦ norm_dirichletGreenOpDeriv_le hL (hF_M' v.val v.property) hs)
        (convex_Icc (-L) L) t₂.property t₁.property
      rw [Real.norm_eq_abs] at hmv; exact hmv
  have hK : IsCompact (closure (range fun v : B ↦ V v.val)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (LipschitzWith.uniformEquicontinuous (fun v : B ↦ ⇑(V v.val)) Kl hLip).equicontinuous
      fun t ↦ ⟨closedBall 0 ((L ^ 2 / 2) * M'), isCompact_closedBall 0 _, fun v ↦
        mem_closedBall_zero_iff.mpr (norm_dirichletGreenOp_le hL
          (hF_M' v.val v.property) t.property)⟩
  obtain ⟨v, hv_mem, hv_fp⟩ := exists_fixed_point_of_schaeferBounded hR hS hV_cont hK
    fun v hv ↦ subset_closure ⟨⟨v, hv⟩, rfl⟩
  let u : ℝ → E := dirichletGreenOp L (rhs v)
  have hu_eq : ∀ {t : ℝ} (ht : t ∈ Icc (-L) L), u t = v ⟨t, ht⟩ := fun ht ↦
    congrArg (fun f : C(Icc (-L) L, E) ↦ f ⟨_, ht⟩) hv_fp
  exact ⟨u, contDiffOn_two_dirichletGreenOp hL (hrhs v), dirichletGreenOp_neg L _,
    dirichletGreenOp_self L _,
    fun t ht ↦ by rw [deriv_deriv_dirichletGreenOp hL (hrhs v) ht]
                  simp [rhs, hcl (Ioo_subset_Icc_self ht), hu_eq (Ioo_subset_Icc_self ht)],
    fun t ht ↦ by rw [iteratedDerivWithin_two_dirichletGreenOp hL (hrhs v) ht]
                  simp [rhs, hcl ht, hu_eq ht],
    fun t ht ↦ by
      rw [hu_eq ht]
      exact (ContinuousMap.norm_coe_le_norm v ⟨t, ht⟩).trans
        (mem_closedBall_zero_iff.mp hv_mem)⟩

private lemma exhausting_loc_bounds {F : ℝ → E → E} (hF : Continuous (Function.uncurry F))
    {L : ℕ → ℝ} {N₀ : ℕ} (hN₀ : ∀ b ≥ N₀, 2 ≤ L b) {M₀ : ℝ} {u : ℕ → ℝ → E}
    (hu_diff : ∀ n, ContDiffOn ℝ 2 (u n) (Icc (-L n) (L n)))
    (hu_bound : ∀ n, ∀ t ∈ Icc (-L n) (L n), ‖u n t‖ ≤ M₀)
    (hu_ode : ∀ n, ∀ t ∈ Ioo (-L n) (L n), deriv (deriv (u n)) t = F t (u n t))
    {K : ℝ} (hK : 2 ≤ K) :
    ∃ M₂ ≥ 0, ∀ k : ℕ, ∀ s ∈ Ioo (-min (L (k + N₀)) K) (min (L (k + N₀)) K),
      ‖deriv (u (k + N₀)) s‖ ≤ 2 * M₀ + M₂ / 2 ∧ ‖deriv (deriv (u (k + N₀))) s‖ ≤ M₂ := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_uncurry_Icc_closedBall (K := K) (R := M₀) hF.continuousOn
  refine ⟨M₂, hM₂_nn, fun k s hs ↦ ?_⟩
  let ρ : ℝ := min (L (k + N₀)) K
  have hρ : 2 ≤ ρ := le_min (hN₀ (k + N₀) (Nat.le_add_left N₀ k)) hK
  have hsubL : Icc (-ρ) ρ ⊆ Icc (-L (k + N₀)) (L (k + N₀)) :=
    Icc_subset_Icc (by linarith [min_le_left (L (k + N₀)) K]) (min_le_left _ _)
  have hM₂_oo : ∀ y ∈ Ioo (-ρ) ρ, ‖deriv (deriv (u (k + N₀))) y‖ ≤ M₂ := fun y hy ↦ by
    rw [hu_ode (k + N₀) y (Ioo_subset_Ioo (by linarith [min_le_left (L (k + N₀)) K])
      (min_le_left _ _) hy)]
    exact hM₂ y (Icc_subset_Icc (by linarith [min_le_right (L (k + N₀)) K]) (min_le_right _ _)
      (Ioo_subset_Icc_self hy)) (u (k + N₀) y)
      (mem_closedBall_zero_iff.mpr (hu_bound (k + N₀) y (hsubL (Ioo_subset_Icc_self hy))))
  have hd1 := norm_deriv_le_of_contDiffOn_two_Icc (a := -ρ) (b := ρ) (h := 1) (by linarith)
    zero_lt_one (by linarith) ((hu_diff (k + N₀)).mono hsubL)
    (fun y hy ↦ hu_bound (k + N₀) y (hsubL hy)) hM₂_oo hs
  exact ⟨by linarith, hM₂_oo s hs⟩

private lemma exhausting_subseq {F : ℝ → E → E} (hF : Continuous (Function.uncurry F))
    {L : ℕ → ℝ} {N₀ : ℕ} (hN₀ : ∀ b ≥ N₀, 2 ≤ L b) (hL : Tendsto L atTop atTop)
    {M₀ : ℝ} {u : ℕ → ℝ → E}
    (hu_diff : ∀ n, ContDiffOn ℝ 2 (u n) (Icc (-L n) (L n)))
    (hu_bound : ∀ n, ∀ t ∈ Icc (-L n) (L n), ‖u n t‖ ≤ M₀)
    (hu_ode : ∀ n, ∀ t ∈ Ioo (-L n) (L n), deriv (deriv (u n)) t = F t (u n t)) :
    ∃ (φ : ℕ → ℕ) (g : C(ℝ, E × E)), StrictMono φ ∧ ∀ K : ℝ, 0 ≤ K →
      TendstoUniformlyOn (fun k ↦ u (φ k)) (fun t ↦ (g t).1) atTop (Icc (-K) K) ∧
      TendstoUniformlyOn (fun k ↦ deriv (u (φ k))) (fun t ↦ (g t).2) atTop (Icc (-K) K) := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (u N₀ 0)).trans
    (hu_bound N₀ 0 ⟨by linarith [hN₀ N₀ le_rfl], by linarith [hN₀ N₀ le_rfl]⟩)
  let r : ℕ → ℝ := fun k ↦ L (k + N₀) - 1
  have hr : ∀ k, 1 ≤ r k := fun k ↦ by dsimp [r]; linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)]
  let clamp : ℕ → ℝ → ℝ := fun k t ↦ max (min t (r k)) (-r k)
  have hcmem : ∀ k t, clamp k t ∈ Icc (-r k) (r k) := fun k _ ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [hr k])⟩
  have hcabs : ∀ k t, |clamp k t| ≤ |t| := fun k t ↦
    abs_le.mpr ⟨le_max_of_le_left (le_min (neg_abs_le t) (by linarith [hr k, abs_nonneg t])),
      max_le ((min_le_left t (r k)).trans (le_abs_self t)) (by linarith [hr k, abs_nonneg t])⟩
  have hclip : ∀ k, LipschitzWith 1 (clamp k) := fun k ↦
    (LipschitzWith.id.min_const (r k)).max_const (-r k)
  let w : ℕ → C(ℝ, E × E) := fun k ↦
    ⟨fun t ↦ (u (k + N₀) (clamp k t), deriv (u (k + N₀)) (clamp k t)), by
      have hsub : ∀ t, clamp k t ∈ Ioo (-L (k + N₀)) (L (k + N₀)) := fun t ↦
        ⟨by linarith [(hcmem k t).1, show r k = L (k + N₀) - 1 from rfl],
         by linarith [(hcmem k t).2, show r k = L (k + N₀) - 1 from rfl]⟩
      exact (((hu_diff (k + N₀)).continuousOn.mono Ioo_subset_Icc_self).comp_continuous
          (hclip k).continuous hsub).prodMk
        (((((hu_diff (k + N₀)).mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1)
          isOpen_Ioo (by norm_num)).continuousOn).comp_continuous (hclip k).continuous hsub)⟩
  have hequi : Equicontinuous fun k ↦ ⇑(w k) := fun t₀ ↦ by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨M₂, hM₂_nn, hbounds⟩ := exhausting_loc_bounds (K := |t₀| + 2) hF hN₀ hu_diff hu_bound
      hu_ode (by linarith [abs_nonneg t₀])
    let M₁ : ℝ := 2 * M₀ + M₂ / 2; have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; linarith
    let C : ℝ := max M₁ M₂ + 1; have hC_pos : 0 < C := by linarith [le_max_left M₁ M₂]
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (by positivity), fun t ht k ↦ ?_⟩
    have ht1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)
    have htε : |t - t₀| < ε / C := by
      simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
    let ρ : ℝ := min (L (k + N₀)) (|t₀| + 2)
    have hin : ∀ x : ℝ, |x - t₀| < 1 → clamp k x ∈ Ioo (-ρ) ρ := fun x hx ↦
      abs_lt.mp (lt_min (by linarith [abs_le.mpr (hcmem k x)])
        (by linarith [hcabs k x, abs_sub_abs_le_abs_sub x t₀]))
    have hsubL : Ioo (-ρ) ρ ⊆ Ioo (-L (k + N₀)) (L (k + N₀)) :=
      Ioo_subset_Ioo (by linarith [min_le_left (L (k + N₀)) (|t₀| + 2)]) (min_le_left _ _)
    have hmv : ∀ {f f' : ℝ → E} {B : ℝ}, 0 ≤ B →
        (∀ s ∈ Ioo (-ρ) ρ, HasDerivAt f (f' s) s) → (∀ s ∈ Ioo (-ρ) ρ, ‖f' s‖ ≤ B) →
        dist (f (clamp k t₀)) (f (clamp k t)) ≤ B * |t - t₀| := fun hB hfd hfb ↦ by
      rw [dist_eq_norm]
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hfd s hs).hasDerivWithinAt) hfb (convex_Ioo (-ρ) ρ) (hin t ht1)
        (hin t₀ (by simp))
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by rw [abs_sub_comm]; simpa [Real.dist_eq] using (hclip k).dist_le_mul t t₀) hB)
    have hp : dist (w k t₀) (w k t) ≤ max M₁ M₂ * |t - t₀| := by
      rw [Prod.dist_eq]; exact max_le
        ((hmv hM₁_nn (fun s hs ↦ contDiffOn_two_hasDerivAt (hu_diff (k + N₀)) (hsubL hs))
          (fun s hs ↦ (hbounds k s hs).1)).trans
          (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (abs_nonneg _)))
        ((hmv hM₂_nn (fun s hs ↦ contDiffOn_two_deriv_hasDerivAt (hu_diff (k + N₀)) (hsubL hs))
          (fun s hs ↦ (hbounds k s hs).2)).trans
          (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (abs_nonneg _)))
    calc dist (w k t₀) (w k t) ≤ C * |t - t₀| := hp.trans
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _))
      _ < C * (ε / C) := mul_lt_mul_of_pos_left htε hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hpt : ∀ t : ℝ, ∃ Q : Set (E × E), IsCompact Q ∧ ∀ k : ℕ, w k t ∈ Q := fun t ↦ by
    obtain ⟨M₂, -, hbounds⟩ := exhausting_loc_bounds (K := |t| + 2) hF hN₀ hu_diff hu_bound hu_ode
      (by linarith [abs_nonneg t])
    refine ⟨closedBall (0 : E) M₀ ×ˢ closedBall (0 : E) (2 * M₀ + M₂ / 2),
      (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _), fun k ↦ ?_⟩
    have h1 : |clamp k t| ≤ L (k + N₀) - 1 := abs_le.mpr (hcmem k t)
    exact ⟨mem_closedBall_zero_iff.mpr (hu_bound (k + N₀) (clamp k t) (abs_le.mp (by linarith))),
      mem_closedBall_zero_iff.mpr (hbounds k (clamp k t) (abs_lt.mp (lt_min (by linarith)
        (by linarith [hcabs k t])))).1⟩
  obtain ⟨g, -, ψ, hψ_mono, hg_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt).tendsto_subseq
      fun k ↦ subset_closure (mem_range_self k)
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hφ_mono : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀
  refine ⟨φ, g, hφ_mono, fun K _ ↦ ?_⟩
  have hKu := (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg_lim)) (Icc (-K) K) isCompact_Icc
  have hev : ∀ᶠ k in atTop, K ≤ r (ψ k) := by
    filter_upwards [(hL.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (K + 1)] with k hk
    change K + 1 ≤ L (ψ k + N₀) at hk; change K ≤ L (ψ k + N₀) - 1; linarith
  refine ⟨(uniformContinuous_fst.comp_tendstoUniformlyOn hKu).congr ?_,
    (uniformContinuous_snd.comp_tendstoUniformlyOn hKu).congr ?_⟩ <;>
  · filter_upwards [hev] with k hk t ht
    simp [w, φ, clamp, min_eq_left (ht.2.trans hk), max_eq_left (by linarith [ht.1] : -r (ψ k) ≤ t)]

/-- **Exhausting-interval `C²(ℝ, E)` compactness theorem**: for finite-dimensional `E`, continuous
`F : ℝ → E → E`, `L n → +∞`, and `C²` solutions `u n` of `u'' = F(t, u)` on `[-L n, L n]` with
`‖u n t‖ ≤ M₀`, there exist a strictly increasing subsequence `φ` and a global `C²` solution `v` of
`v'' = F(t, v)` with `‖v t‖ ≤ M₀` and uniform `C¹` convergence on every `[-K, K]` (`0 ≤ K`). -/
theorem exists_contDiff_wholeLine_of_exhausting_dirichlet {F : ℝ → E → E}
    (hF : Continuous (Function.uncurry F)) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {M₀ : ℝ} {u : ℕ → ℝ → E}
    (hu_diff : ∀ n, ContDiffOn ℝ 2 (u n) (Icc (-L n) (L n)))
    (hu_bound : ∀ n, ∀ t ∈ Icc (-L n) (L n), ‖u n t‖ ≤ M₀)
    (hu_ode : ∀ n, ∀ t ∈ Ioo (-L n) (L n), deriv (deriv (u n)) t = F t (u n t)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → E), StrictMono φ ∧ ContDiff ℝ 2 v ∧
      (∀ t, ‖v t‖ ≤ M₀) ∧ (∀ t, deriv (deriv v) t = F t (v t)) ∧
      (∀ K : ℝ, 0 ≤ K →
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (Icc (-K) K) ∧
        TendstoUniformlyOn (fun k ↦ deriv (u (φ k))) (deriv v) atTop (Icc (-K) K)) := by
  obtain ⟨N₀, hN₀⟩ := (hL.eventually_ge_atTop 2).exists_forall_of_atTop
  obtain ⟨φ, g, hφ_mono, hunif⟩ := exhausting_subseq hF hN₀ hL hu_diff hu_bound hu_ode
  let v : ℝ → E := fun t ↦ (g t).1; let v' : ℝ → E := fun t ↦ (g t).2
  have hLφ : Tendsto (fun k ↦ L (φ k)) atTop atTop := hL.comp hφ_mono.tendsto_atTop
  have hv_bound : ∀ t, ‖v t‖ ≤ M₀ := fun t ↦ by
    let K : ℝ := |t| + 1; have ht : t ∈ Icc (-K) K := abs_le.mp (by dsimp [K]; linarith)
    refine le_of_tendsto ((continuous_norm.tendsto (v t)).comp
      ((hunif K (by dsimp [K]; positivity)).1.tendsto_at ht)) ?_
    filter_upwards [hLφ.eventually_ge_atTop K] with k hk
    exact hu_bound (φ k) t ⟨by linarith [ht.1], ht.2.trans hk⟩
  have hv_d : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
    let K : ℝ := |t| + 1; have hp := hunif K (by dsimp [K]; positivity)
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hp.2.mono Ioo_subset_Icc_self) ?_
      (fun s hs ↦ hp.1.tendsto_at (Ioo_subset_Icc_self hs)) (abs_lt.mp (by dsimp [K]; linarith))
    filter_upwards [hLφ.eventually_ge_atTop K] with k hk s hs
    exact contDiffOn_two_hasDerivAt (hu_diff (φ k)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdv : deriv v = v' := funext fun t ↦ (hv_d t).deriv
  have hv'_d : ∀ t, HasDerivAt v' (F t (v t)) t := fun t ↦ by
    let K : ℝ := |t| + 1; have hp := hunif K (by dsimp [K]; positivity)
    have hFu : TendstoUniformlyOn (fun k s ↦ F s (u (φ k) s)) (fun s ↦ F s (v s))
        atTop (Ioo (-K) K) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨δ, hδ, hδs⟩ :=
        exists_delta_uncurry_Icc_closedBall (K := K) (R := M₀) hε hF.continuousOn
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp.1 δ hδ,
        hLφ.eventually_ge_atTop K] with k hk hLk s hs
      have hsc : s ∈ Icc (-K) K := Ioo_subset_Icc_self hs
      exact hδs s hsc (v s) (mem_closedBall_zero_iff.mpr (hv_bound s)) (u (φ k) s)
        (mem_closedBall_zero_iff.mpr (hu_bound (φ k) s ⟨by linarith [hsc.1], hsc.2.trans hLk⟩))
        (hk s hsc)
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hFu ?_
      (fun s hs ↦ hp.2.tendsto_at (Ioo_subset_Icc_self hs)) (abs_lt.mp (by dsimp [K]; linarith))
    filter_upwards [hLφ.eventually_ge_atTop K] with k hk s hs
    have hsL : s ∈ Ioo (-L (φ k)) (L (φ k)) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [hu_ode (φ k) s hsL] using contDiffOn_two_deriv_hasDerivAt (hu_diff (φ k)) hsL
  have hv_cd : ContDiff ℝ 2 v := by
    have hv'1 : ContDiff ℝ 1 v' := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hv'_d t).differentiableAt,
       by rw [show deriv v' = fun t ↦ F t (v t) from funext fun t ↦ (hv'_d t).deriv]
          exact hF.comp (continuous_id.prodMk (continuous_fst.comp g.continuous))⟩
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hv_d t).differentiableAt, fun htop ↦ by simp at htop, by rwa [hdv]⟩
  exact ⟨φ, v, hφ_mono, hv_cd, hv_bound, fun t ↦ by rw [hdv]; exact (hv'_d t).deriv,
    fun K hK ↦ by rw [hdv]; exact hunif K hK⟩

end FiniteDim

/-! ### 5. Active Witnesses and Sharpness Counterexamples -/

/-- Active quadratic witness on `ℝ`: `dirichletGreenOp L 1 t = (t ^ 2 - L ^ 2) / 2` on `[-L, L]`. -/
theorem dirichletGreenOp_const_one {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    dirichletGreenOp L (fun _ : ℝ ↦ (1 : ℝ)) t = (t ^ 2 - L ^ 2) / 2 := by
  let u : ℝ → ℝ := fun s ↦ (s ^ 2 - L ^ 2) / 2
  have hu_ode : ∀ s ∈ Ioo (-L) L, deriv (deriv u) s = 1 := fun _ _ ↦ by
    rw [show deriv u = fun x : ℝ ↦ x from funext fun x ↦
      (by simpa [u] using ((hasDerivAt_pow 2 x).sub_const (L ^ 2)).div_const 2 :
        HasDerivAt u x x).deriv, deriv_id'']
  exact (eqOn_dirichletGreenOp_of_deriv2_eq hL continuousOn_const
    (((contDiffOn_id.pow 2).sub contDiffOn_const).div_const 2) (by simp) (by simp)
    hu_ode ht).symm

/-- Active non-vacuity witness on `[-1, 1]`: `u'' = 1`, `u(±1) = 0` has a `C²` solution with
`u 0 ≠ 0`. -/
theorem exists_dirichletBVP_nontrivial :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc (-1) 1) ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      (∀ t ∈ Ioo (-1) 1, deriv (deriv u) t = 1) ∧ u 0 ≠ 0 :=
  ⟨dirichletGreenOp 1 (fun _ ↦ 1), contDiffOn_two_dirichletGreenOp zero_lt_one continuousOn_const,
    dirichletGreenOp_neg 1 _, dirichletGreenOp_self 1 _,
    fun _ ht ↦ deriv_deriv_dirichletGreenOp zero_lt_one continuousOn_const ht,
    by rw [dirichletGreenOp_const_one zero_lt_one ⟨by norm_num, by norm_num⟩]; norm_num⟩

/-- Sharpness counterexample for `ODE.exists_contDiffOn_dirichletBVP_of_apriori`: the resonant BVP
`u'' + (π / 2)² u = 1`, `u(±1) = 0` has no `C²` solution on `[-1, 1]`. -/
theorem not_exists_contDiffOn_dirichletBVP_resonant :
    ¬ ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc (-1) 1) ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      ∀ t ∈ Ioo (-1) 1, deriv (deriv u) t = -((Real.pi / 2) ^ 2) * u t + 1 := by
  rintro ⟨u, hu_cd, hu_neg, hu_pos, hu_ode⟩
  let ω : ℝ := Real.pi / 2
  let φ : ℝ → ℝ := fun t ↦ Real.cos (ω * t); let φ' : ℝ → ℝ := fun t ↦ -ω * Real.sin (ω * t)
  let W : ℝ → ℝ := fun t ↦ derivWithin u (Icc (-1) 1) t * φ t - u t * φ' t
  have hW_cont : ContinuousOn W (Icc (-1) 1) :=
    ((hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).sub
      (hu_cd.continuousOn.mul (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn)
  have hW_pos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < deriv W t := fun t ht ↦ by
    have hWeq : W =ᶠ[𝓝 t] fun s ↦ deriv u s * φ s - u s * φ' s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ by
        simp [W, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hφ1 : HasDerivAt φ (φ' t) t := by
      convert (Real.hasDerivAt_cos (ω * t)).comp t hlin using 1; · funext y; rfl
      · simp only [φ']; ring
    have hφ2 : HasDerivAt φ' (-(ω ^ 2) * φ t) t := by
      convert ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul (-ω) using 1
      · funext y; rfl
      · simp only [φ]; ring
    have hWd : HasDerivAt (fun s ↦ deriv u s * φ s - u s * φ' s) (φ t) t := by
      convert ((hu_ode t ht ▸ contDiffOn_two_deriv_hasDerivAt hu_cd ht).mul hφ1).fun_sub
        ((contDiffOn_two_hasDerivAt hu_cd ht).mul hφ2) using 1; ring
    rw [hWeq.deriv_eq, hWd.deriv]
    exact Real.cos_pos_of_mem_Ioo ⟨by dsimp [ω]; nlinarith [Real.pi_pos, ht.1],
      by dsimp [ω]; nlinarith [Real.pi_pos, ht.2]⟩
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hW_cont
    (by simpa [interior_Icc] using hW_pos)
  have hWn : W (-1) = 0 := by simp [W, φ, ω, hu_neg]
  have hWp : W 1 = 0 := by simp [W, φ, ω, hu_pos]
  linarith [hmono (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
    (by norm_num)]

end ODE
