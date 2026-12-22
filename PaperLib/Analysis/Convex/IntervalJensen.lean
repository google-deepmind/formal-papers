/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Interval Jensen Endpoint Rigidity, Scaled Integrals, and Quantitative Variance Bounds

Building on the real-interval Jensen inequalities in
`PaperLib.Analysis.Convex.IntervalJensen.Basic`
(which establish average containment and Jensen's inequality on arbitrary convex sets `I : Set ℝ`
without closedness or continuity hypotheses), this module provides:

1. **Endpoint rigidity & scaled finite-measure Jensen forms**:
   `Convex.ae_eq_const_of_average_notMem_interior` proves `δ =ᵐ[μ] const _ (⨍ x, δ x ∂μ)`
   whenever `⨍ x, δ x ∂μ ∉ interior I`; `ConvexOn.mul_map_average_le_integral_of_real` and
   `StrictConvexOn.mul_map_average_eq_integral_iff_ae_eq_const_of_real` give unnormalized
   finite-measure integral inequalities and equality criteria (with `μ = 0` handled in the
   inequality).
2. **Second-derivative quadratic lower bound & variance gap**:
   `Convex.add_deriv_mul_add_sq_le_of_le_deriv2` and `Convex.add_deriv_mul_add_sq_le_of_contDiffOn`
   establish the quadratic Taylor lower bound directly on any convex set `J` without requiring
   an open superset; `MeasureTheory.memLp_two_of_le_deriv2`,
   `Convex.integral_sq_sub_average_le_of_le_deriv2`, and
   `ProbabilityTheory.variance_smul_le_of_le_deriv2` (with `ContDiffOn ℝ 2` specialization
   `ProbabilityTheory.variance_smul_le_of_contDiffOn`) derive automatic `L²` membership and
   quantitative variance coercivity.
3. **Non-vacuity and sharpness witnesses**: strict open-interval log-entropy gap on `(0, ∞)`,
   affine non-strict sharpness, and tight quadratic variance gap.

## Main declarations

* `Convex.ae_eq_const_of_average_notMem_interior`
* `ConvexOn.mul_map_average_le_integral_of_real`,
  `StrictConvexOn.mul_map_average_eq_integral_iff_ae_eq_const_of_real`
* `Convex.add_deriv_mul_add_sq_le_of_le_deriv2`, `Convex.add_deriv_mul_add_sq_le_of_contDiffOn`
* `MeasureTheory.memLp_two_of_le_deriv2`, `Convex.integral_sq_sub_average_le_of_le_deriv2`,
  `ProbabilityTheory.variance_smul_le_of_le_deriv2`,
  `ProbabilityTheory.variance_smul_le_of_contDiffOn`
* `StrictConvexOn.mul_log_open_interval_strict_jensen_witness`,
  `Convex.affine_map_average_eq_nonconstant_witness`,
  `ProbabilityTheory.sq_variance_gap_tight_witness`

## References

* Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, David Guinovart, *Jensen-type inequalities
  on pairs of measure spaces and their applications*, arXiv:2609.14359 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Function Set
open scoped Topology ProbabilityTheory

/-! ### Section 1: Endpoint rigidity and scaled finite-measure Jensen forms -/

section EndpointAndScaledJensen

variable {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α} {I : Set ℝ} {g : ℝ → ℝ} {δ : α → ℝ}

private lemma ae_eq_const_of_le_or_ge_average [IsFiniteMeasure μ] (hδ_mem : ∀ᵐ x ∂μ, δ x ∈ I)
    (hδ : Integrable δ μ)
    (h_dich : (∀ t ∈ I, ⨍ u, δ u ∂μ ≤ t) ∨ ∀ t ∈ I, t ≤ ⨍ u, δ u ∂μ) :
    δ =ᵐ[μ] const α (⨍ u, δ u ∂μ) := by
  set m := ⨍ u, δ u ∂μ
  rcases h_dich with hle | hge
  · have hsub0 : ∫ x, (δ x - m) ∂μ = 0 := integral_sub_average μ δ
    have hnonneg : 0 ≤ᵐ[μ] fun x ↦ δ x - m :=
      hδ_mem.mono fun _ hx ↦ sub_nonneg.mpr (hle _ hx)
    rw [integral_eq_zero_iff_of_nonneg_ae hnonneg (hδ.sub (integrable_const _))] at hsub0
    exact hsub0.mono fun _ hx ↦ sub_eq_zero.mp hx
  · have hsub0 : ∫ x, (m - δ x) ∂μ = 0 := by
      have : (fun x ↦ m - δ x) = fun x ↦ -(δ x - m) := by ext x; ring
      rw [this, integral_neg, integral_sub_average μ δ, neg_zero]
    have hnonneg : 0 ≤ᵐ[μ] fun x ↦ m - δ x :=
      hδ_mem.mono fun _ hx ↦ sub_nonneg.mpr (hge _ hx)
    rw [integral_eq_zero_iff_of_nonneg_ae hnonneg ((integrable_const _).sub hδ)] at hsub0
    exact hsub0.mono fun _ hx ↦ (sub_eq_zero.mp hx).symm

private lemma exists_lt_and_gt_or_dichotomy (I : Set ℝ) (m : ℝ) :
    ((∃ a ∈ I, a < m) ∧ ∃ b ∈ I, m < b) ∨
      ((∀ t ∈ I, m ≤ t) ∨ ∀ t ∈ I, t ≤ m) := by
  by_cases ha : ∃ a ∈ I, a < m
  · by_cases hb : ∃ b ∈ I, m < b
    · exact Or.inl ⟨ha, hb⟩
    · refine Or.inr (Or.inr fun t ht ↦ ?_)
      push Not at hb
      exact hb t ht
  · refine Or.inr (Or.inl fun t ht ↦ ?_)
    push Not at ha
    exact ha t ht

/-- If `I : Set ℝ` is convex, `δ` takes values in `I` a.e. under a finite measure `μ`, and
`⨍ x, δ x ∂μ ∉ interior I`, then `δ` is a.e. equal to its average. -/
theorem Convex.ae_eq_const_of_average_notMem_interior [IsFiniteMeasure μ] (hI : Convex ℝ I)
    (hδ_mem : ∀ᵐ x ∂μ, δ x ∈ I) (hδ : Integrable δ μ)
    (hm : (⨍ x, δ x ∂μ) ∉ interior I) :
    δ =ᵐ[μ] const α (⨍ x, δ x ∂μ) := by
  set m := ⨍ x, δ x ∂μ
  rcases exists_lt_and_gt_or_dichotomy I m with ⟨⟨a, ha, ham⟩, ⟨b, hb, hmb⟩⟩ | hdich
  · have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans (hI.ordConnected.out ha hb)
    have hmem_int : m ∈ interior I :=
      mem_interior.2 ⟨Ioo a b, hIoo, isOpen_Ioo, ⟨ham, hmb⟩⟩
    exact False.elim (hm hmem_int)
  · exact ae_eq_const_of_le_or_ge_average hδ_mem hδ hdich

/-- Scaled integral form of interval Jensen's inequality on an arbitrary real convex set `I`,
without closedness, continuity, or `NeZero μ`. -/
theorem ConvexOn.mul_map_average_le_integral_of_real [IsFiniteMeasure μ] (hg : ConvexOn ℝ I g)
    (hδ_mem : ∀ᵐ x ∂μ, δ x ∈ I) (hδ : Integrable δ μ) (hgδ : Integrable (g ∘ δ) μ) :
    μ.real univ * g (⨍ x, δ x ∂μ) ≤ ∫ x, g (δ x) ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := NeZero.mk hμ
  rw [← measure_smul_average, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (PaperLib.ConvexOn.map_average_le_real hg hδ_mem hδ hgδ) ENNReal.toReal_nonneg

/-- Scaled integral equality characterization in strict interval Jensen's inequality on an
arbitrary real convex set `I`. -/
theorem StrictConvexOn.mul_map_average_eq_integral_iff_ae_eq_const_of_real [IsFiniteMeasure μ]
    [NeZero μ] (hg : StrictConvexOn ℝ I g) (hδ_mem : ∀ᵐ x ∂μ, δ x ∈ I) (hδ : Integrable δ μ)
    (hgδ : Integrable (g ∘ δ) μ) :
    (∫ x, g (δ x) ∂μ = μ.real univ * g (⨍ x, δ x ∂μ)) ↔ δ =ᵐ[μ] const α (⨍ x, δ x ∂μ) := by
  have hμ : μ.real univ ≠ 0 := measureReal_univ_ne_zero (μ := μ)
  rw [← measure_smul_average, smul_eq_mul, mul_right_inj' hμ]
  exact PaperLib.StrictConvexOn.map_average_eq_iff_real hg hδ_mem hδ hgδ

end EndpointAndScaledJensen

/-! ### Section 2: Second-derivative quadratic lower bound and variance coercivity -/

section VarianceCoercivity

private lemma integral_sub_const_average {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {δ : α → ℝ} (hδ : Integrable δ μ) :
    ∫ x, (δ x - ⨍ u, δ u ∂μ) ∂μ = 0 := by
  rw [integral_sub hδ (integrable_const _), integral_const, ← measure_smul_average, sub_self]

private lemma deriv_sub_quadratic {f : ℝ → ℝ} {J : Set ℝ} (hd : DifferentiableOn ℝ f (interior J))
    (α : ℝ) :
    EqOn (deriv (fun t ↦ f t - α / 2 * t ^ 2)) (fun t ↦ deriv f t - α * t) (interior J) := by
  intro t ht
  have hf_at : DifferentiableAt ℝ f t :=
    (hd t ht).differentiableAt (isOpen_interior.mem_nhds ht)
  have hq_at : HasDerivAt (fun x : ℝ ↦ α / 2 * x ^ 2) (α * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (α / 2) using 1
    ring
  rw [show (fun x : ℝ ↦ f x - α / 2 * x ^ 2) = f - fun x : ℝ ↦ α / 2 * x ^ 2 from rfl,
    deriv_sub hf_at hq_at.differentiableAt, hq_at.deriv]

private lemma convexOn_sub_quadratic_of_deriv2 {f : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hc : ContinuousOn f J) (hd : DifferentiableOn ℝ f (interior J))
    (hd2 : DifferentiableOn ℝ (deriv f) (interior J)) {α : ℝ}
    (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t) :
    ConvexOn ℝ J (fun t ↦ f t - α / 2 * t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ f t - α / 2 * t ^ 2
  have hcont : ContinuousOn g J :=
    hc.sub (continuousOn_const.mul (continuousOn_pow 2))
  have hdg : DifferentiableOn ℝ g (interior J) :=
    hd.sub ((differentiableOn_pow 2).const_mul _)
  have heq : EqOn (deriv g) (fun t ↦ deriv f t - α * t) (interior J) :=
    deriv_sub_quadratic hd α
  have hd2g : DifferentiableOn ℝ (deriv g) (interior J) := by
    rw [differentiableOn_congr heq]
    exact hd2.sub ((differentiableOn_id).const_mul _)
  refine convexOn_of_deriv2_nonneg hJ hcont hdg hd2g fun t ht ↦ ?_
  have hneig : deriv g =ᶠ[𝓝 t] fun x ↦ deriv f x - α * x :=
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds ht) heq
  have hd_at : DifferentiableAt ℝ (deriv f) t :=
    (hd2 t ht).differentiableAt (isOpen_interior.mem_nhds ht)
  have hd_lin : DifferentiableAt ℝ (fun x : ℝ ↦ α * x) t :=
    (differentiableAt_const α).mul differentiableAt_id
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [hneig.deriv_eq, show (fun x ↦ deriv f x - α * x) = deriv f - fun x ↦ α * x from rfl,
    deriv_sub hd_at hd_lin, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
    sub_nonneg]
  exact hderiv2 t ht

/-- **Quadratic Taylor lower bound** on a real interval `J`: if `f` is continuous on `J`, twice
differentiable on `interior J`, and `α ≤ deriv^[2] f t` on `interior J`, then for every
`x₀ ∈ interior J` and `t ∈ J`, `f x₀ + deriv f x₀ * (t - x₀) + (α / 2) * (t - x₀)^2 ≤ f t`. -/
theorem Convex.add_deriv_mul_add_sq_le_of_le_deriv2 {J : Set ℝ} {f : ℝ → ℝ} (hJ : Convex ℝ J)
    (hc : ContinuousOn f J) (hd : DifferentiableOn ℝ f (interior J))
    (hd2 : DifferentiableOn ℝ (deriv f) (interior J)) {α : ℝ}
    (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t) {x₀ t : ℝ}
    (hx₀ : x₀ ∈ interior J) (ht : t ∈ J) :
    f x₀ + deriv f x₀ * (t - x₀) + (α / 2) * (t - x₀) ^ 2 ≤ f t := by
  let g : ℝ → ℝ := fun u ↦ f u - α / 2 * u ^ 2
  have hg_conv : ConvexOn ℝ J g := convexOn_sub_quadratic_of_deriv2 hJ hc hd hd2 hderiv2
  have hg_at : DifferentiableAt ℝ g x₀ :=
    ((hd.sub ((differentiableOn_pow 2).const_mul _)) x₀ hx₀).differentiableAt
      (isOpen_interior.mem_nhds hx₀)
  have hdg_eq : deriv g x₀ = deriv f x₀ - α * x₀ := deriv_sub_quadratic hd α hx₀
  have hx₀J : x₀ ∈ J := interior_subset hx₀
  have htan : g x₀ + deriv g x₀ * (t - x₀) ≤ g t := by
    rcases lt_trichotomy t x₀ with hlt | rfl | hgt
    · have hs := hg_conv.slope_le_deriv ht hx₀J hlt hg_at
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
      linarith
    · simp
    · have hs := hg_conv.deriv_le_slope hx₀J ht hgt hg_at
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hs
      linarith
  rw [hdg_eq] at htan
  dsimp only [g] at htan
  linarith [show α / 2 * (t - x₀) ^ 2 = α / 2 * t ^ 2 - α / 2 * x₀ ^ 2 - α * x₀ * (t - x₀) by ring]

/-- Twice continuously differentiable (`ContDiffOn ℝ 2 f J`) specialization of
`Convex.add_deriv_mul_add_sq_le_of_le_deriv2`. -/
theorem Convex.add_deriv_mul_add_sq_le_of_contDiffOn {J : Set ℝ} {f : ℝ → ℝ} (hJ : Convex ℝ J)
    (hc : ContDiffOn ℝ 2 f J) {α : ℝ} (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t)
    {x₀ t : ℝ} (hx₀ : x₀ ∈ interior J) (ht : t ∈ J) :
    f x₀ + deriv f x₀ * (t - x₀) + (α / 2) * (t - x₀) ^ 2 ≤ f t := by
  have hdo : ContDiffOn ℝ 2 f (interior J) := hc.mono interior_subset
  have hd : DifferentiableOn ℝ f (interior J) := hdo.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv f) (interior J) :=
    (hdo.deriv_of_isOpen isOpen_interior (m := 1) (by norm_num)).differentiableOn (by norm_num)
  exact hJ.add_deriv_mul_add_sq_le_of_le_deriv2 hc.continuousOn hd hd2 hderiv2 hx₀ ht

/-- If `f'' ≥ α > 0` on `interior J`, `δ ∈ J` a.e., `δ ∈ L¹(μ)`, and `f ∘ δ ∈ L¹(μ)` on a finite
measure space `(α, μ)`, then `δ ∈ L²(μ)` automatically via the quadratic Taylor lower bound. -/
theorem MeasureTheory.memLp_two_of_le_deriv2 {α₀ : Type*} {m0 : MeasurableSpace α₀}
    {μ : Measure α₀} [IsFiniteMeasure μ] {J : Set ℝ} {f : ℝ → ℝ} {δ : α₀ → ℝ} (hJ : Convex ℝ J)
    (hc : ContinuousOn f J) (hd : DifferentiableOn ℝ f (interior J))
    (hd2 : DifferentiableOn ℝ (deriv f) (interior J)) {α : ℝ} (hα : 0 < α)
    (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t) (hδJ : ∀ᵐ v ∂μ, δ v ∈ J)
    (hδ : Integrable δ μ) (hfδ : Integrable (f ∘ δ) μ) :
    MemLp δ 2 μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := NeZero.mk hμ
  set m := ⨍ u, δ u ∂μ
  by_cases hm : m ∈ interior J
  · have hbound : ∀ᵐ v ∂μ,
        ‖(α / 2) * (δ v - m) ^ 2‖ ≤ ‖f (δ v) - (f m + deriv f m * (δ v - m))‖ :=
      hδJ.mono fun v hv ↦ by
        have hquad := hJ.add_deriv_mul_add_sq_le_of_le_deriv2 hc hd hd2 hderiv2 hm hv
        have hnn : 0 ≤ (α / 2) * (δ v - m) ^ 2 := by positivity
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by linarith)]
        linarith
    have hrhs : Integrable (fun v ↦ f (δ v) - (f m + deriv f m * (δ v - m))) μ :=
      hfδ.sub ((integrable_const _).add ((hδ.sub (integrable_const _)).const_mul _))
    have hsmul : Integrable (fun v ↦ (α / 2) * (δ v - m) ^ 2) μ :=
      hrhs.mono (((hδ.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2).const_mul _)
        hbound
    have hsq : Integrable (fun v ↦ (δ v - m) ^ 2) μ := by
      have hα2 : α / 2 ≠ 0 := (half_pos hα).ne'
      simpa only [inv_mul_cancel_left₀ hα2] using hsmul.const_mul (α / 2)⁻¹
    have hsub_mem : MemLp (fun v ↦ δ v - m) 2 μ :=
      (memLp_two_iff_integrable_sq (hδ.aestronglyMeasurable.sub aestronglyMeasurable_const)).2 hsq
    exact (hsub_mem.add (memLp_const m)).ae_eq (Eventually.of_forall fun v ↦ sub_add_cancel (δ v) m)
  · have hae := hJ.ae_eq_const_of_average_notMem_interior hδJ hδ hm
    exact (memLp_const m).ae_eq hae.symm

/-- **Quantitative Jensen–variance coercivity** in unnormalized integral form on `(α₀, μ)`:
assuming `f'' ≥ α > 0` on `interior J`, `δ v ∈ J` a.e., `δ ∈ L¹(μ)`, and `f ∘ δ ∈ L¹(μ)`, we have
`(α / 2) * ∫ v, (δ v - ⨍ u, δ u ∂μ)^2 ∂μ ≤ ∫ v, f (δ v) ∂μ - μ.real univ * f (⨍ u, δ u ∂μ)`. -/
theorem Convex.integral_sq_sub_average_le_of_le_deriv2 {α₀ : Type*} {m0 : MeasurableSpace α₀}
    {μ : Measure α₀} [IsFiniteMeasure μ] {J : Set ℝ} {f : ℝ → ℝ} {δ : α₀ → ℝ} (hJ : Convex ℝ J)
    (hc : ContinuousOn f J) (hd : DifferentiableOn ℝ f (interior J))
    (hd2 : DifferentiableOn ℝ (deriv f) (interior J)) {α : ℝ} (hα : 0 < α)
    (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t) (hδJ : ∀ᵐ v ∂μ, δ v ∈ J)
    (hδ : Integrable δ μ) (hfδ : Integrable (f ∘ δ) μ) :
    (α / 2) * ∫ v, (δ v - ⨍ u, δ u ∂μ) ^ 2 ∂μ ≤
      (∫ v, f (δ v) ∂μ) - μ.real univ * f (⨍ u, δ u ∂μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := NeZero.mk hμ
  set m := ⨍ u, δ u ∂μ
  by_cases hm : m ∈ interior J
  · have hmem2 : MemLp δ 2 μ :=
      MeasureTheory.memLp_two_of_le_deriv2 hJ hc hd hd2 hα hderiv2 hδJ hδ hfδ
    have hsq_int : Integrable (fun v ↦ (δ v - m) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hmem2.aestronglyMeasurable.sub aestronglyMeasurable_const)).1
        (hmem2.sub (memLp_const m))
    have h_mul_int : Integrable (fun v ↦ deriv f m * (δ v - m)) μ :=
      (hδ.sub (integrable_const m)).const_mul _
    have h_lin_int : Integrable (fun v ↦ f m + deriv f m * (δ v - m)) μ :=
      (integrable_const _).add h_mul_int
    have hlhs_int : Integrable (fun v ↦ f m + deriv f m * (δ v - m) + (α / 2) * (δ v - m) ^ 2) μ :=
      h_lin_int.add (hsq_int.const_mul _)
    have h_ae : ∀ᵐ v ∂μ, f m + deriv f m * (δ v - m) + (α / 2) * (δ v - m) ^ 2 ≤ f (δ v) :=
      hδJ.mono fun v hv ↦ hJ.add_deriv_mul_add_sq_le_of_le_deriv2 hc hd hd2 hderiv2 hm hv
    have h_int := integral_mono_ae hlhs_int hfδ h_ae
    have h_sub_int : ∫ v, (δ v - m) ∂μ = 0 := integral_sub_const_average hδ
    have h_lhs :
        ∫ v, (f m + deriv f m * (δ v - m) + (α / 2) * (δ v - m) ^ 2) ∂μ =
          μ.real univ * f m + (α / 2) * ∫ v, (δ v - m) ^ 2 ∂μ := by
      rw [integral_add h_lin_int (hsq_int.const_mul _),
        integral_add (integrable_const _) h_mul_int,
        integral_const, smul_eq_mul, integral_const_mul, h_sub_int, mul_zero,
        add_zero, integral_const_mul]
    rw [h_lhs] at h_int
    dsimp only [Function.comp_apply] at h_int
    linarith
  · have hae := hJ.ae_eq_const_of_average_notMem_interior hδJ hδ hm
    have hsq0 : (fun v ↦ (δ v - m) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hae.mono fun _ hx ↦ by dsimp only [const] at hx ⊢; rw [hx, sub_self, zero_pow two_ne_zero]
    have hlhs0 : ∫ v, (δ v - m) ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae hsq0, integral_zero]
    have hfd0 : (fun v ↦ f (δ v)) =ᵐ[μ] fun _ ↦ f m :=
      hae.mono fun _ hx ↦ by dsimp only [const] at hx ⊢; rw [hx]
    have hrhs0 : ∫ v, f (δ v) ∂μ = μ.real univ * f m := by
      rw [integral_congr_ae hfd0, integral_const, smul_eq_mul]
    rw [hlhs0, hrhs0, mul_zero, sub_self]

/-- **Quantitative variance Jensen gap** with respect to the normalized probability measure
`(μ univ)⁻¹ • μ`: assuming `f'' ≥ α > 0` on `interior J`,
`(α / 2) * Var[δ; (μ univ)⁻¹ • μ] ≤ (μ.real univ)⁻¹ * ∫ v, f (δ v) ∂μ - f (⨍ u, δ u ∂μ)`. -/
theorem ProbabilityTheory.variance_smul_le_of_le_deriv2 {α₀ : Type*} {m0 : MeasurableSpace α₀}
    {μ : Measure α₀} [IsFiniteMeasure μ] [NeZero μ] {J : Set ℝ} {f : ℝ → ℝ} {δ : α₀ → ℝ}
    (hJ : Convex ℝ J) (hc : ContinuousOn f J) (hd : DifferentiableOn ℝ f (interior J))
    (hd2 : DifferentiableOn ℝ (deriv f) (interior J)) {α : ℝ} (hα : 0 < α)
    (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t) (hδJ : ∀ᵐ v ∂μ, δ v ∈ J)
    (hδ : Integrable δ μ) (hfδ : Integrable (f ∘ δ) μ) :
    (α / 2) * Var[δ; (μ univ)⁻¹ • μ] ≤
      (μ.real univ)⁻¹ * ∫ v, f (δ v) ∂μ - f (⨍ u, δ u ∂μ) := by
  have hgap := Convex.integral_sq_sub_average_le_of_le_deriv2 hJ hc hd hd2 hα hderiv2 hδJ hδ hfδ
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  have hvar : Var[δ; (μ univ)⁻¹ • μ] =
      (μ.real univ)⁻¹ * ∫ v, (δ v - ⨍ u, δ u ∂μ) ^ 2 ∂μ := by
    have hsm : ((μ univ)⁻¹).toReal = (μ.real univ)⁻¹ := by
      rw [measureReal_def, ENNReal.toReal_inv]
    rw [ProbabilityTheory.variance_eq_integral (hδ.aemeasurable.smul_measure _),
      integral_smul_measure, hsm, smul_eq_mul]
    congr 2 with v
  rw [hvar, ← mul_assoc, mul_comm (α / 2) (μ.real univ)⁻¹, mul_assoc]
  calc (μ.real univ)⁻¹ * ((α / 2) * ∫ v, (δ v - ⨍ u, δ u ∂μ) ^ 2 ∂μ)
      ≤ (μ.real univ)⁻¹ * ((∫ v, f (δ v) ∂μ) - μ.real univ * f (⨍ u, δ u ∂μ)) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = (μ.real univ)⁻¹ * ∫ v, f (δ v) ∂μ - f (⨍ u, δ u ∂μ) := by
        rw [mul_sub, inv_mul_cancel_left₀ hμ_pos.ne']

/-- Twice continuously differentiable (`ContDiffOn ℝ 2 f J`) specialization of
`ProbabilityTheory.variance_smul_le_of_le_deriv2`. -/
theorem ProbabilityTheory.variance_smul_le_of_contDiffOn {α₀ : Type*} {m0 : MeasurableSpace α₀}
    {μ : Measure α₀} [IsFiniteMeasure μ] [NeZero μ] {J : Set ℝ} {f : ℝ → ℝ} {δ : α₀ → ℝ}
    (hJ : Convex ℝ J) (hc : ContDiffOn ℝ 2 f J) {α : ℝ} (hα : 0 < α)
    (hderiv2 : ∀ t ∈ interior J, α ≤ deriv^[2] f t) (hδJ : ∀ᵐ v ∂μ, δ v ∈ J)
    (hδ : Integrable δ μ) (hfδ : Integrable (f ∘ δ) μ) :
    (α / 2) * Var[δ; (μ univ)⁻¹ • μ] ≤
      (μ.real univ)⁻¹ * ∫ v, f (δ v) ∂μ - f (⨍ u, δ u ∂μ) := by
  have hdo : ContDiffOn ℝ 2 f (interior J) := hc.mono interior_subset
  have hd : DifferentiableOn ℝ f (interior J) := hdo.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv f) (interior J) :=
    (hdo.deriv_of_isOpen isOpen_interior (m := 1) (by norm_num)).differentiableOn (by norm_num)
  exact ProbabilityTheory.variance_smul_le_of_le_deriv2
    hJ hc.continuousOn hd hd2 hα hderiv2 hδJ hδ hfδ

end VarianceCoercivity

/-! ### Section 3: Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private noncomputable def twoPointMeasure : Measure Bool :=
  Measure.dirac false + Measure.dirac true

private lemma twoPointMeasure_univ : twoPointMeasure univ = 2 := by
  simp [twoPointMeasure, one_add_one_eq_two]

private instance : IsFiniteMeasure twoPointMeasure :=
  ⟨by rw [twoPointMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

private instance : NeZero twoPointMeasure :=
  ⟨by intro h; have h2 := twoPointMeasure_univ; simp [h] at h2⟩

private lemma twoPointMeasure_integral (φ : Bool → ℝ) :
    ∫ b, φ b ∂twoPointMeasure = φ false + φ true := by
  simp [twoPointMeasure, integral_add_measure]

private lemma twoPointMeasure_average (φ : Bool → ℝ) :
    ⨍ b, φ b ∂twoPointMeasure = (φ false + φ true) / 2 := by
  rw [average_eq, twoPointMeasure_integral, measureReal_def, twoPointMeasure_univ]
  norm_num [div_eq_inv_mul]

/-- Non-vacuity and open-interval strictness witness: on `I = Ioi (0 : ℝ)` with
`g t = t * Real.log t`, `StrictConvexOn.ae_eq_const_or_map_average_lt_real` yields the strict
inequality `(3 / 2) * Real.log (3 / 2) < (1 * Real.log 1 + 2 * Real.log 2) / 2` without needing
`IsClosed I`. -/
theorem StrictConvexOn.mul_log_open_interval_strict_jensen_witness :
    (3 / 2 : ℝ) * Real.log (3 / 2) < (1 * Real.log 1 + 2 * Real.log 2) / 2 := by
  let δ : Bool → ℝ := fun b ↦ if b then 2 else 1
  have hI : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hδ_mem : ∀ᵐ b ∂twoPointMeasure, δ b ∈ Ioi (0 : ℝ) :=
    Eventually.of_forall fun b ↦ by cases b <;> norm_num [δ]
  have hδ_int : Integrable δ twoPointMeasure := Integrable.of_finite
  have hgδ_int : Integrable (fun b ↦ δ b * Real.log (δ b)) twoPointMeasure := Integrable.of_finite
  have h_or :=
    PaperLib.StrictConvexOn.ae_eq_const_or_map_average_lt_real hI hδ_mem hδ_int hgδ_int
  have havg : ⨍ b, δ b ∂twoPointMeasure = 3 / 2 := by
    rw [twoPointMeasure_average]; norm_num [δ]
  have hgavg : ⨍ b, (δ b * Real.log (δ b)) ∂twoPointMeasure =
      (1 * Real.log 1 + 2 * Real.log 2) / 2 := by
    rw [twoPointMeasure_average]
    rfl
  rcases h_or with hae | hlt
  · have hfalse : δ false = 3 / 2 := by
      by_contra hne
      have hsub : ({false} : Set Bool) ⊆ {b | δ b ≠ ⨍ u, δ u ∂twoPointMeasure} := by
        intro x hx
        rw [mem_singleton_iff] at hx
        subst hx
        simpa only [Set.mem_ofPred_eq, havg] using hne
      have h0 : twoPointMeasure {false} ≠ 0 := by
        simp [twoPointMeasure]
      exact h0 (measure_mono_null hsub (ae_iff.1 hae))
    norm_num [δ] at hfalse
  · simpa [havg, hgavg] using hlt

/-- Hypothesis-sharpness witness for strict convexity: for the affine (non-strictly convex)
function `t ↦ 2 * t + 1` on `ℝ`, average equality holds for the non-constant map
`b ↦ if b then 2 else 1` under the symmetric two-point measure on `Bool`. -/
theorem Convex.affine_map_average_eq_nonconstant_witness :
    let μ : Measure Bool := Measure.dirac false + Measure.dirac true
    let δ : Bool → ℝ := fun b ↦ if b then 2 else 1
    let g : ℝ → ℝ := fun t ↦ 2 * t + 1
    (⨍ b, g (δ b) ∂μ = g (⨍ b, δ b ∂μ)) ∧
      ¬ (δ =ᵐ[μ] const Bool (⨍ b, δ b ∂μ)) := by
  intro μ δ g
  have hμ : μ = twoPointMeasure := rfl
  rw [hμ]
  have havg : ⨍ b, δ b ∂twoPointMeasure = 3 / 2 := by
    rw [twoPointMeasure_average]; norm_num [δ]
  refine ⟨?_, ?_⟩
  · rw [twoPointMeasure_average, havg]; norm_num [g, δ]
  · intro hae
    have hsub : ({false} : Set Bool) ⊆ {b | δ b ≠ ⨍ u, δ u ∂twoPointMeasure} := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst hx
      rw [Set.mem_ofPred_eq, havg]
      norm_num [δ]
    have h0 : twoPointMeasure {false} ≠ 0 := by
      simp [twoPointMeasure]
    exact h0 (measure_mono_null hsub (ae_iff.1 hae))

/-- Endpoint-rigidity and variance-gap witness: for `f t = t ^ 2` with `α = 2` on `Ici 0`,
`ProbabilityTheory.variance_smul_le_of_contDiffOn` specializes to `Var[δ; μ₀] ≤ ⨍ δ^2 - (⨍ δ)^2`
with exact equality on the symmetric two-point measure on `Bool`. -/
theorem ProbabilityTheory.sq_variance_gap_tight_witness :
    let μ : Measure Bool := Measure.dirac false + Measure.dirac true
    let δ : Bool → ℝ := fun b ↦ if b then 2 else 1
    (2 / 2 : ℝ) * Var[δ; (μ univ)⁻¹ • μ] =
      (μ.real univ)⁻¹ * ∫ b, δ b ^ 2 ∂μ - (⨍ b, δ b ∂μ) ^ 2 := by
  intro μ δ
  have hμ : μ = twoPointMeasure := rfl
  rw [hμ]
  let μ₀ := (twoPointMeasure univ)⁻¹ • twoPointMeasure
  have hvar : Var[δ; μ₀] =
      (twoPointMeasure.real univ)⁻¹ *
        ∫ b, (δ b - ⨍ u, δ u ∂twoPointMeasure) ^ 2 ∂twoPointMeasure := by
    have hsm : ((twoPointMeasure univ)⁻¹).toReal = (twoPointMeasure.real univ)⁻¹ := by
      rw [measureReal_def, ENNReal.toReal_inv]
    rw [ProbabilityTheory.variance_eq_integral
        ((Integrable.of_finite (μ := twoPointMeasure)).aemeasurable.smul_measure _),
      integral_smul_measure, hsm, smul_eq_mul]
    congr 2 with b
  rw [hvar, twoPointMeasure_integral, twoPointMeasure_integral, twoPointMeasure_average,
    measureReal_def, twoPointMeasure_univ]
  norm_num [δ]

end Witnesses
