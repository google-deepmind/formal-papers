/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Contour.Cauchy.Circle

/-!
# Logarithmic Potentials on `[-1, 1]` and Banach-Valued Hermite Interpolation

Logarithmic potentials of Borel probability measures on `[-1, 1]`, weak-`*` uniform convergence off
`[-1, 1]`, the Principle of Descent, monic nodal polynomial $r$-th root asymptotics, and
Banach-valued Hermite contour error formulas and weak-`*` exponential convergence rates on
Bernstein ellipses.

## Main declarations

* `Complex.bernsteinEllipseBoundary`, `MeasureTheory.logPotential`, `Complex.nodalPoly`,
  `Complex.banachLagrangeInterpolant`
* `MeasureTheory.tendstoUniformlyOn_logPotential`,
  `MeasureTheory.logPotential_le_liminf_of_tendsto`
* `Complex.tendstoUniformlyOn_norm_nodalPoly_rpow_inv`,
  `Complex.limsup_norm_nodalPoly_rpow_inv_le`
* `Complex.two_pi_I_inv_smul_circleIntegral_joukowsky_eq`,
  `Complex.sub_banachLagrangeInterpolant_eq_circleIntegral`,
  `Complex.mem_bernsteinEllipse_of_sup_logPotential_lt`,
  `Complex.limsup_norm_sub_banachLagrangeInterpolant_le`
-/

public section

open Filter MeasureTheory Metric Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal Real BoundedContinuousFunction

/-! ### Part 1: Boundary of Bernstein ellipses -/

namespace Complex

/-- The boundary ellipse $\partial \mathcal{E}_\rho = J(\{w \in \mathbb{C} : \|w\| = \rho\})$. -/
noncomputable def bernsteinEllipseBoundary (ρ : ℝ) : Set ℂ := joukowsky '' sphere (0 : ℂ) ρ

/-- Definitional unfolding of `Complex.bernsteinEllipseBoundary`. -/
theorem bernsteinEllipseBoundary_def (ρ : ℝ) :
    bernsteinEllipseBoundary ρ = joukowsky '' sphere (0 : ℂ) ρ := by rfl

/-- Any point `w` with `‖w‖ = ρ` maps into `Complex.bernsteinEllipseBoundary ρ`. -/
theorem joukowsky_mem_bernsteinEllipseBoundary {ρ : ℝ} {w : ℂ} (hw : ‖w‖ = ρ) :
    joukowsky w ∈ bernsteinEllipseBoundary ρ := ⟨w, mem_sphere_zero_iff_norm.mpr hw, rfl⟩

/-- Membership in `Complex.bernsteinEllipseBoundary ρ` as existence of a Joukowsky preimage of
norm `ρ`. -/
theorem mem_bernsteinEllipseBoundary_iff_exists_joukowsky {ρ : ℝ} {z : ℂ} :
    z ∈ bernsteinEllipseBoundary ρ ↔ ∃ w : ℂ, ‖w‖ = ρ ∧ joukowsky w = z := by
  simp [bernsteinEllipseBoundary_def]

/-- At $\rho = 1$, `bernsteinEllipseBoundary 1` equals $[-1, 1] \subset \mathbb{C}$. -/
@[simp, grind =]
theorem bernsteinEllipseBoundary_one :
    bernsteinEllipseBoundary 1 = ofReal '' Icc (-1 : ℝ) 1 := image_joukowsky_sphere_one

/-- Parametric point $J(\rho e^{i\theta}) = a_\rho \cos\theta + i b_\rho \sin\theta$. -/
theorem joukowsky_circleMap_eq (ρ θ : ℝ) : joukowsky (circleMap 0 ρ θ) =
    ((bernsteinSemiMajor ρ * Real.cos θ : ℝ) : ℂ) +
      ((bernsteinSemiMinor ρ * Real.sin θ : ℝ) : ℂ) * I := by
  have hcm : circleMap 0 ρ θ = (ρ : ℂ) * exp ((θ : ℂ) * I) := by simp [circleMap]
  have hinv : (circleMap 0 ρ θ)⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) := by
    rw [hcm, mul_inv, ← exp_neg, ofReal_inv]; congr 2; push_cast; ring
  rw [joukowsky_def, hinv, hcm, bernsteinSemiMajor_def, bernsteinSemiMinor_def]; apply Complex.ext
  · simp only [div_ofNat_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re, Real.cos_neg, I_re, I_im, mul_zero, add_zero]; ring
  · simp only [div_ofNat_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      exp_ofReal_mul_I_im, Real.sin_neg, I_re, I_im, mul_one, mul_zero]; ring

/-- For $\rho > 0$, `Complex.bernsteinEllipseBoundary ρ` is compact. -/
theorem isCompact_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompact (bernsteinEllipseBoundary ρ) := (isCompact_sphere (0 : ℂ) ρ).image_of_continuousOn
  (differentiableOn_joukowsky (by simp [hρ.ne])).continuousOn

/-- For $\rho > 0$, `Complex.bernsteinEllipseBoundary ρ` is nonempty. -/
theorem nonempty_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 0 < ρ) :
    (bernsteinEllipseBoundary ρ).Nonempty :=
  ⟨joukowsky (ρ : ℂ), joukowsky_mem_bernsteinEllipseBoundary (by simp [abs_of_pos hρ])⟩

/-- Cartesian equation of `Complex.bernsteinEllipseBoundary ρ` for $\rho > 1$. -/
theorem mem_bernsteinEllipseBoundary_iff {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} :
    z ∈ bernsteinEllipseBoundary ρ ↔
      (z.re / bernsteinSemiMajor ρ) ^ 2 + (z.im / bernsteinSemiMinor ρ) ^ 2 = 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have ha : 0 < bernsteinSemiMajor ρ := bernsteinSemiMajor_pos hρ0
  have hb : 0 < bernsteinSemiMinor ρ := bernsteinSemiMinor_pos hρ
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, circleMap 0 ρ θ = w :=
      ⟨w.arg, by simp [circleMap, ← hw, norm_mul_exp_arg_mul_I]⟩
    rw [joukowsky_circleMap_eq ρ θ,
      show (((bernsteinSemiMajor ρ * Real.cos θ : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.sin θ : ℝ) : ℂ) * I).re = bernsteinSemiMajor ρ * Real.cos θ by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring,
      show (((bernsteinSemiMajor ρ * Real.cos θ : ℝ) : ℂ) +
        ((bernsteinSemiMinor ρ * Real.sin θ : ℝ) : ℂ) * I).im = bernsteinSemiMinor ρ * Real.sin θ by
        simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring,
      mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
    exact Real.cos_sq_add_sin_sq θ
  · intro heq
    let u : ℝ := z.re / bernsteinSemiMajor ρ
    let v : ℝ := z.im / bernsteinSemiMinor ρ
    let w : ℂ := ⟨ρ * u, ρ * v⟩
    have hnsq : normSq w = ρ ^ 2 := by rw [normSq_apply]; linear_combination ρ ^ 2 * heq
    refine ⟨w, mem_sphere_zero_iff_norm.mpr (by rw [norm_def, hnsq, Real.sqrt_sq hρ0.le]), ?_⟩
    have hir : w⁻¹.re = ρ⁻¹ * u := by
      rw [inv_re, hnsq]; change ρ * u / ρ ^ 2 = ρ⁻¹ * u; field_simp [hρ0.ne']
    have hii : w⁻¹.im = -(ρ⁻¹ * v) := by
      rw [inv_im, hnsq]; change -(ρ * v) / ρ ^ 2 = -(ρ⁻¹ * v); field_simp [hρ0.ne']
    rw [joukowsky_def]; apply Complex.ext
    · simp only [div_ofNat_re, add_re, hir]; change (ρ * u + ρ⁻¹ * u) / 2 = z.re
      rw [show (ρ * u + ρ⁻¹ * u) / 2 = bernsteinSemiMajor ρ * u by
        rw [bernsteinSemiMajor_def]; ring, mul_div_cancel₀ _ ha.ne']
    · simp only [div_ofNat_im, add_im, hii]; change (ρ * v + -(ρ⁻¹ * v)) / 2 = z.im
      rw [show (ρ * v + -(ρ⁻¹ * v)) / 2 = bernsteinSemiMinor ρ * v by
        rw [bernsteinSemiMinor_def]; ring, mul_div_cancel₀ _ hb.ne']

/-- For $\rho > 1$, `Complex.bernsteinEllipseBoundary ρ` is disjoint from `[-1, 1] ⊂ ℂ`. -/
theorem disjoint_bernsteinEllipseBoundary_ofReal_Icc {ρ : ℝ} (hρ : 1 < ρ) :
    Disjoint (bernsteinEllipseBoundary ρ) (ofReal '' Icc (-1 : ℝ) 1) := by
  rw [Set.disjoint_left]; rintro z hz ⟨x, hx, rfl⟩; rw [mem_bernsteinEllipseBoundary_iff hρ] at hz
  simp only [ofReal_re, ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hz
  have ha1 : 1 < bernsteinSemiMajor ρ := one_lt_bernsteinSemiMajor hρ
  have hlt : |x / bernsteinSemiMajor ρ| < 1 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans ha1), div_lt_one (zero_lt_one.trans ha1)]
    exact (abs_le.mpr hx).trans_lt ha1
  nlinarith [sq_abs (x / bernsteinSemiMajor ρ), abs_nonneg (x / bernsteinSemiMajor ρ)]

/-- For $1 < \rho' < \rho$, `bernsteinEllipseBoundary ρ' ⊆ bernsteinEllipse ρ`. -/
theorem bernsteinEllipseBoundary_subset_bernsteinEllipse {ρ' ρ : ℝ} (hρ' : 1 < ρ') (hlt : ρ' < ρ) :
    bernsteinEllipseBoundary ρ' ⊆ bernsteinEllipse ρ := by
  rintro z ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
  exact joukowsky_mem_bernsteinEllipse
    ((inv_lt_one_of_one_lt₀ (hρ'.trans hlt)).trans (hw.symm ▸ hρ')) (hw.symm ▸ hlt)

/-- For $\rho > 1$, `frontier (bernsteinEllipse ρ) = bernsteinEllipseBoundary ρ`. -/
theorem frontier_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    frontier (bernsteinEllipse ρ) = bernsteinEllipseBoundary ρ := by
  let q : ℂ → ℝ := fun z ↦ (z.re / bernsteinSemiMajor ρ) ^ 2 + (z.im / bernsteinSemiMinor ρ) ^ 2
  have hU : bernsteinEllipse ρ = {z | q z < 1} := Set.ext fun _ ↦ mem_bernsteinEllipse_iff hρ
  have hB : bernsteinEllipseBoundary ρ = {z | q z = 1} :=
    Set.ext fun _ ↦ mem_bernsteinEllipseBoundary_iff hρ
  have hcl : closure (bernsteinEllipse ρ) = {z | q z ≤ 1} := by
    refine subset_antisymm
      (closure_minimal (by rw [hU]; intro _ hz; exact le_of_lt (Set.mem_ofPred_eq.mp hz))
        (isClosed_le (by fun_prop) continuous_const)) fun z hz ↦ ?_
    rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hz) with hlt | heq
    · exact subset_closure (hU ▸ hlt)
    · rw [Metric.mem_closure_iff]; intro ε hε
      by_cases hz0 : z = 0
      · exact ⟨0, hU ▸ (by simp [q]), by simp [hz0, hε]⟩
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let t : ℝ := max (1 / 2) (1 - ε / (2 * ‖z‖))
        have ht_lt : t < 1 := max_lt (by norm_num) (by linarith [div_pos hε (mul_pos two_pos hzn)])
        have ht_nn : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
        refine ⟨(t : ℂ) * z, hU ▸ (show q ((t : ℂ) * z) < 1 by
          rw [show q ((t : ℂ) * z) = t ^ 2 * q z by simp [q]; ring, heq, mul_one]; nlinarith), ?_⟩
        rw [dist_eq_norm, show z - (t : ℂ) * z = ((1 - t : ℝ) : ℂ) * z by push_cast; ring,
          norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_lt)]
        calc (1 - t) * ‖z‖ ≤ (ε / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right
              (by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * ‖z‖))]) hzn.le
          _ < ε := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hzn.ne']; linarith
  rw [frontier, (isOpen_bernsteinEllipse hρ).interior_eq, hcl, hU, hB]
  ext z; exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2), fun h ↦ ⟨h.le, not_lt.mpr h.ge⟩⟩

private lemma exists_one_le_norm_lt_joukowsky_eq {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ bernsteinEllipse ρ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ < ρ ∧ joukowsky w = z := by
  by_cases hIcc : z ∈ ofReal '' Icc (-1 : ℝ) 1
  · rw [← image_joukowsky_sphere_one] at hIcc; obtain ⟨w, hw, rfl⟩ := hIcc
    have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw; exact ⟨w, hn.ge, hn.symm ▸ hρ, rfl⟩
  · obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := (bijOn_joukowsky_annulus hρ).2.2 ⟨hz, hIcc⟩
    exact ⟨w, h1.le, h2, rfl⟩

/-- Every complex number $z \in \mathbb{C}$ lies in `joukowsky '' {w : 1 ≤ ‖w‖}`. -/
theorem exists_one_le_norm_joukowsky_eq (z : ℂ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ joukowsky w = z := by
  let ρ : ℝ := 4 * (‖z‖ + 2)
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have ha : 2 * ‖z‖ + 1 < bernsteinSemiMajor ρ := by
    rw [bernsteinSemiMajor_def]
    have hpos : 0 < ρ⁻¹ := inv_pos.mpr (zero_lt_one.trans hρ)
    dsimp only [ρ]; linarith
  have hb : 2 * ‖z‖ + 1 < bernsteinSemiMinor ρ := by
    rw [bernsteinSemiMinor_def]
    have hlt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    dsimp only [ρ]; linarith
  have hbd {u c : ℝ} (hu : |u| ≤ ‖z‖) (hc : 2 * ‖z‖ + 1 < c) : (u / c) ^ 2 < 1 / 2 := by
    have hp : 0 < c := by linarith [norm_nonneg z]
    have h1 : |u / c| < 1 / 2 := by rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]; linarith
    nlinarith [sq_abs (u / c), abs_nonneg (u / c)]
  have h1 := hbd (abs_re_le_norm z) ha
  have h2 := hbd (abs_im_le_norm z) hb
  obtain ⟨w, hw1, _, hwz⟩ := exists_one_le_norm_lt_joukowsky_eq hρ
    ((mem_bernsteinEllipse_iff hρ).mpr ((add_lt_add h1 h2).trans_eq (by norm_num)))
  exact ⟨w, hw1, hwz⟩

end Complex

/-! ### Part 2: Logarithmic potential, weak-* convergence, and Principle of Descent -/

namespace MeasureTheory

/-- The logarithmic potential $U^\mu(z) = \int_{\mathbb{R}} -\log \|z - t\|\,d\mu(t)$. -/
noncomputable def logPotential (μ : Measure ℝ) (z : ℂ) : ℝ := ∫ t, -Real.log ‖z - (t : ℂ)‖ ∂μ

/-- Definitional unfolding of `MeasureTheory.logPotential`. -/
theorem logPotential_def (μ : Measure ℝ) (z : ℂ) :
    logPotential μ z = ∫ t, -Real.log ‖z - (t : ℂ)‖ ∂μ := by rfl

/-- The logarithmic potential of the zero measure vanishes identically. -/
@[simp, grind =]
theorem logPotential_zero (z : ℂ) : logPotential 0 z = 0 := by simp [logPotential_def]

/-- The logarithmic potential of a Dirac mass $\delta_a$ is $-\log\|z - a\|$. -/
@[simp, grind =]
theorem logPotential_dirac (a : ℝ) (z : ℂ) :
    logPotential (Measure.dirac a) z = -Real.log ‖z - (a : ℂ)‖ := by simp [logPotential_def]

/-- Conjugation symmetry: $U^\mu(\bar{z}) = U^\mu(z)$. -/
@[simp, grind =]
theorem logPotential_conj (μ : Measure ℝ) (z : ℂ) :
    logPotential μ (starRingEnd ℂ z) = logPotential μ z := by
  rw [logPotential_def, logPotential_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only; congr 2
  calc ‖starRingEnd ℂ z - (t : ℂ)‖
      = ‖starRingEnd ℂ (z - (t : ℂ))‖ := by rw [map_sub, Complex.conj_ofReal]
    _ = ‖z - (t : ℂ)‖ := Complex.norm_conj _

private lemma norm_sub_ofReal_pos_of_notMem_Icc {z : ℂ} {t : ℝ}
    (hz : z ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < ‖z - (t : ℂ)‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz ⟨t, ht, h.symm⟩)

private lemma continuousOn_neg_log_norm_sub {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    ContinuousOn (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) (Icc (-1 : ℝ) 1) := fun t ht ↦
  (((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun s : ℝ ↦ ‖z - (s : ℂ)‖) t).log
    (norm_sub_ofReal_pos_of_notMem_Icc hz ht).ne').neg).continuousWithinAt

private lemma exists_pos_le_norm_sub_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hdisj : Disjoint K (Complex.ofReal '' Icc (-1 : ℝ) 1)) :
    ∃ δ > 0, ∀ z ∈ K, ∀ t ∈ Icc (-1 : ℝ) 1, δ ≤ ‖z - (t : ℂ)‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  obtain ⟨⟨z₀, t₀⟩, ⟨hz₀, ht₀⟩, hmin⟩ := (hK.prod isCompact_Icc).exists_isMinOn
    (hKne.prod ⟨0, (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)⟩)
    (by fun_prop : Continuous fun p : ℂ × ℝ ↦ ‖p.1 - (p.2 : ℂ)‖).continuousOn
  exact ⟨‖z₀ - (t₀ : ℂ)‖, norm_sub_ofReal_pos_of_notMem_Icc (Set.disjoint_left.mp hdisj hz₀) ht₀,
    fun z hz t ht ↦ isMinOn_iff.mp hmin (z, t) ⟨hz, ht⟩⟩

private lemma ae_mem_Icc_of_compl_eq_zero {μ : Measure ℝ} (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.mpr hμ

/-- For finite $\mu$ supported on $[-1, 1]$, $-\log\|z - \cdot\|$ is integrable off $[-1, 1]$. -/
theorem integrable_neg_log_norm_sub_of_notMem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_neg_log_norm_sub hz)
  refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
    -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hμ] with t ht using hC t ht

/-- For finite $\mu$ supported on $[-1, 1]$, `logPotential μ` is continuous off $[-1, 1]$. -/
theorem continuousOn_logPotential_compl_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ContinuousOn (logPotential μ) (Complex.ofReal '' Icc (-1 : ℝ) 1)ᶜ := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl z₀ hz₀
  have hcb := (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub_on_compact (isCompact_closedBall z₀ (r / 2))
    (Set.subset_compl_iff_disjoint_right.mp hcb)
  let M : ℝ := max |Real.log δ| |Real.log (‖z₀‖ + r / 2 + 1)|
  refine (continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun z ↦ (by fun_prop : Measurable fun t : ℝ ↦
      -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable) ?_ (integrable_const M) ?_).continuousWithinAt
  · filter_upwards [closedBall_mem_nhds z₀ (half_pos hr)] with z hz
    filter_upwards [ae_mem_Icc_of_compl_eq_zero hμ] with t ht
    have hlow : δ ≤ ‖z - (t : ℂ)‖ := hδle z hz t ht
    have hz' : ‖z - z₀‖ ≤ r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have ht' : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
    have hhigh : ‖z - (t : ℂ)‖ ≤ ‖z₀‖ + r / 2 + 1 := by
      calc ‖z - (t : ℂ)‖ = ‖(z - z₀) + z₀ - (t : ℂ)‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖(t : ℂ)‖ :=
            (norm_sub_le _ _).trans (by linarith [norm_add_le (z - z₀) z₀])
        _ ≤ ‖z₀‖ + r / 2 + 1 := by linarith
    rw [Real.norm_eq_abs, abs_neg, abs_le]
    exact ⟨by linarith [Real.log_le_log hδ hlow, neg_abs_le (Real.log δ),
        le_max_left |Real.log δ| |Real.log (‖z₀‖ + r / 2 + 1)|],
      by linarith [Real.log_le_log (hδ.trans_le hlow) hhigh,
        le_abs_self (Real.log (‖z₀‖ + r / 2 + 1)),
        le_max_right |Real.log δ| |Real.log (‖z₀‖ + r / 2 + 1)|]⟩
  · filter_upwards [ae_mem_Icc_of_compl_eq_zero hμ] with t ht
    exact ((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun z : ℂ ↦ ‖z - (t : ℂ)‖) z₀).log
      (norm_sub_ofReal_pos_of_notMem_Icc hz₀ ht).ne').neg

private lemma abs_log_sub_log_le {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have hle {u v : ℝ} (hu : δ ≤ u) (huv : u ≤ v) : Real.log v - Real.log u ≤ (v - u) / δ := by
    have hup : 0 < u := hδ.trans_le hu
    have hvp : 0 < v := hup.trans_le huv
    calc Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hvp.ne' hup.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hvp hup)
      _ = (v - u) / u := by field_simp [hup.ne']
      _ ≤ (v - u) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hδ hu
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hδ.trans_le hx) hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hle hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hδ.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle hy hyx

private noncomputable def clampedLog (p : ℂ) (M : ℕ) (t : ℝ) : ℝ :=
  -Real.log (max (Real.exp (-(M : ℝ))) ‖p - ((Set.projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) : ℂ)‖)

private noncomputable def truncLogKernel (p : ℂ) (M : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨clampedLog p M, Continuous.neg (Continuous.log (by fun_prop) fun _ ↦
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')⟩
    (2 * ((M : ℝ) + |Real.log (‖p‖ + 2)|)) fun x y ↦ by
      have hbd (t : ℝ) : |clampedLog p M t| ≤ (M : ℝ) + |Real.log (‖p‖ + 2)| := by
        set u : ℝ := (Set.projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ)
        have hu : ‖(u : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr (Set.projIcc (-1 : ℝ) 1 (by norm_num) t).property
        set v := max (Real.exp (-(M : ℝ))) ‖p - (u : ℂ)‖
        have hv_lo : Real.exp (-(M : ℝ)) ≤ v := le_max_left _ _
        have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
        have hv_hi : v ≤ ‖p‖ + 2 :=
          max_le (by linarith [norm_nonneg p]) (by linarith [norm_sub_le p (u : ℂ)])
        have hlo : -(M : ℝ) ≤ Real.log v := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hv_lo
        have hhi : Real.log v ≤ Real.log (‖p‖ + 2) :=
          Real.log_le_log ((Real.exp_pos _).trans_le hv_lo) hv_hi
        change |-Real.log v| ≤ _; rw [abs_neg, abs_le]
        exact ⟨by linarith [abs_nonneg (Real.log (‖p‖ + 2))],
          by linarith [le_abs_self (Real.log (‖p‖ + 2)), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]⟩
      rw [Real.dist_eq]; change |clampedLog p M x - clampedLog p M y| ≤ _
      linarith [abs_sub (clampedLog p M x) (clampedLog p M y), hbd x, hbd y]

private lemma truncLogKernel_of_mem (p : ℂ) (M : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    truncLogKernel p M t = -Real.log (max (Real.exp (-(M : ℝ))) ‖p - (t : ℂ)‖) := by
  change clampedLog p M t = _; simp [clampedLog, Set.projIcc_of_mem (by norm_num) ht]

/-- **Weak-`*` uniform convergence of logarithmic potentials off $[-1, 1]$**. -/
theorem tendstoUniformlyOn_logPotential {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (htend : Tendsto μs l (𝓝 μ))
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ : (μ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    {K : Set ℂ} (hK : IsCompact K) (hdisj : Disjoint K (Complex.ofReal '' Icc (-1 : ℝ) 1)) :
    TendstoUniformlyOn (fun i z ↦ logPotential (μs i : Measure ℝ) z)
      (logPotential (μ : Measure ℝ)) l K := by
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub_on_compact hK hdisj
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let η : ℝ := δ * (ε / 3)
  have hη : 0 < η := by positivity
  have hpot_diff : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Icc (-1 : ℝ) 1)ᶜ = 0 →
      ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖z₁ - z₂‖ < η → |logPotential ν z₁ - logPotential ν z₂| ≤ ε / 3 := by
    intro ν _ hν z₁ hz₁ z₂ hz₂ hdist
    have hint₁ := integrable_neg_log_norm_sub_of_notMem_Icc hν (Set.disjoint_left.mp hdisj hz₁)
    have hint₂ := integrable_neg_log_norm_sub_of_notMem_Icc hν (Set.disjoint_left.mp hdisj hz₂)
    rw [logPotential_def, logPotential_def, ← integral_sub hint₁ hint₂]
    calc |∫ t : ℝ, ((-Real.log ‖z₁ - (t : ℂ)‖) - (-Real.log ‖z₂ - (t : ℂ)‖)) ∂ν|
        ≤ ∫ t : ℝ, |(-Real.log ‖z₁ - (t : ℂ)‖) - (-Real.log ‖z₂ - (t : ℂ)‖)| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun t : ℝ ↦ (-Real.log ‖z₁ - (t : ℂ)‖) - (-Real.log ‖z₂ - (t : ℂ)‖)) (μ := ν)
      _ ≤ ∫ _t : ℝ, (ε / 3) ∂ν := by
          refine integral_mono_ae (hint₁.sub hint₂).abs (integrable_const _) ?_
          filter_upwards [ae_mem_Icc_of_compl_eq_zero hν] with t ht
          rw [show (-Real.log ‖z₁ - (t : ℂ)‖) - (-Real.log ‖z₂ - (t : ℂ)‖) =
            -(Real.log ‖z₁ - (t : ℂ)‖ - Real.log ‖z₂ - (t : ℂ)‖) by ring, abs_neg]
          have htri : |‖z₁ - (t : ℂ)‖ - ‖z₂ - (t : ℂ)‖| ≤ ‖z₁ - z₂‖ := by
            simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - t) (z₂ - t)
          calc |Real.log ‖z₁ - (t : ℂ)‖ - Real.log ‖z₂ - (t : ℂ)‖|
              ≤ |‖z₁ - (t : ℂ)‖ - ‖z₂ - (t : ℂ)‖| / δ :=
                abs_log_sub_log_le hδ (hδle z₁ hz₁ t ht) (hδle z₂ hz₂ t ht)
            _ ≤ η / δ := div_le_div_of_nonneg_right (htri.trans hdist.le) hδ.le
            _ = ε / 3 := by dsimp [η]; field_simp [hδ.ne']
      _ = ε / 3 := by simp
  obtain ⟨S, hSK, hScov⟩ := hK.elim_nhds_subcover (fun z ↦ ball z η) fun z _ ↦ ball_mem_nhds z hη
  let M : ℕ := Nat.ceil (-Real.log δ)
  have hpt : ∀ z₀ ∈ S, ∀ᶠ i in l,
      |logPotential (μ : Measure ℝ) z₀ - logPotential (μs i : Measure ℝ) z₀| < ε / 3 := by
    intro z₀ hz₀
    have heq_pot (ν : Measure ℝ) (hν : ν (Icc (-1 : ℝ) 1)ᶜ = 0) :
        ∫ t, truncLogKernel z₀ M t ∂ν = logPotential ν z₀ := by
      rw [logPotential_def]; refine integral_congr_ae ?_
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hν] with t ht
      rw [truncLogKernel_of_mem z₀ M ht, max_eq_right]
      calc Real.exp (-(M : ℝ)) ≤ Real.exp (Real.log δ) :=
            Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (-Real.log δ)])
        _ = δ := Real.exp_log hδ
        _ ≤ ‖z₀ - (t : ℂ)‖ := hδle z₀ (hSK z₀ hz₀) t ht
    filter_upwards [Metric.tendsto_nhds.mp
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (truncLogKernel z₀ M))
      (ε / 3) (by positivity), hμs] with i hi hi_supp
    rw [heq_pot _ hμ, heq_pot _ hi_supp, Real.dist_eq, abs_sub_comm] at hi; exact hi
  filter_upwards [(Filter.eventually_all_finset S).mpr hpt, hμs] with i hi hi_supp z hz
  rcases mem_iUnion₂.mp (hScov hz) with ⟨z₀, hz₀S, hzz₀⟩
  have hdist : ‖z - z₀‖ < η := by rwa [mem_ball, dist_eq_norm] at hzz₀
  have h1 := hpot_diff (μ : Measure ℝ) hμ z hz z₀ (hSK z₀ hz₀S) hdist
  have h3 := hpot_diff (μs i : Measure ℝ) hi_supp z₀ (hSK z₀ hz₀S) z hz (by rwa [norm_sub_rev])
  rw [Real.dist_eq]
  linarith [hi z₀ hz₀S,
    abs_sub_le (logPotential (μ : Measure ℝ) z) (logPotential (μ : Measure ℝ) z₀)
      (logPotential (μs i : Measure ℝ) z),
    abs_sub_le (logPotential (μ : Measure ℝ) z₀) (logPotential (μs i : Measure ℝ) z₀)
      (logPotential (μs i : Measure ℝ) z)]

private lemma tendsto_integral_truncLogKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) {p : ℂ} (hnoatom : ∀ᵐ t : ℝ ∂μ, p ≠ (t : ℂ))
    (hint : Integrable (fun t : ℝ ↦ -Real.log ‖p - (t : ℂ)‖) μ) :
    Tendsto (fun M : ℕ ↦ ∫ t, truncLogKernel p M t ∂μ) atTop (𝓝 (logPotential μ p)) := by
  rw [logPotential_def]
  refine tendsto_integral_of_dominated_convergence
    (bound := fun t ↦ |-Real.log ‖p - (t : ℂ)‖| + |Real.log (‖p‖ + 2)|)
    (fun M ↦ (truncLogKernel p M).continuous.aestronglyMeasurable)
    (hint.abs.add (integrable_const _)) ?_ ?_
  · intro M; filter_upwards [ae_mem_Icc_of_compl_eq_zero hμ, hnoatom] with t ht hpt
    have hpos : 0 < ‖p - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpt)
    rw [truncLogKernel_of_mem p M ht, Real.norm_eq_abs, abs_neg, abs_le]
    have hle1 : ‖p - (t : ℂ)‖ ≤ max (Real.exp (-(M : ℝ))) ‖p - (t : ℂ)‖ := le_max_right _ _
    have htn : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
    have hhi : max (Real.exp (-(M : ℝ))) ‖p - (t : ℂ)‖ ≤ ‖p‖ + 2 := max_le
      (by linarith [norm_nonneg p, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))])
      (by linarith [norm_sub_le p (t : ℂ)])
    exact ⟨by linarith [Real.log_le_log hpos hle1, abs_neg (Real.log ‖p - (t : ℂ)‖),
        neg_abs_le (Real.log ‖p - (t : ℂ)‖), abs_nonneg (Real.log (‖p‖ + 2))],
      by linarith [Real.log_le_log (hpos.trans_le hle1) hhi,
        le_abs_self (Real.log (‖p‖ + 2)), abs_nonneg (-Real.log ‖p - (t : ℂ)‖)]⟩
  · filter_upwards [ae_mem_Icc_of_compl_eq_zero hμ, hnoatom] with t ht hpt
    have hpos : 0 < ‖p - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpt)
    refine tendsto_atTop_of_eventually_const
      (i₀ := Nat.ceil (-Real.log ‖p - (t : ℂ)‖)) fun M hM ↦ ?_
    rw [truncLogKernel_of_mem p M ht, max_eq_right]; rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith [(Nat.le_ceil _).trans (Nat.cast_le.mpr hM)])

/-- **Principle of Descent** for logarithmic potentials of probability measures on $[-1, 1]$. -/
theorem logPotential_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (htend : Tendsto μs l (𝓝 μ))
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ : (μ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0) {p : ℂ}
    (hnoatom_μ : ∀ᵐ t : ℝ ∂(μ : Measure ℝ), p ≠ (t : ℂ))
    (hnoatom_μs : ∀ᶠ i in l, ∀ᵐ t : ℝ ∂(μs i : Measure ℝ), p ≠ (t : ℂ))
    (hint_μ : Integrable (fun t : ℝ ↦ -Real.log ‖p - (t : ℂ)‖) (μ : Measure ℝ))
    (hint_μs : ∀ᶠ i in l, Integrable (fun t : ℝ ↦ -Real.log ‖p - (t : ℂ)‖) (μs i : Measure ℝ))
    (hbdd : IsCoboundedUnder (· ≥ ·) l (fun i ↦ logPotential (μs i : Measure ℝ) p)) :
    logPotential (μ : Measure ℝ) p ≤ liminf (fun i ↦ logPotential (μs i : Measure ℝ) p) l := by
  refine le_of_tendsto (tendsto_integral_truncLogKernel hμ hnoatom_μ hint_μ)
    (Eventually.of_forall fun M ↦ ?_)
  have htM := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (truncLogKernel p M)
  rw [← htM.liminf_eq]; refine liminf_le_liminf ?_ htM.isBoundedUnder_ge hbdd
  filter_upwards [hμs, hnoatom_μs, hint_μs] with i hi_supp hi_na hi_int
  rw [logPotential_def]; refine integral_mono_ae ((truncLogKernel p M).integrable _) hi_int ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hi_supp, hi_na] with t ht hpt
  rw [truncLogKernel_of_mem p M ht]
  exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hpt)) (le_max_right _ _))

end MeasureTheory

/-! ### Part 3: Monic nodal polynomials and asymptotic $r$-th root bounds -/

namespace Complex

/-- The monic nodal polynomial $\Pi(p; z) = \prod_{i : \mathrm{Fin}\,r} (z - p_i)$. -/
noncomputable def nodalPoly {r : ℕ} (p : Fin r → ℝ) (z : ℂ) : ℂ := ∏ i : Fin r, (z - (p i : ℂ))

/-- Definitional unfolding of `Complex.nodalPoly`. -/
theorem nodalPoly_def {r : ℕ} (p : Fin r → ℝ) (z : ℂ) :
    nodalPoly p z = ∏ i : Fin r, (z - (p i : ℂ)) := by rfl

/-- The nodal polynomial of an empty node set is identically $1$. -/
@[simp, grind =]
theorem nodalPoly_zero (p : Fin 0 → ℝ) (z : ℂ) : nodalPoly p z = 1 := by simp [nodalPoly_def]

/-- `Complex.nodalPoly p` vanishes at every node `(p i : ℂ)`. -/
theorem nodalPoly_apply_node {r : ℕ} (p : Fin r → ℝ) (i : Fin r) : nodalPoly p (p i : ℂ) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- `Complex.nodalPoly p z` is nonzero whenever `z` is distinct from every node `(p i : ℂ)`. -/
theorem nodalPoly_ne_zero_of_forall_ne {r : ℕ} {p : Fin r → ℝ} {z : ℂ}
    (hz : ∀ i : Fin r, z ≠ (p i : ℂ)) : nodalPoly p z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hz i)

/-- Exact identity relating `‖nodalPoly p z‖ ^ (r⁻¹)` to the empirical logarithmic potential. -/
theorem norm_nodalPoly_rpow_inv_eq_exp_neg_logPotential {r : ℕ} [NeZero r] (p : Fin r → ℝ)
    {z : ℂ} (hz : ∀ i : Fin r, z ≠ (p i : ℂ)) : ‖nodalPoly p z‖ ^ ((r : ℝ)⁻¹) =
      Real.exp (-logPotential (empiricalMeasureOfFintype p : Measure ℝ) z) := by
  have hpos : ∀ i : Fin r, 0 < ‖z - (p i : ℂ)‖ := fun i ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))
  rw [nodalPoly_def, norm_prod, logPotential_def,
    integral_empiricalMeasureOfFintype (by fun_prop : Measurable fun t : ℝ ↦
      -Real.log ‖z - (t : ℂ)‖).stronglyMeasurable,
    Real.rpow_def_of_pos (Finset.prod_pos fun i _ ↦ hpos i),
    Real.log_prod fun i _ ↦ (hpos i).ne']
  simp only [Fintype.card_fin, smul_eq_mul, Finset.sum_neg_distrib]; congr 1; ring

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hstep {u v : ℝ} (huv : u ≤ v) (hv : v ≤ M) :
      Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - v)) (Real.exp_pos v).le
    rw [← Real.exp_add, show v + (u - v) = u by ring] at hmul
    calc Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by linarith
      _ ≤ Real.exp M * (v - u) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (sub_nonneg.mpr huv)
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hstep h hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hstep h ha

/-- **Uniform weak-`*` $r$-th root limit of nodal polynomials off $[-1, 1]$**. -/
theorem tendstoUniformlyOn_norm_nodalPoly_rpow_inv {p : ∀ r : ℕ, Fin (r + 1) → ℝ}
    {μ : ProbabilityMeasure ℝ} (hp_Icc : ∀ r i, p r i ∈ Icc (-1 : ℝ) 1)
    (htend : Tendsto (fun r ↦ empiricalMeasureOfFintype (p r)) atTop (𝓝 μ))
    (hμ : (μ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    {K : Set ℂ} (hK : IsCompact K) (hdisj : Disjoint K (ofReal '' Icc (-1 : ℝ) 1)) :
    TendstoUniformlyOn (fun r z ↦ ‖nodalPoly (p r) z‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹))
      (fun z ↦ Real.exp (-logPotential (μ : Measure ℝ) z)) atTop K := by
  have hsupp (r : ℕ) : (empiricalMeasureOfFintype (p r) : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [empiricalMeasureOfFintype_apply measurableSet_Icc.compl, Finset.sum_eq_zero fun i _ ↦
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hp_Icc r i)) _, mul_zero]
  have hu := tendstoUniformlyOn_logPotential htend (Eventually.of_forall hsupp) hμ hK hdisj
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (((continuousOn_logPotential_compl_Icc hμ).mono
      (Set.subset_compl_iff_disjoint_right.mpr hdisj)).neg)
  refine TendstoUniformlyOn.congr ?_ (Eventually.of_forall fun r z hz ↦
    (norm_nodalPoly_rpow_inv_eq_exp_neg_logPotential (p r) fun i heq ↦
      Set.disjoint_left.mp hdisj hz ⟨p r i, hp_Icc r i, heq.symm⟩).symm)
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢; intro ε hε
  let B : ℝ := Real.exp (M + 1)
  have hB : 0 < B := Real.exp_pos _
  let δ : ℝ := min 1 (ε / B)
  filter_upwards [hu δ (lt_min one_pos (div_pos hε hB))] with r hr z hz
  set a := -logPotential (μ : Measure ℝ) z
  set b := -logPotential (empiricalMeasureOfFintype (p r) : Measure ℝ) z
  have hab : |a - b| < δ := by
    rw [show a - b = -(logPotential (μ : Measure ℝ) z -
      logPotential (empiricalMeasureOfFintype (p r) : Measure ℝ) z) by ring, abs_neg]
    simpa only [Real.dist_eq] using hr z hz
  have ha_le : a ≤ M := by
    have hm := hM z hz; rw [Real.norm_eq_abs] at hm; exact (le_abs_self a).trans hm
  have hb_le : b ≤ M + 1 := by linarith [(abs_le.mp (hab.le.trans (min_le_left _ _))).1]
  rw [Real.dist_eq]
  calc |Real.exp a - Real.exp b| ≤ B * |a - b| := abs_exp_sub_exp_le (by linarith) hb_le
    _ < B * δ := mul_lt_mul_of_pos_left hab hB
    _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- **Everywhere nodal-polynomial $r$-th root upper bound** (including on $[-1, 1]$). -/
theorem limsup_norm_nodalPoly_rpow_inv_le {p : ∀ r : ℕ, Fin (r + 1) → ℝ}
    {μ : ProbabilityMeasure ℝ} (hp_Icc : ∀ r i, p r i ∈ Icc (-1 : ℝ) 1)
    (htend : Tendsto (fun r ↦ empiricalMeasureOfFintype (p r)) atTop (𝓝 μ))
    (hμ : (μ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0) {pStar : ℂ}
    (hnoatom : ∀ᵐ t : ℝ ∂(μ : Measure ℝ), pStar ≠ (t : ℂ))
    (hint : Integrable (fun t : ℝ ↦ -Real.log ‖pStar - (t : ℂ)‖) (μ : Measure ℝ)) :
    limsup (fun r : ℕ ↦ ‖nodalPoly (p r) pStar‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)) atTop ≤
      Real.exp (-logPotential (μ : Measure ℝ) pStar) := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun r : ℕ ↦ ‖nodalPoly (p r) pStar‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)) :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ge_of_tendsto ((Real.continuous_exp.tendsto _).comp
    (MeasureTheory.tendsto_integral_truncLogKernel hμ hnoatom hint).neg)
    (Eventually.of_forall fun M ↦ ?_)
  have htM := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
    (MeasureTheory.truncLogKernel pStar M)
  have hexp_tend : Tendsto (fun r ↦ Real.exp (-∫ t, MeasureTheory.truncLogKernel pStar M t ∂
      (empiricalMeasureOfFintype (p r) : Measure ℝ))) atTop
      (𝓝 (Real.exp (-∫ t, MeasureTheory.truncLogKernel pStar M t ∂(μ : Measure ℝ)))) :=
    (Real.continuous_exp.tendsto _).comp htM.neg
  change _ ≤ Real.exp (-∫ t, MeasureTheory.truncLogKernel pStar M t ∂(μ : Measure ℝ))
  rw [← hexp_tend.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_) hcobdd hexp_tend.isBoundedUnder_le
  have hr : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  rw [integral_empiricalMeasureOfFintype
    (MeasureTheory.truncLogKernel pStar M).continuous.stronglyMeasurable]
  simp only [Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ MeasureTheory.truncLogKernel_of_mem pStar M (hp_Icc r i)]
  calc ‖nodalPoly (p r) pStar‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)
      ≤ (∏ i : Fin (r + 1),
          max (Real.exp (-(M : ℝ))) ‖pStar - (p r i : ℂ)‖) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (inv_nonneg.mpr hr.le)
        rw [nodalPoly_def, norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ le_max_right _ _
    _ = Real.exp (-((((r + 1 : ℕ) : ℝ)⁻¹) * ∑ i : Fin (r + 1),
          -Real.log (max (Real.exp (-(M : ℝ))) ‖pStar - (p r i : ℂ)‖))) := by
        rw [Real.rpow_def_of_pos (Finset.prod_pos fun _ _ ↦
            (Real.exp_pos _).trans_le (le_max_left _ _)),
          Real.log_prod fun _ _ ↦ ((Real.exp_pos _).trans_le (le_max_left _ _)).ne',
          Finset.sum_neg_distrib]; congr 1; ring

/-! ### Part 4: Hermite contour error formula and weak-* Banach convergence -/

/-- Banach-valued Lagrange interpolant at real nodes $p : \mathrm{Fin}\,r \to \mathbb{R}$. -/
noncomputable def banachLagrangeInterpolant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} (p : Fin r → ℝ) (f : ℂ → E) (z : ℂ) : E :=
  ∑ i : Fin r,
    ((Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j : Fin r ↦ (p j : ℂ)) i).eval z) •
      f (p i : ℂ)

/-- Definitional unfolding of `Complex.banachLagrangeInterpolant`. -/
theorem banachLagrangeInterpolant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} (p : Fin r → ℝ) (f : ℂ → E) (z : ℂ) : banachLagrangeInterpolant p f z = ∑ i : Fin r,
      ((Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j : Fin r ↦ (p j : ℂ)) i).eval z) •
        f (p i : ℂ) := by rfl

/-- Exact interpolation property at every node `(p k : ℂ)` for injective nodes `p`. -/
theorem banachLagrangeInterpolant_apply_node {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} {p : Fin r → ℝ} (hp : Function.Injective p) (f : ℂ → E) (k : Fin r) :
    banachLagrangeInterpolant p f (p k : ℂ) = f (p k : ℂ) := by
  let v : Fin r → ℂ := fun j ↦ (p j : ℂ)
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin r)) := fun _ _ _ _ h ↦ hp (ofReal_injective h)
  rw [banachLagrangeInterpolant_def, Finset.sum_eq_single k]
  · rw [Lagrange.eval_basis_self (v := v) hinj (Finset.mem_univ k), one_smul]
  · intro i _ hik; rw [Lagrange.eval_basis_of_ne (v := v) hik (Finset.mem_univ k), zero_smul]
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

/-- `banachLagrangeInterpolant p f z` lies in the complex span of `{f (p i : ℂ)}`. -/
theorem banachLagrangeInterpolant_mem_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} (p : Fin r → ℝ) (f : ℂ → E) (z : ℂ) :
    banachLagrangeInterpolant p f z ∈ Submodule.span ℂ (Set.range fun i : Fin r ↦ f (p i : ℂ)) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma hasDerivAt_joukowsky_aux {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt joukowsky ((1 - w⁻¹ ^ 2) / 2) w := by
  rw [show joukowsky = fun u : ℂ ↦ (u + u⁻¹) / 2 from funext joukowsky_def]
  have hd : HasDerivAt (fun u : ℂ ↦ (u + u⁻¹) / 2) ((1 + -(w ^ 2)⁻¹) / 2) w :=
    ((hasDerivAt_id w).fun_add (hasDerivAt_inv hw)).div_const (2 : ℂ)
  convert hd using 1; rw [inv_pow]; ring

private lemma continuousAt_deriv_joukowsky {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (deriv joukowsky) w := by
  have hc : ContinuousAt (fun u : ℂ ↦ (1 - u⁻¹ ^ 2) / 2) w :=
    (continuousAt_const.sub ((continuousAt_inv₀ hw).pow 2)).div_const 2
  exact hc.congr (by filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    using (hasDerivAt_joukowsky_aux hu).deriv.symm)

private lemma continuousOn_joukowsky_cauchyKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ ρ' : ℝ} (hρ' : 1 < ρ') (hlt : ρ' < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) {a : ℂ} (ha : a ∈ bernsteinEllipse ρ') :
    ContinuousOn (fun w ↦ ((joukowsky w - a)⁻¹ * deriv joukowsky w) • f (joukowsky w))
      (sphere (0 : ℂ) ρ') := fun w hw ↦ by
  have hw_ne : w ≠ 0 := norm_pos_iff.mp
    ((mem_sphere_zero_iff_norm.mp hw).symm ▸ (zero_lt_one.trans hρ'))
  have hne : joukowsky w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [(mem_bernsteinEllipseBoundary_iff hρ').mp ⟨w, hw, rfl⟩,
      (mem_bernsteinEllipse_iff hρ').mp (h ▸ ha)]
  have hmemE : joukowsky w ∈ bernsteinEllipse ρ :=
    bernsteinEllipseBoundary_subset_bernsteinEllipse hρ' hlt ⟨w, hw, rfl⟩
  have hJ : ContinuousAt joukowsky w := (hasDerivAt_joukowsky_aux hw_ne).continuousAt
  exact ((((hJ.sub continuousAt_const).inv₀ hne).mul (continuousAt_deriv_joukowsky hw_ne)).smul
    (((hf _ hmemE).continuousWithinAt.continuousAt
      ((isOpen_bernsteinEllipse (hρ'.trans hlt)).mem_nhds hmemE)).comp hJ)).continuousWithinAt

private lemma partial_fraction_nodalPoly {r : ℕ} [NeZero r] {p : Fin r → ℝ}
    (hp : Function.Injective p) (z ζ : ℂ) (hζz : ζ ≠ z) (hζp : ∀ i : Fin r, ζ ≠ (p i : ℂ)) :
    (ζ - z)⁻¹ - (nodalPoly p z / nodalPoly p ζ) * (ζ - z)⁻¹ = ∑ i : Fin r,
      ((Lagrange.basis (Finset.univ : Finset (Fin r)) (fun j : Fin r ↦ (p j : ℂ)) i).eval z) *
        (ζ - (p i : ℂ))⁻¹ := by
  classical
  let v : Fin r → ℂ := fun j ↦ (p j : ℂ)
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin r)) := fun _ _ _ _ h ↦ hp (ofReal_injective h)
  have hne_nodal : nodalPoly p ζ ≠ 0 := nodalPoly_ne_zero_of_forall_ne hζp
  have hne_sub : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
  let g : Fin r → ℂ := fun i ↦ nodalPoly p ζ * (ζ - v i)⁻¹
  let R : Polynomial ℂ := Polynomial.C (nodalPoly p ζ) -
    (Polynomial.C ζ - Polynomial.X) * Lagrange.interpolate Finset.univ v g
  have hdeg_interp : (Lagrange.interpolate Finset.univ v g).natDegree ≤ r - 1 := by
    by_cases h0 : Lagrange.interpolate Finset.univ v g = 0
    · simp [h0]
    · have hd := Lagrange.degree_interpolate_le g hinj
      rw [Polynomial.degree_eq_natDegree h0, Finset.card_fin] at hd; exact WithBot.coe_le_coe.mp hd
  have hR_deg : R.degree ≤ (r : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans
      (max_le (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le r))) ?_)
    have h1 : (Polynomial.C ζ - Polynomial.X).degree ≤ 1 := by
      rw [show Polynomial.C ζ - Polynomial.X = -(Polynomial.X - Polynomial.C ζ) by ring,
        Polynomial.degree_neg, Polynomial.degree_X_sub_C]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
    exact (Polynomial.degree_mul_le _ _).trans
      ((add_le_add h1 (Polynomial.degree_le_of_natDegree_le hdeg_interp)).trans
        (mod_cast (by omega : 1 + (r - 1) ≤ r)))
  let S : Finset ℂ := insert ζ (Finset.univ.image v)
  have hζ_notMem : ζ ∉ Finset.univ.image v := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h ↦ hζp i h.symm
  have hdeg_lt_S : (R - Lagrange.nodal Finset.univ v).degree < S.card := by
    refine (Polynomial.degree_sub_le _ _).trans_lt ?_
    rw [Finset.card_insert_of_notMem hζ_notMem, Finset.card_image_of_injOn hinj, Finset.card_fin,
      max_lt_iff]
    exact ⟨hR_deg.trans_lt (mod_cast Nat.lt_succ_self r), by
      rw [Lagrange.degree_nodal, Finset.card_fin]; exact mod_cast Nat.lt_succ_self r⟩
  have hzero : R - Lagrange.nodal Finset.univ v = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S hdeg_lt_S fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp only [R, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Lagrange.eval_nodal, sub_self, zero_mul, sub_zero, nodalPoly_def, v]
    · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      simp only [R, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Lagrange.eval_interpolate_at_node g hinj (Finset.mem_univ i),
        Lagrange.eval_nodal_at_node (Finset.mem_univ i), sub_zero]
      dsimp only [g]
      rw [mul_comm (ζ - v i), mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hζp i)), mul_one,
        sub_self]
  have heval_z := congr_arg (Polynomial.eval z) (sub_eq_zero.mp hzero)
  simp only [R, Lagrange.eval_nodal, Lagrange.interpolate_apply, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum, v, g]
    at heval_z
  rw [← nodalPoly_def] at heval_z
  have hmain : nodalPoly p ζ - nodalPoly p z = (ζ - z) * nodalPoly p ζ *
      ∑ i : Fin r, ((Lagrange.basis Finset.univ (fun j ↦ (p j : ℂ)) i).eval z) *
        (ζ - (p i : ℂ))⁻¹ := by
    have hsub_eq : nodalPoly p ζ - nodalPoly p z =
        (ζ - z) * ∑ i : Fin r, (nodalPoly p ζ * (ζ - (p i : ℂ))⁻¹) *
          (Lagrange.basis Finset.univ (fun j ↦ (p j : ℂ)) i).eval z :=
      sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp heval_z |>.trans (add_comm _ _))
    rw [hsub_eq, mul_assoc]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (ζ - z)⁻¹ - (nodalPoly p z / nodalPoly p ζ) * (ζ - z)⁻¹
      = (nodalPoly p ζ - nodalPoly p z) / ((ζ - z) * nodalPoly p ζ) := by
        field_simp [hne_nodal, hne_sub]
    _ = _ := by rw [hmain, mul_div_cancel_left₀ _ (mul_ne_zero hne_sub hne_nodal)]

private lemma joukowsky_sub_deriv_eq {w w₀ : ℂ} (hw : w ≠ 0) (hw₀ : w₀ ≠ 0)
    (hne₁ : w ≠ w₀) (hne₂ : w ≠ w₀⁻¹) :
    (joukowsky w - joukowsky w₀)⁻¹ * deriv joukowsky w = (w - w₀)⁻¹ + (w - w₀⁻¹)⁻¹ - w⁻¹ := by
  have h1 : w - w₀ ≠ 0 := sub_ne_zero.mpr hne₁
  have h2 : w - w₀⁻¹ ≠ 0 := sub_ne_zero.mpr hne₂
  have h3 : w * w₀ - 1 ≠ 0 := fun h ↦ hne₂ (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))
  have hsub : joukowsky w - joukowsky w₀ = (w - w₀) * (w - w₀⁻¹) / (2 * w) := by
    rw [joukowsky_def, joukowsky_def]; field_simp [hw, hw₀]; ring
  rw [(hasDerivAt_joukowsky_aux hw).deriv, hsub]; field_simp [hw, hw₀, h1, h2, h3]; ring

private lemma circleIntegral_joukowsky_inv_eq_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ' : ℝ} (hρ' : 0 < ρ') (f : ℂ → E) (a : ℂ) :
    (∮ w in C(0, ρ'⁻¹), ((joukowsky w - a)⁻¹ * deriv joukowsky w) • f (joukowsky w)) =
      -(∮ w in C(0, ρ'), ((joukowsky w - a)⁻¹ * deriv joukowsky w) • f (joukowsky w)) := by
  have hcm_ne {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
    simp [circleMap, hr.ne', exp_ne_zero]
  have hJ_sym (θ : ℝ) : joukowsky (circleMap 0 ρ'⁻¹ θ) = joukowsky (circleMap 0 ρ' (-θ)) := by
    rw [show circleMap 0 ρ'⁻¹ θ = (circleMap 0 ρ' (-θ))⁻¹ by
      simp only [circleMap, zero_add, mul_inv, ofReal_inv, ← exp_neg]
      congr 2; push_cast; ring, joukowsky_inv]
  have hdJ {r : ℝ} (hr : 0 < r) (θ : ℝ) : HasDerivAt (fun t : ℝ ↦ joukowsky (circleMap 0 r t))
      (deriv joukowsky (circleMap 0 r θ) * deriv (circleMap 0 r) θ) θ :=
    ((hasDerivAt_joukowsky_aux (hcm_ne hr θ)).deriv ▸ hasDerivAt_joukowsky_aux (hcm_ne hr θ)).comp θ
      ((hasDerivAt_circleMap 0 r θ).deriv ▸ hasDerivAt_circleMap 0 r θ)
  have hneg (θ : ℝ) : deriv joukowsky (circleMap 0 ρ'⁻¹ θ) * deriv (circleMap 0 ρ'⁻¹) θ =
      -(deriv joukowsky (circleMap 0 ρ' (-θ)) * deriv (circleMap 0 ρ') (-θ)) := by
    rw [← (hdJ (inv_pos.mpr hρ') θ).deriv, show (fun t : ℝ ↦ joukowsky (circleMap 0 ρ'⁻¹ t)) =
      (fun s : ℝ ↦ joukowsky (circleMap 0 ρ' s)) ∘ Neg.neg from funext hJ_sym]
    simpa [neg_one_smul] using (HasDerivAt.scomp θ (hdJ hρ' (-θ)) (hasDerivAt_neg θ)).deriv
  let G : ℝ → E := fun θ ↦ deriv (circleMap 0 ρ') θ •
    (((joukowsky (circleMap 0 ρ' θ) - a)⁻¹ * deriv joukowsky (circleMap 0 ρ' θ)) •
      f (joukowsky (circleMap 0 ρ' θ)))
  have hG_per : Function.Periodic G (2 * π) := fun θ ↦ by
    simp only [G, periodic_circleMap 0 ρ' θ, deriv_circleMap]
  have hLHS : (∮ w in C(0, ρ'⁻¹), ((joukowsky w - a)⁻¹ * deriv joukowsky w) • f (joukowsky w)) =
      ∫ θ in (0 : ℝ)..(2 * π), -G (-θ) := by
    rw [circleIntegral]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [G, smul_smul]; rw [← neg_smul, hJ_sym θ]; congr 1
    linear_combination (joukowsky (circleMap 0 ρ' (-θ)) - a)⁻¹ * hneg θ
  rw [hLHS, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero]
  have hper_eq := hG_per.intervalIntegral_add_eq (t := -(2 * π)) (s := 0)
  rw [neg_add_cancel, zero_add] at hper_eq; rw [hper_eq, circleIntegral]

/-- **Cauchy integral formula on a Bernstein ellipse boundary** pulled back to `C(0, ρ')`. -/
theorem two_pi_I_inv_smul_circleIntegral_joukowsky_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ ρ' : ℝ} (hρ' : 1 < ρ') (hlt : ρ' < ρ)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    {a : ℂ} (ha : a ∈ bernsteinEllipse ρ') : (2 * π * I : ℂ)⁻¹ •
      (∮ w in C(0, ρ'), ((joukowsky w - a)⁻¹ * deriv joukowsky w) • f (joukowsky w)) = f a := by
  have hρ'0 : 0 < ρ' := zero_lt_one.trans hρ'
  have hρ'_inv_pos : 0 < ρ'⁻¹ := inv_pos.mpr hρ'0
  have hρ'_inv_lt : ρ'⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ'
  obtain ⟨w₀, hw₀_ge, hw₀_lt, rfl⟩ := exists_one_le_norm_lt_joukowsky_eq hρ' ha
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw₀_ge)
  have hw₀_mem : w₀ ∈ ball (0 : ℂ) ρ' \ closedBall (0 : ℂ) ρ'⁻¹ :=
    ⟨by simpa using hw₀_lt,
      by simp only [mem_closedBall, dist_zero_right, not_le]; exact hρ'_inv_lt.trans_le hw₀_ge⟩
  have hw₀_inv_mem : w₀⁻¹ ∈ ball (0 : ℂ) ρ' \ closedBall (0 : ℂ) ρ'⁻¹ :=
    ⟨by simp only [mem_ball, dist_zero_right, norm_inv]
        exact (inv_le_one_of_one_le₀ hw₀_ge).trans_lt hρ',
      by simp only [mem_closedBall, dist_zero_right, not_le, norm_inv]
         exact inv_strictAnti₀ (zero_lt_one.trans_le hw₀_ge) hw₀_lt⟩
  have hAnn_sub : closedBall (0 : ℂ) ρ' \ ball (0 : ℂ) ρ'⁻¹ ⊆ {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ} := by
    rintro w ⟨h1, h2⟩; simp only [mem_closedBall, mem_ball, dist_zero_right, not_lt] at h1 h2
    exact ⟨(inv_strictAnti₀ hρ'0 hlt).trans_le h2, h1.trans_lt hlt⟩
  have hg_diff (w : ℂ) (h1 : ρ⁻¹ < ‖w‖) (h2 : ‖w‖ < ρ) :
      DifferentiableAt ℂ (fun u ↦ f (joukowsky u)) w :=
    ((hf _ (joukowsky_mem_bernsteinEllipse h1 h2)).differentiableAt
      ((isOpen_bernsteinEllipse (hρ'.trans hlt)).mem_nhds
        (joukowsky_mem_bernsteinEllipse h1 h2))).comp w
      (hasDerivAt_joukowsky_aux
        (norm_pos_iff.mp ((inv_pos.mpr (hρ'0.trans hlt)).trans h1))).differentiableAt
  have hg_cont : ContinuousOn (fun u ↦ f (joukowsky u))
      (closedBall (0 : ℂ) ρ' \ ball (0 : ℂ) ρ'⁻¹) := fun w hw ↦
    (hg_diff w (hAnn_sub hw).1 (hAnn_sub hw).2).continuousAt.continuousWithinAt
  have hAnn_open : ball (0 : ℂ) ρ' \ closedBall (0 : ℂ) ρ'⁻¹ ⊆
      closedBall (0 : ℂ) ρ' \ ball (0 : ℂ) ρ'⁻¹ :=
    fun _ hw ↦ ⟨ball_subset_closedBall hw.1, fun h ↦ hw.2 (ball_subset_closedBall h)⟩
  have hcauchy {c : ℂ} (hc : c ∈ ball (0 : ℂ) ρ' \ closedBall (0 : ℂ) ρ'⁻¹) :=
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
      hρ'_inv_pos.le Set.countable_empty hc hg_cont fun w hw ↦
      hg_diff w (hAnn_sub (hAnn_open hw.1)).1 (hAnn_sub (hAnn_open hw.1)).2
  have hne0 (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) ρ' \ ball (0 : ℂ) ρ'⁻¹) : w ≠ 0 :=
    norm_pos_iff.mp ((inv_pos.mpr (hρ'0.trans hlt)).trans (hAnn_sub hw).1)
  have hC3 : (∮ w in C(0, ρ'), w⁻¹ • f (joukowsky w)) =
      (∮ w in C(0, ρ'⁻¹), w⁻¹ • f (joukowsky w)) :=
    circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := (0 : ℂ))
      (f := fun w : ℂ ↦ w⁻¹ • f (joukowsky w)) hρ'_inv_pos (hρ'_inv_lt.le.trans hρ'.le)
      Set.countable_empty
      (fun w hw ↦ ((continuousAt_inv₀ (hne0 w hw)).smul
        (hg_diff w (hAnn_sub hw).1 (hAnn_sub hw).2).continuousAt).continuousWithinAt)
      (fun w hw ↦ (differentiableAt_id.inv (hne0 w (hAnn_open hw.1))).smul
        (hg_diff w (hAnn_sub (hAnn_open hw.1)).1 (hAnn_sub (hAnn_open hw.1)).2))
  have hsplit (r : ℝ) (hr : r = ρ' ∨ r = ρ'⁻¹) :
      (∮ w in C(0, r), ((joukowsky w - joukowsky w₀)⁻¹ * deriv joukowsky w) • f (joukowsky w)) =
        (∮ w in C(0, r), (w - w₀)⁻¹ • f (joukowsky w)) +
          (∮ w in C(0, r), (w - w₀⁻¹)⁻¹ • f (joukowsky w)) -
          (∮ w in C(0, r), w⁻¹ • f (joukowsky w)) := by
    have hr_pos : 0 < r := hr.elim (· ▸ hρ'0) (· ▸ hρ'_inv_pos)
    have hsph_sub : sphere (0 : ℂ) r ⊆ closedBall (0 : ℂ) ρ' \ ball (0 : ℂ) ρ'⁻¹ := by
      intro w hw; rw [mem_sphere_zero_iff_norm] at hw
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt, hw]
      rcases hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hci : CircleIntegrable (fun u ↦ f (joukowsky u)) 0 r :=
      (hg_cont.mono hsph_sub).circleIntegrable hr_pos.le
    have hpole {c : ℂ} (hc : ‖c‖ ≠ r) : CircleIntegrable (fun w ↦ (w - c)⁻¹ • f (joukowsky w))
        0 r := by
      simpa only [zpow_neg_one] using hci.sub_zpow_smul (-1)
        (by rwa [abs_of_pos hr_pos, mem_sphere_zero_iff_norm])
    have hn_w₀ : ‖w₀‖ ≠ r := hr.elim (· ▸ hw₀_lt.ne) (· ▸ (hρ'_inv_lt.trans_le hw₀_ge).ne')
    have hn_inv : ‖w₀⁻¹‖ ≠ r := by
      rw [norm_inv]
      exact hr.elim (· ▸ ((inv_le_one_of_one_le₀ hw₀_ge).trans_lt hρ').ne)
        (· ▸ (inv_strictAnti₀ (zero_lt_one.trans_le hw₀_ge) hw₀_lt).ne')
    have hi3 : CircleIntegrable (fun w ↦ w⁻¹ • f (joukowsky w)) 0 r := by
      simpa only [sub_zero] using hpole (c := 0) (by rw [norm_zero]; exact hr_pos.ne)
    have hsum12 := circleIntegral.integral_add (hpole hn_w₀) (hpole hn_inv)
    have hsub123 := circleIntegral.integral_sub ((hpole hn_w₀).add (hpole hn_inv)) hi3
    simp only [Pi.add_apply] at hsum12 hsub123; rw [← hsum12, ← hsub123]
    refine circleIntegral.integral_congr hr_pos.le fun w hw ↦ ?_
    have hnw : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    rw [joukowsky_sub_deriv_eq (norm_pos_iff.mp (hnw.symm ▸ hr_pos)) hw₀_ne
      (fun h ↦ hn_w₀ (h ▸ hnw)) (fun h ↦ hn_inv (h ▸ hnw)), sub_smul, add_smul]
  refine smul_right_injective E (two_ne_zero : (2 : ℂ) ≠ 0) ?_; dsimp only
  have hdiff : (∮ w in C(0, ρ'),
        ((joukowsky w - joukowsky w₀)⁻¹ * deriv joukowsky w) • f (joukowsky w)) -
      (∮ w in C(0, ρ'⁻¹),
        ((joukowsky w - joukowsky w₀)⁻¹ * deriv joukowsky w) • f (joukowsky w)) =
      (2 : ℂ) • (∮ w in C(0, ρ'),
        ((joukowsky w - joukowsky w₀)⁻¹ * deriv joukowsky w) • f (joukowsky w)) := by
    rw [circleIntegral_joukowsky_inv_eq_neg hρ'0 f (joukowsky w₀), sub_neg_eq_add, two_smul]
  rw [smul_comm, ← hdiff, hsplit ρ' (Or.inl rfl), hsplit ρ'⁻¹ (Or.inr rfl), hC3,
    show ∀ (a₁ a₂ b₁ b₂ c : E), (a₁ + a₂ - c) - (b₁ + b₂ - c) = (a₁ - b₁) + (a₂ - b₂) from
      fun _ _ _ _ _ ↦ by abel,
    smul_add, hcauchy hw₀_mem, hcauchy hw₀_inv_mem, joukowsky_inv, two_smul]

/-- **Hermite interpolation contour error formula on Bernstein ellipses**. -/
theorem sub_banachLagrangeInterpolant_eq_circleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ ρ' : ℝ} (hρ' : 1 < ρ') (hlt : ρ' < ρ)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    {r : ℕ} [NeZero r] {p : Fin r → ℝ} (hp_inj : Function.Injective p)
    (hp_Icc : ∀ i : Fin r, p i ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : z ∈ bernsteinEllipse ρ') :
    f z - banachLagrangeInterpolant p f z = (2 * π * I : ℂ)⁻¹ • (∮ w in C(0, ρ'),
      ((nodalPoly p z / nodalPoly p (joukowsky w)) *
        (joukowsky w - z)⁻¹ * deriv joukowsky w) • f (joukowsky w)) := by
  have hρ'0 : 0 < ρ' := zero_lt_one.trans hρ'
  have hpi_mem (i : Fin r) : (p i : ℂ) ∈ bernsteinEllipse ρ' :=
    ofReal_Icc_subset_bernsteinEllipse hρ' ⟨p i, hp_Icc i, rfl⟩
  have hsph_not_E' (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ') (hm : joukowsky w ∈ bernsteinEllipse ρ') :
      False := by
    linarith [(mem_bernsteinEllipseBoundary_iff hρ').mp ⟨w, hw, rfl⟩,
      (mem_bernsteinEllipse_iff hρ').mp hm]
  have hci_base (a : ℂ) (ha : a ∈ bernsteinEllipse ρ') : CircleIntegrable
      (fun w ↦ ((joukowsky w - a)⁻¹ * deriv joukowsky w) • f (joukowsky w)) 0 ρ' :=
    (continuousOn_joukowsky_cauchyKernel hρ' hlt hf ha).circleIntegrable hρ'0.le
  have hsum_ci (i : Fin r) : CircleIntegrable
      (fun w ↦ ((Lagrange.basis Finset.univ (fun j : Fin r ↦ (p j : ℂ)) i).eval z) •
        (((joukowsky w - (p i : ℂ))⁻¹ * deriv joukowsky w) • f (joukowsky w))) 0 ρ' :=
    (hci_base (p i : ℂ) (hpi_mem i)).smul _
  have hL : banachLagrangeInterpolant p f z = (2 * π * I : ℂ)⁻¹ • (∮ w in C(0, ρ'), ∑ i : Fin r,
      ((Lagrange.basis Finset.univ (fun j : Fin r ↦ (p j : ℂ)) i).eval z) •
        (((joukowsky w - (p i : ℂ))⁻¹ * deriv joukowsky w) • f (joukowsky w))) := by
    rw [banachLagrangeInterpolant_def, circleIntegral.integral_fun_sum fun i _ ↦ hsum_ci i,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [circleIntegral.integral_smul, smul_comm,
      two_pi_I_inv_smul_circleIntegral_joukowsky_eq hρ' hlt hf (hpi_mem i)]
  rw [← two_pi_I_inv_smul_circleIntegral_joukowsky_eq hρ' hlt hf hz, hL, ← smul_sub,
    ← circleIntegral.integral_sub (hci_base z hz)
      (CircleIntegrable.fun_sum Finset.univ fun i _ ↦ hsum_ci i)]
  congr 1; refine circleIntegral.integral_congr hρ'0.le fun w hw ↦ ?_
  have hpf := partial_fraction_nodalPoly hp_inj z (joukowsky w)
    (fun h ↦ hsph_not_E' w hw (h ▸ hz)) (fun i h ↦ hsph_not_E' w hw (h ▸ hpi_mem i))
  have hsum_rw : (∑ i : Fin r,
      ((Lagrange.basis Finset.univ (fun j : Fin r ↦ (p j : ℂ)) i).eval z) •
        (((joukowsky w - (p i : ℂ))⁻¹ * deriv joukowsky w) • f (joukowsky w))) =
      ((∑ i : Fin r, ((Lagrange.basis Finset.univ (fun j : Fin r ↦ (p j : ℂ)) i).eval z) *
        (joukowsky w - (p i : ℂ))⁻¹) * deriv joukowsky w) • f (joukowsky w) := by
    rw [Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_assoc]
  rw [hsum_rw, ← hpf, ← sub_smul]; congr 1; ring

private lemma bddAbove_image_logPotential_boundary {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) {ρ : ℝ} (hρ : 1 < ρ) :
    BddAbove (logPotential μ '' bernsteinEllipseBoundary ρ) :=
  ((isCompact_bernsteinEllipseBoundary (zero_lt_one.trans hρ)).image_of_continuousOn
    ((continuousOn_logPotential_compl_Icc hμ).mono
      (Set.subset_compl_iff_disjoint_right.mpr
        (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ)))).bddAbove

private lemma logPotential_le_sSup_boundary_of_notMem_bernsteinEllipse
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} (hz : z ∉ bernsteinEllipse ρ) :
    logPotential μ z ≤ sSup (logPotential μ '' bernsteinEllipseBoundary ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hρ_inv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  obtain ⟨w, hw1, rfl⟩ := exists_one_le_norm_joukowsky_eq z
  have hw_ge : ρ ≤ ‖w‖ := by
    by_contra hlt; push Not at hlt
    exact hz (joukowsky_mem_bernsteinEllipse (hρ_inv_lt.trans_le hw1) hlt)
  set u : ℂ := w⁻¹
  have hu_pos : 0 < ‖u‖ := by simp [u, norm_pos_iff.mp (hρ0.trans_le hw_ge)]
  have hu_le : ‖u‖ ≤ ρ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hρ0 hw_ge
  let M : ℝ := sSup (logPotential μ '' bernsteinEllipseBoundary ρ)
  have hB_bdd := bddAbove_image_logPotential_boundary hμ hρ
  rcases eq_or_lt_of_le hu_le with hu_eq | hu_lt
  · have hnw : ‖w‖ = ρ := by simpa [u, norm_inv] using congr_arg Inv.inv hu_eq
    exact le_csSup hB_bdd ⟨joukowsky w, joukowsky_mem_bernsteinEllipseBoundary hnw, rfl⟩
  let q : ℂ → ℝ → ℝ := fun v t ↦ Real.log 2 - Real.log ‖v ^ 2 - 2 * (t : ℂ) * v + 1‖
  have hquad_ne (v : ℂ) (hv : ‖v‖ < 1) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      v ^ 2 - 2 * (t : ℂ) * v + 1 ≠ 0 := by
    intro h0; have hv_ne : v ≠ 0 := by rintro rfl; norm_num at h0
    have hJv : joukowsky v = (t : ℂ) := by
      rw [joukowsky_def]; field_simp [hv_ne]; linear_combination h0
    obtain ⟨ξ, hξ, hJξ⟩ : joukowsky v ∈ joukowsky '' sphere (0 : ℂ) 1 := by
      rw [image_joukowsky_sphere_one]; exact ⟨t, ht, hJv.symm⟩
    have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    rcases (joukowsky_eq_joukowsky_iff (norm_pos_iff.mp (by linarith)) hv_ne).mp hJξ with rfl | hi
    · linarith
    · have hnorm1 : ‖ξ‖ * ‖v‖ = 1 := by rw [← norm_mul, hi, norm_one]
      rw [hξ1, one_mul] at hnorm1; linarith
  have hpot_eq (v : ℂ) (hv0 : 0 < ‖v‖) (hv1 : ‖v‖ < 1) :
      logPotential μ (joukowsky v⁻¹) = Real.log ‖v‖ + ∫ t : ℝ, q v t ∂μ := by
    have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
    have hnot : joukowsky v⁻¹ ∉ ofReal '' Icc (-1 : ℝ) 1 := by
      rintro ⟨t, ht, heq⟩
      have h0 := congr_arg (fun c ↦ 2 * v * c) ((joukowsky_inv v).symm.trans heq.symm)
      rw [joukowsky_def] at h0; field_simp [hv_ne] at h0
      exact hquad_ne v hv1 t ht (by linear_combination h0)
    have hint := integrable_neg_log_norm_sub_of_notMem_Icc hμ hnot
    have hae : ∀ᵐ t : ℝ ∂μ, -Real.log ‖joukowsky v⁻¹ - (t : ℂ)‖ = Real.log ‖v‖ + q v t := by
      filter_upwards [MeasureTheory.ae_mem_Icc_of_compl_eq_zero hμ] with t ht
      have hfac : joukowsky v⁻¹ - (t : ℂ) = (v ^ 2 - 2 * (t : ℂ) * v + 1) / (2 * v) := by
        rw [joukowsky_inv, joukowsky_def]; field_simp [hv_ne]; ring
      dsimp only [q]; rw [hfac, norm_div, norm_mul, norm_ofNat,
        Real.log_div (norm_pos_iff.mpr (hquad_ne v hv1 t ht)).ne' (mul_pos two_pos hv0).ne',
        Real.log_mul two_ne_zero hv0.ne']; ring
    have hint2 : Integrable (fun t : ℝ ↦ q v t) μ :=
      ((hint.congr hae).sub (integrable_const (Real.log ‖v‖))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
    rw [logPotential_def, integral_congr_ae hae,
      integral_add (integrable_const _) hint2, integral_const]; simp
  have hcircle_avg (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      Real.circleAverage (poissonKernel 0 u • fun ξ : ℂ ↦ q ξ t) 0 ρ⁻¹ = q u t :=
    ((InnerProductSpace.harmonicOnNhd_const _).sub fun ξ hξ ↦
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 - 2 * (t : ℂ) * z + 1) ξ
        ).harmonicAt_log_norm (hquad_ne ξ ((mem_closedBall_zero_iff.mp hξ).trans_lt hρ_inv_lt) t ht)
      ).circleAverage_poissonKernel_smul (by simpa using hu_lt)
  have hpk_pos (θ : ℝ) : 0 ≤ poissonKernel 0 u (circleMap 0 ρ⁻¹ θ) := by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hρ_inv_pos]
    exact div_nonneg (by nlinarith [hu_lt, norm_nonneg u]) (sq_nonneg _)
  have hpk_cont : Continuous (fun θ : ℝ ↦ poissonKernel 0 u (circleMap 0 ρ⁻¹ θ)) := by
    have hne (θ : ℝ) : ‖circleMap 0 ρ⁻¹ θ - u‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        have : ‖u‖ = ρ⁻¹ := by rw [← h, norm_circleMap_zero, abs_of_pos hρ_inv_pos]
        linarith))
    simp only [poissonKernel_def, sub_zero]; fun_prop (disch := exact hne)
  have hpk_avg : Real.circleAverage (poissonKernel 0 u) 0 ρ⁻¹ = 1 := by
    have h1 := (InnerProductSpace.harmonicOnNhd_const (1 : ℝ) (s := closedBall (0 : ℂ) ρ⁻¹)
      ).circleAverage_poissonKernel_smul (by simpa using hu_lt : u ∈ ball (0 : ℂ) ρ⁻¹)
    rwa [show (poissonKernel 0 u • fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel 0 u by ext; simp] at h1
  let F : ℝ → ℝ → ℝ := fun θ t ↦ poissonKernel 0 u (circleMap 0 ρ⁻¹ θ) * q (circleMap 0 ρ⁻¹ θ) t
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-1 : ℝ) 1) := by
    refine (hpk_cont.comp continuous_fst).continuousOn.mul
      (continuousOn_const.sub fun ⟨θ, t⟩ ⟨_, ht⟩ ↦ ?_)
    exact ((ContinuousAt.norm (by fun_prop) : ContinuousAt
      (fun p : ℝ × ℝ ↦ ‖(circleMap 0 ρ⁻¹ p.1) ^ 2 - 2 * (p.2 : ℂ) * circleMap 0 ρ⁻¹ p.1 + 1‖)
      (θ, t)).log (norm_ne_zero_iff.mpr (hquad_ne (circleMap 0 ρ⁻¹ θ)
        (by rw [norm_circleMap_zero, abs_of_pos hρ_inv_pos]; exact hρ_inv_lt) t ht))
      ).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmeas : Measurable (Function.uncurry (fun t θ ↦ F θ t)) := by
    simp only [Function.uncurry_def, F, q, poissonKernel_def, sub_zero]; fun_prop
  have hprod_int : Integrable (Function.uncurry (fun t θ ↦ F θ t))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    have hae_mem : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))),
        p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
      filter_upwards [MeasureTheory.ae_mem_Icc_of_compl_eq_zero hμ] with t ht
      filter_upwards [ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦ Ioc_subset_Icc_self h]
        with θ hθ using ⟨ht, hθ⟩
    filter_upwards [hae_mem] with p hp using hC (p.2, p.1) ⟨hp.2, hp.1⟩
  have hbound_θ (θ : ℝ) : ∫ t : ℝ, q (circleMap 0 ρ⁻¹ θ) t ∂μ ≤ M - Real.log ρ⁻¹ := by
    have hnc : ‖circleMap 0 ρ⁻¹ θ‖ = ρ⁻¹ := by rw [norm_circleMap_zero, abs_of_pos hρ_inv_pos]
    have h1 := hpot_eq (circleMap 0 ρ⁻¹ θ) (hnc.symm ▸ hρ_inv_pos) (hnc.symm ▸ hρ_inv_lt)
    rw [hnc] at h1
    linarith [le_csSup hB_bdd ⟨_, joukowsky_mem_bernsteinEllipseBoundary
      (w := (circleMap 0 ρ⁻¹ θ)⁻¹) (by rw [norm_inv, hnc, inv_inv]), rfl⟩]
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ poissonKernel 0 u (circleMap 0 ρ⁻¹ θ) * ∫ t : ℝ, q (circleMap 0 ρ⁻¹ θ) t ∂μ)
      volume 0 (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact hprod_int.integral_prod_right.congr
      (Eventually.of_forall fun θ ↦ by simp only [Function.uncurry_def, F, integral_const_mul])
  have hmain_int : ∫ t : ℝ, q u t ∂μ ≤ M - Real.log ρ⁻¹ := by
    have hrew : ∀ᵐ t : ℝ ∂μ, q u t = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), F θ t := by
      filter_upwards [MeasureTheory.ae_mem_Icc_of_compl_eq_zero hμ] with t ht
      simpa [Real.circleAverage, smul_eq_mul, F] using (hcircle_avg t ht).symm
    calc ∫ t : ℝ, q u t ∂μ
        = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            poissonKernel 0 u (circleMap 0 ρ⁻¹ θ) * ∫ t : ℝ, q (circleMap 0 ρ⁻¹ θ) t ∂μ := by
          rw [integral_congr_ae hrew, integral_const_mul]; congr 1
          simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
          rw [integral_integral_swap hprod_int]
          exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [F, integral_const_mul]
      _ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            poissonKernel 0 u (circleMap 0 ρ⁻¹ θ) * (M - Real.log ρ⁻¹) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity) hint_lhs
            ((hpk_cont.mul continuous_const).intervalIntegrable (μ := volume) 0 (2 * π))
            fun θ _ ↦ mul_le_mul_of_nonneg_left (hbound_θ θ) (hpk_pos θ)) (by positivity)
      _ = Real.circleAverage (poissonKernel 0 u) 0 ρ⁻¹ * (M - Real.log ρ⁻¹) := by
          rw [intervalIntegral.integral_mul_const, Real.circleAverage, smul_eq_mul, mul_assoc]
      _ = M - Real.log ρ⁻¹ := by rw [hpk_avg, one_mul]
  have hzu := hpot_eq u hu_pos (hu_lt.trans hρ_inv_lt)
  rw [show u⁻¹ = w by simp [u]] at hzu; linarith [Real.log_le_log hu_pos hu_lt.le]

/-- **Maximum-principle containment**: $\sup_{\partial \mathcal{E}_\rho} U^\mu < U^\mu(p_*) \implies
p_* \in \mathcal{E}_\rho$. -/
theorem mem_bernsteinEllipse_of_sup_logPotential_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) {ρ : ℝ} (hρ : 1 < ρ) {pStar : ℂ}
    (hlt : sSup (logPotential μ '' bernsteinEllipseBoundary ρ) < logPotential μ pStar) :
    pStar ∈ bernsteinEllipse ρ := by
  by_contra hnot
  exact absurd (logPotential_le_sSup_boundary_of_notMem_bernsteinEllipse hμ hρ hnot) hlt.not_ge

/-- **Weak-`*` exponential convergence rate for Banach-valued Lagrange interpolation**. -/
theorem limsup_norm_sub_banachLagrangeInterpolant_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ : ℝ} (hρ : 1 < ρ)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    {p : ∀ r : ℕ, Fin (r + 1) → ℝ} {μ : ProbabilityMeasure ℝ}
    (hp_inj : ∀ r, Function.Injective (p r)) (hp_Icc : ∀ r i, p r i ∈ Icc (-1 : ℝ) 1)
    (htend : Tendsto (fun r ↦ empiricalMeasureOfFintype (p r)) atTop (𝓝 μ))
    (hμ : (μ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0) {pStar : ℂ} (hpStar : pStar ∈ bernsteinEllipse ρ)
    (hnoatom : ∀ᵐ t : ℝ ∂(μ : Measure ℝ), pStar ≠ (t : ℂ))
    (hint : Integrable (fun t : ℝ ↦ -Real.log ‖pStar - (t : ℂ)‖) (μ : Measure ℝ)) :
    limsup (fun r : ℕ ↦ ‖f pStar - banachLagrangeInterpolant (p r) f pStar‖ ^
        (((r + 1 : ℕ) : ℝ)⁻¹)) atTop ≤ Real.exp (-(logPotential (μ : Measure ℝ) pStar -
      sSup (logPotential (μ : Measure ℝ) '' bernsteinEllipseBoundary ρ))) := by
  let U : ℂ → ℝ := logPotential (μ : Measure ℝ)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hbound_ρ' (ρ' : ℝ) (hρ' : 1 < ρ') (hlt : ρ' < ρ) (hpStar' : pStar ∈ bernsteinEllipse ρ') :
      limsup (fun r : ℕ ↦ ‖f pStar - banachLagrangeInterpolant (p r) f pStar‖ ^
          (((r + 1 : ℕ) : ℝ)⁻¹)) atTop ≤
        Real.exp (-(U pStar - sSup (U '' bernsteinEllipseBoundary ρ'))) := by
    have hρ'0 : 0 < ρ' := zero_lt_one.trans hρ'
    have hB'_disj := disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ'
    set M' : ℝ := sSup (U '' bernsteinEllipseBoundary ρ')
    obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : ℂ) ρ').exists_bound_of_continuousOn
      (continuousOn_joukowsky_cauchyKernel hρ' hlt hf hpStar').norm
    set C : ℝ := max 1 C₀
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hC_ge (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ') :
        ‖((joukowsky w - pStar)⁻¹ * deriv joukowsky w) • f (joukowsky w)‖ ≤ C := by
      have h1 := hC₀ w hw; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_right _ _)
    have hcobdd_L : IsCoboundedUnder (· ≤ ·) atTop
        (fun r : ℕ ↦ ‖f pStar - banachLagrangeInterpolant (p r) f pStar‖ ^
          (((r + 1 : ℕ) : ℝ)⁻¹)) :=
      isCoboundedUnder_le_of_le atTop fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hnod_bdd : IsBoundedUnder (· ≤ ·) atTop
        (fun r : ℕ ↦ ‖nodalPoly (p r) pStar‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)) := by
      refine ⟨‖pStar‖ + 2, eventually_map.mpr (Eventually.of_forall fun r ↦ ?_)⟩
      have hr_pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
      have hprod : ‖nodalPoly (p r) pStar‖ ≤ (‖pStar‖ + 2) ^ (r + 1) := by
        rw [nodalPoly_def, norm_prod]
        calc ∏ i : Fin (r + 1), ‖pStar - (p r i : ℂ)‖
            ≤ ∏ _i : Fin (r + 1), (‖pStar‖ + 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
                have hpi : ‖(p r i : ℂ)‖ ≤ 1 := by
                  rw [norm_real, Real.norm_eq_abs]; exact abs_le.mpr (hp_Icc r i)
                linarith [norm_sub_le pStar (p r i : ℂ)]
          _ = (‖pStar‖ + 2) ^ (r + 1) := by simp
      exact (Real.rpow_le_rpow (norm_nonneg _) hprod (inv_nonneg.mpr hr_pos.le)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ hr_pos.ne', Real.rpow_one])
    have hρC_tend : Tendsto (fun r : ℕ ↦ (ρ' * C) ^ (((r + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hcomp := ((Real.continuousAt_const_rpow (mul_pos hρ'0 hC_pos).ne').tendsto).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      rwa [Real.rpow_zero] at hcomp
    let g_t : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (M' + t) * (Real.exp (-U pStar) + t)
    have hlim_t : Tendsto g_t (𝓝[>] 0) (𝓝 (Real.exp (-(U pStar - M')))) := by
      rw [show Real.exp (-(U pStar - M')) = g_t 0 by
        simp only [g_t, add_zero, one_mul, ← Real.exp_add]; congr 1; ring]
      exact (by fun_prop : Continuous g_t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim_t ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hunif := tendstoUniformlyOn_norm_nodalPoly_rpow_inv hp_Icc htend hμ
      (isCompact_bernsteinEllipseBoundary hρ'0) hB'_disj
    have hev_lo : ∀ᶠ r : ℕ in atTop, ∀ z ∈ bernsteinEllipseBoundary ρ',
        Real.exp (-(M' + t)) ≤ ‖nodalPoly (p r) z‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _
        (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith : -(M' + t) < -M')))] with r hr z hz
      have hdist := hr z hz; rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2, Real.exp_le_exp.mpr
        (neg_le_neg (le_csSup (bddAbove_image_logPotential_boundary hμ hρ') ⟨z, hz, rfl⟩))]
    have hev_c : ∀ᶠ r : ℕ in atTop, (ρ' * C) ^ (((r + 1 : ℕ) : ℝ)⁻¹) ≤ 1 + t := by
      filter_upwards [Metric.tendsto_nhds.mp hρC_tend t ht_pos] with r hr
      rw [Real.dist_eq] at hr; linarith [(abs_lt.mp hr).2]
    have hev_nod := (eventually_lt_add_pos_of_limsup_le hnod_bdd
      (limsup_norm_nodalPoly_rpow_inv_le hp_Icc htend hμ hnoatom hint) ht_pos).mono fun _ h ↦ h.le
    refine limsup_le_of_le hcobdd_L ?_
    filter_upwards [hev_lo, hev_c, hev_nod] with r hr hc hnod
    have hr_pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have hnorm_ci : ‖f pStar - banachLagrangeInterpolant (p r) f pStar‖ ≤
        (ρ' * C) * Real.exp ((M' + t) * (r + 1 : ℕ)) * ‖nodalPoly (p r) pStar‖ := by
      rw [sub_banachLagrangeInterpolant_eq_circleIntegral hρ' hlt hf (hp_inj r) (hp_Icc r)
        hpStar', norm_smul, norm_inv, norm_mul, norm_mul, norm_ofNat, norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
      have hbd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ') :
          ‖((nodalPoly (p r) pStar / nodalPoly (p r) (joukowsky w)) *
            (joukowsky w - pStar)⁻¹ * deriv joukowsky w) • f (joukowsky w)‖ ≤
            Real.exp ((M' + t) * (r + 1 : ℕ)) * ‖nodalPoly (p r) pStar‖ * C := by
        have hwB : joukowsky w ∈ bernsteinEllipseBoundary ρ' := ⟨w, hw, rfl⟩
        have hnod_pos : 0 < ‖nodalPoly (p r) (joukowsky w)‖ :=
          norm_pos_iff.mpr (nodalPoly_ne_zero_of_forall_ne fun i heq ↦
            Set.disjoint_left.mp hB'_disj hwB ⟨p r i, hp_Icc r i, heq.symm⟩)
        have hpow := Real.rpow_le_rpow (Real.exp_pos _).le (hr (joukowsky w) hwB) hr_pos.le
        rw [← Real.rpow_mul hnod_pos.le, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one,
          ← Real.exp_mul, show -(M' + t) * (r + 1 : ℕ) = -((M' + t) * (r + 1 : ℕ)) by ring] at hpow
        have hinv_le : ‖nodalPoly (p r) (joukowsky w)‖⁻¹ ≤ Real.exp ((M' + t) * (r + 1 : ℕ)) :=
          (inv_anti₀ (Real.exp_pos _) hpow).trans_eq (by rw [← Real.exp_neg, neg_neg])
        rw [show ((nodalPoly (p r) pStar / nodalPoly (p r) (joukowsky w)) *
            (joukowsky w - pStar)⁻¹ * deriv joukowsky w) • f (joukowsky w) =
            (nodalPoly (p r) pStar / nodalPoly (p r) (joukowsky w)) •
              (((joukowsky w - pStar)⁻¹ * deriv joukowsky w) • f (joukowsky w)) by
              rw [smul_smul]; congr 1; ring,
          norm_smul, norm_div, div_eq_mul_inv]
        calc ‖nodalPoly (p r) pStar‖ * ‖nodalPoly (p r) (joukowsky w)‖⁻¹ * _
            ≤ ‖nodalPoly (p r) pStar‖ * Real.exp ((M' + t) * (r + 1 : ℕ)) * C := by
              gcongr; exact hC_ge w hw
          _ = Real.exp ((M' + t) * (r + 1 : ℕ)) * ‖nodalPoly (p r) pStar‖ * C := by ring
      calc (2 * π)⁻¹ * ‖∮ w in C(0, ρ'), _‖
          ≤ (2 * π)⁻¹ * (2 * π * ρ' *
              (Real.exp ((M' + t) * (r + 1 : ℕ)) * ‖nodalPoly (p r) pStar‖ * C)) :=
            mul_le_mul_of_nonneg_left
              (circleIntegral.norm_integral_le_of_norm_le_const hρ'0.le hbd) (by positivity)
        _ = (ρ' * C) * Real.exp ((M' + t) * (r + 1 : ℕ)) * ‖nodalPoly (p r) pStar‖ := by
            field_simp [Real.pi_pos.ne']
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_ci (inv_nonneg.mpr hr_pos.le)
    rw [Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
      show (M' + t) * ↑(r + 1) * (↑(r + 1))⁻¹ = M' + t by field_simp [hr_pos.ne']] at hrpow
    refine hrpow.trans ?_; dsimp only [g_t, U]
    have : 0 ≤ (ρ' * C) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg (by positivity) _
    gcongr
  obtain ⟨wStar, hwStar_ge, hwStar_lt, rfl⟩ := exists_one_le_norm_lt_joukowsky_eq hρ hpStar
  let M : ℝ := sSup (U '' bernsteinEllipseBoundary ρ)
  let h_ε : ℝ → ℝ := fun ε ↦ Real.exp (-(U (joukowsky wStar) - (M + ε)))
  have hlim_ε : Tendsto h_ε (𝓝[>] 0) (𝓝 (Real.exp (-(U (joukowsky wStar) - M)))) := by
    simpa [h_ε] using ((by fun_prop : Continuous h_ε).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim_ε ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε_mem
  have hε : 0 < ε := hε_mem
  let ρ₀ : ℝ := max ((1 + ρ) / 2) ((‖wStar‖ + ρ) / 2)
  have hρ₀_gt1 : 1 < ρ₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρ₀_lt : ρ₀ < ρ := max_lt (by linarith) (by linarith)
  have hU_J_cont : ContinuousOn (fun w : ℂ ↦ U (joukowsky w))
      (closedBall (0 : ℂ) ρ \ ball (0 : ℂ) ρ₀) := by
    refine (continuousOn_logPotential_compl_Icc hμ).comp
      (differentiableOn_joukowsky ?_).continuousOn fun w ⟨_, h2⟩ ↦ ?_
    · intro h0; simp only [Set.mem_sdiff, mem_ball, dist_self, not_lt] at h0; linarith
    · simp only [mem_ball, dist_zero_right, not_lt] at h2
      exact Set.disjoint_left.mp
        (disjoint_bernsteinEllipseBoundary_ofReal_Icc (hρ₀_gt1.trans_le h2))
        (joukowsky_mem_bernsteinEllipseBoundary rfl)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall (0 : ℂ) ρ).diff isOpen_ball).uniformContinuousOn_of_continuous
      hU_J_cont) ε hε
  let ρ' : ℝ := max ρ₀ (ρ - δ / 2)
  have hρ'_ge0 : ρ₀ ≤ ρ' := le_max_left _ _
  have hρ'_gt1 : 1 < ρ' := hρ₀_gt1.trans_le hρ'_ge0
  have hρ'_lt : ρ' < ρ := max_lt hρ₀_lt (by linarith)
  have hwStar_in' : joukowsky wStar ∈ bernsteinEllipse ρ' :=
    joukowsky_mem_bernsteinEllipse ((inv_lt_one_of_one_lt₀ hρ'_gt1).trans_le hwStar_ge)
      ((lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans_le hρ'_ge0)
  have hM'_le : sSup (U '' bernsteinEllipseBoundary ρ') ≤ M + ε := by
    refine csSup_le ((nonempty_bernsteinEllipseBoundary (zero_lt_one.trans hρ'_gt1)).image _) ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hnw : ‖w‖ = ρ' := mem_sphere_zero_iff_norm.mp hw
    let w' : ℂ := ((ρ / ρ' : ℝ) : ℂ) * w
    have hnw' : ‖w'‖ = ρ := by
      simp only [w', norm_mul, norm_real, Real.norm_eq_abs, hnw,
        abs_of_pos (div_pos hρ0 (zero_lt_one.trans hρ'_gt1))]
      field_simp [(zero_lt_one.trans hρ'_gt1).ne']
    have hdist_ww' : dist w w' < δ := by
      rw [dist_eq_norm, show w - w' = ((1 - ρ / ρ' : ℝ) : ℂ) * w by dsimp [w']; push_cast; ring,
        norm_mul, norm_real, Real.norm_eq_abs, hnw,
        abs_of_neg (sub_neg.mpr ((one_lt_div (zero_lt_one.trans hρ'_gt1)).mpr hρ'_lt)),
        show -(1 - ρ / ρ') * ρ' = ρ - ρ' by field_simp [(zero_lt_one.trans hρ'_gt1).ne']; ring]
      linarith [le_max_right ρ₀ (ρ - δ / 2)]
    have hclose := hδ_unif w ⟨by simp [hnw, hρ'_lt.le], by simp [hnw, hρ'_ge0]⟩
      w' ⟨by simp [hnw'], by simp [hnw', hρ₀_lt.le]⟩ hdist_ww'
    rw [Real.dist_eq] at hclose
    linarith [le_csSup (bddAbove_image_logPotential_boundary hμ hρ)
      ⟨joukowsky w', joukowsky_mem_bernsteinEllipseBoundary hnw', rfl⟩, (abs_lt.mp hclose).2]
  exact (hbound_ρ' ρ' hρ'_gt1 hρ'_lt hwStar_in').trans (Real.exp_le_exp.mpr (by linarith))

end Complex
