/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceGeneralDuality

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Regularity of Divergence Extensions and $L^1(P)$ Lower Semicontinuity

This module supplies the convex-analytic and topological regularity ingredients needed to pass from
bounded-loss duality to general-space strong duality on $L^1(P)$ and Orlicz spaces $L^\psi(P)$:

* `ProbabilityTheory.convex_epigraph_fDivExtension` and
  `ProbabilityTheory.lowerSemicontinuous_fDivExtension`: epigraph convexity and lower
  semicontinuity of the canonical `ℝ → EReal` divergence extension `ProbabilityTheory.fDivExtension`
  for any convex generator $f : (0, \infty) \to \mathbb{R}$.
* `ProbabilityTheory.convex_epigraph_ereal_add_linear`,
  `ProbabilityTheory.lowerSemicontinuous_ereal_add_linear`, and
  `ProbabilityTheory.fDivDensityBall_add_linear`: invariance of convexity, lower semicontinuity,
  and the Radon--Nikodym ball `ProbabilityTheory.fDivDensityBall` under affine probability shifts
  $\phi(z) \mapsto \phi(z) + a (z - 1)$.
* `ProbabilityTheory.lowerSemicontinuous_l1FDivRisk`: lower semicontinuity of
  `ProbabilityTheory.l1FDivRisk P φ δ` on `Lp ℝ 1 P` for $\delta > 0$ whenever $1$ lies in the
  interior of $\mathrm{dom}(\phi)$ (`∃ z₁ < 1, φ z₁ ≠ ⊤` and `∃ z₂ > 1, φ z₂ ≠ ⊤`), proved via
  subgradient normalization at $1$, Markov tail bounds, perspective compactness, and Fatou's lemma.

## Main declarations

* `ProbabilityTheory.convex_epigraph_fDivExtension`
* `ProbabilityTheory.lowerSemicontinuous_fDivExtension`
* `ProbabilityTheory.convex_epigraph_ereal_add_linear`
* `ProbabilityTheory.lowerSemicontinuous_ereal_add_linear`
* `ProbabilityTheory.fDivDensityBall_add_linear`
* `ProbabilityTheory.lowerSemicontinuous_l1FDivRisk`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Convexity and lower semicontinuity of `fDivExtension` -/

section FDivExtensionRegularity

/-- Epigraph convexity of `ProbabilityTheory.fDivExtension f` whenever `f` is convex on `(0, ∞)`. -/
theorem convex_epigraph_fDivExtension {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Convex ℝ {p : ℝ × ℝ | fDivExtension f p.1 ≤ (p.2 : EReal)} := by
  have hcont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  have hbot : ∀ z, fDivExtension f z ≠ ⊥ := fDivExtension_ne_bot hf
  have hbot0 : fDivAtZero f ≠ ⊥ := fDivExtension_zero f ▸ hbot 0
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  change fDivExtension f (a * x₁ + b * x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  change fDivExtension f x₁ ≤ (y₁ : EReal) at h₁
  change fDivExtension f x₂ ≤ (y₂ : EReal) at h₂
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using h₂
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using h₁
  have hx₁_nn : 0 ≤ x₁ := by
    by_contra hlt
    rw [fDivExtension_of_neg f (not_le.mp hlt)] at h₁
    exact EReal.coe_ne_top y₁ (top_le_iff.mp h₁)
  have hx₂_nn : 0 ≤ x₂ := by
    by_contra hlt
    rw [fDivExtension_of_neg f (not_le.mp hlt)] at h₂
    exact EReal.coe_ne_top y₂ (top_le_iff.mp h₂)
  rcases hx₁_nn.eq_or_lt with rfl | hx₁_pos <;> rcases hx₂_nn.eq_or_lt with rfl | hx₂_pos
  · simp only [mul_zero, add_zero, fDivExtension_zero] at h₁ h₂ ⊢
    set r := (fDivAtZero f).toReal
    have htop : fDivAtZero f ≠ ⊤ := (h₁.trans_lt (EReal.coe_lt_top y₁)).ne
    have hr : fDivAtZero f = (r : EReal) := (EReal.coe_toReal htop hbot0).symm
    rw [hr, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have ha_mul : a * r ≤ a * y₁ := mul_le_mul_of_nonneg_left h₁ ha
    have hb_mul : b * r ≤ b * y₂ := mul_le_mul_of_nonneg_left h₂ hb
    have hsum : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [mul_zero, zero_add, fDivExtension_of_pos f (mul_pos hb_pos hx₂_pos),
      EReal.coe_le_coe_iff]
    rw [fDivExtension_zero] at h₁
    rw [fDivExtension_of_pos f hx₂_pos, EReal.coe_le_coe_iff] at h₂
    set r₀ := (fDivAtZero f).toReal
    have htop₀ : fDivAtZero f ≠ ⊤ := (h₁.trans_lt (EReal.coe_lt_top y₁)).ne
    have hr₀ : fDivAtZero f = (r₀ : EReal) := (EReal.coe_toReal htop₀ hbot0).symm
    rw [hr₀, EReal.coe_le_coe_iff] at h₁
    have htend0 : Tendsto f (𝓝[>] 0) (𝓝 r₀) :=
      EReal.tendsto_coe.mp (hr₀ ▸ tendsto_fDivAtZero hf)
    have htend_lhs : Tendsto (fun t ↦ f (a * t + b * x₂)) (𝓝[>] 0) (𝓝 (f (b * x₂))) := by
      have hc : ContinuousAt f (b * x₂) :=
        hcont.continuousAt (isOpen_Ioi.mem_nhds (mul_pos hb_pos hx₂_pos))
      have hlin : Continuous (fun t : ℝ ↦ a * t + b * x₂) := by fun_prop
      have hl : Tendsto (fun t : ℝ ↦ a * t + b * x₂) (𝓝[>] 0) (𝓝 (b * x₂)) := by
        simpa using (hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp hl
    have htend_rhs : Tendsto (fun t ↦ a * f t + b * f x₂) (𝓝[>] 0) (𝓝 (a * r₀ + b * f x₂)) :=
      (htend0.const_mul a).add tendsto_const_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (a * t + b * x₂) ≤ a * f t + b * f x₂ :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa only [smul_eq_mul] using hf.2 ht hx₂_pos ha_pos.le hb_pos.le hab
    exact (le_of_tendsto_of_tendsto htend_lhs htend_rhs hev).trans (by nlinarith)
  · rw [mul_zero, add_zero, fDivExtension_of_pos f (mul_pos ha_pos hx₁_pos),
      EReal.coe_le_coe_iff]
    rw [fDivExtension_of_pos f hx₁_pos, EReal.coe_le_coe_iff] at h₁
    rw [fDivExtension_zero] at h₂
    set r₀ := (fDivAtZero f).toReal
    have htop₀ : fDivAtZero f ≠ ⊤ := (h₂.trans_lt (EReal.coe_lt_top y₂)).ne
    have hr₀ : fDivAtZero f = (r₀ : EReal) := (EReal.coe_toReal htop₀ hbot0).symm
    rw [hr₀, EReal.coe_le_coe_iff] at h₂
    have htend0 : Tendsto f (𝓝[>] 0) (𝓝 r₀) :=
      EReal.tendsto_coe.mp (hr₀ ▸ tendsto_fDivAtZero hf)
    have htend_lhs : Tendsto (fun t ↦ f (a * x₁ + b * t)) (𝓝[>] 0) (𝓝 (f (a * x₁))) := by
      have hc : ContinuousAt f (a * x₁) :=
        hcont.continuousAt (isOpen_Ioi.mem_nhds (mul_pos ha_pos hx₁_pos))
      have hlin : Continuous (fun t : ℝ ↦ a * x₁ + b * t) := by fun_prop
      have hl : Tendsto (fun t : ℝ ↦ a * x₁ + b * t) (𝓝[>] 0) (𝓝 (a * x₁)) := by
        simpa using (hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp hl
    have htend_rhs : Tendsto (fun t ↦ a * f x₁ + b * f t) (𝓝[>] 0) (𝓝 (a * f x₁ + b * r₀)) :=
      tendsto_const_nhds.add (htend0.const_mul b)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (a * x₁ + b * t) ≤ a * f x₁ + b * f t :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa only [smul_eq_mul] using hf.2 hx₁_pos ht ha_pos.le hb_pos.le hab
    exact (le_of_tendsto_of_tendsto htend_lhs htend_rhs hev).trans (by nlinarith)
  · rw [fDivExtension_of_pos f (by positivity), EReal.coe_le_coe_iff]
    rw [fDivExtension_of_pos f hx₁_pos, EReal.coe_le_coe_iff] at h₁
    rw [fDivExtension_of_pos f hx₂_pos, EReal.coe_le_coe_iff] at h₂
    have hcv := hf.2 hx₁_pos hx₂_pos ha_pos.le hb_pos.le hab
    simp only [smul_eq_mul] at hcv
    exact hcv.trans (by nlinarith)

/-- Lower semicontinuity of `ProbabilityTheory.fDivExtension f` whenever `f` is convex on
`(0, ∞)`. -/
theorem lowerSemicontinuous_fDivExtension {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    LowerSemicontinuous (fDivExtension f) := by
  have hcont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  intro x y hy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    rw [fDivExtension_of_neg f hz]
    exact lt_of_lt_of_eq hy (fDivExtension_of_neg f hx)
  · rw [fDivExtension_zero] at hy
    have hev := (tendsto_fDivAtZero hf).eventually (Ioi_mem_nhds hy)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    filter_upwards [isOpen_Iio.mem_nhds hε_pos] with z hz
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · rw [fDivExtension_of_neg f hz_neg]
      exact hy.trans_le le_top
    · simpa only [fDivExtension_zero] using hy
    · rw [fDivExtension_of_pos f hz_pos]
      have hdist : dist z 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]; exact hz
      exact hε hdist hz_pos
  · have hc : ContinuousAt (fun z : ℝ ↦ (f z : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp
        (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
    rw [fDivExtension_of_pos f hx] at hy
    filter_upwards [isOpen_Ioi.mem_nhds hx, hc.eventually (Ioi_mem_nhds hy)] with z hz1 hz2
    simpa only [fDivExtension_of_pos f hz1] using hz2

end FDivExtensionRegularity

/-! ### Affine shifts and $L^1(P)$ lower semicontinuity -/

section L1LowerSemicontinuity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Epigraph convexity is preserved by adding a probability-zero linear shift `a * (z - 1)`. -/
theorem convex_epigraph_ereal_add_linear {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) (a : ℝ) :
    Convex ℝ {p : ℝ × ℝ | φ p.1 + ((a * (p.1 - 1) : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have heq :
      {p : ℝ × ℝ | φ p.1 + ((a * (p.1 - 1) : ℝ) : EReal) ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | φ p.1 + (((LinearMap.mul ℝ ℝ) p.1 a + (-a) : ℝ) : EReal) ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, LinearMap.mul_apply']
    rw [show p.1 * a + -a = a * (p.1 - 1) by ring]
  rw [heq]
  exact (TauCeti.convex_epigraph_add_affine_iff (LinearMap.mul ℝ ℝ) a (-a)).mpr hconv

/-- Lower semicontinuity is preserved by adding a continuous affine shift `a * (z - 1)`. -/
theorem lowerSemicontinuous_ereal_add_linear {φ : ℝ → EReal}
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (a : ℝ) :
    LowerSemicontinuous (fun z ↦ φ z + ((a * (z - 1) : ℝ) : EReal)) := by
  intro x y hy
  induction y with
  | bot =>
    exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr
      (EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩)
  | top => exact False.elim (not_lt_of_ge le_top hy)
  | coe r =>
    have hy' : ((r - a * (x - 1) : ℝ) : EReal) < φ x := by
      have hy0 : ((r - a * (x - 1) : ℝ) : EReal) + ((a * (x - 1) : ℝ) : EReal) <
          φ x + ((a * (x - 1) : ℝ) : EReal) := by
        simpa only [← EReal.coe_add, sub_add_cancel] using hy
      exact (EReal.add_lt_add_iff_coe_right (a * (x - 1))).mp hy0
    obtain ⟨s, hs_gt, hs_lt⟩ :
        ∃ s : ℝ, r - a * (x - 1) < s ∧ (s : EReal) < φ x := by
      induction hfx : φ x with
      | bot => exact absurd hfx (hbot x)
      | top => exact ⟨r - a * (x - 1) + 1, lt_add_one _, EReal.coe_lt_top _⟩
      | coe u =>
        rw [hfx, EReal.coe_lt_coe_iff] at hy'
        exact ⟨(r - a * (x - 1) + u) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hc : Continuous (fun z : ℝ ↦ r - a * (z - 1)) := by fun_prop
    filter_upwards [hlsc x s hs_lt, hc.continuousAt.eventually (gt_mem_nhds hs_gt)] with z hz1 hz2
    have hlt := (EReal.coe_lt_coe_iff.mpr hz2).trans hz1
    have hadd := (EReal.add_lt_add_iff_coe_right (a * (z - 1))).mpr hlt
    rwa [← EReal.coe_add, sub_add_cancel] at hadd

/-- Invariance of `ProbabilityTheory.fDivDensityBall P φ δ` under affine probability shifts
`φ(z) + a * (z - 1)` when `φ` never takes `⊥`. -/
theorem fDivDensityBall_add_linear (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : ℝ → EReal) (hbot : ∀ z, φ z ≠ ⊥) (a δ : ℝ) :
    fDivDensityBall P (fun z ↦ φ z + ((a * (z - 1) : ℝ) : EReal)) δ =
      fDivDensityBall P φ δ := by
  ext Z
  simp only [mem_fDivDensityBall_iff]
  have hstep : ∀ (ψ : ℝ → EReal), (∀ z, ψ z ≠ ⊥) →
      ∀ c : ℝ, ∀ Z : Ω → ℝ, Integrable Z P → (∀ᵐ ω ∂P, 0 ≤ Z ω) → ∫ ω, Z ω ∂P = 1 →
      (∀ᵐ ω ∂P, ψ (Z ω) ≠ ⊤) → Integrable (fun ω ↦ (ψ (Z ω)).toReal) P →
      ∫ ω, (ψ (Z ω)).toReal ∂P ≤ δ →
      (∀ᵐ ω ∂P, ψ (Z ω) + ((c * (Z ω - 1) : ℝ) : EReal) ≠ ⊤) ∧
      Integrable (fun ω ↦ (ψ (Z ω) + ((c * (Z ω - 1) : ℝ) : EReal)).toReal) P ∧
      ∫ ω, (ψ (Z ω) + ((c * (Z ω - 1) : ℝ) : EReal)).toReal ∂P ≤ δ := by
    intro ψ hψ_bot c Z hZ_int _ hZ_one hψ_top hψ_int hψ_le
    have htop' : ∀ᵐ ω ∂P, ψ (Z ω) + ((c * (Z ω - 1) : ℝ) : EReal) ≠ ⊤ := by
      filter_upwards [hψ_top] with ω hω
      exact EReal.add_ne_top hω (EReal.coe_ne_top _)
    have hc_int : Integrable (fun ω ↦ c * (Z ω - 1)) P :=
      (hZ_int.sub (integrable_const 1)).const_mul c
    have hc_eq : ∫ ω, c * (Z ω - 1) ∂P = 0 := by
      rw [integral_const_mul, integral_sub hZ_int (integrable_const 1), hZ_one, integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
    have hae_eq : (fun ω ↦ (ψ (Z ω) + ((c * (Z ω - 1) : ℝ) : EReal)).toReal) =ᵐ[P]
        fun ω ↦ (ψ (Z ω)).toReal + c * (Z ω - 1) := by
      filter_upwards [hψ_top] with ω hω
      have hc_eq' := (EReal.coe_toReal hω (hψ_bot _)).symm
      nth_rw 1 [hc_eq']
      rw [← EReal.coe_add, EReal.toReal_coe]
    refine ⟨htop', (hψ_int.add hc_int).congr hae_eq.symm, ?_⟩
    rw [integral_congr_ae hae_eq, integral_add hψ_int hc_int, hc_eq, add_zero]
    exact hψ_le
  constructor
  · rintro ⟨hZ_int, hZ_nn, hZ_one, hφ_top, hφ_int, hφ_le⟩
    have hbot' : ∀ z, φ z + ((a * (z - 1) : ℝ) : EReal) ≠ ⊥ := fun z ↦
      EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
    obtain ⟨h1, h2, h3⟩ := hstep _ hbot' (-a) Z hZ_int hZ_nn hZ_one hφ_top hφ_int hφ_le
    have hrewrite : ∀ ω, (φ (Z ω) + ((a * (Z ω - 1) : ℝ) : EReal)) +
        (((-a) * (Z ω - 1) : ℝ) : EReal) = φ (Z ω) := fun ω ↦ by
      rw [add_assoc, ← EReal.coe_add,
        show a * (Z ω - 1) + -a * (Z ω - 1) = 0 by ring, EReal.coe_zero, add_zero]
    simp_rw [hrewrite] at h1 h2 h3
    exact ⟨hZ_int, hZ_nn, hZ_one, h1, h2, h3⟩
  · rintro ⟨hZ_int, hZ_nn, hZ_one, hφ_top, hφ_int, hφ_le⟩
    obtain ⟨h1, h2, h3⟩ := hstep φ hbot a Z hZ_int hZ_nn hZ_one hφ_top hφ_int hφ_le
    exact ⟨hZ_int, hZ_nn, hZ_one, h1, h2, h3⟩

private lemma divPerspective_le_liminf (φ : ℝ → EReal) {tStar yStar : ℝ} {t y : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 tStar)) (hy : Tendsto y atTop (𝓝 yStar)) :
    divPerspective φ tStar yStar ≤ liminf (fun k ↦ divPerspective φ (t k) (y k)) atTop := by
  by_contra! hlt
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
  have hpt : Tendsto (fun k ↦ (t k, y k)) atTop (𝓝 (tStar, yStar)) := ht.prodMk_nhds hy
  have hev : ∀ᶠ k in atTop, c < divPerspective φ (t k) (y k) :=
    hpt.eventually (lowerSemicontinuous_divPerspective φ (tStar, yStar) c hc₂)
  exact not_le_of_gt hc₁ (le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.le))

private lemma l1_norm_eq_integral_abs {P : Measure Ω} (g : Lp ℝ 1 P) :
    ‖g‖ = ∫ ω, |(g : Ω → ℝ) ω| ∂P := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards with ω
  exact Real.norm_eq_abs _

private lemma l1_sub_norm_eq {P : Measure Ω} (g f : Lp ℝ 1 P) :
    ‖g - f‖ = ∫ ω, |(g : Ω → ℝ) ω - (f : Ω → ℝ) ω| ∂P := by
  rw [l1_norm_eq_integral_abs]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g f] with ω hω
  rw [hω, Pi.sub_apply]

private lemma l1_tail_integral_bounds {P : Measure Ω} {u : ℕ → Lp ℝ 1 P} {f : Lp ℝ 1 P}
    (hu_lim : Tendsto u atTop (𝓝 f)) :
    ∃ N : ℕ, ∀ n ≥ N, |∫ ω, u n ω ∂P - ∫ ω, f ω ∂P| ≤ 1 ∧
      ∫ ω, |u n ω| ∂P ≤ ∫ ω, |f ω| ∂P + 1 := by
  have htend_norm : Tendsto (fun n ↦ ‖u n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_norm) 1 zero_lt_one
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt1 : ‖u n - f‖ < 1 := by simpa [Real.dist_eq] using hN n hn
  have hdiff_eq := l1_sub_norm_eq (u n) f
  have hint_diff : |∫ ω, u n ω ∂P - ∫ ω, f ω ∂P| ≤ 1 := by
    rw [← integral_sub (L1.integrable_coeFn (u n)) (L1.integrable_coeFn f)]
    calc |∫ ω, (u n ω - f ω) ∂P| ≤ ∫ ω, |u n ω - f ω| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ (u n : Ω → ℝ) ω - (f : Ω → ℝ) ω)
      _ = ‖u n - f‖ := hdiff_eq.symm
      _ ≤ 1 := hlt1.le
  have hint_abs : ∫ ω, |u n ω| ∂P ≤ ∫ ω, |f ω| ∂P + 1 := by
    have hle_pt : ∀ ω, |u n ω| ≤ |f ω| + |u n ω - f ω| := fun ω ↦ by
      have := abs_add_le (f ω) (u n ω - f ω)
      simpa only [add_sub_cancel] using this
    calc ∫ ω, |u n ω| ∂P ≤ ∫ ω, (|f ω| + |u n ω - f ω|) ∂P :=
          integral_mono (L1.integrable_coeFn (u n)).abs
            ((L1.integrable_coeFn f).abs.add
              ((L1.integrable_coeFn (u n)).sub (L1.integrable_coeFn f)).abs) hle_pt
      _ = ∫ ω, |f ω| ∂P + ∫ ω, |u n ω - f ω| ∂P :=
          integral_add (L1.integrable_coeFn f).abs
            ((L1.integrable_coeFn (u n)).sub (L1.integrable_coeFn f)).abs
      _ = ∫ ω, |f ω| ∂P + ‖u n - f‖ := by rw [hdiff_eq]
      _ ≤ ∫ ω, |f ω| ∂P + 1 := by linarith
  exact ⟨hint_diff, hint_abs⟩

private lemma l1_tendsto_integral_of_tendsto {P : Measure Ω} {w : ℕ → Lp ℝ 1 P} {f : Lp ℝ 1 P}
    (hw : Tendsto w atTop (𝓝 f)) :
    Tendsto (fun k ↦ ∫ ω, w k ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
  rw [Metric.tendsto_atTop]
  have hnorm_lim := tendsto_iff_norm_sub_tendsto_zero.mp hw
  intro η hη
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hnorm_lim) η hη
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (L1.integrable_coeFn (w k)) (L1.integrable_coeFn f)]
  have hdiff := l1_sub_norm_eq (w k) f
  calc |∫ ω, (w k ω - f ω) ∂P| ≤ ∫ ω, |w k ω - f ω| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ (w k : Ω → ℝ) ω - (f : Ω → ℝ) ω)
    _ = ‖w k - f‖ := hdiff.symm
    _ < η := by simpa [Real.dist_eq] using hK k hk

private lemma l1FDivRisk_fatou_conclusion {P : Measure Ω}
    {φ₀ : ℝ → EReal} (hbot₀ : ∀ z, φ₀ z ≠ ⊥) (hnn₀ : ∀ z, 0 ≤ φ₀ z)
    {δ r ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {v : ℕ → Lp ℝ 1 P} {f : Lp ℝ 1 P} (hv_lim : Tendsto v atTop (𝓝 f))
    {tv μv : ℕ → ℝ} (htv_pos : ∀ k, 0 < tv k)
    (hobj_lt : ∀ k, fDivRiskObj P φ₀ δ (v k) (tv k) (μv k) < ((r + ε / 2 : ℝ) : EReal))
    {tStar mStar : ℝ} (htStar_nn : 0 ≤ tStar)
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (ht_lim : Tendsto (fun k ↦ tv (ns k)) atTop (𝓝 tStar))
    (hm_lim : Tendsto (fun k ↦ tv (ns k) * μv (ns k)) atTop (𝓝 mStar))
    (hae_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (v (ns k) : Ω → ℝ) ω) atTop (𝓝 (f ω))) :
    fDivRisk P φ₀ δ f ≤ ((r + ε : ℝ) : EReal) := by
  set mv : ℕ → ℝ := fun k ↦ tv k * μv k
  have hint_lim : Tendsto (fun k ↦ ∫ ω, v (ns k) ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) :=
    l1_tendsto_integral_of_tendsto (hv_lim.comp hns_mono.tendsto_atTop)
  have hpersp_eq (k : ℕ) :
      ((ENNReal.ofReal (tv k) * ∫⁻ ω, divConjugateExcess φ₀ (v k ω / tv k - μv k) ∂P : ℝ≥0∞) :
        EReal) = ((∫⁻ ω, divPerspective φ₀ (tv k) (v k ω - mv k) ∂P : ℝ≥0∞) : EReal) := by
    have hm : AEMeasurable (fun ω ↦ divConjugateExcess φ₀ (v k ω / tv k - μv k)) P :=
      (measurable_divConjugateExcess φ₀).comp_aemeasurable
        (((Lp.aestronglyMeasurable (v k)).aemeasurable.div_const (tv k)).sub_const (μv k))
    rw [← lintegral_const_mul'' _ hm]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    have hid : v k ω / tv k - μv k = (v k ω - mv k) / tv k := by
      dsimp only [mv]; field_simp [(htv_pos k).ne']
    rw [hid, ← divPerspective_eq_mul_divConjugateExcess hbot₀ (htv_pos k)]
  have hlsc_ae : ∀ᵐ ω ∂P, divPerspective φ₀ tStar (f ω - mStar) ≤
      liminf (fun k ↦ divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k))) atTop := by
    filter_upwards [hae_conv] with ω hω
    exact divPerspective_le_liminf φ₀ ht_lim (hω.sub hm_lim)
  have hmeas_persp (k : ℕ) :
      AEMeasurable (fun ω ↦ divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k))) P := by
    have heq : (fun ω ↦ divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k))) =
        fun ω ↦ ENNReal.ofReal (tv (ns k)) *
          divConjugateExcess φ₀ (v (ns k) ω / tv (ns k) - μv (ns k)) := by
      ext ω
      have hid : v (ns k) ω / tv (ns k) - μv (ns k) = (v (ns k) ω - mv (ns k)) / tv (ns k) := by
        dsimp only [mv]; field_simp [(htv_pos (ns k)).ne']
      rw [hid, ← divPerspective_eq_mul_divConjugateExcess hbot₀ (htv_pos (ns k))]
    rw [heq]
    exact ((measurable_divConjugateExcess φ₀).comp_aemeasurable
      (((Lp.aestronglyMeasurable (v (ns k))).aemeasurable.div_const _).sub_const _)).const_mul _
  have hbound_k (k : ℕ) :
      ∫⁻ ω, divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k)) ∂P ≤
        ENNReal.ofReal (r + ε / 2 - ∫ ω, v (ns k) ω ∂P - tv (ns k) * δ) := by
    have h0 := hobj_lt (ns k)
    rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn (v (ns k))), hpersp_eq (ns k)] at h0
    set L := ∫⁻ ω, divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k)) ∂P
    by_cases hL : L = ⊤
    · rw [hL, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h0
      exact absurd h0 (not_lt_of_ge le_top)
    · rw [← EReal.coe_ennreal_toReal hL, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h0
      rw [← ENNReal.ofReal_toReal hL]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlim_rhs : Tendsto
      (fun k ↦ ENNReal.ofReal (r + ε / 2 - ∫ ω, v (ns k) ω ∂P - tv (ns k) * δ))
      atTop (𝓝 (ENNReal.ofReal (r + ε / 2 - ∫ ω, f ω ∂P - tStar * δ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.sub hint_lim).sub (ht_lim.mul_const δ))
  have hfatou : ∫⁻ ω, divPerspective φ₀ tStar (f ω - mStar) ∂P ≤
      ENNReal.ofReal (r + ε / 2 - ∫ ω, f ω ∂P - tStar * δ) :=
    calc ∫⁻ ω, divPerspective φ₀ tStar (f ω - mStar) ∂P
        ≤ ∫⁻ ω, liminf (fun k ↦ divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k)))
            atTop ∂P := lintegral_mono_ae hlsc_ae
      _ ≤ liminf (fun k ↦ ∫⁻ ω, divPerspective φ₀ (tv (ns k)) (v (ns k) ω - mv (ns k)) ∂P)
            atTop := lintegral_liminf_le' hmeas_persp
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (r + ε / 2 - ∫ ω, v (ns k) ω ∂P - tv (ns k) * δ))
            atTop := liminf_le_liminf (Eventually.of_forall hbound_k)
              (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal (r + ε / 2 - ∫ ω, f ω ∂P - tStar * δ) := hlim_rhs.liminf_eq
  have h_ineq_lim : ∫ ω, f ω ∂P + tStar * δ ≤ r + ε / 2 := by
    have h_all : ∀ k, ∫ ω, v (ns k) ω ∂P + tv (ns k) * δ ≤ r + ε / 2 := fun k ↦ by
      have h0 := hobj_lt (ns k)
      rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn (v (ns k)))] at h0
      have hle := (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt h0
      rw [EReal.coe_lt_coe_iff] at hle
      exact hle.le
    exact le_of_tendsto (hint_lim.add (ht_lim.mul_const δ)) (Eventually.of_forall h_all)
  rcases htStar_nn.eq_or_lt with rfl | htStar_pos
  · set t₁ := min 1 (ε / (4 * (δ + 1)))
    have ht₁ : 0 < t₁ := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht₁δ : t₁ * δ < ε / 2 := by
      have hle : t₁ ≤ ε / (4 * (δ + 1)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right hle hδ.le
      have h2 : ε / (4 * (δ + 1)) * δ ≤ ε / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      linarith
    refine (fDivRisk_le_obj P φ₀ δ f ht₁ (mStar / t₁)).trans ?_
    rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn f)]
    have hpersp1 :
        ENNReal.ofReal t₁ * ∫⁻ ω, divConjugateExcess φ₀ (f ω / t₁ - mStar / t₁) ∂P ≤
          ∫⁻ ω, divPerspective φ₀ 0 (f ω - mStar) ∂P := by
      have hm : AEMeasurable (fun ω ↦ divConjugateExcess φ₀ (f ω / t₁ - mStar / t₁)) P :=
        (measurable_divConjugateExcess φ₀).comp_aemeasurable
          (((Lp.aestronglyMeasurable f).aemeasurable.div_const t₁).sub_const _)
      rw [← lintegral_const_mul'' _ hm]
      refine lintegral_mono fun ω ↦ ?_
      have hid : f ω / t₁ - mStar / t₁ = (f ω - mStar) / t₁ := by ring
      rw [hid, ← divPerspective_eq_mul_divConjugateExcess hbot₀ ht₁]
      exact divPerspective_antitone_fst hnn₀ ht₁.le _
    have hfin_rhs : ∫⁻ ω, divPerspective φ₀ 0 (f ω - mStar) ∂P ≤
        ENNReal.ofReal (r + ε / 2 - ∫ ω, f ω ∂P) := by
      simpa using hfatou
    have hle_tot := hpersp1.trans hfin_rhs
    have hreal_nn : 0 ≤ r + ε / 2 - ∫ ω, f ω ∂P := by linarith
    have hadd := add_le_add (le_refl ((∫ ω, f ω ∂P + t₁ * δ : ℝ) : EReal))
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_tot)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hreal_nn, ← EReal.coe_add] at hadd
    exact hadd.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  · refine (fDivRisk_le_obj P φ₀ δ f htStar_pos (mStar / tStar)).trans ?_
    rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn f)]
    have hpersp_eq' :
        ENNReal.ofReal tStar *
          ∫⁻ ω, divConjugateExcess φ₀ (f ω / tStar - mStar / tStar) ∂P =
            ∫⁻ ω, divPerspective φ₀ tStar (f ω - mStar) ∂P := by
      have hm : AEMeasurable
          (fun ω ↦ divConjugateExcess φ₀ (f ω / tStar - mStar / tStar)) P :=
        (measurable_divConjugateExcess φ₀).comp_aemeasurable
          (((Lp.aestronglyMeasurable f).aemeasurable.div_const tStar).sub_const _)
      rw [← lintegral_const_mul'' _ hm]
      refine lintegral_congr fun ω ↦ ?_
      have hid : f ω / tStar - mStar / tStar = (f ω - mStar) / tStar := by ring
      rw [hid, ← divPerspective_eq_mul_divConjugateExcess hbot₀ htStar_pos]
    rw [hpersp_eq']
    have hadd := add_le_add (le_refl ((∫ ω, f ω ∂P + tStar * δ : ℝ) : EReal))
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfatou)
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_add] at hadd
    exact hadd.trans (EReal.coe_le_coe_iff.mpr (by linarith))

/-- **Lower semicontinuity of `l1FDivRisk` on `Lp ℝ 1 P`**: when `δ > 0` and `1` lies in the
interior of the effective domain of `φ` (`∃ z₁ < 1, φ z₁ ≠ ⊤` and `∃ z₂ > 1, φ z₂ ≠ ⊤`), the
extended-real risk functional `l1FDivRisk P φ δ : Lp ℝ 1 P → EReal` is lower semicontinuous. -/
theorem lowerSemicontinuous_l1FDivRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    LowerSemicontinuous (l1FDivRisk P φ δ) := by
  obtain ⟨a, ha⟩ := exists_subgrad_one_of_interior hconv hbot h1 hz₁ hz₂
  let φ₀ : ℝ → EReal := fun z ↦ φ z + (((-a) * (z - 1) : ℝ) : EReal)
  have hφ₀_eq : l1FDivRisk P φ δ = l1FDivRisk P φ₀ δ := by
    ext f
    simp only [l1FDivRisk_apply]
    exact (fDivRisk_add_linear_eq P φ (-a) δ f).symm
  rw [hφ₀_eq]
  have hbot₀ : ∀ z, φ₀ z ≠ ⊥ := fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
  have hnn₀ : ∀ z, 0 ≤ φ₀ z := fun z ↦ by
    induction hfz : φ z with
    | bot => exact absurd hfz (hbot z)
    | top =>
      dsimp only [φ₀]
      rw [hfz, EReal.top_add_coe]
      exact le_top
    | coe r =>
      have hle := ha z
      rw [hfz, EReal.coe_le_coe_iff] at hle
      dsimp only [φ₀]
      rw [hfz, ← EReal.coe_add, EReal.coe_nonneg]
      linarith
  rcases hz₁ with ⟨z₁, hz₁_lt, hz₁_top⟩
  rcases hz₂ with ⟨z₂, hz₂_gt, hz₂_top⟩
  have hz₁₀_top : φ₀ z₁ ≠ ⊤ := EReal.add_ne_top hz₁_top (EReal.coe_ne_top _)
  have hz₂₀_top : φ₀ z₂ ≠ ⊤ := EReal.add_ne_top hz₂_top (EReal.coe_ne_top _)
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu_mem hu_lim
  change l1FDivRisk P φ₀ δ f ≤ y
  induction y with
  | bot =>
    exfalso
    have h0 : fDivRisk P φ₀ δ (u 0) ≤ ⊥ := by
      simpa only [Set.mem_preimage, Set.mem_Iic, l1FDivRisk_apply] using hu_mem 0
    exact fDivRisk_ne_bot P φ₀ hδ.le (u 0) (le_antisymm h0 bot_le)
  | top => exact le_top
  | coe r =>
    have hle_eps : ∀ ε : ℝ, 0 < ε → fDivRisk P φ₀ δ f ≤ ((r + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨N, hN⟩ := l1_tail_integral_bounds hu_lim
      set v : ℕ → Lp ℝ 1 P := fun k ↦ u (k + N)
      have hv_lim : Tendsto v atTop (𝓝 f) := hu_lim.comp (tendsto_add_atTop_nat N)
      have hobj_lt : ∀ k : ℕ, ∃ (t : {t : ℝ // 0 < t}) (μ : ℝ),
          fDivRiskObj P φ₀ δ (v k) t.val μ < ((r + ε / 2 : ℝ) : EReal) := by
        intro k
        have hmem : fDivRisk P φ₀ δ (v k) ≤ (r : EReal) := by
          simpa only [Set.mem_preimage, Set.mem_Iic, l1FDivRisk_apply] using hu_mem (k + N)
        have hlt : fDivRisk P φ₀ δ (v k) < ((r + ε / 2 : ℝ) : EReal) :=
          hmem.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [fDivRisk_def] at hlt
        obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
        obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp ht
        exact ⟨t, μ, hμ⟩
      choose tv₀ μv hobj_lt_spec using hobj_lt
      set tv : ℕ → ℝ := fun k ↦ (tv₀ k).val
      set mv : ℕ → ℝ := fun k ↦ tv k * μv k
      have htv_pos : ∀ k, 0 < tv k := fun k ↦ (tv₀ k).property
      have hpersp_eq (k : ℕ) :
          ((ENNReal.ofReal (tv k) * ∫⁻ ω, divConjugateExcess φ₀ (v k ω / tv k - μv k) ∂P : ℝ≥0∞) :
            EReal) = ((∫⁻ ω, divPerspective φ₀ (tv k) (v k ω - mv k) ∂P : ℝ≥0∞) : EReal) := by
        have hm : AEMeasurable (fun ω ↦ divConjugateExcess φ₀ (v k ω / tv k - μv k)) P :=
          (measurable_divConjugateExcess φ₀).comp_aemeasurable
            (((Lp.aestronglyMeasurable (v k)).aemeasurable.div_const (tv k)).sub_const (μv k))
        rw [← lintegral_const_mul'' _ hm]
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        have hid : v k ω / tv k - μv k = (v k ω - mv k) / tv k := by
          dsimp only [mv]; field_simp [(htv_pos k).ne']
        rw [hid, ← divPerspective_eq_mul_divConjugateExcess hbot₀ (htv_pos k)]
      set B_real := r + ε / 2 - ∫ ω, f ω ∂P + 1
      have hB_pos : 0 < B_real := by
        have h0 := hobj_lt_spec 0
        rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn (v 0))] at h0
        have hlt_real : ∫ ω, v 0 ω ∂P + tv 0 * δ < r + ε / 2 := by
          have h1' := (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt h0
          exact EReal.coe_lt_coe_iff.mp h1'
        have hm0 : 0 ≤ tv 0 * δ := mul_nonneg (htv_pos 0).le hδ.le
        have hdiff : |∫ ω, v 0 ω ∂P - ∫ ω, f ω ∂P| ≤ 1 := (hN (0 + N) (Nat.le_add_left N 0)).1
        dsimp only [B_real]
        linarith [(abs_le.mp hdiff).1]
      set M_t := B_real / δ
      have htv_le : ∀ k, tv k ≤ M_t := fun k ↦ by
        have h0 := hobj_lt_spec k
        rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn (v k))] at h0
        have hle := EReal.coe_lt_coe_iff.mp
          ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt h0)
        have hdiff := (abs_le.mp (hN (k + N) (Nat.le_add_left N k)).1).1
        dsimp only [M_t, B_real]
        rw [le_div_iff₀ hδ]
        linarith
      have hlint_le (k : ℕ) :
          ∫⁻ ω, divPerspective φ₀ (tv k) (v k ω - mv k) ∂P ≤ ENNReal.ofReal B_real := by
        have h0 := hobj_lt_spec k
        rw [fDivRiskObj_of_integrable φ₀ δ (L1.integrable_coeFn (v k)), hpersp_eq k] at h0
        set L := ∫⁻ ω, divPerspective φ₀ (tv k) (v k ω - mv k) ∂P
        by_cases hL : L = ⊤
        · rw [hL, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h0
          exact absurd h0 (not_lt_of_ge le_top)
        · rw [← EReal.coe_ennreal_toReal hL, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h0
          have hdiff := (abs_le.mp (hN (k + N) (Nat.le_add_left N k)).1).1
          have hm := mul_nonneg (htv_pos k).le hδ.le
          rw [← ENNReal.ofReal_toReal hL]
          exact ENNReal.ofReal_le_ofReal (by dsimp [B_real]; linarith)
      set R := 2 * (∫ ω, |f ω| ∂P + 2)
      have hf_abs_nn : 0 ≤ ∫ ω, |(f : Ω → ℝ) ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg (f ω)
      have hR_pos : 0 < R := by dsimp [R]; linarith
      have hmarkov (k : ℕ) : (1 / 2 : ℝ) ≤ P.real {ω | |v k ω| < R} := by
        have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
          (ae_of_all _ fun ω ↦ abs_nonneg (v k ω)) (L1.integrable_coeFn (v k)).abs R
        have hint := (hN (k + N) (Nat.le_add_left N k)).2
        have hle_half : P.real {ω | R ≤ |v k ω|} ≤ 1 / 2 := by
          have : R * P.real {ω | R ≤ |v k ω|} ≤ R * (1 / 2) := by
            calc R * P.real {ω | R ≤ |v k ω|} ≤ ∫ ω, |v k ω| ∂P := hmk
              _ ≤ ∫ ω, |f ω| ∂P + 1 := hint
              _ ≤ R * (1 / 2) := by dsimp [R]; linarith
          exact le_of_mul_le_mul_left this hR_pos
        have hmeas_ge : MeasurableSet {ω | R ≤ |v k ω|} :=
          measurableSet_le measurable_const (Lp.stronglyMeasurable (v k)).measurable.norm
        have hunion : {ω | |v k ω| < R} ∪ {ω | R ≤ |v k ω|} = Set.univ := by
          ext ω
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact lt_or_ge _ _
        have hdisj : Disjoint {ω | |v k ω| < R} {ω | R ≤ |v k ω|} :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦ not_le.mpr (Set.mem_ofPred_eq.mp h1) h2
        have hsum : P.real {ω | |v k ω| < R} + P.real {ω | R ≤ |v k ω|} = 1 := by
          rw [← measureReal_union hdisj hmeas_ge, hunion, probReal_univ]
        linarith
      set m_hi := (2 * B_real + (1 - z₁) * R + M_t * (φ₀ z₁).toReal) / (1 - z₁)
      set m_lo := -((2 * B_real + (z₂ - 1) * R + M_t * (φ₀ z₂).toReal) / (z₂ - 1))
      have hz₁_pos : 0 < 1 - z₁ := sub_pos.mpr hz₁_lt
      have hz₂_pos : 0 < z₂ - 1 := sub_pos.mpr hz₂_gt
      have hset_int (k : ℕ) {C : ℝ} (hC_pt : ∀ ω ∈ {ω | |v k ω| < R},
          ENNReal.ofReal C ≤ divPerspective φ₀ (tv k) (v k ω - mv k)) :
          C ≤ 2 * B_real := by
        have hset : ENNReal.ofReal C * ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal B_real := by
          calc ENNReal.ofReal C * ENNReal.ofReal (1 / 2)
              ≤ ENNReal.ofReal C * P {ω | |v k ω| < R} := by
                gcongr
                rw [← ofReal_measureReal]
                exact ENNReal.ofReal_le_ofReal (hmarkov k)
            _ = ∫⁻ _ in {ω | |v k ω| < R}, ENNReal.ofReal C ∂P := by
                rw [setLIntegral_const, mul_comm]
            _ ≤ ∫⁻ ω in {ω | |v k ω| < R}, divPerspective φ₀ (tv k) (v k ω - mv k) ∂P :=
                setLIntegral_mono' (measurableSet_lt
                  (Lp.stronglyMeasurable (v k)).measurable.norm measurable_const) hC_pt
            _ ≤ ∫⁻ ω, divPerspective φ₀ (tv k) (v k ω - mv k) ∂P := setLIntegral_le_lintegral _ _
            _ ≤ ENNReal.ofReal B_real := hlint_le k
        rw [← ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_le_ofReal_iff hB_pos.le] at hset
        linarith
      have hmv_ub (k : ℕ) : mv k ≤ m_hi := by
        set C := (1 - z₁) * mv k - (1 - z₁) * R - M_t * (φ₀ z₁).toReal
        have hC := hset_int k (C := C) fun ω hω ↦ by
          have hz₁_ne : ¬ (φ₀ z₁ = ⊤ ∨ φ₀ z₁ = ⊥) := fun h ↦ h.elim hz₁₀_top (hbot₀ z₁)
          refine le_iSup_of_le z₁ ?_
          simp only [hz₁_ne, ↓reduceIte]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht_mul := mul_le_mul_of_nonneg_right (htv_le k) (EReal.toReal_nonneg (hnn₀ z₁))
          have hv_mul := mul_le_mul_of_nonneg_left (abs_lt.mp hω).2.le hz₁_pos.le
          dsimp [C]; linarith
        dsimp [m_hi, C] at hC ⊢; rw [le_div_iff₀ hz₁_pos]; linarith
      have hmv_lb (k : ℕ) : m_lo ≤ mv k := by
        set C := (z₂ - 1) * (-mv k) - (z₂ - 1) * R - M_t * (φ₀ z₂).toReal
        have hC := hset_int k (C := C) fun ω hω ↦ by
          have hz₂_ne : ¬ (φ₀ z₂ = ⊤ ∨ φ₀ z₂ = ⊥) := fun h ↦ h.elim hz₂₀_top (hbot₀ z₂)
          refine le_iSup_of_le z₂ ?_
          simp only [hz₂_ne, ↓reduceIte]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht_mul := mul_le_mul_of_nonneg_right (htv_le k) (EReal.toReal_nonneg (hnn₀ z₂))
          have hv_mul := mul_le_mul_of_nonneg_left (abs_lt.mp hω).1.le hz₂_pos.le
          dsimp [C]; linarith
        dsimp [m_lo, C] at hC ⊢; rw [neg_le, le_div_iff₀ hz₂_pos]; linarith
      have hK : IsCompact (Set.Icc (0 : ℝ) M_t ×ˢ Set.Icc m_lo m_hi) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨⟨tStar, mStar⟩, htStar_mem, ns₁, hns₁_mono, htns₁⟩ := hK.tendsto_subseq
        (x := fun k ↦ (tv k, mv k)) fun k ↦ ⟨⟨(htv_pos k).le, htv_le k⟩, ⟨hmv_lb k, hmv_ub k⟩⟩
      have hv_meas : TendstoInMeasure P (fun k ↦ ((v (ns₁ k) : Lp ℝ 1 P) : Ω → ℝ)) atTop
          (f : Ω → ℝ) :=
        tendstoInMeasure_of_tendsto_Lp (hv_lim.comp hns₁_mono.tendsto_atTop)
      obtain ⟨ns₂, hns₂_mono, hae_conv⟩ := hv_meas.exists_seq_tendsto_ae
      set ns := ns₁ ∘ ns₂
      have hns_mono : StrictMono ns := hns₁_mono.comp hns₂_mono
      have ht_lim : Tendsto (fun k ↦ tv (ns k)) atTop (𝓝 tStar) :=
        (continuous_fst.continuousAt.tendsto.comp htns₁).comp hns₂_mono.tendsto_atTop
      have hm_lim : Tendsto (fun k ↦ mv (ns k)) atTop (𝓝 mStar) :=
        (continuous_snd.continuousAt.tendsto.comp htns₁).comp hns₂_mono.tendsto_atTop
      exact l1FDivRisk_fatou_conclusion hbot₀ hnn₀ hδ hε hv_lim htv_pos hobj_lt_spec
        htStar_mem.1.1 hns_mono ht_lim hm_lim hae_conv
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    induction c with
    | bot => exact False.elim (not_lt_of_ge bot_le hc)
    | top => exact le_top
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at hc
      rw [l1FDivRisk_apply]
      exact (hle_eps (s - r) (sub_pos.mpr hc)).trans_eq (by rw [add_sub_cancel])

end L1LowerSemicontinuity

end ProbabilityTheory
