/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extended-Real Integration and Normal Integrands

This module develops extended-real Lebesgue integration for `EReal`-valued functions bounded below
by an integrable real function, together with Rockafellar–Wets normal integrands having closed,
Effros-measurable epigraphs.

## Main declarations

- Extended-real integration: `MeasureTheory.erealIntegral`, `MeasureTheory.erealIntegral_def`,
  `MeasureTheory.erealIntegralOn`, `MeasureTheory.erealIntegralOn_def`,
  `MeasureTheory.erealIntegralOn_univ`, `MeasureTheory.erealIntegralOn_empty`,
  `MeasureTheory.erealIntegral_zero_measure`, `MeasureTheory.erealIntegral_congr_ae`,
  `MeasureTheory.erealIntegralOn_congr_ae`, `MeasureTheory.erealIntegral_coe_eq_integral`,
  `MeasureTheory.erealIntegralOn_coe_eq_setIntegral`, `MeasureTheory.erealIntegral_nonneg`,
  `MeasureTheory.erealIntegral_mono_ae`, `MeasureTheory.erealIntegral_mono_ae_of_integrable_le`,
  `MeasureTheory.erealIntegral_eq_integral_add_lintegral`,
  `MeasureTheory.erealIntegralOn_eq_setIntegral_add_lintegral`.
- Epigraph lower semicontinuity: `LowerSemicontinuous.sub_continuous`,
  `LowerSemicontinuous.isClosed_epi`.
- Normal integrands: `MeasureTheory.IsERealNormalIntegrand`,
  `MeasureTheory.isERealNormalIntegrand_def`, `MeasureTheory.isERealNormalIntegrand_iff`,
  `MeasureTheory.IsERealNormalIntegrand.lowerSemicontinuous`,
  `MeasureTheory.IsERealNormalIntegrand.isEffrosMeasurable_epi`,
  `MeasureTheory.IsERealNormalIntegrand.isClosed_epi`,
  `MeasureTheory.IsERealNormalIntegrand.measurableSet_graph_epi`,
  `MeasureTheory.IsERealNormalIntegrand.measurable_uncurry`,
  `MeasureTheory.isERealNormalIntegrand_of_continuous_of_measurable`,
  `MeasureTheory.IsERealNormalIntegrand.sub_const`,
  `MeasureTheory.IsERealNormalIntegrand.measurable_sub_measurable`.

## References

* Pedro Pérez-Aros, Manuel Torres-Valdebenito, Emilio Vilches, *Galerkin-like Method for
  Integro-Differential Inclusions with applications to Volterra Sweeping processes*,
  arXiv:2306.07821 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Part 1: Epigraph and subtraction helpers for `EReal`-valued lower semicontinuous maps -/

namespace LowerSemicontinuous

/-- Subtracting a continuous real-valued function from a lower semicontinuous `EReal`-valued map
preserves lower semicontinuity. -/
theorem sub_continuous {α : Type*} [TopologicalSpace α] {f : α → EReal} {g : α → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x - (g x : EReal)) := by
  intro x z hz
  cases z using EReal.rec with
  | top => exact absurd hz not_top_lt
  | bot =>
    have hx_bot : ⊥ < f x := by
      by_contra h
      have hfx : f x = ⊥ := le_bot_iff.1 (not_lt.1 h)
      simp [hfx] at hz
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < f x := by
      cases hx : f x using EReal.rec with
      | bot => exact absurd hx hx_bot.ne'
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
      | coe u => exact ⟨u - 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    filter_upwards [hf x (r : EReal) hr] with x' hx'
    have hgt : ⊥ < f x' := (EReal.bot_lt_coe r).trans hx'
    cases hx'_val : f x' using EReal.rec with
    | bot => exact absurd hx'_val hgt.ne'
    | top => simp
    | coe u => simp only [← EReal.coe_sub]; exact EReal.bot_lt_coe _
  | coe r =>
    have hr_lt : ((r + g x : ℝ) : EReal) < f x := by
      simpa only [EReal.coe_add, add_comm] using
        (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hz
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ((r + g x + 2 * δ : ℝ) : EReal) < f x := by
      cases hfx : f x using EReal.rec with
      | bot => exact absurd (hfx ▸ hr_lt) not_lt_bot
      | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
      | coe u =>
        rw [hfx, EReal.coe_lt_coe_iff] at hr_lt
        exact ⟨(u - (r + g x)) / 3, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hnb : ∀ᶠ x' in 𝓝 x, g x' < g x + δ :=
      hg.continuousAt.eventually (Iio_mem_nhds (by linarith : g x < g x + δ))
    filter_upwards [hf x _ hδ_lt, hnb] with x' hx1 hx2
    refine (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 ?_
    have hadd : ((r + g x' : ℝ) : EReal) < ((r + g x + 2 * δ : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    simpa only [EReal.coe_add] using hadd.trans hx1

/-- A lower semicontinuous function $f : Z \to [-\infty, \infty]$ has closed epigraph in
$Z \times \mathbb{R}$. -/
theorem isClosed_epi {Z : Type*} [TopologicalSpace Z] {f : Z → EReal}
    (hf : LowerSemicontinuous f) : IsClosed {p : Z × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : Z × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : Z × ℝ | f p.1 - (p.2 : EReal) ≤ 0} := by
    ext p; simp only [Set.mem_ofPred_eq, EReal.sub_nonpos]
  rw [heq]
  exact ((hf.comp continuous_fst).sub_continuous continuous_snd).isClosed_preimage 0

end LowerSemicontinuous

namespace MeasureTheory

/-! ### Part 2: Extended-real integration -/

section ERealIntegral

variable {T : Type*} [MeasurableSpace T]

/-- The **extended-real Lebesgue integral** $\int_T f \, d\mu \in [-\infty, \infty]$ of a function
$f : T \to [-\infty, \infty]$, defined as $\int_T f^+ \, d\mu - \int_T f^- \, d\mu$. -/
@[expose] def erealIntegral (μ : Measure T) (f : T → EReal) : EReal :=
  ((∫⁻ t, (f t).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ t, (-f t).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `MeasureTheory.erealIntegral`. -/
lemma erealIntegral_def (μ : Measure T) (f : T → EReal) :
    erealIntegral μ f =
      ((∫⁻ t, (f t).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ t, (-f t).toENNReal ∂μ : ℝ≥0∞) : EReal) := rfl

/-- The extended-real Lebesgue integral of $f : T \to [-\infty, \infty]$ restricted to $s$. -/
@[expose] def erealIntegralOn (μ : Measure T) (s : Set T) (f : T → EReal) : EReal :=
  erealIntegral (μ.restrict s) f

/-- Definitional unfolding of `MeasureTheory.erealIntegralOn`. -/
lemma erealIntegralOn_def (μ : Measure T) (s : Set T) (f : T → EReal) :
    erealIntegralOn μ s f = erealIntegral (μ.restrict s) f := rfl

/-- Over `Set.univ`, `erealIntegralOn` coincides with `erealIntegral`. -/
@[simp, grind =]
lemma erealIntegralOn_univ (μ : Measure T) (f : T → EReal) :
    erealIntegralOn μ Set.univ f = erealIntegral μ f := by simp [erealIntegralOn]

/-- Over the empty set, `erealIntegralOn` equals `0`. -/
@[simp, grind =]
lemma erealIntegralOn_empty (μ : Measure T) (f : T → EReal) :
    erealIntegralOn μ ∅ f = 0 := by simp [erealIntegralOn, erealIntegral]

/-- Over the zero measure, `erealIntegral` equals `0`. -/
@[simp, grind =]
lemma erealIntegral_zero_measure (f : T → EReal) :
    erealIntegral (0 : Measure T) f = 0 := by simp [erealIntegral]

/-- Almost everywhere equal extended-real functions have equal `erealIntegral`. -/
lemma erealIntegral_congr_ae {μ : Measure T} {f g : T → EReal} (hfg : f =ᵐ[μ] g) :
    erealIntegral μ f = erealIntegral μ g := by
  have hp := hfg.mono fun _ ht ↦ congrArg EReal.toENNReal ht
  have hn := hfg.mono fun _ ht ↦ congrArg (fun z ↦ (-z).toENNReal) ht
  simp only [erealIntegral, lintegral_congr_ae hp, lintegral_congr_ae hn]

/-- Almost everywhere equal extended-real functions on `s` have equal `erealIntegralOn`. -/
lemma erealIntegralOn_congr_ae {μ : Measure T} {s : Set T} {f g : T → EReal}
    (hfg : f =ᵐ[μ.restrict s] g) :
    erealIntegralOn μ s f = erealIntegralOn μ s g := erealIntegral_congr_ae hfg

private lemma ereal_coe_ennreal_sub_coe_ennreal {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ((a : EReal) - (b : EReal)) = ((a.toReal - b.toReal : ℝ) : EReal) := by
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  simp [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]

private lemma lintegral_ofReal_abs_lt_top {μ : Measure T} {η : T → ℝ} (hη : Integrable η μ)
    (s : ℝ) (hs : |s| = 1) :
    ∫⁻ t, ENNReal.ofReal (s * η t) ∂μ < ⊤ := by
  have hle : ∫⁻ t, ENNReal.ofReal (s * η t) ∂μ ≤ ∫⁻ t, ‖η t‖ₑ ∂μ :=
    lintegral_mono fun t ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by rw [abs_mul, hs, one_mul]))
  exact hle.trans_lt (hasFiniteIntegral_iff_eNorm.1 hη.hasFiniteIntegral)

/-- For a Bochner integrable real function $g : T \to \mathbb{R}$, the extended-real integral
of $t \mapsto (g(t) : \overline{\mathbb{R}})$ agrees with the Bochner integral $\int g\,d\mu$. -/
theorem erealIntegral_coe_eq_integral {μ : Measure T} {g : T → ℝ} (hg : Integrable g μ) :
    erealIntegral μ (fun t ↦ (g t : EReal)) = ((∫ t, g t ∂μ : ℝ) : EReal) := by
  have hp : ∫⁻ t, ENNReal.ofReal (g t) ∂μ ≠ ⊤ := by
    simpa using (lintegral_ofReal_abs_lt_top hg 1 (by simp)).ne
  have hn : ∫⁻ t, ENNReal.ofReal (-g t) ∂μ ≠ ⊤ := by
    simpa using (lintegral_ofReal_abs_lt_top hg (-1) (by simp)).ne
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  have h1 : (fun t ↦ ((g t : EReal)).toENNReal) = fun t ↦ ENNReal.ofReal (g t) :=
    funext fun t ↦ EReal.real_coe_toENNReal (g t)
  have h2 : (fun t ↦ (-(g t : EReal)).toENNReal) = fun t ↦ ENNReal.ofReal (-g t) :=
    funext fun t ↦ by rw [← EReal.coe_neg]; exact EReal.real_coe_toENNReal (-g t)
  rw [h1, h2]
  exact ereal_coe_ennreal_sub_coe_ennreal hp hn

/-- Set-integral version of `MeasureTheory.erealIntegral_coe_eq_integral`. -/
theorem erealIntegralOn_coe_eq_setIntegral {μ : Measure T} {s : Set T} {g : T → ℝ}
    (hg : IntegrableOn g s μ) :
    erealIntegralOn μ s (fun t ↦ (g t : EReal)) = ((∫ t in s, g t ∂μ : ℝ) : EReal) :=
  erealIntegral_coe_eq_integral hg

/-- If $0 \le f(t)$ almost everywhere, then $0 \le \int_T f \, d\mu$. -/
theorem erealIntegral_nonneg {μ : Measure T} {f : T → EReal} (hf : ∀ᵐ t ∂μ, 0 ≤ f t) :
    0 ≤ erealIntegral μ f := by
  have hneg : (fun t ↦ (-f t).toENNReal) =ᵐ[μ] 0 := hf.mono fun t ht ↦ by
    simp only [Pi.zero_apply, EReal.toENNReal_eq_zero_iff]; exact EReal.neg_le_zero.2 ht
  rw [erealIntegral_def, lintegral_congr_ae hneg]
  simp only [Pi.zero_apply, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  exact EReal.coe_ennreal_nonneg _

/-- Monotonicity of `erealIntegral` under $f \le_{\mathrm{ae}} g$, guarded by finiteness of the
negative-part integral of $f$. -/
theorem erealIntegral_mono_ae {μ : Measure T} {f g : T → EReal}
    (_h_neg : ∫⁻ t, (-f t).toENNReal ∂μ < ⊤) (hfg : f ≤ᵐ[μ] g) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  rw [erealIntegral_def, erealIntegral_def]
  exact EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (hfg.mono fun _ ht ↦ EReal.toENNReal_le_toENNReal ht)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (hfg.mono fun _ ht ↦
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 ht))))

/-- Monotonicity of `erealIntegral` under $f \le_{\mathrm{ae}} g$ when $f$ is bounded below a.e.
by a Bochner integrable real function $\eta$. -/
theorem erealIntegral_mono_ae_of_integrable_le {μ : Measure T} {f g : T → EReal} {η : T → ℝ}
    (hη : Integrable η μ) (h_lb : ∀ᵐ t ∂μ, (η t : EReal) ≤ f t) (hfg : f ≤ᵐ[μ] g) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  refine erealIntegral_mono_ae ?_ hfg
  have hle : ∫⁻ t, (-f t).toENNReal ∂μ ≤ ∫⁻ t, ENNReal.ofReal (-η t) ∂μ :=
    lintegral_mono_ae (h_lb.mono fun t ht ↦ by
      have h1 : (-f t).toENNReal ≤ (-((η t : EReal))).toENNReal :=
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 ht)
      rwa [← EReal.coe_neg, EReal.real_coe_toENNReal] at h1)
  exact hle.trans_lt (by simpa using lintegral_ofReal_abs_lt_top hη (-1) (by simp))

private lemma toENNReal_add_neg_coe_eq (y : EReal) (r : ℝ) (hr : (r : EReal) ≤ y) :
    y.toENNReal + ENNReal.ofReal (-r) =
      (-y).toENNReal + ((y - (r : EReal)).toENNReal + ENNReal.ofReal r) := by
  cases y using EReal.rec with
  | bot => exact absurd hr (not_le_of_gt (EReal.bot_lt_coe r))
  | top => simp
  | coe u =>
    have hru : r ≤ u := EReal.coe_le_coe_iff.1 hr
    rw [EReal.real_coe_toENNReal, ← EReal.coe_neg, EReal.real_coe_toENNReal, ← EReal.coe_sub,
      EReal.real_coe_toENNReal]
    rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 r with hr0 | hr0
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hr0),
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 hu0),
        add_zero, zero_add, ← ENNReal.ofReal_add (sub_nonneg.2 hru) hr0, sub_add_cancel]
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hu0), ENNReal.ofReal_of_nonpos hr0,
        zero_add, add_zero, ← ENNReal.ofReal_add hu0 (neg_nonneg.2 hr0)]
      congr 1
    · obtain rfl : u = 0 := by linarith
      obtain rfl : r = 0 := by linarith
      simp
    · rw [ENNReal.ofReal_of_nonpos hu0, ENNReal.ofReal_of_nonpos hr0, zero_add, add_zero,
        ← ENNReal.ofReal_add (neg_nonneg.2 hu0) (sub_nonneg.2 hru)]
      congr 1; ring

/-- Decomposition of `erealIntegral μ f` relative to an integrable lower bound $\eta \le f$ a.e.:
$\int_T f \, d\mu = \int_T \eta \, d\mu + \int_T (f - \eta) \, d\mu$. -/
theorem erealIntegral_eq_integral_add_lintegral {μ : Measure T} {f : T → EReal} {η : T → ℝ}
    (hf : AEMeasurable f μ) (hη : Integrable η μ) (h_lb : ∀ᵐ t ∂μ, (η t : EReal) ≤ f t) :
    erealIntegral μ f =
      ((∫ t, η t ∂μ : ℝ) : EReal) +
        ((∫⁻ t, (f t - (η t : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  have hη_meas := hη.aestronglyMeasurable.aemeasurable
  have hf_neg_meas : AEMeasurable (fun t ↦ (-f t).toENNReal) μ := hf.neg.ereal_toENNReal
  have hdiff_meas : AEMeasurable (fun t ↦ (f t - (η t : EReal)).toENNReal) μ :=
    ((hf.add hη_meas.coe_real_ereal.neg).congr
      (Eventually.of_forall fun _ ↦ (sub_eq_add_neg _ _).symm)).ereal_toENNReal
  have hsum :
      (∫⁻ t, (f t).toENNReal ∂μ) + (∫⁻ t, ENNReal.ofReal (-η t) ∂μ) =
        (∫⁻ t, (-f t).toENNReal ∂μ) +
          ((∫⁻ t, (f t - (η t : EReal)).toENNReal ∂μ) + (∫⁻ t, ENNReal.ofReal (η t) ∂μ)) := by
    rw [← lintegral_add_left' hf.ereal_toENNReal, ← lintegral_add_left' hdiff_meas,
      ← lintegral_add_left' hf_neg_meas]
    exact lintegral_congr_ae (h_lb.mono fun t ht ↦ toENNReal_add_neg_coe_eq (f t) (η t) ht)
  have hη_pos_lt : ∫⁻ t, ENNReal.ofReal (η t) ∂μ < ⊤ := by
    simpa using lintegral_ofReal_abs_lt_top hη 1 (by simp)
  have hη_neg_lt : ∫⁻ t, ENNReal.ofReal (-η t) ∂μ < ⊤ := by
    simpa using lintegral_ofReal_abs_lt_top hη (-1) (by simp)
  have hf_neg_lt : ∫⁻ t, (-f t).toENNReal ∂μ < ⊤ := by
    have hle : ∫⁻ t, (-f t).toENNReal ∂μ ≤ ∫⁻ t, ENNReal.ofReal (-η t) ∂μ :=
      lintegral_mono_ae (h_lb.mono fun t ht ↦ by
        have h1 : (-f t).toENNReal ≤ (-((η t : EReal))).toENNReal :=
          EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 ht)
        rwa [← EReal.coe_neg, EReal.real_coe_toENNReal] at h1)
    exact hle.trans_lt hη_neg_lt
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℝ≥0, ∫⁻ t, (-f t).toENNReal ∂μ = n0 :=
    ⟨_, (ENNReal.coe_toNNReal hf_neg_lt.ne).symm⟩
  obtain ⟨ip, hip⟩ : ∃ ip : ℝ≥0, ∫⁻ t, ENNReal.ofReal (η t) ∂μ = ip :=
    ⟨_, (ENNReal.coe_toNNReal hη_pos_lt.ne).symm⟩
  obtain ⟨in_, hin⟩ : ∃ in_ : ℝ≥0, ∫⁻ t, ENNReal.ofReal (-η t) ∂μ = in_ :=
    ⟨_, (ENNReal.coe_toNNReal hη_neg_lt.ne).symm⟩
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hη,
    ← ereal_coe_ennreal_sub_coe_ennreal hη_pos_lt.ne hη_neg_lt.ne, hn0, hip, hin]
  rw [hn0, hip, hin] at hsum
  set P := ∫⁻ t, (f t).toENNReal ∂μ; set Q := ∫⁻ t, (f t - (η t : EReal)).toENNReal ∂μ
  rcases eq_or_ne P ⊤ with hP | hP
  · have hQ : Q = ⊤ := by
      by_contra hQne
      obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, Q = q := ⟨_, (ENNReal.coe_toNNReal hQne).symm⟩
      have htop : (⊤ : ℝ≥0∞) = ((n0 + q + ip : ℝ≥0) : ℝ≥0∞) := by
        calc (⊤ : ℝ≥0∞) = P + in_ := by simp [hP]
          _ = n0 + (Q + ip) := hsum
          _ = ((n0 + q + ip : ℝ≥0) : ℝ≥0∞) := by simp [hq, add_assoc]
      exact ENNReal.top_ne_coe htop
    rw [hP, hQ]; simp [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
  · obtain ⟨p, hp⟩ : ∃ p : ℝ≥0, P = p := ⟨_, (ENNReal.coe_toNNReal hP).symm⟩
    have hQne : Q ≠ ⊤ := fun hQ ↦ ENNReal.coe_ne_top (show ((p + in_ : ℝ≥0) : ℝ≥0∞) = ⊤ by
      calc ((p + in_ : ℝ≥0) : ℝ≥0∞) = P + in_ := by simp [hp]
        _ = n0 + (Q + ip) := hsum
        _ = ⊤ := by simp [hQ])
    obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, Q = q := ⟨_, (ENNReal.coe_toNNReal hQne).symm⟩
    have hreal : (p : ℝ) + (in_ : ℝ) = (n0 : ℝ) + ((q : ℝ) + (ip : ℝ)) := by
      have hcoe : ((p + in_ : ℝ≥0) : ℝ≥0∞) = ((n0 + (q + ip) : ℝ≥0) : ℝ≥0∞) := by
        calc ((p + in_ : ℝ≥0) : ℝ≥0∞) = P + in_ := by simp [hp]
          _ = n0 + (Q + ip) := hsum
          _ = ((n0 + (q + ip) : ℝ≥0) : ℝ≥0∞) := by simp [hq]
      exact_mod_cast ENNReal.coe_inj.1 hcoe
    rw [hp, hq]; simp only [EReal.coe_nnreal_eq_coe_real]; norm_cast; linarith

/-- Set-integral version of `MeasureTheory.erealIntegral_eq_integral_add_lintegral`. -/
theorem erealIntegralOn_eq_setIntegral_add_lintegral {μ : Measure T} {s : Set T} {f : T → EReal}
    {η : T → ℝ} (hf : AEMeasurable f (μ.restrict s)) (hη : IntegrableOn η s μ)
    (h_lb : ∀ᵐ t ∂(μ.restrict s), (η t : EReal) ≤ f t) :
    erealIntegralOn μ s f =
      ((∫ t in s, η t ∂μ : ℝ) : EReal) +
        ((∫⁻ t in s, (f t - (η t : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) :=
  erealIntegral_eq_integral_add_lintegral hf hη h_lb

end ERealIntegral

/-! ### Part 3: Normal integrands and epigraph measurability -/

section NormalIntegrand

/-- A function $\varphi : T \to Z \to [-\infty, \infty]$ from a measurable space $T$ and a
topological space $Z$ is a **normal integrand** if each slice $\varphi(t, \cdot)$ is lower
semicontinuous on $Z$ and the epigraph correspondence $t \mapsto \{(z, r) \in Z \times \mathbb{R}
\mid \varphi(t, z) \le r\}$ is Effros measurable. -/
@[expose] def IsERealNormalIntegrand {T Z : Type*} [MeasurableSpace T] [TopologicalSpace Z]
    (φ : T → Z → EReal) : Prop :=
  (∀ t, LowerSemicontinuous (φ t)) ∧
    IsEffrosMeasurable (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)})

/-- Definitional unfolding of `MeasureTheory.IsERealNormalIntegrand`. -/
lemma isERealNormalIntegrand_def {T Z : Type*} [MeasurableSpace T] [TopologicalSpace Z]
    (φ : T → Z → EReal) :
    IsERealNormalIntegrand φ =
      ((∀ t, LowerSemicontinuous (φ t)) ∧
        IsEffrosMeasurable (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)})) := rfl

/-- Equivalence characterization of `MeasureTheory.IsERealNormalIntegrand`. -/
@[simp, grind =]
lemma isERealNormalIntegrand_iff {T Z : Type*} [MeasurableSpace T] [TopologicalSpace Z]
    {φ : T → Z → EReal} :
    IsERealNormalIntegrand φ ↔
      (∀ t, LowerSemicontinuous (φ t)) ∧
        IsEffrosMeasurable (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)}) := Iff.rfl

/-- Every slice of a normal integrand is lower semicontinuous. -/
lemma IsERealNormalIntegrand.lowerSemicontinuous {T Z : Type*} [MeasurableSpace T]
    [TopologicalSpace Z] {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) (t : T) :
    LowerSemicontinuous (φ t) := hφ.1 t

/-- The epigraph correspondence of a normal integrand is Effros measurable. -/
lemma IsERealNormalIntegrand.isEffrosMeasurable_epi {T Z : Type*} [MeasurableSpace T]
    [TopologicalSpace Z] {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) :
    IsEffrosMeasurable (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)}) := hφ.2

/-- Every slice of a normal integrand has closed epigraph in $Z \times \mathbb{R}$. -/
lemma IsERealNormalIntegrand.isClosed_epi {T Z : Type*} [MeasurableSpace T] [TopologicalSpace Z]
    {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) (t : T) :
    IsClosed {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)} := (hφ.lowerSemicontinuous t).isClosed_epi

/-- For a normal integrand into a separable pseudometrizable Borel space $Z$, the graph of the
epigraph correspondence is jointly measurable. -/
theorem IsERealNormalIntegrand.measurableSet_graph_epi {T Z : Type*} [MeasurableSpace T]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) :
    MeasurableSet (SetValuedMap.graph (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)})) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have : SecondCountableTopology Z := UniformSpace.secondCountable_of_separable Z
  exact IsEffrosMeasurable.measurableSet_graph hφ.isEffrosMeasurable_epi hφ.isClosed_epi

private lemma measurable_ereal_of_measurableSet_le {α : Type*} [MeasurableSpace α]
    {f : α → EReal} (hsub : ∀ r : ℝ, MeasurableSet {x : α | f x ≤ (r : EReal)}) :
    Measurable f := by
  rw [BorelSpace.measurable_eq (α := EReal), borel_eq_generateFrom_Iic EReal]
  refine measurable_generateFrom ?_; rintro _ ⟨a, rfl⟩
  cases a using EReal.rec with
  | top => convert MeasurableSet.univ; ext x; simp
  | coe r => exact hsub r
  | bot =>
    have heq : f ⁻¹' Set.Iic ⊥ = ⋂ n : ℕ, {x : α | f x ≤ (-(n : ℝ) : EReal)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h n ↦ h ▸ bot_le, fun h ↦ ?_⟩
      by_contra hne
      cases hx : f x using EReal.rec with
      | bot => exact hne hx
      | top => simpa [hx] using h 0
      | coe u =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-u)
        have hle := h n; rw [hx, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle; linarith
    rw [heq]; exact MeasurableSet.iInter fun n ↦ hsub (-(n : ℝ))

/-- For a normal integrand into a separable pseudometrizable Borel space $Z$, $(t, z) \mapsto
\varphi(t, z)$ is jointly measurable. -/
theorem IsERealNormalIntegrand.measurable_uncurry {T Z : Type*} [MeasurableSpace T]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) :
    Measurable (fun p : T × Z ↦ φ p.1 p.2) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have : SecondCountableTopology Z := UniformSpace.secondCountable_of_separable Z
  refine measurable_ereal_of_measurableSet_le fun r ↦ ?_
  have heq : {p : T × Z | φ p.1 p.2 ≤ (r : EReal)} =
      (fun p : T × Z ↦ (p.1, (p.2, r))) ⁻¹'
        SetValuedMap.graph (fun t : T ↦ {q : Z × ℝ | φ t q.1 ≤ (q.2 : EReal)}) := by
    ext ⟨t, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetValuedMap.mem_graph_iff]
  rw [heq]
  exact (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hφ.measurableSet_graph_epi

/-- A Carathéodory integrand $\varphi : T \to Z \to [-\infty, \infty]$ on a separable space $Z$
is a normal integrand. -/
theorem isERealNormalIntegrand_of_continuous_of_measurable {T Z : Type*} [MeasurableSpace T]
    [TopologicalSpace Z] [SeparableSpace Z] {φ : T → Z → EReal}
    (hcont : ∀ t, Continuous (φ t)) (hmeas : ∀ z, Measurable (fun t ↦ φ t z)) :
    IsERealNormalIntegrand φ := by
  refine ⟨fun t ↦ (hcont t).lowerSemicontinuous, fun U hU ↦ ?_⟩
  rcases isEmpty_or_nonempty Z with _ | _
  · have h_empty : SetValuedMap.preimage
        (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)}) U = ∅ := by
      ext t; simp [Set.Nonempty]
    rw [h_empty]; exact MeasurableSet.empty
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Z
    have heq : SetValuedMap.preimage (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)}) U =
        ⋃ n : ℕ, ⋃ q : ℚ, ⋃ (_ : (d n, (q : ℝ)) ∈ U),
          {t : T | φ t (d n) < ((q : ℝ) : EReal)} := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Prod.exists]
      constructor
      · rintro ⟨z, r, hzr, hzU⟩
        obtain ⟨V, W, hV_open, hW_open, hzV, hrW, hVW⟩ := isOpen_prod_iff.1 hU z r hzU
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW_open r hrW
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right r hε)
        have hqW : (q : ℝ) ∈ W :=
          hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ⟨by linarith, by linarith⟩)
        obtain ⟨n, hn⟩ := hd.exists_mem_open (hV_open.inter (isOpen_Iio.preimage (hcont t)))
          ⟨z, hzV, hzr.trans_lt (EReal.coe_lt_coe_iff.2 hq_gt)⟩
        exact ⟨n, q, hVW ⟨hn.1, hqW⟩, hn.2⟩
      · rintro ⟨n, q, hdnq, hlt⟩; exact ⟨d n, (q : ℝ), hlt.le, hdnq⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun q ↦
      MeasurableSet.iUnion fun _ ↦ (hmeas (d n)) measurableSet_Iio

/-- Subtracting a constant real number preserves normality of an integrand. -/
theorem IsERealNormalIntegrand.sub_const {T Z : Type*} [MeasurableSpace T] [TopologicalSpace Z]
    {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) (c : ℝ) :
    IsERealNormalIntegrand (fun t z ↦ φ t z - (c : EReal)) := by
  refine ⟨fun t ↦ (hφ.lowerSemicontinuous t).sub_continuous continuous_const, fun U hU ↦ ?_⟩
  let e : Z × ℝ ≃ₜ Z × ℝ := (Homeomorph.refl Z).prodCongr (Homeomorph.addRight c)
  have heq : SetValuedMap.preimage
        (fun t : T ↦ {p : Z × ℝ | φ t p.1 - (c : EReal) ≤ (p.2 : EReal)}) U =
      SetValuedMap.preimage (fun t : T ↦ {p : Z × ℝ | φ t p.1 ≤ (p.2 : EReal)}) (e '' U) := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨z, r, hle, hU'⟩
      refine ⟨z, r + c, ?_, z, r, hU', by simp [e]⟩
      simpa only [EReal.coe_add] using
        (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hle
    · rintro ⟨z, r', hle, z', r, hzU, he⟩
      change (z', r + c) = (z, r') at he
      rcases Prod.ext_iff.1 he with ⟨rfl, rfl⟩
      change φ t z' ≤ ↑(r + c) at hle
      refine ⟨z', r, (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).2 ?_, hzU⟩
      simpa only [EReal.coe_add] using hle
  rw [heq]; exact hφ.isEffrosMeasurable_epi _ ((e.isOpen_image).2 hU)

/-- Subtracting a measurable real function of $t$ from a normal integrand yields a jointly
measurable function $(t, z) \mapsto \varphi(t, z) - \eta(t)$. -/
theorem IsERealNormalIntegrand.measurable_sub_measurable {T Z : Type*} [MeasurableSpace T]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {φ : T → Z → EReal} (hφ : IsERealNormalIntegrand φ) {η : T → ℝ}
    (hη : Measurable η) :
    Measurable (fun p : T × Z ↦ φ p.1 p.2 - (η p.1 : EReal)) := by
  refine measurable_ereal_of_measurableSet_le fun r ↦ ?_
  have heq : {p : T × Z | φ p.1 p.2 - (η p.1 : EReal) ≤ (r : EReal)} =
      {p : T × Z | φ p.1 p.2 - ((η p.1 + r : ℝ) : EReal) ≤ 0} := by
    ext p; simp only [Set.mem_ofPred_eq, EReal.sub_nonpos, EReal.coe_add]
    rw [← EReal.coe_add, add_comm (η p.1) r, EReal.coe_add]
    exact EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  rw [heq]
  have hclosed : IsClosed {q : EReal × ℝ | q.1 - (q.2 : EReal) ≤ 0} :=
    (continuous_fst.lowerSemicontinuous.sub_continuous continuous_snd).isClosed_preimage 0
  exact (hφ.measurable_uncurry.prodMk
    ((hη.comp measurable_fst).add measurable_const)) hclosed.measurableSet

end NormalIntegrand

end MeasureTheory
