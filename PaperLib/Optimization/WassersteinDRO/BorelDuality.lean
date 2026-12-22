/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Strong Duality for General Borel-Center Wasserstein Ambiguity Balls

Duality theory for worst-case expectations over quadratic (`p = 2`) Wasserstein ambiguity balls
around a finite-second-moment Borel probability measure `P₀` on a Polish metric space
(Gao–Kleywegt, *Math. Oper. Res.* 48(2), 603–655, 2023): extended Lebesgue expectation
(`Optimization.extendedIntegral`), finite-moment Wasserstein balls
(`Optimization.wassersteinMomentBall`), Lusin universal measurability of the quadratic infimal
regularization (`Optimization.wassersteinMoreauEnv`), general Borel-center weak and strong duality
with dual attainment and growth-threshold finiteness, and linear/cubic witnesses on `ℝ`.

## Main declarations

- `Optimization.extendedIntegral`, `Optimization.extendedIntegral_def`,
  `Optimization.extendedIntegral_zero`, `Optimization.extendedIntegral_dirac`,
  `Optimization.extendedIntegral_congr_ae`, `Optimization.extendedIntegral_mono_ae`,
  `Optimization.extendedIntegral_coe_eq_integral`.
- `Optimization.wassersteinMomentBall`, `Optimization.wassersteinMomentBall_def`,
  `Optimization.mem_wassersteinMomentBall_iff`, `Optimization.wassersteinMomentBall_mono_radius`,
  `Optimization.self_mem_wassersteinMomentBall`,
  `Optimization.wassersteinMomentBall_eq_wassersteinAmbiguityBall`,
  `Optimization.wassersteinMomentBall_zero_eq_singleton`.
- `Optimization.wassersteinMoreauEnv`, `Optimization.wassersteinMoreauEnv_def`,
  `Optimization.wassersteinMoreauEnv_apply`, `Optimization.wassersteinMoreauEnv_le_neg`,
  `Optimization.wassersteinMoreauEnv_ne_top`, `Optimization.wassersteinMoreauEnv_eq_iInf_norm`,
  `Optimization.analyticSet_setOf_wassersteinMoreauEnv_lt`,
  `Optimization.nullMeasurable_wassersteinMoreauEnv`,
  `Optimization.lintegral_toENNReal_wassersteinMoreauEnv_ne_top`,
  `Optimization.extendedIntegral_wassersteinMoreauEnv_le_neg_integral`,
  `Optimization.extendedIntegral_wassersteinMoreauEnv_ne_top`,
  `Optimization.bot_lt_extendedIntegral_wassersteinMoreauEnv_iff`,
  `Optimization.extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal`.
- `Optimization.extendedIntegral_le_sub_wassersteinMoreauEnv`,
  `Optimization.iSup_extendedIntegral_wassersteinMomentBall_two_le_iInf`,
  `Optimization.exists_isLeast_dual_wassersteinMomentBall_two_of_lt_top`,
  `Optimization.sSup_extendedIntegral_wassersteinMomentBall_two_eq_iInf`,
  `Optimization.iInf_coe_lt_top_iff_exists_bot_lt`,
  `Optimization.ne_bot_and_ne_top_of_sInf_lt_top`,
  `Optimization.sSup_integral_wassersteinMomentBall_two_eq_sInf`,
  `Optimization.borel_duality_linear_real_witness`,
  `Optimization.borel_duality_cubic_blowup_witness`.

## References

* Feras Al Taha, Shuhao Yan, Eilyan Bitar, *A Distributionally Robust Approach to Regret Optimal
  Control using the Wasserstein Distance*, arXiv:2304.06783 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Optimization

/-! ### 1. Extended Lebesgue expectation -/

section ExtendedIntegral
variable {E : Type*} [MeasurableSpace E]

private lemma coe_ennreal_eq_coe_toReal {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    (u : EReal) = ((u.toReal : ℝ) : EReal) := by
  cases u with | top => exact absurd rfl hu | coe _ => rfl

/-- Extended Lebesgue expectation `∫⁻ g⁺ ∂μ - ∫⁻ g⁻ ∂μ` in `EReal` (with `x - ⊤ = ⊥`). -/
def extendedIntegral (μ : Measure E) (g : E → EReal) : EReal :=
  ((∫⁻ w, (g w).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ w, (-g w).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `Optimization.extendedIntegral`. -/
theorem extendedIntegral_def (μ : Measure E) (g : E → EReal) :
    extendedIntegral μ g = ((∫⁻ w, (g w).toENNReal ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ w, (-g w).toENNReal ∂μ : ℝ≥0∞) : EReal) := rfl

/-- The extended Lebesgue expectation of `0` is `0`. -/
@[simp, grind =]
theorem extendedIntegral_zero (μ : Measure E) : extendedIntegral μ (0 : E → EReal) = 0 := by
  simp [extendedIntegral_def]

/-- Against a Dirac measure, `Optimization.extendedIntegral` evaluates `g` at the atom. -/
@[simp, grind =]
theorem extendedIntegral_dirac [MeasurableSingletonClass E] (x : E) (g : E → EReal) :
    extendedIntegral (Measure.dirac x) g = g x := by
  rw [extendedIntegral_def, lintegral_dirac, lintegral_dirac]
  cases g x with
  | bot => simp
  | top => simp [EReal.toENNReal_top]
  | coe r =>
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    rcases le_or_gt 0 r with hr | hr
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr), EReal.coe_ennreal_zero, sub_zero,
        EReal.coe_ennreal_ofReal, max_eq_left hr]
    · rw [ENNReal.ofReal_of_nonpos hr.le, EReal.coe_ennreal_zero, zero_sub,
        EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hr.le), ← EReal.coe_neg, neg_neg]

/-- `Optimization.extendedIntegral` depends only on the `μ`-a.e. equivalence class of `g`. -/
theorem extendedIntegral_congr_ae {μ : Measure E} {g₁ g₂ : E → EReal} (h : g₁ =ᵐ[μ] g₂) :
    extendedIntegral μ g₁ = extendedIntegral μ g₂ := by
  rw [extendedIntegral_def, extendedIntegral_def,
    lintegral_congr_ae (h.mono fun _ hw ↦ congrArg EReal.toENNReal hw),
    lintegral_congr_ae (h.mono fun _ hw ↦ congrArg (fun a : EReal ↦ (-a).toENNReal) hw)]

/-- Almost-everywhere monotonicity of `Optimization.extendedIntegral`. -/
theorem extendedIntegral_mono_ae {μ : Measure E} {g₁ g₂ : E → EReal} (h : g₁ ≤ᵐ[μ] g₂) :
    extendedIntegral μ g₁ ≤ extendedIntegral μ g₂ :=
  EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr <|
      lintegral_mono_ae (h.mono fun _ hw ↦ EReal.toENNReal_le_toENNReal hw))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr <| lintegral_mono_ae
      (h.mono fun _ hw ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hw)))

/-- For `μ`-integrable `f : E → ℝ`, `extendedIntegral` agrees with `(∫ w, f w ∂μ : EReal)`. -/
theorem extendedIntegral_coe_eq_integral {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ) :
    extendedIntegral μ (fun w ↦ (f w : EReal)) = ((∫ w, f w ∂μ : ℝ) : EReal) := by
  rw [extendedIntegral_def]
  have hneg_eq : (fun w ↦ (-(f w : EReal)).toENNReal) = fun w ↦ ENNReal.ofReal (-f w) :=
    funext fun w ↦ by rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hfin (g : E → ℝ) (hg : Integrable g μ) : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hg.hasFiniteIntegral.ne <| lintegral_mono fun w ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  change ((∫⁻ w, ENNReal.ofReal (f w) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ w, (-(f w : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) = _
  rw [hneg_eq, coe_ennreal_eq_coe_toReal (hfin f hf),
    coe_ennreal_eq_coe_toReal (hfin (fun w ↦ -f w) hf.neg), ← EReal.coe_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

end ExtendedIntegral

/-! ### 2. Finite-moment Wasserstein ambiguity balls -/

section WassersteinMomentBall
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The finite-moment `p`-Wasserstein ambiguity ball of radius `r` centered at `P₀`. -/
def wassersteinMomentBall (p : ℝ≥0∞) (P₀ : Measure E) (r : ℝ) : Set (Measure E) :=
  {P | IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment p P ∧
    TauCeti.wassersteinEDist p P P₀ ≤ ENNReal.ofReal r}

/-- Definitional unfolding of `Optimization.wassersteinMomentBall`. -/
theorem wassersteinMomentBall_def (p : ℝ≥0∞) (P₀ : Measure E) (r : ℝ) :
    wassersteinMomentBall p P₀ r = {P | IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment p P ∧
      TauCeti.wassersteinEDist p P P₀ ≤ ENNReal.ofReal r} := rfl

/-- Membership characterization for `Optimization.wassersteinMomentBall`. -/
@[simp, grind =]
theorem mem_wassersteinMomentBall_iff {p : ℝ≥0∞} {P₀ : Measure E} {r : ℝ} {P : Measure E} :
    P ∈ wassersteinMomentBall p P₀ r ↔ IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment p P ∧
      TauCeti.wassersteinEDist p P P₀ ≤ ENNReal.ofReal r := Iff.rfl

/-- Enlarging the radius `r` enlarges `Optimization.wassersteinMomentBall`. -/
theorem wassersteinMomentBall_mono_radius (p : ℝ≥0∞) (P₀ : Measure E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    wassersteinMomentBall p P₀ r₁ ⊆ wassersteinMomentBall p P₀ r₂ := fun _ hP ↦
  ⟨hP.1, hP.2.1, hP.2.2.trans (ENNReal.ofReal_le_ofReal hr)⟩

/-- Any finite-moment probability measure `P₀` belongs to `wassersteinMomentBall p P₀ r`. -/
theorem self_mem_wassersteinMomentBall [SecondCountableTopology E] [OpensMeasurableSpace E]
    {p : ℝ≥0∞} {P₀ : Measure E} [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment p P₀)
    (r : ℝ) : P₀ ∈ wassersteinMomentBall p P₀ r :=
  ⟨inferInstance, hP₀,
    (TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist p P₀).trans_le zero_le⟩

/-- Identification with `ChanceConstrained.wassersteinAmbiguityBall p Set.univ P₀ r`. -/
theorem wassersteinMomentBall_eq_wassersteinAmbiguityBall [SecondCountableTopology E]
    [OpensMeasurableSpace E] {p : ℝ≥0∞} {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment p P₀) (r : ℝ) :
    wassersteinMomentBall p P₀ r = ChanceConstrained.wassersteinAmbiguityBall p Set.univ P₀ r := by
  ext P; rw [mem_wassersteinMomentBall_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  simp only [compl_univ, measure_empty, true_and]
  refine ⟨fun ⟨hprob, _, hW⟩ ↦ ⟨hprob, hW⟩, fun ⟨hprob, hW⟩ ↦ ⟨hprob, ?_, hW⟩⟩
  refine (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hP₀).2 ?_
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW

/-- Zero-radius `p`-Wasserstein moment ball (`p ≠ 0`) on a Polish Borel space equals `{P₀}`. -/
theorem wassersteinMomentBall_zero_eq_singleton [PolishSpace E] [BorelSpace E] {p : ℝ≥0∞}
    (hp0 : p ≠ 0) {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment p P₀) : wassersteinMomentBall p P₀ 0 = {P₀} :=
  (wassersteinMomentBall_eq_wassersteinAmbiguityBall hP₀ 0).trans
    (ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton p Set.univ P₀ hp0 (by simp))

end WassersteinMomentBall

/-! ### 3. Quadratic infimal regularization and universal measurability -/

/-- Quadratic infimal regularization (Moreau-type envelope) `⨅ z, ((γ * dist z w ^ 2 - f z))`. -/
def wassersteinMoreauEnv {E : Type*} [Dist E] (f : E → ℝ) (γ : ℝ) (w : E) : EReal :=
  ⨅ z : E, ((γ * dist z w ^ 2 - f z : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.wassersteinMoreauEnv`. -/
theorem wassersteinMoreauEnv_def {E : Type*} [Dist E] (f : E → ℝ) (γ : ℝ) :
    wassersteinMoreauEnv f γ = fun w : E ↦ ⨅ z : E, ((γ * dist z w ^ 2 - f z : ℝ) : EReal) := rfl

/-- Evaluation formula for `Optimization.wassersteinMoreauEnv`. -/
@[simp, grind =]
theorem wassersteinMoreauEnv_apply {E : Type*} [Dist E] (f : E → ℝ) (γ : ℝ) (w : E) :
    wassersteinMoreauEnv f γ w = ⨅ z : E, ((γ * dist z w ^ 2 - f z : ℝ) : EReal) := rfl

/-- On a seminormed additive group, `wassersteinMoreauEnv` rewrites via `‖z - w‖ ^ 2`. -/
theorem wassersteinMoreauEnv_eq_iInf_norm {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ)
    (γ : ℝ) (w : E) :
    wassersteinMoreauEnv f γ w = ⨅ z : E, ((γ * ‖z - w‖ ^ 2 - f z : ℝ) : EReal) := by
  simp only [wassersteinMoreauEnv_apply, dist_eq_norm]

section MoreauPseudoMetric
variable {E : Type*} [PseudoMetricSpace E]

/-- Testing `z = w` bounds `wassersteinMoreauEnv f γ w` above by `(-f w : EReal)`. -/
theorem wassersteinMoreauEnv_le_neg (f : E → ℝ) (γ : ℝ) (w : E) :
    wassersteinMoreauEnv f γ w ≤ ((-f w : ℝ) : EReal) :=
  (iInf_le (fun z : E ↦ ((γ * dist z w ^ 2 - f z : ℝ) : EReal)) w).trans_eq (by simp)

/-- Pointwise `Optimization.wassersteinMoreauEnv f γ w` is never `⊤` on a pseudometric space. -/
theorem wassersteinMoreauEnv_ne_top (f : E → ℝ) (γ : ℝ) (w : E) :
    wassersteinMoreauEnv f γ w ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (wassersteinMoreauEnv_le_neg f γ w)

variable [MeasurableSpace E]

/-- When `f` is `P₀`-integrable, `(wassersteinMoreauEnv f γ)⁺` has finite lower integral. -/
theorem lintegral_toENNReal_wassersteinMoreauEnv_ne_top {P₀ : Measure E} {f : E → ℝ}
    (hf : Integrable f P₀) (γ : ℝ) : (∫⁻ w, (wassersteinMoreauEnv f γ w).toENNReal ∂P₀) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hf.hasFiniteIntegral.ne (lintegral_mono fun w ↦ ?_)
  refine (EReal.toENNReal_le_toENNReal (wassersteinMoreauEnv_le_neg f γ w)).trans ?_
  rw [EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (neg_le_abs _)

/-- When `f` is `P₀`-integrable, `extendedIntegral P₀ (wassersteinMoreauEnv f γ) ≤ -∫ f ∂P₀`. -/
theorem extendedIntegral_wassersteinMoreauEnv_le_neg_integral {P₀ : Measure E} {f : E → ℝ}
    (hf : Integrable f P₀) (γ : ℝ) :
    extendedIntegral P₀ (wassersteinMoreauEnv f γ) ≤ ((-∫ w, f w ∂P₀ : ℝ) : EReal) :=
  (extendedIntegral_mono_ae (.of_forall fun w ↦ wassersteinMoreauEnv_le_neg f γ w)).trans_eq <|
    (extendedIntegral_coe_eq_integral (f := fun w ↦ -f w) hf.neg).trans (by rw [integral_neg])

/-- When `f` is `P₀`-integrable, `extendedIntegral P₀ (wassersteinMoreauEnv f γ)` is never `⊤`. -/
theorem extendedIntegral_wassersteinMoreauEnv_ne_top {P₀ : Measure E} {f : E → ℝ}
    (hf : Integrable f P₀) (γ : ℝ) : extendedIntegral P₀ (wassersteinMoreauEnv f γ) ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (extendedIntegral_wassersteinMoreauEnv_le_neg_integral hf γ)

end MoreauPseudoMetric

section MoreauPolish
variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- On a Polish Borel metric space, strict sublevels of `wassersteinMoreauEnv f γ` are analytic. -/
theorem analyticSet_setOf_wassersteinMoreauEnv_lt {f : E → ℝ} (hf : Measurable f) (γ : ℝ)
    (a : EReal) : AnalyticSet {w : E | wassersteinMoreauEnv f γ w < a} := by
  have hF : Measurable fun p : E × E ↦ ((γ * dist p.1 p.2 ^ 2 - f p.1 : ℝ) : EReal) := by fun_prop
  simpa only [wassersteinMoreauEnv_apply] using
    TauCeti.MeasureTheory.analyticSet_setOf_iInf_lt _ a (hF measurableSet_Iio)

/-- **Universal measurability**: on a Polish Borel metric space, for Borel measurable `f : E → ℝ`,
`Optimization.wassersteinMoreauEnv f γ` is `NullMeasurable` under every `s`-finite measure `μ`. -/
theorem nullMeasurable_wassersteinMoreauEnv {f : E → ℝ} (hf : Measurable f) (γ : ℝ) (μ : Measure E)
    [SFinite μ] : NullMeasurable (wassersteinMoreauEnv f γ) μ :=
  measurable_of_Iio fun a ↦ (analyticSet_setOf_wassersteinMoreauEnv_lt hf γ a).nullMeasurableSet μ

/-- Characterization of `⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)`. -/
theorem bot_lt_extendedIntegral_wassersteinMoreauEnv_iff {P₀ : Measure E} [SFinite P₀]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) (γ : ℝ) :
    ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ) ↔
      (∀ᵐ w ∂P₀, wassersteinMoreauEnv f γ w ≠ ⊥) ∧
        Integrable (fun w ↦ (wassersteinMoreauEnv f γ w).toReal) P₀ := by
  let g := wassersteinMoreauEnv f γ
  have hg_null : NullMeasurable g P₀ := nullMeasurable_wassersteinMoreauEnv hf_meas γ P₀
  have hpos_fin := lintegral_toENNReal_wassersteinMoreauEnv_ne_top hf_int γ
  refine ⟨fun hlt ↦ ?_, fun ⟨hae_bot, hint⟩ ↦ ?_⟩
  · have hneg_fin : (∫⁻ w, (-g w).toENNReal ∂P₀) ≠ ⊤ := fun htop ↦ lt_irrefl _ <| by
      rwa [show extendedIntegral P₀ (wassersteinMoreauEnv f γ) = extendedIntegral P₀ g from rfl,
        extendedIntegral_def, htop, EReal.coe_ennreal_top, EReal.sub_top] at hlt
    have hae_ne_bot : ∀ᵐ w ∂P₀, g w ≠ ⊥ := by
      filter_upwards [ae_lt_top' hg_null.aemeasurable.neg.ereal_toENNReal hneg_fin] with w hw hbot
      dsimp only [Pi.neg_apply] at hw
      rw [hbot, EReal.neg_bot, EReal.toENNReal_top] at hw; exact lt_irrefl _ hw
    have hdom (w : E) : ‖(g w).toReal‖ₑ ≤ (g w).toENNReal + (-g w).toENNReal := by
      cases hgw : g w with
      | bot => simp
      | top => exact absurd hgw (wassersteinMoreauEnv_ne_top f γ w)
      | coe y =>
        rw [EReal.toReal_coe, Real.eNorm_eq_ofReal_abs, ← EReal.coe_neg,
          EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        rcases le_total 0 y with hy | hy <;> simp [abs_of_nonneg, abs_of_nonpos, hy]
    exact ⟨hae_ne_bot, hg_null.aemeasurable.ereal_toReal.aestronglyMeasurable,
      (lintegral_mono hdom).trans_lt <|
        (lintegral_add_left' hg_null.aemeasurable.ereal_toENNReal _).trans_lt <|
          ENNReal.add_lt_top.mpr ⟨hpos_fin.lt_top, hneg_fin.lt_top⟩⟩
  · have hae_eq : g =ᵐ[P₀] fun w ↦ ((g w).toReal : EReal) :=
      hae_bot.mono fun w hw ↦ (EReal.coe_toReal (wassersteinMoreauEnv_ne_top f γ w) hw).symm
    rw [show extendedIntegral P₀ (wassersteinMoreauEnv f γ) = extendedIntegral P₀ g from rfl,
      (extendedIntegral_congr_ae hae_eq).trans (extendedIntegral_coe_eq_integral hint)]
    exact EReal.bot_lt_coe _

/-- When `⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)`, the extended expectation equals the
Bochner integral of `(wassersteinMoreauEnv f γ ·).toReal`. -/
theorem extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal {P₀ : Measure E} [SFinite P₀]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) {γ : ℝ}
    (h : ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)) :
    extendedIntegral P₀ (wassersteinMoreauEnv f γ) =
      ((∫ w, (wassersteinMoreauEnv f γ w).toReal ∂P₀ : ℝ) : EReal) := by
  obtain ⟨hae_bot, hint⟩ := (bot_lt_extendedIntegral_wassersteinMoreauEnv_iff hf_meas hf_int γ).mp h
  exact (extendedIntegral_congr_ae (hae_bot.mono fun w hw ↦
    (EReal.coe_toReal (wassersteinMoreauEnv_ne_top f γ w) hw).symm)).trans
      (extendedIntegral_coe_eq_integral hint)

end MoreauPolish

/-! ### 4. Strong duality and finiteness criterion (Gao–Kleywegt 2023) -/

/-- Equivalence between finiteness of the growth-threshold infimum and existence of `γ ≥ 0` with
`⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)`. -/
theorem iInf_coe_lt_top_iff_exists_bot_lt {E : Type*} [Dist E] [MeasurableSpace E]
    {P₀ : Measure E} {f : E → ℝ} :
    (⨅ γ ∈ {γ : ℝ | 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)},
        ((γ : ℝ) : EReal)) < ⊤ ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ) := by simp [iInf_lt_iff]

section TruncatedGainPure
variable {E : Type*} [PseudoMetricSpace E]
private def truncatedGainSup (x₀ : E) (f : E → ℝ) (γ : ℝ) (B : ℕ) (w : E) : ℝ≥0∞ :=
  ⨆ (z : E) (_ : dist z x₀ ≤ B ∧ |f z| ≤ B), ENNReal.ofReal (f z - f w - γ * dist z w ^ 2)

private lemma truncatedGainSup_le (x₀ : E) (f : E → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (B : ℕ) (w : E) :
    truncatedGainSup x₀ f γ B w ≤ ENNReal.ofReal ((B : ℝ) + |f w|) :=
  iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal <| by
    linarith [mul_nonneg hγ (sq_nonneg (dist z w)), neg_abs_le (f w), le_abs_self (f z), hz.2]

private lemma truncatedGainSup_mono (x₀ : E) (f : E → ℝ) (γ : ℝ) :
    Monotone (fun B : ℕ ↦ truncatedGainSup x₀ f γ B) := fun _ _ hB _ ↦ iSup₂_le fun z ⟨hd, hf⟩ ↦
  le_iSup₂_of_le z ⟨hd.trans (Nat.cast_le.mpr hB), hf.trans (Nat.cast_le.mpr hB)⟩ le_rfl

private lemma iSup_truncatedGainSup_eq (x₀ : E) (f : E → ℝ) (γ : ℝ) (w : E) :
    (⨆ B : ℕ, truncatedGainSup x₀ f γ B w) =
      (((-f w : ℝ) : EReal) - wassersteinMoreauEnv f γ w).toENNReal := by
  let term : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z - f w - γ * dist z w ^ 2)
  have hsup : (⨆ B : ℕ, truncatedGainSup x₀ f γ B w) = ⨆ z : E, term z := by
    refine le_antisymm (iSup_le fun B ↦ iSup₂_le fun z _ ↦ le_iSup term z) (iSup_le fun z ↦ ?_)
    have hB : max (dist z x₀) |f z| ≤ (Nat.ceil (max (dist z x₀) |f z|) : ℝ) := Nat.le_ceil _
    exact le_iSup_of_le (Nat.ceil (max (dist z x₀) |f z|)) <| le_iSup₂_of_le z
      ⟨(le_max_left _ _).trans hB, (le_max_right _ _).trans hB⟩ le_rfl
  rw [hsup]; refine le_antisymm (iSup_le fun z ↦ ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · have hsub := EReal.sub_le_sub (le_refl ((-f w : ℝ) : EReal))
      (iInf_le (fun z' : E ↦ ((γ * dist z' w ^ 2 - f z' : ℝ) : EReal)) z)
    rw [← EReal.coe_sub, show -f w - (γ * dist z w ^ 2 - f z) =
      f z - f w - γ * dist z w ^ 2 by ring] at hsub
    have h1 := EReal.toENNReal_le_toENNReal hsub; rwa [EReal.real_coe_toENNReal] at h1
  · cases c with
    | top => exact (not_top_lt hc).elim
    | coe c =>
      have hlt_inf : wassersteinMoreauEnv f γ w < ((-f w - (c : ℝ) : ℝ) : EReal) := by
        cases hval : wassersteinMoreauEnv f γ w with
        | top => exact absurd hval (wassersteinMoreauEnv_ne_top f γ w)
        | bot => exact EReal.bot_lt_coe _
        | coe y =>
          rw [hval, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hc
          have hpos : 0 < -f w - y := by
            by_contra hnp; push Not at hnp; rw [ENNReal.ofReal_of_nonpos hnp] at hc
            exact not_lt_bot hc
          have hc_lt : (c : ℝ) < -f w - y := (ENNReal.ofReal_lt_ofReal_iff hpos).mp
            (by simpa [ENNReal.ofReal_coe_nnreal] using hc)
          rw [EReal.coe_lt_coe_iff]; linarith
      rw [wassersteinMoreauEnv_apply, iInf_lt_iff] at hlt_inf
      obtain ⟨z, hz⟩ := hlt_inf; rw [EReal.coe_lt_coe_iff] at hz
      have hcz : (c : ℝ) < f z - f w - γ * dist z w ^ 2 := by linarith
      exact (ENNReal.ofReal_coe_nnreal ▸
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg c)).mpr hcz).trans_le
          (le_iSup term z)
end TruncatedGainPure

section SepSetAux
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
private def integrableCouplingSet (P₀ : Measure E) (f : E → ℝ) : Set (Measure (E × E)) :=
  {π | TauCeti.IsCoupling π π.fst P₀ ∧
    Integrable (fun z : E × E ↦ dist z.1 z.2 ^ 2) π ∧ Integrable (fun z : E × E ↦ f z.1) π}

private def borelSepSet (P₀ : Measure E) (r mStar : ℝ) (f : E → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ (π : Measure (E × E)) (t v : ℝ), π ∈ integrableCouplingSet P₀ f ∧
    ∫ p, dist p.1 p.2 ^ 2 ∂π < t ∧ v < ∫ p, f p.1 ∂π ∧ z = (t - r ^ 2, mStar - v)}

private lemma borelSepSet_convex (P₀ : Measure E) (r mStar : ℝ) (f : E → ℝ) :
    Convex ℝ (borelSepSet P₀ r mStar f) := by
  rintro _ ⟨π₁, t₁, v₁, hπ₁, ht₁, hv₁, rfl⟩ _ ⟨π₂, t₂, v₂, hπ₂, ht₂, hv₂, rfl⟩ a b ha hb hab
  let π : Measure (E × E) := ENNReal.ofReal a • π₁ + ENNReal.ofReal b • π₂
  have hπ_snd : π.snd = P₀ := by
    have h := ((hπ₁.1.smul (ENNReal.ofReal a)).add (hπ₂.1.smul (ENNReal.ofReal b))).snd_eq
    rwa [← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul] at h
  have hπ_mem : π ∈ integrableCouplingSet P₀ f := ⟨⟨rfl, hπ_snd⟩,
    (hπ₁.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hπ₂.2.1.smul_measure ENNReal.ofReal_ne_top),
    (hπ₁.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hπ₂.2.2.smul_measure ENNReal.ofReal_ne_top)⟩
  have hint_comb {g : E × E → ℝ} (hg₁ : Integrable g π₁) (hg₂ : Integrable g π₂) :
      ∫ p, g p ∂π = a * ∫ p, g p ∂π₁ + b * ∫ p, g p ∂π₂ := by
    rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
        (hg₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  have hlin {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < y₁) (hy : x₂ < y₂) :
      a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hy]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
        (mul_le_mul_of_nonneg_left hy.le hb)
  refine ⟨π, a * t₁ + b * t₂, a * v₁ + b * v₂, hπ_mem,
    (hint_comb hπ₁.2.1 hπ₂.2.1).trans_lt (hlin ht₁ ht₂),
    (hlin hv₁ hv₂).trans_eq (hint_comb hπ₁.2.2 hπ₂.2.2).symm,
    Prod.ext ?_ ?_⟩ <;> simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  · rw [show a * t₁ + b * t₂ - r ^ 2 = a * t₁ + b * t₂ - (a + b) * r ^ 2 by rw [hab, one_mul]]; ring
  · rw [show mStar - (a * v₁ + b * v₂) = (a + b) * mStar - (a * v₁ + b * v₂) by rw [hab, one_mul]]
    ring

private lemma borelSepSet_isOpen (P₀ : Measure E) (r mStar : ℝ) (f : E → ℝ) :
    IsOpen (borelSepSet P₀ r mStar f) := by
  rw [Metric.isOpen_iff]; rintro _ ⟨π, t₀, v₀, hπ, ht₀, hv₀, rfl⟩
  let δ : ℝ := min (t₀ - ∫ p, dist p.1 p.2 ^ 2 ∂π) ((∫ p, f p.1 ∂π) - v₀)
  refine ⟨δ, lt_min (sub_pos.mpr ht₀) (sub_pos.mpr hv₀), fun z hz_ball ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz_ball
  obtain ⟨h0, h1⟩ := hz_ball; rw [abs_lt] at h0 h1
  exact ⟨π, r ^ 2 + z.1, mStar - z.2, hπ,
    by linarith [min_le_left (t₀ - ∫ p, dist p.1 p.2 ^ 2 ∂π) ((∫ p, f p.1 ∂π) - v₀)],
    by linarith [min_le_right (t₀ - ∫ p, dist p.1 p.2 ^ 2 ∂π) ((∫ p, f p.1 ∂π) - v₀)],
    Prod.ext (by ring) (by ring)⟩

private lemma integrable_dist_sq_of_hasFiniteMoment [BorelSpace E] {P : Measure E}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) (x₀ : E) :
    Integrable (fun w : E ↦ dist w x₀ ^ 2) P :=
  (memLp_dist_iff_memLp_edist.mpr
    (hP.memLp measurable_edist_right.aestronglyMeasurable)).integrable_sq
end SepSetAux

section BorelDuality
variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
private lemma diagonalCoupling_mem_integrableCouplingSet {P₀ : Measure E} {f : E → ℝ}
    (hf_int : Integrable f P₀) : P₀.diagonalCoupling ∈ integrableCouplingSet P₀ f := by
  have hdiag := P₀.isCoupling_diagonalCoupling
  refine ⟨⟨rfl, hdiag.snd_eq⟩, ?_, hdiag.integrable_comp_fst hf_int⟩
  rw [← P₀.measurePreserving_diagonal.map_eq, integrable_map_measure
    (g := fun z : E × E ↦ dist z.1 z.2 ^ 2)
    (by fun_prop : Measurable fun z : E × E ↦ dist z.1 z.2 ^ 2).aestronglyMeasurable
    (measurable_id'.prodMk measurable_id').aemeasurable]; simp [Function.comp_def]

private lemma integral_dist_sq_diagonalCoupling (P₀ : Measure E) :
    ∫ z, dist z.1 z.2 ^ 2 ∂P₀.diagonalCoupling = 0 := by
  rw [← P₀.measurePreserving_diagonal.map_eq, integral_map (f := fun z : E × E ↦ dist z.1 z.2 ^ 2)
    (measurable_id'.prodMk measurable_id').aemeasurable
    (by fun_prop : Measurable fun z : E × E ↦ dist z.1 z.2 ^ 2).aestronglyMeasurable]; simp

private lemma borelSepSet_nonempty {P₀ : Measure E} (r mStar : ℝ) {f : E → ℝ}
    (hf_int : Integrable f P₀) : (borelSepSet P₀ r mStar f).Nonempty := by
  refine ⟨(1 - r ^ 2, mStar - ((∫ w, f w ∂P₀) - 1)), P₀.diagonalCoupling, 1,
    (∫ w, f w ∂P₀) - 1, diagonalCoupling_mem_integrableCouplingSet hf_int,
    by simp [integral_dist_sq_diagonalCoupling], ?_, rfl⟩
  rw [P₀.isCoupling_diagonalCoupling.integral_comp_fst hf_int.aestronglyMeasurable]; linarith

private lemma lintegral_ofReal_dist_sq_eq_eLpNorm_sq (π : Measure (E × E)) :
    ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π =
      eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ 2 := by
  have hcongr : (fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) =
      fun z ↦ ‖edist z.1 z.2‖ₑ ^ 2 := funext fun z ↦ by
    rw [eNorm_eq_self, edist_dist, ENNReal.ofReal_pow dist_nonneg]
  rw [hcongr]; simpa using TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (by decide : (2 : ℕ) ≠ 0)
    (measurable_edist (α := E)).aestronglyMeasurable

private lemma wassersteinEDist_two_le_of_integral_dist_sq_le {P P₀ : Measure E}
    {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π P P₀)
    (hint : Integrable (fun z : E × E ↦ dist z.1 z.2 ^ 2) π) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∫ z, dist z.1 z.2 ^ 2 ∂π ≤ r ^ 2) :
    TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r := by
  have hsq : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ 2 ≤ ENNReal.ofReal r ^ 2 := by
    rw [← lintegral_ofReal_dist_sq_eq_eLpNorm_sq,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_pow hr]; exact ENNReal.ofReal_le_ofReal hle
  exact (TauCeti.wassersteinEDist_le hπ 2).trans <|
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
      (by simpa [ENNReal.rpow_two] using hsq)

/-- **Weak Wasserstein duality for general Borel reference measures** (`0 ≤ r`, `0 ≤ γ`). -/
theorem extendedIntegral_le_sub_wassersteinMoreauEnv {P₀ : Measure E} [IsProbabilityMeasure P₀]
    {r : ℝ} (hr : 0 ≤ r) {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    {P : Measure E} (hP : P ∈ wassersteinMomentBall 2 P₀ r) {γ : ℝ} (hγ : 0 ≤ γ) :
    extendedIntegral P (fun w ↦ (f w : EReal)) ≤
      ((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ) := by
  rcases eq_bot_or_bot_lt (extendedIntegral P₀ (wassersteinMoreauEnv f γ)) with hbot | hbot_lt
  · rw [hbot, EReal.coe_sub_bot]; exact le_top
  have hP_prob : IsProbabilityMeasure P := hP.1
  obtain ⟨hae_bot, hg_int⟩ :=
    (bot_lt_extendedIntegral_wassersteinMoreauEnv_iff hf_meas hf_int γ).mp hbot_lt
  rw [extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal hf_meas hf_int hbot_lt,
    ← EReal.coe_sub]
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top P P₀ ⟨P.prod P₀, TauCeti.isCoupling_prod P P₀⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hlint_le : ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π ≤ ENNReal.ofReal (r ^ 2) := by
    rw [lintegral_ofReal_dist_sq_eq_eLpNorm_sq, hπ_eq, ENNReal.ofReal_pow hr]
    exact pow_le_pow_left hP.2.2 2
  have hdist_int : Integrable (fun z : E × E ↦ dist z.1 z.2 ^ 2) π :=
    ⟨(by fun_prop : Measurable fun z : E × E ↦ dist z.1 z.2 ^ 2).aestronglyMeasurable,
      by simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using
        hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hdist_le : ∫ z, dist z.1 z.2 ^ 2 ∂π ≤ r ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hdist_int.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg r) hlint_le
  let U : E × E → ℝ := fun z ↦ γ * dist z.1 z.2 ^ 2 - (wassersteinMoreauEnv f γ z.2).toReal
  have hU_int : Integrable U π := (hdist_int.const_mul γ).sub (hπ.integrable_comp_snd hg_int)
  have hae_le : ∀ᵐ z ∂π, f z.1 ≤ U z := by
    filter_upwards [hπ.measurePreserving_snd.quasiMeasurePreserving.ae hae_bot] with z hz
    have h1 : wassersteinMoreauEnv f γ z.2 ≤ ((γ * dist z.1 z.2 ^ 2 - f z.1 : ℝ) : EReal) :=
      iInf_le _ z.1
    rw [← EReal.coe_toReal (wassersteinMoreauEnv_ne_top f γ z.2) hz, EReal.coe_le_coe_iff] at h1
    change f z.1 ≤ γ * dist z.1 z.2 ^ 2 - (wassersteinMoreauEnv f γ z.2).toReal; linarith
  have hf_pos_fin : (∫⁻ w, ENNReal.ofReal (f w) ∂P) ≠ ⊤ := by
    rw [← hπ.lintegral_comp_fst (f := fun w ↦ ENNReal.ofReal (f w))
      (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable]
    refine ne_top_of_le_ne_top hU_int.hasFiniteIntegral.ne <|
      (lintegral_mono_ae (hae_le.mono fun z hz ↦ ENNReal.ofReal_le_ofReal hz)).trans <|
        lintegral_mono fun z ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  by_cases hf_neg_top : (∫⁻ w, ENNReal.ofReal (-f w) ∂P) = ⊤
  · have hneg_eq : (fun w ↦ (-(f w : EReal)).toENNReal) = fun w ↦ ENNReal.ofReal (-f w) :=
      funext fun w ↦ by rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [extendedIntegral_def, hneg_eq, hf_neg_top, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  have hfP_int : Integrable f P := by
    have hbound (w : E) : ‖f w‖ₑ ≤ ENNReal.ofReal (f w) + ENNReal.ofReal (-f w) := by
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (f w) with hw | hw <;> simp [abs_of_nonneg, abs_of_nonpos, hw]
    exact ⟨hf_meas.aestronglyMeasurable, (lintegral_mono hbound).trans_lt <|
      (lintegral_add_left (ENNReal.measurable_ofReal.comp hf_meas) _).trans_lt <|
        ENNReal.add_lt_top.mpr ⟨hf_pos_fin.lt_top, Ne.lt_top hf_neg_top⟩⟩
  rw [extendedIntegral_coe_eq_integral hfP_int, EReal.coe_le_coe_iff,
    ← hπ.integral_comp_fst hfP_int.aestronglyMeasurable]
  have hint_le := integral_mono_ae (hπ.integrable_comp_fst hfP_int) hU_int hae_le
  have hU_val : ∫ z, U z ∂π =
      γ * ∫ z, dist z.1 z.2 ^ 2 ∂π - ∫ w, (wassersteinMoreauEnv f γ w).toReal ∂P₀ := by
    dsimp only [U]
    rw [integral_sub (hdist_int.const_mul γ) (hπ.integrable_comp_snd hg_int),
      integral_const_mul, hπ.integral_comp_snd hg_int.aestronglyMeasurable]
  linarith [hint_le, hU_val, mul_le_mul_of_nonneg_left hdist_le hγ]

/-- **Sup–inf weak Wasserstein duality** for `0 ≤ r`. -/
theorem iSup_extendedIntegral_wassersteinMomentBall_two_le_iInf {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 ≤ r) {f : E → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f P₀) :
    (⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) ≤
      ⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ)) :=
  iSup₂_le fun _ hP ↦ le_iInf₂ fun _ hγ ↦
    extendedIntegral_le_sub_wassersteinMoreauEnv hr hf_meas hf_int hP hγ

private lemma exists_multiplier_integrableCouplingSet {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f P₀) {mStar : ℝ}
    (hmStar : (⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) ≤
      (mStar : EReal)) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ π ∈ integrableCouplingSet P₀ f,
      γ * r ^ 2 + ∫ z, (f z.1 - γ * dist z.1 z.2 ^ 2) ∂π ≤ mStar := by
  have h0_not_mem : (0 : ℝ × ℝ) ∉ borelSepSet P₀ r mStar f := by
    rintro ⟨π, t, v, hπ, ht, hv, heq⟩
    have ht_eq : t = r ^ 2 := sub_eq_zero.mp (congrArg Prod.fst heq).symm
    have hv_eq : v = mStar := (sub_eq_zero.mp (congrArg Prod.snd heq).symm).symm
    have hπ_prob : IsProbabilityMeasure π := hπ.1.isProbabilityMeasure_of_right
    have hfst_prob : IsProbabilityMeasure π.fst := ⟨by rw [Measure.fst_univ, measure_univ]⟩
    have hW := wassersteinEDist_two_le_of_integral_dist_sq_le hπ.1 hπ.2.1 hr.le (ht_eq ▸ ht.le)
    have hmom := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hP₀).2 <| by
        rw [TauCeti.wassersteinEDist_comm measurable_edist]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hf_fst :=
      (integrable_map_measure hf_meas.aestronglyMeasurable measurable_fst.aemeasurable).mpr hπ.2.2
    have hle : ∫ w, f w ∂π.fst ≤ mStar := EReal.coe_le_coe_iff.mp <|
      (extendedIntegral_coe_eq_integral hf_fst).symm.trans_le <|
        (le_iSup₂ (f := fun P _ ↦ extendedIntegral P (fun w ↦ (f w : EReal)))
          π.fst ⟨hfst_prob, hmom, hW⟩).trans hmStar
    rw [← hπ.1.integral_comp_fst hf_fst.aestronglyMeasurable] at hle; linarith
  obtain ⟨φ, hφW⟩ := geometric_hahn_banach_point_open (borelSepSet_convex P₀ r mStar f)
    (borelSepSet_isOpen P₀ r mStar f) h0_not_mem
  let c : ℝ := φ (1, 0); let d : ℝ := φ (0, 1)
  have hphi_eq (x y : ℝ) : φ (x, y) = c * x + d * y := by
    rw [show (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) from
      Prod.ext (by simp) (by simp), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hcd_ne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0; rw [not_or, not_ne_iff, not_ne_iff] at h0
    obtain ⟨z₀, hz₀⟩ := borelSepSet_nonempty r mStar hf_int; have hlt := hφW z₀ hz₀
    rw [map_zero, ← Prod.eta z₀, hphi_eq, h0.1, h0.2, zero_mul, zero_mul, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hsep {π : Measure (E × E)} (hπ : π ∈ integrableCouplingSet P₀ f) {t v : ℝ}
      (ht : ∫ p, dist p.1 p.2 ^ 2 ∂π ≤ t) (hv : v ≤ ∫ p, f p.1 ∂π) :
      0 ≤ c * (t - r ^ 2) + d * (mStar - v) := by
    refine neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)
    let K : ℝ := |c| + |d| + 1; have hK : 0 < K := by positivity
    have hδ : 0 < η / K := div_pos hη hK
    have hlt := hφW _ ⟨π, t + η / K, v - η / K, hπ, ht.trans_lt (lt_add_of_pos_right t hδ),
      (sub_lt_self v hδ).trans_le hv, rfl⟩
    rw [map_zero, hphi_eq] at hlt
    have hcd_le : (c + d) * (η / K) ≤ K * (η / K) :=
      mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [le_abs_self c, le_abs_self d]) hδ.le
    linarith [mul_div_cancel₀ η hK.ne']
  let π₀ := P₀.diagonalCoupling
  have hπ₀_mem := diagonalCoupling_mem_integrableCouplingSet (f := f) hf_int
  have hπ₀_dist := integral_dist_sq_diagonalCoupling P₀
  let v₀ : ℝ := ∫ w, f w ∂P₀
  have hπ₀_f : ∫ p, f p.1 ∂π₀ = v₀ :=
    P₀.isCoupling_diagonalCoupling.integral_comp_fst hf_int.aestronglyMeasurable
  have hc_nonneg : 0 ≤ c := by
    by_contra hc; push Not at hc
    let t : ℝ := r ^ 2 + (|d * (mStar - v₀)| + 1) / (-c)
    have ht0 : 0 ≤ t := add_nonneg (sq_nonneg r) (div_nonneg (by positivity) (neg_pos.mpr hc).le)
    have hle := hsep hπ₀_mem (by linarith : ∫ p, dist p.1 p.2 ^ 2 ∂π₀ ≤ t) hπ₀_f.ge
    have hne : c ≠ 0 := hc.ne
    have hneg : c * (t - r ^ 2) = -(|d * (mStar - v₀)| + 1) := by
      rw [show t - r ^ 2 = (|d * (mStar - v₀)| + 1) / (-c) by dsimp [t]; ring]; field_simp
    linarith [le_abs_self (d * (mStar - v₀))]
  have hd_pos : 0 < d := by
    by_contra hd; push Not at hd; rcases eq_or_lt_of_le hd with hd_eq | hd_neg
    · have hc_pos := lt_of_le_of_ne hc_nonneg (hcd_ne.resolve_right (not_ne_iff.mpr hd_eq)).symm
      have hle := hsep hπ₀_mem hπ₀_dist.le hπ₀_f.ge
      rw [hd_eq, zero_mul, add_zero, zero_sub] at hle; nlinarith [sq_pos_of_pos hr]
    · let v : ℝ := min v₀ (mStar - (|c * r ^ 2| + 1) / (-d))
      have hle := hsep hπ₀_mem hπ₀_dist.le (hπ₀_f.symm ▸ min_le_left _ _ : v ≤ ∫ p, f p.1 ∂π₀)
      have hv_r : v ≤ mStar - (|c * r ^ 2| + 1) / (-d) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (|c * r ^ 2| + 1) / (-d) ≤ mStar - v)
        (neg_pos.mpr hd_neg).le
      have hne : d ≠ 0 := hd_neg.ne
      have heq : (-d) * ((|c * r ^ 2| + 1) / (-d)) = |c * r ^ 2| + 1 := by field_simp
      linarith [neg_abs_le (c * r ^ 2), hmul, heq, hle]
  refine ⟨c / d, div_nonneg hc_nonneg hd_pos.le, fun π hπ ↦ ?_⟩
  have hdiv := mul_nonneg (inv_nonneg.mpr hd_pos.le) (hsep hπ le_rfl le_rfl)
  have hne : d ≠ 0 := hd_pos.ne'
  have hrew : d⁻¹ * (c * ((∫ p, dist p.1 p.2 ^ 2 ∂π) - r ^ 2) + d * (mStar - ∫ p, f p.1 ∂π)) =
      (c / d) * ((∫ p, dist p.1 p.2 ^ 2 ∂π) - r ^ 2) + (mStar - ∫ p, f p.1 ∂π) := by field_simp
  have hint_sub : ∫ p, (f p.1 - (c / d) * dist p.1 p.2 ^ 2) ∂π =
      (∫ p, f p.1 ∂π) - (c / d) * ∫ p, dist p.1 p.2 ^ 2 ∂π := by
    rw [integral_sub hπ.2.2 (hπ.2.1.const_mul (c / d)), integral_const_mul]
  linarith [hrew ▸ hdiv, hint_sub]

private lemma nullMeasurable_truncatedGainSup (x₀ : E) {f : E → ℝ} (hf_meas : Measurable f)
    (γ : ℝ) (B : ℕ) (μ : Measure E) [SFinite μ] : NullMeasurable (truncatedGainSup x₀ f γ B) μ := by
  have hnull (a : ℝ≥0∞) : NullMeasurableSet (truncatedGainSup x₀ f γ B ⁻¹' Set.Ioi a) μ := by
    let S : Set (E × E) := {p | dist p.1 x₀ ≤ B ∧ |f p.1| ≤ B ∧
      a < ENNReal.ofReal (f p.1 - f p.2 - γ * dist p.1 p.2 ^ 2)}
    have hS_meas : MeasurableSet S :=
      (measurableSet_le (by fun_prop : Measurable fun p : E × E ↦ dist p.1 x₀)
        measurable_const).inter <|
      (measurableSet_le (by fun_prop : Measurable fun p : E × E ↦ |f p.1|)
        measurable_const).inter (measurableSet_lt measurable_const (by fun_prop :
          Measurable fun p : E × E ↦ ENNReal.ofReal (f p.1 - f p.2 - γ * dist p.1 p.2 ^ 2)))
    have himg : truncatedGainSup x₀ f γ B ⁻¹' Set.Ioi a = Prod.snd '' S := by
      ext w; simp only [mem_preimage, mem_Ioi, truncatedGainSup, lt_iSup_iff, mem_image,
        Prod.exists, S, mem_ofPred_eq]
      exact ⟨fun ⟨z, ⟨hd, hfb⟩, hlt⟩ ↦ ⟨z, w, ⟨hd, hfb, hlt⟩, rfl⟩,
        fun ⟨z, _, ⟨hd, hfb, hlt⟩, hw⟩ ↦ hw ▸ ⟨z, ⟨hd, hfb⟩, hlt⟩⟩
    rw [himg]; exact (hS_meas.analyticSet_image measurable_snd).nullMeasurableSet μ
  exact measurable_of_Ioi hnull

private lemma lintegral_truncatedGainSup_le_of_multiplier {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (x₀ : E) {r : ℝ} {f : E → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f P₀) {mStar γ : ℝ} (hγ : 0 ≤ γ)
    (hmult : ∀ π ∈ integrableCouplingSet P₀ f,
      γ * r ^ 2 + ∫ z, (f z.1 - γ * dist z.1 z.2 ^ 2) ∂π ≤ mStar) (B : ℕ) :
    0 ≤ mStar - γ * r ^ 2 - ∫ w, f w ∂P₀ ∧ ∫⁻ w, truncatedGainSup x₀ f γ B w ∂P₀ ≤
      ENNReal.ofReal (mStar - γ * r ^ 2 - ∫ w, f w ∂P₀) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure P₀
  let ΔB := truncatedGainSup x₀ f γ B
  have hΔ_ae := (nullMeasurable_truncatedGainSup x₀ hf_meas γ B P₀).aemeasurable
  let dB : E → ℝ := hΔ_ae.ennreal_toReal.mk (fun w ↦ (ΔB w).toReal)
  have hdB_meas : Measurable dB := hΔ_ae.ennreal_toReal.measurable_mk
  have hdB_ae : (fun w ↦ (ΔB w).toReal) =ᵐ[P₀] dB := hΔ_ae.ennreal_toReal.ae_eq_mk
  have hΔ_ne_top (w : E) : ΔB w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (truncatedGainSup_le x₀ f hγ B w)
  have hdB_int : Integrable dB P₀ := by
    refine ((integrable_const (B : ℝ)).add hf_int.abs).mono' hdB_meas.aestronglyMeasurable ?_
    filter_upwards [hdB_ae] with w hw
    rw [← hw, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (truncatedGainSup_le x₀ f hγ B w)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  have hdB_le : ∫ w, dB w ∂P₀ ≤ mStar - γ * r ^ 2 - ∫ w, f w ∂P₀ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let R : Set (E × E) := {p |
      (dist p.2 x₀ ≤ B ∧ |f p.2| ≤ B ∧ dB p.1 - δ ≤ f p.2 - f p.1 - γ * dist p.2 p.1 ^ 2) ∨
      (p.2 = p.1 ∧ dB p.1 ≤ δ)}
    have hR_meas : MeasurableSet R :=
      ((measurableSet_le (by fun_prop : Measurable fun p : E × E ↦ dist p.2 x₀)
          measurable_const).inter <|
        (measurableSet_le (by fun_prop : Measurable fun p : E × E ↦ |f p.2|)
          measurable_const).inter
        (measurableSet_le (by fun_prop : Measurable fun p : E × E ↦ dB p.1 - δ)
          (by fun_prop : Measurable fun p : E × E ↦ f p.2 - f p.1 - γ * dist p.2 p.1 ^ 2))).union <|
      (measurableSet_eq_fun measurable_snd measurable_fst).inter
        (measurableSet_le (by fun_prop : Measurable fun p : E × E ↦ dB p.1) measurable_const)
    obtain ⟨g, hg_meas, hg_ae⟩ := hR_meas.analyticSet.exists_measurable_ae_uniformization P₀
    have hae_good : ∀ᵐ w ∂P₀,
        (dist (g w) x₀ ≤ B ∧ |f (g w)| ≤ B ∧
          dB w - δ ≤ f (g w) - f w - γ * dist (g w) w ^ 2) ∨ (g w = w ∧ dB w ≤ δ) := by
      filter_upwards [hdB_ae, hg_ae] with w hw hgw
      refine hgw ?_; rcases le_or_gt (dB w) δ with hle_δ | hgt_δ
      · exact ⟨(w, w), Or.inr ⟨rfl, hle_δ⟩, rfl⟩
      · have hlt_Δ : ENNReal.ofReal (dB w - δ) < ΔB w := by
          rw [← ENNReal.ofReal_toReal (hΔ_ne_top w), hw]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        simp only [ΔB, truncatedGainSup, lt_iSup_iff] at hlt_Δ
        obtain ⟨z, ⟨hz_d, hz_f⟩, hz_lt⟩ := hlt_Δ
        have hz_real : dB w - δ ≤ f z - f w - γ * dist z w ^ 2 := by
          by_contra hnot; push Not at hnot
          exact not_le_of_gt hz_lt (ENNReal.ofReal_le_ofReal hnot.le)
        exact ⟨(w, z), Or.inl ⟨hz_d, hz_f, hz_real⟩, rfl⟩
    have hae_bds : ∀ᵐ w ∂P₀,
        dist (g w) w ^ 2 ≤ 2 * (B : ℝ) ^ 2 + 2 * dist w x₀ ^ 2 ∧
          |f (g w)| ≤ (B : ℝ) + |f w| ∧
          f w + dB w - δ ≤ f (g w) - γ * dist (g w) w ^ 2 :=
      hae_good.mono fun w hw ↦ by
        rcases hw with ⟨hd, hfb, hineq⟩ | ⟨heq, hle_δ⟩
        · have htri : dist (g w) w ≤ dist (g w) x₀ + dist w x₀ := by
            simpa [dist_comm x₀ w] using dist_triangle (g w) x₀ w
          have h2 := pow_le_pow_left₀ dist_nonneg (htri.trans (by linarith) :
            dist (g w) w ≤ (B : ℝ) + dist w x₀) 2
          exact ⟨by nlinarith [sq_nonneg ((B : ℝ) - dist w x₀)],
            by linarith [abs_nonneg (f w)], by linarith⟩
        · rw [heq, dist_self, sq, zero_mul]; exact ⟨by positivity, by linarith, by linarith⟩
    have hpair_meas : Measurable fun w ↦ (g w, w) := hg_meas.prodMk measurable_id
    have hdist_g_int : Integrable (fun w ↦ dist (g w) w ^ 2) P₀ :=
      ((integrable_const _).add
        ((integrable_dist_sq_of_hasFiniteMoment hP₀ x₀).const_mul 2)).mono'
        (by fun_prop : Measurable fun w ↦ dist (g w) w ^ 2).aestronglyMeasurable
        (hae_bds.mono fun w hw ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hw.1)
    have hf_g_int : Integrable (fun w ↦ f (g w)) P₀ :=
      ((integrable_const (B : ℝ)).add hf_int.abs).mono' (hf_meas.comp hg_meas).aestronglyMeasurable
        (hae_bds.mono fun w hw ↦ by rw [Real.norm_eq_abs]; exact hw.2.1)
    have hπ_bound := hmult (P₀.map fun w ↦ (g w, w))
      ⟨⟨rfl, (Measure.snd_map_prodMk hg_meas measurable_id).trans Measure.map_id⟩,
        (integrable_map_measure (g := fun z : E × E ↦ dist z.1 z.2 ^ 2)
          (by fun_prop : Measurable fun z : E × E ↦ dist z.1 z.2 ^ 2).aestronglyMeasurable
          hpair_meas.aemeasurable).mpr hdist_g_int,
        (integrable_map_measure (hf_meas.comp measurable_fst).aestronglyMeasurable
          hpair_meas.aemeasurable).mpr hf_g_int⟩
    rw [integral_map (f := fun z : E × E ↦ f z.1 - γ * dist z.1 z.2 ^ 2) hpair_meas.aemeasurable
      (by fun_prop : Measurable fun z : E × E ↦ f z.1 - γ * dist z.1 z.2 ^ 2).aestronglyMeasurable]
      at hπ_bound
    have hint_low : ∫ w, (f w + dB w - δ) ∂P₀ ≤ ∫ w, (f (g w) - γ * dist (g w) w ^ 2) ∂P₀ :=
      integral_mono_ae ((hf_int.add hdB_int).sub (integrable_const δ))
        (hf_g_int.sub (hdist_g_int.const_mul γ)) (hae_bds.mono fun _ hw ↦ hw.2.2)
    rw [integral_sub (f := fun w ↦ f w + dB w) (hf_int.add hdB_int) (integrable_const δ),
      integral_add hf_int hdB_int, integral_const, probReal_univ, one_smul] at hint_low; linarith
  have hdB_nonneg : 0 ≤ᵐ[P₀] dB := hdB_ae.mono fun w hw ↦ hw ▸ ENNReal.toReal_nonneg
  refine ⟨(integral_nonneg_of_ae hdB_nonneg).trans hdB_le, ?_⟩
  have hlint_eq : ∫⁻ w, ΔB w ∂P₀ = ∫⁻ w, ENNReal.ofReal (dB w) ∂P₀ :=
    lintegral_congr_ae <| hdB_ae.mono fun w hw ↦ by
      dsimp only at hw ⊢; rw [← hw, ENNReal.ofReal_toReal (hΔ_ne_top w)]
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hdB_int hdB_nonneg]
  exact ENNReal.ofReal_le_ofReal hdB_le

/-- **Dual attainment** when `0 < r` and the primal supremum is `< ⊤`. -/
theorem exists_isLeast_dual_wassersteinMomentBall_two_of_lt_top {P₀ : Measure E}
    [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    (hlt : (⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) < ⊤) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ) ∧
      IsLeast ((fun mu : ℝ ↦ (((mu * r ^ 2 : ℝ) : EReal) -
        extendedIntegral P₀ (wassersteinMoreauEnv f mu))) '' Set.Ici (0 : ℝ))
        (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ)) ∧
      (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ)) =
        ⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal)) := by
  let M : EReal := ⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))
  have hM_gt_bot : ⊥ < M := (EReal.bot_lt_coe (∫ w, f w ∂P₀)).trans_le <|
    (extendedIntegral_coe_eq_integral hf_int).symm.trans_le <|
      le_iSup₂ (f := fun P _ ↦ extendedIntegral P (fun w ↦ (f w : EReal))) P₀
        (self_mem_wassersteinMomentBall hP₀ r)
  let mStar : ℝ := M.toReal
  have hM_eq : M = (mStar : EReal) := (EReal.coe_toReal hlt.ne hM_gt_bot.ne').symm
  obtain ⟨γ, hγ, hmult⟩ := exists_multiplier_integrableCouplingSet hP₀ hr hf_meas hf_int hM_eq.le
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P₀
  have hB_bound := fun B : ℕ ↦
    lintegral_truncatedGainSup_le_of_multiplier hP₀ x₀ hf_meas hf_int hγ hmult B
  let Ψ : E → ℝ≥0∞ := fun w ↦ (((-f w : ℝ) : EReal) - wassersteinMoreauEnv f γ w).toENNReal
  have hΨ_eq : (fun w ↦ ⨆ B : ℕ, truncatedGainSup x₀ f γ B w) = Ψ :=
    funext fun w ↦ iSup_truncatedGainSup_eq x₀ f γ w
  have hΔ_ae (B : ℕ) : AEMeasurable (truncatedGainSup x₀ f γ B) P₀ :=
    (nullMeasurable_truncatedGainSup x₀ hf_meas γ B P₀).aemeasurable
  have hΨ_lint : ∫⁻ w, Ψ w ∂P₀ ≤ ENNReal.ofReal (mStar - γ * r ^ 2 - ∫ w, f w ∂P₀) := by
    rw [← hΨ_eq, lintegral_iSup' hΔ_ae
      (.of_forall fun w _ _ hB ↦ truncatedGainSup_mono x₀ f γ hB w)]
    exact iSup_le fun B ↦ (hB_bound B).2
  have hΨ_ae : AEMeasurable Ψ P₀ := hΨ_eq ▸ AEMeasurable.iSup hΔ_ae
  have hΨ_fin : ∫⁻ w, Ψ w ∂P₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΨ_lint
  have hae_Ψ_lt_top : ∀ᵐ w ∂P₀, Ψ w < ⊤ := ae_lt_top' hΨ_ae hΨ_fin
  have hae_ne_bot : ∀ᵐ w ∂P₀, wassersteinMoreauEnv f γ w ≠ ⊥ := by
    filter_upwards [hae_Ψ_lt_top] with w hw hbot
    dsimp only [Ψ] at hw; rw [hbot, EReal.coe_sub_bot, EReal.toENNReal_top] at hw
    exact lt_irrefl _ hw
  have hΨ_int := integrable_toReal_of_lintegral_ne_top hΨ_ae hΨ_fin
  have hae_toReal_eq : (fun w ↦ (wassersteinMoreauEnv f γ w).toReal) =ᵐ[P₀]
      fun w ↦ -f w - (Ψ w).toReal := by
    filter_upwards [hae_ne_bot] with w hw
    have h1 := wassersteinMoreauEnv_le_neg f γ w
    rw [← EReal.coe_toReal (wassersteinMoreauEnv_ne_top f γ w) hw, EReal.coe_le_coe_iff] at h1
    dsimp only [Ψ]; rw [← EReal.coe_toReal (wassersteinMoreauEnv_ne_top f γ w) hw, EReal.toReal_coe,
      ← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal (by linarith)]; ring
  have hg_int := (hf_int.neg.sub hΨ_int).congr hae_toReal_eq.symm
  have hbot_lt :=
    (bot_lt_extendedIntegral_wassersteinMoreauEnv_iff hf_meas hf_int γ).mpr ⟨hae_ne_bot, hg_int⟩
  have hΨ_int_le : ∫ w, (Ψ w).toReal ∂P₀ ≤ mStar - γ * r ^ 2 - ∫ w, f w ∂P₀ := by
    rw [integral_toReal hΨ_ae hae_Ψ_lt_top]
    exact ENNReal.toReal_le_of_le_ofReal (hB_bound 0).1 hΨ_lint
  have hg_int_ge : γ * r ^ 2 - mStar ≤ ∫ w, (wassersteinMoreauEnv f γ w).toReal ∂P₀ := by
    rw [integral_congr_ae hae_toReal_eq,
      integral_sub (f := fun w ↦ -f w) hf_int.neg hΨ_int, integral_neg]; linarith
  have hdual_le :
      (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ)) ≤ M := by
    rw [extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal hf_meas hf_int hbot_lt,
      ← EReal.coe_sub, hM_eq, EReal.coe_le_coe_iff]; linarith
  have hweak_all {mu : ℝ} (hmu : 0 ≤ mu) :
      M ≤ (((mu * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f mu)) :=
    iSup₂_le fun _ hP ↦ extendedIntegral_le_sub_wassersteinMoreauEnv hr.le hf_meas hf_int hP hmu
  have heq := le_antisymm hdual_le (hweak_all hγ)
  refine ⟨γ, hγ, hbot_lt, ⟨⟨γ, hγ, rfl⟩, ?_⟩, heq⟩
  rintro _ ⟨mu, hmu, rfl⟩; exact heq ▸ hweak_all hmu

/-- **Strong duality for general Borel-center quadratic Wasserstein DRO** (Gao–Kleywegt 2023). -/
theorem sSup_extendedIntegral_wassersteinMomentBall_two_eq_iInf {P₀ : Measure E}
    [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) :
    (⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) =
      ⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ)) := by
  have hweak := iSup_extendedIntegral_wassersteinMomentBall_two_le_iInf hr.le hf_meas hf_int
  rcases eq_top_or_lt_top
      (⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) with
    htop | hlt
  · rw [htop] at hweak ⊢; exact (top_unique hweak).symm
  · obtain ⟨γ, hγ, _, _, heq⟩ :=
      exists_isLeast_dual_wassersteinMomentBall_two_of_lt_top hP₀ hr hf_meas hf_int hlt
    exact le_antisymm hweak (heq ▸ iInf₂_le γ hγ)

/-- **Finiteness criterion**: when the growth-threshold infimum is `< ⊤` and `0 ≤ r`, both the
primal supremum and the dual infimum are finite (`≠ ⊥` and `≠ ⊤`). -/
theorem ne_bot_and_ne_top_of_sInf_lt_top {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r) {f : E → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    (hfin : (⨅ γ ∈ {γ : ℝ | 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)},
        ((γ : ℝ) : EReal)) < ⊤) :
    ((⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) ≠ ⊥ ∧
      (⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal))) ≠ ⊤) ∧
    ((⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ))) ≠ ⊥ ∧
      (⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ))) ≠ ⊤) := by
  obtain ⟨γ₀, hγ₀, hbot_lt⟩ := iInf_coe_lt_top_iff_exists_bot_lt.mp hfin
  have hlow : ⊥ < ⨆ P ∈ wassersteinMomentBall 2 P₀ r,
      extendedIntegral P (fun w ↦ (f w : EReal)) :=
    (EReal.bot_lt_coe (∫ w, f w ∂P₀)).trans_le <|
      (extendedIntegral_coe_eq_integral hf_int).symm.trans_le <|
        le_iSup₂ (f := fun P _ ↦ extendedIntegral P (fun w ↦ (f w : EReal))) P₀
          (self_mem_wassersteinMomentBall hP₀ r)
  have hweak := iSup_extendedIntegral_wassersteinMomentBall_two_le_iInf hr hf_meas hf_int
  have hhigh : (⨅ γ ∈ Set.Ici (0 : ℝ),
      (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ))) < ⊤ := by
    refine (iInf₂_le γ₀ hγ₀).trans_lt ?_
    rw [extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal hf_meas hf_int hbot_lt,
      ← EReal.coe_sub]; exact EReal.coe_lt_top _
  exact ⟨⟨hlow.ne', (hweak.trans_lt hhigh).ne⟩, ⟨(hlow.trans_le hweak).ne', hhigh.ne⟩⟩

/-- **Real-valued strong duality (`sSup = sInf`)** when `0 < r`, `f` is Bochner integrable across
`wassersteinMomentBall 2 P₀ r`, and the dual feasible set is nonempty. -/
theorem sSup_integral_wassersteinMomentBall_two_eq_sInf {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf_meas : Measurable f) (hf_int : ∀ P ∈ wassersteinMomentBall 2 P₀ r, Integrable f P)
    (hdual : ∃ γ : ℝ, 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)) :
    sSup ((fun P ↦ ∫ w, f w ∂P) '' wassersteinMomentBall 2 P₀ r) =
      sInf ((fun γ : ℝ ↦ γ * r ^ 2 - ∫ w, (wassersteinMoreauEnv f γ w).toReal ∂P₀) ''
        {γ : ℝ | 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)}) := by
  have hP₀_mem := self_mem_wassersteinMomentBall hP₀ r
  have hf_P₀ := hf_int P₀ hP₀_mem
  have hfin := ne_bot_and_ne_top_of_sInf_lt_top hP₀ hr.le hf_meas hf_P₀
    (iInf_coe_lt_top_iff_exists_bot_lt.mpr hdual)
  obtain ⟨γStar, hγStar_nn, hγStar_bot, _, hγStar_eq⟩ :=
    exists_isLeast_dual_wassersteinMomentBall_two_of_lt_top hP₀ hr hf_meas hf_P₀ hfin.1.2.lt_top
  let dStar : ℝ := γStar * r ^ 2 - ∫ w, (wassersteinMoreauEnv f γStar w).toReal ∂P₀
  have hdStar_coe : (dStar : EReal) =
      ⨆ P ∈ wassersteinMomentBall 2 P₀ r, extendedIntegral P (fun w ↦ (f w : EReal)) := by
    rw [← hγStar_eq,
      extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal hf_meas hf_P₀ hγStar_bot,
      ← EReal.coe_sub]
  have hprimal_le (P : Measure E) (hP : P ∈ wassersteinMomentBall 2 P₀ r) : ∫ w, f w ∂P ≤ dStar :=
    EReal.coe_le_coe_iff.mp <| (extendedIntegral_coe_eq_integral (hf_int P hP)).symm.trans_le <|
      hdStar_coe.symm ▸ le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q (fun w ↦ (f w : EReal))) P hP
  have hsup_eq : sSup ((fun P ↦ ∫ w, f w ∂P) '' wassersteinMomentBall 2 P₀ r) = dStar :=
    le_antisymm
      (csSup_le (Set.Nonempty.image _ ⟨P₀, hP₀_mem⟩) (Set.forall_mem_image.mpr hprimal_le)) <|
      EReal.coe_le_coe_iff.mp <| hdStar_coe ▸ iSup₂_le fun P hP ↦ by
        rw [extendedIntegral_coe_eq_integral (hf_int P hP), EReal.coe_le_coe_iff]
        exact le_csSup ⟨dStar, Set.forall_mem_image.mpr hprimal_le⟩ ⟨P, hP, rfl⟩
  let D : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ ⊥ < extendedIntegral P₀ (wassersteinMoreauEnv f γ)}
  have hdual_ge (γ : ℝ) (hγ : γ ∈ D) :
      dStar ≤ γ * r ^ 2 - ∫ w, (wassersteinMoreauEnv f γ w).toReal ∂P₀ :=
    EReal.coe_le_coe_iff.mp <| by
      rw [hdStar_coe, EReal.coe_sub,
        ← extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal hf_meas hf_P₀ hγ.2]
      exact iSup₂_le fun P hP ↦
        extendedIntegral_le_sub_wassersteinMoreauEnv hr.le hf_meas hf_P₀ hP hγ.1
  exact hsup_eq.trans (le_antisymm
    (csInf_le ⟨dStar, Set.forall_mem_image.mpr hdual_ge⟩ ⟨γStar, ⟨hγStar_nn, hγStar_bot⟩, rfl⟩)
    (le_csInf (Set.Nonempty.image _ ⟨γStar, ⟨hγStar_nn, hγStar_bot⟩⟩)
      (Set.forall_mem_image.mpr hdual_ge))).symm

end BorelDuality

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity witness on `ℝ` (`P₀ = Measure.dirac 0`, `r = 1`, `f x = 2 * x`): primal supremum
and dual infimum equal `2`, attained at `P = Measure.dirac 1` and `γ = 1`. -/
theorem borel_duality_linear_real_witness :
    let P₀ : Measure ℝ := Measure.dirac 0
    let f : ℝ → ℝ := fun x ↦ 2 * x
    (⨆ P ∈ wassersteinMomentBall 2 P₀ 1, extendedIntegral P (fun x ↦ (f x : EReal))) = 2 ∧
      (⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * (1 : ℝ) ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ))) = 2 ∧
      (((1 * (1 : ℝ) ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f 1)) = 2 := by
  intro P₀ f
  have hmoreau : wassersteinMoreauEnv f 1 0 = ((-1 : ℝ) : EReal) :=
    le_antisymm
      ((iInf_le (fun z : ℝ ↦ ((1 * dist z 0 ^ 2 - f z : ℝ) : EReal)) 1).trans_eq <| by
        rw [EReal.coe_eq_coe_iff]; norm_num [f, Real.dist_eq])
      (le_iInf fun z ↦ by
        rw [EReal.coe_le_coe_iff]; simp only [f, Real.dist_eq, sub_zero, sq_abs]
        nlinarith [sq_nonneg (z - 1)])
  have hdual_at_one :
      (((1 * (1 : ℝ) ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f 1)) = 2 := by
    rw [show P₀ = Measure.dirac (0 : ℝ) from rfl, extendedIntegral_dirac, hmoreau, ← EReal.coe_sub,
      show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, EReal.coe_eq_coe_iff]; norm_num
  have hP₁_mem : Measure.dirac (1 : ℝ) ∈ wassersteinMomentBall 2 P₀ 1 := by
    refine ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 1, ?_⟩
    rw [show P₀ = Measure.dirac (0 : ℝ) from rfl,
      TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist]; norm_num [Real.dist_eq]
  have hprimal_ge : (2 : EReal) ≤
      ⨆ P ∈ wassersteinMomentBall 2 P₀ 1, extendedIntegral P (fun x ↦ (f x : EReal)) :=
    le_iSup₂_of_le (Measure.dirac (1 : ℝ)) hP₁_mem <| by
      rw [extendedIntegral_dirac, show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff]
      norm_num [f]
  have hstrong := sSup_extendedIntegral_wassersteinMomentBall_two_eq_iInf (f := f)
    (TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ)) zero_lt_one (measurable_const.mul measurable_id)
    (integrable_dirac (by simp [f]))
  have hprimal_eq := le_antisymm
    (hstrong.trans_le (hdual_at_one ▸ iInf₂_le (1 : ℝ) zero_le_one)) hprimal_ge
  exact ⟨hprimal_eq, hstrong.symm.trans hprimal_eq, hdual_at_one⟩

/-- Sharpness witness on `ℝ` (`P₀ = Measure.dirac 0`, `f x = x ^ 3`): for `r = 1`, primal = dual =
`⊤`; for `r = 0`, primal = `0` while dual = `⊤`. -/
theorem borel_duality_cubic_blowup_witness :
    let P₀ : Measure ℝ := Measure.dirac 0
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    (⨆ P ∈ wassersteinMomentBall 2 P₀ 1, extendedIntegral P (fun x ↦ (f x : EReal))) = ⊤ ∧
      (⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * (1 : ℝ) ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ))) = ⊤ ∧
      (⨆ P ∈ wassersteinMomentBall 2 P₀ 0, extendedIntegral P (fun x ↦ (f x : EReal))) = 0 ∧
      (⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * (0 : ℝ) ^ 2 : ℝ) : EReal) -
          extendedIntegral P₀ (wassersteinMoreauEnv f γ))) = ⊤ := by
  intro P₀ f
  have hmoreau_bot (γ : ℝ) : wassersteinMoreauEnv f γ 0 = ⊥ := by
    rw [EReal.eq_bot_iff_forall_lt]; intro M; let z : ℝ := |M| + |γ| + 1
    refine (iInf_le (fun x : ℝ ↦ ((γ * dist x 0 ^ 2 - f x : ℝ) : EReal)) z).trans_lt ?_
    rw [EReal.coe_lt_coe_iff]; simp only [f, Real.dist_eq, sub_zero, sq_abs]
    have h1 : 1 ≤ z := by dsimp [z]; linarith [abs_nonneg M, abs_nonneg γ]
    have hγz : γ + 1 ≤ z := by dsimp [z]; linarith [abs_nonneg M, le_abs_self γ]
    have hMz : |M| + 1 ≤ z := by dsimp [z]; linarith [abs_nonneg γ]
    nlinarith [neg_abs_le M]
  have hdual_top (r : ℝ) :
      (⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * r ^ 2 : ℝ) : EReal) - extendedIntegral P₀ (wassersteinMoreauEnv f γ))) = ⊤ :=
    eq_top_iff.mpr <| le_iInf₂ fun γ _ ↦ by
      rw [show P₀ = Measure.dirac (0 : ℝ) from rfl, extendedIntegral_dirac, hmoreau_bot γ,
        EReal.coe_sub_bot]
  have hstrong := sSup_extendedIntegral_wassersteinMomentBall_two_eq_iInf (f := f)
    (TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ)) zero_lt_one (measurable_id.pow_const 3)
    (integrable_dirac (by simp [f]))
  have hzero :
      (⨆ P ∈ wassersteinMomentBall 2 P₀ 0, extendedIntegral P (fun x ↦ (f x : EReal))) = 0 := by
    rw [show P₀ = Measure.dirac (0 : ℝ) from rfl,
      wassersteinMomentBall_zero_eq_singleton two_ne_zero (TauCeti.hasFiniteMoment_dirac 2 0)]
    simp [f]
  exact ⟨hstrong.trans (hdual_top 1), hdual_top 1, hzero, hdual_top 0⟩

end Witnesses

end Optimization
