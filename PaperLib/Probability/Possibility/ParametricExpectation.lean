module

public import PaperLib.Probability.Possibility.Independence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Parametric Expectation $E_\lambda$, Credibility Expectation, Duality, and Scaling

This module formalizes the Yang–Iwamura / Dzouche–Tassak–Salafo–Fono parametric expected value
operator `parametricExpectation` ($E_\lambda$) on a complete possibility space `(Ω, Pos)` (`[0, 1]`
weight `lam`), Liu's credibilistic expected value `credibilityExpectation` ($E_C$), monotonicity in
both `lam` and the fuzzy variable, bounded-support interval-integral reduction, strict positivity,
reflection duality $E_\lambda(-\xi) = -E_{1 - \lambda}(\xi)$, and positive/negative homogeneity.

## Main declarations

- `ProbabilityTheory.parametricExpectation`, `ProbabilityTheory.credibilityExpectation`,
  `ProbabilityTheory.IsParametricIntegrable`: the Choquet-style $m_\lambda$-expectation,
  credibilistic expectation, and two-sided integrability predicate.
- `ProbabilityTheory.credibilityExpectation_eq_parametricExpectation`: unconditional identity
  $E_C(\xi) = E_{1/2}(\xi)$ via countable discontinuity of monotone level functions.
- `ProbabilityTheory.parametricExpectation_mono_param`,
  `ProbabilityTheory.parametricExpectation_mono`,
  `ProbabilityTheory.parametricExpectation_eq_add_integral`,
  `ProbabilityTheory.parametricExpectation_pos_of_pos`,
  `ProbabilityTheory.parametricExpectation_pos_of_lt_one`: monotonicity, compact-support reduction,
  and strict positivity on `0 < lam ≤ 1` or positive lower tail bounds.
- `ProbabilityTheory.parametricExpectation_neg`,
  `ProbabilityTheory.parametricExpectation_smul_nonneg`,
  `ProbabilityTheory.parametricExpectation_smul_nonpos`: complement-reflection duality and scaling.

## References

* Irina Georgescu, *Inventory problems and the parametric measure $m_{\lambda}$*,
  arXiv:2408.02700 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Interval

namespace ProbabilityTheory

section DefinitionsAndBasicCalculus

variable {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)

/-- Yang–Iwamura / Dzouche parametric expected value of a fuzzy variable `ξ : Ω → ℝ`:
`E_λ(ξ) = ∫ r in Iic 0, (m_λ {r ≤ ξ} - 1) + ∫ r in Ici 0, m_λ {r ≤ ξ}`. -/
@[expose] noncomputable def parametricExpectation (lam : ℝ) (ξ : Ω → ℝ) : ℝ :=
  (∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) +
    ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω}

/-- Definitional unfolding of `parametricExpectation`. -/
lemma parametricExpectation_def (lam : ℝ) (ξ : Ω → ℝ) :
    parametricExpectation Pos lam ξ =
      (∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) +
        ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} := rfl

/-- Pointwise evaluation formula for `parametricExpectation`. -/
lemma parametricExpectation_apply (lam : ℝ) (ξ : Ω → ℝ) :
    parametricExpectation Pos lam ξ =
      (∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) +
        ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} := rfl

/-- Liu's credibilistic expected value:
`E_C(ξ) = ∫ r in Ici 0, Cred {r ≤ ξ} - ∫ r in Iic 0, Cred {ξ ≤ r}`. -/
@[expose] noncomputable def credibilityExpectation (ξ : Ω → ℝ) : ℝ :=
  (∫ r in Set.Ici (0 : ℝ), Pos.credibility {ω | r ≤ ξ ω}) -
    ∫ r in Set.Iic (0 : ℝ), Pos.credibility {ω | ξ ω ≤ r}

/-- Definitional unfolding of `credibilityExpectation`. -/
lemma credibilityExpectation_def (ξ : Ω → ℝ) :
    credibilityExpectation Pos ξ =
      (∫ r in Set.Ici (0 : ℝ), Pos.credibility {ω | r ≤ ξ ω}) -
        ∫ r in Set.Iic (0 : ℝ), Pos.credibility {ω | ξ ω ≤ r} := rfl

/-- Pointwise evaluation formula for `credibilityExpectation`. -/
lemma credibilityExpectation_apply (ξ : Ω → ℝ) :
    credibilityExpectation Pos ξ =
      (∫ r in Set.Ici (0 : ℝ), Pos.credibility {ω | r ≤ ξ ω}) -
        ∫ r in Set.Iic (0 : ℝ), Pos.credibility {ω | ξ ω ≤ r} := rfl

/-- Two-sided integrability predicate for `parametricExpectation Pos lam ξ`: both the negative tail
`m_λ {r ≤ ξ} - 1` on `Iic 0` and the positive tail `m_λ {r ≤ ξ}` on `Ici 0` are integrable. -/
@[expose] def IsParametricIntegrable (lam : ℝ) (ξ : Ω → ℝ) : Prop :=
  IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) (Set.Iic 0) volume ∧
    IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) (Set.Ici 0) volume

/-- Definitional unfolding of `IsParametricIntegrable`. -/
lemma isParametricIntegrable_iff (lam : ℝ) (ξ : Ω → ℝ) :
    IsParametricIntegrable Pos lam ξ ↔
      IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) (Set.Iic 0) volume ∧
        IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) (Set.Ici 0) volume :=
  Iff.rfl

private lemma countable_strict_ne_weak {F G : ℝ → ℝ} (hle : ∀ t, G t ≤ F t)
    (hstep : ∀ ⦃t y : ℝ⦄, t < y → F y ≤ G t) :
    {t : ℝ | F t ≠ G t}.Countable := by
  refine (countable_image_gt_image_Ioi F).mono fun t ht ↦ ?_
  have hlt : G t < F t := lt_of_le_of_ne (hle t) (Ne.symm ht)
  exact ⟨G t, hlt, fun _ hy ↦ hstep hy⟩

private lemma parametricMeasure_ge_antitone {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ξ : Ω → ℝ) :
    Antitone (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) := fun _ _ hr ↦
  Pos.parametricMeasure_mono_set h0 h1 fun _ hω ↦ hr.trans hω

private lemma countable_parametricMeasure_lt_ne_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ξ : Ω → ℝ) :
    {r : ℝ | Pos.parametricMeasure lam {ω | r ≤ ξ ω} ≠
      Pos.parametricMeasure lam {ω | r < ξ ω}}.Countable :=
  countable_strict_ne_weak (G := fun r ↦ Pos.parametricMeasure lam {ω | r < ξ ω})
    (fun t ↦ Pos.parametricMeasure_mono_set h0 h1 fun _ (h : t < ξ _) ↦ le_of_lt h)
    (fun _ _ hty ↦ Pos.parametricMeasure_mono_set h0 h1 fun _ (h : _ ≤ ξ _) ↦ hty.trans_le h)

private lemma countable_parametricMeasure_reverse_lt_ne_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ξ : Ω → ℝ) :
    {r : ℝ | Pos.parametricMeasure lam {ω | ξ ω ≤ r} ≠
      Pos.parametricMeasure lam {ω | ξ ω < r}}.Countable := by
  refine ((countable_parametricMeasure_lt_ne_le Pos h0 h1 (-ξ)).preimage neg_injective).mono
    fun r hr ↦ ?_
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff,
    neg_lt_neg_iff] using hr

private lemma parametricMeasure_lt_ae_eq_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ξ : Ω → ℝ) :
    (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r < ξ ω}) =ᵐ[volume]
      fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
  filter_upwards [ae_iff.mpr ((countable_parametricMeasure_lt_ne_le Pos h0 h1 ξ).measure_zero
    volume)] with r hr
  simpa [eq_comm] using hr

private lemma parametricMeasure_reverse_lt_ae_eq_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ξ : Ω → ℝ) :
    (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | ξ ω < r}) =ᵐ[volume]
      fun r : ℝ ↦ Pos.parametricMeasure lam {ω | ξ ω ≤ r} := by
  filter_upwards [ae_iff.mpr
    ((countable_parametricMeasure_reverse_lt_ne_le Pos h0 h1 ξ).measure_zero volume)] with r hr
  simpa [eq_comm] using hr

/-- At `lam = 1 / 2`, Liu's credibilistic expected value equals `parametricExpectation Pos (1/2)`
unconditionally (`E_C(ξ) = E_{1/2}(ξ)`). -/
theorem credibilityExpectation_eq_parametricExpectation (ξ : Ω → ℝ) :
    credibilityExpectation Pos ξ = parametricExpectation Pos (1 / 2) ξ := by
  have hae : (fun r : ℝ ↦ Pos.parametricMeasure (1 / 2) {ω | r ≤ ξ ω} - 1) =ᵐ[volume]
      fun r : ℝ ↦ -Pos.credibility {ω | ξ ω ≤ r} := by
    filter_upwards [parametricMeasure_reverse_lt_ae_eq_le Pos (lam := 1 / 2)
      (by norm_num) (by norm_num) ξ] with r hr
    have hcompl : {ω : Ω | r ≤ ξ ω}ᶜ = {ω : Ω | ξ ω < r} := by ext ω; simp
    have hadd := Pos.credibility_add_compl {ω | r ≤ ξ ω}
    rw [hcompl, Pos.credibility_def, hr] at hadd
    rw [Pos.credibility_def]
    linarith
  rw [credibilityExpectation_apply, parametricExpectation_apply]
  have hleft : ∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure (1 / 2) {ω | r ≤ ξ ω} - 1 =
      -∫ r in Set.Iic (0 : ℝ), Pos.credibility {ω | ξ ω ≤ r} := by
    rw [← integral_neg]
    exact setIntegral_congr_ae measurableSet_Iic (hae.mono fun r hr _ ↦ hr)
  rw [hleft, Pos.credibility_def]
  ring

/-- Monotonicity of `parametricExpectation` in the parameter `λ` under integrability at both
endpoints. -/
theorem parametricExpectation_mono_param {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) {ξ : Ω → ℝ}
    (hInt₁ : IsParametricIntegrable Pos lam₁ ξ) (hInt₂ : IsParametricIntegrable Pos lam₂ ξ) :
    parametricExpectation Pos lam₁ ξ ≤ parametricExpectation Pos lam₂ ξ := by
  rw [parametricExpectation_apply, parametricExpectation_apply]
  refine add_le_add (setIntegral_mono hInt₁.1 hInt₂.1 fun r ↦ ?_)
    (setIntegral_mono hInt₁.2 hInt₂.2 fun r ↦ Pos.parametricMeasure_mono_param h _)
  exact sub_le_sub_right (Pos.parametricMeasure_mono_param h _) 1

/-- Monotonicity of `parametricExpectation` in the fuzzy variable for `lam ∈ [0, 1]`. -/
theorem parametricExpectation_mono {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ₁ ξ₂ : Ω → ℝ}
    (hle : ∀ ω, ξ₁ ω ≤ ξ₂ ω) (hInt₁ : IsParametricIntegrable Pos lam ξ₁)
    (hInt₂ : IsParametricIntegrable Pos lam ξ₂) :
    parametricExpectation Pos lam ξ₁ ≤ parametricExpectation Pos lam ξ₂ := by
  rw [parametricExpectation_apply, parametricExpectation_apply]
  have hsub : ∀ r : ℝ, {ω | r ≤ ξ₁ ω} ⊆ {ω | r ≤ ξ₂ ω} := fun r ω hω ↦ hω.trans (hle ω)
  refine add_le_add (setIntegral_mono hInt₁.1 hInt₂.1 fun r ↦ ?_)
    (setIntegral_mono hInt₁.2 hInt₂.2 fun r ↦ ?_)
  · exact sub_le_sub_right (Pos.parametricMeasure_mono_set h0 h1 (hsub r)) 1
  · exact Pos.parametricMeasure_mono_set h0 h1 (hsub r)

private lemma parametricMeasure_eq_one_of_pos_lt_null {lam : ℝ} (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} {a : ℝ} (ha : Pos {ω | ξ ω < a} = 0) {r : ℝ} (hr : r ≤ a) :
    Pos.parametricMeasure lam {ω | r ≤ ξ ω} = 1 := by
  have hcompl_zero : Pos {ω | r ≤ ξ ω}ᶜ = 0 := by
    refine le_antisymm ?_ (Pos.apply_nonneg _)
    rw [show {ω : Ω | r ≤ ξ ω}ᶜ = {ω : Ω | ξ ω < r} by ext ω; simp]
    exact (Pos.mono fun ω hω ↦ lt_of_lt_of_le hω hr).trans ha.le
  apply le_antisymm (Pos.parametricMeasure_le_one h1 _)
  rw [Pos.parametricMeasure_apply, Pos.necessity_apply, hcompl_zero, sub_zero]
  have hP1 : Pos {ω | r ≤ ξ ω} = 1 := by
    rcases Pos.apply_eq_one_or_necessity_eq_zero {ω | r ≤ ξ ω} with h | h
    · exact h
    · rw [Pos.necessity_apply, hcompl_zero, sub_zero] at h; exact absurd h one_ne_zero
  rw [hP1]; linarith

private lemma parametricMeasure_eq_zero_of_pos_gt_null (lam : ℝ) {ξ : Ω → ℝ} {b : ℝ}
    (hb : Pos {ω | b < ξ ω} = 0) {r : ℝ} (hr : b < r) :
    Pos.parametricMeasure lam {ω | r ≤ ξ ω} = 0 := by
  have hzero : Pos {ω | r ≤ ξ ω} = 0 :=
    le_antisymm ((Pos.mono fun ω hω ↦ hr.trans_le hω).trans hb.le) (Pos.apply_nonneg _)
  have hn : Pos.necessity {ω | r ≤ ξ ω} = 0 :=
    le_antisymm ((Pos.necessity_le_apply _).trans hzero.le) (Pos.necessity.apply_nonneg _)
  rw [Pos.parametricMeasure_apply, hzero, hn]; ring

/-- Any fuzzy variable `ξ` that is `Pos`-bounded between `a` and `b` (`Pos {ξ < a} = 0` and
`Pos {b < ξ} = 0`) is `IsParametricIntegrable Pos lam ξ` for all `lam ∈ [0, 1]`. -/
theorem isParametricIntegrable_of_pos_bounded {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} {a b : ℝ} (ha : Pos {ω | ξ ω < a} = 0) (hb : Pos {ω | b < ξ ω} = 0) :
    IsParametricIntegrable Pos lam ξ := by
  have hmeas : Measurable fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} :=
    (parametricMeasure_ge_antitone Pos h0 h1 ξ).measurable
  refine ⟨?_, ?_⟩
  · have hIcc : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1)
        (Set.Icc (min 0 a) 0) volume := by
      refine Measure.integrableOn_of_bounded (M := 1)
        (measure_Icc_lt_top (μ := volume)).ne
        (hmeas.sub measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Pos.parametricMeasure_nonneg h0 {ω | r ≤ ξ ω}],
        by linarith [Pos.parametricMeasure_le_one h1 {ω | r ≤ ξ ω}]⟩
    have hIic : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1)
        (Set.Iic (min 0 a)) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic (min 0 a))).congr_fun
        (fun r hr ↦ ?_) measurableSet_Iic
      rw [parametricMeasure_eq_one_of_pos_lt_null Pos h1 ha (hr.trans (min_le_right 0 a)),
        sub_self]
    have hunion : Set.Iic (0 : ℝ) = Set.Iic (min 0 a) ∪ Set.Icc (min 0 a) 0 := by
      ext r; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun hr ↦ (le_total r (min 0 a)).imp id (fun h ↦ ⟨h, hr⟩),
        fun h ↦ h.elim (fun hr ↦ hr.trans (min_le_left 0 a)) fun hr ↦ hr.2⟩
    rw [hunion]
    exact hIic.union hIcc
  · have hIcc : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω})
        (Set.Icc 0 (max 0 b)) volume := by
      refine Measure.integrableOn_of_bounded (M := 1)
        (measure_Icc_lt_top (μ := volume)).ne hmeas.aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Pos.parametricMeasure_nonneg h0 {ω | r ≤ ξ ω}],
        Pos.parametricMeasure_le_one h1 {ω | r ≤ ξ ω}⟩
    have hIoi : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω})
        (Set.Ioi (max 0 b)) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi (max 0 b))).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioi
      exact (parametricMeasure_eq_zero_of_pos_gt_null Pos lam hb
        ((le_max_right 0 b).trans_lt hr)).symm
    have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 (max 0 b) ∪ Set.Ioi (max 0 b) := by
      ext r; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      exact ⟨fun hr ↦ (le_or_gt r (max 0 b)).imp (fun h ↦ ⟨hr, h⟩) id,
        fun h ↦ h.elim (fun hr ↦ hr.1) fun hr ↦ (le_max_left 0 b).trans hr.le⟩
    rw [hunion]
    exact hIcc.union hIoi

private lemma intervalIntegrable_parametricMeasure_of_Icc {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ξ : Ω → ℝ) (u v : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) volume u v := by
  have hmeas : Measurable fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} :=
    (parametricMeasure_ge_antitone Pos h0 h1 ξ).measurable
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) (measure_Ioc_lt_top (μ := volume)).ne
    hmeas.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Pos.parametricMeasure_nonneg h0 {ω | r ≤ ξ ω}],
        Pos.parametricMeasure_le_one h1 {ω | r ≤ ξ ω}⟩)

/-- Bounded-support interval-integral formula: whenever `Pos {ξ < a} = 0`, `Pos {b < ξ} = 0`, and
`lam ∈ [0, 1]`, `E_λ(ξ) = a + ∫ r in a..b, m_λ {r ≤ ξ}`, regardless of the signs of `a` and `b`. -/
theorem parametricExpectation_eq_add_integral {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} {a b : ℝ} (ha : Pos {ω | ξ ω < a} = 0)
    (hb : Pos {ω | b < ξ ω} = 0) :
    parametricExpectation Pos lam ξ =
      a + ∫ r in a..b, Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
  let f : ℝ → ℝ := fun r ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}
  have hf_int := fun u v ↦ intervalIntegrable_parametricMeasure_of_Icc Pos h0 h1 ξ u v
  have hInt := isParametricIntegrable_of_pos_bounded Pos h0 h1 ha hb
  let m := min (0 : ℝ) a
  let M := max (0 : ℝ) b
  have hm0 : m ≤ 0 := min_le_left 0 a
  have hma : m ≤ a := min_le_right 0 a
  have h0M : 0 ≤ M := le_max_left 0 b
  have hbM : b ≤ M := le_max_right 0 b
  have hleft_part : Set.Iic (0 : ℝ) = Set.Iic m ∪ Set.Ioc m 0 := by
    ext r; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hr ↦ (le_or_gt r m).imp id (fun h ↦ ⟨h, hr⟩),
      fun h ↦ h.elim (fun hr ↦ hr.trans hm0) fun hr ↦ hr.2⟩
  have hleft_eq : ∫ r in Set.Iic (0 : ℝ), (f r - 1) = ∫ r in m..0, (f r - 1) := by
    rw [hleft_part, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hInt.1.mono_set (fun _ (h : _ ≤ m) ↦ h.trans hm0))
      (hInt.1.mono_set (fun _ (h : m < _ ∧ _) ↦ h.2))]
    have hzero : ∫ r in Set.Iic m, (f r - 1) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [f, parametricMeasure_eq_one_of_pos_lt_null Pos h1 ha (hr.trans hma)]
    rw [hzero, zero_add, intervalIntegral.integral_of_le hm0]
  have hright_part : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M := by
    ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hr ↦ (le_or_gt r M).imp (fun h ↦ ⟨hr, h⟩) id,
      fun h ↦ h.elim (fun hr ↦ hr.1) fun hr ↦ h0M.trans_lt hr⟩
  have hright_eq : ∫ r in Set.Ici (0 : ℝ), f r = ∫ r in (0 : ℝ)..M, f r := by
    rw [integral_Ici_eq_integral_Ioi, hright_part,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hInt.2.mono_set (fun _ (h : _ ∧ _) ↦ h.1.le))
        (hInt.2.mono_set (fun _ (h : M < _) ↦ (h0M.trans_lt h).le))]
    have hzero : ∫ r in Set.Ioi M, f r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
        parametricMeasure_eq_zero_of_pos_gt_null Pos lam hb (hbM.trans_lt hr)
    rw [hzero, add_zero, intervalIntegral.integral_of_le h0M]
  have hsub : ∫ r in m..0, (f r - 1) = (∫ r in m..0, f r) + m := by
    rw [intervalIntegral.integral_sub (hf_int m 0) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmM : (∫ r in m..0, f r) + ∫ r in (0 : ℝ)..M, f r = ∫ r in m..M, f r :=
    intervalIntegral.integral_add_adjacent_intervals (hf_int m 0) (hf_int 0 M)
  have hsplit : ∫ r in m..M, f r = (∫ r in m..a, f r) + ((∫ r in a..b, f r) + ∫ r in b..M, f r) :=
    by
      have h12 : (∫ r in a..b, f r) + ∫ r in b..M, f r = ∫ r in a..M, f r :=
        intervalIntegral.integral_add_adjacent_intervals (hf_int a b) (hf_int b M)
      rw [h12, intervalIntegral.integral_add_adjacent_intervals (hf_int m a) (hf_int a M)]
  have hma_val : ∫ r in m..a, f r = a - m := by
    have hcon : ∫ r in m..a, f r = ∫ _ in m..a, (1 : ℝ) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le hma] at hr
        exact parametricMeasure_eq_one_of_pos_lt_null Pos h1 ha hr.2
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hbM_val : ∫ r in b..M, f r = 0 := by
    rw [intervalIntegral.integral_of_le hbM]
    exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
      parametricMeasure_eq_zero_of_pos_gt_null Pos lam hb hr.1
  rw [parametricExpectation_apply]
  change (∫ r in Set.Iic (0 : ℝ), (f r - 1)) + ∫ r in Set.Ici (0 : ℝ), f r = a + ∫ r in a..b, f r
  rw [hleft_eq, hright_eq, hsub]
  linarith [hmM, hsplit, hma_val, hbM_val]

/-- The parametric expected value of a constant fuzzy variable `fun _ ↦ c` is `c` for every
`lam ∈ [0, 1]`. -/
theorem parametricExpectation_const {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (c : ℝ) :
    parametricExpectation Pos lam (fun _ : Ω ↦ c) = c := by
  have ha : Pos {ω : Ω | (c : ℝ) < c} = 0 := by simp
  have hb : Pos {ω : Ω | c < (c : ℝ)} = 0 := by simp
  rw [parametricExpectation_eq_add_integral Pos h0 h1 ha hb, intervalIntegral.integral_same,
    add_zero]

/-- For a nonnegative (or `Pos`-nonnegative) fuzzy variable and `lam ≤ 1`,
`E_λ(ξ) = ∫ r in Ici 0, m_λ {r ≤ ξ}`. -/
theorem parametricExpectation_of_nonneg {lam : ℝ} (h1 : lam ≤ 1) {ξ : Ω → ℝ}
    (hnn : Pos {ω | ξ ω < 0} = 0) :
    parametricExpectation Pos lam ξ =
      ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
  have hzero : ∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
      rw [parametricMeasure_eq_one_of_pos_lt_null Pos h1 hnn hr, sub_self]
  rw [parametricExpectation_apply, hzero, zero_add]

/-- Strict positivity of `E_λ(ξ)` when `0 < lam ≤ 1` and `ξ > 0` everywhere (`(∀ ω, 0 < ξ ω)`). -/
theorem parametricExpectation_pos_of_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ}
    (hpos : ∀ ω, 0 < ξ ω) (hInt : IsParametricIntegrable Pos lam ξ) :
    0 < parametricExpectation Pos lam ξ := by
  have hnn : Pos {ω | ξ ω < 0} = 0 := by
    rw [show {ω : Ω | ξ ω < 0} = ∅ by ext ω; simp [(hpos ω).not_gt], Pos.apply_empty]
  rw [parametricExpectation_of_nonneg Pos h1 hnn]
  have huniv_eq : (Set.univ : Set Ω) = ⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ ξ ω} := by
    ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos ω)
    exact ⟨n, hn.le⟩
  have hsup : ⨆ n : ℕ, Pos {ω | (1 / ((n : ℝ) + 1)) ≤ ξ ω} = 1 := by
    rw [← Pos.apply_iUnion, ← huniv_eq, Pos.apply_univ]
  have hlt : (1 / 2 : ℝ) < ⨆ n : ℕ, Pos {ω | (1 / ((n : ℝ) + 1)) ≤ ξ ω} := by
    rw [hsup]; norm_num
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hlt
  let c : ℝ := 1 / ((n : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hm_ge : ∀ r ∈ Set.Icc (0 : ℝ) c, lam / 2 ≤ Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
    intro r hr
    have hPm : (1 / 2 : ℝ) ≤ Pos {ω | r ≤ ξ ω} :=
      hn.le.trans (Pos.mono fun ω hω ↦ hr.2.trans hω)
    have hNn := Pos.necessity.apply_nonneg {ω | r ≤ ξ ω}
    rw [Pos.parametricMeasure_apply]
    nlinarith [sub_nonneg.mpr h1]
  have hIcc_int : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω})
      (Set.Icc 0 c) volume :=
    hInt.2.mono_set (fun _ hr ↦ hr.1)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ lam / 2) (Set.Icc 0 c) volume :=
    integrableOn_const (measure_Icc_lt_top (μ := volume)).ne
  have hle_Icc : (lam / 2) * c ≤ ∫ r in Set.Icc 0 c, Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
    calc (lam / 2) * c = ∫ _ in Set.Icc 0 c, (lam / 2) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hc.le, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in Set.Icc 0 c, Pos.parametricMeasure lam {ω | r ≤ ξ ω} :=
          setIntegral_mono_on hconst_int hIcc_int measurableSet_Icc hm_ge
  have hIcc_le_Ici : ∫ r in Set.Icc 0 c, Pos.parametricMeasure lam {ω | r ≤ ξ ω} ≤
      ∫ r in Set.Ici 0, Pos.parametricMeasure lam {ω | r ≤ ξ ω} :=
    setIntegral_mono_set hInt.2
      (Eventually.of_forall fun r ↦ Pos.parametricMeasure_nonneg h0.le _)
      (Eventually.of_forall fun _ hr ↦ hr.1)
  exact lt_of_lt_of_le (by positivity) (hle_Icc.trans hIcc_le_Ici)

/-- Strict positivity of `E_λ(ξ)` for **all** `lam ∈ [0, 1]` (including `lam = 0`) when `ξ` is
nonnegative and satisfies a positive lower tail bound `Pos {ξ < c} < 1` for some `c > 0`
(for example when `0 < c ≤ ξ`). -/
theorem parametricExpectation_pos_of_lt_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ξ : Ω → ℝ} (hnn : Pos {ω | ξ ω < 0} = 0) {c : ℝ} (hc : 0 < c)
    (hlt : Pos {ω | ξ ω < c} < 1) (hInt : IsParametricIntegrable Pos lam ξ) :
    0 < parametricExpectation Pos lam ξ := by
  rw [parametricExpectation_of_nonneg Pos h1 hnn]
  let ε : ℝ := 1 - Pos {ω | ξ ω < c}
  have hε : 0 < ε := sub_pos.mpr hlt
  have hm_ge : ∀ r ∈ Set.Icc (0 : ℝ) c, ε ≤ Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
    intro r hr
    have hNc : ε ≤ Pos.necessity {ω | r ≤ ξ ω} := by
      rw [Pos.necessity_apply, show {ω : Ω | r ≤ ξ ω}ᶜ = {ω : Ω | ξ ω < r} by ext ω; simp]
      exact sub_le_sub_left (Pos.mono fun ω hω ↦ lt_of_lt_of_le hω hr.2) 1
    exact hNc.trans (Pos.necessity_le_parametricMeasure h0 _)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε) (Set.Icc 0 c) volume :=
    integrableOn_const (measure_Icc_lt_top (μ := volume)).ne
  have hle_Icc : ε * c ≤ ∫ r in Set.Icc 0 c, Pos.parametricMeasure lam {ω | r ≤ ξ ω} := by
    calc ε * c = ∫ _ in Set.Icc 0 c, ε := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hc.le, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in Set.Icc 0 c, Pos.parametricMeasure lam {ω | r ≤ ξ ω} :=
          setIntegral_mono_on hconst_int (hInt.2.mono_set fun _ hr ↦ hr.1)
            measurableSet_Icc hm_ge
  have hIcc_le_Ici : ∫ r in Set.Icc 0 c, Pos.parametricMeasure lam {ω | r ≤ ξ ω} ≤
      ∫ r in Set.Ici 0, Pos.parametricMeasure lam {ω | r ≤ ξ ω} :=
    setIntegral_mono_set hInt.2
      (Eventually.of_forall fun r ↦ Pos.parametricMeasure_nonneg h0 _)
      (Eventually.of_forall fun _ hr ↦ hr.1)
  exact lt_of_lt_of_le (by positivity) (hle_Icc.trans hIcc_le_Ici)

end DefinitionsAndBasicCalculus

section NegationAndScaling

variable {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)

private lemma parametricMeasure_neg_sub_one (lam : ℝ) (ξ : Ω → ℝ) (r : ℝ) :
    Pos.parametricMeasure lam {ω | r ≤ -ξ ω} - 1 =
      -Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} := by
  have hc : {ω : Ω | r ≤ -ξ ω}ᶜ = {ω : Ω | -r < ξ ω} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact ⟨fun h ↦ neg_lt.mp h, fun h ↦ neg_lt.mp h⟩
  have hadd := Pos.parametricMeasure_add_compl lam {ω | r ≤ -ξ ω}
  rw [hc] at hadd
  linarith

private lemma parametricMeasure_neg_eq (lam : ℝ) (ξ : Ω → ℝ) (r : ℝ) :
    Pos.parametricMeasure lam {ω | r ≤ -ξ ω} =
      -(Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} - 1) := by
  linarith [parametricMeasure_neg_sub_one Pos lam ξ r]

private lemma integrableOn_neg_Iic_iff {f : ℝ → ℝ} :
    IntegrableOn (fun r : ℝ ↦ f (-r)) (Set.Iic 0) volume ↔
      IntegrableOn f (Set.Ici 0) volume := by
  have he : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap : IntegrableOn (fun r : ℝ ↦ f (-r)) (Set.Iic 0) volume ↔
      IntegrableOn f ((fun x : ℝ ↦ -x) '' Set.Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' ((fun x : ℝ ↦ -x) '' Set.Iic 0) = Set.Iic 0 :=
      he.injective.preimage_image _
    have := he.integrableOn_map_iff (μ := volume) (f := f)
      (s := (fun x : ℝ ↦ -x) '' Set.Iic 0)
    simpa [Function.comp_def, hpre] using this.symm
  rw [hmap]
  simp only [Set.image_neg_Iic, neg_zero]

private lemma integrableOn_neg_Ici_iff {f : ℝ → ℝ} :
    IntegrableOn (fun r : ℝ ↦ f (-r)) (Set.Ici 0) volume ↔
      IntegrableOn f (Set.Iic 0) volume := by
  simpa using (integrableOn_neg_Iic_iff (f := fun r ↦ f (-r))).symm

/-- Integrability equivalence under negation: `ξ` is `(1 - lam)`-integrable iff `-ξ` is
`lam`-integrable (for `lam ∈ [0, 1]`). -/
theorem isParametricIntegrable_neg_iff {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ξ : Ω → ℝ) :
    IsParametricIntegrable Pos lam (-ξ) ↔ IsParametricIntegrable Pos (1 - lam) ξ := by
  have h0' : 0 ≤ 1 - lam := by linarith
  have h1' : 1 - lam ≤ 1 := by linarith
  have hae := parametricMeasure_lt_ae_eq_le Pos h0' h1' ξ
  have hae_sub : (fun r : ℝ ↦ Pos.parametricMeasure (1 - lam) {ω | r < ξ ω} - 1) =ᵐ[volume]
      fun r : ℝ ↦ Pos.parametricMeasure (1 - lam) {ω | r ≤ ξ ω} - 1 :=
    hae.mono fun r hr ↦ by dsimp only; exact congrArg (· - 1) hr
  rw [isParametricIntegrable_iff, isParametricIntegrable_iff]
  have h1eq : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ (-ξ) ω} - 1) =
      -(fun r : ℝ ↦ Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω}) :=
    funext fun r ↦ parametricMeasure_neg_sub_one Pos lam ξ r
  have h2eq : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ (-ξ) ω}) =
      -(fun r : ℝ ↦ Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} - 1) :=
    funext fun r ↦ parametricMeasure_neg_eq Pos lam ξ r
  rw [h1eq, h2eq, integrableOn_neg_iff, integrableOn_neg_iff,
    integrableOn_neg_Iic_iff (f := fun r ↦ Pos.parametricMeasure (1 - lam) {ω | r < ξ ω}),
    integrableOn_neg_Ici_iff (f := fun r ↦ Pos.parametricMeasure (1 - lam) {ω | r < ξ ω} - 1),
    and_comm]
  exact and_congr (integrable_congr (ae_restrict_of_ae hae_sub))
    (integrable_congr (ae_restrict_of_ae hae))

/-- Reflection duality for `parametricExpectation`: for every `lam ∈ [0, 1]`,
`E_λ(-ξ) = -E_{1 - λ}(ξ)`. Notice that `-1` flips `lam` to `1 - lam`. -/
theorem parametricExpectation_neg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ξ : Ω → ℝ) :
    parametricExpectation Pos lam (-ξ) = -parametricExpectation Pos (1 - lam) ξ := by
  have h0' : 0 ≤ 1 - lam := by linarith
  have h1' : 1 - lam ≤ 1 := by linarith
  have hae := parametricMeasure_lt_ae_eq_le Pos h0' h1' ξ
  rw [parametricExpectation_apply, parametricExpectation_apply]
  have hIic : ∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ (-ξ) ω} - 1 =
      -∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure (1 - lam) {ω | r ≤ ξ ω} := by
    have hfun : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ (-ξ) ω} - 1) =
        fun r : ℝ ↦ -Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} :=
      funext fun r ↦ parametricMeasure_neg_sub_one Pos lam ξ r
    rw [hfun, integral_neg, integral_Ici_eq_integral_Ioi]
    have hcomp' : ∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} =
        ∫ r in Set.Ioi (0 : ℝ), Pos.parametricMeasure (1 - lam) {ω | r < ξ ω} := by
      simpa [neg_zero] using integral_comp_neg_Iic 0
        (fun r ↦ Pos.parametricMeasure (1 - lam) {ω | r < ξ ω})
    rw [hcomp']
    exact congrArg Neg.neg (setIntegral_congr_ae measurableSet_Ioi (hae.mono fun r hr _ ↦ hr))
  have hIci : ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ (-ξ) ω} =
      -∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure (1 - lam) {ω | r ≤ ξ ω} - 1 := by
    have hfun : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ (-ξ) ω}) =
        fun r : ℝ ↦ -(Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} - 1) :=
      funext fun r ↦ parametricMeasure_neg_eq Pos lam ξ r
    rw [hfun, integral_neg, integral_Ici_eq_integral_Ioi]
    have hcomp' : ∫ r in Set.Ioi (0 : ℝ), (Pos.parametricMeasure (1 - lam) {ω | -r < ξ ω} - 1) =
        ∫ r in Set.Iic (0 : ℝ), (Pos.parametricMeasure (1 - lam) {ω | r < ξ ω} - 1) := by
      simpa [neg_zero] using integral_comp_neg_Ioi 0
        (fun r ↦ Pos.parametricMeasure (1 - lam) {ω | r < ξ ω} - 1)
    rw [hcomp']
    exact congrArg Neg.neg (setIntegral_congr_ae measurableSet_Iic
      (hae.mono fun r hr _ ↦ congrArg (· - 1) hr))
  rw [hIic, hIci]; ring

private lemma integrableOn_Ioi_smul_iff {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun r : ℝ ↦ f (r / α)) (Set.Ioi 0) volume ↔
      IntegrableOn f (Set.Ioi 0) volume := by
  have he : MeasurableEmbedding (fun x : ℝ ↦ x * α⁻¹) :=
    (Homeomorph.mulRight₀ α⁻¹ (inv_ne_zero hα.ne')).isClosedEmbedding.measurableEmbedding
  have hpre : (fun x : ℝ ↦ x * α⁻¹) ⁻¹' (Set.Ioi (0 : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, mul_pos_iff_of_pos_right (inv_pos.mpr hα)]
  calc IntegrableOn (fun r : ℝ ↦ f (r / α)) (Set.Ioi 0) volume
      ↔ IntegrableOn (fun x : ℝ ↦ f (x * α⁻¹))
          ((fun x : ℝ ↦ x * α⁻¹) ⁻¹' Set.Ioi 0) volume := by
          simp_rw [hpre, div_eq_inv_mul, mul_comm α⁻¹]
    _ ↔ IntegrableOn f (Set.Ioi 0) (Measure.map (fun x : ℝ ↦ x * α⁻¹) volume) := by
          simpa [Function.comp_def] using (he.integrableOn_map_iff (μ := volume) (f := f)
            (s := Set.Ioi 0)).symm
    _ ↔ IntegrableOn f (Set.Ioi 0) volume := by
          have hc0 : ENNReal.ofReal |α⁻¹| ≠ 0 := by simp [hα.ne']
          have hvol := Real.smul_map_volume_mul_right (inv_ne_zero hα.ne')
          conv_rhs => rw [← hvol]
          rw [IntegrableOn, IntegrableOn, Measure.restrict_smul,
            integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

private lemma integrableOn_Iic_smul_iff {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun r : ℝ ↦ f (r / α)) (Set.Iic 0) volume ↔
      IntegrableOn f (Set.Iic 0) volume := by
  have h1 : IntegrableOn (fun r : ℝ ↦ f (r / α)) (Set.Iic 0) volume ↔
      IntegrableOn (fun r : ℝ ↦ f (-r / α)) (Set.Ioi 0) volume := by
    have hmap : IntegrableOn (fun r : ℝ ↦ f (r / α)) (Set.Iic 0) volume ↔
        IntegrableOn (fun r : ℝ ↦ f (-r / α)) (Set.Ici 0) volume :=
      (integrableOn_neg_Ici_iff (f := fun r ↦ f (r / α))).symm
    rw [hmap, integrableOn_Ici_iff_integrableOn_Ioi]
  have h2 : IntegrableOn f (Set.Iic 0) volume ↔
      IntegrableOn (fun r : ℝ ↦ f (-r)) (Set.Ioi 0) volume := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_neg_Ici_iff (f := f)).symm
  rw [h1, h2]
  simpa [neg_div] using integrableOn_Ioi_smul_iff (f := fun r ↦ f (-r)) hα

/-- Positive scaling preserves `IsParametricIntegrable` for every `α > 0`. -/
theorem isParametricIntegrable_smul_pos {lam α : ℝ} (hα : 0 < α) (ξ : Ω → ℝ) :
    IsParametricIntegrable Pos lam (fun ω ↦ α * ξ ω) ↔ IsParametricIntegrable Pos lam ξ := by
  have hpre : ∀ r : ℝ, {ω | r ≤ α * ξ ω} = {ω | r / α ≤ ξ ω} := fun r ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, div_le_iff₀ hα]; exact ⟨fun h ↦ by linarith,
      fun h ↦ by linarith⟩
  simp_rw [isParametricIntegrable_iff, hpre]
  exact and_congr (integrableOn_Iic_smul_iff (f := fun s ↦
      Pos.parametricMeasure lam {ω | s ≤ ξ ω} - 1) hα)
    (by rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_Ici_iff_integrableOn_Ioi]
        exact integrableOn_Ioi_smul_iff (f := fun s ↦ Pos.parametricMeasure lam {ω | s ≤ ξ ω}) hα)

/-- Nonnegative positive-homogeneity of `parametricExpectation`:
for `0 ≤ α` and `lam ∈ [0, 1]`, `E_λ(α · ξ) = α · E_λ(ξ)`. -/
theorem parametricExpectation_smul_nonneg {lam α : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hα : 0 ≤ α) (ξ : Ω → ℝ) :
    parametricExpectation Pos lam (fun ω ↦ α * ξ ω) = α * parametricExpectation Pos lam ξ := by
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · simp [parametricExpectation_const Pos h0 h1 0]
  have hpre : ∀ r : ℝ, {ω | r ≤ α * ξ ω} = {ω | r / α ≤ ξ ω} := fun r ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, div_le_iff₀ hαpos]; exact ⟨fun h ↦ by linarith,
      fun h ↦ by linarith⟩
  let g : ℝ → ℝ := fun s ↦ Pos.parametricMeasure lam {ω | s ≤ ξ ω}
  have hIoi : ∫ r in Set.Ici (0 : ℝ), g (r / α) = α * ∫ s in Set.Ici (0 : ℝ), g s := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    have hmul := integral_comp_mul_left_Ioi' g 0 (inv_pos.mpr hαpos)
    simp only [mul_zero, smul_eq_mul] at hmul
    calc ∫ x in Set.Ioi (0 : ℝ), g (x / α)
        = α * (α⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g (α⁻¹ * x)) := by
            simp_rw [div_eq_inv_mul]; rw [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul]
      _ = α * ∫ x in Set.Ioi (0 : ℝ), g x := by rw [hmul]
  have hIic : ∫ r in Set.Iic (0 : ℝ), (g (r / α) - 1) = α * ∫ s in Set.Iic (0 : ℝ), (g s - 1) := by
    have step1 : ∫ r in Set.Iic (0 : ℝ), (g (r / α) - 1) =
        ∫ u in Set.Ioi (0 : ℝ), (g (-u / α) - 1) := by
      simpa [neg_zero, neg_div] using integral_comp_neg_Iic 0 (fun r ↦ g (-r / α) - 1)
    have step2 : ∫ s in Set.Iic (0 : ℝ), (g s - 1) =
        ∫ u in Set.Ioi (0 : ℝ), (g (-u) - 1) := by
      simpa [neg_zero] using integral_comp_neg_Iic 0 (fun s ↦ g (-s) - 1)
    rw [step1, step2]
    have hmul := integral_comp_mul_left_Ioi' (fun u ↦ g (-u) - 1) 0 (inv_pos.mpr hαpos)
    simp only [mul_zero, smul_eq_mul] at hmul
    calc ∫ u in Set.Ioi (0 : ℝ), (g (-u / α) - 1)
        = α * (α⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (g (-(α⁻¹ * u)) - 1)) := by
            simp_rw [neg_div, div_eq_inv_mul]; rw [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul]
      _ = α * ∫ u in Set.Ioi (0 : ℝ), (g (-u) - 1) := by rw [hmul]
  rw [parametricExpectation_apply, parametricExpectation_apply]
  change (∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ α * ξ ω} - 1) +
      ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ α * ξ ω} =
    α * ((∫ s in Set.Iic (0 : ℝ), g s - 1) + ∫ s in Set.Ici (0 : ℝ), g s)
  simp_rw [hpre]
  change (∫ r in Set.Iic (0 : ℝ), g (r / α) - 1) + ∫ r in Set.Ici (0 : ℝ), g (r / α) =
    α * ((∫ s in Set.Iic (0 : ℝ), g s - 1) + ∫ s in Set.Ici (0 : ℝ), g s)
  rw [hIic, hIoi]; ring

/-- Nonpositive scaling of `parametricExpectation`: for `α ≤ 0` and `lam ∈ [0, 1]`,
`E_λ(α · ξ) = α · E_{1 - λ}(ξ)`. -/
theorem parametricExpectation_smul_nonpos {lam α : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hα : α ≤ 0) (ξ : Ω → ℝ) :
    parametricExpectation Pos lam (fun ω ↦ α * ξ ω) =
      α * parametricExpectation Pos (1 - lam) ξ := by
  have hneg : (fun ω ↦ α * ξ ω) = fun ω ↦ (-α) * (-ξ) ω := by ext ω; simp [mul_neg, neg_neg]
  rw [hneg, parametricExpectation_smul_nonneg Pos h0 h1 (neg_nonneg.mpr hα) (-ξ),
    parametricExpectation_neg Pos h0 h1 ξ]
  ring

end NegationAndScaling

end ProbabilityTheory
