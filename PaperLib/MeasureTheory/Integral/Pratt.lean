module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Pratt's Sandwich Convergence Theorem and Moving-Domain Integral Limits

This module develops John W. Pratt's sandwich generalization of Fatou's lemma and Lebesgue's
dominated convergence theorem (`Ann. Math. Statist.` **31** (1960), 74–77; see also
P. Billingsley, *Probability and Measure*, 3rd ed., Exercise 16.4(a)), together with vector-valued
norm-dominated and moving-domain corollaries and sharpness counterexamples:

1. **Pratt's generalized Fatou sandwich inequalities** for real-valued sequences `a_n ≤ f_n ≤ b_n`
   almost everywhere whose moving integrable envelopes satisfy `a_n → a`, `b_n → b` almost
   everywhere and `∫ a_n → ∫ a`, `∫ b_n → ∫ b`: integrability of `liminf f_n` and `limsup f_n` and
   the two-sided chain
   `∫ a ≤ ∫ (liminf f_n) ≤ liminf (∫ f_n) ≤ limsup (∫ f_n) ≤ ∫ (limsup f_n) ≤ ∫ b`.
2. **Pratt's sandwich convergence theorem** along an arbitrary countably generated filter `l` (and
   sequentially along `atTop`, including the everywhere-pointwise measurable formulation):
   automatic integrability of the limit `f` when `l` is nontrivial, `L¹` convergence of the shifted
   nonnegative residuals `∫ |(f_i - a_i) - (f - a)| → 0` and `∫ |(b_i - f_i) - (b - f)| → 0`, and
   integral convergence `∫ f_i → ∫ f`, proved concisely via Scheffé's lemma and truncation.
3. **Norm-dominated vector convergence** in any real normed space `E` under moving integrable bounds
   `‖f_i x‖ ≤ g_i x` with `g_i → g` almost everywhere and `∫ g_i → ∫ g`, yielding both
   `∫ ‖f_i - f‖ → 0` and Bochner convergence `∫ f_i → ∫ f`.
4. **Moving-domain and antitone-tail set-integral limits** for almost-everywhere nonnegative
   integrable densities `p_n → p` with `∫ p_n → ∫ p` over measurable sets `A_n` whose indicators
   converge almost everywhere to `A.indicator 1`, specialized to antitone families `A_n ↓ ⋂ n, A_n`
   and superlevel tails `{ω | (n : ℝ≥0∞) ≤ D ω} ↓ {ω | D ω = ⊤}` of measurable extended-nonnegative
   functions `D : α → ℝ≥0∞`.
5. **Envelope-free witness and sharpness counterexamples** on `(ℝ, volume)`: an explicit positive
   envelope `b_n(x) = exp (-x) * 1_{(0, ∞)}(x) + (n + 1)⁻¹ * 1_{[n, n + 1]}(x)` satisfying Pratt's
   hypotheses while admitting no integrable almost-everywhere (or pointwise) dominating function, a
   moving unit-mass indicator showing `∫ b_n → ∫ b` cannot be omitted, and a signed dipole sequence
   satisfying all Pratt hypotheses with `∫ f_n = 0 → 0` while `∫ |f_n - f| = 2 ↛ 0`.

## Main declarations

- `MeasureTheory.integrable_liminf_of_ae_le`, `MeasureTheory.integrable_limsup_of_ae_le`,
  `MeasureTheory.integral_liminf_le_liminf_integral_of_tendsto_integral`,
  `MeasureTheory.limsup_integral_le_integral_limsup_of_tendsto_integral`,
  `MeasureTheory.integral_liminf_and_limsup_bounds_of_tendsto_integral`: Pratt's generalized Fatou
  sandwich inequalities.
- `MeasureTheory.integrable_of_ae_le_of_tendsto_ae`,
  `MeasureTheory.tendsto_integral_abs_sub_sub_of_le_of_tendsto_integral`,
  `MeasureTheory.tendsto_integral_abs_upper_sub_of_le_of_tendsto_integral`,
  `MeasureTheory.tendsto_integral_filter_of_le_of_tendsto_integral`,
  `MeasureTheory.tendsto_integral_of_le_of_tendsto_integral`,
  `MeasureTheory.integrable_and_tendsto_integral_of_le_of_tendsto_integral`,
  `MeasureTheory.integrable_and_tendsto_integral_of_forall_le_of_tendsto_integral`: Pratt's
  sandwich convergence theorem (filter, sequential, and everywhere-pointwise forms).
- `MeasureTheory.integrable_of_norm_le_of_tendsto_ae`,
  `MeasureTheory.tendsto_integral_norm_sub_of_norm_le_of_tendsto_integral`,
  `MeasureTheory.tendsto_integral_filter_of_norm_le_of_tendsto_integral`,
  `MeasureTheory.tendsto_integral_of_norm_le_of_tendsto_integral`,
  `MeasureTheory.integrable_and_tendsto_integral_of_norm_le_of_tendsto_integral`:
  norm-dominated convergence with moving integrable envelopes in real normed spaces.
- `MeasureTheory.tendsto_integral_abs_indicator_sub_of_nonneg_of_tendsto_integral`,
  `MeasureTheory.tendsto_setIntegral_filter_of_nonneg_of_tendsto_integral`,
  `MeasureTheory.tendsto_setIntegral_of_nonneg_of_tendsto_integral`,
  `MeasureTheory.tendsto_setIntegral_iInter_of_antitone_of_tendsto_integral`,
  `MeasureTheory.tendsto_setIntegral_natCast_le_of_nonneg_of_tendsto_integral`,
  `MeasureTheory.tendsto_setIntegral_natCast_le_zero_of_ae_ne_top`: moving-domain and shrinking-tail
  integral limits for nonnegative densities.
- `MeasureTheory.pratt_witness_no_integrable_dominator`,
  `MeasureTheory.exists_counterexample_pratt_without_upper_integral_tendsto`,
  `MeasureTheory.exists_counterexample_pratt_signed_norm_not_tendsto_zero`: envelope-free witness
  and sharpness counterexamples on `(ℝ, volume)`.

## References

* J. W. Pratt, *On interchanging limits and integrals*, Ann. Math. Statist. **31** (1960), 74–77.
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Exercise 16.4(a).
* Jonas Moss, *Infinite Diameter Confidence Sets in Hedges' Publication Bias Model*,
  arXiv:1912.09180 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section FatouSandwich

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma integrable_of_ae_sandwich {a f b : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (haf : a ≤ᵐ[μ] f) (hfb : f ≤ᵐ[μ] b) :
    Integrable f μ := by
  refine (ha.norm.add hb.norm).mono' hf ?_
  filter_upwards [haf, hfb] with x hax hxb
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · linarith [le_abs_self (a x), neg_abs_le (a x), le_abs_self (b x), neg_abs_le (b x)]
  · linarith [le_abs_self (a x), neg_abs_le (a x), le_abs_self (b x), neg_abs_le (b x)]

private lemma tendsto_natCast_add_one_inv :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private lemma seq_sandwich_liminf_limsup {u v w : ℕ → ℝ} {a₀ b₀ : ℝ}
    (huv : ∀ n, u n ≤ v n) (hvw : ∀ n, v n ≤ w n)
    (hu : Tendsto u atTop (𝓝 a₀)) (hw : Tendsto w atTop (𝓝 b₀)) :
    IsBoundedUnder (· ≥ ·) atTop v ∧
      IsBoundedUnder (· ≤ ·) atTop v ∧
      a₀ ≤ liminf v atTop ∧
      liminf v atTop ≤ limsup v atTop ∧
      limsup v atTop ≤ b₀ := by
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v :=
    ⟨a₀ - 1, eventually_map.2 (by
      filter_upwards [(tendsto_order.1 hu).1 (a₀ - 1) (by linarith)] with n hn
      exact hn.le.trans (huv n))⟩
  have hv_le : IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨b₀ + 1, eventually_map.2 (by
      filter_upwards [(tendsto_order.1 hw).2 (b₀ + 1) (by linarith)] with n hn
      exact (hvw n).trans hn.le)⟩
  have ha_le : a₀ ≤ liminf v atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    refine le_liminf_of_le hv_le.isCobounded_ge ?_
    filter_upwards [(tendsto_order.1 hu).1 c hc] with n hn using hn.le.trans (huv n)
  have hle_b : limsup v atTop ≤ b₀ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    refine limsup_le_of_le hv_ge.isCobounded_le ?_
    filter_upwards [(tendsto_order.1 hw).2 c hc] with n hn using (hvw n).trans hn.le
  exact ⟨hv_ge, hv_le, ha_le, liminf_le_limsup hv_le hv_ge, hle_b⟩

private lemma liminf_neg_eq_neg_limsup {u : ℕ → ℝ}
    (hu_ge : IsBoundedUnder (· ≥ ·) atTop u) (hu_le : IsBoundedUnder (· ≤ ·) atTop u) :
    liminf (fun n ↦ -u n) atTop = -limsup u atTop := by
  have hneg_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ -u n) := by
    rcases hu_le with ⟨B, hB⟩
    exact ⟨-B, eventually_map.2 ((eventually_map.1 hB).mono fun _ h ↦ neg_le_neg h)⟩
  have hneg_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ -u n) := by
    rcases hu_ge with ⟨A, hA⟩
    exact ⟨-A, eventually_map.2 ((eventually_map.1 hA).mono fun _ h ↦ neg_le_neg h)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hfreq : ∃ᶠ n in atTop, -u n ≤ c := by
      have hf := frequently_lt_of_lt_limsup hu_ge.isCobounded_le (b := -c) (by linarith)
      exact hf.mono fun n hn ↦ by linarith
    exact liminf_le_of_frequently_le hfreq hneg_ge
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hev : ∀ᶠ n in atTop, c ≤ -u n := by
      have he := eventually_lt_of_limsup_lt (b := -c) (by linarith) hu_le
      exact he.mono fun n hn ↦ by linarith
    exact le_liminf_of_le hneg_le.isCobounded_ge hev

private lemma ae_liminf_limsup_sandwich {a f b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x))) :
    ∀ᵐ x ∂μ,
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f n x) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n x) ∧
      a₀ x ≤ liminf (fun n ↦ f n x) atTop ∧
      liminf (fun n ↦ f n x) atTop ≤ limsup (fun n ↦ f n x) atTop ∧
      limsup (fun n ↦ f n x) atTop ≤ b₀ x := by
  filter_upwards [ae_all_iff.2 haf, ae_all_iff.2 hfb, ha_lim, hb_lim] with x hx_af hx_fb hxa hxb
  exact seq_sandwich_liminf_limsup hx_af hx_fb hxa hxb

/-- If `a_n ≤ f_n ≤ b_n` almost everywhere for `μ`-a.e. strongly measurable functions `f_n` and
`a_n → a₀`, `b_n → b₀` almost everywhere with `a₀, b₀` integrable, then the pointwise lower limit
`x ↦ liminf (fun n ↦ f n x) atTop` is integrable. -/
theorem integrable_liminf_of_ae_le {a f b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x))) :
    Integrable (fun x ↦ liminf (fun n ↦ f n x) atTop) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ liminf (fun n ↦ f n x) atTop) μ :=
    (AEMeasurable.liminf fun n ↦ (hf_meas n).aemeasurable).aestronglyMeasurable
  have hs := ae_liminf_limsup_sandwich haf hfb ha_lim hb_lim
  exact integrable_of_ae_sandwich hmeas ha0_int hb0_int
    (hs.mono fun _ h ↦ h.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.1.trans h.2.2.2.2)

/-- If `a_n ≤ f_n ≤ b_n` almost everywhere for `μ`-a.e. strongly measurable functions `f_n` and
`a_n → a₀`, `b_n → b₀` almost everywhere with `a₀, b₀` integrable, then the pointwise upper limit
`x ↦ limsup (fun n ↦ f n x) atTop` is integrable. -/
theorem integrable_limsup_of_ae_le {a f b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x))) :
    Integrable (fun x ↦ limsup (fun n ↦ f n x) atTop) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ limsup (fun n ↦ f n x) atTop) μ :=
    (AEMeasurable.limsup fun n ↦ (hf_meas n).aemeasurable).aestronglyMeasurable
  have hs := ae_liminf_limsup_sandwich haf hfb ha_lim hb_lim
  exact integrable_of_ae_sandwich hmeas ha0_int hb0_int
    (hs.mono fun _ h ↦ h.2.2.1.trans h.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2)

/-- **Pratt's lower Fatou inequality.** If `a_n ≤ f_n ≤ b_n` almost everywhere with integrable
moving envelopes `a_n → a₀` and `b_n → b₀` almost everywhere whose integrals converge to `∫ a₀` and
`∫ b₀`, then `∫ (liminf f_n) ∂μ ≤ liminf (∫ f_n ∂μ)`. -/
theorem integral_liminf_le_liminf_integral_of_tendsto_integral
    {a f b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha_int : ∀ n, Integrable (a n) μ) (hb_int : ∀ n, Integrable (b n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun n ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun n ↦ ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, b₀ x ∂μ))) :
    ∫ x, liminf (fun n ↦ f n x) atTop ∂μ ≤ liminf (fun n ↦ ∫ x, f n x ∂μ) atTop := by
  have hf_int (n : ℕ) : Integrable (f n) μ :=
    integrable_of_ae_sandwich (hf_meas n) (ha_int n) (hb_int n) (haf n) (hfb n)
  have hliminf_int : Integrable (fun x ↦ liminf (fun n ↦ f n x) atTop) μ :=
    integrable_liminf_of_ae_le hf_meas ha0_int hb0_int haf hfb ha_lim hb_lim
  have hs := ae_liminf_limsup_sandwich haf hfb ha_lim hb_lim
  have hI_sandwich := seq_sandwich_liminf_limsup
    (fun n ↦ integral_mono_ae (ha_int n) (hf_int n) (haf n))
    (fun n ↦ integral_mono_ae (hf_int n) (hb_int n) (hfb n))
    ha_int_lim hb_int_lim
  have hptwise : ∀ᵐ x ∂μ,
      ENNReal.ofReal (liminf (fun n ↦ f n x) atTop - a₀ x) ≤
        liminf (fun n ↦ ENNReal.ofReal (f n x - a n x)) atTop := by
    filter_upwards [hs, ha_lim] with x hx hxa
    have hstep (k : ℕ) :
        ENNReal.ofReal (liminf (fun n ↦ f n x) atTop - a₀ x - ((k : ℝ) + 1)⁻¹) ≤
          liminf (fun n ↦ ENNReal.ofReal (f n x - a n x)) atTop := by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hev1 : ∀ᶠ n in atTop,
          liminf (fun n ↦ f n x) atTop - ((k : ℝ) + 1)⁻¹ / 2 < f n x :=
        eventually_lt_of_lt_liminf (by linarith) hx.1
      have hev2 : ∀ᶠ n in atTop, a n x < a₀ x + ((k : ℝ) + 1)⁻¹ / 2 :=
        (tendsto_order.1 hxa).2 _ (by linarith)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hev1, hev2] with n hn1 hn2
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have htend : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal (liminf (fun n ↦ f n x) atTop - a₀ x - ((k : ℝ) + 1)⁻¹))
        atTop (𝓝 (ENNReal.ofReal (liminf (fun n ↦ f n x) atTop - a₀ x))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa using tendsto_const_nhds.sub tendsto_natCast_add_one_inv
    exact le_of_tendsto' htend hstep
  have hfatou :
      ENNReal.ofReal ((∫ x, liminf (fun n ↦ f n x) atTop ∂μ) - ∫ x, a₀ x ∂μ) ≤
        liminf (fun n ↦ ENNReal.ofReal ((∫ x, f n x ∂μ) - ∫ x, a n x ∂μ)) atTop := by
    calc ENNReal.ofReal ((∫ x, liminf (fun n ↦ f n x) atTop ∂μ) - ∫ x, a₀ x ∂μ)
        = ENNReal.ofReal (∫ x, (liminf (fun n ↦ f n x) atTop - a₀ x) ∂μ) := by
          rw [integral_sub hliminf_int ha0_int]
      _ = ∫⁻ x, ENNReal.ofReal (liminf (fun n ↦ f n x) atTop - a₀ x) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal (hliminf_int.sub ha0_int)
            (hs.mono fun _ h ↦ sub_nonneg.mpr h.2.2.1)
      _ ≤ ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (f n x - a n x)) atTop ∂μ :=
          lintegral_mono_ae hptwise
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x - a n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            ((hf_meas n).sub (ha_int n).aestronglyMeasurable).aemeasurable.ennreal_ofReal
      _ = liminf (fun n ↦ ENNReal.ofReal ((∫ x, f n x ∂μ) - ∫ x, a n x ∂μ)) atTop := by
          congr 1; ext n
          have hsub_int : Integrable (fun x ↦ f n x - a n x) μ := (hf_int n).sub (ha_int n)
          rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
            ((haf n).mono fun _ h ↦ sub_nonneg.mpr h), integral_sub (hf_int n) (ha_int n)]
  set L := liminf (fun n ↦ ∫ x, f n x ∂μ) atTop with hL_def
  set Ia := ∫ x, a₀ x ∂μ
  suffices hsub : (∫ x, liminf (fun n ↦ f n x) atTop ∂μ) - Ia ≤ L - Ia by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq1 : ∃ᶠ n in atTop, ∫ x, f n x ∂μ < L + ε / 2 :=
    frequently_lt_of_liminf_lt hI_sandwich.2.1.isCobounded_ge (by rw [← hL_def]; linarith)
  have hev2 : ∀ᶠ n in atTop, Ia - ε / 2 < ∫ x, a n x ∂μ :=
    (tendsto_order.1 ha_int_lim).1 _ (by linarith)
  have hfreq : ∃ᶠ n in atTop,
      ENNReal.ofReal ((∫ x, f n x ∂μ) - ∫ x, a n x ∂μ) ≤ ENNReal.ofReal (L - Ia + ε) :=
    (hfreq1.and_eventually hev2).mono fun n ⟨hn1, hn2⟩ ↦ ENNReal.ofReal_le_ofReal (by linarith)
  have hle_enn :
      ENNReal.ofReal ((∫ x, liminf (fun n ↦ f n x) atTop ∂μ) - Ia) ≤
        ENNReal.ofReal (L - Ia + ε) :=
    hfatou.trans (liminf_le_of_frequently_le' hfreq)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hI_sandwich.2.2.1])).1 hle_enn

/-- **Pratt's reverse (upper) Fatou inequality.** If `a_n ≤ f_n ≤ b_n` almost everywhere with
integrable moving envelopes `a_n → a₀` and `b_n → b₀` almost everywhere whose integrals converge to
`∫ a₀` and `∫ b₀`, then `limsup (∫ f_n ∂μ) ≤ ∫ (limsup f_n) ∂μ`. -/
theorem limsup_integral_le_integral_limsup_of_tendsto_integral
    {a f b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha_int : ∀ n, Integrable (a n) μ) (hb_int : ∀ n, Integrable (b n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun n ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun n ↦ ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, b₀ x ∂μ))) :
    limsup (fun n ↦ ∫ x, f n x ∂μ) atTop ≤ ∫ x, limsup (fun n ↦ f n x) atTop ∂μ := by
  have hf_int (n : ℕ) : Integrable (f n) μ :=
    integrable_of_ae_sandwich (hf_meas n) (ha_int n) (hb_int n) (haf n) (hfb n)
  have hs := ae_liminf_limsup_sandwich haf hfb ha_lim hb_lim
  have hI := seq_sandwich_liminf_limsup
    (fun n ↦ integral_mono_ae (ha_int n) (hf_int n) (haf n))
    (fun n ↦ integral_mono_ae (hf_int n) (hb_int n) (hfb n))
    ha_int_lim hb_int_lim
  have hneg := integral_liminf_le_liminf_integral_of_tendsto_integral
    (a := fun n x ↦ -b n x) (f := fun n x ↦ -f n x) (b := fun n x ↦ -a n x)
    (a₀ := fun x ↦ -b₀ x) (b₀ := fun x ↦ -a₀ x)
    (fun n ↦ (hf_meas n).neg) (fun n ↦ (hb_int n).neg) (fun n ↦ (ha_int n).neg)
    hb0_int.neg ha0_int.neg
    (fun n ↦ (hfb n).mono fun _ h ↦ neg_le_neg h)
    (fun n ↦ (haf n).mono fun _ h ↦ neg_le_neg h)
    (hb_lim.mono fun _ h ↦ h.neg) (ha_lim.mono fun _ h ↦ h.neg)
    (by simpa [integral_neg] using hb_int_lim.neg)
    (by simpa [integral_neg] using ha_int_lim.neg)
  have hlhs : ∫ x, liminf (fun n ↦ -f n x) atTop ∂μ = -∫ x, limsup (fun n ↦ f n x) atTop ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (hs.mono fun x hx ↦ liminf_neg_eq_neg_limsup hx.1 hx.2.1)
  have hrhs : liminf (fun n ↦ ∫ x, -f n x ∂μ) atTop = -limsup (fun n ↦ ∫ x, f n x ∂μ) atTop := by
    simp_rw [integral_neg]
    exact liminf_neg_eq_neg_limsup hI.1 hI.2.1
  rw [hlhs, hrhs] at hneg
  linarith

/-- **Pratt's full Fatou sandwich chain.** Under moving integrable envelopes `a_n ≤ f_n ≤ b_n`
almost everywhere with `a_n → a₀`, `b_n → b₀` almost everywhere and `∫ a_n → ∫ a₀`, `∫ b_n → ∫ b₀`,
every `f_n`, `liminf f_n`, and `limsup f_n` is integrable, the sequence of integrals `∫ f_n` is
bounded above and below, and
`∫ a₀ ≤ ∫ (liminf f_n) ≤ liminf (∫ f_n) ≤ limsup (∫ f_n) ≤ ∫ (limsup f_n) ≤ ∫ b₀`. -/
theorem integral_liminf_and_limsup_bounds_of_tendsto_integral
    {a f b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha_int : ∀ n, Integrable (a n) μ) (hb_int : ∀ n, Integrable (b n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun n ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun n ↦ ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, b₀ x ∂μ))) :
    (∀ n, Integrable (f n) μ) ∧
      Integrable (fun x ↦ liminf (fun n ↦ f n x) atTop) μ ∧
      Integrable (fun x ↦ limsup (fun n ↦ f n x) atTop) μ ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ∫ x, f n x ∂μ) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ x, f n x ∂μ) ∧
      ∫ x, a₀ x ∂μ ≤ ∫ x, liminf (fun n ↦ f n x) atTop ∂μ ∧
      ∫ x, liminf (fun n ↦ f n x) atTop ∂μ ≤ liminf (fun n ↦ ∫ x, f n x ∂μ) atTop ∧
      liminf (fun n ↦ ∫ x, f n x ∂μ) atTop ≤ limsup (fun n ↦ ∫ x, f n x ∂μ) atTop ∧
      limsup (fun n ↦ ∫ x, f n x ∂μ) atTop ≤ ∫ x, limsup (fun n ↦ f n x) atTop ∂μ ∧
      ∫ x, limsup (fun n ↦ f n x) atTop ∂μ ≤ ∫ x, b₀ x ∂μ := by
  have hf_int (n : ℕ) : Integrable (f n) μ :=
    integrable_of_ae_sandwich (hf_meas n) (ha_int n) (hb_int n) (haf n) (hfb n)
  have hliminf_int := integrable_liminf_of_ae_le hf_meas ha0_int hb0_int haf hfb ha_lim hb_lim
  have hlimsup_int := integrable_limsup_of_ae_le hf_meas ha0_int hb0_int haf hfb ha_lim hb_lim
  have hs := ae_liminf_limsup_sandwich haf hfb ha_lim hb_lim
  have hI := seq_sandwich_liminf_limsup
    (fun n ↦ integral_mono_ae (ha_int n) (hf_int n) (haf n))
    (fun n ↦ integral_mono_ae (hf_int n) (hb_int n) (hfb n))
    ha_int_lim hb_int_lim
  exact ⟨hf_int, hliminf_int, hlimsup_int, hI.1, hI.2.1,
    integral_mono_ae ha0_int hliminf_int (hs.mono fun _ h ↦ h.2.2.1),
    integral_liminf_le_liminf_integral_of_tendsto_integral hf_meas ha_int hb_int ha0_int hb0_int
      haf hfb ha_lim hb_lim ha_int_lim hb_int_lim,
    hI.2.2.2.1,
    limsup_integral_le_integral_limsup_of_tendsto_integral hf_meas ha_int hb_int ha0_int hb0_int
      haf hfb ha_lim hb_lim ha_int_lim hb_int_lim,
    integral_mono_ae hlimsup_int hb0_int (hs.mono fun _ h ↦ h.2.2.2.2)⟩

end FatouSandwich

section SandwichConvergence

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}

private lemma ae_le_limit_of_tendsto_ae [l.IsCountablyGenerated] [l.NeBot]
    {a f b : ι → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (haf : ∀ i, a i ≤ᵐ[μ] f i) (hfb : ∀ i, f i ≤ᵐ[μ] b i)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ a i x) l (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ b i x) l (𝓝 (b₀ x))) :
    a₀ ≤ᵐ[μ] f₀ ∧ f₀ ≤ᵐ[μ] b₀ := by
  rcases l.exists_seq_tendsto with ⟨v, hv⟩
  have hv_af : ∀ᵐ x ∂μ, ∀ n, a (v n) x ≤ f (v n) x := ae_all_iff.2 fun n ↦ haf (v n)
  have hv_fb : ∀ᵐ x ∂μ, ∀ n, f (v n) x ≤ b (v n) x := ae_all_iff.2 fun n ↦ hfb (v n)
  constructor
  · filter_upwards [hv_af, ha_lim, hf_lim] with x hx ha hf
    exact le_of_tendsto_of_tendsto (ha.comp hv) (hf.comp hv) (Eventually.of_forall hx)
  · filter_upwards [hv_fb, hf_lim, hb_lim] with x hx hf hb
    exact le_of_tendsto_of_tendsto (hf.comp hv) (hb.comp hv) (Eventually.of_forall hx)

/-- Along any nontrivial countably generated filter `l`, if `μ`-a.e. strongly measurable functions
`f_i` satisfy `a_i ≤ f_i ≤ b_i` almost everywhere and `a_i → a₀`, `f_i → f₀`, `b_i → b₀` almost
everywhere with `a₀, b₀` integrable, then `f₀` is automatically integrable. -/
theorem integrable_of_ae_le_of_tendsto_ae [l.IsCountablyGenerated] [l.NeBot]
    {a f b : ι → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ i, a i ≤ᵐ[μ] f i) (hfb : ∀ i, f i ≤ᵐ[μ] b i)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ a i x) l (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ b i x) l (𝓝 (b₀ x))) :
    Integrable f₀ μ := by
  have hf₀_meas : AEStronglyMeasurable f₀ μ := aestronglyMeasurable_of_tendsto_ae l hf_meas hf_lim
  rcases ae_le_limit_of_tendsto_ae haf hfb ha_lim hf_lim hb_lim with ⟨ha₀f₀, hf₀b₀⟩
  exact integrable_of_ae_sandwich hf₀_meas ha0_int hb0_int ha₀f₀ hf₀b₀

/-- **Pratt's `L¹` convergence for lower-shifted residuals.** Under Pratt's sandwich hypotheses
along a countably generated filter `l`, the nonnegative differences `f_i - a_i` converge in `L¹(μ)`
to `f₀ - a₀`: `∫ |(f_i - a_i) - (f₀ - a₀)| ∂μ → 0`. -/
theorem tendsto_integral_abs_sub_sub_of_le_of_tendsto_integral [l.IsCountablyGenerated]
    {a f b : ι → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (ha_int : ∀ i, Integrable (a i) μ) (hb_int : ∀ i, Integrable (b i) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ i, a i ≤ᵐ[μ] f i) (hfb : ∀ i, f i ≤ᵐ[μ] b i)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ a i x) l (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ b i x) l (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun i ↦ ∫ x, a i x ∂μ) l (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun i ↦ ∫ x, b i x ∂μ) l (𝓝 (∫ x, b₀ x ∂μ))) :
    Tendsto (fun i ↦ ∫ x, |(f i x - a i x) - (f₀ x - a₀ x)| ∂μ) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have : l.NeBot := hl
  have hf_int (i : ι) : Integrable (f i) μ :=
    integrable_of_ae_sandwich (hf_meas i) (ha_int i) (hb_int i) (haf i) (hfb i)
  have hf₀_int : Integrable f₀ μ :=
    integrable_of_ae_le_of_tendsto_ae hf_meas ha0_int hb0_int haf hfb ha_lim hf_lim hb_lim
  rcases ae_le_limit_of_tendsto_ae haf hfb ha_lim hf_lim hb_lim with ⟨ha₀f₀, hf₀b₀⟩
  -- Step 1: Scheffé's lemma on the nonnegative envelope width `u i = b i - a i → u₀ = b₀ - a₀`.
  let u : ι → α → ℝ := fun i x ↦ b i x - a i x
  let u₀ : α → ℝ := fun x ↦ b₀ x - a₀ x
  have hu_int (i : ι) : Integrable (u i) μ := (hb_int i).sub (ha_int i)
  have hu₀_int : Integrable u₀ μ := hb0_int.sub ha0_int
  have hu_nonneg (i : ι) : 0 ≤ᵐ[μ] u i := by
    filter_upwards [haf i, hfb i] with x hax hxb using sub_nonneg.mpr (hax.trans hxb)
  have hu_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ u i x) l (𝓝 (u₀ x)) := by
    filter_upwards [hb_lim, ha_lim] with x hbx hax using hbx.sub hax
  have hu_int_lim : Tendsto (fun i ↦ ∫ x, u i x ∂μ) l (𝓝 (∫ x, u₀ x ∂μ)) := by
    have hcongr (i : ι) : ∫ x, u i x ∂μ = (∫ x, b i x ∂μ) - ∫ x, a i x ∂μ :=
      integral_sub (hb_int i) (ha_int i)
    simp_rw [hcongr]
    rw [show ∫ x, u₀ x ∂μ = (∫ x, b₀ x ∂μ) - ∫ x, a₀ x ∂μ from integral_sub hb0_int ha0_int]
    exact hb_int_lim.sub ha_int_lim
  have hu_L1 : Tendsto (fun i ↦ ∫ x, ‖u i x - u₀ x‖ ∂μ) l (𝓝 0) :=
    tendsto_integral_norm_sub_of_tendsto_integral hu_int hu₀_int hu_nonneg hu_lim hu_int_lim
  -- Step 2: Dominated convergence on the truncated family `h i = min (f i - a i) u₀`.
  let g : ι → α → ℝ := fun i x ↦ f i x - a i x
  let g₀ : α → ℝ := fun x ↦ f₀ x - a₀ x
  let h : ι → α → ℝ := fun i x ↦ min (g i x) (u₀ x)
  have hg_int (i : ι) : Integrable (g i) μ := (hf_int i).sub (ha_int i)
  have hg0_int : Integrable g₀ μ := hf₀_int.sub ha0_int
  have hg₀_bounds : ∀ᵐ x ∂μ, 0 ≤ g₀ x ∧ g₀ x ≤ u₀ x := by
    filter_upwards [ha₀f₀, hf₀b₀] with x h1 h2
    exact ⟨sub_nonneg.mpr h1, sub_le_sub_right h2 _⟩
  have hh_int (i : ι) : Integrable (h i) μ := by
    have hh_meas : AEStronglyMeasurable (h i) μ :=
      ((hg_int i).aemeasurable.inf hu₀_int.aemeasurable).aestronglyMeasurable
    refine integrable_of_ae_sandwich hh_meas (integrable_zero _ _ _) hu₀_int ?_
      (Eventually.of_forall fun _ ↦ min_le_right _ _)
    filter_upwards [haf i, hg₀_bounds] with x hax ⟨hg0, hgu⟩
    exact le_min (sub_nonneg.mpr hax) (hg0.trans hgu)
  have hh_L1 : Tendsto (fun i ↦ ∫ x, |h i x - g₀ x| ∂μ) l (𝓝 0) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence u₀
      (F := fun i x ↦ |h i x - g₀ x|) (f := 0)
      (Eventually.of_forall fun i ↦ ((hh_int i).sub hg0_int).abs.aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ by
        filter_upwards [haf i, hg₀_bounds] with x hax ⟨hg0, hgu⟩
        have hg_nn : 0 ≤ g i x := sub_nonneg.mpr hax
        have hh_nn : 0 ≤ h i x := le_min hg_nn (hg0.trans hgu)
        have hh_le : h i x ≤ u₀ x := min_le_right _ _
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        exact ⟨by linarith, by linarith⟩)
      hu₀_int
      (by
        filter_upwards [hf_lim, ha_lim, hg₀_bounds] with x hfx hax ⟨_, hgu⟩
        have hmin : Tendsto (fun i ↦ h i x) l (𝓝 (g₀ x)) := by
          simpa [h, g, g₀, min_eq_left hgu] using (hfx.sub hax).min (tendsto_const_nhds (x := u₀ x))
        simpa using (hmin.sub_const (g₀ x)).abs)
    simpa using hdct
  -- Step 3: Squeeze the truncation tail `|g i - h i| ≤ ‖u i - u₀‖`.
  have htail_L1 : Tendsto (fun i ↦ ∫ x, |g i x - h i x| ∂μ) l (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun i ↦ ?_) hu_L1
    refine integral_mono_ae ((hg_int i).sub (hh_int i)).abs ((hu_int i).sub hu₀_int).norm ?_
    filter_upwards [haf i, hfb i] with x hax hxb
    simp only [h, g, u, Real.norm_eq_abs]
    rcases le_total (f i x - a i x) (u₀ x) with hle | hle
    · rw [min_eq_left hle, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (sub_le_sub_right (sub_le_sub_right hxb (a i x)) (u₀ x)).trans (le_abs_self _)
  -- Step 4: Triangle inequality `|g i - g₀| ≤ |g i - h i| + |h i - g₀|`.
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
    (by simpa using htail_L1.add hh_L1)
  have h1_int : Integrable (fun x ↦ |g i x - h i x|) μ := ((hg_int i).sub (hh_int i)).abs
  have h2_int : Integrable (fun x ↦ |h i x - g₀ x|) μ := ((hh_int i).sub hg0_int).abs
  have h0_int : Integrable (fun x ↦ |(f i x - a i x) - (f₀ x - a₀ x)|) μ :=
    ((hg_int i).sub hg0_int).abs
  rw [← integral_add h1_int h2_int]
  refine integral_mono_ae h0_int (h1_int.add h2_int) (Eventually.of_forall fun x ↦ ?_)
  simpa [g, g₀] using abs_sub_le (g i x) (h i x) (g₀ x)

/-- **Pratt's `L¹` convergence for upper-shifted residuals.** Under Pratt's sandwich hypotheses
along a countably generated filter `l`, the nonnegative differences `b_i - f_i` converge in `L¹(μ)`
to `b₀ - f₀`: `∫ |(b_i - f_i) - (b₀ - f₀)| ∂μ → 0`. -/
theorem tendsto_integral_abs_upper_sub_of_le_of_tendsto_integral [l.IsCountablyGenerated]
    {a f b : ι → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (ha_int : ∀ i, Integrable (a i) μ) (hb_int : ∀ i, Integrable (b i) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ i, a i ≤ᵐ[μ] f i) (hfb : ∀ i, f i ≤ᵐ[μ] b i)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ a i x) l (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ b i x) l (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun i ↦ ∫ x, a i x ∂μ) l (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun i ↦ ∫ x, b i x ∂μ) l (𝓝 (∫ x, b₀ x ∂μ))) :
    Tendsto (fun i ↦ ∫ x, |(b i x - f i x) - (b₀ x - f₀ x)| ∂μ) l (𝓝 0) := by
  have hneg := tendsto_integral_abs_sub_sub_of_le_of_tendsto_integral (l := l)
    (a := fun i x ↦ -b i x) (f := fun i x ↦ -f i x) (b := fun i x ↦ -a i x)
    (a₀ := fun x ↦ -b₀ x) (f₀ := fun x ↦ -f₀ x) (b₀ := fun x ↦ -a₀ x)
    (fun i ↦ (hf_meas i).neg) (fun i ↦ (hb_int i).neg) (fun i ↦ (ha_int i).neg)
    hb0_int.neg ha0_int.neg
    (fun i ↦ (hfb i).mono fun _ h ↦ neg_le_neg h)
    (fun i ↦ (haf i).mono fun _ h ↦ neg_le_neg h)
    (hb_lim.mono fun _ h ↦ h.neg) (hf_lim.mono fun _ h ↦ h.neg) (ha_lim.mono fun _ h ↦ h.neg)
    (by simpa [integral_neg] using hb_int_lim.neg)
    (by simpa [integral_neg] using ha_int_lim.neg)
  refine hneg.congr fun i ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  congr 1
  ring

/-- **Pratt's sandwich convergence theorem (filter form).** Let `l` be a countably generated filter.
If `a_i ≤ f_i ≤ b_i` almost everywhere for `μ`-a.e. strongly measurable functions `f_i` and
integrable envelopes `a_i, b_i`, with `a_i → a₀`, `f_i → f₀`, `b_i → b₀` almost everywhere for
integrable `a₀, b₀` and `∫ a_i ∂μ → ∫ a₀ ∂μ`, `∫ b_i ∂μ → ∫ b₀ ∂μ` along `l`, then
`∫ f_i ∂μ → ∫ f₀ ∂μ` along `l`. -/
theorem tendsto_integral_filter_of_le_of_tendsto_integral [l.IsCountablyGenerated]
    {a f b : ι → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (ha_int : ∀ i, Integrable (a i) μ) (hb_int : ∀ i, Integrable (b i) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ i, a i ≤ᵐ[μ] f i) (hfb : ∀ i, f i ≤ᵐ[μ] b i)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ a i x) l (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ b i x) l (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun i ↦ ∫ x, a i x ∂μ) l (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun i ↦ ∫ x, b i x ∂μ) l (𝓝 (∫ x, b₀ x ∂μ))) :
    Tendsto (fun i ↦ ∫ x, f i x ∂μ) l (𝓝 (∫ x, f₀ x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have : l.NeBot := hl
  have hf_int (i : ι) : Integrable (f i) μ :=
    integrable_of_ae_sandwich (hf_meas i) (ha_int i) (hb_int i) (haf i) (hfb i)
  have hf₀_int : Integrable f₀ μ :=
    integrable_of_ae_le_of_tendsto_ae hf_meas ha0_int hb0_int haf hfb ha_lim hf_lim hb_lim
  have hshift := tendsto_integral_abs_sub_sub_of_le_of_tendsto_integral hf_meas ha_int hb_int
    ha0_int hb0_int haf hfb ha_lim hf_lim hb_lim ha_int_lim hb_int_lim
  have hdiff_zero : Tendsto (fun i ↦ ∫ x, ((f i x - a i x) - (f₀ x - a₀ x)) ∂μ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hshift
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm fun x ↦ (f i x - a i x) - (f₀ x - a₀ x)
  have hdecomp (i : ι) :
      ∫ x, f i x ∂μ =
        ∫ x, f₀ x ∂μ + ∫ x, ((f i x - a i x) - (f₀ x - a₀ x)) ∂μ +
          ((∫ x, a i x ∂μ) - ∫ x, a₀ x ∂μ) := by
    have hgi : Integrable (fun x ↦ f i x - a i x) μ := (hf_int i).sub (ha_int i)
    have hg0 : Integrable (fun x ↦ f₀ x - a₀ x) μ := hf₀_int.sub ha0_int
    rw [integral_sub hgi hg0, integral_sub (hf_int i) (ha_int i), integral_sub hf₀_int ha0_int]
    ring
  simp_rw [hdecomp]
  have ht := ((tendsto_const_nhds (x := ∫ x, f₀ x ∂μ)).add hdiff_zero).add
    (ha_int_lim.sub_const (∫ x, a₀ x ∂μ))
  simpa using ht

/-- **Pratt's sandwich convergence theorem (sequential form).** If `a_n ≤ f_n ≤ b_n` almost
everywhere for `μ`-a.e. strongly measurable functions `f_n` and integrable envelopes `a_n, b_n`,
with `a_n → a₀`, `f_n → f₀`, `b_n → b₀` almost everywhere for integrable `a₀, b₀` and
`∫ a_n ∂μ → ∫ a₀ ∂μ`, `∫ b_n ∂μ → ∫ b₀ ∂μ` as `n → ∞`, then `∫ f_n ∂μ → ∫ f₀ ∂μ`. -/
theorem tendsto_integral_of_le_of_tendsto_integral
    {a f b : ℕ → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha_int : ∀ n, Integrable (a n) μ) (hb_int : ∀ n, Integrable (b n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun n ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun n ↦ ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, b₀ x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) :=
  tendsto_integral_filter_of_le_of_tendsto_integral hf_meas ha_int hb_int ha0_int hb0_int
    haf hfb ha_lim hf_lim hb_lim ha_int_lim hb_int_lim

/-- **Pratt's sequential sandwich convergence theorem with deduced integrability.** For sequences
indexed by `ℕ`, Pratt's sandwich hypotheses automatically yield `Integrable f₀ μ` (as a conclusion,
not an assumption), `∫ |(f_n - a_n) - (f₀ - a₀)| ∂μ → 0`, and `∫ f_n ∂μ → ∫ f₀ ∂μ`. -/
theorem integrable_and_tendsto_integral_of_le_of_tendsto_integral
    {a f b : ℕ → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (ha_int : ∀ n, Integrable (a n) μ) (hb_int : ∀ n, Integrable (b n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n, a n ≤ᵐ[μ] f n) (hfb : ∀ n, f n ≤ᵐ[μ] b n)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hb_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun n ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun n ↦ ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, b₀ x ∂μ))) :
    Integrable f₀ μ ∧
      Tendsto (fun n ↦ ∫ x, |(f n x - a n x) - (f₀ x - a₀ x)| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) :=
  ⟨integrable_of_ae_le_of_tendsto_ae hf_meas ha0_int hb0_int haf hfb ha_lim hf_lim hb_lim,
    tendsto_integral_abs_sub_sub_of_le_of_tendsto_integral hf_meas ha_int hb_int ha0_int hb0_int
      haf hfb ha_lim hf_lim hb_lim ha_int_lim hb_int_lim,
    tendsto_integral_of_le_of_tendsto_integral hf_meas ha_int hb_int ha0_int hb0_int
      haf hfb ha_lim hf_lim hb_lim ha_int_lim hb_int_lim⟩

/-- **Everywhere-pointwise measurable specialization of Pratt's theorem** (Billingsley,
*Probability and Measure*, 3rd ed., Exercise 16.4(a)): if measurable functions `f_n` satisfy
`a_n x ≤ f_n x ≤ b_n x` for all `n` and `x`, `a_n x → a₀ x`, `f_n x → f₀ x`, and `b_n x → b₀ x` for
all `x`, and `a_n, b_n, a₀, b₀` are integrable with `∫ a_n ∂μ → ∫ a₀ ∂μ` and `∫ b_n ∂μ → ∫ b₀ ∂μ`,
then `f₀` is integrable, `∫ |(f_n - a_n) - (f₀ - a₀)| ∂μ → 0`, and `∫ f_n ∂μ → ∫ f₀ ∂μ`. -/
theorem integrable_and_tendsto_integral_of_forall_le_of_tendsto_integral
    {a f b : ℕ → α → ℝ} {a₀ f₀ b₀ : α → ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (ha_int : ∀ n, Integrable (a n) μ) (hb_int : ∀ n, Integrable (b n) μ)
    (ha0_int : Integrable a₀ μ) (hb0_int : Integrable b₀ μ)
    (haf : ∀ n x, a n x ≤ f n x) (hfb : ∀ n x, f n x ≤ b n x)
    (ha_lim : ∀ x, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x)))
    (hf_lim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hb_lim : ∀ x, Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    (ha_int_lim : Tendsto (fun n ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, a₀ x ∂μ)))
    (hb_int_lim : Tendsto (fun n ↦ ∫ x, b n x ∂μ) atTop (𝓝 (∫ x, b₀ x ∂μ))) :
    Integrable f₀ μ ∧
      Tendsto (fun n ↦ ∫ x, |(f n x - a n x) - (f₀ x - a₀ x)| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) :=
  integrable_and_tendsto_integral_of_le_of_tendsto_integral
    (fun n ↦ (hf_meas n).aestronglyMeasurable) ha_int hb_int ha0_int hb0_int
    (fun n ↦ Eventually.of_forall (haf n)) (fun n ↦ Eventually.of_forall (hfb n))
    (Eventually.of_forall ha_lim) (Eventually.of_forall hf_lim) (Eventually.of_forall hb_lim)
    ha_int_lim hb_int_lim

end SandwichConvergence

section NormDominated

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}

/-- Along any nontrivial countably generated filter `l`, if `μ`-a.e. strongly measurable functions
`f_i : α → E` satisfy `‖f_i x‖ ≤ g_i x` almost everywhere and `f_i → f₀`, `g_i → g₀` almost
everywhere with `g₀` integrable, then `f₀` is integrable. -/
theorem integrable_of_norm_le_of_tendsto_ae [NormedAddCommGroup E]
    [l.IsCountablyGenerated] [l.NeBot]
    {f : ι → α → E} {f₀ : α → E} {g : ι → α → ℝ} {g₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg0_int : Integrable g₀ μ)
    (hdom : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ g i x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x))) :
    Integrable f₀ μ := by
  have hf₀_meas : AEStronglyMeasurable f₀ μ := aestronglyMeasurable_of_tendsto_ae l hf_meas hf_lim
  rcases l.exists_seq_tendsto with ⟨v, hv⟩
  have hv_dom : ∀ᵐ x ∂μ, ∀ n, ‖f (v n) x‖ ≤ g (v n) x := ae_all_iff.2 fun n ↦ hdom (v n)
  refine hg0_int.mono' hf₀_meas ?_
  filter_upwards [hv_dom, hf_lim, hg_lim] with x hx hf hg
  exact le_of_tendsto_of_tendsto (hf.norm.comp hv) (hg.comp hv) (Eventually.of_forall hx)

/-- **Norm-dominated `L¹` convergence with moving envelopes.** If `μ`-a.e. strongly measurable
vector-valued functions `f_i : α → E` satisfy `‖f_i x‖ ≤ g_i x` almost everywhere for integrable
`g_i, g₀` with `f_i → f₀`, `g_i → g₀` almost everywhere and `∫ g_i ∂μ → ∫ g₀ ∂μ` along a countably
generated filter `l`, then `∫ ‖f_i x - f₀ x‖ ∂μ → 0` along `l`. -/
theorem tendsto_integral_norm_sub_of_norm_le_of_tendsto_integral [NormedAddCommGroup E]
    [l.IsCountablyGenerated]
    {f : ι → α → E} {f₀ : α → E} {g : ι → α → ℝ} {g₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg_int : ∀ i, Integrable (g i) μ) (hg0_int : Integrable g₀ μ)
    (hdom : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ g i x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun i ↦ ∫ x, g i x ∂μ) l (𝓝 (∫ x, g₀ x ∂μ))) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - f₀ x‖ ∂μ) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have : l.NeBot := hl
  have hf₀_int : Integrable f₀ μ :=
    integrable_of_norm_le_of_tendsto_ae hf_meas hg0_int hdom hf_lim hg_lim
  rcases l.exists_seq_tendsto with ⟨v, hv⟩
  have hdom₀ : ∀ᵐ x ∂μ, ‖f₀ x‖ ≤ g₀ x := by
    filter_upwards [ae_all_iff.2 fun n ↦ hdom (v n), hf_lim, hg_lim] with x hx hf hg
    exact le_of_tendsto_of_tendsto (hf.norm.comp hv) (hg.comp hv) (Eventually.of_forall hx)
  have hpratt := tendsto_integral_filter_of_le_of_tendsto_integral (l := l)
    (a := 0) (f := fun i x ↦ ‖f i x - f₀ x‖) (b := fun i x ↦ g i x + g₀ x)
    (a₀ := 0) (f₀ := 0) (b₀ := fun x ↦ g₀ x + g₀ x)
    (fun i ↦ ((hf_meas i).sub hf₀_int.aestronglyMeasurable).norm)
    (fun _ ↦ integrable_zero _ _ _)
    (fun i ↦ (hg_int i).add hg0_int)
    (integrable_zero _ _ _)
    (hg0_int.add hg0_int)
    (fun _ ↦ Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun i ↦ by
      filter_upwards [hdom i, hdom₀] with x h1 h2
      exact (norm_sub_le _ _).trans (add_le_add h1 h2))
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    (by
      filter_upwards [hf_lim] with x hfx
      simpa using (hfx.sub_const (f₀ x)).norm)
    (by
      filter_upwards [hg_lim] with x hgx
      exact hgx.add tendsto_const_nhds)
    (by simp)
    (by
      have hcongr (i : ι) : ∫ x, (g i x + g₀ x) ∂μ = (∫ x, g i x ∂μ) + ∫ x, g₀ x ∂μ :=
        integral_add (hg_int i) hg0_int
      simp_rw [hcongr, integral_add hg0_int hg0_int]
      exact hg_int_lim.add tendsto_const_nhds)
  simpa using hpratt

/-- **Norm-dominated Bochner integral convergence with moving envelopes (filter form).** In any real
normed space `E`, if `‖f_i x‖ ≤ g_i x` almost everywhere for `μ`-a.e. strongly measurable `f_i` and
integrable `g_i, g₀` with `f_i → f₀`, `g_i → g₀` almost everywhere and `∫ g_i ∂μ → ∫ g₀ ∂μ` along a
countably generated filter `l`, then `∫ f_i ∂μ → ∫ f₀ ∂μ` along `l`. -/
theorem tendsto_integral_filter_of_norm_le_of_tendsto_integral
    [NormedAddCommGroup E] [NormedSpace ℝ E] [l.IsCountablyGenerated]
    {f : ι → α → E} {f₀ : α → E} {g : ι → α → ℝ} {g₀ : α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg_int : ∀ i, Integrable (g i) μ) (hg0_int : Integrable g₀ μ)
    (hdom : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ g i x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun i ↦ ∫ x, g i x ∂μ) l (𝓝 (∫ x, g₀ x ∂μ))) :
    Tendsto (fun i ↦ ∫ x, f i x ∂μ) l (𝓝 (∫ x, f₀ x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have : l.NeBot := hl
  have hf_int (i : ι) : Integrable (f i) μ := (hg_int i).mono' (hf_meas i) (hdom i)
  have hf₀_int : Integrable f₀ μ :=
    integrable_of_norm_le_of_tendsto_ae hf_meas hg0_int hdom hf_lim hg_lim
  have hL1 := tendsto_integral_norm_sub_of_norm_le_of_tendsto_integral
    hf_meas hg_int hg0_int hdom hf_lim hg_lim hg_int_lim
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hL1
  rw [← integral_sub (hf_int i) hf₀_int]
  exact norm_integral_le_integral_norm _

/-- **Norm-dominated Bochner integral convergence with moving envelopes (sequential form).** -/
theorem tendsto_integral_of_norm_le_of_tendsto_integral
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → α → E} {f₀ : α → E} {g : ℕ → α → ℝ} {g₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg_int : ∀ n, Integrable (g n) μ) (hg0_int : Integrable g₀ μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g n x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) :=
  tendsto_integral_filter_of_norm_le_of_tendsto_integral
    hf_meas hg_int hg0_int hdom hf_lim hg_lim hg_int_lim

/-- **Norm-dominated sequential convergence with deduced integrability.** Under moving integrable
upper bounds `‖f_n x‖ ≤ g_n x` almost everywhere with `g_n → g₀` almost everywhere and
`∫ g_n ∂μ → ∫ g₀ ∂μ`, the almost-everywhere limit `f₀` is automatically integrable, `f_n → f₀` in
`L¹(μ; E)`, and `∫ f_n ∂μ → ∫ f₀ ∂μ`. -/
theorem integrable_and_tendsto_integral_of_norm_le_of_tendsto_integral
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → α → E} {f₀ : α → E} {g : ℕ → α → ℝ} {g₀ : α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg_int : ∀ n, Integrable (g n) μ) (hg0_int : Integrable g₀ μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g n x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Integrable f₀ μ ∧
      Tendsto (fun n ↦ ∫ x, ‖f n x - f₀ x‖ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) :=
  ⟨integrable_of_norm_le_of_tendsto_ae hf_meas hg0_int hdom hf_lim hg_lim,
    tendsto_integral_norm_sub_of_norm_le_of_tendsto_integral
      hf_meas hg_int hg0_int hdom hf_lim hg_lim hg_int_lim,
    tendsto_integral_of_norm_le_of_tendsto_integral
      hf_meas hg_int hg0_int hdom hf_lim hg_lim hg_int_lim⟩

end NormDominated

section MovingDomainDensity

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}

/-- If `μ`-a.e. nonnegative integrable densities `p_i` satisfy `p_i → p₀` almost everywhere and
`∫ p_i ∂μ → ∫ p₀ ∂μ` along a countably generated filter `l`, and measurable sets `A_i, A₀` satisfy
`(A_i).indicator 1 → A₀.indicator 1` almost everywhere along `l`, then `(A_i).indicator p_i`
converges to `A₀.indicator p₀` in `L¹(μ)`. -/
theorem tendsto_integral_abs_indicator_sub_of_nonneg_of_tendsto_integral [l.IsCountablyGenerated]
    {p : ι → α → ℝ} {p₀ : α → ℝ} {A : ι → Set α} {A₀ : Set α}
    (hp_int : ∀ i, Integrable (p i) μ) (hp0_int : Integrable p₀ μ)
    (hp_nonneg : ∀ i, 0 ≤ᵐ[μ] p i)
    (hp_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ p i x) l (𝓝 (p₀ x)))
    (hp_int_lim : Tendsto (fun i ↦ ∫ x, p i x ∂μ) l (𝓝 (∫ x, p₀ x ∂μ)))
    (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ (A i).indicator (1 : α → ℝ) x) l
      (𝓝 (A₀.indicator (1 : α → ℝ) x))) :
    Tendsto (fun i ↦ ∫ x, |(A i).indicator (p i) x - A₀.indicator p₀ x| ∂μ) l (𝓝 0) := by
  have hnorm := tendsto_integral_norm_sub_of_norm_le_of_tendsto_integral (l := l)
    (f := fun i x ↦ (A i).indicator (p i) x) (f₀ := fun x ↦ A₀.indicator p₀ x)
    (g := p) (g₀ := p₀)
    (fun i ↦ (hp_int i).aestronglyMeasurable.indicator (hA_meas i))
    hp_int hp0_int
    (fun i ↦ (hp_nonneg i).mono fun x hx ↦ by
      simp only [Pi.zero_apply] at hx
      by_cases hmem : x ∈ A i
      · simp [hmem, Real.norm_of_nonneg hx]
      · simpa [hmem] using hx)
    (by
      filter_upwards [hA_lim, hp_lim] with x hAx hpx
      have hmul := hAx.mul hpx
      have heq (s : Set α) (q : α → ℝ) : s.indicator (1 : α → ℝ) x * q x = s.indicator q x := by
        by_cases hs : x ∈ s <;> simp [hs]
      simpa only [heq] using hmul)
    hp_lim hp_int_lim
  simpa only [Real.norm_eq_abs] using hnorm

/-- **Moving-domain set-integral convergence for nonnegative densities (filter form).** If `μ`-a.e.
nonnegative integrable densities `p_i` satisfy `p_i → p₀` almost everywhere and `∫ p_i ∂μ → ∫ p₀ ∂μ`
along a countably generated filter `l`, and measurable sets `A_i, A₀` satisfy
`(A_i).indicator 1 → A₀.indicator 1` almost everywhere along `l`, then
`∫ x in A_i, p_i x ∂μ → ∫ x in A₀, p₀ x ∂μ`. -/
theorem tendsto_setIntegral_filter_of_nonneg_of_tendsto_integral [l.IsCountablyGenerated]
    {p : ι → α → ℝ} {p₀ : α → ℝ} {A : ι → Set α} {A₀ : Set α}
    (hp_int : ∀ i, Integrable (p i) μ) (hp0_int : Integrable p₀ μ)
    (hp_nonneg : ∀ i, 0 ≤ᵐ[μ] p i)
    (hp_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ p i x) l (𝓝 (p₀ x)))
    (hp_int_lim : Tendsto (fun i ↦ ∫ x, p i x ∂μ) l (𝓝 (∫ x, p₀ x ∂μ)))
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA0_meas : MeasurableSet A₀)
    (hA_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ (A i).indicator (1 : α → ℝ) x) l
      (𝓝 (A₀.indicator (1 : α → ℝ) x))) :
    Tendsto (fun i ↦ ∫ x in A i, p i x ∂μ) l (𝓝 (∫ x in A₀, p₀ x ∂μ)) := by
  have hind (i : ι) : ∫ x in A i, p i x ∂μ = ∫ x, (A i).indicator (p i) x ∂μ :=
    (integral_indicator (hA_meas i)).symm
  simp_rw [hind, ← integral_indicator hA0_meas]
  have hL1 := tendsto_integral_abs_indicator_sub_of_nonneg_of_tendsto_integral
    hp_int hp0_int hp_nonneg hp_lim hp_int_lim hA_meas hA_lim
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hL1
  have h1 : Integrable (fun x ↦ (A i).indicator (p i) x) μ :=
    (hp_int i).integrableOn.integrable_indicator (hA_meas i)
  have h0 : Integrable (fun x ↦ A₀.indicator p₀ x) μ :=
    hp0_int.integrableOn.integrable_indicator hA0_meas
  rw [← integral_sub h1 h0]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm fun x ↦ (A i).indicator (p i) x - A₀.indicator p₀ x

/-- **Moving-domain set-integral convergence for nonnegative densities (sequential form).** -/
theorem tendsto_setIntegral_of_nonneg_of_tendsto_integral
    {p : ℕ → α → ℝ} {p₀ : α → ℝ} {A : ℕ → Set α} {A₀ : Set α}
    (hp_int : ∀ n, Integrable (p n) μ) (hp0_int : Integrable p₀ μ)
    (hp_nonneg : ∀ n, 0 ≤ᵐ[μ] p n)
    (hp_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ p n x) atTop (𝓝 (p₀ x)))
    (hp_int_lim : Tendsto (fun n ↦ ∫ x, p n x ∂μ) atTop (𝓝 (∫ x, p₀ x ∂μ)))
    (hA_meas : ∀ n, MeasurableSet (A n)) (hA0_meas : MeasurableSet A₀)
    (hA_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (A n).indicator (1 : α → ℝ) x) atTop
      (𝓝 (A₀.indicator (1 : α → ℝ) x))) :
    Tendsto (fun n ↦ ∫ x in A n, p n x ∂μ) atTop (𝓝 (∫ x in A₀, p₀ x ∂μ)) :=
  tendsto_setIntegral_filter_of_nonneg_of_tendsto_integral
    hp_int hp0_int hp_nonneg hp_lim hp_int_lim hA_meas hA0_meas hA_lim

/-- For an antitone sequence of measurable sets `A_n` and `μ`-a.e. nonnegative integrable densities
`p_n → p₀` almost everywhere with `∫ p_n ∂μ → ∫ p₀ ∂μ`, the set integrals converge to the set
integral over `⋂ n, A_n`: `∫ x in A_n, p_n x ∂μ → ∫ x in ⋂ n, A_n, p₀ x ∂μ`. -/
theorem tendsto_setIntegral_iInter_of_antitone_of_tendsto_integral
    {p : ℕ → α → ℝ} {p₀ : α → ℝ} {A : ℕ → Set α}
    (hp_int : ∀ n, Integrable (p n) μ) (hp0_int : Integrable p₀ μ)
    (hp_nonneg : ∀ n, 0 ≤ᵐ[μ] p n)
    (hp_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ p n x) atTop (𝓝 (p₀ x)))
    (hp_int_lim : Tendsto (fun n ↦ ∫ x, p n x ∂μ) atTop (𝓝 (∫ x, p₀ x ∂μ)))
    (hA_meas : ∀ n, MeasurableSet (A n)) (hA_anti : Antitone A) :
    Tendsto (fun n ↦ ∫ x in A n, p n x ∂μ) atTop (𝓝 (∫ x in ⋂ n, A n, p₀ x ∂μ)) :=
  tendsto_setIntegral_of_nonneg_of_tendsto_integral
    hp_int hp0_int hp_nonneg hp_lim hp_int_lim hA_meas (MeasurableSet.iInter hA_meas)
    (Eventually.of_forall fun x ↦ le_trans (hA_anti.tendsto_indicator _ _ x) (pure_le_nhds _))

/-- **Shrinking superlevel-tail limit for nonnegative densities.** For any measurable extended
nonnegative function `D : α → ℝ≥0∞` and `μ`-a.e. nonnegative integrable densities `p_n → p₀` almost
everywhere with `∫ p_n ∂μ → ∫ p₀ ∂μ`, the tail integrals over `{ω | (n : ℝ≥0∞) ≤ D ω}` converge to
the integral of `p₀` over `{ω | D ω = ⊤}`. -/
theorem tendsto_setIntegral_natCast_le_of_nonneg_of_tendsto_integral
    {p : ℕ → α → ℝ} {p₀ : α → ℝ} {D : α → ℝ≥0∞}
    (hp_int : ∀ n, Integrable (p n) μ) (hp0_int : Integrable p₀ μ)
    (hp_nonneg : ∀ n, 0 ≤ᵐ[μ] p n)
    (hp_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ p n ω) atTop (𝓝 (p₀ ω)))
    (hp_int_lim : Tendsto (fun n ↦ ∫ ω, p n ω ∂μ) atTop (𝓝 (∫ ω, p₀ ω ∂μ)))
    (hD : Measurable D) :
    Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : ℝ≥0∞) ≤ D ω}, p n ω ∂μ) atTop
      (𝓝 (∫ ω in {ω | D ω = ⊤}, p₀ ω ∂μ)) := by
  have hanti : Antitone (fun n : ℕ ↦ {ω | (n : ℝ≥0∞) ≤ D ω}) := by
    intro m n hmn ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    exact (Nat.cast_le.mpr hmn).trans hω
  have hiInter : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ D ω}) = {ω | D ω = ⊤} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h n ↦ h ▸ le_top⟩
    by_contra hne
    rcases ENNReal.exists_nat_gt hne with ⟨n, hn⟩
    exact (h n).not_gt hn
  rw [← hiInter]
  exact tendsto_setIntegral_iInter_of_antitone_of_tendsto_integral
    hp_int hp0_int hp_nonneg hp_lim hp_int_lim
    (fun n ↦ measurableSet_le measurable_const hD) hanti

/-- When `D : α → ℝ≥0∞` is measurable and finite `μ`-almost everywhere (`D ω ≠ ⊤`), the tail set
integrals `∫ ω in {ω | (n : ℝ≥0∞) ≤ D ω}, p_n ω ∂μ` of `μ`-a.e. nonnegative integrable densities
`p_n → p₀` with `∫ p_n ∂μ → ∫ p₀ ∂μ` converge to `0`. -/
theorem tendsto_setIntegral_natCast_le_zero_of_ae_ne_top
    {p : ℕ → α → ℝ} {p₀ : α → ℝ} {D : α → ℝ≥0∞}
    (hp_int : ∀ n, Integrable (p n) μ) (hp0_int : Integrable p₀ μ)
    (hp_nonneg : ∀ n, 0 ≤ᵐ[μ] p n)
    (hp_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ p n ω) atTop (𝓝 (p₀ ω)))
    (hp_int_lim : Tendsto (fun n ↦ ∫ ω, p n ω ∂μ) atTop (𝓝 (∫ ω, p₀ ω ∂μ)))
    (hD : Measurable D) (hD_fin : ∀ᵐ ω ∂μ, D ω ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : ℝ≥0∞) ≤ D ω}, p n ω ∂μ) atTop (𝓝 0) := by
  have hnull : μ {ω | D ω = ⊤} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact hD_fin
  simpa [setIntegral_measure_zero _ hnull] using
    tendsto_setIntegral_natCast_le_of_nonneg_of_tendsto_integral
      hp_int hp0_int hp_nonneg hp_lim hp_int_lim hD

end MovingDomainDensity

section SharpnessAndWitnesses

private lemma tendsto_indicator_Icc_nat_zero (c : ℝ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (Icc ((n : ℝ) + c) ((n : ℝ) + c + 1)).indicator (1 : ℝ → ℝ) x)
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rcases exists_nat_gt (x - c) with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnot : x ∉ Icc ((n : ℝ) + c) ((n : ℝ) + c + 1) := by
    intro hx
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [hx.1]
  simp [hnot]

private lemma integrable_indicator_Icc_nat (a b : ℝ) :
    Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma integral_indicator_Icc_unit (a : ℝ) :
    ∫ x, (Icc a (a + 1)).indicator (1 : ℝ → ℝ) x = 1 := by
  rw [integral_indicator measurableSet_Icc]
  simp only [Pi.one_apply]
  rw [setIntegral_one_eq_measureReal, Measure.real, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_one, ENNReal.toReal_one]

/-- **Envelope-free witness for Pratt's theorem on `(ℝ, volume)`.** The moving envelopes
`b_n(x) = exp (-x) * 1_{(0, ∞)}(x) + (n + 1)⁻¹ * 1_{[n, n + 1]}(x)` are nonnegative, measurable, and
Lebesgue integrable with `∫ b_n = 1 + (n + 1)⁻¹ → 1 = ∫ b` and `b_n(x) → b(x)` for every `x : ℝ`,
yet admit no Lebesgue-integrable almost-everywhere (hence no pointwise) dominating function
`G : ℝ → ℝ`. -/
theorem pratt_witness_no_integrable_dominator :
    let b_n : ℕ → ℝ → ℝ := fun n x ↦
      Real.exp (-x) * (Ioi (0 : ℝ)).indicator 1 x +
        ((n : ℝ) + 1)⁻¹ * (Icc (n : ℝ) ((n : ℝ) + 1)).indicator 1 x
    let b : ℝ → ℝ := fun x ↦ Real.exp (-x) * (Ioi (0 : ℝ)).indicator 1 x
    (∀ n, Measurable (b_n n)) ∧ Measurable b ∧
      (∀ n x, 0 ≤ b_n n x) ∧
      (∀ n, Integrable (b_n n) volume) ∧ Integrable b volume ∧
      (∀ n, ∫ x, b_n n x = 1 + ((n : ℝ) + 1)⁻¹) ∧
      (∫ x, b x = 1) ∧
      (∀ x, Tendsto (fun n ↦ b_n n x) atTop (𝓝 (b x))) ∧
      Tendsto (fun n ↦ ∫ x, b_n n x) atTop (𝓝 (∫ x, b x)) ∧
      (¬ ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ n, b_n n ≤ᵐ[volume] G) ∧
      (¬ ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ n x, b_n n x ≤ G x) := by
  intro b_n b
  have hb_eq : b = (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) := by
    ext x; by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [b, hx]
  have hb_meas : Measurable b :=
    (Real.measurable_exp.comp measurable_neg).mul (measurable_const.indicator measurableSet_Ioi)
  have hbn_meas (n : ℕ) : Measurable (b_n n) :=
    hb_meas.add (measurable_const.mul (measurable_const.indicator measurableSet_Icc))
  have hb_nonneg (x : ℝ) : 0 ≤ b x :=
    mul_nonneg (Real.exp_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hbn_nonneg (n : ℕ) (x : ℝ) : 0 ≤ b_n n x :=
    add_nonneg (hb_nonneg x)
      (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) x))
  have hb_int : Integrable b volume := by
    rw [hb_eq]
    exact (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
  have htail_int (n : ℕ) :
      Integrable (fun x ↦ ((n : ℝ) + 1)⁻¹ * (Icc (n : ℝ) ((n : ℝ) + 1)).indicator 1 x) volume :=
    (integrable_indicator_Icc_nat (n : ℝ) ((n : ℝ) + 1)).const_mul _
  have hbn_int (n : ℕ) : Integrable (b_n n) volume := hb_int.add (htail_int n)
  have hb_int_val : ∫ x, b x = 1 := by
    rw [hb_eq, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]
  have hbn_int_val (n : ℕ) : ∫ x, b_n n x = 1 + ((n : ℝ) + 1)⁻¹ := by
    change ∫ x, (b x + ((n : ℝ) + 1)⁻¹ * (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x) =
      1 + ((n : ℝ) + 1)⁻¹
    rw [integral_add hb_int (htail_int n), hb_int_val, integral_const_mul,
      integral_indicator_Icc_unit, mul_one]
  have hptwise (x : ℝ) : Tendsto (fun n ↦ b_n n x) atTop (𝓝 (b x)) := by
    have h0 := tendsto_indicator_Icc_nat_zero 0 x
    simpa [b_n, b] using
      tendsto_const_nhds.add (tendsto_natCast_add_one_inv.mul (by simpa using h0))
  have hint_tend : Tendsto (fun n ↦ ∫ x, b_n n x) atTop (𝓝 (∫ x, b x)) := by
    simp_rw [hbn_int_val, hb_int_val]
    simpa using tendsto_const_nhds.add tendsto_natCast_add_one_inv
  have hno_ae : ¬ ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ n, b_n n ≤ᵐ[volume] G := by
    rintro ⟨G, hG_int, hG_dom⟩
    have hstep (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ ∫ x in Ico (n : ℝ) ((n : ℝ) + 1), ‖G x‖ := by
      have hle_ae : ∀ᵐ x ∂volume.restrict (Ico (n : ℝ) ((n : ℝ) + 1)),
          ((n : ℝ) + 1)⁻¹ ≤ ‖G x‖ := by
        filter_upwards [ae_restrict_of_ae (hG_dom n), ae_restrict_mem measurableSet_Ico]
          with x hx hmem
        have hmem_Icc : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) := Ico_subset_Icc_self hmem
        have h1 : ((n : ℝ) + 1)⁻¹ ≤ b_n n x := by
          dsimp only [b_n]
          rw [indicator_of_mem hmem_Icc, Pi.one_apply, mul_one]
          linarith [hb_nonneg x]
        exact (h1.trans hx).trans (le_abs_self (G x) |>.trans_eq (Real.norm_eq_abs _).symm)
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((n : ℝ) + 1)⁻¹)
          (Ico (n : ℝ) ((n : ℝ) + 1)) volume :=
        integrableOn_const (hs := measure_Ico_lt_top.ne)
      calc ((n : ℝ) + 1)⁻¹
          = ∫ _ in Ico (n : ℝ) ((n : ℝ) + 1), ((n : ℝ) + 1)⁻¹ := by
            rw [setIntegral_const, Measure.real, Real.volume_Ico, add_sub_cancel_left,
              ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        _ ≤ ∫ x in Ico (n : ℝ) ((n : ℝ) + 1), ‖G x‖ :=
            integral_mono_ae hconst_int hG_int.norm.integrableOn hle_ae
    have hsum_le (N : ℕ) :
        ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤ ∫ x, ‖G x‖ := by
      have hsum_int :
          ∑ n ∈ Finset.range N, ∫ x in Ico (n : ℝ) ((n : ℝ) + 1), ‖G x‖ =
            ∫ x in ⋃ n ∈ Finset.range N, Ico (n : ℝ) ((n : ℝ) + 1), ‖G x‖ := by
        refine (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ico) ?_
          (fun _ _ ↦ hG_int.norm.integrableOn)).symm
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_iff]
        intro x ⟨hxi, hxj⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hxi.2, hxj.1]
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hxj.2, hxi.1]
      calc ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹
          ≤ ∑ n ∈ Finset.range N, ∫ x in Ico (n : ℝ) ((n : ℝ) + 1), ‖G x‖ :=
            Finset.sum_le_sum fun n _ ↦ hstep n
        _ = ∫ x in ⋃ n ∈ Finset.range N, Ico (n : ℝ) ((n : ℝ) + 1), ‖G x‖ := hsum_int
        _ ≤ ∫ x, ‖G x‖ :=
            setIntegral_le_integral hG_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      simpa only [one_div] using
        summable_of_sum_range_le (fun n ↦ by positivity) hsum_le
    have hsumm_nat : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      refine (summable_nat_add_iff 1).1 ?_
      simpa [Nat.cast_add, Nat.cast_one] using hsumm
    exact Real.not_summable_one_div_natCast hsumm_nat
  have hno_pt : ¬ ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ n x, b_n n x ≤ G x := by
    rintro ⟨G, hG_int, hG_dom⟩
    exact hno_ae ⟨G, hG_int, fun n ↦ Eventually.of_forall (hG_dom n)⟩
  exact ⟨hbn_meas, hb_meas, hbn_nonneg, hbn_int, hb_int, hbn_int_val, hb_int_val, hptwise,
    hint_tend, hno_ae, hno_pt⟩

/-- **Sharpness counterexample 1 (necessity of `∫ b_n → ∫ b`).** On `(ℝ, volume)`, the escaping
unit indicators `f_n = b_n = 1_{[n, n + 1]}` with `a_n = a = f = b = 0` satisfy `a_n ≤ f_n ≤ b_n`
everywhere, converge pointwise everywhere to `0`, and satisfy `∫ a_n = 0 → ∫ a`, yet
`∫ f_n = 1` for all `n`, so `∫ f_n ↛ ∫ f = 0`. -/
theorem exists_counterexample_pratt_without_upper_integral_tendsto :
    let a_n : ℕ → ℝ → ℝ := 0
    let f_n : ℕ → ℝ → ℝ := fun n ↦ (Icc (n : ℝ) ((n : ℝ) + 1)).indicator 1
    let b_n : ℕ → ℝ → ℝ := f_n
    let a : ℝ → ℝ := 0
    let f : ℝ → ℝ := 0
    let b : ℝ → ℝ := 0
    (∀ n, Measurable (a_n n) ∧ Measurable (f_n n) ∧ Measurable (b_n n)) ∧
      (∀ n, Integrable (a_n n) volume ∧ Integrable (f_n n) volume ∧ Integrable (b_n n) volume) ∧
      Integrable a volume ∧ Integrable f volume ∧ Integrable b volume ∧
      (∀ n x, a_n n x ≤ f_n n x ∧ f_n n x ≤ b_n n x) ∧
      (∀ x, Tendsto (fun n ↦ a_n n x) atTop (𝓝 (a x)) ∧
        Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)) ∧
        Tendsto (fun n ↦ b_n n x) atTop (𝓝 (b x))) ∧
      Tendsto (fun n ↦ ∫ x, a_n n x) atTop (𝓝 (∫ x, a x)) ∧
      (∀ n, ∫ x, f_n n x = 1) ∧
      ¬ Tendsto (fun n ↦ ∫ x, f_n n x) atTop (𝓝 (∫ x, f x)) := by
  intro a_n f_n b_n a f b
  have hfn_meas (n : ℕ) : Measurable (f_n n) := measurable_const.indicator measurableSet_Icc
  have hfn_int (n : ℕ) : Integrable (f_n n) volume :=
    integrable_indicator_Icc_nat (n : ℝ) ((n : ℝ) + 1)
  have hfn_lim (x : ℝ) : Tendsto (fun n ↦ f_n n x) atTop (𝓝 0) := by
    simpa [f_n] using tendsto_indicator_Icc_nat_zero 0 x
  have hfn_val (n : ℕ) : ∫ x, f_n n x = 1 := integral_indicator_Icc_unit (n : ℝ)
  refine ⟨fun n ↦ ⟨measurable_const, hfn_meas n, hfn_meas n⟩,
    fun n ↦ ⟨integrable_zero _ _ _, hfn_int n, hfn_int n⟩,
    integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _,
    fun n x ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) x, le_rfl⟩,
    fun x ↦ ⟨tendsto_const_nhds, hfn_lim x, hfn_lim x⟩,
    by simp [a_n, a],
    hfn_val,
    fun hconv ↦ ?_⟩
  simp only [hfn_val, f, Pi.zero_apply, integral_zero] at hconv
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hconv)

/-- **Sharpness counterexample 2 (signed Pratt convergence without `L¹` norm convergence).** On
`(ℝ, volume)`, the escaping dipoles `a_n = f_n = b_n = 1_{[n, n + 1]} - 1_{[n + 1, n + 2]}` with
`a = f = b = 0` satisfy all hypotheses of Pratt's sandwich theorem and `∫ f_n = 0 → ∫ f = 0`, yet
`∫ |f_n - f| = 2` for every `n : ℕ`, so `∫ |f_n - f| ↛ 0`. -/
theorem exists_counterexample_pratt_signed_norm_not_tendsto_zero :
    let f_n : ℕ → ℝ → ℝ := fun n x ↦
      (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x -
        (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x
    let a_n : ℕ → ℝ → ℝ := f_n
    let b_n : ℕ → ℝ → ℝ := f_n
    let a : ℝ → ℝ := 0
    let f : ℝ → ℝ := 0
    let b : ℝ → ℝ := 0
    (∀ n, Measurable (f_n n)) ∧
      (∀ n, Integrable (a_n n) volume ∧ Integrable (f_n n) volume ∧ Integrable (b_n n) volume) ∧
      Integrable a volume ∧ Integrable f volume ∧ Integrable b volume ∧
      (∀ n x, a_n n x ≤ f_n n x ∧ f_n n x ≤ b_n n x) ∧
      (∀ x, Tendsto (fun n ↦ a_n n x) atTop (𝓝 (a x)) ∧
        Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)) ∧
        Tendsto (fun n ↦ b_n n x) atTop (𝓝 (b x))) ∧
      Tendsto (fun n ↦ ∫ x, a_n n x) atTop (𝓝 (∫ x, a x)) ∧
      Tendsto (fun n ↦ ∫ x, b_n n x) atTop (𝓝 (∫ x, b x)) ∧
      (∀ n, ∫ x, f_n n x = 0) ∧
      Tendsto (fun n ↦ ∫ x, f_n n x) atTop (𝓝 (∫ x, f x)) ∧
      (∀ n, ∫ x, |f_n n x - f x| = 2) ∧
      ¬ Tendsto (fun n ↦ ∫ x, |f_n n x - f x|) atTop (𝓝 0) := by
  intro f_n a_n b_n a f b
  have h1_int (n : ℕ) :
      Integrable ((Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ)) volume :=
    integrable_indicator_Icc_nat (n : ℝ) ((n : ℝ) + 1)
  have h2_int (n : ℕ) :
      Integrable ((Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ)) volume :=
    integrable_indicator_Icc_nat ((n : ℝ) + 1) ((n : ℝ) + 2)
  have hfn_meas (n : ℕ) : Measurable (f_n n) :=
    (measurable_const.indicator measurableSet_Icc).sub
      (measurable_const.indicator measurableSet_Icc)
  have hfn_int (n : ℕ) : Integrable (f_n n) volume := (h1_int n).sub (h2_int n)
  have hfn_lim (x : ℝ) : Tendsto (fun n ↦ f_n n x) atTop (𝓝 0) := by
    have hleft : Tendsto (fun n : ℕ ↦ (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x)
        atTop (𝓝 0) := by simpa using tendsto_indicator_Icc_nat_zero 0 x
    have hright : Tendsto (fun n : ℕ ↦ (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x)
        atTop (𝓝 0) := by
      have := tendsto_indicator_Icc_nat_zero 1 x
      simpa [add_assoc, one_add_one_eq_two] using this
    simpa [f_n] using hleft.sub hright
  have hfn_int_zero (n : ℕ) : ∫ x, f_n n x = 0 := by
    change ∫ x, ((Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x -
      (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x) = 0
    rw [integral_sub (h1_int n) (h2_int n), integral_indicator_Icc_unit,
      show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, integral_indicator_Icc_unit, sub_self]
  have hfn_abs_two (n : ℕ) : ∫ x, |f_n n x - f x| = 2 := by
    have hae : (fun x ↦ |f_n n x - f x|) =ᵐ[volume]
        fun x ↦ (Ioo (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x +
          (Ioo ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x := by
      have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ (n : ℝ) := by simp [ae_iff]
      have hne2 : ∀ᵐ x : ℝ ∂volume, x ≠ (n : ℝ) + 1 := by simp [ae_iff]
      have hne3 : ∀ᵐ x : ℝ ∂volume, x ≠ (n : ℝ) + 2 := by simp [ae_iff]
      filter_upwards [hne1, hne2, hne3] with x hx1 hx2 hx3
      simp only [f_n, f, Pi.zero_apply, sub_zero]
      by_cases hL : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)
      · have hL' : x ∈ Ioo (n : ℝ) ((n : ℝ) + 1) :=
          ⟨lt_of_le_of_ne hL.1 hx1.symm, lt_of_le_of_ne hL.2 hx2⟩
        have hR : x ∉ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := fun hr ↦ by linarith [hL'.2, hr.1]
        have hR' : x ∉ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2) := fun hr ↦ hR (Ioo_subset_Icc_self hr)
        simp [hL, hL', hR, hR']
      · have hL' : x ∉ Ioo (n : ℝ) ((n : ℝ) + 1) := fun hl ↦ hL (Ioo_subset_Icc_self hl)
        by_cases hR : x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2)
        · have hR' : x ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2) :=
            ⟨lt_of_le_of_ne hR.1 hx2.symm, lt_of_le_of_ne hR.2 hx3⟩
          simp [hL, hL', hR, hR']
        · have hR' : x ∉ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2) := fun hr ↦ hR (Ioo_subset_Icc_self hr)
          simp [hL, hL', hR, hR']
    have hIoo1 : Integrable ((Ioo (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ)) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    have hIoo2 : Integrable ((Ioo ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ)) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    rw [integral_congr_ae hae, integral_add hIoo1 hIoo2,
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo]
    simp only [Pi.one_apply]
    rw [setIntegral_one_eq_measureReal, setIntegral_one_eq_measureReal,
      Measure.real, Measure.real, Real.volume_Ioo, Real.volume_Ioo,
      add_sub_cancel_left, show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_add_one_eq_two]
  have hint_tend : Tendsto (fun n ↦ ∫ x, f_n n x) atTop (𝓝 (∫ x, f x)) := by
    simp [hfn_int_zero, f]
  refine ⟨hfn_meas, fun n ↦ ⟨hfn_int n, hfn_int n, hfn_int n⟩,
    integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun x ↦ ⟨hfn_lim x, hfn_lim x, hfn_lim x⟩,
    hint_tend, hint_tend, hfn_int_zero, hint_tend, hfn_abs_two, fun hconv ↦ ?_⟩
  simp only [hfn_abs_two] at hconv
  exact two_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) hconv)

end SharpnessAndWitnesses

end MeasureTheory
