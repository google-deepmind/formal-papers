module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized L'Hôpital Ratio Bounds and Logarithmic-Integral Asymptotic Comparison

This module develops three related asymptotic tools for real-valued functions on $[t_0, \infty)$:
1. **Generalized L'Hôpital asymptotic ratio inequalities** (Young, 1910): lower and upper
   asymptotic bounds comparing $\liminf_{t \to \infty} f'(t)/g'(t)$ and
   $\limsup_{t \to \infty} f'(t)/g'(t)$ with the corresponding limits of $f(t)/g(t)$ when
   $g'(t) > 0$ and $g(t) \to +\infty$, together with exponential-averaging corollaries for
   $t \mapsto e^{-\mu t} \int_0^t e^{\mu s} h(s)\,\mathrm{d}s$ ($\mu > 0$).
2. **Logarithmic-integral asymptotic comparison** (Ji & Jiang, 2014): lower and upper bounds on
   $\liminf_{t \to \infty} \frac{1}{t}\int_0^t f(s)\,\mathrm{d}s$ and
   $\limsup_{t \to \infty} \frac{1}{t}\int_0^t f(s)\,\mathrm{d}s$ when $f > 0$ satisfies a
   differential-integral logarithmic inequality
   $\log f(t) \ge a(t) - b \int_0^t f(s)\,\mathrm{d}s$ (or the reverse inequality) with
   $a(t)/t \to L > 0$ and $b > 0$.
3. **Exponential and logistic asymptotic decay and saturation**: convergence $y(t) \to 0$ when
   $\limsup_{t \to \infty} t^{-1}\log y(t) < 0$ or $t^{-1}\log(y(t)/(1 - y(t))) \to -c < 0$, and
   convergence $y(t) \to 1$ when $t^{-1}\log(y(t)/(1 - y(t))) \to c > 0$.

## Main declarations

* `Asymptotics.liminf_div_le_liminf_div_of_deriv`,
  `Asymptotics.limsup_div_le_limsup_div_of_deriv`,
  `Asymptotics.liminf_div_le_liminf_div_of_deriv_real`,
  `Asymptotics.limsup_div_le_limsup_div_of_deriv_real`:
  generalized L'Hôpital asymptotic ratio inequalities in $\overline{\mathbb{R}}$ and $\mathbb{R}$.
* `Asymptotics.liminf_exp_neg_mul_integral_ge`,
  `Asymptotics.limsup_exp_neg_mul_integral_le`,
  `Asymptotics.liminf_exp_neg_mul_integral_ge_real`,
  `Asymptotics.limsup_exp_neg_mul_integral_le_real`:
  asymptotic lower and upper bounds for exponentially discounted integrals
  $e^{-\mu t} \int_0^t e^{\mu s} h(s)\,\mathrm{d}s$ ($\mu > 0$).
* `Asymptotics.liminf_avg_integral_ge_of_log_le`,
  `Asymptotics.limsup_avg_integral_le_of_log_le`,
  `Asymptotics.liminf_avg_integral_ge_of_log_le_real`,
  `Asymptotics.limsup_avg_integral_le_of_log_le_real`:
  logarithmic-integral asymptotic comparison bounds for time averages
  $\frac{1}{t}\int_0^t f(s)\,\mathrm{d}s$.
* `Asymptotics.tendsto_zero_of_limsup_log_div_lt_zero`,
  `Asymptotics.tendsto_zero_of_limsup_log_div_lt_zero_real`,
  `Asymptotics.tendsto_zero_of_limsup_logit_div_lt_zero`,
  `Asymptotics.tendsto_zero_of_tendsto_logit_div_neg`,
  `Asymptotics.tendsto_one_of_liminf_logit_div_pos`,
  `Asymptotics.tendsto_one_of_tendsto_logit_div_pos`:
  exponential decay and logistic convergence to $0$ and $1$.

## Source correspondence

* W. H. Young, *On indeterminate forms*, Proc. London Math. Soc. (2) **8** (1910), 40–76;
  C. Ji and D. Jiang, *Threshold behaviour of a stochastic SIR model*, Appl. Math. Model. **38**
  (2014), 5067–5079.

## References

* Andras Balogh, Tamer Oraby, *Stochastic games of parental vaccination decision making and
  bounded rationality*, arXiv:2411.05369 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Asymptotics

/-! ### Private `EReal`–`ℝ` Limit Inferior / Superior Bridge Helpers -/

private lemma coe_le_liminf_real_of_coe_le_liminf_ereal {u : ℝ → ℝ} {a : ℝ}
    (h_above : atTop.IsBoundedUnder (· ≤ ·) u)
    (h : (a : EReal) ≤ liminf (fun t ↦ (u t : EReal)) atTop) :
    a ≤ liminf u atTop := by
  refine le_of_forall_lt fun b hba ↦ ?_
  obtain ⟨c, hbc, hca⟩ := exists_between hba
  have hc_lt : (c : EReal) < liminf (fun t ↦ (u t : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr hca).trans_le h
  have hev : ∀ᶠ t in atTop, c ≤ u t := by
    filter_upwards [eventually_lt_of_lt_liminf hc_lt] with t ht
    exact (EReal.coe_lt_coe_iff.mp ht).le
  exact hbc.trans_le (le_liminf_of_le h_above.isCoboundedUnder_ge hev)

private lemma limsup_real_le_coe_of_limsup_ereal_le_coe {u : ℝ → ℝ} {a : ℝ}
    (h_below : atTop.IsBoundedUnder (· ≥ ·) u)
    (h : limsup (fun t ↦ (u t : EReal)) atTop ≤ (a : EReal)) :
    limsup u atTop ≤ a := by
  refine le_of_forall_gt fun b hab ↦ ?_
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc_gt : limsup (fun t ↦ (u t : EReal)) atTop < (c : EReal) :=
    h.trans_lt (EReal.coe_lt_coe_iff.mpr hac)
  have hev : ∀ᶠ t in atTop, u t ≤ c := by
    filter_upwards [eventually_lt_of_limsup_lt hc_gt] with t ht
    exact (EReal.coe_lt_coe_iff.mp ht).le
  exact (limsup_le_of_le h_below.isCoboundedUnder_le hev).trans_lt hcb

private lemma coe_liminf_le_liminf_ereal {u : ℝ → ℝ} (hu : atTop.IsBoundedUnder (· ≥ ·) u) :
    ((liminf u atTop : ℝ) : EReal) ≤ liminf (fun t ↦ (u t : EReal)) atTop := by
  refine le_of_forall_lt fun z hz ↦ ?_
  cases z with
  | bot =>
    obtain ⟨m, hm⟩ := hu.eventually_ge
    have hm' : (m : EReal) ≤ liminf (fun t ↦ (u t : EReal)) atTop :=
      le_liminf_of_le (h := hm.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)
    exact (EReal.bot_lt_coe m).trans_le hm'
  | top => exact absurd hz (not_lt_of_ge le_top)
  | coe r =>
    obtain ⟨r', hrr', hr'u⟩ := exists_between (EReal.coe_lt_coe_iff.mp hz)
    have hev : ∀ᶠ t in atTop, (r' : EReal) ≤ (u t : EReal) := by
      filter_upwards [eventually_lt_of_lt_liminf hr'u (hu := hu)] with _ ht
      exact EReal.coe_le_coe_iff.mpr ht.le
    exact (EReal.coe_lt_coe_iff.mpr hrr').trans_le (le_liminf_of_le (h := hev))

private lemma limsup_ereal_le_coe_limsup {u : ℝ → ℝ} (hu : atTop.IsBoundedUnder (· ≤ ·) u) :
    limsup (fun t ↦ (u t : EReal)) atTop ≤ ((limsup u atTop : ℝ) : EReal) := by
  refine le_of_forall_gt fun z hz ↦ ?_
  cases z with
  | bot => exact absurd hz (not_lt_of_ge bot_le)
  | top =>
    obtain ⟨M, hM⟩ := hu.eventually_le
    have hM' : limsup (fun t ↦ (u t : EReal)) atTop ≤ (M : EReal) :=
      limsup_le_of_le (h := hM.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)
    exact hM'.trans_lt (EReal.coe_lt_top M)
  | coe r =>
    obtain ⟨c, huc, hcr⟩ := exists_between (EReal.coe_lt_coe_iff.mp hz)
    have hev : ∀ᶠ t in atTop, (u t : EReal) ≤ (c : EReal) := by
      filter_upwards [eventually_lt_of_limsup_lt huc (hu := hu)] with _ ht
      exact EReal.coe_le_coe_iff.mpr ht.le
    exact (limsup_le_of_le (h := hev)).trans_lt (EReal.coe_lt_coe_iff.mpr hcr)

private lemma liminf_real_le_liminf_real_of_ereal {u v : ℝ → ℝ}
    (hu : atTop.IsBoundedUnder (· ≥ ·) u) (hv : atTop.IsBoundedUnder (· ≤ ·) v)
    (h : liminf (fun t ↦ (u t : EReal)) atTop ≤ liminf (fun t ↦ (v t : EReal)) atTop) :
    liminf u atTop ≤ liminf v atTop :=
  coe_le_liminf_real_of_coe_le_liminf_ereal hv ((coe_liminf_le_liminf_ereal hu).trans h)

private lemma limsup_real_le_limsup_real_of_ereal {u v : ℝ → ℝ}
    (hu : atTop.IsBoundedUnder (· ≥ ·) u) (hv : atTop.IsBoundedUnder (· ≤ ·) v)
    (h : limsup (fun t ↦ (u t : EReal)) atTop ≤ limsup (fun t ↦ (v t : EReal)) atTop) :
    limsup u atTop ≤ limsup v atTop :=
  limsup_real_le_coe_of_limsup_ereal_le_coe hu (h.trans (limsup_ereal_le_coe_limsup hv))

/-! ### 1. Generalized L'Hôpital Asymptotic Ratio Bounds (Young 1910) -/

/-- **Generalized L'Hôpital lower ratio inequality** (Young, 1910): if $f, g \colon \mathbb{R}
\to \mathbb{R}$ are differentiable on $[t_0, \infty)$ with $g'(t) > 0$, $g(t) > 0$ for all
$t \ge t_0$, and $g(t) \to +\infty$ as $t \to \infty$, then
$$\liminf_{t \to \infty} \frac{f'(t)}{g'(t)} \le \liminf_{t \to \infty} \frac{f(t)}{g(t)}$$
in $\overline{\mathbb{R}}$. -/
theorem liminf_div_le_liminf_div_of_deriv {f f' g g' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hg : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_pos : ∀ t ≥ t₀, 0 < g' t) (hg_pos : ∀ t ≥ t₀, 0 < g t)
    (hg_top : Tendsto g atTop atTop) :
    liminf (fun t ↦ ((f' t / g' t : ℝ) : EReal)) atTop ≤
      liminf (fun t ↦ ((f t / g t : ℝ) : EReal)) atTop := by
  refine (le_liminf_iff).mpr fun r hr ↦ ?_
  cases r with
  | bot => exact Eventually.of_forall fun t ↦ EReal.bot_lt_coe (f t / g t)
  | top => exact absurd hr (not_lt_of_ge le_top)
  | coe a =>
    obtain ⟨z, haz, hzL⟩ := exists_between hr
    cases z with
    | bot => exact absurd haz (not_lt_of_gt (EReal.bot_lt_coe a))
    | top => exact absurd hzL (not_lt_of_ge le_top)
    | coe b =>
      have hab : a < b := EReal.coe_lt_coe_iff.mp haz
      have hev_b : ∀ᶠ t in atTop, b < f' t / g' t := by
        filter_upwards [eventually_lt_of_lt_liminf hzL] with t ht
        exact EReal.coe_lt_coe_iff.mp ht
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hev_b
      let s := max t₀ s₀
      have hst₀ : t₀ ≤ s := le_max_left t₀ s₀
      have hss₀ : s₀ ≤ s := le_max_right t₀ s₀
      have h_ev_rem : ∀ᶠ t in atTop, a - b < (f s - b * g s) / g t :=
        (tendsto_const_nhds.div_atTop hg_top).eventually (Ioi_mem_nhds (sub_neg.mpr hab))
      filter_upwards [eventually_gt_atTop s, tendsto_atTop.mp hg_top (g s + 1), h_ev_rem]
        with t hst hgt_gs hrem
      have hgt_pos : 0 < g t := hg_pos t (hst₀.trans hst.le)
      have hfc : ContinuousOn f (Icc s t) := fun x hx ↦
        (hf x (hst₀.trans hx.1)).continuousAt.continuousWithinAt
      have hgc : ContinuousOn g (Icc s t) := fun x hx ↦
        (hg x (hst₀.trans hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hst hfc
        (fun x hx ↦ hf x (hst₀.trans hx.1.le)) g g' hgc (fun x hx ↦ hg x (hst₀.trans hx.1.le))
      have hg'c : 0 < g' c := hg'_pos c (hst₀.trans hc_mem.1.le)
      have hfc_gt : b * g' c < f' c := (lt_div_iff₀ hg'c).mp (hs₀ c (hss₀.trans hc_mem.1.le))
      have h_mul : b * (g t - g s) * g' c < (f t - f s) * g' c := by
        have h1 := mul_lt_mul_of_pos_right hfc_gt (sub_pos.mpr (by linarith : g s < g t))
        linarith [hc_eq]
      have h_slope : b * (g t - g s) < f t - f s := lt_of_mul_lt_mul_right h_mul hg'c.le
      have h_div : b + (f s - b * g s) / g t < f t / g t := by
        have h_eq : b + (f s - b * g s) / g t = (b * g t + (f s - b * g s)) / g t := by
          field_simp [hgt_pos.ne']
        rw [h_eq]
        exact div_lt_div_of_pos_right (by linarith) hgt_pos
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- **Generalized L'Hôpital upper ratio inequality** (Young, 1910): if $f, g \colon \mathbb{R}
\to \mathbb{R}$ are differentiable on $[t_0, \infty)$ with $g'(t) > 0$, $g(t) > 0$ for all
$t \ge t_0$, and $g(t) \to +\infty$ as $t \to \infty$, then
$$\limsup_{t \to \infty} \frac{f(t)}{g(t)} \le \limsup_{t \to \infty} \frac{f'(t)}{g'(t)}$$
in $\overline{\mathbb{R}}$. -/
theorem limsup_div_le_limsup_div_of_deriv {f f' g g' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hg : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_pos : ∀ t ≥ t₀, 0 < g' t) (hg_pos : ∀ t ≥ t₀, 0 < g t)
    (hg_top : Tendsto g atTop atTop) :
    limsup (fun t ↦ ((f t / g t : ℝ) : EReal)) atTop ≤
      limsup (fun t ↦ ((f' t / g' t : ℝ) : EReal)) atTop := by
  have hneg := liminf_div_le_liminf_div_of_deriv (fun t ht ↦ (hf t ht).neg) hg hg'_pos hg_pos hg_top
  have h1 : (fun t ↦ (((-f' t) / g' t : ℝ) : EReal)) =
      -(fun t ↦ ((f' t / g' t : ℝ) : EReal)) := by ext t; simp [neg_div, EReal.coe_neg]
  have h2 : (fun t ↦ (((-f) t / g t : ℝ) : EReal)) =
      -(fun t ↦ ((f t / g t : ℝ) : EReal)) := by ext t; simp [Pi.neg_apply, neg_div, EReal.coe_neg]
  rw [h1, h2, EReal.liminf_neg, EReal.liminf_neg] at hneg
  exact EReal.neg_le_neg_iff.mp hneg

/-- Real-valued generalized L'Hôpital lower ratio inequality under asymptotic boundedness. -/
theorem liminf_div_le_liminf_div_of_deriv_real {f f' g g' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hg : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_pos : ∀ t ≥ t₀, 0 < g' t) (hg_pos : ∀ t ≥ t₀, 0 < g t)
    (hg_top : Tendsto g atTop atTop)
    (h_below : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ f' t / g' t))
    (h_above : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ f t / g t)) :
    liminf (fun t ↦ f' t / g' t) atTop ≤ liminf (fun t ↦ f t / g t) atTop :=
  liminf_real_le_liminf_real_of_ereal h_below h_above
    (liminf_div_le_liminf_div_of_deriv hf hg hg'_pos hg_pos hg_top)

/-- Real-valued generalized L'Hôpital upper ratio inequality under asymptotic boundedness. -/
theorem limsup_div_le_limsup_div_of_deriv_real {f f' g g' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hg : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_pos : ∀ t ≥ t₀, 0 < g' t) (hg_pos : ∀ t ≥ t₀, 0 < g t)
    (hg_top : Tendsto g atTop atTop)
    (h_below : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ f t / g t))
    (h_above : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ f' t / g' t)) :
    limsup (fun t ↦ f t / g t) atTop ≤ limsup (fun t ↦ f' t / g' t) atTop :=
  limsup_real_le_limsup_real_of_ereal h_below h_above
    (limsup_div_le_limsup_div_of_deriv hf hg hg'_pos hg_pos hg_top)

private lemma hasDerivAt_exp_mul_integral {h : ℝ → ℝ} (hh : Continuous h) (μ t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (μ * s) * h s)
      (Real.exp (μ * t) * h t) t := by
  have hcont : Continuous (fun s ↦ Real.exp (μ * s) * h s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hh
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

private lemma hasDerivAt_exp_mul (μ t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (μ * x)) (μ * Real.exp (μ * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp

private lemma tendsto_exp_mul_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t ↦ Real.exp (μ * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)

private lemma liminf_div_const_ereal {h : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) :
    liminf (fun t ↦ ((h t / μ : ℝ) : EReal)) atTop =
      liminf (fun t ↦ ((h t : ℝ) : EReal)) atTop / (μ : EReal) := by
  have hinv_pos : (0 : EReal) ≤ ((μ⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (inv_nonneg.mpr hμ.le)
  have hinv_top : ((μ⁻¹ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top μ⁻¹
  have heq : (fun t ↦ ((h t / μ : ℝ) : EReal)) =
      fun t ↦ ((μ⁻¹ : ℝ) : EReal) * ((h t : ℝ) : EReal) := by
    ext t; rw [div_eq_inv_mul, EReal.coe_mul]
  rw [heq, EReal.liminf_const_mul_of_nonneg_of_ne_top hinv_pos hinv_top, mul_comm, EReal.coe_inv]
  rfl

private lemma limsup_div_const_ereal {h : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) :
    limsup (fun t ↦ ((h t / μ : ℝ) : EReal)) atTop =
      limsup (fun t ↦ ((h t : ℝ) : EReal)) atTop / (μ : EReal) := by
  have hinv_pos : (0 : EReal) ≤ ((μ⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (inv_nonneg.mpr hμ.le)
  have hinv_top : ((μ⁻¹ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top μ⁻¹
  have heq : (fun t ↦ ((h t / μ : ℝ) : EReal)) =
      fun t ↦ ((μ⁻¹ : ℝ) : EReal) * ((h t : ℝ) : EReal) := by
    ext t; rw [div_eq_inv_mul, EReal.coe_mul]
  rw [heq, EReal.limsup_const_mul_of_nonneg_of_ne_top hinv_pos hinv_top, mul_comm, EReal.coe_inv]
  rfl

/-- **Exponentially discounted integral lower limit bound**: for $\mu > 0$ and continuous
$h \colon \mathbb{R} \to \mathbb{R}$,
$$\frac{1}{\mu}\liminf_{t \to \infty} h(t) \le
  \liminf_{t \to \infty} \left(e^{-\mu t} \int_0^t e^{\mu s} h(s)\,\mathrm{d}s\right)$$
in $\overline{\mathbb{R}}$. -/
theorem liminf_exp_neg_mul_integral_ge {h : ℝ → ℝ} (hh : Continuous h) {μ : ℝ} (hμ : 0 < μ) :
    liminf (fun t ↦ ((h t : ℝ) : EReal)) atTop / (μ : EReal) ≤
      liminf (fun t ↦ ((Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s : ℝ) :
        EReal)) atTop := by
  have h_lhop := liminf_div_le_liminf_div_of_deriv (t₀ := 0)
    (fun t _ ↦ hasDerivAt_exp_mul_integral hh μ t) (fun t _ ↦ hasDerivAt_exp_mul μ t)
    (fun t _ ↦ mul_pos hμ (Real.exp_pos (μ * t))) (fun t _ ↦ Real.exp_pos (μ * t))
    (tendsto_exp_mul_atTop hμ)
  have h_lhs : (fun t ↦ (((Real.exp (μ * t) * h t) / (μ * Real.exp (μ * t)) : ℝ) : EReal)) =
      fun t ↦ ((h t / μ : ℝ) : EReal) := by
    ext t; congr 1; field_simp [(Real.exp_pos (μ * t)).ne']
  have h_rhs : (fun t ↦ (((∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s) /
      Real.exp (μ * t) : ℝ) : EReal)) =
      fun t ↦ ((Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s : ℝ) : EReal) := by
    ext t; congr 1; rw [neg_mul, Real.exp_neg, div_eq_inv_mul]
  rwa [h_lhs, h_rhs, liminf_div_const_ereal hμ] at h_lhop

/-- **Exponentially discounted integral upper limit bound**: for $\mu > 0$ and continuous
$h \colon \mathbb{R} \to \mathbb{R}$,
$$\limsup_{t \to \infty} \left(e^{-\mu t} \int_0^t e^{\mu s} h(s)\,\mathrm{d}s\right) \le
  \frac{1}{\mu}\limsup_{t \to \infty} h(t)$$
in $\overline{\mathbb{R}}$. -/
theorem limsup_exp_neg_mul_integral_le {h : ℝ → ℝ} (hh : Continuous h) {μ : ℝ} (hμ : 0 < μ) :
    limsup (fun t ↦ ((Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s : ℝ) :
        EReal)) atTop ≤
      limsup (fun t ↦ ((h t : ℝ) : EReal)) atTop / (μ : EReal) := by
  have h_lhop := limsup_div_le_limsup_div_of_deriv (t₀ := 0)
    (fun t _ ↦ hasDerivAt_exp_mul_integral hh μ t) (fun t _ ↦ hasDerivAt_exp_mul μ t)
    (fun t _ ↦ mul_pos hμ (Real.exp_pos (μ * t))) (fun t _ ↦ Real.exp_pos (μ * t))
    (tendsto_exp_mul_atTop hμ)
  have h_lhs : (fun t ↦ (((∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s) /
      Real.exp (μ * t) : ℝ) : EReal)) =
      fun t ↦ ((Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s : ℝ) : EReal) := by
    ext t; congr 1; rw [neg_mul, Real.exp_neg, div_eq_inv_mul]
  have h_rhs : (fun t ↦ (((Real.exp (μ * t) * h t) / (μ * Real.exp (μ * t)) : ℝ) : EReal)) =
      fun t ↦ ((h t / μ : ℝ) : EReal) := by
    ext t; congr 1; field_simp [(Real.exp_pos (μ * t)).ne']
  rwa [h_lhs, h_rhs, limsup_div_const_ereal hμ] at h_lhop

/-- Real-valued exponentially discounted integral lower limit bound under boundedness. -/
theorem liminf_exp_neg_mul_integral_ge_real {h : ℝ → ℝ} (hh : Continuous h) {μ : ℝ} (hμ : 0 < μ)
    (h_below : atTop.IsBoundedUnder (· ≥ ·) h)
    (h_above : atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s)) :
    liminf h atTop / μ ≤
      liminf (fun t ↦ Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s) atTop := by
  refine coe_le_liminf_real_of_coe_le_liminf_ereal h_above ?_
  refine le_trans ?_ (liminf_exp_neg_mul_integral_ge hh hμ)
  rw [EReal.coe_div]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hμ.le)
    (coe_liminf_le_liminf_ereal h_below)

/-- Real-valued exponentially discounted integral upper limit bound under boundedness. -/
theorem limsup_exp_neg_mul_integral_le_real {h : ℝ → ℝ} (hh : Continuous h) {μ : ℝ} (hμ : 0 < μ)
    (h_below : atTop.IsBoundedUnder (· ≥ ·)
      (fun t ↦ Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s))
    (h_above : atTop.IsBoundedUnder (· ≤ ·) h) :
    limsup (fun t ↦ Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s) atTop ≤
      limsup h atTop / μ := by
  refine limsup_real_le_coe_of_limsup_ereal_le_coe h_below ?_
  refine (limsup_exp_neg_mul_integral_le hh hμ).trans ?_
  rw [EReal.coe_div]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hμ.le)
    (limsup_ereal_le_coe_limsup h_above)

/-! ### 2. Logarithmic-Integral Asymptotic Comparison (Ji & Jiang 2014) -/

private lemma hasDerivAt_exp_integral_mul {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, b * f s))
      (Real.exp (∫ s in (0 : ℝ)..x, b * f s) * (b * f x)) x := by
  have hbf_cont : ContinuousOn (fun s ↦ b * f s) (Ici 0) := continuousOn_const.mul hf_cont
  have hint : IntervalIntegrable (fun s ↦ b * f s) volume 0 x :=
    (hbf_cont.mono (uIcc_of_le hx.le ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hcat : ContinuousAt (fun s ↦ b * f s) x := hbf_cont.continuousAt (Ici_mem_nhds hx)
  exact (integral_hasDerivAt_right hint
    ((hbf_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx) hcat).exp

private lemma hasDerivAt_div_mul_exp {b c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ (b / c) * Real.exp (c * t)) (b * Real.exp (c * x)) x := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  convert h1.const_mul (b / c) using 1
  field_simp [hc]

private lemma intervalIntegrable_exp_integral_mul {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (b : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    IntervalIntegrable (fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, b * f u) * (b * f s))
      volume t₀ t := by
  have hG_cont : ContinuousOn (fun u ↦ Real.exp (∫ v in (0 : ℝ)..u, b * f v)) (Icc t₀ t) :=
    HasDerivAt.continuousOn fun x hx ↦ hasDerivAt_exp_integral_mul hf_cont b (ht₀.trans_le hx.1)
  have hcont : ContinuousOn
      (fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, b * f u) * (b * f s)) (Icc t₀ t) :=
    hG_cont.mul ((continuousOn_const.mul hf_cont).mono fun _ hx ↦ ht₀.le.trans hx.1)
  exact (uIcc_of_le ht ▸ hcont).intervalIntegrable

/-- **Logarithmic-integral asymptotic lower bound** (Ji & Jiang, 2014): let
$f, a \colon \mathbb{R} \to \mathbb{R}$ be continuous on $[0, \infty)$ with $f(t) > 0$ for all
$t \ge 0$, and let $L, b > 0$ satisfy $\lim_{t \to \infty} a(t)/t = L$. If
$$a(t) - b \int_0^t f(s)\,\mathrm{d}s \le \log f(t) \quad \text{for all } t \ge 0,$$
then
$$\frac{L}{b} \le \liminf_{t \to \infty} \frac{1}{t}\int_0^t f(s)\,\mathrm{d}s$$
in $\overline{\mathbb{R}}$. -/
theorem liminf_avg_integral_ge_of_log_le {f a : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ha : Tendsto (fun t ↦ a t / t) atTop (𝓝 L))
    (hineq : ∀ t ≥ 0, a t - b * ∫ s in (0 : ℝ)..t, f s ≤ Real.log (f t)) :
    ((L / b : ℝ) : EReal) ≤
      liminf (fun t ↦ (((1 / t) * ∫ s in (0 : ℝ)..t, f s : ℝ) : EReal)) atTop := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b * f s
  have hG_eq : ∀ t : ℝ, G t = b * ∫ s in (0 : ℝ)..t, f s := fun _ ↦
    intervalIntegral.integral_const_mul b f
  have h_diff_ineq : ∀ t ≥ 0, b * Real.exp (a t) ≤ Real.exp (G t) * (b * f t) := by
    intro t ht
    have h1 : a t - G t ≤ Real.log (f t) := by simpa [G, hG_eq t] using hineq t ht
    have h2 : Real.exp (a t - G t) ≤ f t := by
      simpa [Real.exp_log (hf_pos t ht)] using Real.exp_le_exp.mpr h1
    have h3 : b * Real.exp (G t) * Real.exp (a t - G t) ≤ Real.exp (G t) * (b * f t) := by
      linarith [mul_le_mul_of_nonneg_left h2 (mul_pos hb (Real.exp_pos (G t))).le]
    have hexp : Real.exp (G t) * Real.exp (a t - G t) = Real.exp (a t) := by
      rw [← Real.exp_add]; ring_nf
    calc b * Real.exp (a t)
        = b * (Real.exp (G t) * Real.exp (a t - G t)) := by rw [hexp]
      _ = b * Real.exp (G t) * Real.exp (a t - G t) := by ring
      _ ≤ Real.exp (G t) * (b * f t) := h3
  refine (le_liminf_iff).mpr fun r hr ↦ ?_
  cases r with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hr (not_lt_of_ge le_top)
  | coe y =>
    have hby : b * y < L := by linarith [(lt_div_iff₀ hb).mp (EReal.coe_lt_coe_iff.mp hr)]
    let ε := min (L / 2) ((L - b * y) / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hL) (half_pos (sub_pos.mpr hby))
    have hLε_pos : 0 < L - ε := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hL))
    have hLε_gt_by : b * y < L - ε := by linarith [min_le_right (L / 2) ((L - b * y) / 2)]
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
      (ha.eventually (Ioi_mem_nhds (sub_lt_self L hε_pos)))
    let t₀ := max 1 t₁
    have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le (le_max_left 1 t₁)
    let c₀ := b / (2 * (L - ε))
    have hc₀_pos : 0 < c₀ := div_pos hb (mul_pos two_pos hLε_pos)
    let δ := (L - ε - b * y) / 2
    have h_ev_log : ∀ᶠ t in atTop, -δ < Real.log c₀ / t :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually
        (Ioi_mem_nhds (neg_lt_zero.mpr (half_pos (sub_pos.mpr hLε_gt_by))))
    filter_upwards [eventually_ge_atTop t₀,
      eventually_ge_atTop (t₀ + Real.log 2 / (L - ε)), h_ev_log] with t ht₀t hhalf hlog
    have ht_pos : 0 < t := ht₀_pos.trans_le ht₀t
    have hint_lhs : IntervalIntegrable (fun s ↦ b * Real.exp ((L - ε) * s)) volume t₀ t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable t₀ t
    have hint_rhs := intervalIntegrable_exp_integral_mul hf_cont b ht₀_pos ht₀t
    have h_mono : ∫ s in t₀..t, b * Real.exp ((L - ε) * s) ≤
        ∫ s in t₀..t, Real.exp (G s) * (b * f s) := by
      refine integral_mono_on ht₀t hint_lhs hint_rhs fun s hs ↦ ?_
      have hs_pos : 0 < s := ht₀_pos.trans_le hs.1
      have has : (L - ε) * s ≤ a s :=
        (le_div_iff₀ hs_pos).mp (ht₁ s ((le_max_right 1 t₁).trans hs.1)).le
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr has) hb.le).trans
        (h_diff_ineq s hs_pos.le)
    rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_div_mul_exp hLε_pos.ne' x) hint_lhs,
      integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_exp_integral_mul hf_cont b
        (ht₀_pos.trans_le (uIcc_of_le ht₀t ▸ hx).1)) hint_rhs] at h_mono
    have h_exp_half : Real.exp ((L - ε) * t₀) ≤ (1 / 2) * Real.exp ((L - ε) * t) := by
      have harg : (L - ε) * t₀ + Real.log 2 ≤ (L - ε) * t := by
        linarith [mul_le_mul_of_nonneg_left hhalf hLε_pos.le,
          mul_div_cancel₀ (Real.log 2) hLε_pos.ne']
      calc Real.exp ((L - ε) * t₀)
          = (1 / 2) * Real.exp ((L - ε) * t₀ + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log two_pos]; ring
        _ ≤ (1 / 2) * Real.exp ((L - ε) * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    have h_exp_Gt : c₀ * Real.exp ((L - ε) * t) ≤ Real.exp (G t) := by
      have h1 := mul_le_mul_of_nonneg_left h_exp_half (div_pos hb hLε_pos).le
      have h2 : c₀ * Real.exp ((L - ε) * t) =
          (b / (L - ε)) * Real.exp ((L - ε) * t) -
            (b / (L - ε)) * ((1 / 2) * Real.exp ((L - ε) * t)) := by
        dsimp [c₀]; field_simp [hLε_pos.ne']; ring
      linarith [Real.exp_pos (G t₀)]
    have h_log_Gt : Real.log c₀ + (L - ε) * t ≤ G t := by
      have hlog_le := Real.log_le_log (mul_pos hc₀_pos (Real.exp_pos _)) h_exp_Gt
      rwa [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog_le
    have h_div_Gt : Real.log c₀ / t + (L - ε) ≤ G t / t := by
      have h_eq : Real.log c₀ / t + (L - ε) = (Real.log c₀ + (L - ε) * t) / t := by
        field_simp [ht_pos.ne']
      exact h_eq ▸ div_le_div_of_nonneg_right h_log_Gt ht_pos.le
    have hby_lt : b * y < G t / t := by dsimp [δ] at hlog; linarith
    have hGt_eq : G t / t = b * ((1 / t) * ∫ s in (0 : ℝ)..t, f s) := by rw [hG_eq t]; ring
    exact EReal.coe_lt_coe_iff.mpr (lt_of_mul_lt_mul_left (hGt_eq ▸ hby_lt) hb.le)

/-- **Logarithmic-integral asymptotic upper bound** (Ji & Jiang, 2014): let
$f, a \colon \mathbb{R} \to \mathbb{R}$ be continuous on $[0, \infty)$ with $f(t) > 0$ for all
$t \ge 0$, and let $L, b > 0$ satisfy $\lim_{t \to \infty} a(t)/t = L$. If
$$\log f(t) \le a(t) - b \int_0^t f(s)\,\mathrm{d}s \quad \text{for all } t \ge 0,$$
then
$$\limsup_{t \to \infty} \frac{1}{t}\int_0^t f(s)\,\mathrm{d}s \le \frac{L}{b}$$
in $\overline{\mathbb{R}}$. -/
theorem limsup_avg_integral_le_of_log_le {f a : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ha : Tendsto (fun t ↦ a t / t) atTop (𝓝 L))
    (hineq : ∀ t ≥ 0, Real.log (f t) ≤ a t - b * ∫ s in (0 : ℝ)..t, f s) :
    limsup (fun t ↦ (((1 / t) * ∫ s in (0 : ℝ)..t, f s : ℝ) : EReal)) atTop ≤
      ((L / b : ℝ) : EReal) := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b * f s
  have hG_eq : ∀ t : ℝ, G t = b * ∫ s in (0 : ℝ)..t, f s := fun _ ↦
    intervalIntegral.integral_const_mul b f
  have h_diff_ineq : ∀ t ≥ 0, Real.exp (G t) * (b * f t) ≤ b * Real.exp (a t) := by
    intro t ht
    have h1 : Real.log (f t) ≤ a t - G t := by simpa [G, hG_eq t] using hineq t ht
    have h2 : f t ≤ Real.exp (a t - G t) := by
      simpa [Real.exp_log (hf_pos t ht)] using Real.exp_le_exp.mpr h1
    have h3 : Real.exp (G t) * (b * f t) ≤ b * Real.exp (G t) * Real.exp (a t - G t) := by
      linarith [mul_le_mul_of_nonneg_left h2 (mul_pos hb (Real.exp_pos (G t))).le]
    have hexp : Real.exp (G t) * Real.exp (a t - G t) = Real.exp (a t) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (G t) * (b * f t)
        ≤ b * Real.exp (G t) * Real.exp (a t - G t) := h3
      _ = b * (Real.exp (G t) * Real.exp (a t - G t)) := by ring
      _ = b * Real.exp (a t) := by rw [hexp]
  refine (limsup_le_iff).mpr fun r hr ↦ ?_
  cases r with
  | bot => exact absurd hr (not_lt_of_ge bot_le)
  | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  | coe y =>
    have hby : L < b * y := by linarith [(div_lt_iff₀ hb).mp (EReal.coe_lt_coe_iff.mp hr)]
    let ε := (b * y - L) / 2
    have hε_pos : 0 < ε := half_pos (sub_pos.mpr hby)
    have hLε_pos : 0 < L + ε := add_pos hL hε_pos
    have hLε_lt_by : L + ε < b * y := by dsimp [ε]; linarith
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
      (ha.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε_pos)))
    let t₀ := max 1 t₁
    have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le (le_max_left 1 t₁)
    let C := Real.exp (G t₀) + b / (L + ε)
    have hC_pos : 0 < C := add_pos (Real.exp_pos (G t₀)) (div_pos hb hLε_pos)
    let δ := (b * y - (L + ε)) / 2
    have h_ev_log : ∀ᶠ t in atTop, Real.log C / t < δ :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually
        (Iio_mem_nhds (half_pos (sub_pos.mpr hLε_lt_by)))
    filter_upwards [eventually_ge_atTop t₀, h_ev_log] with t ht₀t hlog
    have ht_pos : 0 < t := ht₀_pos.trans_le ht₀t
    have hint_lhs := intervalIntegrable_exp_integral_mul hf_cont b ht₀_pos ht₀t
    have hint_rhs : IntervalIntegrable (fun s ↦ b * Real.exp ((L + ε) * s)) volume t₀ t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable t₀ t
    have h_mono : ∫ s in t₀..t, Real.exp (G s) * (b * f s) ≤
        ∫ s in t₀..t, b * Real.exp ((L + ε) * s) := by
      refine integral_mono_on ht₀t hint_lhs hint_rhs fun s hs ↦ ?_
      have hs_pos : 0 < s := ht₀_pos.trans_le hs.1
      have has : a s ≤ (L + ε) * s :=
        (div_le_iff₀ hs_pos).mp (ht₁ s ((le_max_right 1 t₁).trans hs.1)).le
      exact (h_diff_ineq s hs_pos.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr has) hb.le)
    rw [integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_exp_integral_mul hf_cont b
        (ht₀_pos.trans_le (uIcc_of_le ht₀t ▸ hx).1)) hint_lhs,
      integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_div_mul_exp hLε_pos.ne' x) hint_rhs]
      at h_mono
    have h_exp_Gt : Real.exp (G t) ≤ C * Real.exp ((L + ε) * t) := by
      have hterm1 : Real.exp (G t₀) ≤ Real.exp (G t₀) * Real.exp ((L + ε) * t) :=
        le_mul_of_one_le_right (Real.exp_pos (G t₀)).le
          (Real.one_le_exp (mul_nonneg hLε_pos.le ht_pos.le))
      have hterm2 := mul_pos (div_pos hb hLε_pos) (Real.exp_pos ((L + ε) * t₀))
      dsimp [C]; linarith
    have h_log_Gt : G t ≤ Real.log C + (L + ε) * t := by
      have hlog_le := Real.log_le_log (Real.exp_pos (G t)) h_exp_Gt
      rwa [Real.log_exp, Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have h_div_Gt : G t / t ≤ Real.log C / t + (L + ε) := by
      have h_eq : Real.log C / t + (L + ε) = (Real.log C + (L + ε) * t) / t := by
        field_simp [ht_pos.ne']
      exact h_eq ▸ div_le_div_of_nonneg_right h_log_Gt ht_pos.le
    have hby_gt : G t / t < b * y := by dsimp [δ] at hlog; linarith
    have hGt_eq : G t / t = b * ((1 / t) * ∫ s in (0 : ℝ)..t, f s) := by rw [hG_eq t]; ring
    exact EReal.coe_lt_coe_iff.mpr (lt_of_mul_lt_mul_left (hGt_eq ▸ hby_gt) hb.le)

private lemma avg_integral_isBoundedUnder_ge {f : ℝ → ℝ} (hf_pos : ∀ t ≥ 0, 0 < f t) :
    atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s) := by
  refine ⟨0, ?_⟩
  change ∀ᶠ t in atTop, 0 ≤ (1 / t) * ∫ s in (0 : ℝ)..t, f s
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine mul_nonneg (one_div_nonneg.mpr ht.le) ?_
  exact integral_nonneg ht.le fun s hs ↦ (hf_pos s hs.1).le

/-- Real-valued logarithmic-integral asymptotic lower bound under asymptotic upper
boundedness of the time averages. -/
theorem liminf_avg_integral_ge_of_log_le_real {f a : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ha : Tendsto (fun t ↦ a t / t) atTop (𝓝 L))
    (hineq : ∀ t ≥ 0, a t - b * ∫ s in (0 : ℝ)..t, f s ≤ Real.log (f t))
    (h_above : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s)) :
    L / b ≤ liminf (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s) atTop :=
  coe_le_liminf_real_of_coe_le_liminf_ereal h_above
    (liminf_avg_integral_ge_of_log_le hf_cont hf_pos hL hb ha hineq)

/-- Real-valued logarithmic-integral asymptotic upper bound (automatic upper boundedness). -/
theorem limsup_avg_integral_le_of_log_le_real {f a : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ha : Tendsto (fun t ↦ a t / t) atTop (𝓝 L))
    (hineq : ∀ t ≥ 0, Real.log (f t) ≤ a t - b * ∫ s in (0 : ℝ)..t, f s) :
    limsup (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s) atTop ≤ L / b :=
  limsup_real_le_coe_of_limsup_ereal_le_coe (avg_integral_isBoundedUnder_ge hf_pos)
    (limsup_avg_integral_le_of_log_le hf_cont hf_pos hL hb ha hineq)

/-! ### 3. Exponential and Logistic Asymptotic Convergence -/

/-- **Exponential decay from negative logarithmic growth rate**: if $y(t) > 0$ eventually as
$t \to \infty$ and $\limsup_{t \to \infty} t^{-1} \log y(t) < 0$ in $\overline{\mathbb{R}}$,
then $y(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_limsup_log_div_lt_zero {y : ℝ → ℝ}
    (hy_pos : ∀ᶠ t in atTop, 0 < y t)
    (hlim : limsup (fun t ↦ ((Real.log (y t) / t : ℝ) : EReal)) atTop < 0) :
    Tendsto y atTop (𝓝 0) := by
  obtain ⟨z, hz1, hz2⟩ := exists_between hlim
  have ⟨η, hη_pos, hz_le⟩ : ∃ η : ℝ, 0 < η ∧ z ≤ ((-η : ℝ) : EReal) := by
    cases z with
    | bot => exact ⟨1, zero_lt_one, bot_le⟩
    | top => exact absurd hz2 (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < 0 := EReal.coe_lt_coe_iff.mp hz2
      exact ⟨-r, neg_pos.mpr hr, by simp⟩
  have hlt_neg : limsup (fun t ↦ ((Real.log (y t) / t : ℝ) : EReal)) atTop <
      ((-η : ℝ) : EReal) := hz1.trans_le hz_le
  have hev_bound : ∀ᶠ t in atTop, 0 ≤ y t ∧ y t ≤ Real.exp (-η * t) := by
    filter_upwards [hy_pos, eventually_gt_atTop (0 : ℝ), eventually_lt_of_limsup_lt hlt_neg]
      with t hy ht hlog
    refine ⟨hy.le, ?_⟩
    have hlog_lt : Real.log (y t) < -η * t :=
      (div_lt_iff₀ ht).mp (EReal.coe_lt_coe_iff.mp hlog)
    calc y t = Real.exp (Real.log (y t)) := (Real.exp_log hy).symm
      _ ≤ Real.exp (-η * t) := Real.exp_le_exp.mpr hlog_lt.le
  have h_exp_zero : Tendsto (fun t ↦ Real.exp (-η * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη_pos))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_zero
    (hev_bound.mono fun _ h ↦ h.1) (hev_bound.mono fun _ h ↦ h.2)

/-- Real-valued exponential decay criterion: if $y(t) > 0$ eventually as $t \to \infty$ and
$\limsup_{t \to \infty} t^{-1}\log y(t) < 0$ in $\mathbb{R}$, then $y(t) \to 0$ as
$t \to \infty$. -/
theorem tendsto_zero_of_limsup_log_div_lt_zero_real {y : ℝ → ℝ}
    (hy_pos : ∀ᶠ t in atTop, 0 < y t)
    (hlim : limsup (fun t ↦ Real.log (y t) / t) atTop < 0) :
    Tendsto y atTop (𝓝 0) := by
  have h_above : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ Real.log (y t) / t) := by
    by_contra h_not
    have hempty : {a : ℝ | ∀ᶠ t in atTop, Real.log (y t) / t ≤ a} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ha ↦ h_not ⟨a, ha⟩
    have hzero : limsup (fun t ↦ Real.log (y t) / t) atTop = 0 := by
      change sInf {a : ℝ | ∀ᶠ t in atTop, Real.log (y t) / t ≤ a} = 0
      rw [hempty, Real.sInf_empty]
    linarith
  exact tendsto_zero_of_limsup_log_div_lt_zero hy_pos
    ((limsup_ereal_le_coe_limsup h_above).trans_lt (EReal.coe_lt_coe_iff.mpr hlim))

/-- **Logistic convergence to $0$ from negative log-odds rate**: if $y(t) \in (0, 1)$ eventually
as $t \to \infty$ and $\limsup_{t \to \infty} t^{-1} \log(y(t)/(1 - y(t))) < 0$ in
$\overline{\mathbb{R}}$, then $y(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_limsup_logit_div_lt_zero {y : ℝ → ℝ}
    (hy : ∀ᶠ t in atTop, y t ∈ Ioo 0 1)
    (hlim : limsup (fun t ↦ ((Real.log (y t / (1 - y t)) / t : ℝ) : EReal)) atTop < 0) :
    Tendsto y atTop (𝓝 0) := by
  have hy_pos : ∀ᶠ t in atTop, 0 < y t := hy.mono fun _ h ↦ h.1
  have h_le : limsup (fun t ↦ ((Real.log (y t) / t : ℝ) : EReal)) atTop ≤
      limsup (fun t ↦ ((Real.log (y t / (1 - y t)) / t : ℝ) : EReal)) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [hy, eventually_gt_atTop (0 : ℝ)] with t hyt ht
    refine EReal.coe_le_coe_iff.mpr ?_
    refine div_le_div_of_nonneg_right ?_ ht.le
    have h1y_pos : 0 < 1 - y t := sub_pos.mpr hyt.2
    have h1y_lt : 1 - y t < 1 := sub_lt_self 1 hyt.1
    rw [Real.log_div hyt.1.ne' h1y_pos.ne']
    linarith [Real.log_neg h1y_pos h1y_lt]
  exact tendsto_zero_of_limsup_log_div_lt_zero hy_pos (h_le.trans_lt hlim)

/-- **Logistic convergence to $0$ from negative exponential log-odds limit**: if
$y(t) \in (0, 1)$ eventually as $t \to \infty$, $c > 0$, and
$t^{-1}\log(y(t)/(1 - y(t))) \to -c$ as $t \to \infty$, then $y(t) \to 0$. -/
theorem tendsto_zero_of_tendsto_logit_div_neg {y : ℝ → ℝ}
    (hy : ∀ᶠ t in atTop, y t ∈ Ioo 0 1) {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun t ↦ Real.log (y t / (1 - y t)) / t) atTop (𝓝 (-c))) :
    Tendsto y atTop (𝓝 0) := by
  refine tendsto_zero_of_limsup_logit_div_lt_zero hy ?_
  have h_ereal : Tendsto (fun t ↦ ((Real.log (y t / (1 - y t)) / t : ℝ) : EReal))
      atTop (𝓝 ((-c : ℝ) : EReal)) := EReal.tendsto_coe.mpr hlim
  rw [h_ereal.limsup_eq]
  exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hc)

/-- **Logistic convergence to $1$ from positive log-odds rate**: if $y(t) \in (0, 1)$ eventually
as $t \to \infty$ and $0 < \liminf_{t \to \infty} t^{-1} \log(y(t)/(1 - y(t)))$ in
$\overline{\mathbb{R}}$, then $y(t) \to 1$ as $t \to \infty$. -/
theorem tendsto_one_of_liminf_logit_div_pos {y : ℝ → ℝ}
    (hy : ∀ᶠ t in atTop, y t ∈ Ioo 0 1)
    (hlim : 0 < liminf (fun t ↦ ((Real.log (y t / (1 - y t)) / t : ℝ) : EReal)) atTop) :
    Tendsto y atTop (𝓝 1) := by
  let z : ℝ → ℝ := fun t ↦ 1 - y t
  have hz : ∀ᶠ t in atTop, z t ∈ Ioo 0 1 :=
    hy.mono fun t h ↦ ⟨sub_pos.mpr h.2, sub_lt_self 1 h.1⟩
  have hz_lim : limsup (fun t ↦ ((Real.log (z t / (1 - z t)) / t : ℝ) : EReal)) atTop < 0 := by
    have h_eq : ∀ᶠ t in atTop,
        ((Real.log (z t / (1 - z t)) / t : ℝ) : EReal) =
          -((Real.log (y t / (1 - y t)) / t : ℝ) : EReal) := by
      filter_upwards [hy] with t hyt
      have hdiv : z t / (1 - z t) = (y t / (1 - y t))⁻¹ := by
        dsimp [z]
        have : 1 - (1 - y t) = y t := by ring
        rw [this, inv_div]
      rw [hdiv, Real.log_inv, neg_div, EReal.coe_neg]
    rw [limsup_congr h_eq]
    change limsup (-(fun t ↦ ((Real.log (y t / (1 - y t)) / t : ℝ) : EReal))) atTop < 0
    rw [EReal.limsup_neg]
    have hneg_lt := EReal.neg_lt_neg_iff.mpr hlim
    simpa using hneg_lt
  have hz_zero : Tendsto z atTop (𝓝 0) := tendsto_zero_of_limsup_logit_div_lt_zero hz hz_lim
  have hy_eq : y = fun t ↦ 1 - z t := by ext t; dsimp [z]; ring
  rw [hy_eq]
  simpa using tendsto_const_nhds.sub hz_zero

/-- **Logistic convergence to $1$ from positive exponential log-odds limit**: if
$y(t) \in (0, 1)$ eventually as $t \to \infty$, $c > 0$, and
$t^{-1}\log(y(t)/(1 - y(t))) \to c$ as $t \to \infty$, then $y(t) \to 1$. -/
theorem tendsto_one_of_tendsto_logit_div_pos {y : ℝ → ℝ}
    (hy : ∀ᶠ t in atTop, y t ∈ Ioo 0 1) {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun t ↦ Real.log (y t / (1 - y t)) / t) atTop (𝓝 c)) :
    Tendsto y atTop (𝓝 1) := by
  refine tendsto_one_of_liminf_logit_div_pos hy ?_
  have h_ereal : Tendsto (fun t ↦ ((Real.log (y t / (1 - y t)) / t : ℝ) : EReal))
      atTop (𝓝 (c : EReal)) := EReal.tendsto_coe.mpr hlim
  rw [h_ereal.liminf_eq]
  exact EReal.coe_lt_coe_iff.mpr hc

end Asymptotics

end
