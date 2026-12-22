module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Abelian Asymptotics of Laplace-Type Beta Integrals with Slowly Varying Weights

This module develops Abelian asymptotic theorems at $0^+$ and $+\infty$ for slowly varying
functions at the origin and Laplace-type weighted beta integrals on $(0, 1)$:
1. A logarithmic-derivative sufficient criterion for slow variation at $0^+$: if $h > 0$ on
   $(0, u_0)$ with $u h'(u) / h(u) \to 0$ as $u \to 0^+$, then $h$ is slowly varying at $0^+$.
2. Polynomial upper bounds near $0^+$ for Borel measurable functions slowly varying at $0^+$,
   derived from Karamata's Potter bound via inversion duality.
3. Vanishing at $0^+$ of a function slowly varying at $0^+$ whenever $u^{-1} h(u)$ is Lebesgue
   integrable on $(0, u_0)$ for some $u_0 > 0$, proved via change of variables and Fatou's lemma.
4. Abelian leading-order asymptotics as $w \to +\infty$ for the Laplace-type beta integral
   $\int_0^1 \kappa^{\alpha - 1} \mathrm{e}^{-\kappa w} (1 - \kappa)^{b - 1} h(\kappa)\,d\kappa
   \sim \Gamma(\alpha) w^{-\alpha} h(w^{-1})$, together with the logarithmic-derivative ratio
   asymptotic $w I_{\alpha + 1}(w) / I_\alpha(w) \to \alpha$.

## Main declarations

- `Asymptotics.isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div_Ioo` and
  `Asymptotics.isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div`: logarithmic-derivative sufficient
  criterion for slow variation at $0^+$.
- `Asymptotics.IsSlowlyVaryingAtZero.exists_rpow_bound_near_zero`: polynomial upper bound
  $h(u) \le C u^{-\delta}$ near $0^+$ for measurable functions slowly varying at $0^+$.
- `Asymptotics.IsSlowlyVaryingAtZero.tendsto_zero_of_integrableOn_inv_mul_Ioo` and
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_zero_of_integrableOn_inv_mul`: convergence
  $h(u) \to 0$ as $u \to 0^+$ when $u^{-1} h(u)$ is integrable on $(0, u_0)$ (or $(0, 1)$).
- `Asymptotics.IsSlowlyVaryingAtZero.tendsto_integral_rpow_exp_mul`: Abelian asymptotic
  $\int_0^1 \kappa^{\alpha - 1} \mathrm{e}^{-\kappa w} (1 - \kappa)^{b - 1} h(\kappa)\,d\kappa
  / (w^{-\alpha} h(w^{-1})) \to \Gamma(\alpha)$ as $w \to +\infty$.
- `Asymptotics.IsSlowlyVaryingAtZero.tendsto_ratio_rpow_exp_mul`: ratio asymptotic
  $w I_{\alpha + 1}(w) / I_\alpha(w) \to \alpha$ as $w \to +\infty$.

## References

* Yuzo Maruyama, Takeru Matsuda, *Minimaxity under half-Cauchy type priors*, arXiv:2308.09339
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### 1. Slow Variation at $0^+$: Derivative Criterion, Bounds, and Integrability -/

private lemma hasDerivAt_log_comp_exp_neg {h : ℝ → ℝ} {u₀ s : ℝ}
    (hpos : ∀ u ∈ Ioo (0 : ℝ) u₀, 0 < h u)
    (hdiff : DifferentiableOn ℝ h (Ioo (0 : ℝ) u₀))
    (hs : Real.exp (-s) < u₀) :
    HasDerivAt (fun t ↦ Real.log (h (Real.exp (-t))))
      (-(Real.exp (-s) * deriv h (Real.exp (-s)) / h (Real.exp (-s)))) s := by
  have hu_mem : Real.exp (-s) ∈ Ioo (0 : ℝ) u₀ := ⟨Real.exp_pos (-s), hs⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
  have h2 : HasDerivAt h (deriv h (Real.exp (-s))) (Real.exp (-s)) :=
    (hdiff.differentiableAt (Ioo_mem_nhds hu_mem.1 hu_mem.2)).hasDerivAt
  have h3 : HasDerivAt Real.log (h (Real.exp (-s)))⁻¹ (h (Real.exp (-s))) :=
    Real.hasDerivAt_log (hpos _ hu_mem).ne'
  refine (h3.comp s (h2.comp s h1)).congr_deriv ?_
  ring

/-- Logarithmic-derivative sufficient criterion for slow variation at $0^+$ on an open interval:
if $h > 0$ and $h$ is differentiable on $(0, u_0)$ with $\lim_{u \to 0^+} u h'(u) / h(u) = 0$,
then $h$ is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div_Ioo {h : ℝ → ℝ} {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hpos : ∀ u ∈ Ioo (0 : ℝ) u₀, 0 < h u)
    (hdiff : DifferentiableOn ℝ h (Ioo (0 : ℝ) u₀))
    (hlim : Tendsto (fun u ↦ u * deriv h u / h u) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsSlowlyVaryingAtZero h := by
  rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop u₀⁻¹] with x hx
    have hx_pos : 0 < x := (inv_pos.mpr hu₀).trans hx
    exact hpos x⁻¹ ⟨inv_pos.mpr hx_pos, (inv_lt_comm₀ hu₀ hx_pos).mp hx⟩
  · by_cases hc1 : c = 1
    · subst hc1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop u₀⁻¹] with x hx
      have hx_pos : 0 < x := (inv_pos.mpr hu₀).trans hx
      have hLx : 0 < h x⁻¹ := hpos x⁻¹ ⟨inv_pos.mpr hx_pos, (inv_lt_comm₀ hu₀ hx_pos).mp hx⟩
      rw [one_mul, div_self hLx.ne']
    · let g : ℝ → ℝ := fun s ↦ Real.log (h (Real.exp (-s)))
      let H : ℝ → ℝ := fun u ↦ u * deriv h u / h u
      have hdiff_g : Tendsto (fun s ↦ g (s + Real.log c) - g s) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hlc_ne : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
        have hlc_pos : 0 < |Real.log c| := abs_pos.mpr hlc_ne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim
          (ε / |Real.log c|) (div_pos hε hlc_pos)
        let S₀ : ℝ := max (-Real.log u₀) (-Real.log δ) + |Real.log c| + 1
        refine ⟨S₀, fun s hs ↦ ?_⟩
        let a : ℝ := min s (s + Real.log c)
        let b : ℝ := max s (s + Real.log c)
        have hab : a < b := by
          rcases lt_or_gt_of_ne hlc_ne with hlt | hgt
          · simp only [a, b, min_eq_right (by linarith : s + Real.log c ≤ s),
              max_eq_left (by linarith : s + Real.log c ≤ s)]
            linarith
          · simp only [a, b, min_eq_left (by linarith : s ≤ s + Real.log c),
              max_eq_right (by linarith : s ≤ s + Real.log c)]
            linarith
        have ha_gt : max (-Real.log u₀) (-Real.log δ) < a := by
          have : s - |Real.log c| ≤ a := by
            rcases le_total 0 (Real.log c) with hnonneg | hnonpos
            · simp only [a, min_eq_left (by linarith : s ≤ s + Real.log c)]
              linarith [abs_nonneg (Real.log c)]
            · simp only [a, min_eq_right (by linarith : s + Real.log c ≤ s),
                abs_of_nonpos hnonpos]
              linarith
          linarith [show S₀ ≤ s from hs]
        have hderiv_on : ∀ t ∈ Icc a b,
            HasDerivAt g (-(H (Real.exp (-t)))) t := by
          intro t ht
          have ht_gt : -Real.log u₀ < t :=
            (le_max_left _ _).trans_lt (ha_gt.trans_le ht.1)
          have hexp_lt : Real.exp (-t) < u₀ := by
            rw [← Real.exp_log hu₀]
            exact Real.exp_lt_exp.mpr (by linarith)
          exact hasDerivAt_log_comp_exp_neg hpos hdiff hexp_lt
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g
          (fun t ↦ -(H (Real.exp (-t)))) hab
          (fun t ht ↦ (hderiv_on t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hderiv_on t (Ioo_subset_Icc_self ht))
        have hξ_gt : -Real.log δ < ξ :=
          (le_max_right _ _).trans_lt (ha_gt.trans hξ_mem.1)
        have hexp_lt_δ : Real.exp (-ξ) < δ := by
          rw [← Real.exp_log hδ_pos]
          exact Real.exp_lt_exp.mpr (by linarith)
        have hH_bound : |H (Real.exp (-ξ))| < ε / |Real.log c| := by
          have hd := hδ (Real.exp_pos (-ξ)) (by
            rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos (-ξ))]
            exact hexp_lt_δ)
          rwa [Real.dist_eq, sub_zero] at hd
        have h_sub : g (s + Real.log c) - g s = -(H (Real.exp (-ξ))) * Real.log c := by
          rcases lt_or_gt_of_ne hlc_ne with hlt | hgt
          · have ha_eq : a = s + Real.log c := min_eq_right (by linarith)
            have hb_eq : b = s := max_eq_left (by linarith)
            rw [ha_eq, hb_eq] at hξ_eq
            have hba : s - (s + Real.log c) = -Real.log c := by ring
            rw [hba, eq_div_iff (neg_ne_zero.mpr hlc_ne)] at hξ_eq
            linarith
          · have ha_eq : a = s := min_eq_left (by linarith)
            have hb_eq : b = s + Real.log c := max_eq_right (by linarith)
            rw [ha_eq, hb_eq] at hξ_eq
            have hba : s + Real.log c - s = Real.log c := by ring
            rw [hba, eq_div_iff hlc_ne] at hξ_eq
            exact hξ_eq.symm
        rw [Real.dist_eq, sub_zero, h_sub, abs_mul, abs_neg]
        calc |H (Real.exp (-ξ))| * |Real.log c|
            < (ε / |Real.log c|) * |Real.log c| :=
              mul_lt_mul_of_pos_right hH_bound hlc_pos
          _ = ε := div_mul_cancel₀ ε hlc_pos.ne'
      have hexp_lim : Tendsto (fun x ↦ Real.exp (g (Real.log x + Real.log c) - g (Real.log x)))
          atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp
          (hdiff_g.comp Real.tendsto_log_atTop)
        rwa [Real.exp_zero] at h
      refine hexp_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (max u₀⁻¹ (u₀⁻¹ / c))] with x hx
      have hx_pos : 0 < x := (inv_pos.mpr hu₀).trans ((le_max_left _ _).trans_lt hx)
      have hxu₀ : u₀⁻¹ < x := (le_max_left _ _).trans_lt hx
      have hcx_pos : 0 < c * x := mul_pos hc hx_pos
      have hcxu₀ : (c * x)⁻¹ < u₀ := by
        have h1 : u₀⁻¹ < c * x := (div_lt_iff₀' hc).mp ((le_max_right _ _).trans_lt hx)
        exact (inv_lt_comm₀ hu₀ hcx_pos).mp h1
      have hLx : 0 < h x⁻¹ :=
        hpos x⁻¹ ⟨inv_pos.mpr hx_pos, (inv_lt_comm₀ hu₀ hx_pos).mp hxu₀⟩
      have hLcx : 0 < h (c * x)⁻¹ :=
        hpos (c * x)⁻¹ ⟨inv_pos.mpr hcx_pos, hcxu₀⟩
      dsimp only [Function.comp_def, g]
      have hexp_cx : Real.exp (-(Real.log x + Real.log c)) = (c * x)⁻¹ := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hx_pos,
          Real.exp_neg, Real.exp_log hc, mul_inv_rev, mul_comm x⁻¹ c⁻¹]
      have hexp_x : Real.exp (-Real.log x) = x⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hx_pos]
      rw [hexp_cx, hexp_x, Real.exp_sub, Real.exp_log hLcx, Real.exp_log hLx]

/-- Logarithmic-derivative sufficient criterion for slow variation at $0^+$: if $h > 0$ and $h$ is
differentiable on $(0, u_0]$ with $\lim_{u \to 0^+} u h'(u) / h(u) = 0$, then $h$ is slowly
varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div {h : ℝ → ℝ} {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hpos : ∀ u ∈ Ioc (0 : ℝ) u₀, 0 < h u)
    (hdiff : DifferentiableOn ℝ h (Ioc (0 : ℝ) u₀))
    (hlim : Tendsto (fun u ↦ u * deriv h u / h u) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsSlowlyVaryingAtZero h :=
  isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div_Ioo hu₀
    (fun u hu ↦ hpos u (Ioo_subset_Ioc_self hu))
    (hdiff.mono Ioo_subset_Ioc_self) hlim

/-- Polynomial upper bound near $0^+$: for any Borel measurable function $h$ slowly varying at
$0^+$ and any $\delta > 0$, there exist $C > 0$ and $u_0 > 0$ such that $0 < h(u) \le C u^{-\delta}$
for all $u \in (0, u_0]$. -/
theorem IsSlowlyVaryingAtZero.exists_rpow_bound_near_zero {h : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero h) (hmeas : Measurable h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ u₀ > 0, ∀ u ∈ Ioc (0 : ℝ) u₀, 0 < h u ∧ h u ≤ C * u ^ (-δ) := by
  let L : ℝ → ℝ := fun x ↦ h x⁻¹
  have hL_inv : IsSlowlyVarying L := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL
  obtain ⟨T, hT_pos, hpos, hpot⟩ :=
    hL_inv.exists_potter_bound (hmeas.comp measurable_inv) one_lt_two hδ
  refine ⟨2 * L T * T ^ (-δ),
    mul_pos (mul_pos two_pos (hpos T le_rfl)) (Real.rpow_pos_of_pos hT_pos (-δ)),
    T⁻¹, inv_pos.mpr hT_pos, fun u hu ↦ ?_⟩
  have hu_inv : T ≤ u⁻¹ := (le_inv_comm₀ hu.1 hT_pos).mp hu.2
  have hL_u : 0 < h u := by
    simpa only [L, inv_inv] using hpos u⁻¹ hu_inv
  refine ⟨hL_u, ?_⟩
  have hbound := hpot T le_rfl u⁻¹ hu_inv
  have hratio : 1 ≤ u⁻¹ / T := (one_le_div hT_pos).mpr hu_inv
  rw [max_rpow_eq_of_one_le hratio hδ,
    Real.div_rpow (inv_nonneg.mpr hu.1.le) hT_pos.le,
    Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le] at hbound
  have hT_rpow : u ^ (-δ) / T ^ δ = u ^ (-δ) * T ^ (-δ) := by
    rw [Real.rpow_neg hT_pos.le, div_eq_mul_inv]
  rw [hT_rpow] at hbound
  have hLu_eq : L u⁻¹ = h u := by dsimp only [L]; rw [inv_inv]
  rw [hLu_eq] at hbound
  have hLT_pos : 0 < L T := hpos T le_rfl
  calc h u = (h u / L T) * L T := (div_mul_cancel₀ (h u) hLT_pos.ne').symm
    _ ≤ (2 * (u ^ (-δ) * T ^ (-δ))) * L T :=
        mul_le_mul_of_nonneg_right hbound hLT_pos.le
    _ = 2 * L T * T ^ (-δ) * u ^ (-δ) := by ring

/-- Vanishing at $0^+$ from integrability: if $h$ is slowly varying at $0^+$ and
$u \mapsto u^{-1} h(u)$ is Lebesgue integrable on $(0, 1)$, then $\lim_{u \to 0^+} h(u) = 0$. -/
theorem IsSlowlyVaryingAtZero.tendsto_zero_of_integrableOn_inv_mul {h : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero h)
    (hint : IntegrableOn (fun u ↦ u⁻¹ * h u) (Ioo (0 : ℝ) 1)) :
    Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  rw [tendsto_nhdsWithin_iff] at hu
  obtain ⟨hu_lim, hu_pos⟩ := hu
  obtain ⟨u₁, hu₁_pos, hu₁⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hL.eventually_pos)
  have hu₁_mem : ∀ y ∈ Ioo (0 : ℝ) u₁, 0 < h y := fun y hy ↦
    hu₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2) hy.1
  let m : ℝ := min (1 / 2) (u₁ / 2)
  have hm_pos : 0 < m := lt_min (by norm_num) (half_pos hu₁_pos)
  have h_ev_small : ∀ᶠ n in atTop, 0 < u n ∧ u n < m :=
    hu_pos.and (hu_lim.eventually (gt_mem_nhds hm_pos))
  have h_scale : ∀ n, 0 < u n → u n < m →
      ∫ c in Ioo (1 : ℝ) 2, c⁻¹ * (h (c * u n) / h (u n)) =
        (h (u n))⁻¹ * ∫ t in (u n)..(2 * u n), t⁻¹ * h t := by
    intro n hun_pos hun_lt
    have hcov := intervalIntegral.integral_comp_mul_right (fun t ↦ t⁻¹ * h t) hun_pos.ne'
      (a := (1 : ℝ)) (b := 2)
    rw [one_mul, smul_eq_mul] at hcov
    have hcov' : ∫ c in (1 : ℝ)..2, c⁻¹ * h (c * u n) =
        ∫ t in (u n)..(2 * u n), t⁻¹ * h t := by
      have hfun : (fun c : ℝ ↦ c⁻¹ * h (c * u n)) =
          (fun c : ℝ ↦ u n * ((c * u n)⁻¹ * h (c * u n))) := by
        ext c
        by_cases hc0 : c = 0
        · simp [hc0]
        · rw [mul_inv_rev]
          field_simp [hc0, hun_pos.ne']
      rw [hfun, intervalIntegral.integral_const_mul, hcov, mul_inv_cancel_left₀ hun_pos.ne']
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le one_le_two]
    have hdiv_fun : (fun c : ℝ ↦ c⁻¹ * (h (c * u n) / h (u n))) =
        (fun c : ℝ ↦ (h (u n))⁻¹ * (c⁻¹ * h (c * u n))) := by
      ext c; ring
    rw [hdiv_fun, intervalIntegral.integral_const_mul, hcov']
  let f₀ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹ * h t)
  have hf₀ : Integrable f₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hint
  have h_int_c : ∀ n, 0 < u n → u n < m →
      IntegrableOn (fun c ↦ c⁻¹ * (h (c * u n) / h (u n))) (Ioo (1 : ℝ) 2) := by
    intro n hun_pos hun_lt
    have hun_u₁ : u n < u₁ :=
      hun_lt.trans_le ((min_le_right _ _).trans_lt (half_lt_self hu₁_pos)).le
    have hhu_pos : 0 < h (u n) := hu₁_mem (u n) ⟨hun_pos, hun_u₁⟩
    have hf₀_comp : IntegrableOn (fun c ↦ f₀ (c * u n)) (Ioo (1 : ℝ) 2) :=
      (hf₀.comp_mul_right' hun_pos.ne').integrableOn
    have hcongr : IntegrableOn (fun c ↦ (c * u n)⁻¹ * h (c * u n)) (Ioo (1 : ℝ) 2) := by
      refine hf₀_comp.congr_fun (fun c hc ↦ ?_) measurableSet_Ioo
      have hcu_mem : c * u n ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨mul_pos (zero_lt_one.trans hc.1) hun_pos, ?_⟩
        calc c * u n < 2 * m := mul_lt_mul'' hc.2 hun_lt (zero_lt_one.trans hc.1).le hun_pos.le
          _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
          _ = 1 := by ring
      exact indicator_of_mem hcu_mem (fun t ↦ t⁻¹ * h t)
    have heq : (fun c : ℝ ↦ c⁻¹ * (h (c * u n) / h (u n))) =
        (fun c : ℝ ↦ (u n * (h (u n))⁻¹) * ((c * u n)⁻¹ * h (c * u n))) := by
      ext c
      by_cases hc0 : c = 0
      · simp [hc0]
      · rw [mul_inv_rev]
        field_simp [hc0, hun_pos.ne', hhu_pos.ne']
    rw [heq]
    exact hcongr.const_mul _
  classical
  let F : ℕ → ℝ → ENNReal := fun n c ↦
    if 0 < u n ∧ u n < m then ENNReal.ofReal (c⁻¹ * (h (c * u n) / h (u n))) else 0
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Ioo (1 : ℝ) 2)) := fun n ↦ by
    by_cases hn : 0 < u n ∧ u n < m
    · simp only [F, hn]
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (h_int_c n hn.1 hn.2).aestronglyMeasurable.aemeasurable
    · simp only [F, hn]
      exact aemeasurable_const
  have hF_lim : ∀ c ∈ Ioo (1 : ℝ) 2,
      Tendsto (fun n ↦ F n c) atTop (𝓝 (ENNReal.ofReal c⁻¹)) := by
    intro c hc
    have hc_pos : 0 < c := zero_lt_one.trans hc.1
    have hdiv_lim : Tendsto (fun n ↦ c⁻¹ * (h (c * u n) / h (u n))) atTop (𝓝 (c⁻¹ * 1)) :=
      tendsto_const_nhds.mul
        ((hL.tendsto_div hc_pos).comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_pos⟩))
    rw [mul_one] at hdiv_lim
    refine ((ENNReal.continuous_ofReal.tendsto c⁻¹).comp hdiv_lim).congr' ?_
    filter_upwards [h_ev_small] with n hn
    simp [F, hn]
  have hfatou : ∫⁻ c in Ioo (1 : ℝ) 2, ENNReal.ofReal c⁻¹ ≤
      liminf (fun n ↦ ∫⁻ c in Ioo (1 : ℝ) 2, F n c) atTop := by
    have hle := lintegral_liminf_le' (μ := volume.restrict (Ioo (1 : ℝ) 2)) (u := atTop) hF_meas
    refine (lintegral_congr_ae ?_).trans_le hle
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with c hc
    exact ((hF_lim c hc).liminf_eq).symm
  have hlog_lint : ∫⁻ c in Ioo (1 : ℝ) 2, ENNReal.ofReal c⁻¹ = ENNReal.ofReal (Real.log 2) := by
    have hint_inv : IntegrableOn (fun c : ℝ ↦ c⁻¹) (Ioo 1 2) := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le one_le_two).mp ?_
      refine intervalIntegral.intervalIntegrable_inv (fun x hx ↦ ?_) continuousOn_id
      rw [uIcc_of_le one_le_two] at hx
      linarith [hx.1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
      (ae_restrict_mem measurableSet_Ioo |>.mono fun c hc ↦
        inv_nonneg.mpr (zero_lt_one.trans hc.1).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le one_le_two,
      integral_inv_of_pos zero_lt_one zero_lt_two]
    norm_num
  rw [hlog_lint] at hfatou
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt_liminf : ENNReal.ofReal (Real.log 2 / 2) <
      liminf (fun n ↦ ∫⁻ c in Ioo (1 : ℝ) 2, F n c) atTop :=
    (ENNReal.ofReal_lt_ofReal_iff hlog_pos).mpr (half_lt_self hlog_pos) |>.trans_le hfatou
  have h_ev_lint := eventually_lt_of_lt_liminf hlt_liminf
  have h_ev_bound : ∀ᶠ n in atTop,
      0 ≤ h (u n) ∧ h (u n) ≤ (2 / Real.log 2) * ∫ t in (u n)..(2 * u n), t⁻¹ * h t := by
    filter_upwards [h_ev_small, h_ev_lint] with n ⟨hun_pos, hun_lt⟩ hlint_gt
    have hun_u₁ : u n < u₁ :=
      hun_lt.trans_le ((min_le_right _ _).trans_lt (half_lt_self hu₁_pos)).le
    have hhu_pos : 0 < h (u n) := hu₁_mem (u n) ⟨hun_pos, hun_u₁⟩
    have hnonneg : ∀ c ∈ Ioo (1 : ℝ) 2, 0 ≤ c⁻¹ * (h (c * u n) / h (u n)) := by
      intro c hc
      have hcu_pos : 0 < c * u n := mul_pos (zero_lt_one.trans hc.1) hun_pos
      have hcu_u₁ : c * u n < u₁ := by
        calc c * u n < 2 * m := mul_lt_mul'' hc.2 hun_lt (zero_lt_one.trans hc.1).le hun_pos.le
          _ ≤ 2 * (u₁ / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
          _ = u₁ := by ring
      exact mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hc.1).le)
        (div_nonneg (hu₁_mem (c * u n) ⟨hcu_pos, hcu_u₁⟩).le hhu_pos.le)
    have hF_eq : ∫⁻ c in Ioo (1 : ℝ) 2, F n c =
        ∫⁻ c in Ioo (1 : ℝ) 2, ENNReal.ofReal (c⁻¹ * (h (c * u n) / h (u n))) := by
      simp [F, hun_pos, hun_lt]
    have hint_eq : ∫ c in Ioo (1 : ℝ) 2, c⁻¹ * (h (c * u n) / h (u n)) =
        (∫⁻ c in Ioo (1 : ℝ) 2, F n c).toReal := by
      rw [hF_eq]
      exact integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono hnonneg)
        (h_int_c n hun_pos hun_lt).aestronglyMeasurable
    have hlint_ne_top : ∫⁻ c in Ioo (1 : ℝ) 2, F n c ≠ ⊤ := by
      rw [hF_eq]
      exact (h_int_c n hun_pos hun_lt).lintegral_lt_top.ne
    have hlow : Real.log 2 / 2 ≤ (h (u n))⁻¹ * ∫ t in (u n)..(2 * u n), t⁻¹ * h t := by
      rw [← h_scale n hun_pos hun_lt, hint_eq,
        ← ENNReal.toReal_ofReal (half_pos hlog_pos).le]
      exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hlint_ne_top).mpr hlint_gt.le
    refine ⟨hhu_pos.le, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hlow hhu_pos.le
    rw [mul_inv_cancel_left₀ hhu_pos.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_two hlog_pos.le)
    have hcancel : 2 / Real.log 2 * (h (u n) * (Real.log 2 / 2)) = h (u n) := by
      field_simp [hlog_pos.ne']
    linarith
  have hint_zero : Tendsto (fun n ↦ (2 / Real.log 2) * ∫ t in (u n)..(2 * u n), t⁻¹ * h t)
      atTop (𝓝 0) := by
    suffices h : Tendsto (fun n ↦ ∫ t in (u n)..(2 * u n), t⁻¹ * h t) atTop (𝓝 0) by
      simpa using h.const_mul (2 / Real.log 2)
    have hvol : Tendsto (fun n ↦ volume (Ioc (u n) (2 * u n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 2 * u n - u n) atTop (𝓝 0) := by
        simpa using (hu_lim.const_mul 2).sub hu_lim
      have hlim_sub : Tendsto (fun n ↦ ENNReal.ofReal (2 * u n - u n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h1
      exact hlim_sub.congr fun n ↦ Real.volume_Ioc.symm
    refine (hf₀.tendsto_setIntegral_nhds_zero hvol).congr' ?_
    filter_upwards [h_ev_small] with n ⟨hun_pos, hun_lt⟩
    have hsub : Ioc (u n) (2 * u n) ⊆ Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨hun_pos.trans ht.1, ht.2.trans_lt ?_⟩
      linarith [hun_lt.trans_le (min_le_left (1 / 2) (u₁ / 2))]
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      indicator_of_mem (hsub ht) (fun s ↦ s⁻¹ * h s)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hint_zero
    (h_ev_bound.mono fun _ h ↦ h.1) (h_ev_bound.mono fun _ h ↦ h.2)

/-! ### 2. Abelian Asymptotics for Laplace-Type Beta Integrals -/

private noncomputable def laplaceBetaMainIntegrand (h : ℝ → ℝ) (α b K w u : ℝ) : ℝ :=
  if u < w / K then
    u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) * (h (w / u)⁻¹ / h w⁻¹)
  else 0

private lemma integrableOn_laplaceBeta_Ioo {h : ℝ → ℝ} {α b w : ℝ}
    (hw : 0 ≤ w) (hmeas : Measurable h)
    (hint : IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|) (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun κ ↦ κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ)
      (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (fun κ ↦ κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ) :=
    (((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp (measurable_id.neg.mul_const w))).mul
      ((measurable_const.sub measurable_id).pow_const _)).mul hmeas
  refine hint.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hκ0 : 0 ≤ κ := hκ.1.le
  have h1κ0 : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2.le
  have hexp_le : Real.exp (-κ * w) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hκ0 _),
    abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg h1κ0 _)]
  calc κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * |h κ|
      ≤ κ ^ (α - 1) * 1 * (1 - κ) ^ (b - 1) * |h κ| := by gcongr
    _ = κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ| := by ring

private lemma laplaceBeta_split {h : ℝ → ℝ} {α b K w : ℝ}
    (hK : 1 < K) (hw : K ≤ w) (hmeas : Measurable h)
    (hint : IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|) (Ioo (0 : ℝ) 1)) :
    (∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ) /
      (w ^ (-α) * h w⁻¹) =
      (∫ u in Ioi (0 : ℝ), laplaceBetaMainIntegrand h α b K w u) +
        (w ^ α / h w⁻¹) *
          ∫ κ in Ico (1 / K) 1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ := by
  have hK_pos : 0 < K := zero_lt_one.trans hK
  have hw_pos : 0 < w := hK_pos.trans_le hw
  have h1K_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
  have h1K_lt : 1 / K < 1 := (div_lt_one hK_pos).mpr hK
  let g : ℝ → ℝ := fun κ ↦ κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) :=
    integrableOn_laplaceBeta_Ioo hw_pos.le hmeas hint
  have h_union : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / K) ∪ Ico (1 / K) 1 :=
    (Ioo_union_Ico_eq_Ioo h1K_pos h1K_lt.le).symm
  have h_disj : Disjoint (Ioo (0 : ℝ) (1 / K)) (Ico (1 / K) 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_ge hx₂.1
  have h_sub_Ico : Ico (1 / K) 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨h1K_pos.trans_le hx.1, hx.2⟩
  change (∫ κ in (0 : ℝ)..1, g κ) / (w ^ (-α) * h w⁻¹) =
    (∫ u in Ioi (0 : ℝ), laplaceBetaMainIntegrand h α b K w u) +
      (w ^ α / h w⁻¹) * ∫ κ in Ico (1 / K) 1, g κ
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h_union,
    setIntegral_union h_disj measurableSet_Ico
      (hg_int.mono_set (Ioo_subset_Ioo_right h1K_lt.le))
      (hg_int.mono_set h_sub_Ico),
    add_div]
  congr 1
  · have hcov := intervalIntegral.integral_comp_mul_left g (inv_ne_zero hw_pos.ne')
      (a := (0 : ℝ)) (b := w / K)
    have h0 : w⁻¹ * (0 : ℝ) = 0 := mul_zero _
    have h1 : w⁻¹ * (w / K) = 1 / K := by field_simp [hw_pos.ne']
    rw [h0, h1, inv_inv, smul_eq_mul] at hcov
    have hcov' : ∫ κ in (0 : ℝ)..(1 / K), g κ =
        w⁻¹ * ∫ u in (0 : ℝ)..(w / K), g (w⁻¹ * u) := by
      have hmul := congr_arg (fun z ↦ w⁻¹ * z) hcov
      rwa [inv_mul_cancel_left₀ hw_pos.ne', eq_comm] at hmul
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1K_pos.le,
      hcov', intervalIntegral.integral_of_le (div_nonneg hw_pos.le hK_pos.le),
      integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio,
      ← setIntegral_indicator measurableSet_Iio]
    have hdiv_pull : (w⁻¹ * ∫ x in Ioi (0 : ℝ),
        (Iio (w / K)).indicator (fun t ↦ g (w⁻¹ * t)) x) / (w ^ (-α) * h w⁻¹) =
        (w⁻¹ / (w ^ (-α) * h w⁻¹)) *
          ∫ x in Ioi (0 : ℝ), (Iio (w / K)).indicator (fun t ↦ g (w⁻¹ * t)) x := by ring
    rw [hdiv_pull, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    by_cases hlt : u < w / K
    · simp only [laplaceBetaMainIntegrand, hlt, ↓reduceIte, indicator_of_mem (mem_Iio.mpr hlt), g]
      rw [Real.mul_rpow (inv_nonneg.mpr hw_pos.le) hu_pos.le,
        Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, neg_sub]
      have hexp_eq : -(w⁻¹ * u) * w = -u := by field_simp [hw_pos.ne']
      have hsub_eq : 1 - w⁻¹ * u = 1 - u / w := by field_simp [hw_pos.ne']
      have hinv_eq : w⁻¹ * u = (w / u)⁻¹ := by field_simp [hw_pos.ne', hu_pos.ne']
      rw [hexp_eq, hsub_eq, hinv_eq]
      have hw_pow : w⁻¹ / (w ^ (-α) * h w⁻¹) * w ^ (1 - α) = (h w⁻¹)⁻¹ := by
        have hwinv : w⁻¹ = w ^ (-1 : ℝ) := (Real.rpow_neg_one w).symm
        calc w⁻¹ / (w ^ (-α) * h w⁻¹) * w ^ (1 - α)
            = (w ^ (-1 : ℝ) * w ^ (1 - α) / w ^ (-α)) * (h w⁻¹)⁻¹ := by
              rw [← hwinv]; ring
          _ = (w ^ ((-1 : ℝ) + (1 - α) - (-α))) * (h w⁻¹)⁻¹ := by
              rw [← Real.rpow_add hw_pos, ← Real.rpow_sub hw_pos]
          _ = (h w⁻¹)⁻¹ := by
              have hexp0 : (-1 : ℝ) + (1 - α) - (-α) = 0 := by ring
              rw [hexp0, Real.rpow_zero, one_mul]
      calc w⁻¹ / (w ^ (-α) * h w⁻¹) *
            (w ^ (1 - α) * u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) * h (w / u)⁻¹)
          = (w⁻¹ / (w ^ (-α) * h w⁻¹) * w ^ (1 - α)) *
              (u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) * h (w / u)⁻¹) := by ring
        _ = (h w⁻¹)⁻¹ *
              (u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) * h (w / u)⁻¹) := by
              rw [hw_pow]
        _ = u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) * (h (w / u)⁻¹ / h w⁻¹) := by
              ring
    · simp [laplaceBetaMainIntegrand, hlt, indicator_of_notMem]
  · rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hw_pos.le, neg_neg]
    ring

private lemma one_sub_rpow_le_max {s p : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    (1 - s) ^ p ≤ max 1 ((1 / 2 : ℝ) ^ p) := by
  have h1s_pos : 0 < 1 - s := by linarith
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_one h1s_pos.le (by linarith) hp).trans (le_max_left _ _)
  · have h_anti : (1 - s) ^ p ≤ (1 / 2 : ℝ) ^ p := by
      rw [← neg_neg p, Real.rpow_neg h1s_pos.le, Real.rpow_neg hhalf_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hhalf_pos (-p))
        (Real.rpow_le_rpow hhalf_pos.le (by linarith) (neg_nonneg.mpr hp))
    exact h_anti.trans (le_max_right _ _)

private lemma tendsto_laplaceBeta_main {h : ℝ → ℝ} {α b T : ℝ}
    (hα : 0 < α) (hmeas : Measurable h)
    (hL_top : IsSlowlyVarying (fun x ↦ h x⁻¹))
    (hpos : ∀ x ≥ T, 0 < h x⁻¹)
    (hpot : ∀ x ≥ T, ∀ y ≥ T, h y⁻¹ / h x⁻¹ ≤
      2 * max ((y / x) ^ (α / 2)) ((y / x) ^ (-(α / 2)))) :
    Tendsto (fun w ↦ ∫ u in Ioi (0 : ℝ), laplaceBetaMainIntegrand h α b (max T 2) w u)
      atTop (𝓝 (Real.Gamma α)) := by
  let K : ℝ := max T 2
  have hK_ge_T : T ≤ K := le_max_left T 2
  have hK_ge_two : 2 ≤ K := le_max_right T 2
  have hK_pos : 0 < K := zero_lt_two.trans_le hK_ge_two
  let C_b : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - 1))
  have hCb_pos : 0 < C_b := zero_lt_one.trans_le (le_max_left _ _)
  let dom : ℝ → ℝ := fun u ↦
    (2 * C_b) * (u ^ (α / 2 - 1) * Real.exp (-u) + u ^ (3 * α / 2 - 1) * Real.exp (-u))
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (α / 2 - 1) * Real.exp (-u)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := α / 2 - 1)
        (by linarith) zero_lt_one
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (3 * α / 2 - 1) * Real.exp (-u)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 3 * α / 2 - 1)
        (by linarith) zero_lt_one
    exact (h1.add h2).const_mul (2 * C_b)
  have h_meas : ∀ᶠ w in atTop, AEStronglyMeasurable
      (laplaceBetaMainIntegrand h α b K w) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Eventually.of_forall fun w ↦ ?_
    have hm : Measurable (laplaceBetaMainIntegrand h α b K w) := by
      refine Measurable.ite measurableSet_Iio ?_ measurable_const
      refine ((((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp measurable_id.neg)).mul
        ((measurable_const.sub (measurable_id.div_const w)).pow_const _)).mul ?_)
      exact ((hmeas.comp ((measurable_const.div measurable_id).inv)).div_const _)
    exact hm.aestronglyMeasurable
  have h_bound : ∀ᶠ w in atTop, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖laplaceBetaMainIntegrand h α b K w u‖ ≤ dom u := by
    filter_upwards [eventually_ge_atTop K] with w hw_ge_K
    have hw_ge_T : T ≤ w := hK_ge_T.trans hw_ge_K
    have hw_pos : 0 < w := hK_pos.trans_le hw_ge_K
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    by_cases hlt : u < w / K
    · simp only [laplaceBetaMainIntegrand, hlt, ↓reduceIte]
      have hwu_ge_K : K ≤ w / u := (le_div_iff₀ hu_pos).mpr (by
        have := (lt_div_iff₀ hK_pos).mp hlt
        linarith)
      have hwu_ge_T : T ≤ w / u := hK_ge_T.trans hwu_ge_K
      have hpot_u := hpot w hw_ge_T (w / u) hwu_ge_T
      have hratio_eq : (w / u) / w = u⁻¹ := by field_simp [hw_pos.ne', hu_pos.ne']
      rw [hratio_eq] at hpot_u
      have hmax_le : max ((u⁻¹) ^ (α / 2)) ((u⁻¹) ^ (-(α / 2))) ≤
          u ^ (-(α / 2)) + u ^ (α / 2) := by
        rw [Real.inv_rpow hu_pos.le, Real.inv_rpow hu_pos.le,
          ← Real.rpow_neg hu_pos.le, ← Real.rpow_neg hu_pos.le, neg_neg]
        exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hu_pos.le _))
          (le_add_of_nonneg_left (Real.rpow_nonneg hu_pos.le _))
      have huw_le_half : u / w ≤ 1 / 2 := by
        have huw_lt : u / w < 1 / K := by
          rw [div_lt_div_iff₀ hw_pos hK_pos]
          have := (lt_div_iff₀ hK_pos).mp hlt
          linarith
        exact huw_lt.le.trans (one_div_le_one_div_of_le zero_lt_two hK_ge_two)
      have h1uw_pos : 0 < 1 - u / w := by linarith
      have hb_le : (1 - u / w) ^ (b - 1) ≤ C_b :=
        one_sub_rpow_le_max (div_nonneg hu_pos.le hw_pos.le) huw_le_half
      have hratio_pos : 0 < h (w / u)⁻¹ / h w⁻¹ :=
        div_pos (hpos (w / u) hwu_ge_T) (hpos w hw_ge_T)
      have h_nonneg : 0 ≤ u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) *
          (h (w / u)⁻¹ / h w⁻¹) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
          (Real.exp_pos _).le) (Real.rpow_nonneg h1uw_pos.le _)) hratio_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
      have hpot_sum : h (w / u)⁻¹ / h w⁻¹ ≤ 2 * (u ^ (-(α / 2)) + u ^ (α / 2)) :=
        hpot_u.trans (mul_le_mul_of_nonneg_left hmax_le zero_le_two)
      have hr1 : u ^ (α - 1) * u ^ (-(α / 2)) = u ^ (α / 2 - 1) := by
        rw [← Real.rpow_add hu_pos]
        congr 1; ring
      have hr2 : u ^ (α - 1) * u ^ (α / 2) = u ^ (3 * α / 2 - 1) := by
        rw [← Real.rpow_add hu_pos]
        congr 1; ring
      calc u ^ (α - 1) * Real.exp (-u) * (1 - u / w) ^ (b - 1) * (h (w / u)⁻¹ / h w⁻¹)
          ≤ u ^ (α - 1) * Real.exp (-u) * C_b * (2 * (u ^ (-(α / 2)) + u ^ (α / 2))) := by
            gcongr
        _ = (2 * C_b) * ((u ^ (α - 1) * u ^ (-(α / 2))) * Real.exp (-u) +
              (u ^ (α - 1) * u ^ (α / 2)) * Real.exp (-u)) := by ring
        _ = dom u := by rw [hr1, hr2]
    · simp only [laplaceBetaMainIntegrand, hlt, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le)
          (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le))
  have h_ptwise : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun w ↦ laplaceBetaMainIntegrand h α b K w u) atTop
        (𝓝 (Real.exp (-u) * u ^ (α - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have h1uw_lim : Tendsto (fun w : ℝ ↦ (1 - u / w) ^ (b - 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun w : ℝ ↦ 1 - u / w) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at hsub
      simpa using hsub.rpow_const (p := b - 1) (Or.inl one_ne_zero)
    have hL_lim : Tendsto (fun w : ℝ ↦ h (w / u)⁻¹ / h w⁻¹) atTop (𝓝 1) := by
      simpa only [div_eq_inv_mul] using hL_top.tendsto_div (inv_pos.mpr hu_pos)
    have hprod := ((tendsto_const_nhds (x := u ^ (α - 1) * Real.exp (-u))).mul h1uw_lim).mul hL_lim
    rw [mul_one, mul_one] at hprod
    rw [mul_comm (Real.exp (-u)) (u ^ (α - 1))]
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (u * K)] with w hw
    have hlt : u < w / K := (lt_div_iff₀ hK_pos).mpr hw
    simp only [laplaceBetaMainIntegrand, hlt, ↓reduceIte]
  have hdct := tendsto_integral_filter_of_dominated_convergence dom h_meas h_bound hdom_int h_ptwise
  rwa [← Real.Gamma_eq_integral hα] at hdct

private lemma tendsto_laplaceBeta_tail {h : ℝ → ℝ} {α b T : ℝ}
    (hpos : ∀ x ≥ T, 0 < h x⁻¹)
    (hpot : ∀ x ≥ T, ∀ y ≥ T, h y⁻¹ / h x⁻¹ ≤
      2 * max ((y / x) ^ (1 : ℝ)) ((y / x) ^ (-1 : ℝ)))
    (hint : IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun w ↦ (w ^ α / h w⁻¹) *
      ∫ κ in Ico (1 / max T 2) 1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ)
      atTop (𝓝 0) := by
  let K : ℝ := max T 2
  have hK_ge_T : T ≤ K := le_max_left T 2
  have hK_ge_two : 2 ≤ K := le_max_right T 2
  have hK_pos : 0 < K := zero_lt_two.trans_le hK_ge_two
  have h1K_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
  have h_sub_Ico : Ico (1 / K) 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨h1K_pos.trans_le hx.1, hx.2⟩
  let I_tail : ℝ := ∫ κ in Ico (1 / K) 1, κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|
  have hL_low : ∀ w ≥ K, h K⁻¹ / (2 * (w / K)) ≤ h w⁻¹ := by
    intro w hw
    have hw_ge_T : T ≤ w := hK_ge_T.trans hw
    have hw_pos : 0 < w := hK_pos.trans_le hw
    have hpot_K := hpot w hw_ge_T K hK_ge_T
    have hKw_pos : 0 < K / w := div_pos hK_pos hw_pos
    have hKw_le : K / w ≤ 1 := (div_le_one hw_pos).mpr hw
    rw [max_rpow_eq_of_le_one hKw_pos hKw_le zero_lt_one,
      Real.rpow_neg_one, inv_div] at hpot_K
    have hLw_pos : 0 < h w⁻¹ := hpos w hw_ge_T
    rw [div_le_iff₀ (mul_pos two_pos (div_pos hw_pos hK_pos))]
    have h1 := (div_le_iff₀ hLw_pos).mp hpot_K
    linarith
  have h_decay : Tendsto (fun w : ℝ ↦
      (2 * I_tail / (K * h K⁻¹)) * (w ^ (α + 1) * Real.exp (-(w / K)))) atTop (𝓝 0) := by
    have hexp_div : Tendsto (fun y : ℝ ↦ (K * y) ^ (α + 1) / Real.exp y) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ K ^ (α + 1) * (Real.exp y / y ^ (α + 1))⁻¹)
          atTop (𝓝 (K ^ (α + 1) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_exp_div_rpow_atTop (α + 1)))
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [Real.mul_rpow hK_pos.le hy.le, inv_div, mul_div_assoc]
    have hcomp := hexp_div.comp (tendsto_id.atTop_div_const hK_pos)
    have hmul := (tendsto_const_nhds (x := 2 * I_tail / (K * h K⁻¹))).mul hcomp
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w _
    dsimp only [Function.comp_def, id_eq]
    rw [mul_div_cancel₀ w hK_pos.ne', Real.exp_neg]
    ring
  refine squeeze_zero_norm' ?_ h_decay
  filter_upwards [eventually_ge_atTop K] with w hw
  have hw_ge_T : T ≤ w := hK_ge_T.trans hw
  have hw_pos : 0 < w := hK_pos.trans_le hw
  have hLw_pos : 0 < h w⁻¹ := hpos w hw_ge_T
  have hLK_pos : 0 < h K⁻¹ := hpos K hK_ge_T
  have h_int_bound : ‖∫ κ in Ico (1 / K) 1,
      κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ‖ ≤
      Real.exp (-(w / K)) * I_tail := by
    have hdom_tail : IntegrableOn
        (fun κ ↦ Real.exp (-(w / K)) * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|))
        (Ico (1 / K) 1) :=
      (hint.mono_set h_sub_Ico).const_mul _
    refine (norm_integral_le_of_norm_le hdom_tail ?_).trans_eq (integral_const_mul _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ico] with κ hκ
    have hκ_pos : 0 < κ := h1K_pos.trans_le hκ.1
    have h1κ_nonneg : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2.le
    have hexp_le : Real.exp (-κ * w) ≤ Real.exp (-(w / K)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : w / K ≤ κ * w := by
        calc w / K = (1 / K) * w := by ring
          _ ≤ κ * w := mul_le_mul_of_nonneg_right hκ.1 hw_pos.le
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hκ_pos.le _),
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg h1κ_nonneg _)]
    calc κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * |h κ|
        ≤ κ ^ (α - 1) * Real.exp (-(w / K)) * (1 - κ) ^ (b - 1) * |h κ| := by gcongr
      _ = Real.exp (-(w / K)) * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|) := by ring
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hw_pos.le α) hLw_pos.le)]
  have h_inv_le : 1 / h w⁻¹ ≤ 2 * w / (K * h K⁻¹) := by
    have hlow := hL_low w hw
    have hpos_lhs : 0 < h K⁻¹ / (2 * (w / K)) :=
      div_pos hLK_pos (mul_pos two_pos (div_pos hw_pos hK_pos))
    have hstep := one_div_le_one_div_of_le hpos_lhs hlow
    refine hstep.trans_eq ?_
    field_simp [hLK_pos.ne', hK_pos.ne']
  calc (w ^ α / h w⁻¹) * ‖∫ κ in Ico (1 / K) 1,
        κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ‖
      ≤ (w ^ α * (2 * w / (K * h K⁻¹))) * (Real.exp (-(w / K)) * I_tail) := by
        rw [div_eq_mul_one_div (w ^ α)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left h_inv_le (Real.rpow_nonneg hw_pos.le α))
          h_int_bound (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hw_pos.le α) (by positivity))
    _ = (2 * I_tail / (K * h K⁻¹)) * ((w ^ α * w) * Real.exp (-(w / K))) := by ring
    _ = (2 * I_tail / (K * h K⁻¹)) * (w ^ (α + 1) * Real.exp (-(w / K))) := by
        rw [Real.rpow_add_one hw_pos.ne']

/-- Abelian asymptotic for Laplace-type weighted beta integrals:
if $\alpha > 0$, $b \in \mathbb{R}$, $h$ is Borel measurable and slowly varying at $0^+$, and
$\kappa \mapsto \kappa^{\alpha - 1} (1 - \kappa)^{b - 1} |h(\kappa)|$ is integrable on $(0, 1)$,
then
$$\lim_{w \to +\infty}
  \frac{\int_0^1 \kappa^{\alpha - 1} \mathrm{e}^{-\kappa w} (1 - \kappa)^{b - 1} h(\kappa)\,d\kappa}
       {w^{-\alpha} h(w^{-1})} = \Gamma(\alpha).$$ -/
theorem IsSlowlyVaryingAtZero.tendsto_integral_rpow_exp_mul {h : ℝ → ℝ} {α b : ℝ}
    (hα : 0 < α) (hmeas : Measurable h) (hL : IsSlowlyVaryingAtZero h)
    (hint : IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun w ↦
      (∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ) /
        (w ^ (-α) * h w⁻¹))
      atTop (𝓝 (Real.Gamma α)) := by
  have hL_top : IsSlowlyVarying (fun x ↦ h x⁻¹) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL
  obtain ⟨T₁, _, hpos₁, hpot₁⟩ :=
    hL_top.exists_potter_bound (hmeas.comp measurable_inv) one_lt_two (half_pos hα)
  obtain ⟨T₂, _, _, hpot₂⟩ :=
    hL_top.exists_potter_bound (hmeas.comp measurable_inv) one_lt_two zero_lt_one
  let T : ℝ := max T₁ T₂
  have hpos : ∀ x ≥ T, 0 < h x⁻¹ := fun x hx ↦ hpos₁ x ((le_max_left _ _).trans hx)
  have hpot_α : ∀ x ≥ T, ∀ y ≥ T, h y⁻¹ / h x⁻¹ ≤
      2 * max ((y / x) ^ (α / 2)) ((y / x) ^ (-(α / 2))) :=
    fun x hx y hy ↦ hpot₁ x ((le_max_left _ _).trans hx) y ((le_max_left _ _).trans hy)
  have hpot_1 : ∀ x ≥ T, ∀ y ≥ T, h y⁻¹ / h x⁻¹ ≤
      2 * max ((y / x) ^ (1 : ℝ)) ((y / x) ^ (-1 : ℝ)) :=
    fun x hx y hy ↦ hpot₂ x ((le_max_right _ _).trans hx) y ((le_max_right _ _).trans hy)
  have hmain := tendsto_laplaceBeta_main (b := b) hα hmeas hL_top hpos hpot_α
  have htail := tendsto_laplaceBeta_tail hpos hpot_1 hint
  have hsum := hmain.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  let K : ℝ := max T 2
  have hK_gt_one : 1 < K := one_lt_two.trans_le (le_max_right T 2)
  filter_upwards [eventually_ge_atTop K] with w hw
  exact (laplaceBeta_split hK_gt_one hw hmeas hint).symm

/-- Ratio asymptotic for Laplace-type weighted beta integrals: under the hypotheses of
`IsSlowlyVaryingAtZero.tendsto_integral_rpow_exp_mul`,
$$\lim_{w \to +\infty}
  \frac{w \int_0^1 \kappa^\alpha \mathrm{e}^{-\kappa w} (1 - \kappa)^{b - 1} h(\kappa)\,d\kappa}
       {\int_0^1 \kappa^{\alpha - 1} \mathrm{e}^{-\kappa w} (1 - \kappa)^{b - 1} h(\kappa)\,d\kappa}
  = \alpha.$$ -/
theorem IsSlowlyVaryingAtZero.tendsto_ratio_rpow_exp_mul {h : ℝ → ℝ} {α b : ℝ}
    (hα : 0 < α) (hmeas : Measurable h) (hL : IsSlowlyVaryingAtZero h)
    (hint : IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |h κ|) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun w ↦
      w * (∫ κ in (0 : ℝ)..1, κ ^ α * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ) /
        (∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ))
      atTop (𝓝 α) := by
  have hint_succ : IntegrableOn (fun κ ↦ κ ^ ((α + 1) - 1) * (1 - κ) ^ (b - 1) * |h κ|)
      (Ioo (0 : ℝ) 1) := by
    have hm : Measurable (fun κ ↦ κ ^ ((α + 1) - 1) * (1 - κ) ^ (b - 1) * |h κ|) :=
      ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
        hmeas.norm
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    have hκ_pos : 0 < κ := hκ.1
    have h1κ_nonneg : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2.le
    rw [add_sub_cancel_right, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ_pos.le _)
        (Real.rpow_nonneg h1κ_nonneg _)) (abs_nonneg _))]
    have hκ_le : κ ^ α ≤ κ ^ (α - 1) := by
      calc κ ^ α = κ ^ (α - 1) * κ ^ (1 : ℝ) := by
            rw [← Real.rpow_add hκ_pos]; congr 1; ring
        _ ≤ κ ^ (α - 1) * 1 := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left hκ.2.le (Real.rpow_nonneg hκ_pos.le _)
        _ = κ ^ (α - 1) := mul_one _
    gcongr
  have hden := hL.tendsto_integral_rpow_exp_mul hα hmeas hint
  have hnum := hL.tendsto_integral_rpow_exp_mul (by linarith : 0 < α + 1) hmeas hint_succ
  simp only [add_sub_cancel_right] at hnum
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hquot := hnum.div hden hG_pos.ne'
  rw [Real.Gamma_add_one hα.ne', mul_div_cancel_right₀ α hG_pos.ne'] at hquot
  have hL_top : IsSlowlyVarying (fun x ↦ h x⁻¹) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL_top.eventually_pos,
    hden.eventually_ne hG_pos.ne'] with w hw hhw _
  have hw_neg_α : w ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hw (-α)).ne'
  have hw_neg_α1 : w ^ (-(α + 1)) = w⁻¹ * w ^ (-α) := by
    rw [neg_add, Real.rpow_add hw, Real.rpow_neg_one, mul_comm]
  let Num : ℝ := ∫ κ in (0 : ℝ)..1, κ ^ α * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ
  let Den : ℝ := ∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * h κ
  change (Num / (w ^ (-(α + 1)) * h w⁻¹)) / (Den / (w ^ (-α) * h w⁻¹)) = w * Num / Den
  rw [hw_neg_α1]
  field_simp [hw.ne', hw_neg_α, hhw.ne']

end Asymptotics
