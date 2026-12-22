module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality
This module proves the distribution-free Dvoretzky–Kiefer–Wolfowitz–Massart inequality with
Massart's optimal constant $2$: for any Borel probability measure $\mu$ on $\mathbb{R}$, any
nonempty finite index set $\kappa$ of cardinality $n = |\kappa|$, any family of independent
$\mu$-distributed real random variables $(X_i)_{i \in \kappa}$, and every $\varepsilon \ge 0$,
$$
  \mathbb{P}\!\left(
    \varepsilon \le \mathrm{kolmogorovSmirnovDist}\!\left(\hat{P}_{X(\cdot)}, \mu\right)
  \right)
  \le 2 \exp\!\left(-2 n \varepsilon^2\right).
$$

## Proof overview
1. **Analytic martingale tilt**: for every $\varepsilon \in (0, 1)$, an intermediate-value root
   $s_0 \in ((1 - \varepsilon)/2, \min(1/2, 1 - \varepsilon))$ yields $c = \varepsilon /
   (1 - \varepsilon - s_0) > 0$ such that
   $(s + \varepsilon)\log(1 + c/s) - \log(1 + c) \ge 2\varepsilon^2$ for all
   $s \in (0, 1 - \varepsilon]$, via Bernoulli Pinsker at $s_0$ and concavity past the unique
   inflection point.
2. **One-sided uniform exponential martingale**: for i.i.d. $\mathrm{Unif}(0, 1)$ variables
   $U_1, \dots, U_n$, at the finite hitting grid $t_j = \varepsilon + j / n < 1$, the product
   martingale $M_j = (1 + c)^{-n} \prod_r (1 + c / (1 - t_j))^{\mathbf{1}_{U_r \ge t_j}}$
   satisfies $\mathbb{E}[M_m \mathbf{1}_{E_j}] = \mathbb{E}[M_j \mathbf{1}_{E_j}]$ on the
   first-crossing partition $(E_j)$ by coordinatewise product factorization, giving
   $\mathbb{P}(\sup_{t \in [0, 1]} (t - \hat{F}_n(t)) \ge \varepsilon) \le e^{-2 n \varepsilon^2}$.
3. **Quantile coupling and symmetry**: `MeasureTheory.Measure.measurePreserving_quantile` and
   `MeasureTheory.Measure.quantile_le_iff` transfer arbitrary probability measures $\mu$ (including
   measures with atoms) to i.i.d. $\mathrm{Unif}(0, 1)$, and the reflection $u \mapsto 1 - u$
   gives both one-sided `sSup` tail bounds and doubles to Massart's tight two-sided constant $2$.

## Main declarations
- `ProbabilityTheory.measureReal_sup_sub_empiricalCdf_ge_le`: one-sided uniform DKW–Massart bound
  $\mathbb{P}(\sup_{t \in [0, 1]} (t - \hat{F}_n(t)) \ge \varepsilon) \le \exp(-2 n \varepsilon^2)$.
- `ProbabilityTheory.dvoretzkyKieferWolfowitz_massart`: Massart's tight two-sided
  Dvoretzky–Kiefer–Wolfowitz inequality for arbitrary Borel probability measures on $\mathbb{R}$.
- `ProbabilityTheory.dkwRadius`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le`:
  calibrated DKW confidence radius $\sqrt{\log(2/\delta) / (2 n)}$.
- `PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le`:
  one-sided strict and non-strict `sSup` DKW–Massart bounds for arbitrary Borel probability laws.
- `PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_le`,
  `PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le`:
  two-sided strict/non-strict and product-measure DKW–Massart bounds.

## References

* Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu, Chen-Fu Chen, et al.,
  *HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
  Predictions*, arXiv:2506.06409 (2025) (source licensed under CC BY 4.0). -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Part 1: Analytic tilt inequality for the empirical product martingale -/

section AnalyticTilt

private lemma two_mul_lt_log_one_add_div_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x < Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hnum : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have hq : HasDerivAt (fun u ↦ (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t := by
      convert hnum.div hden h2.ne' using 1; ring
    have hlog := hq.log (div_pos h1 h2).ne'
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    convert hlog.sub hlin using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  have hmono : StrictMonoOn g (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
    have ht0 : 0 < t := ht.1
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    positivity
  have hlt := hmono (left_mem_Icc.mpr hx0.le) (right_mem_Icc.mpr hx0.le) hx0
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hlt; dsimp only [g] at hlt; linarith

private lemma two_mul_log_lt_four_mul_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * Real.log ((1 + x) / (1 - x)) < 4 * x / (1 - x ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ 4 * t / (1 - t ^ 2) - 2 * Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt g (8 * t ^ 2 / (1 - t ^ 2) ^ 2) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hr : HasDerivAt (fun u ↦ 4 * u / (1 - u ^ 2))
        ((4 * (1 - t ^ 2) + 8 * t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
      have hden : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
      convert hnum.div hden hsq.ne' using 1; ring
    have hnum1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hden1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have hq : HasDerivAt (fun u ↦ (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t := by
      convert hnum1.div hden1 h2.ne' using 1; ring
    convert hr.sub ((hq.log (div_pos h1 h2).ne').const_mul 2) using 1
    field_simp; ring
  have hmono : StrictMonoOn g (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
    have ht0 : 0 < t := ht.1
    have hsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    positivity
  have hlt := hmono (left_mem_Icc.mpr hx0.le) (right_mem_Icc.mpr hx0.le) hx0
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hlt; dsimp only [g] at hlt; linarith

private lemma bernoulli_pinsker {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    2 * (q - p) ^ 2 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  let φ : ℝ → ℝ := fun x ↦
    x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) - 2 * (x - p) ^ 2
  let φ' : ℝ → ℝ := fun x ↦
    Real.log (x / p) - Real.log ((1 - x) / (1 - p)) - 4 * (x - p)
  have hlog1 : ∀ x, 0 < x → HasDerivAt (fun u ↦ Real.log (u / p)) x⁻¹ x := fun x hx0 ↦ by
    have hd : HasDerivAt (fun u ↦ u / p) (1 / p) x := (hasDerivAt_id x).div_const p
    convert hd.log (div_pos hx0 hp0).ne' using 1
    field_simp
  have hlog2 : ∀ x, x < 1 → HasDerivAt (fun u ↦ Real.log ((1 - u) / (1 - p))) (-(1 - x)⁻¹) x := by
    intro x hx1
    have hp1 : 0 < 1 - p := by linarith
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := (hasDerivAt_id x).const_sub 1
    have hd : HasDerivAt (fun u ↦ (1 - u) / (1 - p)) (-1 / (1 - p)) x := hsub.div_const (1 - p)
    convert hd.log (div_pos (sub_pos.mpr hx1) hp1).ne' using 1
    field_simp
  have hφ : ∀ x ∈ Icc p q, HasDerivAt φ (φ' x) x := fun x hx ↦ by
    have hx0 : 0 < x := hp0.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hq1
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun u ↦ u * Real.log (u / p)) (Real.log (x / p) + 1) x := by
      convert hid.mul (hlog1 x hx0) using 1
      field_simp
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun u ↦ (1 - u) * Real.log ((1 - u) / (1 - p)))
        (-Real.log ((1 - x) / (1 - p)) - 1) x := by
      convert hsub.mul (hlog2 x hx1) using 1
      have : 1 - x ≠ 0 := by linarith
      field_simp; ring
    have h3 : HasDerivAt (fun u ↦ 2 * (u - p) ^ 2) (4 * (x - p)) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ u - p) 1 x := (hasDerivAt_id x).sub_const p
      convert (hlin.pow 2).const_mul 2 using 1
      ring
    convert (h1.add h2).sub h3 using 1; dsimp only [φ']; ring
  have hφ' : ∀ x ∈ Icc p q, HasDerivAt φ' ((1 - 2 * x) ^ 2 / (x * (1 - x))) x := fun x hx ↦ by
    have hx0 : 0 < x := hp0.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hq1
    have h3 : HasDerivAt (fun u ↦ 4 * (u - p)) 4 x := by
      simpa using ((hasDerivAt_id x).sub_const p).const_mul 4
    convert ((hlog1 x hx0).sub (hlog2 x hx1)).sub h3 using 1
    have : 1 - x ≠ 0 := by linarith
    field_simp; ring
  have hφ'_mono : MonotoneOn φ' (Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun x hx ↦ (hφ' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hφ' x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hφ' x (Ioo_subset_Icc_self hx)).deriv]
    have hx0 : 0 < x := hp0.trans hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2, hq1]
    positivity
  have hφ'_p : φ' p = 0 := by
    have hp1 : 0 < 1 - p := by linarith
    simp [φ', div_self hp0.ne', div_self hp1.ne']
  have hφ_mono : MonotoneOn φ (Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hφ x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hφ x (Ioo_subset_Icc_self hx)).deriv]
    linarith [hφ'_mono (left_mem_Icc.mpr hpq.le) (Ioo_subset_Icc_self hx) hx.1.le, hφ'_p]
  have hφ_p : φ p = 0 := by
    have hp1 : 0 < 1 - p := by linarith
    simp [φ, div_self hp0.ne', div_self hp1.ne']
  have hle := hφ_mono (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le) hpq.le
  rw [hφ_p] at hle; dsimp only [φ] at hle; linarith

/-- Existence of the optimal martingale tilt parameter `c > 0` for Massart's DKW inequality:
for every `ε ∈ (0, 1)`, there exists `c > 0` such that
`2 * ε ^ 2 ≤ (s + ε) * log (1 + c / s) - log (1 + c)` for every `s ∈ (0, 1 - ε]`. -/
private lemma exists_dkw_martingale_tilt_aux {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → s ≤ 1 - ε →
      2 * ε ^ 2 ≤ (s + ε) * Real.log (1 + c / s) - Real.log (1 + c) := by
  let h : ℝ → ℝ := fun s ↦
    Real.log (((s + ε) * (1 - s)) / (s * (1 - s - ε))) - ε / (s * (1 - s))
  have hcont_h : ContinuousOn h (Ioo 0 (1 - ε)) := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s - ε := by linarith [hs.2]
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hse : 0 < s + ε := by linarith
    have hrat : ContinuousAt (fun u ↦ ((u + ε) * (1 - u)) / (u * (1 - u - ε))) s :=
      (((continuousAt_id.add continuousAt_const).mul
        (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_id.mul ((continuousAt_const.sub continuousAt_id).sub continuousAt_const))
        (mul_pos hs0 hs1).ne')
    exact ((hrat.log (div_pos (mul_pos hse h1s) (mul_pos hs0 hs1)).ne').sub
      (continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_pos hs0 h1s).ne')).continuousWithinAt
  have hleft : h ((1 - ε) / 2) < 0 := by
    have h1me : 1 - ε ≠ 0 := by linarith
    have h1pe : 1 + ε ≠ 0 := by linarith
    have harg : (((1 - ε) / 2 + ε) * (1 - (1 - ε) / 2)) /
        ((1 - ε) / 2 * (1 - (1 - ε) / 2 - ε)) = ((1 + ε) / (1 - ε)) ^ 2 := by
      have : 1 - (1 - ε) / 2 - ε = (1 - ε) / 2 := by ring
      have h2 : (1 - ε) / 2 + ε = (1 + ε) / 2 := by ring
      have h3 : 1 - (1 - ε) / 2 = (1 + ε) / 2 := by ring
      rw [this, h2, h3]; field_simp
    have hden : ε / ((1 - ε) / 2 * (1 - (1 - ε) / 2)) = 4 * ε / (1 - ε ^ 2) := by
      have h1 : 1 - (1 - ε) / 2 = (1 + ε) / 2 := by ring
      have hsq : 1 - ε ^ 2 = (1 - ε) * (1 + ε) := by ring
      rw [h1, hsq]; field_simp; ring
    dsimp only [h]; rw [harg, Real.log_pow, hden]; push_cast
    linarith [two_mul_log_lt_four_mul_div hε0 hε1]
  have hs0_ex : ∃ s₀ : ℝ, (1 - ε) / 2 < s₀ ∧ s₀ < 1 / 2 ∧ s₀ < 1 - ε ∧ h s₀ = 0 := by
    by_cases hhalf : ε < 1 / 2
    · have hright : 0 < h (1 / 2) := by
        have harg : ((1 / 2 + ε) * (1 - 1 / 2)) / (1 / 2 * (1 - 1 / 2 - ε)) =
            (1 + 2 * ε) / (1 - 2 * ε) := by
          have h12 : 1 - 2 * ε ≠ 0 := by linarith
          have ha : 1 / 2 + ε = (1 + 2 * ε) / 2 := by ring
          have hc : 1 - 1 / 2 - ε = (1 - 2 * ε) / 2 := by ring
          have hb : 1 - (1 : ℝ) / 2 = 1 / 2 := by ring
          rw [hc, ha, hb]; field_simp
        dsimp only [h]; rw [harg, show ε / (1 / 2 * (1 - 1 / 2)) = 4 * ε by ring]
        linarith [two_mul_lt_log_one_add_div_one_sub (by linarith : 0 < 2 * ε)
          (by linarith : 2 * ε < 1)]
      obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Ioo (by linarith : (1 - ε) / 2 ≤ 1 / 2)
        (hcont_h.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) ⟨hleft, hright⟩
      exact ⟨s₀, hs₀_mem.1, hs₀_mem.2, by linarith [hs₀_mem.2], hs₀_eq⟩
    · push Not at hhalf
      have h1e : 0 < 1 - ε := by linarith
      let M : ℝ := 4 / (1 - ε)
      let δ : ℝ := min ((1 - ε) / 4) ((1 - ε) * Real.exp (-M))
      have hδ0 : 0 < δ := lt_min (by linarith) (mul_pos h1e (Real.exp_pos _))
      have hδ_lt : δ < (1 - ε) / 2 := (min_le_left _ _).trans_lt (by linarith)
      let s₁ : ℝ := 1 - ε - δ
      have hs₁_gt : (1 - ε) / 2 < s₁ := by dsimp only [s₁]; linarith
      have hs₁_lt : s₁ < 1 - ε := by dsimp only [s₁]; linarith
      have hright : 0 < h s₁ := by
        have hs₁0 : 0 < s₁ := by linarith
        have h1s₁ : 0 < 1 - s₁ := by linarith
        have hterm2 : ε / (s₁ * (1 - s₁)) ≤ 2 / (1 - ε) := by
          have hprod : (1 - ε) / 2 * ε ≤ s₁ * (1 - s₁) :=
            mul_le_mul hs₁_gt.le (by dsimp only [s₁]; linarith) hε0.le hs₁0.le
          rw [div_le_div_iff₀ (mul_pos hs₁0 h1s₁) h1e]; nlinarith
        have hratio : Real.exp M ≤ ((s₁ + ε) * (1 - s₁)) / (s₁ * (1 - s₁ - ε)) := by
          rw [show 1 - s₁ - ε = δ by dsimp only [s₁]; ring, le_div_iff₀ (mul_pos hs₁0 hδ0)]
          have h1 : Real.exp M * δ ≤ 1 - ε := by
            calc Real.exp M * δ
                ≤ Real.exp M * ((1 - ε) * Real.exp (-M)) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
              _ = (1 - ε) * (Real.exp M * Real.exp (-M)) := by ring
              _ = 1 - ε := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          have hmul1 : Real.exp M * (s₁ * δ) ≤ (1 - ε) * s₁ := by nlinarith
          have hmul2 : (1 - ε) * s₁ ≤ (s₁ + ε) * (1 - s₁) :=
            mul_le_mul (by dsimp only [s₁]; linarith) (by linarith) hs₁0.le (by linarith)
          exact hmul1.trans hmul2
        have hlog_ge : M ≤ Real.log (((s₁ + ε) * (1 - s₁)) / (s₁ * (1 - s₁ - ε))) := by
          rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos M) hratio
        have hM_gt : 2 / (1 - ε) < M := by dsimp only [M]; rw [div_lt_div_iff₀ h1e h1e]; linarith
        dsimp only [h]; linarith
      obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Ioo hs₁_gt.le
        (hcont_h.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt hs₁_lt⟩) ⟨hleft, hright⟩
      exact ⟨s₀, hs₀_mem.1, (hs₀_mem.2.trans hs₁_lt).trans_le (by linarith),
        hs₀_mem.2.trans hs₁_lt, hs₀_eq⟩
  obtain ⟨s₀, hs₀_lo, hs₀_half, hs₀_hi, hs₀_zero⟩ := hs0_ex
  have hs₀_pos : 0 < s₀ := by linarith
  have h1es₀ : 0 < 1 - ε - s₀ := by linarith
  have h1s₀ : 0 < 1 - s₀ := by linarith
  let c : ℝ := ε / (1 - ε - s₀)
  have hc0 : 0 < c := div_pos hε0 h1es₀
  have hc_gt : 2 * ε < c := by dsimp only [c]; rw [lt_div_iff₀ h1es₀]; nlinarith
  refine ⟨c, hc0, fun s hs0 hs1 ↦ ?_⟩
  let f : ℝ → ℝ := fun u ↦ (u + ε) * Real.log (1 + c / u) - Real.log (1 + c)
  let f' : ℝ → ℝ := fun u ↦ Real.log (1 + c / u) - c * (u + ε) / (u * (u + c))
  have hlog_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun x ↦ Real.log (1 + c / x)) (-c / (u * (u + c))) u := fun u hu ↦ by
    have huc : 0 < u + c := by linarith
    have hd : HasDerivAt (fun x ↦ 1 + c / x) (-c / u ^ 2) u := by
      convert ((hasDerivAt_inv hu.ne').const_mul c).const_add 1 using 1
      · ext x; simp [div_eq_mul_inv]
      · ring
    convert hd.log (by positivity : (1 + c / u) ≠ 0) using 1
    field_simp
  have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (f' u) u := fun u hu ↦ by
    have huc : 0 < u + c := by linarith
    have hlin : HasDerivAt (fun x : ℝ ↦ x + ε) 1 u := (hasDerivAt_id u).add_const ε
    convert (hlin.mul (hlog_deriv u hu)).sub_const (Real.log (1 + c)) using 1
    dsimp only [f']; ring
  have hf'_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt f' (c * (c * ε - (c - 2 * ε) * u) / (u ^ 2 * (u + c) ^ 2)) u := fun u hu ↦ by
    have huc : 0 < u + c := by linarith
    have hnum : HasDerivAt (fun x : ℝ ↦ c * (x + ε)) c u := by
      simpa using ((hasDerivAt_id u).add_const ε).const_mul c
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have hadd : HasDerivAt (fun x : ℝ ↦ x + c) 1 u := (hasDerivAt_id u).add_const c
    have hden : HasDerivAt (fun x ↦ x * (x + c)) (2 * u + c) u := by
      convert hid.mul hadd using 1; ring
    convert (hlog_deriv u hu).sub (hnum.div hden (mul_pos hu huc).ne') using 1
    field_simp; ring
  have hf'_s₀ : f' s₀ = 0 := by
    have harg1 : 1 + c / s₀ = ((s₀ + ε) * (1 - s₀)) / (s₀ * (1 - s₀ - ε)) := by
      dsimp only [c]; have : 1 - s₀ - ε ≠ 0 := by linarith
      field_simp; ring
    have harg2 : c * (s₀ + ε) / (s₀ * (s₀ + c)) = ε / (s₀ * (1 - s₀)) := by
      dsimp only [c]; have : s₀ + ε / (1 - ε - s₀) ≠ 0 := by positivity
      field_simp; ring
    dsimp only [f']; rw [harg1, harg2]; exact hs₀_zero
  have hf_s₀_ge : 2 * ε ^ 2 ≤ f s₀ := by
    have h1s₀e : 0 < 1 - s₀ - ε := by linarith
    have h1cu : 1 + c / s₀ = ((s₀ + ε) / s₀) * ((1 - s₀) / (1 - s₀ - ε)) := by
      dsimp only [c]; field_simp; ring
    have h1c : 1 + c = (1 - s₀) / (1 - s₀ - ε) := by dsimp only [c]; field_simp; ring
    have hf_eq : f s₀ = (s₀ + ε) * Real.log ((s₀ + ε) / s₀) +
        (1 - (s₀ + ε)) * Real.log ((1 - (s₀ + ε)) / (1 - s₀)) := by
      dsimp only [f]
      rw [h1cu, h1c, Real.log_mul (div_pos (by linarith) hs₀_pos).ne' (div_pos h1s₀ h1s₀e).ne']
      have hinv : Real.log ((1 - (s₀ + ε)) / (1 - s₀)) = -Real.log ((1 - s₀) / (1 - s₀ - ε)) := by
        rw [← Real.log_inv, inv_div]; congr 1; ring
      rw [hinv]; ring
    rw [hf_eq]
    simpa [add_sub_cancel_left] using
      bernoulli_pinsker hs₀_pos (by linarith : s₀ < s₀ + ε) (by linarith : s₀ + ε < 1)
  have hf_end_ge : 2 * ε ^ 2 ≤ f (1 - ε) := by
    have h1e : 0 < 1 - ε := by linarith
    have harg : (1 + c / (1 - ε)) / (1 + c) = 1 + ε ^ 2 / ((1 - ε) * (1 - s₀)) := by
      dsimp only [c]; have : 1 + ε / (1 - ε - s₀) ≠ 0 := by positivity
      field_simp; ring
    have hf_eq : f (1 - ε) = Real.log (1 + ε ^ 2 / ((1 - ε) * (1 - s₀))) := by
      dsimp only [f]
      rw [show 1 - ε + ε = 1 by ring, one_mul, ← Real.log_div (by positivity) (by positivity), harg]
    rw [hf_eq]
    have h1e2 : 0 < 1 - ε ^ 2 := by nlinarith
    have hdiv_gt : 2 * ε ^ 2 / (1 - ε ^ 2) ≤ ε ^ 2 / ((1 - ε) * (1 - s₀)) := by
      rw [div_le_div_iff₀ h1e2 (mul_pos h1e h1s₀)]
      have h1s₀_lt : 1 - s₀ < (1 + ε) / 2 := by linarith
      have hprod : 2 * ((1 - ε) * (1 - s₀)) ≤ 1 - ε ^ 2 := by nlinarith
      nlinarith [sq_nonneg ε]
    have hfrac_gt : (1 + ε ^ 2) / (1 - ε ^ 2) ≤ 1 + ε ^ 2 / ((1 - ε) * (1 - s₀)) := by
      have : (1 + ε ^ 2) / (1 - ε ^ 2) = 1 + 2 * ε ^ 2 / (1 - ε ^ 2) := by field_simp; ring
      linarith
    linarith [two_mul_lt_log_one_add_div_one_sub (sq_pos_of_pos hε0) (by nlinarith : ε ^ 2 < 1),
      Real.log_le_log (div_pos (by positivity) h1e2) hfrac_gt]
  let sInf : ℝ := c * ε / (c - 2 * ε)
  have hsInf_gt : s₀ < sInf := by
    dsimp only [sInf]; rw [lt_div_iff₀ (sub_pos.mpr hc_gt)]
    have hident : c * ε - (c - 2 * ε) * s₀ = ε * (ε + s₀) * (1 - 2 * s₀) / (1 - ε - s₀) := by
      dsimp only [c]; field_simp; ring
    have hpos : 0 < c * ε - (c - 2 * ε) * s₀ := by
      rw [hident]; have : 0 < 1 - 2 * s₀ := by linarith
      positivity
    linarith
  have hf_ge_s₀_of_le_sInf : ∀ u : ℝ, 0 < u → u ≤ sInf → f s₀ ≤ f u := fun u hu huInf ↦ by
    have hf'_mono_on : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ sInf → f' a ≤ f' b := fun a b ha hab hb ↦ by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun x hx ↦ (hf'_deriv x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hf'_deriv x (ha.trans hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      rw [interior_Icc] at hx; rw [(hf'_deriv x (ha.trans hx.1)).deriv]
      have hx0 : 0 < x := ha.trans hx.1
      have hxc : 0 < x + c := by linarith
      have hnum : 0 ≤ c * ε - (c - 2 * ε) * x := by
        have := (le_div_iff₀ (sub_pos.mpr hc_gt)).mp (hx.2.le.trans hb); linarith
      positivity
    rcases le_total u s₀ with hu_le | hs₀_le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc u s₀)
        (fun x hx ↦ (hf_deriv x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hf_deriv x (hu.trans hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) (left_mem_Icc.mpr hu_le) (right_mem_Icc.mpr hu_le) hu_le
      rw [interior_Icc] at hx; rw [(hf_deriv x (hu.trans hx.1)).deriv]
      linarith [hf'_mono_on x s₀ (hu.trans hx.1) hx.2.le hsInf_gt.le, hf'_s₀]
    · refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ u)
        (fun x hx ↦ (hf_deriv x (hs₀_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hf_deriv x (hs₀_pos.trans hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) (left_mem_Icc.mpr hs₀_le) (right_mem_Icc.mpr hs₀_le) hs₀_le
      rw [interior_Icc] at hx; rw [(hf_deriv x (hs₀_pos.trans hx.1)).deriv]
      linarith [hf'_mono_on s₀ x hs₀_pos hx.1.le (hx.2.le.trans huInf), hf'_s₀]
  by_cases hs_le : s ≤ sInf
  · exact hf_s₀_ge.trans (hf_ge_s₀_of_le_sInf s hs0 hs_le)
  · push Not at hs_le
    have hsInf_pos : 0 < sInf := hs₀_pos.trans hsInf_gt
    have hsInf_lt_end : sInf < 1 - ε := hs_le.trans_le hs1
    have hconc : ConcaveOn ℝ (Icc sInf (1 - ε)) f := by
      refine concaveOn_of_deriv2_nonpos (convex_Icc sInf (1 - ε))
        (fun x hx ↦ (hf_deriv x (hsInf_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hf_deriv x (hsInf_pos.trans hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        have hEq : deriv f =ᶠ[𝓝 x] f' := by
          filter_upwards [eventually_gt_nhds (hsInf_pos.trans hx.1)] with y hy
          exact (hf_deriv y hy).deriv
        exact ((hf'_deriv x (hsInf_pos.trans hx.1)).congr_of_eventuallyEq
          hEq).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := hsInf_pos.trans hx.1
        have hEq : deriv f =ᶠ[𝓝 x] f' := by
          filter_upwards [eventually_gt_nhds hx0] with y hy
          exact (hf_deriv y hy).deriv
        have hd2 : deriv (deriv f) x = c * (c * ε - (c - 2 * ε) * x) / (x ^ 2 * (x + c) ^ 2) :=
          ((hf'_deriv x hx0).congr_of_eventuallyEq hEq).deriv
        change deriv (deriv f) x ≤ 0
        rw [hd2]
        have hnum : c * ε - (c - 2 * ε) * x ≤ 0 := by
          have := (div_le_iff₀ (sub_pos.mpr hc_gt)).mp hx.1.le; linarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc0.le hnum)
          (by positivity)
    let t : ℝ := (s - sInf) / (1 - ε - sInf)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - t) * sInf + t * (1 - ε) = s := by
      dsimp only [t]; have : 1 - ε - sInf ≠ 0 := by linarith
      field_simp; ring
    have hge := hconc.2 (left_mem_Icc.mpr hsInf_lt_end.le) (right_mem_Icc.mpr hsInf_lt_end.le)
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hge; rw [hcomb] at hge
    have h1 : 2 * ε ^ 2 ≤ f sInf := hf_s₀_ge.trans (hf_ge_s₀_of_le_sInf sInf hsInf_pos le_rfl)
    nlinarith

end AnalyticTilt

/-! ### Part 2: One-sided uniform DKW inequality via finite-grid product martingale -/

section UniformOneSided

private abbrev unifMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private lemma isProbabilityMeasure_unifMeasure : IsProbabilityMeasure unifMeasure := by
  constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private lemma unifMeasure_Iio {t : ℝ} (ht1 : t ≤ 1) :
    unifMeasure (Iio t) = ENNReal.ofReal t := by
  rw [Measure.restrict_apply measurableSet_Iio, show Iio t ∩ Ioo (0 : ℝ) 1 = Ioo 0 t from by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le ht1⟩⟩,
    Real.volume_Ioo, sub_zero]

private lemma unifMeasure_Ici {t : ℝ} (ht0 : 0 ≤ t) :
    unifMeasure (Ici t) = ENNReal.ofReal (1 - t) := by
  rw [Measure.restrict_apply measurableSet_Ici]
  by_cases h0 : t = 0
  · subst h0
    rw [show Ici (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 from by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioo]; exact ⟨(·.2), fun h ↦ ⟨h.1.le, h⟩⟩,
      Real.volume_Ioo, sub_zero]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    rw [show Ici t ∩ Ioo (0 : ℝ) 1 = Ico t 1 from by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, htpos.trans_le h1, h2⟩⟩,
      Real.volume_Ico]

private lemma unifMeasure_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unifMeasure (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ico]
  by_cases h0 : a = 0
  · subst h0
    rw [show Ico (0 : ℝ) b ∩ Ioo (0 : ℝ) 1 = Ioo 0 b from by
        ext x; simp only [mem_inter_iff, mem_Ico, mem_Ioo]
        exact ⟨fun ⟨⟨_, h1⟩, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1, h2.trans_le hb⟩⟩,
      Real.volume_Ioo]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    rw [show Ico a b ∩ Ioo (0 : ℝ) 1 = Ico a b from by
        ext x; simp only [mem_inter_iff, mem_Ico, mem_Ioo]
        exact ⟨(·.1), fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hapos.trans_le h1, h2.trans_le hb⟩⟩,
      Real.volume_Ico]

private def tiltFactor (t c x : ℝ) : ℝ :=
  if x < t then 1 else 1 + c / (1 - t)

private lemma tiltFactor_nonneg {t c : ℝ} (ht1 : t < 1) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ tiltFactor t c x := by
  dsimp only [tiltFactor]; split_ifs
  · norm_num
  · exact add_nonneg zero_le_one (div_nonneg hc (sub_nonneg.mpr ht1.le))

private lemma measurable_tiltFactor (t c : ℝ) : Measurable (tiltFactor t c) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma integrable_prod_tiltFactor {n : ℕ} (a c : ℝ) :
    Integrable (fun u : Fin n → ℝ ↦ ∏ r : Fin n, tiltFactor a c (u r))
      (Measure.pi (fun _ : Fin n ↦ unifMeasure)) := by
  have : IsProbabilityMeasure unifMeasure := isProbabilityMeasure_unifMeasure
  refine Integrable.of_bound
    (Finset.measurable_prod Finset.univ fun r _ ↦
      (measurable_tiltFactor a c).comp (measurable_pi_apply r)).aestronglyMeasurable
    ((max 1 |1 + c / (1 - a)|) ^ n) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ ↦ max 1 |1 + c / (1 - a)|)
    (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_).trans_eq (by simp)
  dsimp only [tiltFactor]; split_ifs <;> [simp; exact le_max_right _ _]

private lemma ae_mem_Ioo_pi (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi (fun _ : Fin n ↦ unifMeasure)), ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1 := by
  have : IsProbabilityMeasure unifMeasure := isProbabilityMeasure_unifMeasure
  rw [ae_all_iff]; intro r
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ unifMeasure)
    r).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)

private lemma integral_tiltFactor_unifMeasure {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫ x, tiltFactor t c x ∂unifMeasure = 1 + c := by
  have : IsProbabilityMeasure unifMeasure := isProbabilityMeasure_unifMeasure
  have h1t : 0 < 1 - t := by linarith
  have hEq : ∀ x, tiltFactor t c x =
      (Iio t).indicator (fun _ ↦ (1 : ℝ)) x +
        (Ici t).indicator (fun _ ↦ 1 + c / (1 - t)) x := fun x ↦ by
    simp only [tiltFactor, Set.indicator, mem_Iio, mem_Ici]
    split_ifs with h1 h2 <;> linarith
  simp_rw [hEq]
  rw [integral_add ((integrable_const _).indicator measurableSet_Iio)
      ((integrable_const _).indicator measurableSet_Ici),
    integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ measurableSet_Ici,
    smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, unifMeasure_Iio ht1.le,
    unifMeasure_Ici ht0, ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal h1t.le]
  field_simp; ring

private lemma setIntegral_tiltFactor_Ici {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    ∫ x in Ici a, tiltFactor b c x ∂unifMeasure = 1 - a + c := by
  have : IsProbabilityMeasure unifMeasure := isProbabilityMeasure_unifMeasure
  have h1b : 0 < 1 - b := by linarith
  have hEq : ∀ x, (Ici a).indicator (tiltFactor b c) x =
      (Ico a b).indicator (fun _ ↦ (1 : ℝ)) x +
        (Ici b).indicator (fun _ ↦ 1 + c / (1 - b)) x := fun x ↦ by
    simp only [Set.indicator, tiltFactor, mem_Ici, mem_Ico]
    by_cases hxa : a ≤ x
    · by_cases hxb : x < b
      · have : ¬ b ≤ x := not_le.mpr hxb; simp [hxa, hxb, this]
      · have hbx : b ≤ x := not_lt.mp hxb; simp [hxa, hxb, hbx]
    · have hnb : ¬ b ≤ x := fun h ↦ hxa (hab.trans h); simp [hxa, hnb]
  rw [← integral_indicator measurableSet_Ici]; simp_rw [hEq]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ico)
      ((integrable_const _).indicator measurableSet_Ici),
    integral_indicator_const _ measurableSet_Ico, integral_indicator_const _ measurableSet_Ici,
    smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, unifMeasure_Ico ha0 hb1.le,
    unifMeasure_Ici (ha0.trans hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal h1b.le]
  field_simp; ring

private def gridCell {j : ℕ} (t : Fin (j + 1) → ℝ) (idx : Fin (j + 2)) : Set ℝ :=
  if h0 : idx.val = 0 then Iio (t ⟨0, Nat.succ_pos j⟩)
  else if hj : idx.val ≤ j then Ico (t ⟨idx.val - 1, by omega⟩) (t ⟨idx.val, by omega⟩)
  else Ici (t ⟨j, Nat.lt_succ_self j⟩)

private lemma measurableSet_gridCell {j : ℕ} (t : Fin (j + 1) → ℝ) (idx : Fin (j + 2)) :
    MeasurableSet (gridCell t idx) := by
  dsimp only [gridCell]; split_ifs
  · exact measurableSet_Iio
  · exact measurableSet_Ico
  · exact measurableSet_Ici

private lemma mem_gridCell_iff_lt {j : ℕ} {t : Fin (j + 1) → ℝ} (ht : StrictMono t)
    {x : ℝ} {idx : Fin (j + 2)} (hx : x ∈ gridCell t idx) (i : Fin (j + 1)) :
    x < t i ↔ idx.val ≤ i.val := by
  dsimp only [gridCell] at hx
  split_ifs at hx with h0 hj
  · rw [h0]; simp only [Nat.zero_le, iff_true]
    exact hx.trans_le (ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  · constructor
    · intro hlt; by_contra hnot
      have hti := ht.monotone (show i ≤ ⟨idx.val - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      linarith [hx.1]
    · intro hle
      exact hx.2.trans_le (ht.monotone (Fin.mk_le_mk.mpr hle))
  · have hidx : idx.val = j + 1 := by omega
    rw [hidx]; simp only [show ¬ (j + 1 ≤ i.val) by omega, iff_false, not_lt]
    exact (ht.monotone (show i ≤ ⟨j, Nat.lt_succ_self j⟩ from Fin.mk_le_mk.mpr (by omega))).trans hx

private lemma existsUnique_gridCell {j : ℕ} {t : Fin (j + 1) → ℝ} (ht : StrictMono t) (x : ℝ) :
    ∃! idx : Fin (j + 2), x ∈ gridCell t idx := by
  classical
  by_cases hlt : ∃ i : Fin (j + 1), x < t i
  · let S : Finset (Fin (j + 1)) := Finset.univ.filter fun i ↦ x < t i
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hlt; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hS
    have hi₀_bound : i₀.val < j + 1 := i₀.isLt
    have hi₀_lt : x < t i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hi₀_min : ∀ i : Fin (j + 1), i < i₀ → t i ≤ x := fun i hi ↦ by
      by_contra hnot; push Not at hnot
      exact not_lt_of_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)) hi
    refine ⟨⟨i₀.val, by omega⟩, ?_, ?_⟩
    · dsimp only [gridCell]
      by_cases h0 : i₀.val = 0
      · simp only [h0, ↓reduceDIte, mem_Iio]
        have hi₀_eq : i₀ = ⟨0, Nat.succ_pos j⟩ := Fin.ext h0
        rwa [← hi₀_eq]
      · have hj : i₀.val ≤ j := by omega
        simp only [h0, hj, ↓reduceDIte, mem_Ico]
        have hprev_lt : i₀.val - 1 < i₀.val := by omega
        have hprev_b : i₀.val - 1 < j + 1 := by omega
        refine ⟨hi₀_min ⟨i₀.val - 1, hprev_b⟩ (Fin.mk_lt_mk.mpr hprev_lt), ?_⟩
        simpa using hi₀_lt
    · intro idx hidx
      have hiff := mem_gridCell_iff_lt ht hidx
      have hle : idx.val ≤ i₀.val := (hiff i₀).mp hi₀_lt
      have hge : i₀.val ≤ idx.val := by
        by_contra hnot
        have hidx_lt : idx.val < i₀.val := by omega
        have hidx_b : idx.val < j + 1 := by omega
        have h1 := hi₀_min ⟨idx.val, hidx_b⟩ (Fin.mk_lt_mk.mpr hidx_lt)
        have h2 := (hiff ⟨idx.val, hidx_b⟩).mpr le_rfl
        linarith
      exact Fin.ext (le_antisymm hle hge)
  · push Not at hlt
    refine ⟨⟨j + 1, by omega⟩, ?_, ?_⟩
    · dsimp only [gridCell]
      simp only [show ¬ (j + 1 = 0) by omega, show ¬ (j + 1 ≤ j) by omega, ↓reduceDIte, mem_Ici]
      exact hlt ⟨j, Nat.lt_succ_self j⟩
    · intro idx hidx
      have hidx_bound : idx.val < j + 2 := idx.isLt
      have hiff := mem_gridCell_iff_lt ht hidx ⟨j, Nat.lt_succ_self j⟩
      have hnot : ¬ (idx.val ≤ j) := fun h ↦ not_lt_of_ge (hlt ⟨j, Nat.lt_succ_self j⟩) (hiff.mpr h)
      have hidx_eq : idx.val = j + 1 := by omega
      exact Fin.ext hidx_eq

private lemma setIntegral_prod_tiltFactor_eq {n j : ℕ} {t : Fin (j + 1) → ℝ}
    (ht : StrictMono t) (ht0 : 0 ≤ t ⟨0, Nat.succ_pos j⟩)
    {b c : ℝ} (hjb : t ⟨j, Nat.lt_succ_self j⟩ ≤ b) (hb1 : b < 1)
    {S : Finset (Fin n → Fin (j + 2))} :
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ unifMeasure)
    let E : Set (Fin n → ℝ) :=
      ⋃ w ∈ S, Set.univ.pi (fun r : Fin n ↦ gridCell t (w r))
    ∫ u in E, (∏ r : Fin n, tiltFactor b c (u r)) ∂P =
      ∫ u in E, (∏ r : Fin n, tiltFactor (t ⟨j, Nat.lt_succ_self j⟩) c (u r)) ∂P := by
  classical
  have : IsProbabilityMeasure unifMeasure := isProbabilityMeasure_unifMeasure
  intro P E
  have hcell_meas : ∀ w : Fin n → Fin (j + 2),
      MeasurableSet (Set.univ.pi (fun r : Fin n ↦ gridCell t (w r))) := fun w ↦
    MeasurableSet.univ_pi fun r ↦ measurableSet_gridCell t (w r)
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin n → Fin (j + 2)))
      (fun w ↦ Set.univ.pi (fun r : Fin n ↦ gridCell t (w r))) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    apply hne; funext r
    exact (existsUnique_gridCell ht (u r)).unique (hu₁ r (mem_univ r)) (hu₂ r (mem_univ r))
  have htj1 : t ⟨j, Nat.lt_succ_self j⟩ < 1 := hjb.trans_lt hb1
  have htj0 : 0 ≤ t ⟨j, Nat.lt_succ_self j⟩ :=
    ht0.trans (ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  rw [integral_biUnion_finset S (fun w _ ↦ hcell_meas w) hdisj
      (fun w _ ↦ (integrable_prod_tiltFactor b c).integrableOn),
    integral_biUnion_finset S (fun w _ ↦ hcell_meas w) hdisj
      (fun w _ ↦ (integrable_prod_tiltFactor _ c).integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hrewrite : ∀ a : ℝ,
      ∫ u in Set.univ.pi (fun r : Fin n ↦ gridCell t (w r)),
          (∏ r : Fin n, tiltFactor a c (u r)) ∂P =
        ∏ r : Fin n, ∫ x in gridCell t (w r), tiltFactor a c x ∂unifMeasure := fun a ↦ by
    rw [← integral_indicator (hcell_meas w)]
    have hind : (Set.univ.pi (fun r : Fin n ↦ gridCell t (w r))).indicator
          (fun u : Fin n → ℝ ↦ ∏ r : Fin n, tiltFactor a c (u r)) =
        fun u : Fin n → ℝ ↦ ∏ r : Fin n, (gridCell t (w r)).indicator (tiltFactor a c) (u r) := by
      ext u
      by_cases hu : u ∈ Set.univ.pi (fun r : Fin n ↦ gridCell t (w r))
      · rw [Set.indicator_of_mem hu]
        exact Finset.prod_congr rfl fun r _ ↦ (Set.indicator_of_mem (hu r (mem_univ r)) _).symm
      · rw [Set.indicator_of_notMem hu]
        simp only [mem_univ_pi, not_forall] at hu
        obtain ⟨r₀, hr₀⟩ := hu
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm
    rw [hind, MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun r _ ↦ integral_indicator (measurableSet_gridCell t (w r))
  rw [hrewrite b, hrewrite (t ⟨j, Nat.lt_succ_self j⟩)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases hr : (w r).val ≤ j
  · refine setIntegral_congr_fun (measurableSet_gridCell t (w r)) fun x hx ↦ ?_
    have hlt_j : x < t ⟨j, Nat.lt_succ_self j⟩ :=
      (mem_gridCell_iff_lt ht hx ⟨j, Nat.lt_succ_self j⟩).mpr hr
    simp [tiltFactor, hlt_j, hlt_j.trans_le hjb]
  · have hcell_eq : gridCell t (w r) = Ici (t ⟨j, Nat.lt_succ_self j⟩) := by
      dsimp only [gridCell]; simp [show ¬ ((w r).val = 0) by omega, hr]
    rw [hcell_eq, setIntegral_tiltFactor_Ici htj0 hjb hb1,
      setIntegral_tiltFactor_Ici htj0 le_rfl htj1]

/-- **One-sided uniform DKW–Massart inequality**: for `n ≥ 1` i.i.d. `Unif(0, 1)` variables on
`(Fin n → ℝ, Measure.pi (fun _ ↦ volume.restrict (Ioo 0 1)))` and any `ε ≥ 0`,
`P.real {u | ε ≤ sup_{t ∈ [0, 1]} (t - F_n(t))} ≤ exp (-2 * n * ε ^ 2)`. -/
theorem measureReal_sup_sub_empiricalCdf_ge_le {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin n ↦ volume.restrict (Ioo (0 : ℝ) 1))).real
        {u : Fin n → ℝ |
          ε ≤ sSup ((fun t : ℝ ↦ t - empiricalCdfOfFintype u t) '' Icc (0 : ℝ) 1)} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  classical
  have : IsProbabilityMeasure unifMeasure := isProbabilityMeasure_unifMeasure
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ unifMeasure)
  have hn : 0 < n := NeZero.pos n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hε0 : ε = 0
  · subst hε0
    simp only [sq, mul_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  by_cases hε1 : 1 ≤ ε
  · have hzero : P.real {u : Fin n → ℝ |
        ε ≤ sSup ((fun t : ℝ ↦ t - empiricalCdfOfFintype u t) '' Icc (0 : ℝ) 1)} = 0 := by
      have hsub : {u : Fin n → ℝ |
          ε ≤ sSup ((fun t : ℝ ↦ t - empiricalCdfOfFintype u t) '' Icc (0 : ℝ) 1)} ⊆
          {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} := by
        intro u hu hall
        simp only [Set.mem_ofPred_eq] at hu
        let r₀ : Fin n := ⟨0, hn⟩
        let uMax : ℝ := Finset.univ.sup' ⟨r₀, Finset.mem_univ r₀⟩ u
        have huMax_lt : uMax < 1 := by
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' ⟨r₀, Finset.mem_univ r₀⟩ u
          change Finset.univ.sup' ⟨r₀, Finset.mem_univ r₀⟩ u < 1
          rw [hr]; exact (hall r).2
        have hsup_le : sSup ((fun t : ℝ ↦ t - empiricalCdfOfFintype u t) '' Icc (0 : ℝ) 1) ≤
            max uMax (1 - 1 / (n : ℝ)) := by
          refine csSup_le ⟨0 - empiricalCdfOfFintype u 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          by_cases htu : t ≤ uMax
          · exact (by linarith [empiricalCdfOfFintype_nonneg u t] :
              t - empiricalCdfOfFintype u t ≤ uMax).trans (le_max_left _ _)
          · push Not at htu
            have hF1 : empiricalCdfOfFintype u t = 1 := by
              rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
              have hsum : ∑ r : Fin n, (Iic t).indicator (1 : ℝ → ℝ) (u r) = (n : ℝ) := by
                have h1 : ∀ r : Fin n, (Iic t).indicator (1 : ℝ → ℝ) (u r) = 1 := fun r ↦
                  Set.indicator_of_mem
                    (show u r ∈ Iic t from (Finset.le_sup' u (Finset.mem_univ r)).trans htu.le) _
                simp [h1]
              rw [hsum]; field_simp
            have hpos1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
              rw [sub_nonneg, div_le_one hnR]; exact_mod_cast hn
            exact (by linarith [ht.2] : t - empiricalCdfOfFintype u t ≤ 0).trans
              (hpos1.trans (le_max_right _ _))
        have hlt1 : max uMax (1 - 1 / (n : ℝ)) < 1 := by
          have hinv : (0 : ℝ) < 1 / (n : ℝ) := by positivity
          exact max_lt huMax_lt (by linarith)
        linarith
      have hnull : P {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} = 0 := by
        simpa [ae_iff] using ae_mem_Ioo_pi n
      rw [Measure.real, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    rw [hzero]; exact (Real.exp_pos _).le
  push Not at hε1
  obtain ⟨c, hc0, hctilt⟩ := exists_dkw_martingale_tilt_aux hε_pos hε1
  have h1e_pos : 0 < 1 - ε := by linarith
  have hceil_pos : 0 < Nat.ceil ((n : ℝ) * (1 - ε)) := Nat.ceil_pos.mpr (mul_pos hnR h1e_pos)
  let m : ℕ := Nat.ceil ((n : ℝ) * (1 - ε)) - 1
  have hm_lt : ε + (m : ℝ) / (n : ℝ) < 1 := by
    have hlt_ceil : (m : ℝ) < (n : ℝ) * (1 - ε) :=
      Nat.lt_ceil.mp (show m < Nat.ceil ((n : ℝ) * (1 - ε)) by omega)
    have : (m : ℝ) / (n : ℝ) < 1 - ε := (div_lt_iff₀ hnR).mpr (by linarith)
    linarith
  have hm_ge : ∀ j : ℕ, ε + (j : ℝ) / (n : ℝ) < 1 → j ≤ m := fun j hj ↦ by
    have hjn : (j : ℝ) < (n : ℝ) * (1 - ε) := by
      have := (div_lt_iff₀ hnR).mp (by linarith : (j : ℝ) / (n : ℝ) < 1 - ε); linarith
    have : j < Nat.ceil ((n : ℝ) * (1 - ε)) := Nat.lt_ceil.mpr hjn
    omega
  let t : Fin (m + 1) → ℝ := fun j ↦ ε + (j.val : ℝ) / (n : ℝ)
  have ht_strict : StrictMono t := fun i j hij ↦ by
    dsimp only [t]; linarith [div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hnR]
  have ht_pos : ∀ j : Fin (m + 1), 0 < t j := fun j ↦ by dsimp only [t]; positivity
  have ht_lt1 : ∀ j : Fin (m + 1), t j < 1 := fun j ↦
    (ht_strict.monotone (show j ≤ ⟨m, Nat.lt_succ_self m⟩ from
      Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))).trans_lt
        (show t ⟨m, Nat.lt_succ_self m⟩ < 1 from hm_lt)
  let Nlt : (Fin n → ℝ) → ℝ → ℕ := fun u x ↦ (Finset.univ.filter fun r : Fin n ↦ u r < x).card
  let tPre : ∀ j : Fin (m + 1), Fin (j.val + 1) → ℝ := fun j i ↦ t ⟨i.val, by omega⟩
  have htPre_strict : ∀ j : Fin (m + 1), StrictMono (tPre j) := fun j a b hab ↦
    ht_strict (Fin.mk_lt_mk.mpr hab)
  let S : ∀ j : Fin (m + 1), Finset (Fin n → Fin (j.val + 2)) := fun j ↦
    Finset.univ.filter fun w ↦
      (Finset.univ.filter fun r : Fin n ↦ (w r).val ≤ j.val).card ≤ j.val ∧
        ∀ i : Fin (j.val + 1), i.val < j.val →
          i.val < (Finset.univ.filter fun r : Fin n ↦ (w r).val ≤ i.val).card
  let E : Fin (m + 1) → Set (Fin n → ℝ) := fun j ↦
    ⋃ w ∈ S j, Set.univ.pi (fun r : Fin n ↦ gridCell (tPre j) (w r))
  have hmem_E : ∀ (j : Fin (m + 1)) (u : Fin n → ℝ),
      u ∈ E j ↔ Nlt u (t j) ≤ j.val ∧ ∀ i : Fin (m + 1), i < j → i.val < Nlt u (t i) := fun j u ↦ by
    let w₀ : Fin n → Fin (j.val + 2) :=
      fun r ↦ (existsUnique_gridCell (htPre_strict j) (u r)).choose
    have hw₀ : ∀ r : Fin n, u r ∈ gridCell (tPre j) (w₀ r) :=
      fun r ↦ (existsUnique_gridCell (htPre_strict j) (u r)).choose_spec.1
    have hcount : ∀ i : Fin (j.val + 1),
        (Finset.univ.filter fun r : Fin n ↦ (w₀ r).val ≤ i.val).card =
          Nlt u (t ⟨i.val, by omega⟩) := by
      intro i; dsimp only [Nlt]; congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_gridCell_iff_lt (htPre_strict j) (hw₀ r) i).symm
    constructor
    · intro hu
      simp only [E, Set.mem_iUnion] at hu
      obtain ⟨w, hwS, huw⟩ := hu
      have hw_eq : w = w₀ := by
        funext r
        exact (existsUnique_gridCell (htPre_strict j) (u r)).choose_spec.2 (w r)
          (huw r (mem_univ r))
      subst hw_eq
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hwS).2
      refine ⟨by simpa [hcount ⟨j.val, Nat.lt_succ_self j.val⟩] using h1, fun i hij ↦ ?_⟩
      simpa [hcount ⟨i.val, by omega⟩] using h2 ⟨i.val, by omega⟩ hij
    · rintro ⟨h1, h2⟩
      simp only [E, Set.mem_iUnion]
      refine ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀,
        by simpa [hcount ⟨j.val, Nat.lt_succ_self j.val⟩] using h1, fun i hi ↦ ?_⟩, fun r _ ↦ hw₀ r⟩
      simpa [hcount i] using h2 ⟨i.val, by omega⟩ (Fin.mk_lt_mk.mpr hi)
  have hE_meas : ∀ j : Fin (m + 1), MeasurableSet (E j) := fun j ↦
    (S j).measurableSet_biUnion fun w _ ↦
      MeasurableSet.univ_pi fun r ↦ measurableSet_gridCell (tPre j) (w r)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun j₁ j₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂; rw [hmem_E] at hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge hu₁.1 (hu₂.2 j₁ hlt)
    · exact not_lt_of_ge hu₂.1 (hu₁.2 j₂ hgt)
  have hgood_sub : {u : Fin n → ℝ | (∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1) ∧
      ε ≤ sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1)} ⊆
      ⋃ j : Fin (m + 1), E j := by
    intro u ⟨hall, hsup⟩
    let pts : Finset ℝ := Finset.univ.image u ∪ {1}
    have hpts_ne : pts.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
    have hsup_le : sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1) ≤
        pts.sup' hpts_ne (fun s ↦ s - (Nlt u s : ℝ) / (n : ℝ)) := by
      refine csSup_le ⟨0 - empiricalCdfOfFintype u 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      let above : Finset ℝ := pts.filter (fun s ↦ x ≤ s)
      have habove_ne : above.Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self 1), hx.2⟩⟩
      let s := above.min' habove_ne
      have hs_mem : s ∈ pts := (Finset.mem_filter.mp (Finset.min'_mem above habove_ne)).1
      have hxs : x ≤ s := (Finset.mem_filter.mp (Finset.min'_mem above habove_ne)).2
      have hN_le : (Nlt u s : ℝ) / (n : ℝ) ≤ empiricalCdfOfFintype u x := by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnR.le)
        have hsub_f : (Finset.univ.filter fun r : Fin n ↦ u r < s) ⊆
            (Finset.univ.filter fun r : Fin n ↦ u r ≤ x) := fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          by_contra hnot; push Not at hnot
          have hur_above : u r ∈ above := Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ r)), hnot.le⟩
          exact not_lt_of_ge (Finset.min'_le above (u r) hur_above) hr
        have hsum_eq : ∑ r : Fin n, (Iic x).indicator (1 : ℝ → ℝ) (u r) =
            ((Finset.univ.filter fun r : Fin n ↦ u r ≤ x).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases h : u r ≤ x <;> simp [Set.indicator, h]
        rw [hsum_eq]; exact Nat.cast_le.mpr (Finset.card_le_card hsub_f)
      exact (by linarith : x - empiricalCdfOfFintype u x ≤ s - (Nlt u s : ℝ) / (n : ℝ)).trans
        (Finset.le_sup' (fun s ↦ s - (Nlt u s : ℝ) / (n : ℝ)) hs_mem)
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      Finset.exists_mem_eq_sup' hpts_ne (fun s ↦ s - (Nlt u s : ℝ) / (n : ℝ))
    have hs_ge : ε ≤ s - (Nlt u s : ℝ) / (n : ℝ) := by linarith
    have hs_lt1 : s < 1 := by
      rcases Finset.mem_union.mp hs_mem with h1 | h2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1; exact (hall r).2
      · rw [Finset.mem_singleton.mp h2] at hs_ge
        have hN1 : Nlt u 1 = n := by
          dsimp only [Nlt]
          rw [show (Finset.univ.filter fun r : Fin n ↦ u r < 1) = Finset.univ by
            ext r; simp [(hall r).2], Finset.card_univ, Fintype.card_fin]
        rw [hN1, div_self hnR.ne', sub_self] at hs_ge; linarith
    let j0 : ℕ := Nlt u s
    have hj0_le : j0 ≤ m := hm_ge j0 (by linarith)
    have hN_j0 : Nlt u (t ⟨j0, Nat.lt_succ_of_le hj0_le⟩) ≤ j0 :=
      Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr.trans_le (by dsimp only [t]; linarith)
    let J : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ Nlt u (t j) ≤ j.val
    have hJ : J.Nonempty := ⟨⟨j0, Nat.lt_succ_of_le hj0_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN_j0⟩⟩
    let jMin := J.min' hJ
    refine Set.mem_iUnion.mpr ⟨jMin, (hmem_E jMin u).mpr
      ⟨(Finset.mem_filter.mp (Finset.min'_mem J hJ)).2, fun i hij ↦ ?_⟩⟩
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (Finset.min'_le J i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)) hij
  let M : Fin (m + 1) → (Fin n → ℝ) → ℝ := fun j u ↦
    (1 + c)⁻¹ ^ n * ∏ r : Fin n, tiltFactor (t j) c (u r)
  have hM_nonneg : ∀ j u, 0 ≤ M j u := fun j u ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) n)
      (Finset.prod_nonneg fun r _ ↦ tiltFactor_nonneg (ht_lt1 j) hc0.le (u r))
  have hM_ge_exp : ∀ j : Fin (m + 1), ∀ u ∈ E j, Real.exp (2 * (n : ℝ) * ε ^ 2) ≤ M j u := by
    intro j u hu
    have hNj : Nlt u (t j) ≤ j.val := ((hmem_E j u).mp hu).1
    have hprod_eq : ∏ r : Fin n, tiltFactor (t j) c (u r) =
        (1 + c / (1 - t j)) ^ (n - Nlt u (t j)) := by
      have hge_card :
          (Finset.univ.filter fun r : Fin n ↦ ¬ u r < t j).card = n - Nlt u (t j) := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun r ↦ u r < t j)
        rw [Finset.card_univ, Fintype.card_fin] at htot; dsimp only [Nlt]; omega
      rw [← hge_card, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r ↦ u r < t j),
        Finset.prod_eq_one (fun r hr ↦ by simp [tiltFactor, (Finset.mem_filter.mp hr).2]),
        one_mul, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [tiltFactor, (Finset.mem_filter.mp hr).2]
    have h1tj : 0 < 1 - t j := sub_pos.mpr (ht_lt1 j)
    have hbase_ge1 : 1 ≤ 1 + c / (1 - t j) := by
      have : 0 < c / (1 - t j) := div_pos hc0 h1tj
      linarith
    have hj_le_n : j.val ≤ n := by
      have : (j.val : ℝ) / (n : ℝ) < 1 := by linarith [ht_lt1 j]
      exact_mod_cast ((div_lt_one hnR).mp this).le
    have hMj_ge : Real.exp ((n : ℝ) * ((1 - t j + ε) * Real.log (1 + c / (1 - t j)) -
        Real.log (1 + c))) ≤ M j u := by
      dsimp only [M]; rw [hprod_eq]
      have h1 : (n : ℝ) * (1 - t j + ε) = ((n - j.val : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj_le_n]; dsimp only [t]; field_simp; ring
      have hLHS : Real.exp ((n : ℝ) * ((1 - t j + ε) * Real.log (1 + c / (1 - t j)) -
          Real.log (1 + c))) = (1 + c)⁻¹ ^ n * (1 + c / (1 - t j)) ^ (n - j.val) := by
        rw [mul_sub, ← mul_assoc, h1, Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul,
          Real.exp_log (by linarith : 0 < 1 + c / (1 - t j)),
          Real.exp_log (by linarith : 0 < 1 + c), div_eq_inv_mul, inv_pow]
      rw [hLHS]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase_ge1 (Nat.sub_le_sub_left hNj n))
        (pow_nonneg (inv_nonneg.mpr (by linarith)) n)
    have htilt := hctilt (1 - t j) h1tj (by
      dsimp only [t]
      have : 0 ≤ (j.val : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hnR.le
      linarith)
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hMj_ge
  let jm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hMm_int : Integrable (M jm) P := (integrable_prod_tiltFactor (t jm) c).const_mul _
  have hMm_eq_one : ∫ u, M jm u ∂P = 1 := by
    dsimp only [M]
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_pow,
      integral_tiltFactor_unifMeasure (ht_pos jm).le (ht_lt1 jm), Fintype.card_fin,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero n (by linarith))]
  have hopt : ∀ j : Fin (m + 1), ∫ u in E j, M jm u ∂P = ∫ u in E j, M j u ∂P := fun j ↦ by
    dsimp only [M]; rw [integral_const_mul, integral_const_mul]; congr 1
    exact setIntegral_prod_tiltFactor_eq (htPre_strict j) (ht_pos ⟨0, Nat.succ_pos m⟩).le
      (ht_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))) (ht_lt1 jm) (S := S j)
  have hsum_le : Real.exp (2 * (n : ℝ) * ε ^ 2) * P.real (⋃ j : Fin (m + 1), E j) ≤ 1 := by
    have hunion : (⋃ j : Fin (m + 1), E j) =
        ⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))), E j := by simp
    have hprob_sum : P.real (⋃ j : Fin (m + 1), E j) = ∑ j : Fin (m + 1), P.real (E j) := by
      rw [hunion]
      exact measureReal_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hE_disj hne)
        (fun j _ ↦ hE_meas j) (fun _ _ ↦ measure_ne_top P _)
    rw [hprob_sum, Finset.mul_sum]
    calc ∑ j : Fin (m + 1), Real.exp (2 * (n : ℝ) * ε ^ 2) * P.real (E j)
        = ∑ j : Fin (m + 1), ∫ _u in E j, Real.exp (2 * (n : ℝ) * ε ^ 2) ∂P :=
          Finset.sum_congr rfl fun j _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j : Fin (m + 1), ∫ u in E j, M j u ∂P :=
          Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on (integrableOn_const (measure_ne_top P _))
            ((integrable_prod_tiltFactor (t j) c).const_mul _).integrableOn (hE_meas j)
            (hM_ge_exp j)
      _ = ∑ j : Fin (m + 1), ∫ u in E j, M jm u ∂P :=
          Finset.sum_congr rfl fun j _ ↦ (hopt j).symm
      _ = ∫ u in (⋃ j : Fin (m + 1), E j), M jm u ∂P := by
          rw [hunion]
          exact (integral_biUnion_finset Finset.univ (fun j _ ↦ hE_meas j)
            (fun j₁ _ j₂ _ hne ↦ hE_disj hne) (fun j _ ↦ hMm_int.integrableOn)).symm
      _ ≤ ∫ u, M jm u ∂P := setIntegral_le_integral hMm_int (ae_of_all _ (hM_nonneg jm))
      _ = 1 := hMm_eq_one
  have hP_le : P.real {u : Fin n → ℝ |
      ε ≤ sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1)} ≤
      P.real (⋃ j : Fin (m + 1), E j) := by
    have hdiff : {u : Fin n → ℝ |
        ε ≤ sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1)} ⊆
        (⋃ j : Fin (m + 1), E j) ∪ {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} :=
      fun u hu ↦ if hall : ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1 then Or.inl (hgood_sub ⟨hall, hu⟩)
        else Or.inr hall
    have hnull : P.real {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} = 0 := by
      rw [Measure.real, show P {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} = 0 from by
        simpa [ae_iff] using ae_mem_Ioo_pi n, ENNReal.toReal_zero]
    exact (measureReal_mono hdiff).trans
      ((measureReal_union_le _ _).trans (by rw [hnull, add_zero]))
  have hexp_pos : 0 < Real.exp (2 * (n : ℝ) * ε ^ 2) := Real.exp_pos _
  have hdiv : P.real {u : Fin n → ℝ |
      ε ≤ sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1)} ≤
      1 / Real.exp (2 * (n : ℝ) * ε ^ 2) :=
    (le_div_iff₀' hexp_pos).mpr ((mul_le_mul_of_nonneg_left hP_le hexp_pos.le).trans hsum_le)
  have hinv : 1 / Real.exp (2 * (n : ℝ) * ε ^ 2) = Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  exact hdiv.trans_eq hinv

end UniformOneSided

/-! ### Part 3: Quantile coupling, reflection symmetry, and Massart's two-sided DKW inequality -/

section TwoSidedDKW

private lemma measurePreserving_one_sub_unifMeasure :
    MeasurePreserving (fun x : ℝ ↦ 1 - x) unifMeasure unifMeasure := by
  have hmp_vol : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hEq : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ioo]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  refine ⟨hmeas, ?_⟩; ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs,
    ← hEq, ← Set.preimage_inter, ← Measure.map_apply hmeas (hs.inter measurableSet_Ioo),
    hmp_vol.map_eq, hEq]

private lemma sup_empiricalCdf_sub_le_reflect {n : ℕ} [NeZero n] (u : Fin n → ℝ)
    (hu : ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1) :
    sSup ((fun t : ℝ ↦ empiricalCdfOfFintype u t - t) '' Icc (0 : ℝ) 1) ≤
      sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype (fun r ↦ 1 - u r) s) '' Icc (0 : ℝ) 1) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let v : Fin n → ℝ := fun r ↦ 1 - u r
  have hbdd : BddAbove ((fun s : ℝ ↦ s - empiricalCdfOfFintype v s) '' Icc (0 : ℝ) 1) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; linarith [hs.2, empiricalCdfOfFintype_nonneg v s]⟩
  refine csSup_le ⟨empiricalCdfOfFintype u 0 - 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  let s : ℝ := 1 - t
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  by_cases hs0 : s = 0
  · have ht1 : t = 1 := by dsimp only [s] at hs0; linarith
    subst ht1
    have hF0 : empiricalCdfOfFintype v 0 = 0 := by
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
      rw [Finset.sum_eq_zero (fun r _ ↦ Set.indicator_of_notMem
        (show ¬ v r ≤ 0 by dsimp only [v]; linarith [(hu r).2]) _), mul_zero]
    have h0_le := le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    linarith [empiricalCdfOfFintype_le_one u 1]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let δ' : ℝ := min (δ / 2) (s / 2)
    have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
    have hδ'_lt_s : δ' < s := (min_le_right _ _).trans_lt (by linarith)
    have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans (by linarith)
    let s' : ℝ := s - δ'
    have hs'_mem : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    have hsum_le : empiricalCdfOfFintype u t + empiricalCdfOfFintype v s' ≤ 1 := by
      rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, Fintype.card_fin,
        ← mul_add, ← Finset.sum_add_distrib]
      have hterm : ∀ r : Fin n, (Iic t).indicator (1 : ℝ → ℝ) (u r) +
          (Iic s').indicator (1 : ℝ → ℝ) (v r) ≤ 1 := fun r ↦ by
        by_cases h1 : u r ≤ t
        · have h2 : ¬ v r ≤ s' := by dsimp only [v, s', s]; linarith
          simp [Set.indicator, h1, h2]
        · by_cases h2 : v r ≤ s' <;> simp [Set.indicator, h1, h2]
      calc (n : ℝ)⁻¹ * ∑ r : Fin n, ((Iic t).indicator (1 : ℝ → ℝ) (u r) +
              (Iic s').indicator (1 : ℝ → ℝ) (v r))
          ≤ (n : ℝ)⁻¹ * ∑ _r : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (inv_nonneg.mpr hnR.le)
        _ = 1 := by simp [inv_mul_cancel₀ hnR.ne']
    have hs'_le_sup := le_csSup hbdd ⟨s', hs'_mem, rfl⟩
    dsimp only [s', s] at hsum_le hs'_le_sup; linarith

end TwoSidedDKW

end ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section ConsolidatedDkw

/-- Optimal martingale tilt / Cramér–Chernoff multiplier for Massart's DKW inequality:
for every `ε ∈ (0, 1)`, there exists `c > 0` such that
`2 * ε ^ 2 ≤ (s + ε) * log (1 + c / s) - log (1 + c)` for all `s ∈ (0, 1 - ε]`. -/
theorem exists_dkw_martingale_tilt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Set.Ioc (0 : ℝ) (1 - ε),
      2 * ε ^ 2 ≤ (s + ε) * Real.log (1 + c / s) - Real.log (1 + c) := by
  obtain ⟨c, hc0, hc⟩ := _root_.ProbabilityTheory.exists_dkw_martingale_tilt_aux hε0 hε1
  exact ⟨c, hc0, fun s hs ↦ hc s hs.1 hs.2⟩

private lemma bddAbove_range_cdf_sub (μ ν : Measure ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; linarith [cdf_le_one μ t, cdf_nonneg ν t]⟩

/-- Countable rational supremum representation for one-sided CDF differences:
$\sup_{t \in \mathbb{R}} (F_\mu(t) - F_\nu(t)) = \sup_{q \in \mathbb{Q}} (F_\mu(q) - F_\nu(q))$. -/
theorem sSup_cdf_sub_eq_sSup_rat (μ ν : Measure ℝ) :
    sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) =
      sSup (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; linarith [cdf_le_one μ q, cdf_nonneg ν q]⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le)) (Eventually.of_forall fun k ↦ (hq1 k).le)
    exact le_of_tendsto ((((cdf μ).right_continuous t).tendsto.comp hq_lim).sub
        (((cdf ν).right_continuous t).tendsto.comp hq_lim))
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦
      hq ▸ le_csSup (bddAbove_range_cdf_sub μ ν) ⟨q, rfl⟩

/-- Decomposition of `kolmogorovSmirnovDist` into the maximum of the upper and lower one-sided
CDF suprema. -/
theorem kolmogorovSmirnovDist_eq_max_sSup (μ ν : Measure ℝ) :
    kolmogorovSmirnovDist μ ν =
      max (sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t))
        (sSup (Set.range fun t : ℝ ↦ cdf ν t - cdf μ t)) := by
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]; intro t; rw [abs_sub_le_iff]
    exact ⟨(le_csSup (bddAbove_range_cdf_sub μ ν) ⟨t, rfl⟩).trans (le_max_left _ _),
      (le_csSup (bddAbove_range_cdf_sub ν μ) ⟨t, rfl⟩).trans (le_max_right _ _)⟩
  · refine max_le (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν t)
    · rintro _ ⟨t, rfl⟩; dsimp only; rw [← neg_sub]
      exact (neg_le_abs _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν t)

/-- Measurability of the upper one-sided empirical CDF supremum
$x \mapsto \sup_{t \in \mathbb{R}} (\hat{F}_x(t) - F_\nu(t))$ on $\mathbb{R}^\kappa$. -/
theorem measurable_sSup_empiricalCdfOfFintype_sub_cdf
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf ν t)) := by
  simp_rw [empiricalCdfOfFintype_def, sSup_cdf_sub_eq_sSup_rat, ← empiricalCdfOfFintype_def,
    sSup_range]
  exact Measurable.iSup fun q : ℚ ↦
    (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const

/-- Measurability of the lower one-sided empirical CDF supremum
$x \mapsto \sup_{t \in \mathbb{R}} (F_\nu(t) - \hat{F}_x(t))$ on $\mathbb{R}^\kappa$. -/
theorem measurable_sSup_cdf_sub_empiricalCdfOfFintype
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ cdf ν t - empiricalCdfOfFintype x t)) := by
  simp_rw [empiricalCdfOfFintype_def, sSup_cdf_sub_eq_sSup_rat, ← empiricalCdfOfFintype_def,
    sSup_range]
  exact Measurable.iSup fun q : ℚ ↦
    measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))

private lemma empiricalCdfOfFintype_quantile_comp {κ : Type*} [Fintype κ] [Nonempty κ]
    (μ : Measure ℝ) {n : ℕ} [NeZero n] (e : Fin n ≃ κ) {u : Fin n → ℝ}
    (hu : ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    empiricalCdfOfFintype (fun i ↦ μ.quantile (u (e.symm i))) t =
      empiricalCdfOfFintype u (cdf μ t) := by
  have hn : n = Fintype.card κ := (Fintype.card_fin n).symm.trans (Fintype.card_congr e)
  rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, Fintype.card_fin, ← hn,
    ← Equiv.sum_comp e (fun i ↦ (Iic t).indicator (1 : ℝ → ℝ) (μ.quantile (u (e.symm i))))]
  simp only [Equiv.symm_apply_apply]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hiff := Measure.quantile_le_iff μ (hu r).1 (hu r).2 (x := t)
  by_cases h : u r ≤ cdf μ t <;> simp [Set.indicator, h, hiff]

private lemma measureReal_unif_quantile_le {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : κ → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ) {Φ : (κ → ℝ) → ℝ}
    (hΦ : Measurable Φ) {ε : ℝ} (hε : 0 ≤ ε)
    (eRefl : (Fin (Fintype.card κ) → ℝ) ≃ᵐ (Fin (Fintype.card κ) → ℝ))
    (he_mp : MeasurePreserving eRefl
      (Measure.pi fun _ : Fin (Fintype.card κ) ↦ _root_.ProbabilityTheory.unifMeasure)
      (Measure.pi fun _ : Fin (Fintype.card κ) ↦ _root_.ProbabilityTheory.unifMeasure))
    (hsingle : ∀ (e : Fin (Fintype.card κ) ≃ κ) (u : Fin (Fintype.card κ) → ℝ),
      (∀ r, u r ∈ Ioo (0 : ℝ) 1) → ε ≤ Φ (fun i ↦ μ.quantile (u (e.symm i))) →
        ε ≤ sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype (eRefl u) s) '' Icc (0 : ℝ) 1)) :
    P.real {ω | ε ≤ Φ (fun i ↦ X i ω)} ≤ Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  let n : ℕ := Fintype.card κ
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ _root_.ProbabilityTheory.unifMeasure
  have : IsProbabilityMeasure _root_.ProbabilityTheory.unifMeasure :=
    _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
  let Y : Fin n → Ω → ℝ := fun j ω ↦ X (e j) ω
  have hY_map : P.map (fun ω j ↦ Y j ω) = Measure.pi (fun _ : Fin n ↦ μ) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ hmeas (e j)).mp (hindep.precomp e.injective)]
    congr 1; funext j; exact hmap (e j)
  let qMap : (Fin n → ℝ) → (Fin n → ℝ) := fun u j ↦ μ.quantile (u j)
  have hqMap_meas : Measurable qMap :=
    measurable_pi_iff.mpr fun j ↦ μ.measurable_quantile.comp (measurable_pi_apply j)
  have hqMap_law : U.map qMap = Measure.pi fun _ : Fin n ↦ μ :=
    (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ μ.measurePreserving_quantile).map_eq
  let S : Set (Fin n → ℝ) := {y | ε ≤ Φ (fun i ↦ y (e.symm i))}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (hΦ.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)))
  rw [show {ω | ε ≤ Φ (fun i ↦ X i ω)} = (fun ω j ↦ Y j ω) ⁻¹' S from by ext ω; simp [S, Y],
    measureReal_def, ← Measure.map_apply_of_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ hmeas (e j)) hS_meas,
    hY_map, ← hqMap_law, Measure.map_apply hqMap_meas hS_meas, ← measureReal_def]
  let Dminus : (Fin n → ℝ) → ℝ := fun u ↦
    sSup ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1)
  have hsub : qMap ⁻¹' S ⊆ (eRefl ⁻¹' {u : Fin n → ℝ | ε ≤ Dminus u}) ∪
      {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} := fun u hu ↦
    if hall : ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1 then Or.inl (hsingle e u hall hu) else Or.inr hall
  have hnull : U.real {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} = 0 := by
    rw [Measure.real, show U {u : Fin n → ℝ | ¬ ∀ r : Fin n, u r ∈ Ioo (0 : ℝ) 1} = 0 from by
      simpa [ae_iff] using _root_.ProbabilityTheory.ae_mem_Ioo_pi n, ENNReal.toReal_zero]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
    rw [hnull, add_zero]
    rw [measureReal_def, he_mp.measure_preimage_emb eRefl.measurableEmbedding _, ← measureReal_def]
    exact _root_.ProbabilityTheory.measureReal_sup_sub_empiricalCdf_ge_le (n := n) hε))

/-- **One-sided DKW–Massart inequality (lower non-strict tail)**: for any Borel probability measure
`μ` on `ℝ`, any nonempty finite index set `κ`, any independent `μ`-distributed `AEMeasurable`
real random variables `X : κ → Ω → ℝ`, and every `ε ≥ 0`,
`P.real {ω | ε ≤ sSup (Set.range fun t ↦ cdf μ t - empiricalCdfOfFintype (X · ω) t)} ≤
exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
        cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure _root_.ProbabilityTheory.unifMeasure :=
    _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
  have : NeZero (Fintype.card κ) := ⟨Fintype.card_pos.ne'⟩
  refine measureReal_unif_quantile_le hmeas hindep hmap
    (measurable_sSup_cdf_sub_empiricalCdfOfFintype μ) hε (MeasurableEquiv.refl _)
    (MeasurePreserving.id _) fun e u hall hu ↦ ?_
  refine hu.trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨t, rfl⟩; dsimp only
  have hbdd : BddAbove ((fun s : ℝ ↦ s - empiricalCdfOfFintype u s) '' Icc (0 : ℝ) 1) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; linarith [hs.2, empiricalCdfOfFintype_nonneg u s]⟩
  rw [empiricalCdfOfFintype_quantile_comp μ e hall t]
  exact le_csSup hbdd ⟨cdf μ t, ⟨cdf_nonneg μ t, cdf_le_one μ t⟩, rfl⟩

/-- **One-sided DKW–Massart inequality (lower strict tail)**: for any Borel probability measure
`μ` on `ℝ`, any nonempty finite index set `κ`, any independent `μ`-distributed `AEMeasurable`
real random variables `X : κ → Ω → ℝ`, and every `ε ≥ 0`,
`P.real {ω | ε < sSup (Set.range fun t ↦ cdf μ t - empiricalCdfOfFintype (X · ω) t)} ≤
exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < sSup (Set.range fun t : ℝ ↦
        cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le hmeas hindep hmap hε)

/-- **One-sided DKW–Massart inequality (upper non-strict tail)**: for any Borel probability measure
`μ` on `ℝ`, any nonempty finite index set `κ`, any independent `μ`-distributed `AEMeasurable`
real random variables `X : κ → Ω → ℝ`, and every `ε ≥ 0`,
`P.real {ω | ε ≤ sSup (Set.range fun t ↦ empiricalCdfOfFintype (X · ω) t - cdf μ t)} ≤
exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf μ t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure _root_.ProbabilityTheory.unifMeasure :=
    _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
  have : NeZero (Fintype.card κ) := ⟨Fintype.card_pos.ne'⟩
  refine measureReal_unif_quantile_le hmeas hindep hmap
    (measurable_sSup_empiricalCdfOfFintype_sub_cdf μ) hε
    (MeasurableEquiv.piCongrRight (fun _ ↦ MeasurableEquiv.subLeft (1 : ℝ)))
    (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      _root_.ProbabilityTheory.measurePreserving_one_sub_unifMeasure)
    fun e u hall hu ↦ ?_
  refine hu.trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨t, rfl⟩; dsimp only
  have hbdd : BddAbove ((fun s : ℝ ↦ empiricalCdfOfFintype u s - s) '' Icc (0 : ℝ) 1) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; linarith [hs.1, empiricalCdfOfFintype_le_one u s]⟩
  rw [empiricalCdfOfFintype_quantile_comp μ e hall t]
  exact (le_csSup hbdd ⟨cdf μ t, ⟨cdf_nonneg μ t, cdf_le_one μ t⟩, rfl⟩).trans
    (_root_.ProbabilityTheory.sup_empiricalCdf_sub_le_reflect u hall)

/-- **One-sided DKW–Massart inequality (upper strict tail)**: for any Borel probability measure
`μ` on `ℝ`, any nonempty finite index set `κ`, any independent `μ`-distributed `AEMeasurable`
real random variables `X : κ → Ω → ℝ`, and every `ε ≥ 0`,
`P.real {ω | ε < sSup (Set.range fun t ↦ empiricalCdfOfFintype (X · ω) t - cdf μ t)} ≤
exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf μ t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le hmeas hindep hmap hε)

/-- **Massart's tight Dvoretzky–Kiefer–Wolfowitz inequality** (non-strict tail, `AEMeasurable`
form): `P.real {ω | ε ≤ kolmogorovSmirnovDist (empiricalMeasureOfFintype (X · ω)) μ} ≤
2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_ge_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) μ} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hsub : {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) μ} ⊆
      {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
          empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf μ t)} ∪
        {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
          cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} := by
    intro ω hω
    have hks := kolmogorovSmirnovDist_eq_max_sSup
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) μ
    simp_rw [← empiricalCdfOfFintype_def] at hks
    rw [Set.mem_ofPred_eq, hks] at hω; exact le_max_iff.mp hω
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le hmeas hindep hmap hε,
    measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le hmeas hindep hmap hε]

/-- **Massart's tight Dvoretzky–Kiefer–Wolfowitz inequality** (strict tail):
`P.real {ω | ε < kolmogorovSmirnovDist (empiricalMeasureOfFintype (X · ω)) μ} ≤
2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_gt_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) μ} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (measureReal_kolmogorovSmirnovDist_ge_le hmeas hindep hmap hε)

/-- Product-measure specialization of the one-sided upper DKW–Massart inequality on `μ^κ`. -/
theorem measureReal_pi_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ μ).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf μ t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ μ) i).map_eq) hε

/-- Product-measure specialization of the one-sided lower DKW–Massart inequality on `μ^κ`. -/
theorem measureReal_pi_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ μ).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf μ t - empiricalCdfOfFintype x t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ μ) i).map_eq) hε

/-- Product-measure specialization of Massart's closed two-sided DKW inequality on `μ^κ`. -/
theorem measureReal_pi_kolmogorovSmirnovDist_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ μ).real
        {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) μ} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_kolmogorovSmirnovDist_ge_le
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ μ) i).map_eq) hε

/-- Product-measure specialization of Massart's strict two-sided DKW inequality on `μ^κ`. -/
theorem measureReal_pi_kolmogorovSmirnovDist_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ μ).real
        {x : κ → ℝ | ε < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) μ} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_kolmogorovSmirnovDist_gt_le
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ μ) i).map_eq) hε

end ConsolidatedDkw

section Witnesses

-- Non-vacuity witness: `n = 100`, `ε = 1 / 5` gives exceedance `≤ 2 * exp (-8) < 1`.
example :
    let U : Measure ℝ := _root_.ProbabilityTheory.unifMeasure
    let _ : IsProbabilityMeasure U := _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
    (Measure.pi fun _ : Fin 100 ↦ U).real
        {x : Fin 100 → ℝ | (1 / 5 : ℝ) ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) U} ≤
      2 * Real.exp (-8) ∧ 2 * Real.exp (-8) < 1 := by
  let U : Measure ℝ := _root_.ProbabilityTheory.unifMeasure
  have : IsProbabilityMeasure U := _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
  refine ⟨(measureReal_pi_kolmogorovSmirnovDist_ge_le (κ := Fin 100) U
    (by positivity)).trans_eq (by simp only [Fintype.card_fin]; norm_num), ?_⟩
  have he8 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  rw [show (-8 : ℝ) = -(8 : ℝ) from rfl, Real.exp_neg, inv_eq_one_div]
  have := one_div_le_one_div_of_le (by norm_num) he8; linarith

-- Sharpness witness for the exponent constant `2`: at `n = 1` and `ε = 1 / 2` under `Unif(0, 1)`,
-- the one-sided exceedance probability is at least `1 / 2 > exp (-4 * 1 * (1 / 2)^2)`.
example :
    let U : Measure ℝ := _root_.ProbabilityTheory.unifMeasure
    let _ : IsProbabilityMeasure U := _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 1 ↦ U).real
        {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf U t} ∧
      Real.exp (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) <
        (Measure.pi fun _ : Fin 1 ↦ U).real
          {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf U t} := by
  let U : Measure ℝ := _root_.ProbabilityTheory.unifMeasure
  have : IsProbabilityMeasure U := _root_.ProbabilityTheory.isProbabilityMeasure_unifMeasure
  have hcdf_half : cdf U (1 / 2) = 1 / 2 := by
    dsimp only [U]; rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic (1 / 2 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 (1 / 2) from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, by linarith⟩⟩,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hsub : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} ⊆
      {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf U t} := fun x hx ↦
    ⟨1 / 2, by rw [empiricalCdfOfFintype_apply, Fintype.card_fin, Fin.sum_univ_one,
      Set.indicator_of_mem (by simpa using hx : x 0 ∈ Set.Iic (1 / 2)), Pi.one_apply,
      Nat.cast_one, inv_one, one_mul, hcdf_half]; norm_num⟩
  have hval : (Measure.pi fun _ : Fin 1 ↦ U).real {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} = 1 / 2 := by
    change (Measure.pi fun _ : Fin 1 ↦ U).real ((fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Iic (1 / 2)) =
      1 / 2
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin 1 ↦ U) 0).map_eq, ← measureReal_def,
      ← cdf_eq_real, hcdf_half]
  have hge := hval.symm.trans_le (measureReal_mono hsub)
  have hexp : Real.exp (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) < 1 / 2 := by
    rw [show (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) = -1 by norm_num, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith
    linarith
  exact ⟨hge, hexp.trans_le hge⟩

end Witnesses
end PaperLib.ProbabilityTheory

namespace ProbabilityTheory
/-- **Massart's tight Dvoretzky–Kiefer–Wolfowitz inequality** (Massart 1990, Theorem 1):
for any Borel probability measure `μ` on `ℝ`, any nonempty finite index set `κ`, any independent
`μ`-distributed measurable real random variables `X : κ → Ω → ℝ`, and every `ε ≥ 0`,
`P.real {ω | ε ≤ kolmogorovSmirnovDist (empiricalMeasureOfFintype (X · ω)) μ} ≤
2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem dvoretzkyKieferWolfowitz_massart {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) μ} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le
    (fun i ↦ (hmeas i).aemeasurable) hindep hmap hε

/-- Massart's tight Dvoretzky–Kiefer–Wolfowitz confidence radius at sample size `n` and failure
probability `δ`: $\eta_n(\delta) = \sqrt{\log(2 / \delta) / (2 n)}$. -/
@[expose] def dkwRadius (n : ℕ) (δ : ℝ) : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))

lemma dkwRadius_def (n : ℕ) (δ : ℝ) :
    dkwRadius n δ = Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ))) := rfl

lemma dkwRadius_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ dkwRadius n δ := Real.sqrt_nonneg _

/-- Calibration of `dkwRadius`: for any Borel probability measure `μ` on `ℝ`, any nonempty finite
sample of i.i.d. `μ`-distributed real random variables `(X_i)_{i ∈ κ}`, and any `δ ∈ (0, 2]`,
the empirical Kolmogorov–Smirnov distance exceeds `dkwRadius (Fintype.card κ) δ` with probability
at most `δ`. -/
theorem measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (hmap : ∀ i, P.map (X i) = μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    P.real {ω | dkwRadius (Fintype.card κ) δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) μ} ≤ δ := by
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  refine (dvoretzkyKieferWolfowitz_massart hmeas hindep hmap
    (dkwRadius_nonneg (Fintype.card κ) δ)).trans_eq ?_
  rw [dkwRadius_def, Real.sq_sqrt (by positivity),
    show -2 * (Fintype.card κ : ℝ) * (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ))) =
      -Real.log (2 / δ) by field_simp, ← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  ring

end ProbabilityTheory
