/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ExponentialTakagi.Basic
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Regularity and Box-Counting Dimension of Exponential Takagi Graphs

This module establishes the Lipschitz and Hölder regularity regimes of `Real.expTakagi r` and
computes the exact lower and upper box-counting dimensions of `Real.expTakagiGraph r` over $[0, 1]$
across the full parameter range $0 \le r < 1$:

- **Lipschitz regime ($0 \le r < 1/2$, and more generally $|r| < 1/2$)**: `Real.expTakagi r` is
  globally $(1 - 2|r|)^{-1}$-Lipschitz, so the graph embedding $x \mapsto (x, \Psi_r(x))$ is
  bi-Lipschitz and
  $$\underline{\dim}_{\mathrm{B}}(\Gamma_r) = \overline{\dim}_{\mathrm{B}}(\Gamma_r) = 1.$$
- **Critical and fractal regime ($1/2 \le r < 1$)**: for $1/2 < r < 1$, `Real.expTakagi r` is
  globally $\alpha$-Hölder continuous with $\alpha = -\log r / \log 2$, while dyadic cell
  oscillation bounds and a $(2\varepsilon)$-separated intermediate-value grid yield
  $$\underline{\dim}_{\mathrm{B}}(\Gamma_r) = \overline{\dim}_{\mathrm{B}}(\Gamma_r)
    = 2 + \frac{\log r}{\log 2},$$
  recovering dimension $1$ at the classical Takagi parameter $r = 1/2$ and $\log 3 / \log 2$ at
  $r = 3/4$.

## Main declarations

- `Real.lipschitzWith_expTakagi`, `Real.biLipschitzWith_expTakagiGraphMap`,
  `Real.abs_expTakagi_sub_le_partial_add_tail`, `Real.holderWith_expTakagi`: global Lipschitz
  continuity for $|r| < 1/2$, dyadic scale decomposition, and $\alpha$-Hölder continuity with
  $\alpha = -\log r / \log 2$ for $1/2 < r < 1$.
- `Real.one_le_lowerBoxDim_expTakagiGraph`: unconditional projection lower bound
  $1 \le \underline{\dim}_{\mathrm{B}}(\Gamma_r)$ for every $r \in \mathbb{R}$.
- `Real.upperBoxDim_expTakagiGraph_of_abs_lt_half`,
  `Real.lowerBoxDim_expTakagiGraph_of_abs_lt_half`,
  `Real.upperBoxDim_expTakagiGraph_of_lt_half`,
  `Real.lowerBoxDim_expTakagiGraph_of_lt_half`,
  `Real.lowerBoxDim_eq_upperBoxDim_expTakagiGraph_of_lt_half`: exact dimension $1$ in the
  Lipschitz regime $0 \le r < 1/2$.
- `Real.upperBoxDim_expTakagiGraph_half`, `Real.lowerBoxDim_expTakagiGraph_half`,
  `Real.upperBoxDim_expTakagiGraph_of_half_lt`, `Real.lowerBoxDim_expTakagiGraph_of_half_lt`,
  `Real.upperBoxDim_expTakagiGraph_of_half_le`, `Real.lowerBoxDim_expTakagiGraph_of_half_le`,
  `Real.lowerBoxDim_eq_upperBoxDim_expTakagiGraph_of_half_le`: exact dimension
  $2 + \log r / \log 2$ across $1/2 \le r < 1$.
- `Real.upperBoxDim_expTakagiGraph`, `Real.lowerBoxDim_expTakagiGraph`,
  `Real.lowerBoxDim_eq_upperBoxDim_expTakagiGraph`,
  `Real.one_lt_lowerBoxDim_expTakagiGraph_of_half_lt`,
  `Real.upperBoxDim_expTakagiGraph_lt_two`,
  `Real.strictMonoOn_upperBoxDim_expTakagiGraph`,
  `Real.strictMonoOn_lowerBoxDim_expTakagiGraph`,
  `Real.boxDim_expTakagiGraph_three_fourths`: unified piecewise dimension theorem for $0 \le r < 1$,
  strict interior bounds $1 < \dim_{\mathrm{B}}(\Gamma_r) < 2$, strict monotonicity on
  $[1/2, 1)$, and exact evaluation $\log 3 / \log 2$ at $r = 3/4$.

- `Real.one_le_dimH_expTakagiGraph`, `Real.dimH_le_boxDim_expTakagiGraph`,
  `Real.dimH_expTakagiGraph_of_abs_lt_half`, `Real.dimH_expTakagiGraph_half`,
  `Real.dimH_expTakagiGraph_of_le_half`: Hausdorff dimension projection lower bound, box-counting
  upper comparison, and exact Hausdorff dimension $1$ across $|r| \le 1/2$.

## References

* Javier Rodríguez-Cuadrado, Jesús San Martín, *The Takagi Curve and the $\beta$-Cantor Function
  from Mechanical Laws*, arXiv:2012.01005 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Real

/-! ### Lipschitz and Hölder Regularity of `Real.expTakagi` -/

section Regularity

private lemma abs_expTakagiPartial_sub_le (r : ℝ) (N : ℕ) (x y : ℝ) :
    |expTakagiPartial r N x - expTakagiPartial r N y| ≤
      (∑ n ∈ Finset.range N, (2 * |r|) ^ n) * |x - y| := by
  simp only [expTakagiPartial_def, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul, abs_pow]
  have hlip :=
    (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_distToInt) ((2 : ℝ) ^ n * x) ((2 : ℝ) ^ n * y)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hlip
  calc |r| ^ n * |distToInt ((2 : ℝ) ^ n * x) - distToInt ((2 : ℝ) ^ n * y)|
    _ ≤ |r| ^ n * ((2 : ℝ) ^ n * |x - y|) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = (2 * |r|) ^ n * |x - y| := by
        rw [mul_pow]
        ring

/-- For `|r| < 1 / 2`, `Real.expTakagi r` is globally Lipschitz with constant
`(1 - 2 * |r|)⁻¹`. -/
theorem lipschitzWith_expTakagi {r : ℝ} (hr : |r| < 1 / 2) :
    LipschitzWith (Real.toNNReal (1 / (1 - 2 * |r|))) (expTakagi r) := by
  have hr1 : |r| < 1 := by linarith
  have hden : 0 < 1 - 2 * |r| := by linarith
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg zero_le_one hden.le)]
  have htend : Tendsto
      (fun N : ℕ ↦ |expTakagiPartial r N x - expTakagiPartial r N y|) atTop
      (𝓝 |expTakagi r x - expTakagi r y|) := by
    have hx := (summable_expTakagi_term hr1 x).hasSum.tendsto_sum_nat
    have hy := (summable_expTakagi_term hr1 y).hasSum.tendsto_sum_nat
    simpa only [← expTakagiPartial_def, ← expTakagi_def] using (hx.sub hy).abs
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  refine (abs_expTakagiPartial_sub_le r N x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h2r_nonneg : 0 ≤ 2 * |r| := mul_nonneg zero_le_two (abs_nonneg r)
  have hsumm : Summable fun n : ℕ ↦ (2 * |r|) ^ n :=
    summable_geometric_of_lt_one h2r_nonneg (by linarith)
  exact ((hsumm.sum_le_tsum (Finset.range N) (fun n _ ↦ pow_nonneg h2r_nonneg n)).trans_eq
    (tsum_geometric_of_lt_one h2r_nonneg (by linarith))).trans_eq (one_div _).symm

/-- For `|r| < 1 / 2`, the graph map `x ↦ (x, expTakagi r x)` is globally
`(1, (1 - 2 * |r|)⁻¹)`-bi-Lipschitz from `ℝ` to `ℝ × ℝ`. -/
theorem biLipschitzWith_expTakagiGraphMap {r : ℝ} (hr : |r| < 1 / 2) :
    BiLipschitzWith 1 (Real.toNNReal (1 / (1 - 2 * |r|)))
      (fun x : ℝ ↦ (x, expTakagi r x)) := by
  rw [biLipschitzWith_iff]
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [ENNReal.coe_one, one_mul, Prod.edist_eq]
    exact le_max_left _ _
  · have hden : 0 < 1 - 2 * |r| := by linarith
    have h1L : (1 : ℝ≥0) ≤ Real.toNNReal (1 / (1 - 2 * |r|)) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one,
        Real.coe_toNNReal _ (div_nonneg zero_le_one hden.le)]
      exact one_le_one_div hden (by linarith [abs_nonneg r])
    have hprod := (LipschitzWith.id.weaken h1L).prodMk (lipschitzWith_expTakagi hr)
    rw [max_self] at hprod
    exact hprod

/-- Incremental oscillation decomposition for `Real.expTakagi r`: for `|r| < 1` and any `m : ℕ`,
`|expTakagi r x - expTakagi r y| ≤`
`(∑ n ∈ Finset.range m, (2 * |r|) ^ n) * |x - y| + |r| ^ m / (1 - |r|)`. -/
theorem abs_expTakagi_sub_le_partial_add_tail {r : ℝ} (hr : |r| < 1) (m : ℕ) (x y : ℝ) :
    |expTakagi r x - expTakagi r y| ≤
      (∑ n ∈ Finset.range m, (2 * |r|) ^ n) * |x - y| + |r| ^ m / (1 - |r|) := by
  have hsplit : expTakagi r x - expTakagi r y =
      (expTakagiPartial r m x - expTakagiPartial r m y) +
        ((expTakagi r x - expTakagiPartial r m x) -
          (expTakagi r y - expTakagiPartial r m y)) := by ring
  rw [hsplit]
  have h1 := abs_expTakagiPartial_sub_le r m x y
  have h2 := abs_expTakagi_sub_expTakagiPartial_le hr m x
  have h3 := abs_expTakagi_sub_expTakagiPartial_le hr m y
  have htri1 := abs_add_le (expTakagiPartial r m x - expTakagiPartial r m y)
    ((expTakagi r x - expTakagiPartial r m x) - (expTakagi r y - expTakagiPartial r m y))
  have htri2 := abs_sub (expTakagi r x - expTakagiPartial r m x)
    (expTakagi r y - expTakagiPartial r m y)
  have htail : |r| ^ m / (2 * (1 - |r|)) + |r| ^ m / (2 * (1 - |r|)) = |r| ^ m / (1 - |r|) := by
    field_simp [(sub_pos.mpr hr).ne']
    norm_num
  linarith

private lemma abs_expTakagi_half_sub_le_of_le (m : ℕ) {x y : ℝ}
    (hxy : |x - y| ≤ (1 / 2 : ℝ) ^ m) :
    |expTakagi (1 / 2) x - expTakagi (1 / 2) y| ≤ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
  have h := abs_expTakagi_sub_le_partial_add_tail (by norm_num : |(1 / 2 : ℝ)| < 1) m x y
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [habs] at h
  have hsum : (∑ _n ∈ Finset.range m, (2 * ((1 : ℝ) / 2)) ^ _n) = (m : ℝ) := by
    simp
  rw [hsum] at h
  have hmul : (m : ℝ) * |x - y| ≤ (m : ℝ) * (1 / 2 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg m)
  have hdiv : ((1 : ℝ) / 2) ^ m / (1 - 1 / 2) = 2 * (1 / 2 : ℝ) ^ m := by ring
  linarith

private lemma abs_expTakagi_sub_le_rpow_of_le {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) (m : ℕ)
    {x y : ℝ} (hxy : |x - y| ≤ (1 / 2 : ℝ) ^ m) :
    |expTakagi r x - expTakagi r y| ≤ (1 / (2 * r - 1) + 1 / (1 - r)) * r ^ m := by
  have hr_pos : 0 < r := by linarith
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h := abs_expTakagi_sub_le_partial_add_tail hr_abs m x y
  rw [abs_of_pos hr_pos] at h
  have h2r_gt : 1 < 2 * r := by linarith
  have h2r_sub : 0 < 2 * r - 1 := by linarith
  have hgeom : (∑ n ∈ Finset.range m, (2 * r) ^ n) ≤ (2 * r) ^ m / (2 * r - 1) := by
    rw [geom_sum_eq h2r_gt.ne']
    exact div_le_div_of_nonneg_right (by linarith) h2r_sub.le
  have hpart : (∑ n ∈ Finset.range m, (2 * r) ^ n) * |x - y| ≤ r ^ m / (2 * r - 1) := by
    calc (∑ n ∈ Finset.range m, (2 * r) ^ n) * |x - y|
      _ ≤ ((2 * r) ^ m / (2 * r - 1)) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul hgeom hxy (abs_nonneg _) (by positivity)
      _ = r ^ m / (2 * r - 1) := by
          rw [div_mul_eq_mul_div, ← mul_pow, show (2 * r) * (1 / 2 : ℝ) = r by ring]
  have heq : r ^ m / (2 * r - 1) + r ^ m / (1 - r) =
      (1 / (2 * r - 1) + 1 / (1 - r)) * r ^ m := by ring
  linarith

/-- For `1 / 2 < r < 1`, `Real.expTakagi r` is globally `α`-Hölder continuous with exponent
`α = -Real.log r / Real.log 2`. -/
theorem holderWith_expTakagi {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, HolderWith C (Real.toNNReal (-Real.log r / Real.log 2)) (expTakagi r) := by
  have hr_pos : 0 < r := by linarith
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr1
  have hα_pos : 0 < -Real.log r / Real.log 2 := div_pos (neg_pos.mpr hlogr_neg) hlog2
  let α : ℝ≥0 := Real.toNNReal (-Real.log r / Real.log 2)
  have hα_coe : (α : ℝ) = -Real.log r / Real.log 2 := Real.coe_toNNReal _ hα_pos.le
  let K₁ : ℝ := 1 / (1 - r)
  let K₂ : ℝ := (1 / (2 * r - 1) + 1 / (1 - r)) / r
  let C : ℝ≥0 := Real.toNNReal (max K₁ K₂)
  have hC_ge_K₁ : K₁ ≤ (C : ℝ) :=
    (le_max_left K₁ K₂).trans (Real.le_coe_toNNReal (max K₁ K₂))
  have hC_ge_K₂ : K₂ ≤ (C : ℝ) :=
    (le_max_right K₁ K₂).trans (Real.le_coe_toNNReal (max K₁ K₂))
  refine ⟨C, fun x y ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  rcases eq_or_ne x y with rfl | hxy_ne
  · simp
  have hd_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy_ne)
  have h_dist_le : |expTakagi r x - expTakagi r y| ≤ (C : ℝ) * |x - y| ^ (α : ℝ) := by
    rcases le_or_gt 1 |x - y| with hd_ge | hd_lt
    · have h1_le : 1 ≤ |x - y| ^ (α : ℝ) := Real.one_le_rpow hd_ge α.coe_nonneg
      have habs_le : |expTakagi r x - expTakagi r y| ≤ K₁ := by
        have hx := abs_expTakagi_le hr_abs x
        have hy := abs_expTakagi_le hr_abs y
        rw [abs_of_pos hr_pos] at hx hy
        have hsum_eq : 1 / (2 * (1 - r)) + 1 / (2 * (1 - r)) = 1 / (1 - r) := by
          field_simp [(sub_pos.mpr hr1).ne']
          norm_num
        dsimp [K₁]
        linarith [abs_sub (expTakagi r x) (expTakagi r y)]
      calc |expTakagi r x - expTakagi r y|
        _ ≤ K₁ := habs_le
        _ ≤ (C : ℝ) := hC_ge_K₁
        _ = (C : ℝ) * 1 := (mul_one _).symm
        _ ≤ (C : ℝ) * |x - y| ^ (α : ℝ) := mul_le_mul_of_nonneg_left h1_le C.coe_nonneg
    · have hinv_gt : 1 < 1 / |x - y| := one_lt_one_div hd_pos hd_lt
      have hratio_pos : 0 < Real.log (1 / |x - y|) / Real.log 2 :=
        div_pos (Real.log_pos hinv_gt) hlog2
      let m : ℕ := Nat.floor (Real.log (1 / |x - y|) / Real.log 2)
      have hm_le : (m : ℝ) * Real.log 2 ≤ Real.log (1 / |x - y|) :=
        (le_div_iff₀ hlog2).mp (Nat.floor_le hratio_pos.le)
      have hlt_m1 : Real.log (1 / |x - y|) < ((m : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
      have h2m_le : (2 : ℝ) ^ m ≤ 1 / |x - y| := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
          ← Real.exp_log (by positivity : (0 : ℝ) < 1 / |x - y|), Real.log_pow]
        exact Real.exp_le_exp.mpr hm_le
      have hlt_2m1 : 1 / |x - y| < (2 : ℝ) ^ (m + 1) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / |x - y|),
          ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)), Real.log_pow]
        push_cast
        exact Real.exp_lt_exp.mpr hlt_m1
      have hd_le_halfm : |x - y| ≤ (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow, ← one_div]
        exact (le_one_div hd_pos (by positivity)).mpr h2m_le
      have hhalfm_lt : (1 / 2 : ℝ) ^ m < 2 * |x - y| := by
        have hlt_inv : (1 / 2 : ℝ) ^ (m + 1) < |x - y| := by
          rw [one_div, inv_pow]
          exact inv_lt_of_inv_lt₀ hd_pos (by simpa only [one_div] using hlt_2m1)
        rw [pow_succ] at hlt_inv
        linarith
      have hr_pow_eq : r ^ m = ((1 / 2 : ℝ) ^ m) ^ (α : ℝ) := by
        have hhalf_rpow : (1 / 2 : ℝ) ^ (α : ℝ) = r := by
          rw [hα_coe, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
            neg_div, neg_neg, Real.rpow_def_of_pos two_pos,
            mul_div_cancel₀ _ hlog2.ne', Real.exp_log hr_pos]
        rw [← Real.rpow_natCast r m, ← Real.rpow_natCast (1 / 2 : ℝ) m,
          ← Real.rpow_mul (by positivity), mul_comm (m : ℝ), Real.rpow_mul (by positivity),
          hhalf_rpow]
      have hrm_le : r ^ m ≤ r⁻¹ * |x - y| ^ (α : ℝ) := by
        rw [hr_pow_eq]
        calc ((1 / 2 : ℝ) ^ m) ^ (α : ℝ)
          _ ≤ (2 * |x - y|) ^ (α : ℝ) :=
              Real.rpow_le_rpow (by positivity) hhalfm_lt.le α.coe_nonneg
          _ = (2 : ℝ) ^ (α : ℝ) * |x - y| ^ (α : ℝ) :=
              Real.mul_rpow zero_le_two hd_pos.le
          _ = r⁻¹ * |x - y| ^ (α : ℝ) := by
              congr 1
              rw [hα_coe, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2.ne',
                Real.exp_neg, Real.exp_log hr_pos]
      have hCr_nonneg : 0 ≤ 1 / (2 * r - 1) + 1 / (1 - r) :=
        add_nonneg (one_div_nonneg.mpr (by linarith)) (one_div_nonneg.mpr (by linarith))
      calc |expTakagi r x - expTakagi r y|
        _ ≤ (1 / (2 * r - 1) + 1 / (1 - r)) * r ^ m :=
            abs_expTakagi_sub_le_rpow_of_le hr0 hr1 m hd_le_halfm
        _ ≤ (1 / (2 * r - 1) + 1 / (1 - r)) * (r⁻¹ * |x - y| ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hrm_le hCr_nonneg
        _ = K₂ * |x - y| ^ (α : ℝ) := by dsimp [K₂]; ring
        _ ≤ (C : ℝ) * |x - y| ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right hC_ge_K₂ (Real.rpow_nonneg hd_pos.le (α : ℝ))
  rw [← ENNReal.ofReal_coe_nnreal, ← hα_coe, Real.toNNReal_coe,
    ENNReal.ofReal_rpow_of_pos hd_pos, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h_dist_le

end Regularity

/-! ### Projection Lower Bound and Lipschitz Regime ($0 \le r < 1/2$) -/

section LipschitzDimension

/-- Unconditional projection lower bound: for every `r : ℝ`,
`1 ≤ Metric.lowerBoxDim (expTakagiGraph r)`. -/
theorem one_le_lowerBoxDim_expTakagiGraph (r : ℝ) :
    1 ≤ Metric.lowerBoxDim (expTakagiGraph r) := by
  rw [← Metric.lowerBoxDim_Icc_zero_one]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  have himg : Prod.fst '' expTakagiGraph r = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_expTakagiGraph, Prod.exists, exists_and_right, exists_eq_right]
  have hscale : Metric.HasLowerBoxScaling C s (Icc (0 : ℝ) 1) := by
    refine Metric.hasLowerBoxScaling_def.mpr ⟨Metric.isBounded_Icc 0 1, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hcov⟩ := (Metric.hasLowerBoxScaling_def.mp hC).2 hδ
    refine ⟨ε, hε0, hεδ, ?_⟩
    have hlip : LipschitzOnWith 1 Prod.fst (expTakagiGraph r) := fun x _ y _ ↦ by
      rw [Prod.edist_eq]
      exact (le_max_left _ _).trans_eq (one_mul _).symm
    have hmono : Metric.coveringNumber ε (Icc (0 : ℝ) 1) ≤
        Metric.coveringNumber ε (expTakagiGraph r) := by
      rw [← himg]
      simpa only [one_mul] using
        Metric.coveringNumber_image_le_of_lipschitzOnWith hlip (ε := ε)
    exact (ENat.toENNReal_mono hmono).trans hcov
  exact Metric.lowerBoxDim_le_of_hasLowerBoxScaling hscale

/-- For `|r| < 1 / 2`, the upper box-counting dimension of `Real.expTakagiGraph r` equals `1`. -/
theorem upperBoxDim_expTakagiGraph_of_abs_lt_half {r : ℝ} (hr : |r| < 1 / 2) :
    Metric.upperBoxDim (expTakagiGraph r) = 1 := by
  have hbi : BiLipschitzOnWith 1 (Real.toNNReal (1 / (1 - 2 * |r|)))
      (fun x : ℝ ↦ (x, expTakagi r x)) (Icc (0 : ℝ) 1) :=
    (biLipschitzWith_expTakagiGraphMap hr).biLipschitzOnWith
  rw [expTakagiGraph_def, hbi.upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one]

/-- For `|r| < 1 / 2`, the lower box-counting dimension of `Real.expTakagiGraph r` equals `1`. -/
theorem lowerBoxDim_expTakagiGraph_of_abs_lt_half {r : ℝ} (hr : |r| < 1 / 2) :
    Metric.lowerBoxDim (expTakagiGraph r) = 1 := by
  have hbi : BiLipschitzOnWith 1 (Real.toNNReal (1 / (1 - 2 * |r|)))
      (fun x : ℝ ↦ (x, expTakagi r x)) (Icc (0 : ℝ) 1) :=
    (biLipschitzWith_expTakagiGraphMap hr).biLipschitzOnWith
  rw [expTakagiGraph_def, hbi.lowerBoxDim_image, Metric.lowerBoxDim_Icc_zero_one]

/-- For `0 ≤ r < 1 / 2`, the upper box-counting dimension of `Real.expTakagiGraph r` equals `1`. -/
theorem upperBoxDim_expTakagiGraph_of_lt_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    Metric.upperBoxDim (expTakagiGraph r) = 1 :=
  upperBoxDim_expTakagiGraph_of_abs_lt_half (abs_lt.mpr ⟨by linarith, hr1⟩)

/-- For `0 ≤ r < 1 / 2`, the lower box-counting dimension of `Real.expTakagiGraph r` equals `1`. -/
theorem lowerBoxDim_expTakagiGraph_of_lt_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    Metric.lowerBoxDim (expTakagiGraph r) = 1 :=
  lowerBoxDim_expTakagiGraph_of_abs_lt_half (abs_lt.mpr ⟨by linarith, hr1⟩)

/-- Equality of lower and upper box-counting dimensions for `0 ≤ r < 1 / 2`. -/
theorem lowerBoxDim_eq_upperBoxDim_expTakagiGraph_of_lt_half {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1 / 2) :
    Metric.lowerBoxDim (expTakagiGraph r) = Metric.upperBoxDim (expTakagiGraph r) := by
  rw [lowerBoxDim_expTakagiGraph_of_lt_half hr0 hr1,
    upperBoxDim_expTakagiGraph_of_lt_half hr0 hr1]

end LipschitzDimension

/-! ### Dyadic Covering Upper Bounds and Packing Lower Bounds ($1/2 \le r < 1$) -/

section FractalDimension

private noncomputable def dyadicGraphCenter (r H δ : ℝ) (k j : ℕ) : ℝ × ℝ :=
  (((k : ℝ) + 1 / 2) * δ, expTakagi r (((k : ℝ) + 1 / 2) * δ) - H + (j : ℝ) * δ)

private noncomputable def dyadicGraphCover (r H δ : ℝ) (N M : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.range N ×ˢ Finset.range M).image
    (fun p : ℕ × ℕ ↦ dyadicGraphCenter r H δ p.1 p.2)

private lemma mem_dyadicGraphCover {r H δ : ℝ} {N M k j : ℕ} (hk : k < N) (hj : j < M) :
    dyadicGraphCenter r H δ k j ∈ (dyadicGraphCover r H δ N M : Set (ℝ × ℝ)) := by
  classical
  rw [dyadicGraphCover, Finset.mem_coe, Finset.mem_image]
  exact ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hj⟩, rfl⟩

private lemma dyadicGraphCover_card_le (r H δ : ℝ) (N M : ℕ) :
    (dyadicGraphCover r H δ N M).card ≤ N * M := by
  classical
  rw [dyadicGraphCover]
  exact Finset.card_image_le.trans_eq
    (by rw [Finset.card_product, Finset.card_range, Finset.card_range])

private lemma dist_dyadicGraphCenter_le {q : ℝ × ℝ} {r H δ x₀ y₀ : ℝ} {k j : ℕ}
    (hx₀ : x₀ = ((k : ℝ) + 1 / 2) * δ) (hy₀ : y₀ = expTakagi r x₀)
    (hx : |q.1 - x₀| ≤ δ) (hy : |q.2 - (y₀ - H + (j : ℝ) * δ)| ≤ δ) :
    q ∈ Metric.closedBall (dyadicGraphCenter r H δ k j) δ := by
  subst hx₀ hy₀
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le hx hy

private lemma exists_finset_cover_expTakagiGraph (r : ℝ) (n : ℕ) {H : ℝ}
    (hH : ∀ x y : ℝ, |x - y| ≤ (1 / 2 : ℝ) ^ (n + 1) →
      |expTakagi r x - expTakagi r y| ≤ H) :
    ∃ S : Finset (ℝ × ℝ),
      Metric.IsCover ((1 / 2 : ℝ≥0) ^ (n + 1)) (expTakagiGraph r) (S : Set (ℝ × ℝ)) ∧
      S.card ≤ 2 ^ (n + 1) * (Nat.floor (2 * H / (1 / 2 : ℝ) ^ (n + 1)) + 1) := by
  let δ : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (n + 1)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by positivity
  have hδ_eq : (δ : ℝ) = (1 / 2 : ℝ) ^ (n + 1) := by
    simp only [δ, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  let M : ℕ := Nat.floor (2 * H / (δ : ℝ))
  let S : Finset (ℝ × ℝ) := dyadicGraphCover r H (δ : ℝ) (2 ^ (n + 1)) (M + 1)
  have hcov : Metric.IsCover δ (expTakagiGraph r) (S : Set (ℝ × ℝ)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro q hq
    rw [mem_expTakagiGraph] at hq
    rcases hq with ⟨hx, hq2⟩
    let k : ℕ := min (Nat.floor (q.1 / (δ : ℝ))) (2 ^ (n + 1) - 1)
    have hk_lt : k < 2 ^ (n + 1) := by
      have hpow_pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ zero_lt_two
      exact (min_le_right _ _).trans_lt (Nat.sub_lt hpow_pos zero_lt_one)
    let x₀ : ℝ := ((k : ℝ) + 1 / 2) * (δ : ℝ)
    have h2n_δ : (2 ^ (n + 1) : ℝ) * (δ : ℝ) = 1 := by
      rw [hδ_eq, ← mul_pow]
      norm_num
    have hx_dist : |q.1 - x₀| ≤ (δ : ℝ) := by
      rcases le_or_gt (Nat.floor (q.1 / (δ : ℝ))) (2 ^ (n + 1) - 1) with hle | hgt
      · have hk_eq : k = Nat.floor (q.1 / (δ : ℝ)) := min_eq_left hle
        have hk_le : (k : ℝ) ≤ q.1 / (δ : ℝ) := by
          rw [hk_eq]
          exact Nat.floor_le (div_nonneg hx.1 hδ_pos.le)
        have hlt_k1 : q.1 / (δ : ℝ) < (k : ℝ) + 1 := by
          rw [hk_eq]
          exact Nat.lt_floor_add_one _
        have hlo : (k : ℝ) * (δ : ℝ) ≤ q.1 := (le_div_iff₀ hδ_pos).mp hk_le
        have hhi : q.1 < ((k : ℝ) + 1) * (δ : ℝ) := (div_lt_iff₀ hδ_pos).mp hlt_k1
        have hx₀_eq : x₀ = (k : ℝ) * (δ : ℝ) + (δ : ℝ) / 2 := by dsimp [x₀]; ring
        rw [abs_le]
        constructor <;> linarith
      · have hpow_le_fl : 2 ^ (n + 1) ≤ Nat.floor (q.1 / (δ : ℝ)) := by omega
        have h1_le_x : 1 ≤ q.1 := by
          have h1 : (2 ^ (n + 1) : ℝ) ≤ (Nat.floor (q.1 / (δ : ℝ)) : ℝ) := by
            exact_mod_cast hpow_le_fl
          have h2 : (Nat.floor (q.1 / (δ : ℝ)) : ℝ) ≤ q.1 / (δ : ℝ) :=
            Nat.floor_le (div_nonneg hx.1 hδ_pos.le)
          calc (1 : ℝ)
            _ = (2 ^ (n + 1) : ℝ) * (δ : ℝ) := h2n_δ.symm
            _ ≤ (q.1 / (δ : ℝ)) * (δ : ℝ) := mul_le_mul_of_nonneg_right (h1.trans h2) hδ_pos.le
            _ = q.1 := div_mul_cancel₀ _ hδ_pos.ne'
        have hx1 : q.1 = 1 := le_antisymm hx.2 h1_le_x
        have hk_eq : k = 2 ^ (n + 1) - 1 := min_eq_right hgt.le
        have hk1 : (k : ℝ) + 1 = (2 ^ (n + 1) : ℝ) := by
          rw [hk_eq]
          have hpow_pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ zero_lt_two
          exact_mod_cast Nat.sub_add_cancel hpow_pos
        have hx₀_eq : x₀ = 1 - (δ : ℝ) / 2 := by
          calc x₀
            _ = ((k : ℝ) + 1) * (δ : ℝ) - (δ : ℝ) / 2 := by dsimp [x₀]; ring
            _ = (2 ^ (n + 1) : ℝ) * (δ : ℝ) - (δ : ℝ) / 2 := by rw [hk1]
            _ = 1 - (δ : ℝ) / 2 := by rw [h2n_δ]
        rw [hx1, hx₀_eq, abs_le]
        constructor <;> linarith
    have hy_osc : |expTakagi r q.1 - expTakagi r x₀| ≤ H :=
      hH q.1 x₀ (hδ_eq ▸ hx_dist)
    have hy_nonneg : 0 ≤ expTakagi r q.1 - (expTakagi r x₀ - H) := by
      linarith [(abs_le.mp hy_osc).1]
    have hy_le_2H : expTakagi r q.1 - (expTakagi r x₀ - H) ≤ 2 * H := by
      linarith [(abs_le.mp hy_osc).2]
    let j : ℕ := Nat.floor ((expTakagi r q.1 - (expTakagi r x₀ - H)) / (δ : ℝ))
    have hj_lt : j < M + 1 :=
      Nat.lt_succ_iff.mpr (Nat.floor_mono (div_le_div_of_nonneg_right hy_le_2H hδ_pos.le))
    have hj_le : (j : ℝ) * (δ : ℝ) ≤ expTakagi r q.1 - (expTakagi r x₀ - H) :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hy_nonneg hδ_pos.le))
    have hlt_j1 : expTakagi r q.1 - (expTakagi r x₀ - H) < ((j : ℝ) + 1) * (δ : ℝ) :=
      (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
    have hy_dist : |q.2 - (expTakagi r x₀ - H + (j : ℝ) * (δ : ℝ))| ≤ (δ : ℝ) := by
      rw [hq2, abs_le]
      constructor <;> linarith
    exact mem_iUnion₂.mpr ⟨dyadicGraphCenter r H (δ : ℝ) k j,
      mem_dyadicGraphCover hk_lt hj_lt,
      dist_dyadicGraphCenter_le rfl rfl hx_dist hy_dist⟩
  have hcard : S.card ≤ 2 ^ (n + 1) * (M + 1) :=
    dyadicGraphCover_card_le r H (δ : ℝ) (2 ^ (n + 1)) (M + 1)
  exact ⟨S, hcov, by simpa only [M, hδ_eq] using hcard⟩

private lemma coveringNumber_expTakagiGraph_pow_half_le (r : ℝ) (n : ℕ) {H : ℝ}
    (hH : ∀ x y : ℝ, |x - y| ≤ (1 / 2 : ℝ) ^ (n + 1) →
      |expTakagi r x - expTakagi r y| ≤ H) :
    Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ n) (expTakagiGraph r) ≤
      ((2 ^ (n + 1) * (Nat.floor (2 * H / (1 / 2 : ℝ) ^ (n + 1)) + 1) : ℕ) : ℕ∞) := by
  obtain ⟨S, hcov, hcard⟩ := exists_finset_cover_expTakagiGraph r n hH
  have h2δ : (1 / 2 : ℝ≥0) ^ n = 2 * ((1 / 2 : ℝ≥0) ^ (n + 1)) := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_mul]
    ring
  calc Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ n) (expTakagiGraph r)
    _ = Metric.coveringNumber (2 * ((1 / 2 : ℝ≥0) ^ (n + 1))) (expTakagiGraph r) := by rw [h2δ]
    _ ≤ Metric.externalCoveringNumber ((1 / 2 : ℝ≥0) ^ (n + 1)) (expTakagiGraph r) :=
        Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ (S : Set (ℝ × ℝ)).encard := hcov.externalCoveringNumber_le_encard
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ ((2 ^ (n + 1) * (Nat.floor (2 * H / (1 / 2 : ℝ) ^ (n + 1)) + 1) : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr hcard

private lemma coveringNumber_expTakagiGraph_ne_top {r : ℝ} (hr : |r| < 1) {ε : ℝ≥0}
    (hε : 0 < ε) : Metric.coveringNumber ε (expTakagiGraph r) ≠ ⊤ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have h2r_nonneg : 0 ≤ 2 * |r| := mul_nonneg zero_le_two (abs_nonneg r)
  let H : ℝ := (∑ k ∈ Finset.range (n + 1), (2 * |r|) ^ k) * (1 / 2 : ℝ) ^ (n + 1) +
    |r| ^ (n + 1) / (1 - |r|)
  have hcov := coveringNumber_expTakagiGraph_pow_half_le r n (H := H) fun x y hxy ↦ by
    have h1 := abs_expTakagi_sub_le_partial_add_tail hr (n + 1) x y
    have h2 : (∑ k ∈ Finset.range (n + 1), (2 * |r|) ^ k) * |x - y| ≤
        (∑ k ∈ Finset.range (n + 1), (2 * |r|) ^ k) * (1 / 2 : ℝ) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hxy (Finset.sum_nonneg fun k _ ↦ pow_nonneg h2r_nonneg k)
    dsimp [H]
    linarith
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    ((Metric.coveringNumber_anti hn.le).trans hcov)

private lemma expTakagiGraph_pow_half_bounds {r : ℝ} (hr : |r| < 1) :
    let N : ℝ → ℕ := fun ρ ↦ (Metric.coveringNumber (Real.toNNReal ρ) (expTakagiGraph r)).toNat
    Metric.lowerBoxDim (expTakagiGraph r) =
      liminf (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) / ((n : ℝ) * Real.log 2))) atTop ∧
    Metric.upperBoxDim (expTakagiGraph r) =
      limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) / ((n : ℝ) * Real.log 2))) atTop ∧
    ∀ n : ℕ, (N ((1 / 2 : ℝ) ^ n) : ℕ∞) =
      Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ n) (expTakagiGraph r) := by
  intro N
  have hN_eq : ∀ {ρ : ℝ}, 0 < ρ →
      (N ρ : ℕ∞) = Metric.coveringNumber (Real.toNNReal ρ) (expTakagiGraph r) := fun hρ ↦
    ENat.natCast_toNat_eq_self.mpr
      (coveringNumber_expTakagiGraph_ne_top hr (Real.toNNReal_pos.mpr hρ))
  have hN_lo : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal (1 * ρ)) (expTakagiGraph r) ≤ N ρ := fun ρ hρ ↦ by
    rw [one_mul, hN_eq hρ.1]
  have hN_hi : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (N ρ : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (1 * ρ)) (expTakagiGraph r) := fun ρ hρ ↦ by
    rw [one_mul, hN_eq hρ.1]
    exact Metric.coveringNumber_le_packingNumber _ _
  have hN_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ h₁₂ _
    exact ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono h₁₂))
      (coveringNumber_expTakagiGraph_ne_top hr (Real.toNNReal_pos.mpr hρ₁))
  have hneg_log : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · rw [Metric.lowerBoxDim_eq_liminf_log_div_neg_log (isBounded_expTakagiGraph hr)
      zero_lt_one zero_lt_one zero_lt_one hN_lo hN_hi,
      Metric.liminf_log_div_neg_log_eq_liminf_pow (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) hN_anti]
    congr 1
    ext n
    rw [hneg_log]
  · rw [Metric.upperBoxDim_eq_limsup_log_div_neg_log (isBounded_expTakagiGraph hr)
      zero_lt_one zero_lt_one zero_lt_one hN_lo hN_hi,
      Metric.limsup_log_div_neg_log_eq_limsup_pow (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) hN_anti]
    congr 1
    ext n
    rw [hneg_log]
  · have htoNN : Real.toNNReal ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ≥0) ^ n := by
      ext
      rw [Real.coe_toNNReal _ (by positivity)]
      simp
    rw [← htoNN]
    exact hN_eq (by positivity)

private lemma tendsto_natCast_add_one_div :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop
          tendsto_natCast_atTop_atTop)
  refine hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  push_cast
  field_simp [hn_pos.ne']

/-- Upper box-counting dimension at the critical parameter `r = 1 / 2` (classical Takagi curve):
`Metric.upperBoxDim (expTakagiGraph (1 / 2)) = 1`. -/
theorem upperBoxDim_expTakagiGraph_half :
    Metric.upperBoxDim (expTakagiGraph (1 / 2)) = 1 := by
  have hr : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, hup, hN⟩ := expTakagiGraph_pow_half_bounds hr
  set N : ℝ → ℕ :=
    fun ρ ↦ (Metric.coveringNumber (Real.toNNReal ρ) (expTakagiGraph (1 / 2))).toNat
  refine le_antisymm ?_ ((Metric.lowerBoxDim_le_upperBoxDim _).trans'
    (one_le_lowerBoxDim_expTakagiGraph (1 / 2)))
  rw [hup]
  let u : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ) + 7) / (n : ℝ) / Real.log 2
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (2 * (n : ℝ) + 7) / (n : ℝ) / Real.log 2)
        atTop (𝓝 0) := by
      have hinner : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) + (7 : ℝ) / (n : ℝ) ^ 2)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, add_zero] using
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2)).div_atTop
            tendsto_natCast_atTop_atTop).add
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (7 : ℝ)) atTop (𝓝 7)).div_atTop
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop))
      have hsqrt : Tendsto
          (fun n : ℕ ↦ 2 * Real.sqrt ((2 : ℝ) / (n : ℝ) + (7 : ℝ) / (n : ℝ) ^ 2) / Real.log 2)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, zero_div] using
          ((Real.continuous_sqrt.tendsto 0).comp hinner).const_mul 2 |>.div_const (Real.log 2)
      refine hsqrt.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrad : (2 * (n : ℝ) + 7) / (n : ℝ) ^ 2 = (2 : ℝ) / (n : ℝ) + (7 : ℝ) / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      rw [← hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      ring
    simpa only [u, add_zero] using tendsto_natCast_add_one_div.add h2
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) / ((n : ℝ) * Real.log 2)) ≤
        ENNReal.ofReal (u n) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcov := coveringNumber_expTakagiGraph_pow_half_le (1 / 2) n
      (H := (((n + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (n + 1))
      (fun x y hxy ↦ abs_expTakagi_half_sub_le_of_le (n + 1) hxy)
    rw [← hN n, Nat.cast_le] at hcov
    have hN_pos : 0 < N ((1 / 2 : ℝ) ^ n) := by
      have hpos : 0 < Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ n) (expTakagiGraph (1 / 2)) :=
        Metric.coveringNumber_pos_iff.mpr (expTakagiGraph_nonempty (1 / 2))
      simpa only [← hN n, Nat.cast_pos] using hpos
    have hfl_eq :
        Nat.floor (2 * ((((n + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (n + 1)) /
          (1 / 2 : ℝ) ^ (n + 1)) = 2 * n + 6 := by
      have hdiv :
          2 * ((((n + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1) =
            ((2 * n + 6 : ℕ) : ℝ) := by
        have hp : (1 / 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        field_simp [hp]
        push_cast
        ring
      rw [hdiv, Nat.floor_natCast]
    rw [hfl_eq] at hcov
    have hN_real : (N ((1 / 2 : ℝ) ^ n) : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (2 * (n : ℝ) + 7) := by
      have hcov_r : (N ((1 / 2 : ℝ) ^ n) : ℝ) ≤ ((2 ^ (n + 1) * (2 * n + 6 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcov
      refine hcov_r.trans_eq ?_
      push_cast
      ring
    have hlog_le :
        Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (2 * (n : ℝ) + 7) := by
      calc Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ)
        _ ≤ Real.log ((2 : ℝ) ^ (n + 1) * (2 * (n : ℝ) + 7)) :=
            Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_real
        _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (2 * (n : ℝ) + 7) := by
            rw [Real.log_mul (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)
              (by positivity : 2 * (n : ℝ) + 7 ≠ 0), Real.log_pow]
    have hlog_sqrt : Real.log (2 * (n : ℝ) + 7) ≤ 2 * Real.sqrt (2 * (n : ℝ) + 7) := by
      have hs_pos : 0 < Real.sqrt (2 * (n : ℝ) + 7) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (Real.sqrt (2 * (n : ℝ) + 7)) ^ 2 = 2 * (n : ℝ) + 7 :=
        Real.sq_sqrt (by positivity)
      calc Real.log (2 * (n : ℝ) + 7)
        _ = Real.log ((Real.sqrt (2 * (n : ℝ) + 7)) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (2 * (n : ℝ) + 7)) := by
            rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (2 * (n : ℝ) + 7) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) zero_le_two
        _ ≤ 2 * Real.sqrt (2 * (n : ℝ) + 7) := by linarith
    rw [div_le_iff₀ (mul_pos hn_pos hlog2)]
    calc Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ)
      _ ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 + 2 * Real.sqrt (2 * (n : ℝ) + 7) := by linarith
      _ = u n * ((n : ℝ) * Real.log 2) := by
          dsimp [u]
          field_simp [hn_pos.ne', hlog2.ne']
  refine (limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans_eq ?_
  simpa only [Function.comp_def, ENNReal.ofReal_one] using
    ((ENNReal.continuous_ofReal.tendsto 1).comp hu_tend).limsup_eq

/-- Lower box-counting dimension at the critical parameter `r = 1 / 2` (classical Takagi curve):
`Metric.lowerBoxDim (expTakagiGraph (1 / 2)) = 1`. -/
theorem lowerBoxDim_expTakagiGraph_half :
    Metric.lowerBoxDim (expTakagiGraph (1 / 2)) = 1 :=
  le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans_eq upperBoxDim_expTakagiGraph_half)
    (one_le_lowerBoxDim_expTakagiGraph (1 / 2))

/-- For `1 / 2 < r < 1`, the upper box-counting dimension of `Real.expTakagiGraph r` satisfies
`Metric.upperBoxDim (expTakagiGraph r) ≤ ENNReal.ofReal (2 + Real.log r / Real.log 2)`. -/
private lemma upperBoxDim_expTakagiGraph_le_of_half_lt {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    Metric.upperBoxDim (expTakagiGraph r) ≤ ENNReal.ofReal (2 + Real.log r / Real.log 2) := by
  have hr_pos : 0 < r := by linarith
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, hup, hN⟩ := expTakagiGraph_pow_half_bounds hr_abs
  set N : ℝ → ℕ := fun ρ ↦ (Metric.coveringNumber (Real.toNNReal ρ) (expTakagiGraph r)).toNat
  rw [hup]
  let C_r : ℝ := 1 / (2 * r - 1) + 1 / (1 - r)
  have hC_r_pos : 0 < C_r :=
    add_pos (one_div_pos.mpr (by linarith)) (one_div_pos.mpr (by linarith))
  let K : ℝ := 2 * C_r + 3
  have hK_pos : 0 < K := by dsimp [K]; linarith
  let d : ℝ := 2 + Real.log r / Real.log 2
  have hlog4r_div : Real.log (4 * r) / Real.log 2 = d := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    dsimp [d]
    rw [Real.log_mul (by norm_num) hr_pos.ne', h4, Real.log_pow]
    push_cast
    field_simp [hlog2.ne']
  let u : ℕ → ℝ := fun n ↦
    Real.log K / ((n : ℝ) * Real.log 2) + ((n + 1 : ℕ) : ℝ) / (n : ℝ) * d
  have hu_tend : Tendsto u atTop (𝓝 d) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log K / ((n : ℝ) * Real.log 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
    have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ) * d) atTop (𝓝 d) := by
      simpa only [one_mul] using tendsto_natCast_add_one_div.mul_const d
    simpa only [u, zero_add] using h1.add h2
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) / ((n : ℝ) * Real.log 2)) ≤
        ENNReal.ofReal (u n) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcov := coveringNumber_expTakagiGraph_pow_half_le r n
      (H := C_r * r ^ (n + 1))
      (fun x y hxy ↦ abs_expTakagi_sub_le_rpow_of_le hr0 hr1 (n + 1) hxy)
    rw [← hN n, Nat.cast_le] at hcov
    have hN_pos : 0 < N ((1 / 2 : ℝ) ^ n) := by
      have hpos : 0 < Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ n) (expTakagiGraph r) :=
        Metric.coveringNumber_pos_iff.mpr (expTakagiGraph_nonempty r)
      simpa only [← hN n, Nat.cast_pos] using hpos
    have h2r_ge : 1 ≤ (2 * r) ^ (n + 1) := one_le_pow₀ (by linarith)
    have hM_le :
        ((Nat.floor (2 * (C_r * r ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1)) + 1 : ℕ) : ℝ) ≤
          K * (2 * r) ^ (n + 1) := by
      have hdiv_eq :
          2 * (C_r * r ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1) = 2 * C_r * (2 * r) ^ (n + 1) := by
        rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]
        ring
      have hfl :
          (Nat.floor (2 * (C_r * r ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1)) : ℝ) ≤
            2 * C_r * (2 * r) ^ (n + 1) :=
        (Nat.floor_le (by positivity)).trans_eq hdiv_eq
      push_cast
      dsimp [K]
      nlinarith
    have hN_real : (N ((1 / 2 : ℝ) ^ n) : ℝ) ≤ K * (4 * r) ^ (n + 1) := by
      have hcov_r :
          (N ((1 / 2 : ℝ) ^ n) : ℝ) ≤
            (2 : ℝ) ^ (n + 1) *
              ((Nat.floor (2 * (C_r * r ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1)) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcov
      refine hcov_r.trans ?_
      calc (2 : ℝ) ^ (n + 1) *
            ((Nat.floor (2 * (C_r * r ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1)) + 1 : ℕ) : ℝ)
        _ ≤ (2 : ℝ) ^ (n + 1) * (K * (2 * r) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = K * (4 * r) ^ (n + 1) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)) K, mul_assoc, ← mul_pow,
              show (2 : ℝ) * (2 * r) = 4 * r by ring]
    have hlog_le :
        Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) ≤
          Real.log K + ((n + 1 : ℕ) : ℝ) * Real.log (4 * r) := by
      calc Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ)
        _ ≤ Real.log (K * (4 * r) ^ (n + 1)) :=
            Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_real
        _ = Real.log K + ((n + 1 : ℕ) : ℝ) * Real.log (4 * r) := by
            rw [Real.log_mul hK_pos.ne' (by positivity), Real.log_pow]
    rw [div_le_iff₀ (mul_pos hn_pos hlog2)]
    calc Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ)
      _ ≤ Real.log K + ((n + 1 : ℕ) : ℝ) * Real.log (4 * r) := hlog_le
      _ = Real.log K + ((n + 1 : ℕ) : ℝ) * (d * Real.log 2) := by
          rw [← hlog4r_div, div_mul_cancel₀ _ hlog2.ne']
      _ = u n * ((n : ℝ) * Real.log 2) := by
          dsimp [u]
          field_simp [hn_pos.ne', hlog2.ne']
  refine (limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans_eq ?_
  simpa only [Function.comp_def] using
    ((ENNReal.continuous_ofReal.tendsto d).comp hu_tend).limsup_eq

/-- For `1 / 2 ≤ r < 1`, the lower box-counting dimension of `Real.expTakagiGraph r` satisfies
`ENNReal.ofReal (2 + Real.log r / Real.log 2) ≤ Metric.lowerBoxDim (expTakagiGraph r)`. -/
private lemma le_lowerBoxDim_expTakagiGraph_of_half_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) :
    ENNReal.ofReal (2 + Real.log r / Real.log 2) ≤ Metric.lowerBoxDim (expTakagiGraph r) := by
  classical
  have hr_pos : 0 < r := by linarith
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hlow, _, hN⟩ := expTakagiGraph_pow_half_bounds hr_abs
  set N : ℝ → ℕ := fun ρ ↦ (Metric.coveringNumber (Real.toNNReal ρ) (expTakagiGraph r)).toNat
  rw [hlow]
  let d : ℝ := 2 + Real.log r / Real.log 2
  have hlog4r_div : Real.log (4 * r) / Real.log 2 = d := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    dsimp [d]
    rw [Real.log_mul (by norm_num) hr_pos.ne', h4, Real.log_pow]
    push_cast
    field_simp [hlog2.ne']
  let c₀ : ℝ := 1 / (48 * r ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let u : ℕ → ℝ := fun n ↦ Real.log c₀ / ((n : ℝ) * Real.log 2) + d
  have hu_tend : Tendsto u atTop (𝓝 d) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log c₀ / ((n : ℝ) * Real.log 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
    simpa only [u, zero_add] using h1.add tendsto_const_nhds
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (u n) ≤
        ENNReal.ofReal (Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) / ((n : ℝ) * Real.log 2)) := by
    refine eventually_atTop.mpr ⟨3, fun n hn ↦ ENNReal.ofReal_le_ofReal ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    have hn_eq : n = m + 1 := by omega
    let ε : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n
    have hε_pos : (0 : ℝ) < (ε : ℝ) := by positivity
    have hε_eq : (ε : ℝ) = (1 / 2 : ℝ) ^ n := by
      simp only [ε, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    let P : ℕ := 2 ^ (m - 2)
    have hp_endpoints : ∀ p : ℕ, ∃ u_p v_p : ℝ,
        u_p ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) ∧
        v_p ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) ∧
        r ^ (m - 1) / 2 ≤ expTakagi r v_p - expTakagi r u_p := by
      intro p
      let a_p : ℝ := ((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m
      let c_p : ℝ := ((4 * p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
      let b_p : ℝ := ((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m
      have ha_mem :
          a_p ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) :=
        ⟨le_rfl, div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
      have hb_mem :
          b_p ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) :=
        ⟨div_le_div_of_nonneg_right (by norm_num) (by positivity), le_rfl⟩
      have hc_mem :
          c_p ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) :=
        ⟨div_le_div_of_nonneg_right (by norm_num) (by positivity),
          div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
      have hexcess := expTakagi_dyadic_midpoint_excess r m hm1 (2 * (p : ℤ))
      have ha_cast : (((2 * (2 * (p : ℤ)) : ℤ) : ℝ) / (2 : ℝ) ^ m) = a_p := by
        dsimp [a_p]; push_cast; ring
      have hc_cast : (((2 * (2 * (p : ℤ)) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m) = c_p := by
        dsimp [c_p]; push_cast; ring
      have hb_cast : (((2 * (2 * (p : ℤ)) + 2 : ℤ) : ℝ) / (2 : ℝ) ^ m) = b_p := by
        dsimp [b_p]; push_cast; ring
      rw [ha_cast, hc_cast, hb_cast] at hexcess
      rcases le_or_gt (r ^ (m - 1) / 2) (expTakagi r c_p - expTakagi r a_p) with hca | hca
      · exact ⟨a_p, c_p, ha_mem, hc_mem, hca⟩
      · exact ⟨b_p, c_p, hb_mem, hc_mem, by linarith⟩
    choose u_p v_p hu_mem hv_mem huv_diff using hp_endpoints
    let K : ℕ := Nat.floor ((r ^ (m - 1) / 2) / (3 * (ε : ℝ)))
    have hx_exists : ∀ p q : ℕ, ∃ x : ℝ,
        x ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) ∧
        (q ≤ K → expTakagi r x = expTakagi r (u_p p) + (q : ℝ) * (3 * (ε : ℝ))) := by
      intro p q
      by_cases hq : q ≤ K
      · let y : ℝ := expTakagi r (u_p p) + (q : ℝ) * (3 * (ε : ℝ))
        have hy_lo : expTakagi r (u_p p) ≤ y := le_add_of_nonneg_right (by positivity)
        have hy_hi : y ≤ expTakagi r (v_p p) := by
          have hq_le : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hq
          have hK_le : (K : ℝ) ≤ (r ^ (m - 1) / 2) / (3 * (ε : ℝ)) :=
            Nat.floor_le (by positivity)
          have hmul : (q : ℝ) * (3 * (ε : ℝ)) ≤ r ^ (m - 1) / 2 :=
            (mul_le_mul_of_nonneg_right (hq_le.trans hK_le) (by positivity)).trans_eq
              (div_mul_cancel₀ _ (by positivity))
          linarith [huv_diff p]
        have hivt : y ∈ expTakagi r '' uIcc (u_p p) (v_p p) :=
          intermediate_value_uIcc (continuous_expTakagi hr_abs).continuousOn
            ⟨min_le_of_left_le hy_lo, le_max_of_le_right hy_hi⟩
        rcases hivt with ⟨x, hx_uIcc, hxy⟩
        have hx_Icc :
            x ∈ Icc (((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m) (((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) :=
          uIcc_subset_Icc (hu_mem p) (hv_mem p) hx_uIcc
        exact ⟨x, hx_Icc, fun _ ↦ hxy⟩
      · exact ⟨u_p p, hu_mem p, fun h ↦ absurd h hq⟩
    choose x_pq hx_mem hx_val using hx_exists
    let idx : Finset (ℕ × ℕ) := Finset.range P ×ˢ Finset.range (K + 1)
    let pt : ℕ × ℕ → ℝ × ℝ := fun pq ↦ (x_pq pq.1 pq.2, expTakagi r (x_pq pq.1 pq.2))
    let G : Set (ℝ × ℝ) := pt '' (idx : Set (ℕ × ℕ))
    have hG_sub : G ⊆ expTakagiGraph r := by
      rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      rw [mem_expTakagiGraph]
      refine ⟨?_, rfl⟩
      have hx := hx_mem p q
      have h0 : (0 : ℝ) ≤ ((4 * p : ℕ) : ℝ) / (2 : ℝ) ^ m := by positivity
      have h1 : ((4 * p + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
        have hm_eq : m = (m - 2) + 2 := (Nat.sub_add_cancel hm2).symm
        have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
          conv_lhs => rw [hm_eq]
          rw [pow_add]
          ring
        have hp_le : 4 * p + 2 ≤ 2 ^ m := by omega
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast hp_le)
      exact ⟨h0.trans hx.1, hx.2.trans h1⟩
    have hpair_sep : ∀ {a b : ℕ × ℕ}, a ∈ idx → b ∈ idx → a ≠ b →
        2 * (ε : ℝ) < dist (pt a) (pt b) := by
      suffices hordered : ∀ {p₁ q₁ p₂ q₂ : ℕ},
          (p₁, q₁) ∈ idx → (p₂, q₂) ∈ idx → (p₁ < p₂ ∨ (p₁ = p₂ ∧ q₁ < q₂)) →
          2 * (ε : ℝ) < dist (pt (p₁, q₁)) (pt (p₂, q₂)) by
        intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ha hb hab
        rcases lt_trichotomy p₁ p₂ with hp | rfl | hp
        · exact hordered ha hb (Or.inl hp)
        · have hq : q₁ ≠ q₂ := fun h ↦ hab (by subst h; rfl)
          rcases lt_or_gt_of_ne hq with hq_lt | hq_gt
          · exact hordered ha hb (Or.inr ⟨rfl, hq_lt⟩)
          · rw [dist_comm]
            exact hordered hb ha (Or.inr ⟨rfl, hq_gt⟩)
        · rw [dist_comm]
          exact hordered hb ha (Or.inl hp)
      intro p₁ q₁ p₂ q₂ ha hb hord
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, Nat.lt_succ_iff] at ha hb
      rcases hord with hp | ⟨rfl, hq⟩
      · have hx1 := (hx_mem p₁ q₁).2
        have hx2 := (hx_mem p₂ q₂).1
        have hp12 : 4 * p₁ + 4 ≤ 4 * p₂ := by omega
        have hgap : (2 : ℝ) / (2 : ℝ) ^ m ≤ x_pq p₂ q₂ - x_pq p₁ q₁ := by
          have hnum : ((4 * p₁ + 2 : ℕ) : ℝ) + 2 ≤ ((4 * p₂ : ℕ) : ℝ) := by
            exact_mod_cast hp12
          have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          calc (2 : ℝ) / (2 : ℝ) ^ m
            _ = (((4 * p₁ + 2 : ℕ) : ℝ) + 2 - ((4 * p₁ + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ m := by ring
            _ ≤ (((4 * p₂ : ℕ) : ℝ) - ((4 * p₁ + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ m :=
                div_le_div_of_nonneg_right (by linarith) h2m_pos.le
            _ = ((4 * p₂ : ℕ) : ℝ) / (2 : ℝ) ^ m - ((4 * p₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
                ring
            _ ≤ x_pq p₂ q₂ - x_pq p₁ q₁ := by linarith
        have h2m_eq : (2 : ℝ) / (2 : ℝ) ^ m = 4 * (ε : ℝ) := by
          rw [hε_eq, hn_eq, pow_succ, one_div, inv_pow]
          field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
          ring
        have hdist_x : 2 * (ε : ℝ) < dist (x_pq p₁ q₁) (x_pq p₂ q₂) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
          linarith
        exact hdist_x.trans_le (by rw [Prod.dist_eq]; exact le_max_left _ _)
      · have hy1 := hx_val p₁ q₁ ha.2
        have hy2 := hx_val p₁ q₂ hb.2
        have hq12 : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hq
        have hdist_y :
            2 * (ε : ℝ) < dist (expTakagi r (x_pq p₁ q₁)) (expTakagi r (x_pq p₁ q₂)) := by
          rw [Real.dist_eq, hy1, hy2, abs_sub_comm]
          have hdiff :
              expTakagi r (u_p p₁) + (q₂ : ℝ) * (3 * (ε : ℝ)) -
                (expTakagi r (u_p p₁) + (q₁ : ℝ) * (3 * (ε : ℝ))) =
                ((q₂ : ℝ) - (q₁ : ℝ)) * (3 * (ε : ℝ)) := by ring
          rw [hdiff, abs_of_pos (mul_pos (by linarith) (by positivity))]
          nlinarith
        exact hdist_y.trans_le (by rw [Prod.dist_eq]; exact le_max_right _ _)
    have hG_sep : Metric.IsSeparated (2 * ε) G := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [edist_dist]
      have hne : a ≠ b := fun h ↦ hab (congrArg pt h)
      have hlt : 2 * (ε : ℝ) < dist (pt a) (pt b) := hpair_sep ha hb hne
      have heq : (2 : ℝ≥0∞) * (ε : ℝ≥0∞) = ENNReal.ofReal (2 * (ε : ℝ)) := by simp
      rw [heq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hlt)).mpr hlt
    have hpt_inj : Set.InjOn pt (idx : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      by_contra hne
      have hlt := hpair_sep ha hb hne
      rw [hab, dist_self] at hlt
      linarith
    have hG_card : G.encard = ((P * (K + 1) : ℕ) : ℕ∞) := by
      rw [hpt_inj.encard_image, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_product, Finset.card_range, Finset.card_range]
    have hcov_ge : ((P * (K + 1) : ℕ) : ℕ∞) ≤ Metric.coveringNumber ε (expTakagiGraph r) := by
      calc ((P * (K + 1) : ℕ) : ℕ∞)
        _ = G.encard := hG_card.symm
        _ ≤ Metric.packingNumber (2 * ε) (expTakagiGraph r) :=
            hG_sep.encard_le_packingNumber hG_sub
        _ ≤ Metric.externalCoveringNumber ε (expTakagiGraph r) :=
            Metric.packingNumber_two_mul_le_externalCoveringNumber ε (expTakagiGraph r)
        _ ≤ Metric.coveringNumber ε (expTakagiGraph r) :=
            Metric.externalCoveringNumber_le_coveringNumber ε (expTakagiGraph r)
    have hN_ge : P * (K + 1) ≤ N ((1 / 2 : ℝ) ^ n) := by
      change ((P * (K + 1) : ℕ) : ℕ∞) ≤
        Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ n) (expTakagiGraph r) at hcov_ge
      rw [← hN n, Nat.cast_le] at hcov_ge
      exact hcov_ge
    have hN_gt_real : c₀ * (4 * r) ^ n < (N ((1 / 2 : ℝ) ^ n) : ℝ) := by
      have hK_gt : (r ^ (m - 1) / 2) / (3 * (ε : ℝ)) < (K : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
      have hPK_gt :
          (P : ℝ) * ((r ^ (m - 1) / 2) / (3 * (ε : ℝ))) < ((P * (K + 1) : ℕ) : ℝ) := by
        push_cast
        exact mul_lt_mul_of_pos_left hK_gt hP_pos
      have hid_eq : (P : ℝ) * ((r ^ (m - 1) / 2) / (3 * (ε : ℝ))) = c₀ * (4 * r) ^ n := by
        have hm_sub2 : m - 2 + 3 = n := by omega
        have hm_sub1 : m - 1 + 2 = n := by omega
        have h2n_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (m - 2) * 8 := by
          rw [← hm_sub2, pow_add]
          norm_num
        have hrn_eq : r ^ n = r ^ (m - 1) * r ^ 2 := by
          rw [← hm_sub1, pow_add]
        have hP_eq : (P : ℝ) = (2 : ℝ) ^ n / 8 := by
          dsimp [P]
          push_cast
          linarith
        have hrm1_eq : r ^ (m - 1) = r ^ n / r ^ 2 := by
          field_simp [hr_pos.ne']
          exact hrn_eq.symm
        rw [hP_eq, hrm1_eq, hε_eq, one_div, inv_pow]
        dsimp [c₀]
        have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2n_ne, hr_pos.ne']
        rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      have hN_real : ((P * (K + 1) : ℕ) : ℝ) ≤ (N ((1 / 2 : ℝ) ^ n) : ℝ) := by
        exact_mod_cast hN_ge
      linarith
    have hlog_ge :
        Real.log c₀ + (n : ℝ) * Real.log (4 * r) ≤ Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) := by
      calc Real.log c₀ + (n : ℝ) * Real.log (4 * r)
        _ = Real.log (c₀ * (4 * r) ^ n) := by
            rw [Real.log_mul hc₀_pos.ne' (by positivity), Real.log_pow]
        _ ≤ Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) :=
            Real.log_le_log (by positivity) hN_gt_real.le
    refine (le_div_iff₀ (mul_pos hn_pos hlog2)).mpr ?_
    calc u n * ((n : ℝ) * Real.log 2)
      _ = (Real.log c₀ / ((n : ℝ) * Real.log 2) + d) * ((n : ℝ) * Real.log 2) := rfl
      _ = Real.log c₀ + (n : ℝ) * (d * Real.log 2) := by
          field_simp [hn_pos.ne', hlog2.ne']
      _ = Real.log c₀ + (n : ℝ) * Real.log (4 * r) := by
          rw [← hlog4r_div, div_mul_cancel₀ _ hlog2.ne']
      _ ≤ Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) := hlog_ge
  have hlim :
      liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop ≤
        liminf (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log (N ((1 / 2 : ℝ) ^ n) : ℝ) / ((n : ℝ) * Real.log 2))) atTop :=
    liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)
  have htend_ofReal :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.continuous_ofReal.tendsto d).comp hu_tend
  exact htend_ofReal.liminf_eq.symm.trans_le hlim

/-- For `1 / 2 < r < 1`, the upper box-counting dimension of `Real.expTakagiGraph r` equals
`ENNReal.ofReal (2 + Real.log r / Real.log 2)`. -/
theorem upperBoxDim_expTakagiGraph_of_half_lt {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    Metric.upperBoxDim (expTakagiGraph r) = ENNReal.ofReal (2 + Real.log r / Real.log 2) :=
  le_antisymm (upperBoxDim_expTakagiGraph_le_of_half_lt hr0 hr1)
    ((le_lowerBoxDim_expTakagiGraph_of_half_le hr0.le hr1).trans
      (Metric.lowerBoxDim_le_upperBoxDim _))

/-- For `1 / 2 < r < 1`, the lower box-counting dimension of `Real.expTakagiGraph r` equals
`ENNReal.ofReal (2 + Real.log r / Real.log 2)`. -/
theorem lowerBoxDim_expTakagiGraph_of_half_lt {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    Metric.lowerBoxDim (expTakagiGraph r) = ENNReal.ofReal (2 + Real.log r / Real.log 2) :=
  le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim _).trans_eq
      (upperBoxDim_expTakagiGraph_of_half_lt hr0 hr1))
    (le_lowerBoxDim_expTakagiGraph_of_half_le hr0.le hr1)

private lemma two_add_log_half_div_log_two :
    2 + Real.log (1 / 2 : ℝ) / Real.log 2 = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [one_div, Real.log_inv]
  field_simp [hlog2]
  ring

/-- For `1 / 2 ≤ r < 1`, the upper box-counting dimension of `Real.expTakagiGraph r` equals
`ENNReal.ofReal (2 + Real.log r / Real.log 2)`. -/
theorem upperBoxDim_expTakagiGraph_of_half_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) :
    Metric.upperBoxDim (expTakagiGraph r) = ENNReal.ofReal (2 + Real.log r / Real.log 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hlt
  · rw [two_add_log_half_div_log_two, ENNReal.ofReal_one]
    exact upperBoxDim_expTakagiGraph_half
  · exact upperBoxDim_expTakagiGraph_of_half_lt hlt hr1

/-- For `1 / 2 ≤ r < 1`, the lower box-counting dimension of `Real.expTakagiGraph r` equals
`ENNReal.ofReal (2 + Real.log r / Real.log 2)`. -/
theorem lowerBoxDim_expTakagiGraph_of_half_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) :
    Metric.lowerBoxDim (expTakagiGraph r) = ENNReal.ofReal (2 + Real.log r / Real.log 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hlt
  · rw [two_add_log_half_div_log_two, ENNReal.ofReal_one]
    exact lowerBoxDim_expTakagiGraph_half
  · exact lowerBoxDim_expTakagiGraph_of_half_lt hlt hr1

/-- Equality of lower and upper box-counting dimensions for `1 / 2 ≤ r < 1`. -/
theorem lowerBoxDim_eq_upperBoxDim_expTakagiGraph_of_half_le {r : ℝ} (hr0 : 1 / 2 ≤ r)
    (hr1 : r < 1) :
    Metric.lowerBoxDim (expTakagiGraph r) = Metric.upperBoxDim (expTakagiGraph r) := by
  rw [lowerBoxDim_expTakagiGraph_of_half_le hr0 hr1,
    upperBoxDim_expTakagiGraph_of_half_le hr0 hr1]

/-- Unified piecewise formula for the upper box-counting dimension of `Real.expTakagiGraph r`
across all `0 ≤ r < 1`: `1` for `0 ≤ r < 1 / 2` and `ENNReal.ofReal (2 + Real.log r / Real.log 2)`
for `1 / 2 ≤ r < 1`. -/
theorem upperBoxDim_expTakagiGraph {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Metric.upperBoxDim (expTakagiGraph r) =
      if r < 1 / 2 then 1 else ENNReal.ofReal (2 + Real.log r / Real.log 2) := by
  split_ifs with h
  · exact upperBoxDim_expTakagiGraph_of_lt_half hr0 h
  · exact upperBoxDim_expTakagiGraph_of_half_le (not_lt.mp h) hr1

/-- Unified piecewise formula for the lower box-counting dimension of `Real.expTakagiGraph r`
across all `0 ≤ r < 1`: `1` for `0 ≤ r < 1 / 2` and `ENNReal.ofReal (2 + Real.log r / Real.log 2)`
for `1 / 2 ≤ r < 1`. -/
theorem lowerBoxDim_expTakagiGraph {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Metric.lowerBoxDim (expTakagiGraph r) =
      if r < 1 / 2 then 1 else ENNReal.ofReal (2 + Real.log r / Real.log 2) := by
  split_ifs with h
  · exact lowerBoxDim_expTakagiGraph_of_lt_half hr0 h
  · exact lowerBoxDim_expTakagiGraph_of_half_le (not_lt.mp h) hr1

/-- Exact coincidence of lower and upper box-counting dimensions of `Real.expTakagiGraph r` across
the entire parameter interval `0 ≤ r < 1`. -/
theorem lowerBoxDim_eq_upperBoxDim_expTakagiGraph {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Metric.lowerBoxDim (expTakagiGraph r) = Metric.upperBoxDim (expTakagiGraph r) := by
  rw [lowerBoxDim_expTakagiGraph hr0 hr1, upperBoxDim_expTakagiGraph hr0 hr1]

private lemma one_lt_two_add_log_div_log_two {r : ℝ} (hr0 : 1 / 2 < r) :
    1 < 2 + Real.log r / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : -Real.log 2 < Real.log r := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_lt_log (by norm_num) hr0
  have hdiv : -1 < Real.log r / Real.log 2 := (lt_div_iff₀ hlog2).mpr (by linarith)
  linarith

private lemma two_add_log_div_log_two_lt_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 + Real.log r / Real.log 2 < 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : Real.log r / Real.log 2 < 0 := div_neg_of_neg_of_pos (Real.log_neg hr0 hr1) hlog2
  linarith

/-- For `1 / 2 < r < 1`, the box-counting dimension of `Real.expTakagiGraph r` is strictly greater
than `1`. -/
theorem one_lt_lowerBoxDim_expTakagiGraph_of_half_lt {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    1 < Metric.lowerBoxDim (expTakagiGraph r) := by
  rw [lowerBoxDim_expTakagiGraph_of_half_lt hr0 hr1, ← ENNReal.ofReal_one]
  have hpos : 0 < 2 + Real.log r / Real.log 2 :=
    lt_trans zero_lt_one (one_lt_two_add_log_div_log_two hr0)
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (one_lt_two_add_log_div_log_two hr0)

/-- For every `0 ≤ r < 1`, the upper box-counting dimension of `Real.expTakagiGraph r` is
strictly less than `2`. -/
theorem upperBoxDim_expTakagiGraph_lt_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Metric.upperBoxDim (expTakagiGraph r) < 2 := by
  rw [upperBoxDim_expTakagiGraph hr0 hr1]
  split_ifs with h
  · norm_num
  · have hr_half : 1 / 2 ≤ r := not_lt.mp h
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 2)).mpr
      (two_add_log_div_log_two_lt_two (by linarith) hr1)

/-- Strict monotonicity of `r ↦ Metric.upperBoxDim (expTakagiGraph r)` on `[1 / 2, 1)`. -/
theorem strictMonoOn_upperBoxDim_expTakagiGraph :
    StrictMonoOn (fun r : ℝ ↦ Metric.upperBoxDim (expTakagiGraph r)) (Ico (1 / 2) 1) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  dsimp only
  rw [upperBoxDim_expTakagiGraph_of_half_le hr₁.1 hr₁.2,
    upperBoxDim_expTakagiGraph_of_half_le hr₂.1 hr₂.2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
  have hlt_real : 2 + Real.log r₁ / Real.log 2 < 2 + Real.log r₂ / Real.log 2 := by
    gcongr
  have hpos_rhs : 0 < 2 + Real.log r₂ / Real.log 2 := by
    linarith [one_lt_two_add_log_div_log_two (hr₁.1.trans_lt h₁₂)]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hlt_real

/-- Strict monotonicity of `r ↦ Metric.lowerBoxDim (expTakagiGraph r)` on `[1 / 2, 1)`. -/
theorem strictMonoOn_lowerBoxDim_expTakagiGraph :
    StrictMonoOn (fun r : ℝ ↦ Metric.lowerBoxDim (expTakagiGraph r)) (Ico (1 / 2) 1) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  dsimp only
  rw [lowerBoxDim_eq_upperBoxDim_expTakagiGraph_of_half_le hr₁.1 hr₁.2,
    lowerBoxDim_eq_upperBoxDim_expTakagiGraph_of_half_le hr₂.1 hr₂.2]
  exact strictMonoOn_upperBoxDim_expTakagiGraph hr₁ hr₂ h₁₂

/-- Concrete benchmark evaluation at `r = 3 / 4`: both the lower and upper box-counting dimensions
of `Real.expTakagiGraph (3 / 4)` equal `ENNReal.ofReal (Real.log 3 / Real.log 2)`. -/
theorem boxDim_expTakagiGraph_three_fourths :
    Metric.lowerBoxDim (expTakagiGraph (3 / 4)) = ENNReal.ofReal (Real.log 3 / Real.log 2) ∧
      Metric.upperBoxDim (expTakagiGraph (3 / 4)) = ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  have hdim_eq : 2 + Real.log (3 / 4 : ℝ) / Real.log 2 = Real.log 3 / Real.log 2 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]
    push_cast
    field_simp [hlog2]
    ring
  refine ⟨?_, ?_⟩
  · rw [lowerBoxDim_expTakagiGraph_of_half_lt (by norm_num) (by norm_num), hdim_eq]
  · rw [upperBoxDim_expTakagiGraph_of_half_lt (by norm_num) (by norm_num), hdim_eq]

end FractalDimension

/-! ### Hausdorff Dimension Bounds and Exact Dimension for $|r| \le 1/2$ -/

section HausdorffDimension

/-- Projection lower bound on Hausdorff dimension: for every `r : ℝ`,
`1 ≤ dimH (expTakagiGraph r)`. -/
theorem one_le_dimH_expTakagiGraph (r : ℝ) :
    1 ≤ dimH (expTakagiGraph r) := by
  have himg : Prod.fst '' expTakagiGraph r = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_expTakagiGraph, Prod.exists, exists_and_right, exists_eq_right]
  have hfst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := fun x y ↦ by
    rw [Prod.edist_eq]
    exact (le_max_left _ _).trans_eq (one_mul _).symm
  calc (1 : ℝ≥0∞)
    _ = dimH (segment ℝ (0 : ℝ) 1) := (Real.dimH_segment zero_ne_one).symm
    _ = dimH (Icc (0 : ℝ) 1) := by rw [segment_eq_Icc zero_le_one]
    _ = dimH (Prod.fst '' expTakagiGraph r) := by rw [himg]
    _ ≤ dimH (expTakagiGraph r) := hfst.dimH_image_le (expTakagiGraph r)

/-- Hausdorff dimension upper bound from the box-counting dimension across `0 ≤ r < 1`:
`dimH (expTakagiGraph r) ≤`
`if r < 1 / 2 then 1 else ENNReal.ofReal (2 + Real.log r / Real.log 2)`. -/
theorem dimH_le_boxDim_expTakagiGraph {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    dimH (expTakagiGraph r) ≤
      if r < 1 / 2 then 1 else ENNReal.ofReal (2 + Real.log r / Real.log 2) :=
  (Metric.dimH_le_lowerBoxDim (expTakagiGraph r)).trans_eq
    (lowerBoxDim_expTakagiGraph hr0 hr1)

/-- For every `|r| < 1 / 2`, the Hausdorff dimension of `Real.expTakagiGraph r` equals `1`. -/
theorem dimH_expTakagiGraph_of_abs_lt_half {r : ℝ} (hr : |r| < 1 / 2) :
    dimH (expTakagiGraph r) = 1 :=
  le_antisymm
    ((Metric.dimH_le_lowerBoxDim (expTakagiGraph r)).trans_eq
      (lowerBoxDim_expTakagiGraph_of_abs_lt_half hr))
    (one_le_dimH_expTakagiGraph r)

/-- At the classical Takagi parameter `r = 1 / 2`, the Hausdorff dimension of
`Real.expTakagiGraph (1 / 2)` equals `1`. -/
theorem dimH_expTakagiGraph_half :
    dimH (expTakagiGraph (1 / 2)) = 1 :=
  le_antisymm
    ((Metric.dimH_le_lowerBoxDim (expTakagiGraph (1 / 2))).trans_eq
      lowerBoxDim_expTakagiGraph_half)
    (one_le_dimH_expTakagiGraph (1 / 2))

/-- Across the entire subcritical and critical range `0 ≤ r ≤ 1 / 2`, the Hausdorff dimension of
`Real.expTakagiGraph r` equals `1`. -/
theorem dimH_expTakagiGraph_of_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    dimH (expTakagiGraph r) = 1 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · exact dimH_expTakagiGraph_half
  · exact dimH_expTakagiGraph_of_abs_lt_half (abs_lt.mpr ⟨by linarith, hlt⟩)

end HausdorffDimension

end Real

end
