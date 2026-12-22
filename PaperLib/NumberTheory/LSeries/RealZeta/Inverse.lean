module

public import PaperLib.NumberTheory.LSeries.RealZeta.LogDeriv

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Smooth Inverse of the Negative Logarithmic Derivative of the Riemann Zeta Function

This module constructs and analyzes the global inverse `RiemannZeta.invNegLogDerivZeta` of
$s \mapsto -\zeta'(s)/\zeta(s)$ on $(0, \infty)$:

1. **Surjectivity and inverse definition**: existence of a unique $s > 1$ solving
   $-\zeta'(s)/\zeta(s) = y$ for every $y > 0$, definition of `RiemannZeta.invNegLogDerivZeta`
   (totalized to $0$ on $(-\infty, 0]$), left- and right-inverse identities, and equivalence
   `invNegLogDerivZeta y = s ↔ negLogDerivZeta s = y`.
2. **Monotonicity, regularity, and derivative formula**: strict anti-monotonicity and continuity
   on $(0, \infty)$, derivative formula $s'(y) = -(I(s(y)))^{-1}$ in terms of the Zipf Fisher
   information `RiemannZeta.zetaFisherInfo`, and real analyticity (`ContDiffOn ℝ ⊤`) on
   $(0, \infty)$.
3. **Asymptotics and explicit upper bounds**: boundary limits $+\infty$ as $y \to 0^+$ and $1$ as
   $y \to +\infty$, together with the explicit bounds `negLogDerivZeta 2 < 4` and
   `negLogDerivZeta 2 < Real.log 100`.

## Main declarations

- `RiemannZeta.exists_negLogDerivZeta_eq`, `RiemannZeta.invNegLogDerivZeta`,
  `RiemannZeta.invNegLogDerivZeta_def`, `RiemannZeta.invNegLogDerivZeta_of_nonpos`,
  `RiemannZeta.invNegLogDerivZeta_spec`, `RiemannZeta.negLogDerivZeta_invNegLogDerivZeta`,
  `RiemannZeta.invNegLogDerivZeta_negLogDerivZeta`, `RiemannZeta.invNegLogDerivZeta_eq_iff`
- `RiemannZeta.strictAntiOn_invNegLogDerivZeta`, `RiemannZeta.continuousOn_invNegLogDerivZeta`,
  `RiemannZeta.hasDerivAt_invNegLogDerivZeta`, `RiemannZeta.contDiffOn_invNegLogDerivZeta`
- `RiemannZeta.tendsto_invNegLogDerivZeta_nhdsGT_zero`,
  `RiemannZeta.tendsto_invNegLogDerivZeta_atTop`
- `RiemannZeta.negLogDerivZeta_two_lt_four`, `RiemannZeta.negLogDerivZeta_two_lt_log_hundred`

## References

* Bruno Ebner, Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
  parameter*, arXiv:2512.24128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace RiemannZeta

/-! ### 1. Definition and Inverse Identities -/

/-- For every $y > 0$, there exists $s > 1$ with `negLogDerivZeta s = y`. -/
theorem exists_negLogDerivZeta_eq {y : ℝ} (hy : 0 < y) :
    ∃ s, 1 < s ∧ negLogDerivZeta s = y := by
  have h_gt : ∀ᶠ s in 𝓝[>] (1 : ℝ), y < negLogDerivZeta s :=
    tendsto_negLogDerivZeta_nhdsGT_one.eventually_gt_atTop y
  obtain ⟨s₁, hs₁_gt, hs₁_mem⟩ := (h_gt.and self_mem_nhdsWithin).exists
  have hs₁ : 1 < s₁ := hs₁_mem
  have h_lt : ∀ᶠ s in atTop, negLogDerivZeta s < y :=
    tendsto_negLogDerivZeta_atTop.eventually_lt_const hy
  obtain ⟨s₂, hs₂_lt, hs₂_le⟩ := (h_lt.and (eventually_ge_atTop s₁)).exists
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Ioi 1 := fun x hx ↦ lt_of_lt_of_le hs₁ hx.1
  obtain ⟨s, hs_mem, hseq⟩ := intermediate_value_Icc' hs₂_le
    (contDiffOn_negLogDerivZeta.continuousOn.mono hsub) ⟨hs₂_lt.le, hs₁_gt.le⟩
  exact ⟨s, hsub hs_mem, hseq⟩

/-- Inverse of `RiemannZeta.negLogDerivZeta` mapping $(0, \infty)$ onto $(1, \infty)$, totalized
to $0$ for $y \le 0$. -/
noncomputable def invNegLogDerivZeta (y : ℝ) : ℝ :=
  if hy : 0 < y then (exists_negLogDerivZeta_eq hy).choose else 0

/-- Definitional unfolding of `RiemannZeta.invNegLogDerivZeta`. -/
theorem invNegLogDerivZeta_def (y : ℝ) :
    invNegLogDerivZeta y =
      if hy : 0 < y then (exists_negLogDerivZeta_eq hy).choose else 0 := by
  rfl

/-- On $(-\infty, 0]$, `RiemannZeta.invNegLogDerivZeta` is totalized to $0$. -/
@[simp, grind =]
theorem invNegLogDerivZeta_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    invNegLogDerivZeta y = 0 := by
  simp only [invNegLogDerivZeta_def, hy.not_gt, ↓reduceDIte]

/-- Specification of `RiemannZeta.invNegLogDerivZeta` for $y > 0$: $s(y) > 1$ and
$-\zeta'(s(y)) / \zeta(s(y)) = y$. -/
theorem invNegLogDerivZeta_spec {y : ℝ} (hy : 0 < y) :
    1 < invNegLogDerivZeta y ∧ negLogDerivZeta (invNegLogDerivZeta y) = y := by
  simp only [invNegLogDerivZeta_def, hy, ↓reduceDIte]
  exact (exists_negLogDerivZeta_eq hy).choose_spec

/-- Right-inverse identity for `RiemannZeta.invNegLogDerivZeta` on $(0, \infty)$. -/
@[simp]
theorem negLogDerivZeta_invNegLogDerivZeta {y : ℝ} (hy : 0 < y) :
    negLogDerivZeta (invNegLogDerivZeta y) = y :=
  (invNegLogDerivZeta_spec hy).2

/-- Left-inverse identity for `RiemannZeta.invNegLogDerivZeta` on $(1, \infty)$. -/
@[simp]
theorem invNegLogDerivZeta_negLogDerivZeta {s : ℝ} (hs : 1 < s) :
    invNegLogDerivZeta (negLogDerivZeta s) = s := by
  have hy : 0 < negLogDerivZeta s := negLogDerivZeta_pos hs
  have hspec := invNegLogDerivZeta_spec hy
  exact strictAntiOn_negLogDerivZeta.injOn hspec.1 hs hspec.2

/-- Equivalence characterizing `RiemannZeta.invNegLogDerivZeta y = s` for $y > 0$ and $s > 1$. -/
theorem invNegLogDerivZeta_eq_iff {y s : ℝ} (hy : 0 < y) (hs : 1 < s) :
    invNegLogDerivZeta y = s ↔ negLogDerivZeta s = y := by
  constructor
  · rintro rfl
    exact negLogDerivZeta_invNegLogDerivZeta hy
  · rintro rfl
    exact invNegLogDerivZeta_negLogDerivZeta hs

/-! ### 2. Monotonicity and Smoothness of `invNegLogDerivZeta` -/

/-- `RiemannZeta.invNegLogDerivZeta` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_invNegLogDerivZeta :
    StrictAntiOn invNegLogDerivZeta (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hs₁ := (invNegLogDerivZeta_spec hy₁).1
  have hs₂ := (invNegLogDerivZeta_spec hy₂).1
  by_contra hle
  push Not at hle
  have hle' := strictAntiOn_negLogDerivZeta.antitoneOn hs₁ hs₂ hle
  rw [negLogDerivZeta_invNegLogDerivZeta hy₁, negLogDerivZeta_invNegLogDerivZeta hy₂] at hle'
  linarith

/-- `RiemannZeta.invNegLogDerivZeta` is continuous on $(0, \infty)$. -/
theorem continuousOn_invNegLogDerivZeta :
    ContinuousOn invNegLogDerivZeta (Set.Ioi 0) := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let s₀ := invNegLogDerivZeta y₀
  have hs₀ : 1 < s₀ := (invNegLogDerivZeta_spec hy₀).1
  let δs := min (ε / 2) ((s₀ - 1) / 2)
  have hδs : 0 < δs := lt_min (half_pos hε) (half_pos (sub_pos.mpr hs₀))
  have ha : 1 < s₀ - δs := by linarith [min_le_right (ε / 2) ((s₀ - 1) / 2)]
  have hb : 1 < s₀ + δs := by linarith
  let y₁ := negLogDerivZeta (s₀ + δs)
  let y₂ := negLogDerivZeta (s₀ - δs)
  have hy₁ : 0 < y₁ := negLogDerivZeta_pos hb
  have hy₁0 : y₁ < y₀ := by
    have h := strictAntiOn_negLogDerivZeta hs₀ hb (by linarith)
    simpa [s₀, negLogDerivZeta_invNegLogDerivZeta hy₀] using h
  have hy₀2 : y₀ < y₂ := by
    have h := strictAntiOn_negLogDerivZeta ha hs₀ (by linarith)
    simpa [s₀, negLogDerivZeta_invNegLogDerivZeta hy₀] using h
  refine ⟨min (y₀ - y₁) (y₂ - y₀), lt_min (sub_pos.mpr hy₁0) (sub_pos.mpr hy₀2), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_pos : 0 < y := by linarith [abs_lt.mp hy |>.1, min_le_left (y₀ - y₁) (y₂ - y₀)]
  have hy_gt : y₁ < y := by linarith [abs_lt.mp hy |>.1, min_le_left (y₀ - y₁) (y₂ - y₀)]
  have hy_lt : y < y₂ := by linarith [abs_lt.mp hy |>.2, min_le_right (y₀ - y₁) (y₂ - y₀)]
  have hupper : invNegLogDerivZeta y < s₀ + δs := by
    simpa [y₁, invNegLogDerivZeta_negLogDerivZeta hb] using
      strictAntiOn_invNegLogDerivZeta hy₁ hy_pos hy_gt
  have hlower : s₀ - δs < invNegLogDerivZeta y := by
    simpa [y₂, invNegLogDerivZeta_negLogDerivZeta ha] using
      strictAntiOn_invNegLogDerivZeta hy_pos (negLogDerivZeta_pos ha) hy_lt
  have hdiff : |invNegLogDerivZeta y - s₀| < δs := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith [min_le_left (ε / 2) ((s₀ - 1) / 2)]

/-- For $y > 0$, `RiemannZeta.invNegLogDerivZeta` has derivative
$-(\zeta\text{-FisherInfo}(s(y)))^{-1}$. -/
theorem hasDerivAt_invNegLogDerivZeta {y : ℝ} (hy : 0 < y) :
    HasDerivAt invNegLogDerivZeta (-(zetaFisherInfo (invNegLogDerivZeta y))⁻¹) y := by
  have hs := (invNegLogDerivZeta_spec hy).1
  have hcont : ContinuousAt invNegLogDerivZeta y :=
    continuousOn_invNegLogDerivZeta.continuousAt (Ioi_mem_nhds hy)
  have hf : HasDerivAt negLogDerivZeta (-zetaFisherInfo (invNegLogDerivZeta y))
      (invNegLogDerivZeta y) := hasDerivAt_negLogDerivZeta hs
  have hf' : -zetaFisherInfo (invNegLogDerivZeta y) ≠ 0 :=
    neg_ne_zero.mpr (zetaFisherInfo_pos hs).ne'
  have hfg : ∀ᶠ z in 𝓝 y, negLogDerivZeta (invNegLogDerivZeta z) = z :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ negLogDerivZeta_invNegLogDerivZeta hz
  simpa only [inv_neg] using hf.of_local_left_inverse hcont hf' hfg

/-- `RiemannZeta.invNegLogDerivZeta` is real analytic ($C^\omega$, hence $C^\infty$) on
$(0, \infty)$. -/
theorem contDiffOn_invNegLogDerivZeta :
    ContDiffOn ℝ ⊤ invNegLogDerivZeta (Set.Ioi 0) := by
  intro y hy
  have hs : 1 < invNegLogDerivZeta y := (invNegLogDerivZeta_spec hy).1
  have hcont_f : ContDiffAt ℝ ⊤ negLogDerivZeta (invNegLogDerivZeta y) :=
    contDiffOn_negLogDerivZeta.contDiffAt (Ioi_mem_nhds hs)
  have hf' : HasDerivAt negLogDerivZeta (-zetaFisherInfo (invNegLogDerivZeta y))
      (invNegLogDerivZeta y) := hasDerivAt_negLogDerivZeta hs
  have hne : -zetaFisherInfo (invNegLogDerivZeta y) ≠ 0 :=
    neg_ne_zero.mpr (zetaFisherInfo_pos hs).ne'
  let f' : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-zetaFisherInfo (invNegLogDerivZeta y)) hne)
  have hf_fderiv : HasFDerivAt negLogDerivZeta (f' : ℝ →L[ℝ] ℝ) (invNegLogDerivZeta y) :=
    hf'.hasFDerivAt_equiv hne
  have hloc := hcont_f.to_localInverse hf_fderiv (by simp)
  rw [negLogDerivZeta_invNegLogDerivZeta hy] at hloc
  have hloc_eq : ∀ᶠ z in 𝓝 y,
      negLogDerivZeta (hcont_f.localInverse hf_fderiv (by simp) z) = z := by
    have hright := (hcont_f.hasStrictFDerivAt hf_fderiv (by simp)).eventually_right_inverse
    rw [negLogDerivZeta_invNegLogDerivZeta hy] at hright
    exact hright
  have hloc_gt : ∀ᶠ z in 𝓝 y, 1 < hcont_f.localInverse hf_fderiv (by simp) z := by
    have h0 : hcont_f.localInverse hf_fderiv (by simp) y = invNegLogDerivZeta y := by
      simpa [negLogDerivZeta_invNegLogDerivZeta hy] using
        hcont_f.localInverse_apply_image hf_fderiv (by simp)
    exact hloc.continuousAt.eventually (by rw [h0]; exact Ioi_mem_nhds hs)
  have hev_eq : invNegLogDerivZeta =ᶠ[𝓝 y] hcont_f.localInverse hf_fderiv (by simp) := by
    filter_upwards [Ioi_mem_nhds hy, hloc_eq, hloc_gt] with z hz hz_eq hz_gt
    exact (invNegLogDerivZeta_eq_iff hz hz_gt).mpr hz_eq
  exact (hloc.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-! ### 3. Boundary Limits and Explicit Upper Bounds -/

/-- As $y \to 0^+$, `RiemannZeta.invNegLogDerivZeta y` tends to $+\infty$. -/
theorem tendsto_invNegLogDerivZeta_nhdsGT_zero :
    Tendsto invNegLogDerivZeta (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let s : ℝ := max M 2
  have hs : 1 < s := lt_of_lt_of_le one_lt_two (le_max_right M 2)
  have hy₀ : 0 < negLogDerivZeta s := negLogDerivZeta_pos hs
  filter_upwards [Ioo_mem_nhdsGT hy₀] with y hy
  have hlt := strictAntiOn_invNegLogDerivZeta hy.1 hy₀ hy.2
  rw [invNegLogDerivZeta_negLogDerivZeta hs] at hlt
  exact (le_max_left M 2).trans hlt.le

/-- As $y \to +\infty$, `RiemannZeta.invNegLogDerivZeta y` tends to $1$. -/
theorem tendsto_invNegLogDerivZeta_atTop :
    Tendsto invNegLogDerivZeta atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let s : ℝ := 1 + ε
  have hs : 1 < s := by linarith
  refine ⟨negLogDerivZeta s + 1, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith [negLogDerivZeta_pos hs]
  have hy_gt : negLogDerivZeta s < y := by linarith
  have hlt := strictAntiOn_invNegLogDerivZeta (negLogDerivZeta_pos hs) hy_pos hy_gt
  rw [invNegLogDerivZeta_negLogDerivZeta hs] at hlt
  have h1 : 1 < invNegLogDerivZeta y := (invNegLogDerivZeta_spec hy_pos).1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tsum_le_sum_range_add_of_le_sub {a g : ℕ → ℝ} {k₀ : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hg : ∀ k, 0 ≤ g k)
    (htele : ∀ n, k₀ ≤ n → a n ≤ C * (g (n - 1) - g n)) :
    ∑' n : ℕ, a n ≤ ∑ n ∈ Finset.range k₀, a n + C * g (k₀ - 1) := by
  refine Real.tsum_le_of_sum_range_le ha fun N ↦ ?_
  rcases le_or_gt N k₀ with hN | hN
  · calc ∑ n ∈ Finset.range N, a n
        ≤ ∑ n ∈ Finset.range k₀, a n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun n _ _ ↦ ha n
      _ ≤ ∑ n ∈ Finset.range k₀, a n + C * g (k₀ - 1) :=
          le_add_of_nonneg_right (mul_nonneg hC (hg _))
  · rw [← Finset.sum_range_add_sum_Ico _ hN.le]
    have hsub := Finset.sum_Ico_sub (fun k : ℕ ↦ g (k - 1)) hN.le
    simp only [Nat.add_sub_cancel] at hsub
    rw [Finset.sum_sub_distrib] at hsub
    have htail : ∑ n ∈ Finset.Ico k₀ N, a n ≤ C * (g (k₀ - 1) - g (N - 1)) := by
      calc ∑ n ∈ Finset.Ico k₀ N, a n
          ≤ ∑ n ∈ Finset.Ico k₀ N, C * (g (n - 1) - g n) :=
            Finset.sum_le_sum fun n hn ↦ htele n (Finset.mem_Ico.mp hn).1
        _ = C * (∑ n ∈ Finset.Ico k₀ N, g (n - 1) - ∑ n ∈ Finset.Ico k₀ N, g n) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = C * (g (k₀ - 1) - g (N - 1)) := by congr 1; linarith [hsub]
    have hgN : 0 ≤ C * g (N - 1) := mul_nonneg hC (hg _)
    linarith [htail, hgN]

/-- Explicit upper bound $-\zeta'(2)/\zeta(2) < 4$. -/
theorem negLogDerivZeta_two_lt_four : negLogDerivZeta 2 < 4 := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  rw [negLogDerivZeta_eq_tsum h2]
  have hlog2_lt1 : Real.log 2 < 1 := by
    simpa [Real.log_exp] using
      Real.log_lt_log zero_lt_two (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hteles : ∀ n : ℕ, 3 ≤ n →
      Real.log (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) ≤
        4 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) := fun n hn ↦ by
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    let a := Real.sqrt ((n - 1 : ℕ) : ℝ)
    let b := Real.sqrt (n : ℝ)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by rw [hcast]; linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hn0
    have hab : a < b := Real.sqrt_lt_sqrt (by linarith [ha_pos]) (by rw [hcast]; linarith)
    have ha_sq : a ^ 2 = (n : ℝ) - 1 := by
      dsimp only [a]; rw [Real.sq_sqrt (by rw [hcast]; linarith), hcast]
    have hb_sq : b ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hdiff : a⁻¹ - b⁻¹ = 1 / (a * b * (b + a)) := by
      have h1 : (b - a) * (b + a) = 1 := by
        calc (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
          _ = 1 := by rw [hb_sq, ha_sq]; ring
      field_simp
      linarith [h1]
    have hden : a * b * (b + a) ≤ 2 * b ^ 3 := by
      have h1 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab.le hb_pos.le
      have h2 : b + a ≤ 2 * b := by linarith
      calc a * b * (b + a) ≤ (b * b) * (2 * b) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * b ^ 3 := by ring
    have hlog_le : Real.log (n : ℝ) ≤ 2 * b := by
      have hsq : Real.log (n : ℝ) = 2 * Real.log b := by
        rw [← hb_sq, Real.log_pow]; norm_num
      have h1 := Real.log_le_sub_one_of_pos hb_pos
      linarith [hsq, h1]
    have hrpow : (n : ℝ) ^ (-2 : ℝ) = (b ^ 4)⁻¹ := by
      rw [Real.rpow_neg hn0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, ← hb_sq]
      ring
    calc Real.log (n : ℝ) * (n : ℝ) ^ (-2 : ℝ)
        ≤ (2 * b) * (b ^ 4)⁻¹ := by
          rw [hrpow]; exact mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 4 * (1 / (2 * b ^ 3)) := by field_simp; ring
      _ ≤ 4 * (1 / (a * b * (b + a))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact one_div_le_one_div_of_le (by positivity) hden
      _ = 4 * (a⁻¹ - b⁻¹) := by rw [hdiff]
  have htsum_le := tsum_le_sum_range_add_of_le_sub (k₀ := 3) (C := 4)
    (g := fun k : ℕ ↦ (Real.sqrt (k : ℝ))⁻¹) (by norm_num)
    (fun n ↦ mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) (-2)))
    (fun _ ↦ by positivity) hteles
  have hhead : ∑ n ∈ Finset.range 3, Real.log (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = Real.log 2 / 4 := by
    simp [Finset.sum_range_succ]; ring
  have hsqrt : 4 / Real.sqrt 2 < 3 := by
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have h4lt : 4 < 3 * Real.sqrt 2 := by nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr h4lt
  have hnum_lt : ∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) < 4 := by
    have hrhs : (Real.sqrt ((3 - 1 : ℕ) : ℝ))⁻¹ = (Real.sqrt 2)⁻¹ := by norm_num
    linarith [htsum_le, hhead, hrhs, hlog2_lt1, hsqrt,
      show 4 * (Real.sqrt 2)⁻¹ = 4 / Real.sqrt 2 by ring]
  exact (div_lt_iff₀ (riemannZetaReal_pos h2)).mpr
    (by nlinarith [one_lt_riemannZetaReal h2, hnum_lt])

/-- Explicit upper bound $-\zeta'(2)/\zeta(2) < \log 100$. -/
theorem negLogDerivZeta_two_lt_log_hundred : negLogDerivZeta 2 < Real.log 100 := by
  have hexp : Real.exp 4 < 100 := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have h4 : 4 < Real.log 100 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hexp
  exact lt_trans negLogDerivZeta_two_lt_four h4

end RiemannZeta
