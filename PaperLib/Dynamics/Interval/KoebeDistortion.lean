module

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Cross-Ratio Expansion, Koebe Distortion, and One-Sided Singer Bounds

This module develops cross-ratio expansion and macroscopic Koebe bounded and Lebesgue measure
distortion for $C^3$ interval maps with nonpositive Schwarzian derivative, Singer's one-sided
attracting fixed-point multiplier bound, and concrete Möbius and positive-Schwarzian cubic
sharpness witnesses.

## Main declarations

- `Dynamics.crossRatio`, `Dynamics.absCrossRatio`: four-point cross-ratios on $\mathbb{R}$, with
  Möbius invariance (`Dynamics.crossRatio_moebius`, `Dynamics.absCrossRatio_moebius`).
- `Dynamics.crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn`: cross-ratio expansion for $C^3$
  noncritical maps on $[x_1, x_4]$ with nonpositive Schwarzian derivative.
- `Dynamics.HasNonposSchwarzianOn.koebeDistortion`,
  `Dynamics.HasNonposSchwarzianOn.measure_preimage_le_of_koebe`,
  `Dynamics.HasNonposSchwarzianOn.measure_image_le_of_koebe`: macroscopic Koebe bounded distortion
  and bidirectional Lebesgue measure distortion on subintervals with $\delta$-space in the image.
- `Dynamics.HasNegSchwarzianOn.deriv_lt_one_of_fixedPt_gt`,
  `Dynamics.HasNegSchwarzianOn.deriv_lt_one_of_fixedPt_lt`: Singer's one-sided attracting
  fixed-point multiplier bound ($0 < f'(q) < 1$).
- `Dynamics.koebeDistortion_moebius_witness`,
  `Dynamics.exists_crossRatio_gt_absCrossRatio_of_posSchwarzian`: concrete Möbius equality and
  positive-Schwarzian cubic sharpness witnesses.

## References

* Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios
  Piliouras, *Interval maps mimicking circle rotations*, arXiv:2411.01495 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Set MeasureTheory NNReal ENNReal

namespace Dynamics

section CrossRatio

/-- Four-point cross-ratio $(x_3 - x_1)(x_4 - x_2) / ((x_2 - x_1)(x_4 - x_3))$ on
$\mathbb{R}$. -/
noncomputable def crossRatio (x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  (x₃ - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x₃))

/-- Defining formula for `Dynamics.crossRatio`. -/
theorem crossRatio_def (x₁ x₂ x₃ x₄ : ℝ) :
    crossRatio x₁ x₂ x₃ x₄ = (x₃ - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x₃)) := rfl

/-- Unsigned four-point cross-ratio $|x_3 - x_1| |x_4 - x_2| / (|x_2 - x_1| |x_4 - x_3|)$ on
$\mathbb{R}$. -/
noncomputable def absCrossRatio (x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  |x₃ - x₁| * |x₄ - x₂| / (|x₂ - x₁| * |x₄ - x₃|)

/-- Defining formula for `Dynamics.absCrossRatio`. -/
theorem absCrossRatio_def (x₁ x₂ x₃ x₄ : ℝ) :
    absCrossRatio x₁ x₂ x₃ x₄ = |x₃ - x₁| * |x₄ - x₂| / (|x₂ - x₁| * |x₄ - x₃|) := rfl

/-- Algebraic decomposition $C(x_1, x_2, x_3, x_4) = 1 + \frac{(x_4 - x_1)(x_3 - x_2)}{(x_2 -
x_1)(x_4 - x_3)}$ when $x_2 \ne x_1$ and $x_4 \ne x_3$. -/
theorem crossRatio_eq_one_add {x₁ x₂ x₃ x₄ : ℝ} (h21 : x₂ - x₁ ≠ 0) (h43 : x₄ - x₃ ≠ 0) :
    crossRatio x₁ x₂ x₃ x₄ = 1 + (x₄ - x₁) * (x₃ - x₂) / ((x₂ - x₁) * (x₄ - x₃)) := by
  rw [crossRatio_def]; field_simp; ring

/-- Complementary cross-ratio identity $1 - C(x_1, x_2, x_3, x_4)^{-1} = \frac{(x_4 - x_1)(x_3 -
x_2)}{(x_3 - x_1)(x_4 - x_2)}$. -/
theorem one_sub_inv_crossRatio {x₁ x₂ x₃ x₄ : ℝ} (h31 : x₃ - x₁ ≠ 0) (h42 : x₄ - x₂ ≠ 0) :
    1 - (crossRatio x₁ x₂ x₃ x₄)⁻¹ =
      (x₄ - x₁) * (x₃ - x₂) / ((x₃ - x₁) * (x₄ - x₂)) := by
  rw [crossRatio_def]; field_simp; ring

/-- For monotonically ordered points $x_1 \le x_2 \le x_3 \le x_4$, `Dynamics.absCrossRatio` equals
`Dynamics.crossRatio`. -/
@[simp]
theorem absCrossRatio_eq_crossRatio_of_mono {x₁ x₂ x₃ x₄ : ℝ}
    (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ ≤ x₄) :
    absCrossRatio x₁ x₂ x₃ x₄ = crossRatio x₁ x₂ x₃ x₄ := by
  rw [absCrossRatio_def, crossRatio_def,
    abs_of_nonneg (sub_nonneg.mpr (h12.trans h23)),
    abs_of_nonneg (sub_nonneg.mpr (h23.trans h34)),
    abs_of_nonneg (sub_nonneg.mpr h12),
    abs_of_nonneg (sub_nonneg.mpr h34)]

/-- For antitonely ordered points $x_4 \le x_3 \le x_2 \le x_1$, `Dynamics.absCrossRatio` equals
`Dynamics.crossRatio`. -/
@[simp]
theorem absCrossRatio_eq_crossRatio_of_anti {x₁ x₂ x₃ x₄ : ℝ}
    (h43 : x₄ ≤ x₃) (h32 : x₃ ≤ x₂) (h21 : x₂ ≤ x₁) :
    absCrossRatio x₁ x₂ x₃ x₄ = crossRatio x₁ x₂ x₃ x₄ := by
  rw [absCrossRatio_def, crossRatio_def,
    abs_of_nonpos (sub_nonpos.mpr (h32.trans h21)),
    abs_of_nonpos (sub_nonpos.mpr (h43.trans h32)),
    abs_of_nonpos (sub_nonpos.mpr h21),
    abs_of_nonpos (sub_nonpos.mpr h43)]
  ring

/-- Möbius invariance of `Dynamics.crossRatio`: any nondegenerate Möbius map $M(x) = (a x + b) /
(c x + d)$ ($a d - b c \ne 0$) regular at $x_1, x_2, x_3, x_4$ preserves the cross-ratio. -/
theorem crossRatio_moebius {a b c d x₁ x₂ x₃ x₄ : ℝ} (hdet : a * d - b * c ≠ 0)
    (h1 : c * x₁ + d ≠ 0) (h2 : c * x₂ + d ≠ 0) (h3 : c * x₃ + d ≠ 0) (h4 : c * x₄ + d ≠ 0)
    (h21 : x₂ - x₁ ≠ 0) (h43 : x₄ - x₃ ≠ 0) :
    crossRatio ((a * x₁ + b) / (c * x₁ + d)) ((a * x₂ + b) / (c * x₂ + d))
      ((a * x₃ + b) / (c * x₃ + d)) ((a * x₄ + b) / (c * x₄ + d)) =
      crossRatio x₁ x₂ x₃ x₄ := by
  rw [crossRatio_def, crossRatio_def]
  have hsub : ∀ u v : ℝ, c * u + d ≠ 0 → c * v + d ≠ 0 →
      (a * u + b) / (c * u + d) - (a * v + b) / (c * v + d) =
        (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) := fun u v hu hv ↦ by
    rw [div_sub_div _ _ hu hv, div_left_inj₀ (mul_ne_zero hu hv)]; ring
  rw [hsub x₃ x₁ h3 h1, hsub x₄ x₂ h4 h2, hsub x₂ x₁ h2 h1, hsub x₄ x₃ h4 h3]
  field_simp

/-- Möbius invariance of `Dynamics.absCrossRatio`. -/
theorem absCrossRatio_moebius {a b c d x₁ x₂ x₃ x₄ : ℝ} (hdet : a * d - b * c ≠ 0)
    (h1 : c * x₁ + d ≠ 0) (h2 : c * x₂ + d ≠ 0) (h3 : c * x₃ + d ≠ 0) (h4 : c * x₄ + d ≠ 0)
    (h21 : x₂ - x₁ ≠ 0) (h43 : x₄ - x₃ ≠ 0) :
    absCrossRatio ((a * x₁ + b) / (c * x₁ + d)) ((a * x₂ + b) / (c * x₂ + d))
      ((a * x₃ + b) / (c * x₃ + d)) ((a * x₄ + b) / (c * x₄ + d)) =
      absCrossRatio x₁ x₂ x₃ x₄ := by
  have hsub : ∀ u v : ℝ, c * u + d ≠ 0 → c * v + d ≠ 0 →
      |(a * u + b) / (c * u + d) - (a * v + b) / (c * v + d)| =
        |a * d - b * c| * |u - v| / (|c * u + d| * |c * v + d|) := fun u v hu hv ↦ by
    have heq : (a * u + b) / (c * u + d) - (a * v + b) / (c * v + d) =
        (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) := by
      rw [div_sub_div _ _ hu hv, div_left_inj₀ (mul_ne_zero hu hv)]; ring
    rw [heq, abs_div, abs_mul, abs_mul]
  rw [absCrossRatio_def, absCrossRatio_def,
    hsub x₃ x₁ h3 h1, hsub x₄ x₂ h4 h2, hsub x₂ x₁ h2 h1, hsub x₄ x₃ h4 h3]
  have ha1 : |c * x₁ + d| ≠ 0 := abs_ne_zero.mpr h1
  have ha2 : |c * x₂ + d| ≠ 0 := abs_ne_zero.mpr h2
  have ha3 : |c * x₃ + d| ≠ 0 := abs_ne_zero.mpr h3
  have ha4 : |c * x₄ + d| ≠ 0 := abs_ne_zero.mpr h4
  have hadet : |a * d - b * c| ≠ 0 := abs_ne_zero.mpr hdet
  have ha21 : |x₂ - x₁| ≠ 0 := abs_ne_zero.mpr h21
  have ha43 : |x₄ - x₃| ≠ 0 := abs_ne_zero.mpr h43
  field_simp

end CrossRatio

section CrossRatioExpansion

private lemma hasNonposSchwarzianOn_neg {φ : ℝ → ℝ} {U : Set ℝ}
    (hφ : HasNonposSchwarzianOn φ U) : HasNonposSchwarzianOn (-φ) U := by
  refine ⟨fun x hx ↦ (hφ.1 x hx).neg, fun x hx hderiv ↦ ?_⟩
  have h1 : deriv (-φ) = -deriv φ := funext fun y ↦ deriv.neg
  have h2 : iteratedDeriv 2 (-φ) = -iteratedDeriv 2 φ := funext fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv.neg, iteratedDeriv_succ,
      iteratedDeriv_one]
    rfl
  have h3 : iteratedDeriv 3 (-φ) x = -iteratedDeriv 3 φ x := by
    rw [iteratedDeriv_succ, h2, deriv.neg, ← iteratedDeriv_succ]
  have hne : deriv φ x ≠ 0 := by simpa [h1] using hderiv
  have hs : schwarzian (-φ) x = schwarzian φ x := by
    rw [schwarzian_def, schwarzian_def, h1, h2, h3]
    simp only [Pi.neg_apply, neg_div_neg_eq]
  rw [hs]
  exact hφ.2 x hx hne

private lemma hasDerivAt_invSqrtDeriv {Φ : ℝ → ℝ} {u : ℝ}
    (hC3 : ContDiffAt ℝ 3 Φ u) (hpos : 0 < deriv Φ u) :
    let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv Φ t))
    HasDerivAt Ψ (-1 / 2 * (iteratedDeriv 2 Φ u / deriv Φ u) * Ψ u) u ∧
      HasDerivAt (deriv Ψ) (-1 / 2 * schwarzian Φ u * Ψ u) u := by
  intro Ψ
  have hdf2 : ContDiffAt ℝ 2 (deriv Φ) u := hC3.derivWithin (by norm_num)
  have hddf1 : ContDiffAt ℝ 1 (deriv (deriv Φ)) u := hdf2.derivWithin (by norm_num)
  have hpos_ev : ∀ᶠ t in 𝓝 u, 0 < deriv Φ t :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).eventually_lt
      hdf2.continuousAt hpos
  have hd1_ev : ∀ᶠ t in 𝓝 u,
      HasDerivAt Ψ (-1 / 2 * (deriv (deriv Φ) t / deriv Φ t) * Ψ t) t := by
    filter_upwards [hpos_ev, hdf2.eventually (by norm_num)] with t ht hdt
    have hlog := (hdt.differentiableAt (by norm_num)).hasDerivAt.log ht.ne'
    have hexp := (hlog.const_mul (-1 / 2 : ℝ)).exp
    refine hexp.congr_deriv ?_
    dsimp only [Ψ]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd1_ev.self_of_nhds
  · have hd_eq : deriv Ψ =ᶠ[𝓝 u] fun t ↦ -1 / 2 * (deriv (deriv Φ) t / deriv Φ t) * Ψ t :=
      hd1_ev.mono fun t ht ↦ ht.deriv
    have hd_q : HasDerivAt (fun t ↦ deriv (deriv Φ) t / deriv Φ t)
        ((deriv (deriv (deriv Φ)) u * deriv Φ u - deriv (deriv Φ) u * deriv (deriv Φ) u) /
          deriv Φ u ^ 2) u :=
      (hddf1.differentiableAt (by norm_num)).hasDerivAt.div
        (hdf2.differentiableAt (by norm_num)).hasDerivAt hpos.ne'
    have hprod := ((hd_q.const_mul (-1 / 2 : ℝ)).mul hd1_ev.self_of_nhds).congr_of_eventuallyEq
      hd_eq
    refine hprod.congr_deriv ?_
    rw [schwarzian_def]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have hne : deriv Φ u ≠ 0 := hpos.ne'
    field_simp
    ring

private lemma convexOn_invSqrtDeriv_of_nonpos {Φ : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hC3 : ∀ u ∈ D, ContDiffAt ℝ 3 Φ u)
    (hpos : ∀ u ∈ D, 0 < deriv Φ u) (hS : ∀ u ∈ D, schwarzian Φ u ≤ 0) :
    ConvexOn ℝ D (fun t ↦ Real.exp (-1 / 2 * Real.log (deriv Φ t))) := by
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv Φ t))
  have hd1 : ∀ u ∈ D, HasDerivAt Ψ (-1 / 2 * (iteratedDeriv 2 Φ u / deriv Φ u) * Ψ u) u :=
    fun u hu ↦ (hasDerivAt_invSqrtDeriv (hC3 u hu) (hpos u hu)).1
  have hd2 : ∀ u ∈ D, HasDerivAt (deriv Ψ) (-1 / 2 * schwarzian Φ u * Ψ u) u :=
    fun u hu ↦ (hasDerivAt_invSqrtDeriv (hC3 u hu) (hpos u hu)).2
  refine convexOn_of_deriv2_nonneg' hD
    (fun u hu ↦ (hd1 u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd2 u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  change 0 ≤ deriv (deriv Ψ) u
  rw [(hd2 u hu).deriv]
  have hΨ : 0 ≤ Ψ u := (Real.exp_pos _).le
  nlinarith [hS u hu]

private lemma normalized_crossRatio_ge {Φ : ℝ → ℝ} {u₃ : ℝ} (hu₃ : 1 < u₃)
    (hC3 : ∀ u ≥ 0, ContDiffAt ℝ 3 Φ u) (hpos : ∀ u ≥ 0, 0 < deriv Φ u)
    (hS : ∀ u ≥ 0, schwarzian Φ u ≤ 0) (h0 : Φ 0 = 0) (h1 : Φ 1 = 1)
    (hunbdd : ∀ M : ℝ, ∃ u ≥ 0, M < Φ u) :
    u₃ ≤ Φ u₃ := by
  by_contra! hlt
  have hcont_Ici : ContinuousOn Φ (Set.Ici 0) :=
    fun u hu ↦ (hC3 u hu).continuousAt.continuousWithinAt
  have hdiff_Ici : DifferentiableOn ℝ Φ (Set.Ici 0) :=
    fun u hu ↦ (hC3 u hu).differentiableAt (by norm_num) |>.differentiableWithinAt
  obtain ⟨c₁, hc₁, hc₁d⟩ := exists_deriv_eq_slope Φ zero_lt_one
    (hcont_Ici.mono Set.Icc_subset_Ici_self)
    (hdiff_Ici.mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Ici_self))
  rw [h1, h0] at hc₁d
  norm_num at hc₁d
  obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope Φ hu₃
    (hcont_Ici.mono fun _ hw ↦ zero_le_one.trans hw.1)
    (hdiff_Ici.mono (Set.Ioo_subset_Icc_self.trans fun _ hw ↦ zero_le_one.trans hw.1))
  rw [h1] at hc₂d
  have hc₂_lt_one : deriv Φ c₂ < 1 := by
    rw [hc₂d, div_lt_one (sub_pos.mpr hu₃)]
    linarith
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv Φ t))
  have hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ :=
    convexOn_invSqrtDeriv_of_nonpos (convex_Ici 0) hC3 hpos hS
  have hc₁_mem : c₁ ∈ Set.Ici (0 : ℝ) := hc₁.1.le
  have hc₂_mem : c₂ ∈ Set.Ici (0 : ℝ) := (zero_lt_one.trans hc₂.1).le
  have hΨc₁ : Ψ c₁ = 1 := by simp [Ψ, hc₁d]
  have hΨc₂ : 1 < Ψ c₂ := by
    have hc₂_pos : 0 < deriv Φ c₂ := hpos c₂ hc₂_mem
    have hlog_neg : Real.log (deriv Φ c₂) < 0 := Real.log_neg hc₂_pos hc₂_lt_one
    simpa [Ψ] using Real.one_lt_exp_iff.mpr (by linarith)
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  let m : ℝ := (Ψ c₂ - Ψ c₁) / (c₂ - c₁)
  have hm_pos : 0 < m := div_pos (sub_pos.mpr (hΨc₁ ▸ hΨc₂)) (sub_pos.mpr hc12)
  have hΨ_lin : ∀ t ≥ c₂, 1 + m * (t - c₂) ≤ Ψ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hct
    · linarith
    · have ht_mem : t ∈ Set.Ici (0 : ℝ) := hc₂_mem.trans ht
      have hden : 0 < t - c₁ := sub_pos.mpr (hc12.trans hct)
      have hsec := hΨ_conv.secant_mono hc₁_mem hc₂_mem ht_mem hc12.ne' (hc12.trans hct).ne' hct.le
      rw [div_le_div_iff₀ (sub_pos.mpr hc12) hden] at hsec
      have hle : Ψ c₂ + m * (t - c₂) ≤ Ψ t := by
        have hm_eq : m * (c₂ - c₁) = Ψ c₂ - Ψ c₁ := div_mul_cancel₀ _ (sub_pos.mpr hc12).ne'
        nlinarith
      linarith
  let H : ℝ → ℝ := fun t ↦ Φ t + (m * (1 + m * (t - c₂)))⁻¹
  have hH_anti : AntitoneOn H (Set.Ici c₂) := by
    have hlin_pos : ∀ t ∈ Set.Ici c₂, 0 < 1 + m * (t - c₂) := fun t ht ↦ by
      have : 0 ≤ m * (t - c₂) := mul_nonneg hm_pos.le (sub_nonneg.mpr ht)
      linarith
    have hH_deriv : ∀ t ∈ Set.Ici c₂,
        HasDerivAt H (deriv Φ t - 1 / (1 + m * (t - c₂)) ^ 2) t := by
      intro t ht
      have ht0 : t ∈ Set.Ici (0 : ℝ) := hc₂_mem.trans ht
      have hΦt := (hC3 t ht0).differentiableAt (by norm_num) |>.hasDerivAt
      have hden_ne : m * (1 + m * (t - c₂)) ≠ 0 := mul_ne_zero hm_pos.ne' (hlin_pos t ht).ne'
      have hlin_d : HasDerivAt (fun s : ℝ ↦ m * (1 + m * (s - c₂))) (m * m) t := by
        have h1d : HasDerivAt (fun s : ℝ ↦ 1 + m * (s - c₂)) (m * 1) t :=
          ((hasDerivAt_id t).sub_const c₂).const_mul m |>.const_add 1
        simpa using h1d.const_mul m
      have hinv_d : HasDerivAt (fun s : ℝ ↦ (m * (1 + m * (s - c₂)))⁻¹)
          (-(m * m) / (m * (1 + m * (t - c₂))) ^ 2) t := hlin_d.inv hden_ne
      refine (hΦt.add hinv_d).congr_deriv ?_
      have hm_ne : m ≠ 0 := hm_pos.ne'
      field_simp
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici c₂)
      (fun t ht ↦ (hH_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (HasDerivAt.differentiableAt (hH_deriv t (interior_subset ht))).differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Ici c₂ := interior_subset ht
    rw [(hH_deriv t ht_mem).deriv]
    have hΨt : 1 + m * (t - c₂) ≤ Ψ t := hΨ_lin t ht_mem
    have hΨ_sq : Ψ t ^ 2 = (deriv Φ t)⁻¹ := by
      dsimp only [Ψ]
      rw [← Real.exp_natCast_mul]
      have hexp : ((2 : ℕ) : ℝ) * (-1 / 2 * Real.log (deriv Φ t)) = -Real.log (deriv Φ t) := by
        push_cast; ring
      rw [hexp, Real.exp_neg, Real.exp_log (hpos t (hc₂_mem.trans ht_mem))]
    have hΦ_eq : deriv Φ t = 1 / Ψ t ^ 2 := by
      rw [hΨ_sq, one_div, inv_inv]
    rw [hΦ_eq]
    have hsq : (1 + m * (t - c₂)) ^ 2 ≤ Ψ t ^ 2 :=
      pow_le_pow_left₀ (hlin_pos t ht_mem).le hΨt 2
    have hdiv : 1 / Ψ t ^ 2 ≤ 1 / (1 + m * (t - c₂)) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (hlin_pos t ht_mem)) hsq
    linarith
  obtain ⟨u, hu0, huM⟩ := hunbdd (Φ c₂ + 1 / m)
  have hΦ_strictMono : StrictMonoOn Φ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont_Ici fun t ht ↦ hpos t (interior_subset ht)
  let w : ℝ := max u c₂
  have hw_c₂ : c₂ ≤ w := le_max_right u c₂
  have hw_anti : H w ≤ H c₂ := hH_anti (Set.mem_Ici.mpr le_rfl) hw_c₂ hw_c₂
  have hHc₂ : H c₂ = Φ c₂ + 1 / m := by simp [H]
  have hden_pos : 0 < m * (1 + m * (w - c₂)) :=
    mul_pos hm_pos (by linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hw_c₂)])
  have hΦw_lt : Φ w < Φ c₂ + 1 / m := by
    have : 0 < (m * (1 + m * (w - c₂)))⁻¹ := inv_pos.mpr hden_pos
    change Φ w + (m * (1 + m * (w - c₂)))⁻¹ ≤ H c₂ at hw_anti
    linarith
  have hΦu_le : Φ u ≤ Φ w := hΦ_strictMono.monotoneOn hu0 (hc₂_mem.trans hw_c₂) (le_max_left u c₂)
  linarith

private lemma crossRatio_le_crossRatio_of_pos_deriv {φ : ℝ → ℝ} {x₁ x₂ x₃ x₄ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc x₁ x₄))
    (hpos : ∀ x ∈ Set.Icc x₁ x₄, 0 < deriv φ x) :
    crossRatio x₁ x₂ x₃ x₄ ≤ crossRatio (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by
  have hcont : ContinuousOn φ (Set.Icc x₁ x₄) :=
    fun x hx ↦ (hφ.1 x hx).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn φ (Set.Icc x₁ x₄) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₁ x₄) hcont fun x hx ↦ hpos x (interior_subset hx)
  have hx₁ : x₁ ∈ Set.Icc x₁ x₄ := ⟨le_rfl, (h12.trans (h23.trans h34)).le⟩
  have hx₂ : x₂ ∈ Set.Icc x₁ x₄ := ⟨h12.le, (h23.trans h34).le⟩
  have hx₃ : x₃ ∈ Set.Icc x₁ x₄ := ⟨(h12.trans h23).le, h34.le⟩
  have hx₄ : x₄ ∈ Set.Icc x₁ x₄ := ⟨(h12.trans (h23.trans h34)).le, le_rfl⟩
  set y₁ := φ x₁; set y₂ := φ x₂; set y₃ := φ x₃; set y₄ := φ x₄
  have hy12 : y₁ < y₂ := hstrict hx₁ hx₂ h12
  have hy23 : y₂ < y₃ := hstrict hx₂ hx₃ h23
  have hy34 : y₃ < y₄ := hstrict hx₃ hx₄ h34
  let a₀ : ℝ := (x₂ - x₁) * x₄
  let b₀ : ℝ := x₁ * (x₄ - x₂)
  let c₀ : ℝ := x₂ - x₁
  let d₀ : ℝ := x₄ - x₂
  let S₀ : ℝ → ℝ := fun u ↦ (a₀ * u + b₀) / (c₀ * u + d₀)
  have hc₀_pos : 0 < c₀ := sub_pos.mpr h12
  have hd₀_pos : 0 < d₀ := sub_pos.mpr (h23.trans h34)
  have hdet₀_pos : 0 < a₀ * d₀ - b₀ * c₀ := by
    have : a₀ * d₀ - b₀ * c₀ = (x₂ - x₁) * (x₄ - x₂) * (x₄ - x₁) := by ring
    rw [this]
    exact mul_pos (mul_pos hc₀_pos hd₀_pos) (sub_pos.mpr (h12.trans (h23.trans h34)))
  have hden₀_pos : ∀ u ≥ 0, 0 < c₀ * u + d₀ := fun u hu ↦ by nlinarith
  have hS₀_mem : ∀ u ≥ 0, S₀ u ∈ Set.Ico x₁ x₄ := fun u hu ↦ by
    have hden := hden₀_pos u hu
    have h1 : S₀ u - x₁ = u * (x₂ - x₁) * (x₄ - x₁) / (c₀ * u + d₀) := by
      change (a₀ * u + b₀) / (c₀ * u + d₀) - x₁ = u * (x₂ - x₁) * (x₄ - x₁) / (c₀ * u + d₀)
      rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
      dsimp [a₀, b₀, c₀, d₀]
      ring
    have h2 : x₄ - S₀ u = (x₄ - x₁) * (x₄ - x₂) / (c₀ * u + d₀) := by
      change x₄ - (a₀ * u + b₀) / (c₀ * u + d₀) = (x₄ - x₁) * (x₄ - x₂) / (c₀ * u + d₀)
      rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
      dsimp [a₀, b₀, c₀, d₀]
      ring
    have hx41 : 0 < x₄ - x₁ := sub_pos.mpr (h12.trans (h23.trans h34))
    refine ⟨?_, ?_⟩
    · have : 0 ≤ u * (x₂ - x₁) * (x₄ - x₁) / (c₀ * u + d₀) :=
        div_nonneg (mul_nonneg (mul_nonneg hu hc₀_pos.le) hx41.le) hden.le
      linarith
    · have : 0 < (x₄ - x₁) * (x₄ - x₂) / (c₀ * u + d₀) :=
        div_pos (mul_pos hx41 hd₀_pos) hden
      linarith
  let a₁ : ℝ := y₄ - y₂
  let b₁ : ℝ := -y₁ * (y₄ - y₂)
  let c₁ : ℝ := -(y₂ - y₁)
  let d₁ : ℝ := (y₂ - y₁) * y₄
  let T : ℝ → ℝ := fun y ↦ (a₁ * y + b₁) / (c₁ * y + d₁)
  have hdet₁_pos : 0 < a₁ * d₁ - b₁ * c₁ := by
    have : a₁ * d₁ - b₁ * c₁ = (y₄ - y₂) * (y₂ - y₁) * (y₄ - y₁) := by ring
    rw [this]
    exact mul_pos (mul_pos (sub_pos.mpr (hy23.trans hy34)) (sub_pos.mpr hy12))
      (sub_pos.mpr (hy12.trans (hy23.trans hy34)))
  have hden₁_pos : ∀ y < y₄, 0 < c₁ * y + d₁ := fun y hy ↦ by
    have : c₁ * y + d₁ = (y₂ - y₁) * (y₄ - y) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr hy12) (sub_pos.mpr hy)
  let Φ : ℝ → ℝ := fun u ↦ T (φ (S₀ u))
  have hΦ_lt_y₄ : ∀ u ≥ 0, φ (S₀ u) < y₄ := fun u hu ↦ by
    have hs := hS₀_mem u hu
    exact hstrict (Set.Ico_subset_Icc_self hs) hx₄ hs.2
  have hΦ_C3 : ∀ u ≥ 0, ContDiffAt ℝ 3 Φ u := fun u hu ↦ by
    have hS_c3 : ContDiffAt ℝ 3 S₀ u := contDiffAt_three_moebius (hden₀_pos u hu).ne'
    have hφ_c3 : ContDiffAt ℝ 3 φ (S₀ u) := hφ.1 _ (Set.Ico_subset_Icc_self (hS₀_mem u hu))
    have hT_c3 : ContDiffAt ℝ 3 T (φ (S₀ u)) :=
      contDiffAt_three_moebius (hden₁_pos _ (hΦ_lt_y₄ u hu)).ne'
    exact hT_c3.comp u (hφ_c3.comp u hS_c3)
  have hΦ_pos : ∀ u ≥ 0, 0 < deriv Φ u := fun u hu ↦ by
    have hS_c3 : ContDiffAt ℝ 3 S₀ u := contDiffAt_three_moebius (hden₀_pos u hu).ne'
    have hφ_c3 : ContDiffAt ℝ 3 φ (S₀ u) := hφ.1 _ (Set.Ico_subset_Icc_self (hS₀_mem u hu))
    have hT_c3 : ContDiffAt ℝ 3 T (φ (S₀ u)) :=
      contDiffAt_three_moebius (hden₁_pos _ (hΦ_lt_y₄ u hu)).ne'
    change 0 < deriv (T ∘ (φ ∘ S₀)) u
    rw [deriv_comp u (hT_c3.differentiableAt (by norm_num))
        ((hφ_c3.comp u hS_c3).differentiableAt (by norm_num)),
      deriv_comp u (hφ_c3.differentiableAt (by norm_num)) (hS_c3.differentiableAt (by norm_num))]
    change 0 < deriv (fun y ↦ (a₁ * y + b₁) / (c₁ * y + d₁)) (φ (S₀ u)) *
      (deriv φ (S₀ u) * deriv (fun t ↦ (a₀ * t + b₀) / (c₀ * t + d₀)) u)
    rw [deriv_moebius (hden₁_pos _ (hΦ_lt_y₄ u hu)).ne',
      deriv_moebius (hden₀_pos u hu).ne']
    have h1 : 0 < (a₁ * d₁ - b₁ * c₁) / (c₁ * φ (S₀ u) + d₁) ^ 2 :=
      div_pos hdet₁_pos (sq_pos_of_ne_zero (hden₁_pos _ (hΦ_lt_y₄ u hu)).ne')
    have h2 : 0 < deriv φ (S₀ u) := hpos _ (Set.Ico_subset_Icc_self (hS₀_mem u hu))
    have h3 : 0 < (a₀ * d₀ - b₀ * c₀) / (c₀ * u + d₀) ^ 2 :=
      div_pos hdet₀_pos (sq_pos_of_ne_zero (hden₀_pos u hu).ne')
    positivity
  have hΦ_S : ∀ u ≥ 0, schwarzian Φ u ≤ 0 := fun u hu ↦ by
    have hS_c3 : ContDiffAt ℝ 3 S₀ u := contDiffAt_three_moebius (hden₀_pos u hu).ne'
    have hφ_c3 : ContDiffAt ℝ 3 φ (S₀ u) := hφ.1 _ (Set.Ico_subset_Icc_self (hS₀_mem u hu))
    have hS_dpos : 0 < deriv S₀ u := by
      rw [deriv_moebius (hden₀_pos u hu).ne']
      exact div_pos hdet₀_pos (sq_pos_of_ne_zero (hden₀_pos u hu).ne')
    have hφ_dpos : 0 < deriv φ (S₀ u) := hpos _ (Set.Ico_subset_Icc_self (hS₀_mem u hu))
    change schwarzian (fun t ↦ (a₁ * (φ ∘ S₀) t + b₁) / (c₁ * (φ ∘ S₀) t + d₁)) u ≤ 0
    rw [schwarzian_moebius_comp hdet₁_pos.ne' (hφ_c3.comp u hS_c3)
        (hden₁_pos _ (hΦ_lt_y₄ u hu)).ne',
      schwarzian_comp hS_c3 hφ_c3 hφ_dpos.ne', schwarzian_moebius (hden₀_pos u hu).ne', add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (hφ.2 _ (Set.Ico_subset_Icc_self (hS₀_mem u hu)) hφ_dpos.ne') (sq_nonneg _)
  have hS₀_zero : S₀ 0 = x₁ := by
    change (a₀ * 0 + b₀) / (c₀ * 0 + d₀) = x₁
    rw [div_eq_iff (hden₀_pos 0 le_rfl).ne']
    dsimp [a₀, b₀, c₀, d₀]; ring
  have hS₀_one : S₀ 1 = x₂ := by
    change (a₀ * 1 + b₀) / (c₀ * 1 + d₀) = x₂
    rw [div_eq_iff (hden₀_pos 1 zero_le_one).ne']
    dsimp [a₀, b₀, c₀, d₀]; ring
  have hT_eq : ∀ y : ℝ, T y = (y - y₁) * (y₄ - y₂) / ((y₂ - y₁) * (y₄ - y)) := fun y ↦ by
    dsimp [T, a₁, b₁, c₁, d₁]; ring
  have hΦ_zero : Φ 0 = 0 := by simp [Φ, hS₀_zero, hT_eq, y₁]
  have hΦ_one : Φ 1 = 1 := by
    dsimp only [Φ]
    rw [hS₀_one, hT_eq]
    have hy21 : φ x₂ - φ x₁ ≠ 0 := (sub_pos.mpr hy12).ne'
    have hy42 : φ x₄ - φ x₂ ≠ 0 := (sub_pos.mpr (hy23.trans hy34)).ne'
    dsimp only [y₁, y₂, y₄]
    field_simp
  have hunbdd : ∀ M : ℝ, ∃ u ≥ 0, M < Φ u := by
    intro M
    let M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let ε : ℝ := min ((y₄ - y₁) / 2) ((y₄ - y₁) * (y₄ - y₂) / (4 * (y₂ - y₁) * M'))
    have hy41 : 0 < y₄ - y₁ := sub_pos.mpr (hy12.trans (hy23.trans hy34))
    have hy21 : 0 < y₂ - y₁ := sub_pos.mpr hy12
    have hy42 : 0 < y₄ - y₂ := sub_pos.mpr (hy23.trans hy34)
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_le1 : ε ≤ (y₄ - y₁) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ (y₄ - y₁) * (y₄ - y₂) / (4 * (y₂ - y₁) * M') := min_le_right _ _
    let y : ℝ := y₄ - ε
    have hy_mem : y ∈ Set.Ioo y₁ y₄ := ⟨by linarith, by linarith⟩
    have hx14 : x₁ ≤ x₄ := (h12.trans (h23.trans h34)).le
    obtain ⟨x, hx_mem, hφx⟩ := intermediate_value_Ioo hx14 hcont hy_mem
    let u : ℝ := (x - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x))
    have hu_pos : 0 < u := div_pos (mul_pos (sub_pos.mpr hx_mem.1) hd₀_pos)
      (mul_pos hc₀_pos (sub_pos.mpr hx_mem.2))
    have hSu : S₀ u = x := by
      have hx21 : x₂ - x₁ ≠ 0 := hc₀_pos.ne'
      have hx4x : x₄ - x ≠ 0 := (sub_pos.mpr hx_mem.2).ne'
      change (a₀ * ((x - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x))) + b₀) /
        (c₀ * ((x - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x))) + d₀) = x
      rw [div_eq_iff (hden₀_pos u hu_pos.le).ne']
      dsimp only [a₀, b₀, c₀, d₀, u]
      field_simp
      ring
    refine ⟨u, hu_pos.le, ?_⟩
    change M < T (φ (S₀ u))
    rw [hSu, hφx, hT_eq]
    have hsub1 : (y₄ - y₁) / 2 ≤ y - y₁ := by dsimp [y]; linarith
    have hsub2 : y₄ - y = ε := by dsimp [y]; ring
    rw [hsub2]
    have hnum : (y₄ - y₁) / 2 * (y₄ - y₂) ≤ (y - y₁) * (y₄ - y₂) :=
      mul_le_mul_of_nonneg_right hsub1 hy42.le
    have hden_le : (y₂ - y₁) * ε ≤ (y₄ - y₁) * (y₄ - y₂) / (4 * M') := by
      have hmul := mul_le_mul_of_nonneg_left hε_le2 hy21.le
      have heq : (y₂ - y₁) * ((y₄ - y₁) * (y₄ - y₂) / (4 * (y₂ - y₁) * M')) =
          (y₄ - y₁) * (y₄ - y₂) / (4 * M') := by
        have hy21_ne : y₂ - y₁ ≠ 0 := hy21.ne'
        field_simp
      linarith
    have hstep1 : (y₄ - y₁) / 2 * (y₄ - y₂) / ((y₂ - y₁) * ε) ≤
        (y - y₁) * (y₄ - y₂) / ((y₂ - y₁) * ε) :=
      div_le_div_of_nonneg_right hnum (mul_pos hy21 hε_pos).le
    have hstep2 : 2 * M' ≤ (y₄ - y₁) / 2 * (y₄ - y₂) / ((y₂ - y₁) * ε) := by
      rw [le_div_iff₀ (mul_pos hy21 hε_pos)]
      have hmul := mul_le_mul_of_nonneg_left hden_le (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2 * ((y₄ - y₁) * (y₄ - y₂) / (4 * M')) = (y₄ - y₁) / 2 * (y₄ - y₂) / M' := by
        have hM'_ne : M' ≠ 0 := hM'.ne'
        field_simp; ring
      rw [heq, le_div_iff₀ hM'] at hmul
      linarith
    have hM_le : M ≤ M' := le_max_left M 1
    linarith
  let u₃ : ℝ := crossRatio x₁ x₂ x₃ x₄
  have hu₃_gt : 1 < u₃ := by
    dsimp [u₃]
    rw [crossRatio_eq_one_add hc₀_pos.ne' (sub_pos.mpr h34).ne']
    have : 0 < (x₄ - x₁) * (x₃ - x₂) / ((x₂ - x₁) * (x₄ - x₃)) :=
      div_pos (mul_pos (sub_pos.mpr (h12.trans (h23.trans h34))) (sub_pos.mpr h23))
        (mul_pos hc₀_pos (sub_pos.mpr h34))
    linarith
  have hSu₃ : S₀ u₃ = x₃ := by
    have hx21 : x₂ - x₁ ≠ 0 := hc₀_pos.ne'
    have hx43 : x₄ - x₃ ≠ 0 := (sub_pos.mpr h34).ne'
    have hden₃_ne : c₀ * ((x₃ - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x₃))) + d₀ ≠ 0 :=
      (hden₀_pos u₃ (zero_le_one.trans hu₃_gt.le)).ne'
    change (a₀ * ((x₃ - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x₃))) + b₀) /
      (c₀ * ((x₃ - x₁) * (x₄ - x₂) / ((x₂ - x₁) * (x₄ - x₃))) + d₀) = x₃
    rw [div_eq_iff hden₃_ne]
    dsimp only [a₀, b₀, c₀, d₀]
    field_simp
    ring
  have hΦu₃ : Φ u₃ = crossRatio y₁ y₂ y₃ y₄ := by
    dsimp [Φ]; rw [hSu₃, hT_eq, crossRatio_def]
  rw [← hΦu₃]
  exact normalized_crossRatio_ge hu₃_gt hΦ_C3 hΦ_pos hΦ_S hΦ_zero hΦ_one hunbdd

/-- **Cross-ratio expansion for nonpositive Schwarzian maps**: if $\varphi$ has nonpositive
Schwarzian and no critical points on $[x_1, x_4]$ ($x_1 < x_2 < x_3 < x_4$), then
$\mathrm{crossRatio}(x_1, x_2, x_3, x_4) \le \mathrm{absCrossRatio}(\varphi(x_1), \varphi(x_2),
\varphi(x_3), \varphi(x_4))$. -/
theorem crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn {φ : ℝ → ℝ} {x₁ x₂ x₃ x₄ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc x₁ x₄))
    (hcrit : ∀ x ∈ Set.Icc x₁ x₄, deriv φ x ≠ 0) :
    crossRatio x₁ x₂ x₃ x₄ ≤ absCrossRatio (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by
  have hx₁ : x₁ ∈ Set.Icc x₁ x₄ := ⟨le_rfl, (h12.trans (h23.trans h34)).le⟩
  have hcont_d : ContinuousOn (deriv φ) (Set.Icc x₁ x₄) := fun x hx ↦
    (((hφ.1 x hx).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hcrit x₁ hx₁) with hneg | hpos
  · have hpos_neg : ∀ x ∈ Set.Icc x₁ x₄, 0 < deriv (-φ) x := fun x hx ↦ by
      have hd_neg : deriv φ x < 0 := by
        by_contra! hge
        obtain ⟨z, hz, hzd⟩ := isPreconnected_Icc.intermediate_value₂ hx₁ hx hcont_d
          continuousOn_const hneg.le hge
        exact hcrit z hz hzd
      have hd : deriv (-φ) x = -deriv φ x := deriv.neg
      linarith
    have hcr := crossRatio_le_crossRatio_of_pos_deriv h12 h23 h34 (hasNonposSchwarzianOn_neg hφ)
      hpos_neg
    have hstrict_neg : StrictMonoOn (-φ) (Set.Icc x₁ x₄) :=
      strictMonoOn_of_deriv_pos (convex_Icc x₁ x₄)
        (fun x hx ↦ ((hφ.1 x hx).neg.continuousAt.continuousWithinAt))
        fun x hx ↦ hpos_neg x (interior_subset hx)
    have hx₂ : x₂ ∈ Set.Icc x₁ x₄ := ⟨h12.le, (h23.trans h34).le⟩
    have hx₃ : x₃ ∈ Set.Icc x₁ x₄ := ⟨(h12.trans h23).le, h34.le⟩
    have hx₄ : x₄ ∈ Set.Icc x₁ x₄ := ⟨(h12.trans (h23.trans h34)).le, le_rfl⟩
    have hy12 : (-φ) x₁ < (-φ) x₂ := hstrict_neg hx₁ hx₂ h12
    have hy23 : (-φ) x₂ < (-φ) x₃ := hstrict_neg hx₂ hx₃ h23
    have hy34 : (-φ) x₃ < (-φ) x₄ := hstrict_neg hx₃ hx₄ h34
    rw [← absCrossRatio_eq_crossRatio_of_mono hy12.le hy23.le hy34.le] at hcr
    have habs_eq : absCrossRatio ((-φ) x₁) ((-φ) x₂) ((-φ) x₃) ((-φ) x₄) =
        absCrossRatio (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by
      simp only [absCrossRatio_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    rwa [habs_eq] at hcr
  · have hpos_all : ∀ x ∈ Set.Icc x₁ x₄, 0 < deriv φ x := fun x hx ↦ by
      by_contra! hle
      obtain ⟨z, hz, hzd⟩ := isPreconnected_Icc.intermediate_value₂ hx hx₁ hcont_d
        continuousOn_const hle hpos.le
      exact hcrit z hz hzd
    have hcr := crossRatio_le_crossRatio_of_pos_deriv h12 h23 h34 hφ hpos_all
    have hstrict : StrictMonoOn φ (Set.Icc x₁ x₄) :=
      strictMonoOn_of_deriv_pos (convex_Icc x₁ x₄)
        (fun x hx ↦ (hφ.1 x hx).continuousAt.continuousWithinAt)
        fun x hx ↦ hpos_all x (interior_subset hx)
    have hx₂ : x₂ ∈ Set.Icc x₁ x₄ := ⟨h12.le, (h23.trans h34).le⟩
    have hx₃ : x₃ ∈ Set.Icc x₁ x₄ := ⟨(h12.trans h23).le, h34.le⟩
    have hx₄ : x₄ ∈ Set.Icc x₁ x₄ := ⟨(h12.trans (h23.trans h34)).le, le_rfl⟩
    rwa [← absCrossRatio_eq_crossRatio_of_mono (hstrict hx₁ hx₂ h12).le
      (hstrict hx₂ hx₃ h23).le (hstrict hx₃ hx₄ h34).le] at hcr

end CrossRatioExpansion

section KoebePrinciple

private lemma koebe_deriv_ratio_of_pos {φ : ℝ → ℝ} {a u v b δ x y : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hδ : 0 < δ)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc a b))
    (hpos : ∀ z ∈ Set.Icc a b, 0 < deriv φ z)
    (hL' : δ * (φ v - φ u) ≤ φ u - φ a) (hR' : δ * (φ v - φ u) ≤ φ b - φ v)
    (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) (hxy : x < y) :
    deriv φ x ≤ ((1 + δ) / δ) ^ 2 * deriv φ y ∧
      deriv φ y ≤ ((1 + δ) / δ) ^ 2 * deriv φ x := by
  have hx_mem : x ∈ Set.Icc a b := ⟨hau.le.trans hx.1, hx.2.trans hvb.le⟩
  have hy_mem : y ∈ Set.Icc a b := ⟨hau.le.trans hy.1, hy.2.trans hvb.le⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, (hau.trans (huv.trans hvb)).le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨(hau.trans (huv.trans hvb)).le, le_rfl⟩
  have hu_mem : u ∈ Set.Icc a b := ⟨hau.le, (huv.trans hvb).le⟩
  have hv_mem : v ∈ Set.Icc a b := ⟨(hau.trans huv).le, hvb.le⟩
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    fun z hz ↦ (hφ.1 z hz).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn φ (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun z hz ↦ hpos z (interior_subset hz)
  have hax : a < x := hau.trans_le hx.1
  have hyb : y < b := hy.2.trans_lt hvb
  have hφxy : φ x < φ y := hstrict hx_mem hy_mem hxy
  have hφax : φ a < φ x := hstrict ha_mem hx_mem hax
  have hφay : φ a < φ y := hstrict ha_mem hy_mem (hax.trans hxy)
  have hφxb : φ x < φ b := hstrict hx_mem hb_mem (hxy.trans hyb)
  have hφyb : φ y < φ b := hstrict hy_mem hb_mem hyb
  have hcrit : ∀ z ∈ Set.Icc a b, deriv φ z ≠ 0 := fun z hz ↦ (hpos z hz).ne'
  have hIoo_right : Set.Ioo x y ∈ 𝓝[>] x := Ioo_mem_nhdsGT hxy
  have hIoo_left : Set.Ioo x y ∈ 𝓝[<] y := Ioo_mem_nhdsLT hxy
  have hdx : HasDerivAt φ (deriv φ x) x :=
    ((hφ.1 x hx_mem).differentiableAt (by norm_num)).hasDerivAt
  have hdy : HasDerivAt φ (deriv φ y) y :=
    ((hφ.1 y hy_mem).differentiableAt (by norm_num)).hasDerivAt
  have hslope_x : Tendsto (fun w ↦ (φ w - φ x) / (w - x)) (𝓝[>] x) (𝓝 (deriv φ x)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdx).mono_left
      (nhdsWithin_mono x fun _ hw ↦ (Set.mem_Ioi.mp hw).ne')).congr fun w ↦ by
        rw [slope_def_field]
  have hslope_y : Tendsto (fun w ↦ (φ w - φ y) / (w - y)) (𝓝[<] y) (𝓝 (deriv φ y)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdy).mono_left
      (nhdsWithin_mono y fun _ hw ↦ (Set.mem_Iio.mp hw).ne)).congr fun w ↦ by
        rw [slope_def_field]
  have hcr_right : ∀ w ∈ Set.Ioo x y,
      crossRatio x w y b ≤ crossRatio (φ x) (φ w) (φ y) (φ b) := fun w hw ↦ by
    have hw_mem : w ∈ Set.Icc a b := ⟨hau.le.trans (hx.1.trans hw.1.le),
      (hw.2.le.trans hy.2).trans hvb.le⟩
    have hφxw : φ x < φ w := hstrict hx_mem hw_mem hw.1
    have hφwy : φ w < φ y := hstrict hw_mem hy_mem hw.2
    have hsub : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc hx_mem.1 le_rfl
    have hcr := crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn hw.1 hw.2 hyb
      (hφ.mono hsub) (fun z hz ↦ hcrit z (hsub hz))
    rwa [absCrossRatio_eq_crossRatio_of_mono hφxw.le hφwy.le hφyb.le] at hcr
  have hcr_left : ∀ w ∈ Set.Ioo x y,
      crossRatio a x w y ≤ crossRatio (φ a) (φ x) (φ w) (φ y) := fun w hw ↦ by
    have hw_mem : w ∈ Set.Icc a b := ⟨hau.le.trans (hx.1.trans hw.1.le),
      (hw.2.le.trans hy.2).trans hvb.le⟩
    have hφxw : φ x < φ w := hstrict hx_mem hw_mem hw.1
    have hφwy : φ w < φ y := hstrict hw_mem hy_mem hw.2
    have hsub : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hy_mem.2
    have hcr := crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn hax hw.1 hw.2
      (hφ.mono hsub) (fun z hz ↦ hcrit z (hsub hz))
    rwa [absCrossRatio_eq_crossRatio_of_mono hφax.le hφxw.le hφwy.le] at hcr
  have hx_ub : deriv φ x ≤
      ((φ y - φ x) / (y - x)) * ((φ b - φ x) / (φ b - φ y)) * ((b - y) / (b - x)) := by
    let R : ℝ → ℝ := fun w ↦
      ((φ y - φ x) / (y - x)) * ((φ b - φ w) / (φ b - φ y)) * ((b - y) / (b - w))
    have hR_tend : Tendsto R (𝓝[>] x)
        (𝓝 (((φ y - φ x) / (y - x)) * ((φ b - φ x) / (φ b - φ y)) * ((b - y) / (b - x)))) := by
      have hcont_φ : ContinuousAt φ x := (hφ.1 x hx_mem).continuousAt
      exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub
        (hcont_φ.mono_left nhdsWithin_le_nhds)).div_const (φ b - φ y))).mul
        (tendsto_const_nhds.div (tendsto_const_nhds.sub
          (continuousAt_id.mono_left nhdsWithin_le_nhds)) (sub_pos.mpr (hxy.trans hyb)).ne'))
    refine le_of_tendsto_of_tendsto hslope_x hR_tend (mem_of_superset hIoo_right fun w hw ↦ ?_)
    have hw_mem : w ∈ Set.Icc a b := ⟨hau.le.trans (hx.1.trans hw.1.le),
      (hw.2.le.trans hy.2).trans hvb.le⟩
    have hφxw : φ x < φ w := hstrict hx_mem hw_mem hw.1
    have hφwb : φ w < φ b := hstrict hw_mem hb_mem (hw.2.trans hyb)
    have hcr := hcr_right w hw
    rw [crossRatio_def, crossRatio_def] at hcr
    have hden_pos : 0 < (w - x) * (b - y) := mul_pos (sub_pos.mpr hw.1) (sub_pos.mpr hyb)
    have hφden_pos : 0 < (φ w - φ x) * (φ b - φ y) :=
      mul_pos (sub_pos.mpr hφxw) (sub_pos.mpr hφyb)
    rw [div_le_div_iff₀ hden_pos hφden_pos] at hcr
    dsimp [R]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (sub_pos.mpr hw.1)
        (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hφyb)) (sub_pos.mpr (hw.2.trans hyb)))]
    linarith
  have hy_lb :
      ((φ y - φ x) / (y - x)) * ((φ b - φ y) / (φ b - φ x)) * ((b - x) / (b - y)) ≤ deriv φ y := by
    let L : ℝ → ℝ := fun w ↦
      ((φ y - φ x) / (y - x)) * ((φ b - φ w) / (φ b - φ x)) * ((b - x) / (b - w))
    have hL_tend : Tendsto L (𝓝[<] y)
        (𝓝 (((φ y - φ x) / (y - x)) * ((φ b - φ y) / (φ b - φ x)) * ((b - x) / (b - y)))) := by
      have hcont_φ : ContinuousAt φ y := (hφ.1 y hy_mem).continuousAt
      exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub
        (hcont_φ.mono_left nhdsWithin_le_nhds)).div_const (φ b - φ x))).mul
        (tendsto_const_nhds.div (tendsto_const_nhds.sub
          (continuousAt_id.mono_left nhdsWithin_le_nhds)) (sub_pos.mpr hyb).ne'))
    refine le_of_tendsto_of_tendsto hL_tend hslope_y (mem_of_superset hIoo_left fun w hw ↦ ?_)
    have hw_mem : w ∈ Set.Icc a b := ⟨hau.le.trans (hx.1.trans hw.1.le),
      (hw.2.le.trans hy.2).trans hvb.le⟩
    have hφxw : φ x < φ w := hstrict hx_mem hw_mem hw.1
    have hφwy : φ w < φ y := hstrict hw_mem hy_mem hw.2
    have hφwb : φ w < φ b := hφwy.trans hφyb
    have hcr := hcr_right w hw
    have hcr_pos : 0 < crossRatio x w y b := by
      rw [crossRatio_def]
      exact div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hw.2.trans hyb)))
        (mul_pos (sub_pos.mpr hw.1) (sub_pos.mpr hyb))
    have hinv := inv_anti₀ hcr_pos hcr
    have hcomp : 1 - (crossRatio x w y b)⁻¹ ≤ 1 - (crossRatio (φ x) (φ w) (φ y) (φ b))⁻¹ := by
      linarith
    rw [one_sub_inv_crossRatio (sub_pos.mpr (hw.1.trans hw.2)).ne'
        (sub_pos.mpr (hw.2.trans hyb)).ne',
      one_sub_inv_crossRatio (sub_pos.mpr hφxy).ne' (sub_pos.mpr hφwb).ne'] at hcomp
    have hden1 : 0 < (y - x) * (b - w) :=
      mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hw.2.trans hyb))
    have hden2 : 0 < (φ y - φ x) * (φ b - φ w) :=
      mul_pos (sub_pos.mpr hφxy) (sub_pos.mpr hφwb)
    rw [div_le_div_iff₀ hden1 hden2] at hcomp
    dsimp [L]
    have hslope_eq : (φ w - φ y) / (w - y) = (φ y - φ w) / (y - w) := by
      rw [← neg_sub y w, ← neg_sub (φ y) (φ w), neg_div_neg_eq]
    rw [hslope_eq, div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀
        (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hφxb)) (sub_pos.mpr (hw.2.trans hyb)))
        (sub_pos.mpr hw.2)]
    linarith
  have hy_ub : deriv φ y ≤
      ((φ y - φ x) / (y - x)) * ((φ y - φ a) / (φ x - φ a)) * ((x - a) / (y - a)) := by
    let R : ℝ → ℝ := fun w ↦
      ((φ y - φ x) / (y - x)) * ((φ w - φ a) / (φ x - φ a)) * ((x - a) / (w - a))
    have hR_tend : Tendsto R (𝓝[<] y)
        (𝓝 (((φ y - φ x) / (y - x)) * ((φ y - φ a) / (φ x - φ a)) * ((x - a) / (y - a)))) := by
      have hcont_φ : ContinuousAt φ y := (hφ.1 y hy_mem).continuousAt
      exact ((tendsto_const_nhds.mul (((hcont_φ.mono_left nhdsWithin_le_nhds).sub
        tendsto_const_nhds).div_const (φ x - φ a))).mul
        (tendsto_const_nhds.div ((continuousAt_id.mono_left nhdsWithin_le_nhds).sub
          tendsto_const_nhds) (sub_pos.mpr (hax.trans hxy)).ne'))
    refine le_of_tendsto_of_tendsto hslope_y hR_tend (mem_of_superset hIoo_left fun w hw ↦ ?_)
    have hw_mem : w ∈ Set.Icc a b := ⟨hau.le.trans (hx.1.trans hw.1.le),
      (hw.2.le.trans hy.2).trans hvb.le⟩
    have hφaw : φ a < φ w := hstrict ha_mem hw_mem (hax.trans hw.1)
    have hφwy : φ w < φ y := hstrict hw_mem hy_mem hw.2
    have hcr := hcr_left w hw
    rw [crossRatio_def, crossRatio_def] at hcr
    have hden_pos : 0 < (x - a) * (y - w) := mul_pos (sub_pos.mpr hax) (sub_pos.mpr hw.2)
    have hφden_pos : 0 < (φ x - φ a) * (φ y - φ w) :=
      mul_pos (sub_pos.mpr hφax) (sub_pos.mpr hφwy)
    rw [div_le_div_iff₀ hden_pos hφden_pos] at hcr
    dsimp [R]
    have hslope_eq : (φ w - φ y) / (w - y) = (φ y - φ w) / (y - w) := by
      rw [← neg_sub y w, ← neg_sub (φ y) (φ w), neg_div_neg_eq]
    rw [hslope_eq, div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (sub_pos.mpr hw.2)
        (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hφax)) (sub_pos.mpr (hax.trans hw.1)))]
    linarith
  have hx_lb :
      ((φ y - φ x) / (y - x)) * ((φ x - φ a) / (φ y - φ a)) * ((y - a) / (x - a)) ≤ deriv φ x := by
    let L : ℝ → ℝ := fun w ↦
      ((φ y - φ x) / (y - x)) * ((φ w - φ a) / (φ y - φ a)) * ((y - a) / (w - a))
    have hL_tend : Tendsto L (𝓝[>] x)
        (𝓝 (((φ y - φ x) / (y - x)) * ((φ x - φ a) / (φ y - φ a)) * ((y - a) / (x - a)))) := by
      have hcont_φ : ContinuousAt φ x := (hφ.1 x hx_mem).continuousAt
      exact ((tendsto_const_nhds.mul (((hcont_φ.mono_left nhdsWithin_le_nhds).sub
        tendsto_const_nhds).div_const (φ y - φ a))).mul
        (tendsto_const_nhds.div ((continuousAt_id.mono_left nhdsWithin_le_nhds).sub
          tendsto_const_nhds) (sub_pos.mpr hax).ne'))
    refine le_of_tendsto_of_tendsto hL_tend hslope_x (mem_of_superset hIoo_right fun w hw ↦ ?_)
    have hw_mem : w ∈ Set.Icc a b := ⟨hau.le.trans (hx.1.trans hw.1.le),
      (hw.2.le.trans hy.2).trans hvb.le⟩
    have hφaw : φ a < φ w := hstrict ha_mem hw_mem (hax.trans hw.1)
    have hφxw : φ x < φ w := hstrict hx_mem hw_mem hw.1
    have hφwy : φ w < φ y := hstrict hw_mem hy_mem hw.2
    have hcr := hcr_left w hw
    have hcr_pos : 0 < crossRatio a x w y := by
      rw [crossRatio_def]
      exact div_pos (mul_pos (sub_pos.mpr (hax.trans hw.1)) (sub_pos.mpr hxy))
        (mul_pos (sub_pos.mpr hax) (sub_pos.mpr hw.2))
    have hinv := inv_anti₀ hcr_pos hcr
    have hcomp : 1 - (crossRatio a x w y)⁻¹ ≤ 1 - (crossRatio (φ a) (φ x) (φ w) (φ y))⁻¹ := by
      linarith
    rw [one_sub_inv_crossRatio (sub_pos.mpr (hax.trans hw.1)).ne' (sub_pos.mpr hxy).ne',
      one_sub_inv_crossRatio (sub_pos.mpr hφaw).ne' (sub_pos.mpr (hφxw.trans hφwy)).ne'] at hcomp
    have hden1 : 0 < (w - a) * (y - x) :=
      mul_pos (sub_pos.mpr (hax.trans hw.1)) (sub_pos.mpr hxy)
    have hden2 : 0 < (φ w - φ a) * (φ y - φ x) :=
      mul_pos (sub_pos.mpr hφaw) (sub_pos.mpr hφxy)
    rw [div_le_div_iff₀ hden1 hden2] at hcomp
    dsimp [L]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀
        (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hφay)) (sub_pos.mpr (hax.trans hw.1)))
        (sub_pos.mpr hw.1)]
    linarith
  have hφuv : φ u < φ v := hstrict hu_mem hv_mem huv
  have hφux : φ u ≤ φ x := hstrict.monotoneOn hu_mem hx_mem hx.1
  have hφyv : φ y ≤ φ v := hstrict.monotoneOn hy_mem hv_mem hy.2
  have hB1 : (φ b - φ x) / (φ b - φ y) ≤ (1 + δ) / δ := by
    rw [div_le_div_iff₀ (sub_pos.mpr hφyb) hδ]
    have h1 : φ y - φ x ≤ φ v - φ u := by linarith
    have h2 : φ b - φ v ≤ φ b - φ y := by linarith
    have h3 : δ * (φ y - φ x) ≤ δ * (φ v - φ u) := mul_le_mul_of_nonneg_left h1 hδ.le
    nlinarith
  have hB2 : (φ y - φ a) / (φ x - φ a) ≤ (1 + δ) / δ := by
    rw [div_le_div_iff₀ (sub_pos.mpr hφax) hδ]
    have h1 : φ y - φ x ≤ φ v - φ u := by linarith
    have h2 : φ u - φ a ≤ φ x - φ a := by linarith
    have h3 : δ * (φ y - φ x) ≤ δ * (φ v - φ u) := mul_le_mul_of_nonneg_left h1 hδ.le
    nlinarith
  have hC1 : (b - y) / (b - x) ≤ 1 := (div_le_one (sub_pos.mpr (hxy.trans hyb))).mpr (by linarith)
  have hC1_inv : 1 ≤ (b - x) / (b - y) := (one_le_div (sub_pos.mpr hyb)).mpr (by linarith)
  have hC2 : (x - a) / (y - a) ≤ 1 := (div_le_one (sub_pos.mpr (hax.trans hxy))).mpr (by linarith)
  have hC2_inv : 1 ≤ (y - a) / (x - a) := (one_le_div (sub_pos.mpr hax)).mpr (by linarith)
  set A := (φ y - φ x) / (y - x)
  have hA_pos : 0 < A := div_pos (sub_pos.mpr hφxy) (sub_pos.mpr hxy)
  set K := (1 + δ) / δ
  have hK_pos : 0 < K := by positivity
  refine ⟨?_, ?_⟩
  · have hstep1 : deriv φ x ≤ A * K := by
      have h1 : A * ((φ b - φ x) / (φ b - φ y)) ≤ A * K := mul_le_mul_of_nonneg_left hB1 hA_pos.le
      have h2 : A * ((φ b - φ x) / (φ b - φ y)) * ((b - y) / (b - x)) ≤
          A * ((φ b - φ x) / (φ b - φ y)) * 1 :=
        mul_le_mul_of_nonneg_left hC1 (mul_nonneg hA_pos.le (div_pos (sub_pos.mpr hφxb)
          (sub_pos.mpr hφyb)).le)
      linarith
    have hstep2 : A * K⁻¹ ≤ deriv φ y := by
      have hinvB : K⁻¹ ≤ (φ b - φ y) / (φ b - φ x) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hK_pos (sub_pos.mpr hφxb)]
        have hmul := mul_le_mul_of_nonneg_right hB1 (sub_pos.mpr hφyb).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hφyb).ne'] at hmul
        linarith
      have h1 : A * K⁻¹ ≤ A * ((φ b - φ y) / (φ b - φ x)) :=
        mul_le_mul_of_nonneg_left hinvB hA_pos.le
      have h2 : A * ((φ b - φ y) / (φ b - φ x)) * 1 ≤
          A * ((φ b - φ y) / (φ b - φ x)) * ((b - x) / (b - y)) :=
        mul_le_mul_of_nonneg_left hC1_inv (mul_nonneg hA_pos.le (div_pos (sub_pos.mpr hφyb)
          (sub_pos.mpr hφxb)).le)
      linarith
    calc deriv φ x ≤ A * K := hstep1
      _ = K ^ 2 * (A * K⁻¹) := by field_simp
      _ ≤ K ^ 2 * deriv φ y := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg K)
  · have hstep1 : deriv φ y ≤ A * K := by
      have h1 : A * ((φ y - φ a) / (φ x - φ a)) ≤ A * K := mul_le_mul_of_nonneg_left hB2 hA_pos.le
      have h2 : A * ((φ y - φ a) / (φ x - φ a)) * ((x - a) / (y - a)) ≤
          A * ((φ y - φ a) / (φ x - φ a)) * 1 :=
        mul_le_mul_of_nonneg_left hC2 (mul_nonneg hA_pos.le (div_pos (sub_pos.mpr hφay)
          (sub_pos.mpr hφax)).le)
      linarith
    have hstep2 : A * K⁻¹ ≤ deriv φ x := by
      have hinvB : K⁻¹ ≤ (φ x - φ a) / (φ y - φ a) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hK_pos (sub_pos.mpr hφay)]
        have hmul := mul_le_mul_of_nonneg_right hB2 (sub_pos.mpr hφax).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hφax).ne'] at hmul
        linarith
      have h1 : A * K⁻¹ ≤ A * ((φ x - φ a) / (φ y - φ a)) :=
        mul_le_mul_of_nonneg_left hinvB hA_pos.le
      have h2 : A * ((φ x - φ a) / (φ y - φ a)) * 1 ≤
          A * ((φ x - φ a) / (φ y - φ a)) * ((y - a) / (x - a)) :=
        mul_le_mul_of_nonneg_left hC2_inv (mul_nonneg hA_pos.le (div_pos (sub_pos.mpr hφax)
          (sub_pos.mpr hφay)).le)
      linarith
    calc deriv φ y ≤ A * K := hstep1
      _ = K ^ 2 * (A * K⁻¹) := by field_simp
      _ ≤ K ^ 2 * deriv φ x := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg K)

/-- **Macroscopic Koebe Bounded Distortion**: if $\varphi$ has nonpositive Schwarzian and no
critical points on $[a, b]$ ($a < u < v < b$) and $\varphi([u, v])$ has $\delta$-space inside
$\varphi([a, b])$, then $|\varphi'(x)| \le \bigl(\frac{1 + \delta}{\delta}\bigr)^2 |\varphi'(y)|$
for all $x, y \in [u, v]$. -/
theorem HasNonposSchwarzianOn.koebeDistortion {φ : ℝ → ℝ} {a u v b δ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hδ : 0 < δ)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc a b))
    (hcrit : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hL : δ * |φ v - φ u| ≤ |φ u - φ a|) (hR : δ * |φ v - φ u| ≤ |φ b - φ v|) :
    ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v,
      |deriv φ x| ≤ ((1 + δ) / δ) ^ 2 * |deriv φ y| := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, (hau.trans (huv.trans hvb)).le⟩
  have hu_mem : u ∈ Set.Icc a b := ⟨hau.le, (huv.trans hvb).le⟩
  have hv_mem : v ∈ Set.Icc a b := ⟨(hau.trans huv).le, hvb.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨(hau.trans (huv.trans hvb)).le, le_rfl⟩
  have hcont_d : ContinuousOn (deriv φ) (Set.Icc a b) := fun z hz ↦
    (((hφ.1 z hz).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt.continuousWithinAt
  have hK_ge : 1 ≤ ((1 + δ) / δ) ^ 2 := by
    have : 1 ≤ (1 + δ) / δ := (one_le_div hδ).mpr (by linarith)
    nlinarith
  rcases lt_or_gt_of_ne (hcrit a ha_mem) with hneg | hpos
  · have hpos_neg : ∀ z ∈ Set.Icc a b, 0 < deriv (-φ) z := fun z hz ↦ by
      have hd_neg : deriv φ z < 0 := by
        by_contra! hge
        obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂ ha_mem hz hcont_d
          continuousOn_const hneg.le hge
        exact hcrit w hw hwd
      have hd : deriv (-φ) z = -deriv φ z := deriv.neg
      linarith
    have hstrict_neg : StrictMonoOn (-φ) (Set.Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun z hz ↦ (hφ.1 z hz).neg.continuousAt.continuousWithinAt)
        fun z hz ↦ hpos_neg z (interior_subset hz)
    have hL' : δ * ((-φ) v - (-φ) u) ≤ (-φ) u - (-φ) a := by
      rw [← abs_of_pos (sub_pos.mpr (hstrict_neg hu_mem hv_mem huv)),
        ← abs_of_pos (sub_pos.mpr (hstrict_neg ha_mem hu_mem hau))]
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hL
    have hR' : δ * ((-φ) v - (-φ) u) ≤ (-φ) b - (-φ) v := by
      rw [← abs_of_pos (sub_pos.mpr (hstrict_neg hu_mem hv_mem huv)),
        ← abs_of_pos (sub_pos.mpr (hstrict_neg hv_mem hb_mem hvb))]
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hR
    intro x hx y hy
    have hx_mem : x ∈ Set.Icc a b := ⟨hau.le.trans hx.1, hx.2.trans hvb.le⟩
    have hy_mem : y ∈ Set.Icc a b := ⟨hau.le.trans hy.1, hy.2.trans hvb.le⟩
    have hdx : |deriv φ x| = deriv (-φ) x := by
      have hd : deriv (-φ) x = -deriv φ x := deriv.neg
      have hneg_x : deriv φ x < 0 := by linarith [hpos_neg x hx_mem]
      rw [hd, abs_of_neg hneg_x]
    have hdy : |deriv φ y| = deriv (-φ) y := by
      have hd : deriv (-φ) y = -deriv φ y := deriv.neg
      have hneg_y : deriv φ y < 0 := by linarith [hpos_neg y hy_mem]
      rw [hd, abs_of_neg hneg_y]
    rw [hdx, hdy]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (koebe_deriv_ratio_of_pos hau huv hvb hδ (hasNonposSchwarzianOn_neg hφ) hpos_neg
        hL' hR' hx hy hxy).1
    · exact le_mul_of_one_le_left (hpos_neg x hx_mem).le hK_ge
    · exact (koebe_deriv_ratio_of_pos hau huv hvb hδ (hasNonposSchwarzianOn_neg hφ) hpos_neg
        hL' hR' hy hx hyx).2
  · have hpos_all : ∀ z ∈ Set.Icc a b, 0 < deriv φ z := fun z hz ↦ by
      by_contra! hle
      obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂ hz ha_mem hcont_d
          continuousOn_const hle hpos.le
      exact hcrit w hw hwd
    have hstrict : StrictMonoOn φ (Set.Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun z hz ↦ (hφ.1 z hz).continuousAt.continuousWithinAt)
        fun z hz ↦ hpos_all z (interior_subset hz)
    have hL' : δ * (φ v - φ u) ≤ φ u - φ a := by
      rw [← abs_of_pos (sub_pos.mpr (hstrict hu_mem hv_mem huv)),
        ← abs_of_pos (sub_pos.mpr (hstrict ha_mem hu_mem hau))]
      exact hL
    have hR' : δ * (φ v - φ u) ≤ φ b - φ v := by
      rw [← abs_of_pos (sub_pos.mpr (hstrict hu_mem hv_mem huv)),
        ← abs_of_pos (sub_pos.mpr (hstrict hv_mem hb_mem hvb))]
      exact hR
    intro x hx y hy
    have hx_mem : x ∈ Set.Icc a b := ⟨hau.le.trans hx.1, hx.2.trans hvb.le⟩
    have hy_mem : y ∈ Set.Icc a b := ⟨hau.le.trans hy.1, hy.2.trans hvb.le⟩
    rw [abs_of_pos (hpos_all x hx_mem), abs_of_pos (hpos_all y hy_mem)]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (koebe_deriv_ratio_of_pos hau huv hvb hδ hφ hpos_all hL' hR' hx hy hxy).1
    · exact le_mul_of_one_le_left (hpos_all x hx_mem).le hK_ge
    · exact (koebe_deriv_ratio_of_pos hau huv hvb hδ hφ hpos_all hL' hR' hy hx hyx).2

private lemma koebe_measure_pair {φ : ℝ → ℝ} {a u v b δ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hδ : 0 < δ)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc a b))
    (hcrit : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hL : δ * |φ v - φ u| ≤ |φ u - φ a|) (hR : δ * |φ v - φ u| ≤ |φ b - φ v|)
    {E : Set ℝ} (hE : E ⊆ Set.Icc u v) :
    volume E * volume (φ '' Set.Icc u v) ≤
        ENNReal.ofReal (((1 + δ) / δ) ^ 2) * volume (Set.Icc u v) * volume (φ '' E) ∧
      volume (φ '' E) * volume (Set.Icc u v) ≤
        ENNReal.ofReal (((1 + δ) / δ) ^ 2) * volume (φ '' Set.Icc u v) * volume E := by
  have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau.le hvb.le
  have hcont_d : ContinuousOn (fun x ↦ |deriv φ x|) (Set.Icc u v) :=
    continuous_abs.comp_continuousOn fun x hx ↦
      (((hφ.1 x (hsub_uv hx)).derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huv.le) hcont_d
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr huv.le) hcont_d
  set m := |deriv φ y₀|
  set M := |deriv φ x₀|
  have hm_pos : 0 < m := abs_pos.mpr (hcrit y₀ (hsub_uv hy₀_mem))
  have hM_pos : 0 < M := abs_pos.mpr (hcrit x₀ (hsub_uv hx₀_mem))
  have hkoebe := hφ.koebeDistortion hau huv hvb hδ hcrit hL hR x₀ hx₀_mem y₀ hy₀_mem
  have hcont_φ : ContinuousOn φ (Set.Icc u v) :=
    fun x hx ↦ (hφ.1 x (hsub_uv hx)).continuousAt.continuousWithinAt
  have hdiff_φ : DifferentiableOn ℝ φ (Set.Icc u v) :=
    fun x hx ↦ (hφ.1 x (hsub_uv hx)).differentiableAt (by norm_num) |>.differentiableWithinAt
  have hdist_bounds : ∀ z₁ ∈ Set.Icc u v, ∀ z₂ ∈ Set.Icc u v,
      m * dist z₁ z₂ ≤ dist (φ z₁) (φ z₂) ∧ dist (φ z₁) (φ z₂) ≤ M * dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    rcases lt_trichotomy z₁ z₂ with h12 | rfl | h21
    · have hsub12 : Set.Icc z₁ z₂ ⊆ Set.Icc u v := Set.Icc_subset_Icc hz₁.1 hz₂.2
      obtain ⟨ξ, hξ_mem, hξd⟩ := exists_deriv_eq_slope φ h12 (hcont_φ.mono hsub12)
        (hdiff_φ.mono (Set.Ioo_subset_Icc_self.trans hsub12))
      have hξ_uv : ξ ∈ Set.Icc u v := hsub12 (Set.Ioo_subset_Icc_self hξ_mem)
      have heq : φ z₂ - φ z₁ = deriv φ ξ * (z₂ - z₁) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr h12.ne')]
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ z₁), abs_sub_comm z₁, heq, abs_mul]
      have hz_pos : 0 ≤ |z₂ - z₁| := abs_nonneg _
      exact ⟨mul_le_mul_of_nonneg_right (hy₀_min hξ_uv) hz_pos,
        mul_le_mul_of_nonneg_right (hx₀_max hξ_uv) hz_pos⟩
    · simp
    · have hsub21 : Set.Icc z₂ z₁ ⊆ Set.Icc u v := Set.Icc_subset_Icc hz₂.1 hz₁.2
      obtain ⟨ξ, hξ_mem, hξd⟩ := exists_deriv_eq_slope φ h21 (hcont_φ.mono hsub21)
        (hdiff_φ.mono (Set.Ioo_subset_Icc_self.trans hsub21))
      have hξ_uv : ξ ∈ Set.Icc u v := hsub21 (Set.Ioo_subset_Icc_self hξ_mem)
      have heq : φ z₁ - φ z₂ = deriv φ ξ * (z₁ - z₂) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr h21.ne')]
      rw [Real.dist_eq, Real.dist_eq, heq, abs_mul]
      have hz_pos : 0 ≤ |z₁ - z₂| := abs_nonneg _
      exact ⟨mul_le_mul_of_nonneg_right (hy₀_min hξ_uv) hz_pos,
        mul_le_mul_of_nonneg_right (hx₀_max hξ_uv) hz_pos⟩
  have hφ_inj : Set.InjOn φ (Set.Icc u v) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hle := (hdist_bounds z₁ hz₁ z₂ hz₂).1
    rw [heq, dist_self] at hle
    have h0 : dist z₁ z₂ ≤ 0 := nonpos_of_mul_nonpos_right hle hm_pos
    exact dist_le_zero.mp h0
  let Mnn : ℝ≥0 := ⟨M, hM_pos.le⟩
  let mInv : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm_pos.le⟩
  have hlip_φ : LipschitzOnWith Mnn φ (Set.Icc u v) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ (hdist_bounds z₁ hz₁ z₂ hz₂).2
  have himg_uv : volume (φ '' Set.Icc u v) ≤ (Mnn : ℝ≥0∞) * volume (Set.Icc u v) := by
    have h := hlip_φ.hausdorffMeasure_image_le zero_le_one
    rwa [hausdorffMeasure_real, ENNReal.rpow_one] at h
  have himg_E_up : volume (φ '' E) ≤ (Mnn : ℝ≥0∞) * volume E := by
    have h := (hlip_φ.mono hE).hausdorffMeasure_image_le zero_le_one
    rwa [hausdorffMeasure_real, ENNReal.rpow_one] at h
  let ψ := Function.invFunOn φ (Set.Icc u v)
  have hlip_ψ : LipschitzOnWith mInv ψ (φ '' Set.Icc u v) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have h1 : ψ (φ z₁) = z₁ :=
      hφ_inj (Function.invFunOn_mem ⟨z₁, hz₁, rfl⟩) hz₁ (Function.invFunOn_eq ⟨z₁, hz₁, rfl⟩)
    have h2 : ψ (φ z₂) = z₂ :=
      hφ_inj (Function.invFunOn_mem ⟨z₂, hz₂, rfl⟩) hz₂ (Function.invFunOn_eq ⟨z₂, hz₂, rfl⟩)
    rw [h1, h2]
    have hle := (hdist_bounds z₁ hz₁ z₂ hz₂).1
    change dist z₁ z₂ ≤ m⁻¹ * dist (φ z₁) (φ z₂)
    rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]
    exact hle
  have hE_sub_img : E ⊆ ψ '' (φ '' E) := fun z hz ↦
    ⟨φ z, Set.mem_image_of_mem φ hz,
      hφ_inj (Function.invFunOn_mem ⟨z, hE hz, rfl⟩) (hE hz) (Function.invFunOn_eq ⟨z, hE hz, rfl⟩)⟩
  have himg_E : volume E ≤ (mInv : ℝ≥0∞) * volume (φ '' E) := by
    have h1 : volume E ≤ volume (ψ '' (φ '' E)) := measure_mono hE_sub_img
    have h2 := (hlip_ψ.mono (Set.image_mono hE)).hausdorffMeasure_image_le zero_le_one
    rw [hausdorffMeasure_real, ENNReal.rpow_one] at h2
    exact h1.trans h2
  have huv_sub_img : Set.Icc u v ⊆ ψ '' (φ '' Set.Icc u v) := fun z hz ↦
    ⟨φ z, Set.mem_image_of_mem φ hz,
      hφ_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)⟩
  have himg_uv_lo : volume (Set.Icc u v) ≤ (mInv : ℝ≥0∞) * volume (φ '' Set.Icc u v) := by
    have h1 : volume (Set.Icc u v) ≤ volume (ψ '' (φ '' Set.Icc u v)) := measure_mono huv_sub_img
    have h2 := hlip_ψ.hausdorffMeasure_image_le zero_le_one
    rw [hausdorffMeasure_real, ENNReal.rpow_one] at h2
    exact h1.trans h2
  have hcoe : (mInv : ℝ≥0∞) * (Mnn : ℝ≥0∞) ≤ ENNReal.ofReal (((1 + δ) / δ) ^ 2) := by
    rw [← ENNReal.coe_mul, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
    exact ENNReal.coe_le_coe.mpr (by
      change m⁻¹ * M ≤ ((1 + δ) / δ) ^ 2
      rw [inv_mul_eq_div, div_le_iff₀ hm_pos]
      exact hkoebe)
  refine ⟨?_, ?_⟩
  · calc volume E * volume (φ '' Set.Icc u v)
        ≤ ((mInv : ℝ≥0∞) * volume (φ '' E)) * ((Mnn : ℝ≥0∞) * volume (Set.Icc u v)) :=
          mul_le_mul' himg_E himg_uv
      _ = ((mInv : ℝ≥0∞) * (Mnn : ℝ≥0∞)) * volume (Set.Icc u v) * volume (φ '' E) := by ring
      _ ≤ ENNReal.ofReal (((1 + δ) / δ) ^ 2) * volume (Set.Icc u v) * volume (φ '' E) := by
        gcongr
  · calc volume (φ '' E) * volume (Set.Icc u v)
        ≤ ((Mnn : ℝ≥0∞) * volume E) * ((mInv : ℝ≥0∞) * volume (φ '' Set.Icc u v)) :=
          mul_le_mul' himg_E_up himg_uv_lo
      _ = ((mInv : ℝ≥0∞) * (Mnn : ℝ≥0∞)) * volume (φ '' Set.Icc u v) * volume E := by ring
      _ ≤ ENNReal.ofReal (((1 + δ) / δ) ^ 2) * volume (φ '' Set.Icc u v) * volume E := by
        gcongr

/-- **Koebe Lebesgue measure distortion (preimage bound)**: under the hypotheses of
`Dynamics.HasNonposSchwarzianOn.koebeDistortion`, for every subset $E \subseteq [u, v]$,
$\mathrm{volume}(E) \cdot \mathrm{volume}(\varphi([u, v])) \le \bigl(\frac{1 + \delta}{\delta}
\bigr)^2 \cdot \mathrm{volume}([u, v]) \cdot \mathrm{volume}(\varphi(E))$. -/
theorem HasNonposSchwarzianOn.measure_preimage_le_of_koebe {φ : ℝ → ℝ} {a u v b δ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hδ : 0 < δ)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc a b))
    (hcrit : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hL : δ * |φ v - φ u| ≤ |φ u - φ a|) (hR : δ * |φ v - φ u| ≤ |φ b - φ v|)
    {E : Set ℝ} (hE : E ⊆ Set.Icc u v) :
    volume E * volume (φ '' Set.Icc u v) ≤
      ENNReal.ofReal (((1 + δ) / δ) ^ 2) * volume (Set.Icc u v) * volume (φ '' E) :=
  (koebe_measure_pair hau huv hvb hδ hφ hcrit hL hR hE).1

/-- **Koebe Lebesgue measure distortion (image bound)**: under the hypotheses of
`Dynamics.HasNonposSchwarzianOn.koebeDistortion`, for every subset $E \subseteq [u, v]$,
$\mathrm{volume}(\varphi(E)) \cdot \mathrm{volume}([u, v]) \le \bigl(\frac{1 + \delta}{\delta}
\bigr)^2 \cdot \mathrm{volume}(\varphi([u, v])) \cdot \mathrm{volume}(E)$. -/
theorem HasNonposSchwarzianOn.measure_image_le_of_koebe {φ : ℝ → ℝ} {a u v b δ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hδ : 0 < δ)
    (hφ : HasNonposSchwarzianOn φ (Set.Icc a b))
    (hcrit : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hL : δ * |φ v - φ u| ≤ |φ u - φ a|) (hR : δ * |φ v - φ u| ≤ |φ b - φ v|)
    {E : Set ℝ} (hE : E ⊆ Set.Icc u v) :
    volume (φ '' E) * volume (Set.Icc u v) ≤
      ENNReal.ofReal (((1 + δ) / δ) ^ 2) * volume (φ '' Set.Icc u v) * volume E :=
  (koebe_measure_pair hau huv hvb hδ hφ hcrit hL hR hE).2

end KoebePrinciple

section SingerOneSided

/-- **One-sided Singer fixed-point multiplier bound (left-attracting)**: if $f$ has negative
Schwarzian and no critical points on $[a, b]$, $p < q$ in $[a, b]$ are fixed points of $f$, and
$x < f(x)$ for all $x \in (p, q)$, then $0 < f'(q) < 1$. -/
theorem HasNegSchwarzianOn.deriv_lt_one_of_fixedPt_gt {f : ℝ → ℝ} {a b p q : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b))
    (hcrit : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0)
    (hp_mem : p ∈ Set.Icc a b) (hq_mem : q ∈ Set.Icc a b) (hpq : p < q)
    (hp_fix : f p = p) (hq_fix : f q = q)
    (hgt : ∀ x ∈ Set.Ioo p q, x < f x) :
    0 < deriv f q ∧ deriv f q < 1 := by
  have hsub_pq : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hp_mem.1 hq_mem.2
  have hcont : ContinuousOn f (Set.Icc p q) := fun x hx ↦
    ((hf.contDiffAt (hsub_pq hx)).differentiableAt (by norm_num)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Icc p q) := fun x hx ↦
    ((hf.contDiffAt (hsub_pq hx)).differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨c₀, hc₀, hc₀d⟩ := exists_deriv_eq_slope f hpq hcont
    (hdiff.mono Set.Ioo_subset_Icc_self)
  rw [hq_fix, hp_fix, div_self (sub_ne_zero.mpr hpq.ne')] at hc₀d
  have hcont_d : ContinuousOn (deriv f) (Set.Icc p q) := fun x hx ↦
    (((hf.contDiffAt (hsub_pq hx)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt.continuousWithinAt
  have hpos_q : 0 < deriv f q := by
    by_contra! hle
    obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂
      (Set.right_mem_Icc.mpr hpq.le) (Set.Ioo_subset_Icc_self hc₀) hcont_d continuousOn_const
      hle (hc₀d ▸ zero_le_one)
    exact hcrit w (hsub_pq hw) hwd
  refine ⟨hpos_q, ?_⟩
  by_contra! hge
  let x₀ : ℝ := (p + q) / 2
  have hpx₀ : p < x₀ := by dsimp only [x₀]; linarith
  have hx₀q : x₀ < q := by dsimp only [x₀]; linarith
  have hfx₀ : x₀ < f x₀ := hgt x₀ ⟨hpx₀, hx₀q⟩
  have hsub1 : Set.Icc p x₀ ⊆ Set.Icc p q := Set.Icc_subset_Icc le_rfl hx₀q.le
  obtain ⟨c₁, hc₁, hc₁d⟩ := exists_deriv_eq_slope f hpx₀ (hcont.mono hsub1)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub1))
  have hc₁_gt : 1 < deriv f c₁ := by
    rw [hc₁d, hp_fix, one_lt_div (sub_pos.mpr hpx₀)]
    linarith
  have hsub2 : Set.Icc x₀ q ⊆ Set.Icc p q := Set.Icc_subset_Icc hpx₀.le le_rfl
  obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope f hx₀q (hcont.mono hsub2)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub2))
  have hc₂_lt : deriv f c₂ < 1 := by
    rw [hc₂d, hq_fix, div_lt_one (sub_pos.mpr hx₀q)]
    linarith
  have hc₁_mem : c₁ ∈ Set.Icc p q := hsub1 (Set.Ioo_subset_Icc_self hc₁)
  have hc₂_mem : c₂ ∈ Set.Icc p q := hsub2 (Set.Ioo_subset_Icc_self hc₂)
  have hpos_c₁ : 0 < deriv f c₁ := lt_trans zero_lt_one hc₁_gt
  have hpos_c₂ : 0 < deriv f c₂ := by
    by_contra! hle
    obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂ hc₂_mem hc₁_mem hcont_d
      continuousOn_const hle hpos_c₁.le
    exact hcrit w (hsub_pq hw) hwd
  have hc1q : c₁ < q := hc₁.2.trans hx₀q
  have hsub1q : Set.Icc c₁ q ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (hsub_pq hc₁_mem).1 hq_mem.2
  have hmin := (hf.mono hsub1q).min_abs_deriv_lt hc1q (fun x hx ↦ hcrit x (hsub1q hx))
    c₂ ⟨hc₁.2.trans hc₂.1, hc₂.2⟩
  rw [abs_of_pos hpos_c₁, abs_of_pos hpos_q, abs_of_pos hpos_c₂] at hmin
  linarith [lt_min (hc₂_lt.trans hc₁_gt) (lt_of_lt_of_le hc₂_lt hge)]

/-- **One-sided Singer fixed-point multiplier bound (right-attracting)**: if $f$ has negative
Schwarzian and no critical points on $[a, b]$, $p < q$ in $[a, b]$ are fixed points of $f$, and
$f(x) < x$ for all $x \in (p, q)$, then $0 < f'(p) < 1$. -/
theorem HasNegSchwarzianOn.deriv_lt_one_of_fixedPt_lt {f : ℝ → ℝ} {a b p q : ℝ}
    (hf : HasNegSchwarzianOn f (Set.Icc a b))
    (hcrit : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0)
    (hp_mem : p ∈ Set.Icc a b) (hq_mem : q ∈ Set.Icc a b) (hpq : p < q)
    (hp_fix : f p = p) (hq_fix : f q = q)
    (hlt : ∀ x ∈ Set.Ioo p q, f x < x) :
    0 < deriv f p ∧ deriv f p < 1 := by
  have hsub_pq : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hp_mem.1 hq_mem.2
  have hcont : ContinuousOn f (Set.Icc p q) := fun x hx ↦
    ((hf.contDiffAt (hsub_pq hx)).differentiableAt (by norm_num)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Icc p q) := fun x hx ↦
    ((hf.contDiffAt (hsub_pq hx)).differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨c₀, hc₀, hc₀d⟩ := exists_deriv_eq_slope f hpq hcont
    (hdiff.mono Set.Ioo_subset_Icc_self)
  rw [hq_fix, hp_fix, div_self (sub_ne_zero.mpr hpq.ne')] at hc₀d
  have hcont_d : ContinuousOn (deriv f) (Set.Icc p q) := fun x hx ↦
    (((hf.contDiffAt (hsub_pq hx)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt.continuousWithinAt
  have hpos_p : 0 < deriv f p := by
    by_contra! hle
    obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂
      (Set.left_mem_Icc.mpr hpq.le) (Set.Ioo_subset_Icc_self hc₀) hcont_d continuousOn_const
      hle (hc₀d ▸ zero_le_one)
    exact hcrit w (hsub_pq hw) hwd
  refine ⟨hpos_p, ?_⟩
  by_contra! hge
  let x₀ : ℝ := (p + q) / 2
  have hpx₀ : p < x₀ := by dsimp only [x₀]; linarith
  have hx₀q : x₀ < q := by dsimp only [x₀]; linarith
  have hfx₀ : f x₀ < x₀ := hlt x₀ ⟨hpx₀, hx₀q⟩
  have hsub1 : Set.Icc p x₀ ⊆ Set.Icc p q := Set.Icc_subset_Icc le_rfl hx₀q.le
  obtain ⟨c₁, hc₁, hc₁d⟩ := exists_deriv_eq_slope f hpx₀ (hcont.mono hsub1)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub1))
  have hc₁_lt : deriv f c₁ < 1 := by
    rw [hc₁d, hp_fix, div_lt_one (sub_pos.mpr hpx₀)]
    linarith
  have hsub2 : Set.Icc x₀ q ⊆ Set.Icc p q := Set.Icc_subset_Icc hpx₀.le le_rfl
  obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope f hx₀q (hcont.mono hsub2)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub2))
  have hc₂_gt : 1 < deriv f c₂ := by
    rw [hc₂d, hq_fix, one_lt_div (sub_pos.mpr hx₀q)]
    linarith
  have hc₁_mem : c₁ ∈ Set.Icc p q := hsub1 (Set.Ioo_subset_Icc_self hc₁)
  have hc₂_mem : c₂ ∈ Set.Icc p q := hsub2 (Set.Ioo_subset_Icc_self hc₂)
  have hpos_c₂ : 0 < deriv f c₂ := lt_trans zero_lt_one hc₂_gt
  have hpos_c₁ : 0 < deriv f c₁ := by
    by_contra! hle
    obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂ hc₁_mem hc₂_mem hcont_d
      continuousOn_const hle hpos_c₂.le
    exact hcrit w (hsub_pq hw) hwd
  have hpc2 : p < c₂ := hpx₀.trans hc₂.1
  have hsubp2 : Set.Icc p c₂ ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc hp_mem.1 (hsub_pq hc₂_mem).2
  have hmin := (hf.mono hsubp2).min_abs_deriv_lt hpc2 (fun x hx ↦ hcrit x (hsubp2 hx))
    c₁ ⟨hc₁.1, hc₁.2.trans hc₂.1⟩
  rw [abs_of_pos hpos_p, abs_of_pos hpos_c₂, abs_of_pos hpos_c₁] at hmin
  linarith [lt_min (lt_of_lt_of_le hc₁_lt hge) (hc₁_lt.trans hc₂_gt)]

end SingerOneSided

section Witnesses

/-- **Möbius Koebe witness**: for the fractional linear map $\varphi(x) = -1 / x$ on
$[1/2, 4]$ with subinterval $[1, 2]$ ($\delta = 1/2$), $S(\varphi) = 0$, the cross-ratio is
preserved ($C(\varphi(1/2), \varphi(1), \varphi(2), \varphi(4)) = C(1/2, 1, 2, 4)$), and Koebe's
distortion bound holds on $[1, 2]$. -/
theorem koebeDistortion_moebius_witness :
    let φ : ℝ → ℝ := fun x ↦ -1 / x
    HasNonposSchwarzianOn φ (Set.Icc (1 / 2) 4) ∧
      (∀ x ∈ Set.Icc (1 / 2) 4, deriv φ x ≠ 0) ∧
      crossRatio (φ (1 / 2)) (φ 1) (φ 2) (φ 4) = crossRatio (1 / 2) 1 2 4 ∧
      ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (1 : ℝ) 2,
        |deriv φ x| ≤ ((1 + (1 / 2 : ℝ)) / (1 / 2)) ^ 2 * |deriv φ y| := by
  intro φ
  have hφ_eq : φ = fun x : ℝ ↦ (0 * x + (-1)) / (1 * x + 0) := by
    ext x; simp [φ]
  have hφ : HasNonposSchwarzianOn φ (Set.Icc (1 / 2) 4) := by
    rw [hφ_eq]
    refine ⟨fun x hx ↦ contDiffAt_three_moebius (by linarith [hx.1]), fun x hx _ ↦ ?_⟩
    rw [schwarzian_moebius (by linarith [hx.1])]
  have hcrit : ∀ x ∈ Set.Icc (1 / 2) 4, deriv φ x ≠ 0 := fun x hx ↦ by
    rw [hφ_eq]
    exact deriv_moebius_ne_zero (by norm_num) (by linarith [hx.1])
  have hcr : crossRatio (φ (1 / 2)) (φ 1) (φ 2) (φ 4) = crossRatio (1 / 2) 1 2 4 := by
    rw [crossRatio_def, crossRatio_def]
    norm_num [φ]
  have hkoebe := hφ.koebeDistortion (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) hcrit
    (by norm_num [φ]) (by norm_num [φ])
  exact ⟨hφ, hcrit, hcr, hkoebe⟩

/-- **Sharpness of nonpositive Schwarzian for cross-ratio expansion**: for the positive-Schwarzian
cubic $g(x) = x + x^3$ (`Dynamics.cubicPosSchwarzianWitness`), $g' > 0$ everywhere on $\mathbb{R}$,
yet $g$ strictly contracts the cross-ratio of $(-1, 0, 1, 2)$ ($5/2 < 4$), demonstrating that
`Dynamics.crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn` fails without $S(\varphi) \le 0$. -/
theorem exists_crossRatio_gt_absCrossRatio_of_posSchwarzian :
    (∀ x ∈ Set.Icc (-1 : ℝ) 2, 0 < deriv cubicPosSchwarzianWitness x) ∧
      absCrossRatio (cubicPosSchwarzianWitness (-1)) (cubicPosSchwarzianWitness 0)
        (cubicPosSchwarzianWitness 1) (cubicPosSchwarzianWitness 2) <
        crossRatio (-1) 0 1 2 := by
  refine ⟨fun x _ ↦ deriv_cubicPosSchwarzianWitness_pos x, ?_⟩
  rw [absCrossRatio_def, crossRatio_def]
  simp only [cubicPosSchwarzianWitness_apply]
  norm_num

end Witnesses

end Dynamics
