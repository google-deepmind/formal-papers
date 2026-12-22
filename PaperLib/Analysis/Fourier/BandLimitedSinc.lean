module

public import PaperLib.Analysis.Fourier.BandLimited

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compact-Interval Wirtinger Inequalities and the Reproducing Band-Limited Sinc Kernel

This module establishes two foundational tools for one-dimensional band-limited harmonic analysis
and sampling theory on $\mathbb{R}$:

1. **Endpoint and midpoint Wirtinger inequalities on compact intervals**:
   sharp $L^2$ Poincaré–Wirtinger inequalities on $[a, b]$ ($a \le b$) for $h \in C^1(\mathbb{R})$
   with constant $4(b - a)^2 / \pi^2$ under left or right endpoint vanishing (`h a = 0` or
   `h b = 0`), and constant $(b - a)^2 / \pi^2$ around the midpoint $(a + b) / 2$.
2. **Reproducing band-limited sinc kernel**:
   `MeasureTheory.bandlimitedSinc`, its real $\sigma$-band-limitedness (`IsRealBandLimited σ`) and
   translation invariance, $L^2(\mathbb{R})$ energy $\sigma / \pi$ and norm $\sqrt{\sigma / \pi}$,
   spectral inner-product representation against $L^2(\mathbb{R})$ signals, and exact reproducing
   identity $\int_{\mathbb{R}} f(t)\,K_\sigma(t - s)\,\mathrm{d}t = f(s)$ for continuous real
   $\sigma$-band-limited functions ($\sigma > 0$).

All declarations are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.integral_sq_le_of_eq_zero_left`,
  `MeasureTheory.integral_sq_le_of_eq_zero_right`,
  `MeasureTheory.integral_sq_sub_midpoint_le`
* `MeasureTheory.bandlimitedSinc`, `MeasureTheory.bandlimitedSinc_def`,
  `MeasureTheory.bandlimitedSinc_apply`, `MeasureTheory.bandlimitedSinc_eq_sin_div`,
  `MeasureTheory.continuous_bandlimitedSinc`
* `MeasureTheory.isRealBandLimited_bandlimitedSinc`,
  `MeasureTheory.isRealBandLimited_bandlimitedSinc_sub`,
  `MeasureTheory.memLp_two_bandlimitedSinc`,
  `MeasureTheory.memLp_two_bandlimitedSinc_sub`
* `MeasureTheory.integral_bandlimitedSinc_sq`,
  `MeasureTheory.norm_toLp_bandlimitedSinc`,
  `MeasureTheory.norm_toLp_bandlimitedSinc_sub`
* `MeasureTheory.inner_sincTranslate_eq_integral`,
  `MeasureTheory.integral_mul_bandlimitedSinc_sub`

## References

* Dorian Florescu, Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and
  Hardware Validation*, arXiv:2208.10234 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Endpoint and Midpoint Wirtinger Inequalities on Compact Intervals -/

section Wirtinger

private lemma hasDerivAt_wirtinger_aux {α : ℝ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {x : ℝ} (hs : Real.sin (α * x) ≠ 0) :
    HasDerivAt (fun t ↦ α * (Real.cos (α * t) / Real.sin (α * t)) * (g t) ^ 2)
      (2 * α * (Real.cos (α * x) / Real.sin (α * x)) * g x * deriv g x -
        α ^ 2 * (1 + (Real.cos (α * x) / Real.sin (α * x)) ^ 2) * (g x) ^ 2) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (α * t)) (-Real.sin (α * x) * α) x :=
    (Real.hasDerivAt_cos (α * x)).comp x hlin
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (α * t)) (Real.cos (α * x) * α) x :=
    (Real.hasDerivAt_sin (α * x)).comp x hlin
  have hcot : HasDerivAt (fun t : ℝ ↦ Real.cos (α * t) / Real.sin (α * t))
      (-α * (1 + (Real.cos (α * x) / Real.sin (α * x)) ^ 2)) x := by
    convert hcos.div hsin hs using 1
    have hsc := Real.sin_sq_add_cos_sq (α * x)
    field_simp [hs]
    nlinarith [hsc]
  have hg2 : HasDerivAt (fun t : ℝ ↦ (g t) ^ 2) (2 * g x * deriv g x) x := by
    convert ((hg x).hasDerivAt.pow 2) using 1
    simp [pow_one, mul_assoc]
  convert (hcot.const_mul α).mul hg2 using 1
  ring

/-- **Left-endpoint Wirtinger inequality**: if `h : ℝ → ℝ` is `C¹` on `ℝ`, `a ≤ b`, and `h a = 0`,
then `∫ x in a..b, (h x) ^ 2 ≤ 4 * (b - a) ^ 2 / π ^ 2 * ∫ x in a..b, (deriv h x) ^ 2`. -/
theorem integral_sq_le_of_eq_zero_left {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (ha : h a = 0) :
    ∫ x in a..b, (h x) ^ 2 ≤
      4 * (b - a) ^ 2 / Real.pi ^ 2 * ∫ x in a..b, (deriv h x) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hlt
  let g : ℝ → ℝ := fun x ↦ h (a + x)
  have hg_c1 : ContDiff ℝ 1 g := hh.comp (contDiff_const.add contDiff_id)
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable one_ne_zero
  have hg_cont : Continuous g := hg_c1.continuous
  have hg'_cont : Continuous (deriv g) := hg_c1.continuous_deriv le_rfl
  have hg0 : g 0 = 0 := by simp [g, ha]
  have hderiv_g : ∀ x : ℝ, deriv g x = deriv h (a + x) := fun x ↦ by
    have hd : HasDerivAt g (deriv h (a + x) * 1) x :=
      ((hh.differentiable one_ne_zero (a + x)).hasDerivAt).comp x
        ((hasDerivAt_id x).const_add a)
    simpa using hd.deriv
  let α : ℝ := Real.pi / (2 * L)
  have hα : 0 < α := by positivity
  let Φ : ℝ → ℝ := fun x ↦ α * (Real.cos (α * x) / Real.sin (α * x)) * (g x) ^ 2
  have hαL : α * L = Real.pi / 2 := by
    dsimp only [α]
    field_simp [hL.ne']
  have hΦL : Φ L = 0 := by simp [Φ, hαL, Real.cos_pi_div_two]
  have hstep : ∀ ε ∈ Set.Ioo 0 L,
      α ^ 2 * (∫ x in ε..L, (g x) ^ 2) ≤ (∫ x in (0 : ℝ)..L, (deriv g x) ^ 2) + Φ ε := by
    rintro ε ⟨hε0, hεL⟩
    have hsin_pos : ∀ x ∈ Set.Icc ε L, 0 < Real.sin (α * x) := fun x hx ↦ by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hα (hε0.trans_le hx.1)) ?_
      calc α * x ≤ α * L := mul_le_mul_of_nonneg_left hx.2 hα.le
        _ = Real.pi / 2 := hαL
        _ < Real.pi := half_lt_self Real.pi_pos
    let Φ' : ℝ → ℝ := fun x ↦
      2 * α * (Real.cos (α * x) / Real.sin (α * x)) * g x * deriv g x -
        α ^ 2 * (1 + (Real.cos (α * x) / Real.sin (α * x)) ^ 2) * (g x) ^ 2
    have hΦ_deriv : ∀ x ∈ Set.uIcc ε L, HasDerivAt Φ (Φ' x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le hεL.le] at hx
      exact hasDerivAt_wirtinger_aux hg_diff (hsin_pos x hx).ne'
    have hcot_cont :
        ContinuousOn (fun x ↦ Real.cos (α * x) / Real.sin (α * x)) (Set.uIcc ε L) := by
      rw [Set.uIcc_of_le hεL.le]
      exact (Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) fun x hx ↦ (hsin_pos x hx).ne'
    have hΦ'_cont : ContinuousOn Φ' (Set.uIcc ε L) := by
      refine ContinuousOn.sub ?_ ?_
      · exact (((continuousOn_const.mul hcot_cont).mul hg_cont.continuousOn).mul
          hg'_cont.continuousOn)
      · exact (continuousOn_const.mul (continuousOn_const.add (hcot_cont.pow 2))).mul
          (hg_cont.pow 2).continuousOn
    have hftc : ∫ x in ε..L, Φ' x = -Φ ε := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
        (hΦ'_cont.intervalIntegrable), hΦL, zero_sub]
    have hpt : ∀ x ∈ Set.Icc ε L, Φ' x ≤ (deriv g x) ^ 2 - α ^ 2 * (g x) ^ 2 := fun x _ ↦ by
      have hsq : 0 ≤ (deriv g x - α * (Real.cos (α * x) / Real.sin (α * x)) * g x) ^ 2 :=
        sq_nonneg _
      have hid : Φ' x + (deriv g x - α * (Real.cos (α * x) / Real.sin (α * x)) * g x) ^ 2 =
          (deriv g x) ^ 2 - α ^ 2 * (g x) ^ 2 := by
        dsimp only [Φ']
        ring
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hεL.le
      (hΦ'_cont.intervalIntegrable)
      (Continuous.intervalIntegrable (by fun_prop) ε L) hpt
    rw [hftc, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ε L)
      (Continuous.intervalIntegrable (by fun_prop) ε L),
      intervalIntegral.integral_const_mul] at hmono
    have hg'2_cont : Continuous fun x ↦ (deriv g x) ^ 2 := hg'_cont.pow 2
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg'2_cont.intervalIntegrable 0 ε)
      (hg'2_cont.intervalIntegrable ε L)).symm
    have h0ε : 0 ≤ ∫ x in (0 : ℝ)..ε, (deriv g x) ^ 2 :=
      intervalIntegral.integral_nonneg hε0.le fun _ _ ↦ sq_nonneg _
    linarith
  have hΦ_tendsto : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    let ψ : ℝ → ℝ := fun ε ↦
      Real.cos (α * ε) * (Real.sinc (α * ε))⁻¹ * (ε⁻¹ * (g (0 + ε) - g 0)) * g ε
    have hψ_eq : Φ =ᶠ[𝓝[>] 0] ψ := by
      filter_upwards [Ioo_mem_nhdsGT hL] with ε ⟨hε0, hεL⟩
      have hsin_ne : Real.sin (α * ε) ≠ 0 := by
        refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hα hε0) ?_).ne'
        calc α * ε < α * L := mul_lt_mul_of_pos_left hεL hα
          _ = Real.pi / 2 := hαL
          _ < Real.pi := half_lt_self Real.pi_pos
      dsimp only [Φ, ψ]
      rw [zero_add, hg0, sub_zero, Real.sinc_of_ne_zero (mul_ne_zero hα.ne' hε0.ne')]
      field_simp [hα.ne', hε0.ne', hsin_ne]
    have ht1 : Tendsto (fun ε : ℝ ↦ Real.cos (α * ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.cos (α * ε)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun ε : ℝ ↦ (Real.sinc (α * ε))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hs_cont : Continuous (fun ε : ℝ ↦ Real.sinc (α * ε)) :=
        Real.continuous_sinc.comp (by fun_prop)
      have hs : Tendsto (fun ε : ℝ ↦ Real.sinc (α * ε)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.sinc_zero] using (hs_cont.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using hs.inv₀ one_ne_zero
    have ht3 : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (g (0 + ε) - g 0)) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
      simpa [smul_eq_mul] using (hg_diff 0).hasDerivAt.tendsto_slope_zero_right
    have ht4 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      simpa [hg0] using (hg_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 (1 * 1 * deriv g 0 * 0)) :=
      ((ht1.mul ht2).mul ht3).mul ht4
    rw [mul_zero] at hψ_lim
    exact hψ_lim.congr' hψ_eq.symm
  have hint_tendsto : Tendsto (fun ε : ℝ ↦ α ^ 2 * ∫ x in ε..L, (g x) ^ 2) (𝓝[>] 0)
      (𝓝 (α ^ 2 * ∫ x in (0 : ℝ)..L, (g x) ^ 2)) := by
    have hprim : Continuous fun ε : ℝ ↦ ∫ x in ε..L, (g x) ^ 2 := by
      have h0 : Continuous fun ε : ℝ ↦ ∫ x in L..ε, (g x) ^ 2 :=
        intervalIntegral.continuous_primitive
          (fun u v ↦ (hg_cont.pow 2).intervalIntegrable u v) L
      have h1 : (fun ε : ℝ ↦ ∫ x in ε..L, (g x) ^ 2) = fun ε ↦ -(∫ x in L..ε, (g x) ^ 2) :=
        funext fun ε ↦ intervalIntegral.integral_symm L ε
      rw [h1]
      exact h0.neg
    exact ((hprim.const_mul (α ^ 2)).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_le : α ^ 2 * (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤
      (∫ x in (0 : ℝ)..L, (deriv g x) ^ 2) + 0 :=
    le_of_tendsto_of_tendsto hint_tendsto (tendsto_const_nhds.add hΦ_tendsto)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT hL) hstep)
  rw [add_zero] at hlim_le
  have hg_int_eq : (∫ x in (0 : ℝ)..L, (g x) ^ 2) = ∫ u in a..b, (h u) ^ 2 := by
    dsimp only [g, L]
    rw [intervalIntegral.integral_comp_add_left (fun u ↦ (h u) ^ 2) a, add_zero, add_sub_cancel]
  have hg'_int_eq : (∫ x in (0 : ℝ)..L, (deriv g x) ^ 2) = ∫ u in a..b, (deriv h u) ^ 2 := by
    simp_rw [hderiv_g]
    dsimp only [L]
    rw [intervalIntegral.integral_comp_add_left (fun u ↦ (deriv h u) ^ 2) a, add_zero,
      add_sub_cancel]
  rw [hg_int_eq, hg'_int_eq] at hlim_le
  have hα2_inv : (α ^ 2)⁻¹ = 4 * (b - a) ^ 2 / Real.pi ^ 2 := by
    dsimp only [α, L]
    field_simp [hL.ne', Real.pi_pos.ne']
    ring
  calc ∫ u in a..b, (h u) ^ 2
      = (α ^ 2)⁻¹ * (α ^ 2 * ∫ u in a..b, (h u) ^ 2) := by
          field_simp [(pow_pos hα 2).ne']
    _ ≤ (α ^ 2)⁻¹ * ∫ u in a..b, (deriv h u) ^ 2 :=
          mul_le_mul_of_nonneg_left hlim_le (by positivity)
    _ = 4 * (b - a) ^ 2 / Real.pi ^ 2 * ∫ u in a..b, (deriv h u) ^ 2 := by rw [hα2_inv]

/-- **Right-endpoint Wirtinger inequality**: if `h : ℝ → ℝ` is `C¹` on `ℝ`, `a ≤ b`, and `h b = 0`,
then `∫ x in a..b, (h x) ^ 2 ≤ 4 * (b - a) ^ 2 / π ^ 2 * ∫ x in a..b, (deriv h x) ^ 2`. -/
theorem integral_sq_le_of_eq_zero_right {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hb : h b = 0) :
    ∫ x in a..b, (h x) ^ 2 ≤
      4 * (b - a) ^ 2 / Real.pi ^ 2 * ∫ x in a..b, (deriv h x) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ h (a + b - x)
  have hg_c1 : ContDiff ℝ 1 g := hh.comp (contDiff_const.sub contDiff_id)
  have hga : g a = 0 := by simp [g, hb]
  have hderiv_sq : ∀ x : ℝ, (deriv g x) ^ 2 = (deriv h (a + b - x)) ^ 2 := fun x ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ a + b - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (a + b)
    have hd : HasDerivAt g (deriv h (a + b - x) * (-1)) x :=
      ((hh.differentiable one_ne_zero (a + b - x)).hasDerivAt).comp x hsub
    rw [hd.deriv]
    ring
  have hleft := integral_sq_le_of_eq_zero_left hab hg_c1 hga
  have h1 : (∫ x in a..b, (g x) ^ 2) = ∫ u in a..b, (h u) ^ 2 := by
    dsimp only [g]
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ (h u) ^ 2) (a + b)]
    simp
  have h2 : (∫ x in a..b, (deriv g x) ^ 2) = ∫ u in a..b, (deriv h u) ^ 2 := by
    simp_rw [hderiv_sq]
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ (deriv h u) ^ 2) (a + b)]
    simp
  rwa [h1, h2] at hleft

/-- **Midpoint Wirtinger inequality**: for any `C¹` function `h : ℝ → ℝ` and `a ≤ b`,
`∫ x in a..b, (h x - h ((a + b) / 2)) ^ 2 ≤ (b - a) ^ 2 / π ^ 2 * ∫ x in a..b, (deriv h x) ^ 2`. -/
theorem integral_sq_sub_midpoint_le {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) :
    ∫ x in a..b, (h x - h ((a + b) / 2)) ^ 2 ≤
      (b - a) ^ 2 / Real.pi ^ 2 * ∫ x in a..b, (deriv h x) ^ 2 := by
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp only [m]; linarith
  have hmb : m ≤ b := by dsimp only [m]; linarith
  let q : ℝ → ℝ := fun x ↦ h x - h m
  have hq_c1 : ContDiff ℝ 1 q := hh.sub contDiff_const
  have hqm : q m = 0 := sub_self (h m)
  have hq_deriv : deriv q = deriv h := funext fun _ ↦ deriv_sub_const (f := h) (h m)
  have hcont_q2 : Continuous fun x ↦ (q x) ^ 2 := (hq_c1.continuous).pow 2
  have hcont_h'2 : Continuous fun x ↦ (deriv h x) ^ 2 :=
    (hh.continuous_deriv le_rfl).pow 2
  have hI1 := integral_sq_le_of_eq_zero_right ham hq_c1 hqm
  have hI2 := integral_sq_le_of_eq_zero_left hmb hq_c1 hqm
  rw [hq_deriv] at hI1 hI2
  have hc1 : 4 * (m - a) ^ 2 / Real.pi ^ 2 = (b - a) ^ 2 / Real.pi ^ 2 := by
    dsimp only [m]; ring
  have hc2 : 4 * (b - m) ^ 2 / Real.pi ^ 2 = (b - a) ^ 2 / Real.pi ^ 2 := by
    dsimp only [m]; ring
  rw [hc1] at hI1
  rw [hc2] at hI2
  have hsplit_q := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_q2.intervalIntegrable (μ := volume) a m)
    (hcont_q2.intervalIntegrable (μ := volume) m b)).symm
  have hsplit_h' := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_h'2.intervalIntegrable (μ := volume) a m)
    (hcont_h'2.intervalIntegrable (μ := volume) m b)).symm
  dsimp only [q, m] at hsplit_q hsplit_h' hI1 hI2 ⊢
  rw [hsplit_q, hsplit_h', mul_add]
  exact add_le_add hI1 hI2

end Wirtinger

/-! ### 2. Reproducing Band-Limited Sinc Kernel -/

section BandlimitedSinc

/-- Normalized real `σ`-band-limited reproducing sinc kernel
`bandlimitedSinc σ t = (σ / π) * Real.sinc (σ * t)`. -/
def bandlimitedSinc (σ t : ℝ) : ℝ := (σ / Real.pi) * Real.sinc (σ * t)

/-- Definitional unfolding of `bandlimitedSinc`. -/
theorem bandlimitedSinc_def (σ t : ℝ) :
    bandlimitedSinc σ t = (σ / Real.pi) * Real.sinc (σ * t) := by
  unfold bandlimitedSinc; rfl

/-- Pointwise evaluation formula for `bandlimitedSinc`. -/
@[simp, grind =]
theorem bandlimitedSinc_apply (σ t : ℝ) :
    bandlimitedSinc σ t = (σ / Real.pi) * Real.sinc (σ * t) := by
  unfold bandlimitedSinc; rfl

/-- Away from `t = 0`, `bandlimitedSinc σ t = Real.sin (σ * t) / (π * t)`. -/
theorem bandlimitedSinc_eq_sin_div {σ t : ℝ} (ht : t ≠ 0) :
    bandlimitedSinc σ t = Real.sin (σ * t) / (Real.pi * t) := by
  rw [bandlimitedSinc_def]
  by_cases hσ : σ = 0
  · subst hσ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hσ ht)]
    field_simp [hσ, ht, Real.pi_pos.ne']

/-- Continuity of `bandlimitedSinc σ` on `ℝ`. -/
theorem continuous_bandlimitedSinc (σ : ℝ) : Continuous (bandlimitedSinc σ) := by
  unfold bandlimitedSinc
  exact continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))

private lemma inv_sqrt_two_pi_mul_sqrt_two_div_pi :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 / Real.pi) = 1 / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    mul_inv]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr hpi).ne', hpi.ne']
  exact (Real.sq_sqrt hpi.le).symm

private def sincTranslateSpectrum (σ s : ℝ) : ℝ → ℂ :=
  (Set.Icc (-σ) σ).indicator fun ξ ↦
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))

private lemma integrable_and_memLp_sincTranslateSpectrum {σ : ℝ} (_hσ : 0 ≤ σ) (s : ℝ) :
    Integrable (sincTranslateSpectrum σ s) volume ∧
      MemLp (sincTranslateSpectrum σ s) 2 volume := by
  have hs_fin : Fact (volume (Set.Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let g : ℝ → ℂ := fun ξ ↦
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))
  have hg_cont : Continuous g := by fun_prop
  have hmem_on : MemLp g 2 (volume.restrict (Set.Icc (-σ) σ)) := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable (Real.sqrt (2 * Real.pi))⁻¹
      (.of_forall fun ξ ↦ ?_)
    have hexp1 : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))‖ = 1 := by
      rw [show -Complex.I * (ξ : ℂ) * (s : ℂ) = ((-(ξ * s) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [g, norm_mul, hexp1, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), le_rfl]
  have hint_on : IntegrableOn g (Set.Icc (-σ) σ) volume := hmem_on.integrable one_le_two
  have hint : Integrable (sincTranslateSpectrum σ s) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hint_on
  have hsq_on : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) (Set.Icc (-σ) σ) volume :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mp hmem_on
  have hmem : MemLp (sincTranslateSpectrum σ s) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
    refine ((integrable_indicator_iff measurableSet_Icc).mpr hsq_on).congr
      (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Set.Icc (-σ) σ <;> simp [sincTranslateSpectrum, g, hξ]
  exact ⟨hint, hmem⟩

private lemma bochnerFourierInv_sincTranslateSpectrum {σ : ℝ} (hσ : 0 ≤ σ) (s t : ℝ) :
    bochnerFourierInv (sincTranslateSpectrum σ s) t =
      ((bandlimitedSinc σ (t - s) : ℝ) : ℂ) := by
  have heq : bochnerFourierInv (sincTranslateSpectrum σ s) t =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        bochnerFourierInv ((Set.Icc (-σ) σ).indicator fun _ ↦ (1 : ℂ)) (t - s) := by
    rw [bochnerFourierInv_def, bochnerFourierInv_def, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, mul_comm (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)), mul_assoc,
      ← integral_const_mul (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ))]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Set.Icc (-σ) σ
    · simp only [sincTranslateSpectrum, Set.indicator_of_mem hξ, smul_eq_mul, mul_one,
        RCLike.inner_apply, conj_trivial]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [sincTranslateSpectrum, hξ]
  rw [heq, bochnerFourierInv_indicator_Icc hσ (t - s), ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 1
  rw [bandlimitedSinc_def, ← mul_assoc, ← mul_assoc, inv_sqrt_two_pi_mul_sqrt_two_div_pi]
  ring

/-- For `0 ≤ σ` and any shift `s : ℝ`, the translate `t ↦ bandlimitedSinc σ (t - s)` is real
`σ`-band-limited (`IsRealBandLimited σ`). -/
theorem isRealBandLimited_bandlimitedSinc_sub {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) :
    IsRealBandLimited σ (fun t : ℝ ↦ bandlimitedSinc σ (t - s)) := by
  rw [isRealBandLimited_iff, isBandLimited_def]
  obtain ⟨hint, hmem⟩ := integrable_and_memLp_sincTranslateSpectrum hσ s
  refine ⟨hmem.toLp (sincTranslateSpectrum σ s), ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with ξ hξ hlt
    rw [hξ]
    refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    have habs : ‖ξ‖ ≤ σ := by rw [Real.norm_eq_abs, abs_le]; exact hm
    linarith
  · filter_upwards [hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem] with t ht
    rw [ht, bochnerFourierInv_sincTranslateSpectrum hσ s t]

/-- For `0 ≤ σ`, `bandlimitedSinc σ` is real `σ`-band-limited (`IsRealBandLimited σ`). -/
theorem isRealBandLimited_bandlimitedSinc {σ : ℝ} (hσ : 0 ≤ σ) :
    IsRealBandLimited σ (bandlimitedSinc σ) := by
  simpa only [sub_zero] using isRealBandLimited_bandlimitedSinc_sub hσ 0

/-- Square-integrability of `bandlimitedSinc σ` on `ℝ` for `0 ≤ σ`. -/
theorem memLp_two_bandlimitedSinc {σ : ℝ} (hσ : 0 ≤ σ) :
    MemLp (bandlimitedSinc σ) 2 volume :=
  (isRealBandLimited_bandlimitedSinc hσ).memLp_two

/-- Square-integrability of any translate `t ↦ bandlimitedSinc σ (t - c)` for `0 ≤ σ`. -/
theorem memLp_two_bandlimitedSinc_sub {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) :
    MemLp (fun t : ℝ ↦ bandlimitedSinc σ (t - c)) 2 volume :=
  (isRealBandLimited_bandlimitedSinc_sub hσ c).memLp_two

/-- Exact `L²` energy `∫ t : ℝ, (bandlimitedSinc σ t) ^ 2 = σ / π` for `0 ≤ σ`. -/
theorem integral_bandlimitedSinc_sq {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ t : ℝ, (bandlimitedSinc σ t) ^ 2 = σ / Real.pi := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp [bandlimitedSinc]
  · simp_rw [bandlimitedSinc_def, mul_pow]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ (Real.sinc u) ^ 2) σ,
      abs_of_pos (inv_pos.mpr hσ_pos), smul_eq_mul, integral_sinc_sq]
    field_simp [hσ_pos.ne', Real.pi_pos.ne']

private lemma lp_real_norm_sq_eq_integral (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℝ) g).symm, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])

/-- Exact `L²` norm `‖toLp (bandlimitedSinc σ)‖ = √(σ / π)` for `0 ≤ σ`. -/
theorem norm_toLp_bandlimitedSinc {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖(memLp_two_bandlimitedSinc hσ).toLp (bandlimitedSinc σ)‖ =
      Real.sqrt (σ / Real.pi) := by
  have hsq : ‖(memLp_two_bandlimitedSinc hσ).toLp (bandlimitedSinc σ)‖ ^ 2 = σ / Real.pi := by
    rw [lp_real_norm_sq_eq_integral, ← integral_bandlimitedSinc_sq hσ]
    exact integral_congr_ae ((memLp_two_bandlimitedSinc hσ).coeFn_toLp.mono fun t ht ↦ by
      dsimp only; rw [ht])
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Exact `L²` norm `‖toLp (fun t ↦ bandlimitedSinc σ (t - c))‖ = √(σ / π)` for `0 ≤ σ` and any
shift `c : ℝ`. -/
theorem norm_toLp_bandlimitedSinc_sub {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) :
    ‖(memLp_two_bandlimitedSinc_sub hσ c).toLp (fun t ↦ bandlimitedSinc σ (t - c))‖ =
      Real.sqrt (σ / Real.pi) := by
  have hsq :
      ‖(memLp_two_bandlimitedSinc_sub hσ c).toLp (fun t ↦ bandlimitedSinc σ (t - c))‖ ^ 2 =
        σ / Real.pi := by
    rw [lp_real_norm_sq_eq_integral]
    have hcongr : (∫ t : ℝ,
        (((memLp_two_bandlimitedSinc_sub hσ c).toLp
          (fun t ↦ bandlimitedSinc σ (t - c))) t) ^ 2) =
        ∫ t : ℝ, (bandlimitedSinc σ (t - c)) ^ 2 :=
      integral_congr_ae ((memLp_two_bandlimitedSinc_sub hσ c).coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht])
    rw [hcongr, integral_sub_right_eq_self (fun t ↦ (bandlimitedSinc σ t) ^ 2) c,
      integral_bandlimitedSinc_sq hσ]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Spectral Plancherel representation of the `L²(ℝ)` inner product against a shifted sinc kernel
`t ↦ bandlimitedSinc σ (t - s)` (`0 ≤ σ`). -/
theorem inner_sincTranslate_eq_integral {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (⟪(memLp_two_bandlimitedSinc_sub hσ s).toLp (fun t ↦ bandlimitedSinc σ (t - s)), g⟫_ℝ : ℂ) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ ξ in Set.Icc (-σ) σ,
          Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ
              ((Complex.ofRealCLM.comp_memLp' (Lp.memLp g)).toLp
                fun t ↦ ((g t : ℝ) : ℂ))) ξ := by
  let gC_mem : MemLp (fun t : ℝ ↦ ((g t : ℝ) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp g)
  let gCLp : Lp ℂ 2 (volume : Measure ℝ) := gC_mem.toLp fun t ↦ ((g t : ℝ) : ℂ)
  let gHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ gCLp
  obtain ⟨hk_int, hk_mem⟩ := integrable_and_memLp_sincTranslateSpectrum hσ s
  let kHatLp : Lp ℂ 2 (volume : Measure ℝ) := hk_mem.toLp (sincTranslateSpectrum σ s)
  let kLp : Lp ℂ 2 (volume : Measure ℝ) := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm kHatLp
  have hk_ae : (kLp : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((bandlimitedSinc σ (t - s) : ℝ) : ℂ) := by
    filter_upwards [hk_int.coeFn_bochnerPlancherelEquiv_symm_toLp hk_mem] with t ht
    rw [ht, bochnerFourierInv_sincTranslateSpectrum hσ s t]
  let φLp : Lp ℝ 2 (volume : Measure ℝ) :=
    (memLp_two_bandlimitedSinc_sub hσ s).toLp (fun t ↦ bandlimitedSinc σ (t - s))
  have hinner_L : (⟪φLp, g⟫_ℝ : ℂ) = ⟪kLp, gCLp⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner φLp g)]
    refine integral_congr_ae (μ := volume) ?_
    filter_upwards [(memLp_two_bandlimitedSinc_sub hσ s).coeFn_toLp, hk_ae,
      gC_mem.coeFn_toLp] with t hφ hk hgC
    rw [Complex.ofRealCLM_apply, hk, hgC, hφ, RCLike.inner_apply, RCLike.inner_apply,
      Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
  have hplanch : ⟪kLp, gCLp⟫_ℂ = ⟪kHatLp, gHat⟫_ℂ := by
    simpa [kLp, gHat] using ((Lp.bochnerPlancherelEquiv ℝ ℂ).inner_map_map kLp gCLp).symm
  change (⟪φLp, g⟫_ℝ : ℂ) = _
  rw [hinner_L, hplanch, L2.inner_def]
  have hcongr : (∫ ξ : ℝ, ⟪kHatLp ξ, gHat ξ⟫_ℂ) =
      ∫ ξ : ℝ, (Set.Icc (-σ) σ).indicator
        (fun ξ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)) * gHat ξ)) ξ := by
    refine integral_congr_ae (hk_mem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ]
    by_cases hm : ξ ∈ Set.Icc (-σ) σ
    · simp only [sincTranslateSpectrum, Set.indicator_of_mem hm, RCLike.inner_apply, map_mul,
        map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
      ring
    · simp [sincTranslateSpectrum, hm]
  rw [hcongr, integral_indicator measurableSet_Icc, integral_const_mul]

/-- **Reproducing kernel property of `bandlimitedSinc`**: for `0 < σ` and any continuous real
`σ`-band-limited function `f : ℝ → ℝ`, `∫ t : ℝ, f t * bandlimitedSinc σ (t - s) = f s`. -/
theorem integral_mul_bandlimitedSinc_sub {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) (s : ℝ) :
    ∫ t : ℝ, f t * bandlimitedSinc σ (t - s) = f s := by
  let fLp : Lp ℝ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let φLp : Lp ℝ 2 (volume : Measure ℝ) :=
    (memLp_two_bandlimitedSinc_sub hσ.le s).toLp (fun t ↦ bandlimitedSinc σ (t - s))
  have hLHS : ∫ t : ℝ, f t * bandlimitedSinc σ (t - s) = ⟪φLp, fLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.memLp_two.coeFn_toLp,
      (memLp_two_bandlimitedSinc_sub hσ.le s).coeFn_toLp] with t hf_ae hφ_ae
    rw [hf_ae, hφ_ae, RCLike.inner_apply, conj_trivial]
  let fC_mem : MemLp (fun t : ℝ ↦ ((fLp t : ℝ) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp fLp)
  let fCLp : Lp ℂ 2 (volume : Measure ℝ) := fC_mem.toLp fun t ↦ ((fLp t : ℝ) : ℂ)
  have hfCLp_eq : fCLp = hf.toIsBandLimited.memLp_two.toLp (fun t ↦ (f t : ℂ)) := by
    refine Lp.ext ?_
    filter_upwards [fC_mem.coeFn_toLp, hf.memLp_two.coeFn_toLp,
      hf.toIsBandLimited.memLp_two.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  let fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ fCLp
  have hf_bl : Lp.IsBandLimited σ fCLp := by
    rw [hfCLp_eq]
    exact hf.toIsBandLimited.lp_isBandLimited
  have hfHat_int : Integrable (fHat : ℝ → ℂ) volume := hf_bl.integrable_bochnerPlancherelEquiv
  have hinv_ae : (fun t : ℝ ↦ (f t : ℂ)) =ᵐ[volume] bochnerFourierInv (fHat : ℝ → ℂ) := by
    have h1 : (fCLp : ℝ → ℂ) =ᵐ[volume] bochnerFourierInv (fHat : ℝ → ℂ) :=
      hf_bl.coeFn_ae_eq_bochnerFourierInv
    have h2 : (fCLp : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (f t : ℂ) := by
      rw [hfCLp_eq]
      exact hf.toIsBandLimited.memLp_two.coeFn_toLp
    exact h2.symm.trans h1
  have hinv_cont : Continuous (bochnerFourierInv (fHat : ℝ → ℂ)) := by
    rw [funext (bochnerFourierInv_eq_smul_fourierInv (fHat : ℝ → ℂ))]
    exact (hfHat_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  have hinv_eq : ∀ x : ℝ, (f x : ℂ) = bochnerFourierInv (fHat : ℝ → ℂ) x :=
    congrFun (((Complex.continuous_ofReal.comp hf_cont).ae_eq_iff_eq volume hinv_cont).mp
      hinv_ae)
  have hId := inner_sincTranslate_eq_integral hσ.le s fLp
  have hRHS : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      (∫ ξ in Set.Icc (-σ) σ, Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)) * fHat ξ) =
      bochnerFourierInv (fHat : ℝ → ℂ) s := by
    rw [bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg Real.two_pi_pos.le, ← Real.sqrt_eq_rpow, Complex.real_smul,
      Complex.ofReal_inv, ← integral_indicator measurableSet_Icc]
    have hf_van := Lp.isBandLimited_iff.mp hf_bl
    refine congrArg _ (integral_congr_ae (hf_van.mono fun ξ hξ ↦ ?_))
    by_cases hm : ξ ∈ Set.Icc (-σ) σ
    · simp only [Set.indicator_of_mem hm, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hm]
      have hlt : σ < ‖ξ‖ := by
        rw [Real.norm_eq_abs]
        exact lt_of_not_ge fun hle ↦ hm (abs_le.mp hle)
      simp [fHat, hξ hlt]
  have hC : (⟪φLp, fLp⟫_ℝ : ℂ) = (f s : ℂ) := by
    rw [hId, hRHS, ← hinv_eq s]
  rw [hLHS]
  exact_mod_cast hC

end BandlimitedSinc

end MeasureTheory
