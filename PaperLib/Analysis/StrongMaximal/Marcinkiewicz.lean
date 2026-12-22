module

public import PaperLib.MeasureTheory.Function.LorentzSpace

import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Quantitative Marcinkiewicz Interpolation from Weak Type `(r, r)` to `L^∞`

This module establishes quantitative Marcinkiewicz interpolation between weak type `(r, r)` and
`L^∞` (`0 < r < p < ∞`) on arbitrary measure spaces `(α, μ)` and `(β, ν)` without any
s-finiteness or σ-finiteness assumptions, tracking the exact `(p - r)⁻¹` constant required for
reverse-Hölder self-improvement of maximal operators:

1. **Distributional interpolation at exponent `r`**
   (`MeasureTheory.lintegral_rpow_le_of_rpow_mul_meas_ofReal_lt_le`,
   `MeasureTheory.eLpNorm_le_of_rpow_mul_meas_ofReal_lt_le`): reducing `t ^ r * ν {u > t} ≤
   A * ∫⁻_{f > c * t} f ^ r ∂μ` to weak type `(1, 1)` for `f ^ r` and `u ^ r` at exponent
   `p / r > 1` yields `∫⁻ u ^ p ∂ν ≤ (p * c ^ (r - p) / (p - r)) * A * ∫⁻ f ^ p ∂μ`.
2. **Indicator truncation and sublinear operator interpolation**
   (`MeasureTheory.rpow_mul_meas_ofReal_lt_le_setLIntegral`,
   `MeasureTheory.lintegral_rpow_le_of_weak_rpow_of_le_const`,
   `MeasureTheory.eLpNorm_le_of_eLorentzNorm_top_le`,
   `MeasureTheory.memLp_of_eLorentzNorm_top_le`): splitting `f : α → F` along a measurable
   representative of `‖f ·‖ₑ` augmented by the `μ`-null exceptional set upgrades indicator
   subadditivity, pointwise `L^∞` bounds, and `L^{r,∞}` bounds into strong `L^p` bounds.
3. **Concrete benchmarks and endpoint sharpness on `(ℝ, volume)`**
   (`MeasureTheory.enorm_volume_marcinkiewicz_benchmark`,
   `MeasureTheory.eLorentzNorm_weakLpPowerProfile_volume_top`,
   `MeasureTheory.memLorentz_weakLpPowerProfile_volume_and_not_memLp`,
   `MeasureTheory.lintegral_rpow_indicator_Ioi_weakLpPowerProfile`): `T f x = ‖f x‖ₑ` satisfies all
   hypotheses on `(ℝ, volume)` for `1 < r < p`, while `weakLpPowerProfile (ENNReal.ofReal r)` lies
   in `L^{r,∞}(ℝ) \ L^r(ℝ)` and its tail on `(1, ∞)` has `L^p` integral `r / (p - r)`.

## Main declarations

* `MeasureTheory.lintegral_rpow_le_of_rpow_mul_meas_ofReal_lt_le`,
  `MeasureTheory.eLpNorm_le_of_rpow_mul_meas_ofReal_lt_le`.
* `MeasureTheory.rpow_mul_meas_ofReal_lt_le_setLIntegral`,
  `MeasureTheory.lintegral_rpow_le_of_weak_rpow_of_le_const`,
  `MeasureTheory.eLpNorm_le_of_eLorentzNorm_top_le`,
  `MeasureTheory.memLp_of_eLorentzNorm_top_le`.
* `MeasureTheory.enorm_volume_marcinkiewicz_benchmark`,
  `MeasureTheory.eLorentzNorm_weakLpPowerProfile_volume_top`,
  `MeasureTheory.memLorentz_weakLpPowerProfile_volume_and_not_memLp`,
  `MeasureTheory.lintegral_rpow_indicator_Ioi_weakLpPowerProfile`.

## References

* Sheldy Ombrosi, Guillermo Rey, *Improved weighted bounds for the strong maximal function*,
  arXiv:2609.17246 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Distributional Marcinkiewicz Interpolation at Exponent `r` -/

section Distributional

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **Distributional Marcinkiewicz interpolation at exponent `r`.** For arbitrary measure spaces
`(α, μ)` and `(β, ν)`, `0 < r < p`, and cutoff `0 < c`, if `f : α → ℝ≥0∞` and `u : β → ℝ≥0∞` are
almost everywhere measurable and satisfy the truncated weak-`(r, r)` estimate
`ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < u y} ≤ A * ∫⁻ x in {c * t < f}, f x ^ r ∂μ`
for every `t > 0`, then
`∫⁻ y, u y ^ p ∂ν ≤ ENNReal.ofReal (p * c ^ (r - p) / (p - r)) * A * ∫⁻ x, f x ^ p ∂μ`. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_ofReal_lt_le
    {f : α → ℝ≥0∞} {u : β → ℝ≥0∞} {r p c : ℝ} {A : ℝ≥0∞}
    (hf : AEMeasurable f μ) (hu : AEMeasurable u ν) (hr : 0 < r) (hrp : r < p) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < u y} ≤
      A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ r ∂μ) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (r - p) / (p - r)) * A * ∫⁻ x, f x ^ p ∂μ := by
  have hp_div : 1 < p / r := (one_lt_div hr).mpr hrp
  have hcr : 0 < c ^ r := Real.rpow_pos_of_pos hc r
  have hbase := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le
    (f := fun x ↦ f x ^ r) (u := fun y ↦ u y ^ r) (p := p / r) (c := c ^ r) (A := A)
    (hf.pow_const r) (hu.pow_const r) hp_div hcr fun s hs ↦ ?_
  · have hu_pow : (fun y ↦ (u y ^ r) ^ (p / r)) = fun y ↦ u y ^ p := by
      ext y; rw [← ENNReal.rpow_mul, mul_div_cancel₀ p hr.ne']
    have hf_pow : (fun x ↦ (f x ^ r) ^ (p / r)) = fun x ↦ f x ^ p := by
      ext x; rw [← ENNReal.rpow_mul, mul_div_cancel₀ p hr.ne']
    have hconst : p / r * (c ^ r) ^ (1 - p / r) / (p / r - 1) = p * c ^ (r - p) / (p - r) := by
      have hsub : p - r ≠ 0 := (sub_pos.mpr hrp).ne'
      have hsub' : p / r - 1 ≠ 0 := (sub_pos.mpr hp_div).ne'
      have hexp : r * (1 - p / r) = r - p := by
        rw [mul_sub, mul_one, mul_div_cancel₀ p hr.ne']
      rw [← Real.rpow_mul hc.le, hexp]
      field_simp
    rwa [hu_pow, hf_pow, hconst] at hbase
  · set t : ℝ := s ^ (1 / r)
    have ht : 0 < t := Real.rpow_pos_of_pos hs (1 / r)
    have htr : ENNReal.ofReal s = ENNReal.ofReal t ^ r := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ← Real.rpow_mul hs.le, one_div_mul_cancel hr.ne',
        Real.rpow_one]
    have hctr : ENNReal.ofReal (c ^ r * s) = ENNReal.ofReal (c * t) ^ r := by
      have hct : 0 < c * t := mul_pos hc ht
      rw [ENNReal.ofReal_rpow_of_pos hct, Real.mul_rpow hc.le ht.le, ← Real.rpow_mul hs.le,
        one_div_mul_cancel hr.ne', Real.rpow_one]
    have hset_u : {y | ENNReal.ofReal s < u y ^ r} = {y | ENNReal.ofReal t < u y} := by
      ext y; rw [mem_ofPred_eq, mem_ofPred_eq, htr, ENNReal.rpow_lt_rpow_iff hr]
    have hset_f : {x | ENNReal.ofReal (c ^ r * s) < f x ^ r} =
        {x | ENNReal.ofReal (c * t) < f x} := by
      ext x; rw [mem_ofPred_eq, mem_ofPred_eq, hctr, ENNReal.rpow_lt_rpow_iff hr]
    rw [hset_u, hset_f, htr]
    exact h t ht

/-- **Distributional Marcinkiewicz interpolation at exponent `r` (`eLpNorm` form).** For
almost everywhere strongly measurable mappings `f : α → F` and `u : β → E` into spaces with
continuous extended norms and `0 < r < p`, `0 < c`, the truncated weak-`(r, r)` distribution
estimate yields the explicit `eLpNorm` bound with constant
`((p * c ^ (r - p) / (p - r)) ^ (1 / p)) * A ^ (1 / p)`. -/
theorem eLpNorm_le_of_rpow_mul_meas_ofReal_lt_le
    {E F : Type*} [TopologicalSpace E] [ContinuousENorm E] [TopologicalSpace F] [ContinuousENorm F]
    {f : α → F} {u : β → E} {r p c : ℝ} {A : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u ν)
    (hr : 0 < r) (hrp : r < p) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < ‖u y‖ₑ} ≤
      A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ r ∂μ) :
    eLpNorm u (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal ((p * c ^ (r - p) / (p - r)) ^ (1 / p)) * A ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp : 0 < p := hr.trans hrp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hsub : 0 < p - r := sub_pos.mpr hrp
  have hint := lintegral_rpow_le_of_rpow_mul_meas_ofReal_lt_le hf.eNorm hu.eNorm hr hrp hc h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf, ENNReal.toReal_ofReal hp.le]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity)]

end Distributional

/-! ### Indicator Truncation and Sublinear Operator Marcinkiewicz Interpolation -/

section Sublinear

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {μ : Measure α} {ν : Measure β}

/-- **Indicator-truncation distributional estimate at exponent `r`.** Suppose
`T : (α → F) → β → ℝ≥0∞` is subadditive across measurable indicator splits of `f`, bounded by
`b · m` on pointwise `m`-bounded inputs, and satisfies a weak-`(r, r)` estimate with constant `A`
on measurable indicator truncations of `f`. If `0 < r`, `0 < t`, `0 ≤ b`, `0 < c`, `0 < d`, and
`b * c + d ≤ 1`, then `ENNReal.ofReal t ^ r * ν {t < T f}` is at most
`ENNReal.ofReal (d ^ (-r)) * A * ∫⁻ x in {c * t < ‖f‖ₑ}, ‖f x‖ₑ ^ r ∂μ`. -/
theorem rpow_mul_meas_ofReal_lt_le_setLIntegral
    {T : (α → F) → β → ℝ≥0∞} {f : α → F} {r b c d t : ℝ} {A : ℝ≥0∞}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hr : 0 < r) (ht : 0 < t) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (hbcd : b * c + d ≤ 1)
    (hT_add : ∀ s : Set α, MeasurableSet s →
      (fun y ↦ T f y) ≤ᵐ[ν] fun y ↦ T (s.indicator f) y + T (sᶜ.indicator f) y)
    (hT_bdd : ∀ (g : α → F) (m : ℝ≥0∞),
      (∀ x, ‖g x‖ₑ ≤ m) → ∀ᵐ y ∂ν, T g y ≤ ENNReal.ofReal b * m)
    (hT_weak : ∀ s : Set α, MeasurableSet s → ∀ u : ℝ, 0 < u →
      ENNReal.ofReal u ^ r * ν {y | ENNReal.ofReal u < T (s.indicator f) y} ≤
        A * ∫⁻ x, ‖s.indicator f x‖ₑ ^ r ∂μ) :
    ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < T f y} ≤
      ENNReal.ofReal (d ^ (-r)) * A *
        ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ r ∂μ := by
  set w : α → ℝ≥0∞ := hf.mk (fun x ↦ ‖f x‖ₑ)
  have hw_meas : Measurable w := hf.measurable_mk
  have hw_ae : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] w := hf.ae_eq_mk
  set N : Set α := toMeasurable μ {x | ‖f x‖ₑ ≠ w x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_null : μ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hw_ae
  have hN_sub : {x | ‖f x‖ₑ ≠ w x} ⊆ N := subset_toMeasurable μ _
  set S : Set α := {x | ENNReal.ofReal (c * t) < w x} ∪ N
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const hw_meas).union hN_meas
  have hlow_pt : ∀ x : α, ‖Sᶜ.indicator f x‖ₑ ≤ ENNReal.ofReal (c * t) := fun x ↦ by
    by_cases hxS : x ∈ S
    · simp [hxS]
    · have hx_not_lt : ¬ ENNReal.ofReal (c * t) < w x := fun h ↦ hxS (Or.inl h)
      have hx_not_N : x ∉ N := fun h ↦ hxS (Or.inr h)
      have hfw : ‖f x‖ₑ = w x := not_ne_iff.mp fun hne ↦ hx_not_N (hN_sub hne)
      rw [indicator_of_mem (mem_compl hxS), hfw]
      exact not_lt.mp hx_not_lt
  have hT_low : ∀ᵐ y ∂ν, T (Sᶜ.indicator f) y ≤ ENNReal.ofReal (b * (c * t)) := by
    filter_upwards [hT_bdd (Sᶜ.indicator f) (ENNReal.ofReal (c * t)) hlow_pt] with y hy
    rwa [← ENNReal.ofReal_mul hb] at hy
  have hincl : {y | ENNReal.ofReal t < T f y} ≤ᵐ[ν]
      {y | ENNReal.ofReal (d * t) < T (S.indicator f) y} := by
    filter_upwards [hT_add S hS_meas, hT_low] with y hsum hlow hy
    have hdt : 0 ≤ d * t := (mul_pos hd ht).le
    have hbct : 0 ≤ b * (c * t) := mul_nonneg hb (mul_pos hc ht).le
    have hconst : ENNReal.ofReal (d * t) + ENNReal.ofReal (b * (c * t)) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add hdt hbct]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hbcd) ht.le])
    have hlt : ENNReal.ofReal (d * t) + ENNReal.ofReal (b * (c * t)) <
        T (S.indicator f) y + ENNReal.ofReal (b * (c * t)) :=
      hconst.trans_lt (hy.trans_le (hsum.trans (add_le_add le_rfl hlow)))
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt
  have hS_ae : S =ᵐ[μ] {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ} := by
    have hae_not_N : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]; simpa using hN_null
    filter_upwards [hae_not_N] with x hxN
    have hfw : ‖f x‖ₑ = w x := not_ne_iff.mp fun hne ↦ hxN (hN_sub hne)
    change (ENNReal.ofReal (c * t) < w x ∨ x ∈ N) ↔ (ENNReal.ofReal (c * t) < ‖f x‖ₑ)
    rw [hfw, or_iff_left hxN]
  have hint_eq : ∫⁻ x, ‖S.indicator f x‖ₑ ^ r ∂μ =
      ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ r ∂μ := by
    rw [← Measure.restrict_congr_set hS_ae, ← lintegral_indicator hS_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxS : x ∈ S <;> simp [hxS, ENNReal.zero_rpow_of_pos hr]
  have hdt_pos : 0 < d * t := mul_pos hd ht
  have hscale : ENNReal.ofReal t ^ r =
      ENNReal.ofReal (d ^ (-r)) * ENNReal.ofReal (d * t) ^ r := by
    rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos hdt_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), Real.mul_rpow hd.le ht.le, ← mul_assoc,
      ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero, one_mul]
  calc ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < T f y}
      = ENNReal.ofReal (d ^ (-r)) *
          (ENNReal.ofReal (d * t) ^ r * ν {y | ENNReal.ofReal t < T f y}) := by
        rw [hscale, mul_assoc]
    _ ≤ ENNReal.ofReal (d ^ (-r)) *
          (ENNReal.ofReal (d * t) ^ r * ν {y | ENNReal.ofReal (d * t) < T (S.indicator f) y}) :=
        mul_le_mul_right (mul_le_mul_right (measure_mono_ae hincl) _) _
    _ ≤ ENNReal.ofReal (d ^ (-r)) * (A * ∫⁻ x, ‖S.indicator f x‖ₑ ^ r ∂μ) :=
        mul_le_mul_right (hT_weak S hS_meas (d * t) hdt_pos) _
    _ = ENNReal.ofReal (d ^ (-r)) * A *
          ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ r ∂μ := by
        rw [hint_eq, mul_assoc]

/-- **Quantitative Marcinkiewicz interpolation for sublinear operators (`lintegral` form).**
For arbitrary measure spaces `(α, μ)` and `(β, ν)`, `[NormedAddCommGroup F]`,
`T : (α → F) → β → ℝ≥0∞`, and `0 < r < p`, if `T` is subadditive across measurable indicator
splits of `f`, non-expansive on pointwise bounded inputs, and satisfies a weak-`(r, r)` estimate
with constant `A` on measurable indicator truncations of `f`, then for any `f` with
`AEMeasurable (fun x ↦ ‖f x‖ₑ) μ` and `AEMeasurable (T f) ν`,
`∫⁻ y, T f y ^ p ∂ν ≤ ENNReal.ofReal (p * 2 ^ p / (p - r)) * A * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ`. -/
theorem lintegral_rpow_le_of_weak_rpow_of_le_const
    {T : (α → F) → β → ℝ≥0∞} {f : α → F} {r p : ℝ} {A : ℝ≥0∞}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (hT_meas : AEMeasurable (T f) ν)
    (hr : 0 < r) (hrp : r < p)
    (hT_add : ∀ s : Set α, MeasurableSet s →
      (fun y ↦ T f y) ≤ᵐ[ν] fun y ↦ T (s.indicator f) y + T (sᶜ.indicator f) y)
    (hT_bdd : ∀ (g : α → F) (b : ℝ≥0∞), (∀ x, ‖g x‖ₑ ≤ b) → ∀ᵐ y ∂ν, T g y ≤ b)
    (hT_weak : ∀ s : Set α, MeasurableSet s → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < T (s.indicator f) y} ≤
        A * ∫⁻ x, ‖s.indicator f x‖ₑ ^ r ∂μ) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal (p * 2 ^ p / (p - r)) * A * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hc : (0 : ℝ) < 2⁻¹ := by norm_num
  have hmain := lintegral_rpow_le_of_rpow_mul_meas_ofReal_lt_le
    (f := fun x ↦ ‖f x‖ₑ) (u := T f) (r := r) (p := p) (c := 2⁻¹)
    (A := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-r)) * A)
    hf hT_meas hr hrp hc fun t ht ↦
      rpow_mul_meas_ofReal_lt_le_setLIntegral hf hr ht zero_le_one hc hc (by norm_num) hT_add
        (fun g m hgm ↦ by simpa using hT_bdd g m hgm) hT_weak
  refine hmain.trans_eq ?_
  have hp : 0 < p := hr.trans hrp
  have hsub : 0 < p - r := sub_pos.mpr hrp
  have hconst : p * (2⁻¹ : ℝ) ^ (r - p) / (p - r) * (2⁻¹ : ℝ) ^ (-r) = p * 2 ^ p / (p - r) := by
    have hpow : (2⁻¹ : ℝ) ^ (r - p) * (2⁻¹ : ℝ) ^ (-r) = 2 ^ p := by
      rw [← Real.rpow_add (by norm_num), show r - p + -r = -p by ring,
        Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg]
    calc p * (2⁻¹ : ℝ) ^ (r - p) / (p - r) * (2⁻¹ : ℝ) ^ (-r)
        = p * ((2⁻¹ : ℝ) ^ (r - p) * (2⁻¹ : ℝ) ^ (-r)) / (p - r) := by ring
      _ = p * 2 ^ p / (p - r) := by rw [hpow]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hconst]

/-- **Quantitative Marcinkiewicz interpolation in `eLpNorm` / `eLorentzNorm` form.**
Suppose `T : (α → F) → β → ℝ≥0∞` is subadditive, non-expansive on pointwise bounded functions,
and bounded from `L^r(μ)` to weak `L^r(ν)` (`L^{r,∞}(ν)`) with positive constant `M_r` for
`0 < r < p`. Then for every function `f : α → F` such that `AEStronglyMeasurable (T f) ν`
(with no measurability hypothesis needed on `f`),
`eLpNorm (T f) (ENNReal.ofReal p) ν ≤ ((p * 2 ^ p / (p - r)) ^ (1 / p)) * M_r ^ (r / p) *
eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem eLpNorm_le_of_eLorentzNorm_top_le
    {T : (α → F) → β → ℝ≥0∞} {f : α → F} {r p : ℝ} {M_r : ℝ≥0∞}
    (hr : 0 < r) (hrp : r < p) (hM_r : 0 < M_r)
    (hT_meas : AEStronglyMeasurable (T f) ν)
    (hT_add : ∀ g₁ g₂ : α → F, T (g₁ + g₂) ≤ᵐ[ν] T g₁ + T g₂)
    (hT_bdd : ∀ (g : α → F) (b : ℝ≥0∞), (∀ x, ‖g x‖ₑ ≤ b) → ∀ᵐ y ∂ν, T g y ≤ b)
    (hT_weak : ∀ g : α → F, AEStronglyMeasurable g μ →
      eLorentzNorm (T g) (ENNReal.ofReal r) ∞ ν ≤ M_r * eLpNorm g (ENNReal.ofReal r) μ) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal ((p * 2 ^ p / (p - r)) ^ (1 / p)) * M_r ^ (r / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp : 0 < p := hr.trans hrp
  have hsub : 0 < p - r := sub_pos.mpr hrp
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hf : AEStronglyMeasurable f μ
  · have hweak_ind : ∀ s : Set α, MeasurableSet s → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t ^ r * ν {y | ENNReal.ofReal t < T (s.indicator f) y} ≤
          M_r ^ r * ∫⁻ x, ‖s.indicator f x‖ₑ ^ r ∂μ := fun s hs t ht ↦ by
      have hg : AEStronglyMeasurable (s.indicator f) μ := hf.indicator hs
      have hlor := hT_weak (s.indicator f) hg
      rw [eLorentzNorm_top_right_eq_iSup_meas_lt (T (s.indicator f)) hr_ne0 hr_top ν] at hlor
      have hle : ENNReal.ofReal t *
          ν {y | ENNReal.ofReal t < ‖T (s.indicator f) y‖ₑ} ^
            ((ENNReal.ofReal r)⁻¹).toReal ≤
          M_r * eLpNorm (s.indicator f) (ENNReal.ofReal r) μ :=
        (le_iSup₂_of_le t ht le_rfl).trans hlor
      have hpow := ENNReal.rpow_le_rpow hle hr.le
      have hrinv : ((ENNReal.ofReal r)⁻¹).toReal * r = 1 := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, inv_mul_cancel₀ hr.ne']
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, hrinv, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_top hg, ENNReal.toReal_ofReal hr.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one] at hpow
      simpa only [eNorm_eq_self] using hpow
    have hint := lintegral_rpow_le_of_weak_rpow_of_le_const
      hf.eNorm hT_meas.aemeasurable hr hrp
      (fun s _ ↦ by
        have hsplit := hT_add (s.indicator f) (sᶜ.indicator f)
        rwa [indicator_self_add_compl s f] at hsplit)
      hT_bdd hweak_ind
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hT_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf, ENNReal.toReal_ofReal hp.le]
    simp only [eNorm_eq_self]
    refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.rpow_mul, mul_one_div]
  · have hMr_pow : 0 < M_r ^ (r / p) := by
      have hrp_pos : 0 < r / p := div_pos hr hp
      exact ENNReal.zero_rpow_of_pos hrp_pos ▸ (ENNReal.rpow_lt_rpow_iff hrp_pos).mpr hM_r
    have hK_ne0 : ENNReal.ofReal ((p * 2 ^ p / (p - r)) ^ (1 / p)) * M_r ^ (r / p) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hMr_pow.ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hK_ne0]
    exact le_top

/-- **Strong-`L^p` membership via Marcinkiewicz interpolation from `L^{r,∞}` to `L^∞`.**
If `T : (α → F) → β → ℝ≥0∞` satisfies subadditivity, pointwise `L^∞` non-expansiveness, and a
weak-`(r, r)` Lorentz bound with finite constant `M_r ≠ ∞`, then for every `0 < r < p` and every
`f` in `L^p(μ)` with `AEStronglyMeasurable (T f) ν`, `T f` belongs to `L^p(ν)`. -/
theorem memLp_of_eLorentzNorm_top_le
    {T : (α → F) → β → ℝ≥0∞} {f : α → F} {r p : ℝ} {M_r : ℝ≥0∞}
    (hr : 0 < r) (hrp : r < p) (hM_r_top : M_r ≠ ∞)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hT_meas : AEStronglyMeasurable (T f) ν)
    (hT_add : ∀ g₁ g₂ : α → F, T (g₁ + g₂) ≤ᵐ[ν] T g₁ + T g₂)
    (hT_bdd : ∀ (g : α → F) (b : ℝ≥0∞), (∀ x, ‖g x‖ₑ ≤ b) → ∀ᵐ y ∂ν, T g y ≤ b)
    (hT_weak : ∀ g : α → F, AEStronglyMeasurable g μ →
      eLorentzNorm (T g) (ENNReal.ofReal r) ∞ ν ≤ M_r * eLpNorm g (ENNReal.ofReal r) μ) :
    MemLp (T f) (ENNReal.ofReal p) ν := by
  have hp : 0 < p := hr.trans hrp
  have hsub : 0 < p - r := sub_pos.mpr hrp
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)]
  have hbound := eLpNorm_le_of_eLorentzNorm_top_le hr hrp (M_r := M_r + 1) (by positivity)
    hT_meas hT_add hT_bdd fun g hg ↦
      (hT_weak g hg).trans (mul_le_mul_left (le_self_add) _)
  have hM1_top : (M_r + 1) ^ (r / p) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (div_nonneg hr.le hp.le)
      (ENNReal.add_ne_top.mpr ⟨hM_r_top, ENNReal.one_ne_top⟩)
  exact hbound.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM1_top) hf.eLpNorm_lt_top)

end Sublinear

/-! ### Concrete Benchmarks and Sharpness Witnesses on `(ℝ, volume)` -/

section Sharpness

private theorem equimeasurableENorm_weakLpPowerProfile_volume (q : ℝ≥0∞) :
    EquimeasurableENorm (weakLpPowerProfile q) volume
      (weakLpPowerProfile q) (volume.restrict (Ioi (0 : ℝ))) := by
  refine equimeasurableENorm_iff.mpr fun c ↦ ?_
  rw [Measure.restrict_apply' measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi]
  refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
  by_contra hx0
  rw [weakLpPowerProfile_of_nonpos q (not_lt.mp hx0), eNorm_zero] at hx
  exact (not_lt_zero hx).elim

/-- **Concrete benchmark on `(ℝ, volume)` for `1 < r < p`.** The extended-norm operator
`T g x = ‖g x‖ₑ` on `(ℝ, volume)` satisfies subadditivity, pointwise `L^∞` non-expansiveness,
the weak-`(r, r)` Lorentz bound with constant `M_r = 1`, and the Marcinkiewicz interpolated
`eLpNorm` bound for all functions `f : ℝ → ℝ`, with non-degenerate finite positive norm `1` on
`(Set.Ioo (0 : ℝ) 1).indicator 1`. -/
theorem enorm_volume_marcinkiewicz_benchmark {r p : ℝ} (hr : 1 < r) (hrp : r < p) :
    (∀ g₁ g₂ : ℝ → ℝ,
      (fun x ↦ ‖(g₁ + g₂) x‖ₑ) ≤ᵐ[volume] (fun x ↦ ‖g₁ x‖ₑ) + (fun x ↦ ‖g₂ x‖ₑ)) ∧
    (∀ (g : ℝ → ℝ) (b : ℝ≥0∞), (∀ x, ‖g x‖ₑ ≤ b) → ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ b) ∧
    (∀ g : ℝ → ℝ, AEStronglyMeasurable g volume →
      eLorentzNorm (fun x ↦ ‖g x‖ₑ) (ENNReal.ofReal r) ∞ volume ≤
        1 * eLpNorm g (ENNReal.ofReal r) volume) ∧
    (∀ f : ℝ → ℝ,
      eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((p * 2 ^ p / (p - r)) ^ (1 / p)) *
          eLpNorm f (ENNReal.ofReal p) volume) ∧
    eLpNorm ((Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) (ENNReal.ofReal p) volume = 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp0 : 0 < p := hr0.trans hrp
  have hsub : 0 < p - r := sub_pos.mpr hrp
  have hadd : ∀ g₁ g₂ : ℝ → ℝ,
      (fun x ↦ ‖(g₁ + g₂) x‖ₑ) ≤ᵐ[volume] (fun x ↦ ‖g₁ x‖ₑ) + (fun x ↦ ‖g₂ x‖ₑ) :=
    fun g₁ g₂ ↦ Eventually.of_forall fun x ↦ eNorm_add_le (g₁ x) (g₂ x)
  have hbdd : ∀ (g : ℝ → ℝ) (b : ℝ≥0∞), (∀ x, ‖g x‖ₑ ≤ b) → ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ b :=
    fun _ _ hgb ↦ Eventually.of_forall hgb
  have hweak : ∀ g : ℝ → ℝ, AEStronglyMeasurable g volume →
      eLorentzNorm (fun x ↦ ‖g x‖ₑ) (ENNReal.ofReal r) ∞ volume ≤
        1 * eLpNorm g (ENNReal.ofReal r) volume := fun g hg ↦ by
    have heq : EquimeasurableENorm (fun x ↦ ‖g x‖ₑ) volume g volume :=
      equimeasurableENorm_iff.mpr fun _ ↦ by simp
    rw [one_mul, heq.eLorentzNorm_eq, ← eLorentzNorm_same_eq_eLpNorm hg (ENNReal.ofReal r)]
    exact eLorentzNorm_top_right_le_same g (ENNReal.ofReal r) volume
  refine ⟨hadd, hbdd, hweak, fun f ↦ ?_, ?_⟩
  · by_cases hf : AEStronglyMeasurable f volume
    · simpa using eLpNorm_le_of_eLorentzNorm_top_le hr0 hrp one_pos
        hf.eNorm.aestronglyMeasurable hadd hbdd hweak
    · rw [eLpNorm_of_not_aestronglyMeasurable hf,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
  · rw [show (1 : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) from rfl,
      eLpNorm_indicator_const₀ measurableSet_Ioo.nullMeasurableSet
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, eNorm_one, one_mul]

/-- On `(ℝ, volume)` and for every `0 < r`, `weakLpPowerProfile (ENNReal.ofReal r)` has weak-`L^r`
Lorentz functional equal to `1`. -/
theorem eLorentzNorm_weakLpPowerProfile_volume_top {r : ℝ} (hr : 0 < r) :
    eLorentzNorm (weakLpPowerProfile (ENNReal.ofReal r)) (ENNReal.ofReal r) ∞ volume = 1 := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [(equimeasurableENorm_weakLpPowerProfile_volume (ENNReal.ofReal r)).eLorentzNorm_eq]
  exact eLorentzNorm_weakLpPowerProfile_top hr_ne0 ENNReal.ofReal_ne_top

/-- **Sharpness of `r < p` on `(ℝ, volume)`.** For every `0 < r`, the canonical profile
`weakLpPowerProfile (ENNReal.ofReal r)` belongs to weak `L^r` (`MemLorentz ... (ENNReal.ofReal r)
∞ volume`) on `(ℝ, volume)` with weak norm `1`, yet fails to belong to `L^r`
(`¬ MemLp ... (ENNReal.ofReal r) volume`). -/
theorem memLorentz_weakLpPowerProfile_volume_and_not_memLp {r : ℝ} (hr : 0 < r) :
    MemLorentz (weakLpPowerProfile (ENNReal.ofReal r)) (ENNReal.ofReal r) ∞ volume ∧
      ¬ MemLp (weakLpPowerProfile (ENNReal.ofReal r)) (ENNReal.ofReal r) volume := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (weakLpPowerProfile (ENNReal.ofReal r)) volume :=
    (measurable_weakLpPowerProfile _).aestronglyMeasurable
  have hmeas_rest : AEStronglyMeasurable (weakLpPowerProfile (ENNReal.ofReal r))
      (volume.restrict (Ioi (0 : ℝ))) := hmeas.restrict
  have heq := equimeasurableENorm_weakLpPowerProfile_volume (ENNReal.ofReal r)
  refine ⟨memLorentz_iff.mpr ⟨hmeas, ?_⟩, ?_⟩
  · rw [eLorentzNorm_weakLpPowerProfile_volume_top hr]; exact ENNReal.one_lt_top
  · rw [← memLorentz_same_iff_memLp _ hr_ne0, heq.memLorentz_iff hmeas hmeas_rest]
    exact not_memLorentz_weakLpPowerProfile hr_ne0 hr_top hr_ne0 hr_top

/-- **Sharpness of the `(p - r)⁻¹` factor under both weak-`L^r` and `L^∞` bounds on `(ℝ, volume)`.**
For `0 < r < p`, the tail truncation
`g := (Set.Ioi (1 : ℝ)).indicator (weakLpPowerProfile (ENNReal.ofReal r))` is bounded by `1`
everywhere on `ℝ`, belongs to `L^{r,∞}(ℝ, volume)`, fails to belong to `L^r(ℝ, volume)`, and
satisfies the exact `L^p` power-integral identity
`∫⁻ x : ℝ, ‖g x‖ₑ ^ p = ENNReal.ofReal (r / (p - r))`. -/
theorem lintegral_rpow_indicator_Ioi_weakLpPowerProfile {r p : ℝ} (hr : 0 < r) (hrp : r < p) :
    let g : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (weakLpPowerProfile (ENNReal.ofReal r))
    (∀ x : ℝ, ‖g x‖ₑ ≤ 1) ∧
      MemLorentz g (ENNReal.ofReal r) ∞ volume ∧
      ¬ MemLp g (ENNReal.ofReal r) volume ∧
      ∫⁻ x : ℝ, ‖g x‖ₑ ^ p = ENNReal.ofReal (r / (p - r)) := by
  intro g
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hrinv : ((ENNReal.ofReal r)⁻¹).toReal = r⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
  have hg_meas : Measurable g := (measurable_weakLpPowerProfile _).indicator measurableSet_Ioi
  have hg_enorm_Ioi : ∀ {x : ℝ}, 1 < x → ‖g x‖ₑ = ENNReal.ofReal (x ^ (-r⁻¹)) := fun {x} hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    simp only [g, indicator_of_mem (mem_Ioi.mpr hx), weakLpPowerProfile_of_pos _ hx0, hrinv,
      Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hg_bdd : ∀ x : ℝ, ‖g x‖ₑ ≤ 1 := fun x ↦ by
    by_cases hx : 1 < x
    · rw [hg_enorm_Ioi hx, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hx.le
        (neg_nonpos.mpr (inv_nonneg.mpr hr.le)))
    · simp [g, mem_Ioi, hx]
  have hg_lor : MemLorentz g (ENNReal.ofReal r) ∞ volume := by
    rw [memLorentz_iff]
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hle : eLorentzNorm g (ENNReal.ofReal r) ∞ volume ≤
        eLorentzNorm (weakLpPowerProfile (ENNReal.ofReal r)) (ENNReal.ofReal r) ∞ volume := by
      rw [eLorentzNorm_top_right_eq_iSup_meas_lt g hr_ne0 hr_top volume,
        eLorentzNorm_top_right_eq_iSup_meas_lt _ hr_ne0 hr_top volume]
      refine iSup₂_le fun t (ht : 0 < t) ↦ le_iSup₂_of_le t ht (mul_le_mul_right ?_ _)
      exact ENNReal.rpow_le_rpow
        (measure_mono fun x hx ↦ lt_of_lt_of_le hx (eNorm_indicator_le_eNorm_self _ _))
        (by positivity)
    exact (hle.trans_eq (eLorentzNorm_weakLpPowerProfile_volume_top hr)).trans_lt ENNReal.one_lt_top
  have hg_int_of_gt : ∀ {q : ℝ}, r < q → ∫⁻ x : ℝ, ‖g x‖ₑ ^ q = ENNReal.ofReal (r / (q - r)) :=
    fun {q} hrq ↦ by
      have hq : 0 < q := hr.trans hrq
      have hcongr : (fun x : ℝ ↦ ‖g x‖ₑ ^ q) =
          (Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-q / r))) := by
        ext x; by_cases hx : 1 < x
        · have hx0 : 0 < x := zero_lt_one.trans hx
          rw [indicator_of_mem (mem_Ioi.mpr hx), hg_enorm_Ioi hx,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_mul hx0.le]
          congr 2; ring
        · simp [g, mem_Ioi, hx, ENNReal.zero_rpow_of_pos hq]
      have hexp_lt : -q / r < -1 := by rwa [neg_div, neg_lt_neg_iff, one_lt_div hr]
      have hexp_eq : -q / r + 1 = -(q - r) / r := by field_simp; ring
      have hsub : q - r ≠ 0 := (sub_pos.mpr hrq).ne'
      rw [lintegral_congr fun x ↦ congrFun hcongr x, lintegral_indicator measurableSet_Ioi,
        TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hexp_lt one_pos]
      congr 1; rw [Real.one_rpow, hexp_eq]; field_simp
  have hg_not_lp : ¬ MemLp g (ENNReal.ofReal r) volume := fun hmem ↦ by
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_top hg_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr.le] at hlt
    have hint_lt : ∫⁻ x : ℝ, ‖g x‖ₑ ^ r < ∞ := lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)] at hlt; exact lt_irrefl ∞ hlt
    set B : ℝ := (∫⁻ x : ℝ, ‖g x‖ₑ ^ r).toReal + 1
    have hB_pos : 0 < B := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
    set q : ℝ := r + r / B
    have hrq : r < q := lt_add_of_pos_right r (div_pos hr hB_pos)
    have hsub_pos : 0 < q - r := sub_pos.mpr hrq
    have hmono : ∫⁻ x : ℝ, ‖g x‖ₑ ^ q ≤ ∫⁻ x : ℝ, ‖g x‖ₑ ^ r := lintegral_mono fun x ↦ by
      rw [show q = r + (q - r) by ring, ENNReal.rpow_add_of_nonneg _ _ hr.le hsub_pos.le]
      exact (mul_le_mul_right (ENNReal.rpow_le_rpow (hg_bdd x) hsub_pos.le) _).trans_eq (by simp)
    have hdiv : r / (q - r) = B := by
      rw [show q - r = r / B from add_sub_cancel_left r (r / B), div_div_cancel₀ hr.ne']
    rw [hg_int_of_gt hrq, hdiv, ← ENNReal.ofReal_toReal hint_lt.ne] at hmono
    linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmono,
      show B = (∫⁻ x : ℝ, ‖g x‖ₑ ^ r).toReal + 1 from rfl]
  exact ⟨hg_bdd, hg_lor, hg_not_lp, hg_int_of_gt hrp⟩

end Sharpness

end MeasureTheory
