module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Yang–Chu Optimal Rational Bounds and Small-Argument Ratio Asymptotics for `K₁ / K₀`

Optimal rational bounds of Yang–Chu type for the modified Bessel ratio `K₁(x) / K₀(x)`,
small-argument asymptotic divergence, difference limit, and quotient limit for `K₀(x)`, and
complete equivalence characterizing all admissible shift parameters `(p, q)` with `p, q ≥ 0`
in the two-sided rational inequality
`1 + 1 / (2 * (x + p)) < K₁(x) / K₀(x) < 1 + 1 / (2 * (x + q))` on `(0, ∞)`.

## Main declarations

* `Real.besselK_one_div_zero_lt_one_add_inv_two_mul`: optimal rational upper bound
  `besselK 1 x / besselK 0 x < 1 + 1 / (2 * x)` for `0 < x`.
* `Real.one_add_inv_two_mul_add_one_fourth_lt_besselK_one_div_zero`: optimal rational lower bound
  `1 + 1 / (2 * (x + 1 / 4)) < besselK 1 x / besselK 0 x` for `0 < x`.
* `Real.tendsto_besselK_zero_nhdsGT_zero_atTop`: logarithmic blowup
  `Tendsto (besselK 0) (𝓝[>] 0) atTop`.
* `Real.tendsto_besselK_zero_sub_mul_nhdsGT_zero`: small-argument difference limit
  `Tendsto (fun x : ℝ ↦ besselK 0 x - besselK 0 (c * x)) (𝓝[>] 0) (𝓝 (log c))` for `0 < c`.
* `Real.tendsto_besselK_zero_div_mul_nhdsGT_zero`: small-argument ratio limit
  `Tendsto (fun x : ℝ ↦ besselK 0 x / besselK 0 (c * x)) (𝓝[>] 0) (𝓝 1)` for `0 < c`.
* `Real.besselK_one_div_zero_double_ineq_iff`: exact characterization of the Yang–Chu two-sided
  rational family `(∀ x > 0, 1 + 1 / (2 * (x + p)) < K₁(x) / K₀(x) < 1 + 1 / (2 * (x + q)))`
  as `1 / 4 ≤ p ∧ q = 0` for `0 ≤ p` and `0 ≤ q`.

## References

* Rajan Puri, *Beta Critical for the Schrodinger Operator with Delta Potential*,
  arXiv:2003.03475 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Private derivative and small-argument helpers -/

private lemma hasDerivAt_besselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK 0) (-besselK 1 x) x := by
  refine (hasDerivAt_besselK 0 hx).congr_deriv ?_
  rw [zero_sub, zero_add, besselK_neg_left]
  ring

private lemma tendsto_self_mul_besselK_one_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) zero_lt_one
  rw [sub_self, rpow_zero, Gamma_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [rpow_one]

/-! ### Optimal rational bounds for `besselK 1 x / besselK 0 x` -/

/-- Optimal rational upper bound for `K₁(x) / K₀(x)` on `(0, ∞)`:
`besselK 1 x / besselK 0 x < 1 + 1 / (2 * x)` for all `0 < x`. -/
theorem besselK_one_div_zero_lt_one_add_inv_two_mul {x : ℝ} (hx : 0 < x) :
    besselK 1 x / besselK 0 x < 1 + 1 / (2 * x) := by
  have hsuper : besselKLogDeriv 0 x < x + 1 / 2 := by
    refine besselKLogDeriv_lt_of_riccati_supersolution 0
      (b := fun z ↦ z + 1 / 2) (b' := fun _ ↦ 1)
      (fun z _ ↦ (hasDerivAt_id' z).add_const (1 / 2))
      (fun z _ ↦ by linarith)
      (fun z _ ↦ ?_) hx
    rw [zero_pow two_ne_zero, add_zero]
    linarith [show (z + 1 / 2) ^ 2 - z ^ 2 = z + 1 / 4 by ring]
  rw [besselKLogDeriv_eq_add_one 0 hx, zero_add, sub_zero] at hsuper
  rw [show 1 + 1 / (2 * x) = (x + 1 / 2) / x by field_simp [hx.ne']]
  rw [mul_div_assoc] at hsuper
  exact (lt_div_iff₀' hx).mpr hsuper

/-- Optimal rational lower bound for `K₁(x) / K₀(x)` on `(0, ∞)`:
`1 + 1 / (2 * (x + 1 / 4)) < besselK 1 x / besselK 0 x` for all `0 < x`. -/
theorem one_add_inv_two_mul_add_one_fourth_lt_besselK_one_div_zero {x : ℝ} (hx : 0 < x) :
    1 + 1 / (2 * (x + 1 / 4)) < besselK 1 x / besselK 0 x := by
  have hsub := sqrt_sq_add_self_lt_besselKLogDeriv_zero hx
  rw [besselKLogDeriv_eq_add_one 0 hx, zero_add, sub_zero] at hsub
  have hsq : (x * (1 + 1 / (2 * (x + 1 / 4)))) ^ 2 < x ^ 2 + x := by
    have hpos : 0 < 16 * (x + 1 / 4) ^ 2 := by positivity
    have hdiff : x ^ 2 + x - (x * (1 + 1 / (2 * (x + 1 / 4)))) ^ 2 =
        x / (16 * (x + 1 / 4) ^ 2) := by
      field_simp [(by linarith : x + 1 / 4 ≠ 0)]
      ring
    linarith [div_pos hx hpos]
  have hlt : x * (1 + 1 / (2 * (x + 1 / 4))) < √(x ^ 2 + x) := lt_sqrt_of_sq_lt hsq
  have hmul : x * (1 + 1 / (2 * (x + 1 / 4))) < x * (besselK 1 x / besselK 0 x) := by
    rw [← mul_div_assoc]
    exact hlt.trans hsub
  exact lt_of_mul_lt_mul_left hmul hx.le

/-! ### Small-argument asymptotics of `besselK 0` -/

/-- Logarithmic blowup of `besselK 0` at the origin from the right:
`Tendsto (besselK 0) (𝓝[>] 0) atTop`. -/
theorem tendsto_besselK_zero_nhdsGT_zero_atTop :
    Tendsto (besselK 0) (𝓝[>] 0) atTop := by
  have hev := tendsto_self_mul_besselK_one_nhdsGT_zero.eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hlb : ∀ x ∈ Ioo (0 : ℝ) r, besselK 0 r + (log r - log x) / 2 ≤ besselK 0 x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hxr : x ≤ r := hx.2.le
    have hsub_ioi : ∀ t ∈ uIcc x r, 0 < t := fun t ht ↦
      hx_pos.trans_le ((uIcc_of_le hxr ▸ ht).1)
    have hderiv_k : ∀ t ∈ uIcc x r, HasDerivAt (besselK 0) (-besselK 1 t) t :=
      fun t ht ↦ hasDerivAt_besselK_zero (hsub_ioi t ht)
    have hint_k : IntervalIntegrable (besselK 1) volume x r :=
      ((contDiffOn_besselK_Ioi 1).continuousOn.mono fun t ht ↦ hsub_ioi t ht).intervalIntegrable
    have hftc_k : ∫ t in x..r, (-besselK 1 t) = besselK 0 r - besselK 0 x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k hint_k.neg
    rw [intervalIntegral.integral_neg] at hftc_k
    have hderiv_log : ∀ t ∈ uIcc x r, HasDerivAt (fun s : ℝ ↦ log s / 2) (1 / (2 * t)) t := by
      intro t ht
      refine ((hasDerivAt_log (hsub_ioi t ht).ne').div_const 2).congr_deriv ?_
      ring
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ 1 / (2 * t)) (uIcc x r) := by
      refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht ↦ ?_
      exact mul_ne_zero two_ne_zero (hsub_ioi t ht).ne'
    have hftc_log : ∫ t in x..r, 1 / (2 * t) = (log r - log x) / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log
        (hcont_inv.intervalIntegrable)
      linarith
    have hmono : ∫ t in x..r, 1 / (2 * t) ≤ ∫ t in x..r, besselK 1 t := by
      refine intervalIntegral.integral_mono_on hxr hcont_inv.intervalIntegrable hint_k ?_
      intro t ht
      have ht_pos : 0 < t := hx_pos.trans_le ht.1
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht.2.trans_lt (half_lt_self hδ_pos)
      have hlt : 1 / 2 < t * besselK 1 t := hδ ⟨Metric.mem_ball.mpr hdist, ht_pos⟩
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hlim : Tendsto (fun x : ℝ ↦ besselK 0 r + (log r - log x) / 2) (𝓝[>] 0) atTop := by
    have hneg : Tendsto (fun x : ℝ ↦ -log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    have hdiv : Tendsto (fun x : ℝ ↦ (-log x) / 2) (𝓝[>] 0) atTop :=
      hneg.atTop_div_const zero_lt_two
    have hadd := (tendsto_const_nhds (x := besselK 0 r + log r / 2)).add_atTop hdiv
    refine hadd.congr fun x ↦ ?_
    ring
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with x hx using hlb x hx

/-- Small-argument difference limit for `besselK 0`: for `0 < c`,
`besselK 0 x - besselK 0 (c * x) → log c` as `x → 0⁺`. -/
theorem tendsto_besselK_zero_sub_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ besselK 0 x - besselK 0 (c * x)) (𝓝[>] 0) (𝓝 (log c)) := by
  have hid : ∀ {x : ℝ}, 0 < x →
      besselK 0 x - besselK 0 (c * x) - log c = ∫ t in x..(c * x), (besselK 1 t - t⁻¹) := by
    intro x hx
    have hsub_ioi : ∀ t ∈ uIcc x (c * x), 0 < t := fun t ht ↦
      (lt_min hx (mul_pos hc hx)).trans_le ht.1
    have hderiv_k : ∀ t ∈ uIcc x (c * x), HasDerivAt (besselK 0) (-besselK 1 t) t :=
      fun t ht ↦ hasDerivAt_besselK_zero (hsub_ioi t ht)
    have hint_k : IntervalIntegrable (besselK 1) volume x (c * x) :=
      ((contDiffOn_besselK_Ioi 1).continuousOn.mono fun t ht ↦ hsub_ioi t ht).intervalIntegrable
    have hftc_k : ∫ t in x..(c * x), besselK 1 t = besselK 0 x - besselK 0 (c * x) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k hint_k.neg
      rw [intervalIntegral.integral_neg] at h
      linarith
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc x (c * x)) :=
      continuousOn_inv₀.mono fun t ht ↦ (hsub_ioi t ht).ne'
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume x (c * x) :=
      hcont_inv.intervalIntegrable
    have hftc_inv : ∫ t in x..(c * x), t⁻¹ = log c := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_log (hsub_ioi t ht).ne') hint_inv
      rw [log_mul hc.ne' hx.ne'] at h
      linarith
    rw [intervalIntegral.integral_sub hint_k hint_inv, hftc_k, hftc_inv]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := ε / (|log c| + 1)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hev := tendsto_self_mul_besselK_one_nhdsGT_zero.eventually (Metric.ball_mem_nhds 1 hη_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ' : ℝ := δ / max 1 c
  have hδ'_pos : 0 < δ' := div_pos hδ_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 c))
  refine ⟨δ', hδ'_pos, fun {x} hx_pos hx_dist ↦ ?_⟩
  change 0 < x at hx_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  rw [Real.dist_eq, hid hx_pos]
  let a : ℝ := min x (c * x)
  let b : ℝ := max x (c * x)
  have ha_pos : 0 < a := lt_min hx_pos (mul_pos hc hx_pos)
  have hab : a ≤ b := min_le_max
  have hb_lt : b < δ := by
    have hb_eq : b = max 1 c * x := by
      rcases le_or_gt 1 c with hc1 | hc1
      · simp [b, max_eq_right hc1, max_eq_right (le_mul_of_one_le_left hx_pos.le hc1)]
      · simp [b, max_eq_left hc1.le, max_eq_left (mul_le_of_le_one_left hx_pos.le hc1.le)]
    rw [hb_eq]
    calc max 1 c * x < max 1 c * δ' :=
          mul_lt_mul_of_pos_left hx_dist (lt_of_lt_of_le zero_lt_one (le_max_left 1 c))
      _ = δ := mul_div_cancel₀ δ (lt_of_lt_of_le zero_lt_one (le_max_left 1 c)).ne'
  have hsub_ioi : ∀ t ∈ Icc a b, 0 < t := fun t ht ↦ ha_pos.trans_le ht.1
  have hint_diff : IntervalIntegrable (fun t : ℝ ↦ besselK 1 t - t⁻¹) volume a b := by
    refine IntervalIntegrable.sub ?_ ?_
    · exact ((contDiffOn_besselK_Ioi 1).continuousOn.mono
        (fun t ht ↦ hsub_ioi t (uIcc_of_le hab ▸ ht))).intervalIntegrable
    · exact (continuousOn_inv₀.mono
        (fun t ht ↦ (hsub_ioi t (uIcc_of_le hab ▸ ht)).ne')).intervalIntegrable
  have hint_abs : IntervalIntegrable (fun t : ℝ ↦ |besselK 1 t - t⁻¹|) volume a b :=
    hint_diff.abs
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ η * t⁻¹) volume a b :=
    (continuousOn_inv₀.mono (fun t ht ↦ (hsub_ioi t (uIcc_of_le hab ▸ ht)).ne')
      |>.intervalIntegrable).const_mul η
  have hpt : ∀ t ∈ Icc a b, |besselK 1 t - t⁻¹| ≤ η * t⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := hsub_ioi t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht.2.trans_lt hb_lt
    have hball : |t * besselK 1 t - 1| < η := by
      simpa [Real.dist_eq] using hδ ⟨Metric.mem_ball.mpr hdist, ht_pos⟩
    have hid_t : |besselK 1 t - t⁻¹| = |t * besselK 1 t - 1| * t⁻¹ := by
      rw [show besselK 1 t - t⁻¹ = (t * besselK 1 t - 1) * t⁻¹ by field_simp [ht_pos.ne'],
        abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
    rw [hid_t]
    exact mul_le_mul_of_nonneg_right hball.le (inv_pos.mpr ht_pos).le
  have habs_eq : |∫ t in x..(c * x), (besselK 1 t - t⁻¹)| =
      |∫ t in a..b, (besselK 1 t - t⁻¹)| := by
    rcases le_or_gt x (c * x) with hxc | hxc
    · simp [a, b, min_eq_left hxc, max_eq_right hxc]
    · dsimp [a, b]
      rw [min_eq_right hxc.le, max_eq_left hxc.le, intervalIntegral.integral_symm, abs_neg]
  have hrhs_eval : ∫ t in a..b, η * t⁻¹ = η * |log c| := by
    have hinv_eval : ∫ t in a..b, t⁻¹ = log b - log a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_log (hsub_ioi t (uIcc_of_le hab ▸ ht)).ne') ?_
      exact (continuousOn_inv₀.mono
        (fun t ht ↦ (hsub_ioi t (uIcc_of_le hab ▸ ht)).ne')).intervalIntegrable
    rw [intervalIntegral.integral_const_mul, hinv_eval]
    congr 1
    rcases le_or_gt 1 c with hc1 | hc1
    · have hxc : x ≤ c * x := le_mul_of_one_le_left hx_pos.le hc1
      simp only [a, b, min_eq_left hxc, max_eq_right hxc]
      rw [log_mul hc.ne' hx_pos.ne', abs_of_nonneg (log_nonneg hc1)]
      ring
    · have hxc : c * x ≤ x := mul_le_of_le_one_left hx_pos.le hc1.le
      simp only [a, b, min_eq_right hxc, max_eq_left hxc]
      rw [log_mul hc.ne' hx_pos.ne', abs_of_neg (log_neg hc hc1)]
      ring
  have hbound : |∫ t in a..b, (besselK 1 t - t⁻¹)| ≤ η * |log c| := by
    calc |∫ t in a..b, (besselK 1 t - t⁻¹)|
        ≤ ∫ t in a..b, |besselK 1 t - t⁻¹| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, η * t⁻¹ :=
          intervalIntegral.integral_mono_on hab hint_abs hint_rhs hpt
      _ = η * |log c| := hrhs_eval
  have hlt_eps : η * |log c| < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact (habs_eq ▸ hbound).trans_lt hlt_eps

/-- Small-argument quotient limit for `besselK 0`: for `0 < c`,
`besselK 0 x / besselK 0 (c * x) → 1` as `x → 0⁺`. -/
theorem tendsto_besselK_zero_div_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ besselK 0 x / besselK 0 (c * x)) (𝓝[>] 0) (𝓝 1) := by
  have hmul : Tendsto (fun x : ℝ ↦ c * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul c
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hc hx
  have hden : Tendsto (fun x : ℝ ↦ besselK 0 (c * x)) (𝓝[>] 0) atTop :=
    tendsto_besselK_zero_nhdsGT_zero_atTop.comp hmul
  have hinv : Tendsto (fun x : ℝ ↦ (besselK 0 (c * x))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hquot : Tendsto (fun x : ℝ ↦ (besselK 0 x - besselK 0 (c * x)) / besselK 0 (c * x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_besselK_zero_sub_mul_nhdsGT_zero hc).mul hinv
  have hone : Tendsto (fun x : ℝ ↦ 1 + (besselK 0 x - besselK 0 (c * x)) / besselK 0 (c * x))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hquot
  refine hone.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hpos : besselK 0 (c * x) ≠ 0 := (besselK_pos 0 (mul_pos hc hx)).ne'
  field_simp [hpos]
  ring

/-! ### Exact parameter characterization of the Yang–Chu double inequality -/

/-- Exact characterization of the Yang–Chu two-sided rational family: for `0 ≤ p` and `0 ≤ q`,
the double inequality
`1 + 1 / (2 * (x + p)) < besselK 1 x / besselK 0 x < 1 + 1 / (2 * (x + q))`
holds for all `0 < x` if and only if `1 / 4 ≤ p` and `q = 0`. -/
theorem besselK_one_div_zero_double_ineq_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∀ x : ℝ, 0 < x →
      1 + 1 / (2 * (x + p)) < besselK 1 x / besselK 0 x ∧
        besselK 1 x / besselK 0 x < 1 + 1 / (2 * (x + q))) ↔
      1 / 4 ≤ p ∧ q = 0 := by
  constructor
  · intro h
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq_ne)
      have hxk0 : Tendsto (fun x : ℝ ↦ x * besselK 0 x) (𝓝[>] 0) (𝓝 0) := by
        have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
        have hmul_log : Tendsto (fun x : ℝ ↦ x * log x) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun x : ℝ ↦ x * (log 2 + exp (-1))) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const
            (log 2 + exp (-1))
        have hub : Tendsto (fun x : ℝ ↦ x * (log 2 + exp (-1)) - x * log x) (𝓝[>] 0) (𝓝 0) := by
          simpa using h1.sub hmul_log
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hub ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          exact mul_nonneg hx.le (besselK_pos 0 hx).le
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with x hx
          have hle := besselK_zero_le_log_two_div_add_exp_neg_one hx.1 hx.2.le
          rw [log_div two_ne_zero hx.1.ne'] at hle
          nlinarith [hx.1]
      have hxk0_gt : Tendsto (fun x : ℝ ↦ x * besselK 0 x) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxk0 ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact mul_pos hx (besselK_pos 0 hx)
      have hinv : Tendsto (fun x : ℝ ↦ (x * besselK 0 x)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp hxk0_gt
      have hratio : Tendsto (fun x : ℝ ↦ besselK 1 x / besselK 0 x) (𝓝[>] 0) atTop := by
        have hprod := tendsto_self_mul_besselK_one_nhdsGT_zero.pos_mul_atTop zero_lt_one hinv
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        field_simp [hx.ne']
      obtain ⟨x, hx_pos, hx_gt⟩ :=
        ((eventually_mem_nhdsWithin).and
          (hratio.eventually (eventually_gt_atTop (1 + 1 / (2 * q))))).exists
      change 0 < x at hx_pos
      have hx_ub : besselK 1 x / besselK 0 x < 1 + 1 / (2 * (x + q)) := (h x hx_pos).2
      have hmono : 1 + 1 / (2 * (x + q)) < 1 + 1 / (2 * q) := by
        gcongr
        linarith
      linarith
    have hp4 : 1 / 4 ≤ p := by
      by_contra! hp_lt
      let b : ℝ → ℝ := fun z ↦ z + z / (2 * (z + p))
      let b' : ℝ → ℝ := fun z ↦ 1 + p / (2 * (z + p) ^ 2)
      let f : ℝ → ℝ := fun z ↦ besselKLogDeriv 0 z - b z
      let f' : ℝ → ℝ := fun z ↦ (besselKLogDeriv 0 z ^ 2 - z ^ 2) / z - b' z
      have hb_deriv : ∀ z > 0, HasDerivAt b (b' z) z := by
        intro z hz
        have hzp : 2 * (z + p) ≠ 0 := by linarith
        have hd_den : HasDerivAt (fun w : ℝ ↦ 2 * (w + p)) 2 z := by
          simpa using ((hasDerivAt_id' z).add_const p).const_mul 2
        refine ((hasDerivAt_id' z).add ((hasDerivAt_id' z).div hd_den hzp)).congr_deriv ?_
        dsimp [b']
        field_simp [hzp]
        ring
      have hf_deriv : ∀ z > 0, HasDerivAt f (f' z) z := by
        intro z hz
        have hk := hasDerivAt_besselKLogDeriv 0 hz
        rw [zero_pow two_ne_zero, add_zero] at hk
        exact hk.sub (hb_deriv z hz)
      have hf_pos : ∀ z > 0, 0 < f z := by
        intro z hz
        have hlb : 1 + 1 / (2 * (z + p)) < besselK 1 z / besselK 0 z := (h z hz).1
        have hmul : b z < z * (besselK 1 z / besselK 0 z) := by
          have hb_eq : b z = z * (1 + 1 / (2 * (z + p))) := by
            dsimp [b]
            field_simp [(by linarith : z + p ≠ 0)]
          rw [hb_eq]
          exact mul_lt_mul_of_pos_left hlb hz
        have hk_eq : besselKLogDeriv 0 z = z * (besselK 1 z / besselK 0 z) := by
          rw [besselKLogDeriv_eq_add_one 0 hz, zero_add, sub_zero, mul_div_assoc]
        rw [← hk_eq] at hmul
        exact sub_pos.mpr hmul
      let x₀ : ℝ := max 1 ((4 * p ^ 2 + 2 * p + 1) / (1 - 4 * p))
      have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
      have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀_ge1
      let g : ℝ → ℝ := fun z ↦ exp (-z) * f z
      have hg_mono : MonotoneOn g (Ici x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
          (fun z (hz : x₀ ≤ z) ↦
            ((hasDerivAt_neg z).exp.mul (hf_deriv z (hx₀_pos.trans_le hz))).continuousAt
              |>.continuousWithinAt)
          (fun z hz ↦ ?_) (fun z hz ↦ ?_)
        · rw [interior_Ici] at hz
          exact ((hasDerivAt_neg z).exp.mul
            (hf_deriv z (hx₀_pos.trans hz))).differentiableAt.differentiableWithinAt
        · rw [interior_Ici] at hz
          have hz_ge : x₀ ≤ z := hz.le
          have hz_pos : 0 < z := hx₀_pos.trans hz
          have h1m4p : 0 < 1 - 4 * p := sub_pos.mpr (by linarith)
          have hz_ge_rat : (4 * p ^ 2 + 2 * p + 1) / (1 - 4 * p) ≤ z :=
            (le_max_right _ _).trans hz_ge
          have hlin : 4 * p ^ 2 + 2 * p + 1 ≤ (1 - 4 * p) * z :=
            (div_le_iff₀ h1m4p).mp hz_ge_rat |>.trans_eq (mul_comm _ _)
          have hb_super : z * b' z < b z ^ 2 - z ^ 2 := by
            have hident : b z ^ 2 - z ^ 2 - z * b' z =
                z * ((1 - 4 * p) * z - (4 * p ^ 2 + 2 * p)) / (4 * (z + p) ^ 2) := by
              dsimp [b, b']
              field_simp [(by linarith : z + p ≠ 0)]
              ring
            have hnum : 0 < z * ((1 - 4 * p) * z - (4 * p ^ 2 + 2 * p)) :=
              mul_pos hz_pos (by linarith)
            have hden : 0 < 4 * (z + p) ^ 2 := by positivity
            linarith [div_pos hnum hden]
          have hfz_pos : 0 < f z := hf_pos z hz_pos
          have hsum_gt : z < besselKLogDeriv 0 z + b z := by
            have hb_gt : z < b z := by
              dsimp [b]
              linarith [show 0 < z / (2 * (z + p)) by positivity]
            linarith [hfz_pos]
          have hxf' : z * f z < z * f' z := by
            have h1 : z * f' z = besselKLogDeriv 0 z ^ 2 - z ^ 2 - z * b' z := by
              dsimp [f']
              field_simp [hz_pos.ne']
            have h2 : (besselKLogDeriv 0 z + b z) * f z = besselKLogDeriv 0 z ^ 2 - b z ^ 2 := by
              dsimp [f]
              ring
            nlinarith [mul_lt_mul_of_pos_right hsum_gt hfz_pos]
          have hf_lt_f' : f z < f' z := lt_of_mul_lt_mul_left hxf' hz_pos.le
          have hd : HasDerivAt g (exp (-z) * (f' z - f z)) z :=
            ((hasDerivAt_neg z).exp.mul (hf_deriv z hz_pos)).congr_deriv (by ring)
          rw [hd.deriv]
          exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr hf_lt_f'.le)
      obtain ⟨C, _, hC⟩ := exists_besselKLogDeriv_le_mul 0
      let M : ℝ := max C 1
      have hM : 0 < M := zero_lt_one.trans_le (le_max_right C 1)
      have hfx₀ : 0 < f x₀ := hf_pos x₀ hx₀_pos
      let u : ℝ := max (2 * x₀) (4 * M / f x₀ + 1)
      have hu_pos : 0 < u := (by positivity : 0 < 2 * x₀).trans_le (le_max_left _ _)
      let z : ℝ := x₀ + u
      have hz_ge : x₀ ≤ z := by dsimp [z]; linarith
      have hgz : g x₀ ≤ g z := hg_mono (le_rfl : x₀ ∈ Ici x₀) hz_ge hz_ge
      have hexp_z : f x₀ * exp u ≤ f z := by
        dsimp [g, z] at hgz
        have hmul := mul_le_mul_of_nonneg_left hgz (exp_pos z).le
        have h1 : exp z * (exp (-x₀) * f x₀) = f x₀ * exp u := by
          dsimp [z]
          rw [← mul_assoc, ← exp_add, show x₀ + u + -x₀ = u by ring, mul_comm]
        have h2 : exp z * (exp (-z) * f z) = f z := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
        linarith
      have hu_sq : u ^ 2 / 2 ≤ exp u := by
        simpa [Nat.factorial] using pow_div_factorial_le_exp u hu_pos.le 2
      have hfz_ub : f z ≤ 2 * M * u := by
        have hfz_le : f z ≤ besselKLogDeriv 0 z := by
          dsimp [f, b]
          linarith [show 0 ≤ z + z / (2 * (z + p)) by positivity]
        calc f z ≤ C * z := hfz_le.trans (hC z (hx₀_ge1.trans hz_ge))
          _ ≤ M * z := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
          _ ≤ 2 * M * u := by dsimp [z]; nlinarith [le_max_left (2 * x₀) (4 * M / f x₀ + 1)]
      have hu_gt : 4 * M / f x₀ < u := by linarith [le_max_right (2 * x₀) (4 * M / f x₀ + 1)]
      have hfz_lb : 2 * M * u < f x₀ * (u ^ 2 / 2) := by
        nlinarith [(div_lt_iff₀ hfx₀).mp hu_gt]
      linarith [mul_le_mul_of_nonneg_left hu_sq hfx₀.le]
    exact ⟨hp4, hq0⟩
  · rintro ⟨hp4, rfl⟩ x hx
    refine ⟨?_, by simpa using besselK_one_div_zero_lt_one_add_inv_two_mul hx⟩
    calc 1 + 1 / (2 * (x + p)) ≤ 1 + 1 / (2 * (x + 1 / 4)) := by
          gcongr
      _ < besselK 1 x / besselK 0 x :=
          one_add_inv_two_mul_add_one_fourth_lt_besselK_one_div_zero hx

end Real

end
