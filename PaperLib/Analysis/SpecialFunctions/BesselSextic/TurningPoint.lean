module

public import PaperLib.Analysis.SpecialFunctions.BesselSextic.PointwiseBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Turning-Point Decay, Uniform `O(n^{-1/3})` Bounds, and Weber–Schafheitlin Integral

This module establishes Riccati comparison decay below the turning point, refined Poisson-integral
phase bounds across the Airy transition layer, global `O(n^{-1/3})` amplitude bounds, and the exact
Weber–Schafheitlin integral for integer-order Bessel functions `Real.besselJ` under standard Lean
axioms:

1. **Positivity and Riccati exponential decay below the turning point**
   (`Real.besselJ_natCast_pos_le_self`, `Real.besselJ_riccati_ge_sqrt`,
   `Real.besselJ_natCast_le_exp_sub_turning`, `Real.besselJ_mul_le_of_sq_add_sq_eq_one`):
   `0 < J_n(r)` on `(0, n]`, `√(n^2 - x^2) ≤ x J_n'(x) / J_n(x)` on `(0, n)`, fractional-power
   decay `J_n(r) ≤ J_n(n) exp(-(2 / (3 √n)) (n - r)^{3/2})`, and exact Carlini–Meissel decay
   `J_n(p n) ≤ J_n(n) ((p / (1 + q)) exp q)^n` when `p^2 + q^2 = 1`.
2. **Turning-point, transition-layer, and global `O(n^{-1/3})` bounds**
   (`Real.besselJ_natCast_self_le_sixty_div_hundred`, `Real.besselJ_natCast_self_le`,
   `Real.abs_besselJ_natCast_le_of_le_add_quarter`, `Real.abs_besselJ_natCast_le_of_le_add_half`,
   `Real.abs_besselJ_natCast_le_rpow_neg_third`): `J_n(n) ≤ (60 / 100) n^{-1/3}` for `n ≥ 8`,
   transition-layer bounds on `[0, n + (1/4) n^{1/3}]` and `[0, n + (1/2) n^{1/3}]`, and global
   `|J_n(r)| ≤ (85 / 100) n^{-1/3}` for `n ≥ 20`.
3. **Weber–Schafheitlin integral** (`Real.integrableOn_besselJ_sq_div`,
   `Real.integral_Ioi_besselJ_sq_div`): `∫_0^∞ J_n(r)^2 / r dr = 1 / (2 n)` for `n ≥ 1`.

## Main declarations

* `Real.besselJ_natCast_pos_le_self`, `Real.besselJ_riccati_ge_sqrt`,
  `Real.besselJ_natCast_le_exp_sub_turning`, `Real.besselJ_mul_le_of_sq_add_sq_eq_one`.
* `Real.besselJ_natCast_self_le_sixty_div_hundred`, `Real.besselJ_natCast_self_le`,
  `Real.abs_besselJ_natCast_le_of_le_add_quarter`, `Real.abs_besselJ_natCast_le_of_le_add_half`,
  `Real.abs_besselJ_natCast_le_rpow_neg_third`.
* `Real.besselJ_sq_neg_int`, `Real.besselJ_sq_eq_natAbs`,
  `Real.exists_abs_besselJ_int_le_rpow_neg_half`, `Real.integrableOn_besselJ_sq_div`,
  `Real.integral_Ioi_besselJ_sq_div`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Exponential decay below the turning point -/

/-- Strict positivity of `J_n(x)` on `(0, n]` for `1 ≤ n`. -/
theorem besselJ_natCast_pos_le_self {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hxn : x ≤ (n : ℝ)) : 0 < besselJ (n : ℝ) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx0 (hxn.trans_lt ?_)
  rw [besselJOrderZero_natCast]
  refine (?_ : (n : ℝ) < √((((1 : ℕ) : ℝ) - 1 / 4) ^ 2 + (n : ℝ) ^ 2)).trans_le
    (sqrt_sub_quarter_sq_add_sq_le_besselJNatZero n (m := 1) le_rfl)
  rw [← sqrt_sq hn_pos.le]; exact sqrt_lt_sqrt (sq_nonneg _) (by norm_num)

/-- Riccati logarithmic-derivative lower bound below the turning point: for `1 ≤ n` and
`0 < x < n`, `√(n^2 - x^2) ≤ x J_n'(x) / J_n(x)`. -/
theorem besselJ_riccati_ge_sqrt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hxn : x < (n : ℝ)) :
    √((n : ℝ) ^ 2 - x ^ 2) ≤ x * deriv (besselJ (n : ℝ)) x / besselJ (n : ℝ) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let g : ℝ → ℝ := fun y ↦ y * deriv (besselJ (n : ℝ)) y / besselJ (n : ℝ) y
  let d : ℝ → ℝ := fun y ↦ g y - √((n : ℝ) ^ 2 - y ^ 2)
  have hd_deriv : ∀ {y : ℝ}, 0 < y → y < (n : ℝ) →
      HasDerivAt d (((n : ℝ) ^ 2 - y ^ 2 - g y ^ 2) / y + y / √((n : ℝ) ^ 2 - y ^ 2)) y :=
    fun {y} hy0 hyn ↦ by
      have hJy := (besselJ_natCast_pos_le_self hn hy0 hyn.le).ne'
      have hg : HasDerivAt g (((n : ℝ) ^ 2 - y ^ 2 - g y ^ 2) / y) y := by
        refine (((hasDerivAt_id' y).fun_mul
          (analyticAt_besselJ_natCast n y).deriv.differentiableAt.hasDerivAt).fun_div
          (analyticAt_besselJ_natCast n y).differentiableAt.hasDerivAt hJy).congr_deriv ?_
        have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) y; rw [Int.cast_natCast] at ho
        dsimp only [g]; field_simp [hy0.ne', hJy]; linear_combination besselJ (n : ℝ) y * ho
      have hsq : 0 < (n : ℝ) ^ 2 - y ^ 2 := by nlinarith
      have hs : HasDerivAt (fun z : ℝ ↦ √((n : ℝ) ^ 2 - z ^ 2))
          (-(y / √((n : ℝ) ^ 2 - y ^ 2))) y :=
        ((hasDerivAt_sqrt hsq.ne').comp y
          (by simpa using (hasDerivAt_pow 2 y).const_sub ((n : ℝ) ^ 2))).congr_deriv
          (by field_simp [(sqrt_pos.mpr hsq).ne'])
      exact (hg.fun_sub hs).congr_deriv (by ring)
  have hd_near0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < d y := by
    let φ : ℝ → ℝ := besselJReduced n
    have hφ0 : 0 < φ 0 := by dsimp only [φ]; rw [besselJReduced_zero]; positivity
    have hdφ0 : deriv φ 0 / φ 0 = -(1 / (4 * ((n : ℝ) + 1))) := by
      have hode := besselJReduced_ode n 0; simp only [mul_zero, zero_mul, zero_add] at hode
      field_simp [hφ0.ne', show (n : ℝ) + 1 ≠ 0 by positivity]; linarith
    have hc1 : ContinuousAt (fun y : ℝ ↦ 1 / ((n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2))) 0 :=
      continuousAt_const.div (continuousAt_const.add
        (continuous_sqrt.continuousAt.comp (by fun_prop))) (by simp [sqrt_sq hn_pos.le]; linarith)
    have hc2 : ContinuousAt (fun y : ℝ ↦ 2 * (deriv φ (y ^ 2) / φ (y ^ 2))) 0 :=
      continuousAt_const.mul (ContinuousAt.div
        (((continuous_iff_continuousAt.mpr fun w ↦
          (analyticAt_besselJReduced n w).deriv.continuousAt).comp (continuous_pow 2)).continuousAt)
        (((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousAt)
        (by simpa [φ] using hφ0.ne'))
    have hlim : Tendsto (fun y : ℝ ↦ 1 / ((n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2)) +
        2 * (deriv φ (y ^ 2) / φ (y ^ 2))) (𝓝[>] 0)
        (𝓝 (1 / (2 * (n : ℝ)) - 1 / (2 * ((n : ℝ) + 1)))) := by
      have h1 := hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [show 1 / ((n : ℝ) + √((n : ℝ) ^ 2 - (0 : ℝ) ^ 2)) = 1 / (2 * (n : ℝ)) by
        simp only [zero_pow two_ne_zero, sub_zero, sqrt_sq hn_pos.le]; ring] at h1
      have h2 := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [show 2 * (deriv φ ((0 : ℝ) ^ 2) / φ ((0 : ℝ) ^ 2)) = -(1 / (2 * ((n : ℝ) + 1))) by
        rw [zero_pow two_ne_zero, hdφ0]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        ring] at h2
      simpa [sub_eq_add_neg] using h1.add h2
    have hlim_pos : 0 < 1 / (2 * (n : ℝ)) - 1 / (2 * ((n : ℝ) + 1)) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hn_pos, hlim.eventually (Ioi_mem_nhds hlim_pos)] with y hy hq
    have hφy : φ (y ^ 2) ≠ 0 := fun h0 ↦ (besselJ_natCast_pos_le_self hn hy.1 hy.2.le).ne' (by
      dsimp only [φ] at h0; rw [besselJ_natCast_eq_pow_mul_besselJReduced, h0, mul_zero])
    have hd1 : HasDerivAt (fun z : ℝ ↦ (z / 2) ^ n) ((n : ℝ) * (y / 2) ^ (n - 1) * (1 / 2)) y :=
      (hasDerivAt_pow n (y / 2)).comp y (by simpa using (hasDerivAt_id' y).div_const 2)
    have hd2 : HasDerivAt (fun z : ℝ ↦ φ (z ^ 2)) (deriv φ (y ^ 2) * (2 * y)) y :=
      ((analyticAt_besselJReduced n (y ^ 2)).differentiableAt.hasDerivAt).comp
        (h := fun z : ℝ ↦ z ^ 2) y (by simpa using hasDerivAt_pow 2 y)
    have hdJ : deriv (besselJ (n : ℝ)) y = (n : ℝ) * (y / 2) ^ (n - 1) * (1 / 2) * φ (y ^ 2) +
        (y / 2) ^ n * (deriv φ (y ^ 2) * (2 * y)) := by
      rw [funext (besselJ_natCast_eq_pow_mul_besselJReduced n)]; exact (hd1.fun_mul hd2).deriv
    have hpow : (y / 2) ^ n = (y / 2) * (y / 2) ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp [pow_succ']
    have hy2 : (y / 2) ^ (n - 1) ≠ 0 := pow_ne_zero _ (half_pos hy.1).ne'
    have hg_eq : g y = (n : ℝ) + 2 * y ^ 2 * (deriv φ (y ^ 2) / φ (y ^ 2)) := by
      dsimp only [g]; rw [hdJ, besselJ_natCast_eq_pow_mul_besselJReduced, hpow]
      change y * _ / (_ * φ (y ^ 2)) = _; field_simp [hφy, hy2, hy.1.ne']
    have hsum : 0 < (n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2) := by
      linarith [sqrt_nonneg ((n : ℝ) ^ 2 - y ^ 2)]
    have hrat : (n : ℝ) - √((n : ℝ) ^ 2 - y ^ 2) = y ^ 2 / ((n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2)) := by
      rw [eq_div_iff hsum.ne', show ((n : ℝ) - √((n : ℝ) ^ 2 - y ^ 2)) *
        ((n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2)) = (n : ℝ) ^ 2 - (√((n : ℝ) ^ 2 - y ^ 2)) ^ 2 by ring,
        sq_sqrt (by nlinarith [hy.1, hy.2])]; ring
    rw [show d y = y ^ 2 * (1 / ((n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2)) +
        2 * (deriv φ (y ^ 2) / φ (y ^ 2))) by
      dsimp only [d]; rw [hg_eq, mul_add, mul_one_div, ← hrat]; ring]
    exact mul_pos (sq_pos_of_pos hy.1) hq
  suffices 0 ≤ d x from sub_nonneg.mp this
  by_contra! hneg
  have hex0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) x ∧ 0 < d y :=
    Filter.inter_mem (Ioo_mem_nhdsGT hx0) hd_near0
  obtain ⟨x₀, hx₀, hdx₀⟩ := hex0.exists
  let S : Set ℝ := {y ∈ Icc x₀ x | d y ≤ 0}
  have hd_cont : ContinuousOn d (Icc x₀ x) := fun y hy ↦
    (hd_deriv (hx₀.1.trans_le hy.1) (hy.2.trans_lt hxn)).continuousAt.continuousWithinAt
  set r₀ : ℝ := sInf S
  have hr₀_mem : r₀ ∈ S := (hd_cont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).csInf_mem ⟨x, ⟨hx₀.2.le, le_rfl⟩, hneg.le⟩ ⟨x₀, fun _ hy ↦ hy.1.1⟩
  have hr₀_gt : x₀ < r₀ := lt_of_le_of_ne hr₀_mem.1.1 fun h ↦ by
    rw [← h] at hr₀_mem; linarith [hr₀_mem.2]
  have hdr₀ : d r₀ = 0 := le_antisymm hr₀_mem.2 (ge_of_tendsto
    ((hd_deriv (hx₀.1.trans hr₀_gt) (hr₀_mem.1.2.trans_lt hxn)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT hr₀_gt] with y hy
      by_contra! hle
      exact hy.2.not_ge (csInf_le ⟨x₀, fun _ hz ↦ hz.1.1⟩
        ⟨⟨hy.1.le, hy.2.le.trans hr₀_mem.1.2⟩, hle.le⟩)))
  have hr₀_lt : r₀ < x := lt_of_le_of_ne hr₀_mem.1.2 fun h ↦ by rw [h] at hdr₀; linarith
  have hsq_r₀ : 0 < (n : ℝ) ^ 2 - r₀ ^ 2 := by
    have := hx₀.1.trans hr₀_gt; have := hr₀_lt.trans hxn; nlinarith
  have hderiv_pos : 0 < ((n : ℝ) ^ 2 - r₀ ^ 2 - g r₀ ^ 2) / r₀ + r₀ / √((n : ℝ) ^ 2 - r₀ ^ 2) := by
    rw [sub_eq_zero.mp hdr₀, sq_sqrt hsq_r₀.le, sub_self, zero_div, zero_add]
    exact div_pos (hx₀.1.trans hr₀_gt) (sqrt_pos.mpr hsq_r₀)
  have hsub : Iio r₀ ⊆ {r₀}ᶜ := fun _ (hy : _ < r₀) ↦ hy.ne
  have hev_lt : ∀ᶠ y in 𝓝[<] r₀, d y < 0 := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.mp
      (hd_deriv (hx₀.1.trans hr₀_gt) (hr₀_lt.trans hxn))).mono_left
      (nhdsWithin_mono r₀ hsub)).eventually (Ioi_mem_nhds hderiv_pos),
      self_mem_nhdsWithin] with y hy_slope (hy_lt : y < r₀)
    rw [slope_def_field, hdr₀, sub_zero] at hy_slope
    have hneg_den : y - r₀ < 0 := sub_neg.mpr hy_lt
    rw [show d y = (d y / (y - r₀)) * (y - r₀) by field_simp [hneg_den.ne]]
    exact mul_neg_of_pos_of_neg hy_slope hneg_den
  have hboth : ∀ᶠ y in 𝓝[<] r₀, y ∈ Ioo x₀ r₀ ∧ d y < 0 :=
    Filter.inter_mem (Ioo_mem_nhdsLT hr₀_gt) hev_lt
  obtain ⟨y, hy_ioo, hdy_neg⟩ := hboth.exists
  exact hy_ioo.2.not_ge (csInf_le ⟨x₀, fun _ hz ↦ hz.1.1⟩
    ⟨⟨hy_ioo.1.le, hy_ioo.2.le.trans hr₀_lt.le⟩, hdy_neg.le⟩)

/-- Positivity and Riccati exponential decay below the turning point: for `1 ≤ n` and
`0 < r ≤ n`, `0 < J_n(r)` and `J_n(r) ≤ J_n(n) exp(-(2 / (3 √n)) (n - r)^(3/2))`. -/
theorem besselJ_natCast_le_exp_sub_turning {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hrn : r ≤ (n : ℝ)) :
    0 < besselJ (n : ℝ) r ∧
      besselJ (n : ℝ) r ≤
        besselJ (n : ℝ) n * exp (-(2 / (3 * √(n : ℝ))) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨besselJ_natCast_pos_le_self hn hr0 hrn, ?_⟩
  rcases hrn.eq_or_lt with rfl | hr_lt
  · simp
  let F : ℝ → ℝ := fun x ↦
    log (besselJ (n : ℝ) x) + (2 / (3 * √(n : ℝ))) * ((n : ℝ) - x) ^ ((3 : ℝ) / 2)
  have hF_cont : ContinuousOn F (Icc r (n : ℝ)) := ContinuousOn.add
    (fun x hx ↦ ((analyticAt_besselJ_natCast n x).continuousAt.log
      (besselJ_natCast_pos_le_self hn (hr0.trans_le hx.1) hx.2).ne').continuousWithinAt)
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr (by norm_num)))
  have hF_deriv : ∀ x ∈ Ioo r (n : ℝ),
      HasDerivAt F (deriv (besselJ (n : ℝ)) x / besselJ (n : ℝ) x -
        √(((n : ℝ) - x) / (n : ℝ))) x := fun x hx ↦ by
    have hx0 : 0 < x := hr0.trans hx.1
    have hnx : 0 < (n : ℝ) - x := sub_pos.mpr hx.2
    have hpow : HasDerivAt (fun y : ℝ ↦ ((n : ℝ) - y) ^ ((3 : ℝ) / 2))
        (-((3 / 2 : ℝ) * √((n : ℝ) - x))) x :=
      ((hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hnx.ne')).comp x
        (by simpa using (hasDerivAt_id' x).const_sub (n : ℝ))).congr_deriv
        (by rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by ring, ← sqrt_eq_rpow]; ring)
    exact (((analyticAt_besselJ_natCast n x).differentiableAt.hasDerivAt.log
      (besselJ_natCast_pos_le_self hn hx0 hx.2.le).ne').fun_add
      (hpow.const_mul (2 / (3 * √(n : ℝ))))).congr_deriv
      (by rw [sqrt_div hnx.le]; field_simp [(sqrt_pos.mpr hn_pos).ne']; ring)
  have hF_mono : MonotoneOn F (Icc r (n : ℝ)) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc r (n : ℝ)) hF_cont
    (fun x hx ↦ (hF_deriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hr0.trans hx.1
      have hgx := div_le_div_of_nonneg_right (besselJ_riccati_ge_sqrt hn hx0 hx.2) hx0.le
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hx0.ne'] at hgx
      have hcmp : √(((n : ℝ) - x) / (n : ℝ)) ≤ √((n : ℝ) ^ 2 - x ^ 2) / x := by
        rw [show √((n : ℝ) ^ 2 - x ^ 2) / x = √(((n : ℝ) ^ 2 - x ^ 2) / x ^ 2) by
          rw [sqrt_div (by nlinarith [hx0, hx.2]), sqrt_sq hx0.le]]
        refine sqrt_le_sqrt ((div_le_div_iff₀ hn_pos (sq_pos_of_pos hx0)).mpr ?_)
        have : 0 ≤ ((n : ℝ) - x) * ((n : ℝ) ^ 2 + (n : ℝ) * x - x ^ 2) :=
          mul_nonneg (sub_nonneg.mpr hx.2.le) (by nlinarith [hx0, hx.2])
        linarith
      linarith
  have hFrn : F r ≤ F (n : ℝ) := hF_mono ⟨le_rfl, hr_lt.le⟩ ⟨hr_lt.le, le_rfl⟩ hr_lt.le
  dsimp only [F] at hFrn; rw [sub_self, zero_rpow (by norm_num), mul_zero, add_zero] at hFrn
  have hexp := exp_le_exp.mpr (show log (besselJ (n : ℝ) r) ≤
    log (besselJ (n : ℝ) n) + -(2 / (3 * √(n : ℝ))) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2) by linarith)
  rwa [exp_log (besselJ_natCast_pos_le_self hn hr0 hrn), exp_add,
    exp_log (besselJ_natCast_pos_le_self hn hn_pos le_rfl)] at hexp

/-- Carlini–Meissel exponential decay at `p * n` whenever `p > 0`, `q > 0`, and `p^2 + q^2 = 1`:
`J_n(p n) ≤ J_n(n) * ((p / (1 + q)) * exp q) ^ n` for all `1 ≤ n`. -/
theorem besselJ_mul_le_of_sq_add_sq_eq_one {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1) :
    besselJ (n : ℝ) (p * (n : ℝ)) ≤
      besselJ (n : ℝ) n * ((p / (1 + q)) * exp q) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_lt : p < 1 := by
    have : p ^ 2 < 1 ^ 2 := by nlinarith [sq_pos_of_pos hq]
    nlinarith
  set r₀ : ℝ := p * (n : ℝ)
  have hr₀_pos : 0 < r₀ := mul_pos hp hn_pos
  have hr₀_lt : r₀ < (n : ℝ) := by dsimp only [r₀]; nlinarith
  let Φ : ℝ → ℝ := fun x ↦
    √((n : ℝ) ^ 2 - x ^ 2) - (n : ℝ) * log (((n : ℝ) + √((n : ℝ) ^ 2 - x ^ 2)) / x)
  let F : ℝ → ℝ := fun x ↦ log (besselJ (n : ℝ) x) - Φ x
  have hF_cont : ContinuousOn F (Icc r₀ (n : ℝ)) := ContinuousOn.sub
    (fun x hx ↦ ((analyticAt_besselJ_natCast n x).continuousAt.log
      (besselJ_natCast_pos_le_self hn (hr₀_pos.trans_le hx.1) hx.2).ne').continuousWithinAt)
    ((continuous_sqrt.comp (by fun_prop)).continuousOn.sub (continuousOn_const.mul
      (ContinuousOn.log ((continuousOn_const.add
        (continuous_sqrt.comp (by fun_prop)).continuousOn).div continuousOn_id
        fun x hx ↦ (hr₀_pos.trans_le hx.1).ne') fun x hx ↦
        (div_pos (by linarith [sqrt_nonneg ((n : ℝ) ^ 2 - x ^ 2)])
          (hr₀_pos.trans_le hx.1)).ne')))
  have hF_deriv : ∀ x ∈ Ioo r₀ (n : ℝ),
      HasDerivAt F
        (deriv (besselJ (n : ℝ)) x / besselJ (n : ℝ) x - √((n : ℝ) ^ 2 - x ^ 2) / x) x :=
    fun x hx ↦ by
      have hx0 : 0 < x := hr₀_pos.trans hx.1
      have hsq : 0 < (n : ℝ) ^ 2 - x ^ 2 := by nlinarith [hx0, hx.2]
      have hrt : 0 < √((n : ℝ) ^ 2 - x ^ 2) := sqrt_pos.mpr hsq
      have hsum : 0 < (n : ℝ) + √((n : ℝ) ^ 2 - x ^ 2) := by linarith
      have hd_rt : HasDerivAt (fun y : ℝ ↦ √((n : ℝ) ^ 2 - y ^ 2))
          (-(x / √((n : ℝ) ^ 2 - x ^ 2))) x :=
        ((hasDerivAt_sqrt hsq.ne').comp x
          (by simpa using (hasDerivAt_pow 2 x).const_sub ((n : ℝ) ^ 2))).congr_deriv
          (by field_simp [hrt.ne'])
      have hd_q : HasDerivAt (fun y : ℝ ↦ ((n : ℝ) + √((n : ℝ) ^ 2 - y ^ 2)) / y)
          (-((n : ℝ) * ((n : ℝ) + √((n : ℝ) ^ 2 - x ^ 2)) /
            (x ^ 2 * √((n : ℝ) ^ 2 - x ^ 2)))) x := by
        refine ((hd_rt.const_add (n : ℝ)).fun_div (hasDerivAt_id' x) hx0.ne').congr_deriv ?_
        field_simp [hx0.ne', hrt.ne']
        calc -x ^ 2 - √((n : ℝ) ^ 2 - x ^ 2) * ((n : ℝ) + √((n : ℝ) ^ 2 - x ^ 2))
            = -x ^ 2 - (n : ℝ) * √((n : ℝ) ^ 2 - x ^ 2) - (√((n : ℝ) ^ 2 - x ^ 2)) ^ 2 := by ring
          _ = -((n : ℝ) * ((n : ℝ) + √((n : ℝ) ^ 2 - x ^ 2))) := by rw [sq_sqrt hsq.le]; ring
      have hd_Φ : HasDerivAt Φ (√((n : ℝ) ^ 2 - x ^ 2) / x) x :=
        (hd_rt.fun_sub ((hd_q.log (div_pos hsum hx0).ne').const_mul (n : ℝ))).congr_deriv
          (by field_simp [hx0.ne', hrt.ne', hsum.ne']; rw [sq_sqrt hsq.le]; ring)
      exact ((analyticAt_besselJ_natCast n x).differentiableAt.hasDerivAt.log
        (besselJ_natCast_pos_le_self hn hx0 hx.2.le).ne').fun_sub hd_Φ
  have hF_mono : MonotoneOn F (Icc r₀ (n : ℝ)) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc r₀ (n : ℝ)) hF_cont
    (fun x hx ↦ (hF_deriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; have hx0 : 0 < x := hr₀_pos.trans hx.1
      have hdg := div_le_div_of_nonneg_right (besselJ_riccati_ge_sqrt hn hx0 hx.2) hx0.le
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hx0.ne'] at hdg; linarith
  have hFrn : F r₀ ≤ F (n : ℝ) := hF_mono ⟨le_rfl, hr₀_lt.le⟩ ⟨hr₀_lt.le, le_rfl⟩ hr₀_lt.le
  have hΦn : Φ (n : ℝ) = 0 := by
    dsimp [Φ]; rw [sub_self, sqrt_zero, add_zero, div_self hn_pos.ne', log_one, mul_zero, sub_zero]
  have hΦr₀ : Φ r₀ = (q - log ((1 + q) / p)) * (n : ℝ) := by
    have hrt : √((n : ℝ) ^ 2 - r₀ ^ 2) = q * (n : ℝ) := by
      dsimp only [r₀]
      rw [show (n : ℝ) ^ 2 - (p * (n : ℝ)) ^ 2 = (q * (n : ℝ)) ^ 2 by
        linear_combination -(n : ℝ) ^ 2 * hpq, sqrt_sq (by positivity)]
    have hquot : ((n : ℝ) + q * (n : ℝ)) / r₀ = (1 + q) / p := by
      dsimp only [r₀]; field_simp [hn_pos.ne', hp.ne']
    dsimp only [Φ]; rw [hrt, hquot]; ring
  dsimp only [F] at hFrn; rw [hΦn, sub_zero, hΦr₀] at hFrn
  have hexp := exp_le_exp.mpr (by linarith :
    log (besselJ (n : ℝ) r₀) ≤ log (besselJ (n : ℝ) n) + (q - log ((1 + q) / p)) * (n : ℝ))
  rw [exp_log (besselJ_natCast_pos_le_self hn hr₀_pos hr₀_lt.le), exp_add,
    exp_log (besselJ_natCast_pos_le_self hn hn_pos le_rfl),
    show exp ((q - log ((1 + q) / p)) * (n : ℝ)) = ((p / (1 + q)) * exp q) ^ n by
      rw [show (q - log ((1 + q) / p)) * (n : ℝ) = (n : ℝ) * (q - log ((1 + q) / p)) by ring,
        exp_natCast_mul, sub_eq_add_neg, exp_add, exp_neg, exp_log (by positivity), inv_div,
        mul_comm]] at hexp
  exact hexp

/-! ### Uniform `O(n^{-1/3})` and transition-layer Poisson phase bounds -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x) (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  rw [← h0]; exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx)) self_mem_Ici ht ht

private lemma sin_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ sin t ∧ sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 ∧
      cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f' := fun y ↦ 1 - cos y) (by simp)
      (fun y _ ↦ (hasDerivAt_id' y).sub (hasDerivAt_sin y)) (fun y _ ↦ by linarith [cos_le_one y])
      hx
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 - 1 + cos x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f' := fun y ↦ y - sin y) (by simp) (fun y _ ↦
      ((((hasDerivAt_pow 2 y).div_const 2).sub_const 1).add (hasDerivAt_cos y)).congr_deriv
      (by ring)) h1 hx
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 3 / 6 - x + sin x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f' := fun y ↦ y ^ 2 / 2 - 1 + cos y) (by simp) (fun y _ ↦
      ((((hasDerivAt_pow 3 y).div_const 6).sub (hasDerivAt_id' y)).add
      (hasDerivAt_sin y)).congr_deriv (by ring)) h2 hx
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f' := fun y ↦ y ^ 3 / 6 - y + sin y) (by simp) (fun y _ ↦
      (((((hasDerivAt_pow 4 y).div_const 24).sub ((hasDerivAt_pow 2 y).div_const 2)).add_const
      1).sub (hasDerivAt_cos y)).congr_deriv (by ring)) h3 hx
  have h5 := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ x ^ 5 / 120 - x ^ 3 / 6 + x - sin x)
    (f' := fun y ↦ y ^ 4 / 24 - y ^ 2 / 2 + 1 - cos y) (by simp) (fun y _ ↦
      (((((hasDerivAt_pow 5 y).div_const 120).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      (hasDerivAt_id' y)).sub (hasDerivAt_sin y)).congr_deriv (by ring)) h4 ht
  exact ⟨by linarith [h3 t ht], by linarith, by linarith [h4 t ht]⟩

private lemma cos_le_one_sub_sq_of_abs_le_pi_div_two {x : ℝ} (hx : |x| ≤ π / 2) :
    cos x ≤ 1 - (39 / 100 : ℝ) * x ^ 2 := by
  have hc := (sin_taylor_bounds (abs_nonneg x)).2.2
  rw [cos_abs, sq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at hc
  have hx2 : x ^ 2 ≤ (3.1416 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) (hx.trans (by linarith [pi_lt_d4])) 2
  nlinarith [sq_nonneg x]

private lemma phase_le_max_of_monotone_deriv {n : ℕ} {r b t : ℝ} (hr : 0 ≤ r) (hb : b ≤ π)
    (ht0 : 0 ≤ t) (htb : t ≤ b) :
    (n : ℝ) * t - r * sin t ≤ max 0 ((n : ℝ) * b - r * sin b) := by
  let φ : ℝ → ℝ := fun u ↦ (n : ℝ) * u - r * sin u
  let φ' : ℝ → ℝ := fun u ↦ (n : ℝ) - r * cos u
  have hφ_d : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦
    (((hasDerivAt_id' u).const_mul (n : ℝ)).sub ((hasDerivAt_sin u).const_mul r)).congr_deriv
      (by dsimp only [φ']; ring)
  have hφ'_d : ∀ u : ℝ, HasDerivAt φ' (r * sin u) u := fun u ↦
    (((hasDerivAt_cos u).const_mul r).const_sub (n : ℝ)).congr_deriv (by ring)
  have hφ'_mono : MonotoneOn φ' (Icc 0 π) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π)
    (fun u _ ↦ (hφ'_d u).continuousAt.continuousWithinAt) (fun u _ ↦ (hφ'_d u).hasDerivWithinAt)
    fun u hu ↦ mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (interior_subset hu).1
      (interior_subset hu).2)
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  rcases htb.eq_or_lt with rfl | ht_lt
  · exact le_max_right _ _
  by_contra! hgt
  obtain ⟨e, he_mem, he_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos (by fun_prop)
    fun u _ ↦ hφ_d u
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht_lt (by fun_prop)
    fun u _ ↦ hφ_d u
  have he_pos : 0 < φ' e := by
    rw [he_eq]; simp only [φ, mul_zero, sin_zero, sub_zero]
    exact div_pos (lt_of_le_of_lt (le_max_left _ _) hgt) ht_pos
  have hd_neg : φ' d < 0 := by
    rw [hd_eq]; exact div_neg_of_neg_of_pos
      (sub_neg.mpr (lt_of_le_of_lt (le_max_right _ _) hgt)) (sub_pos.mpr ht_lt)
  linarith [hφ'_mono ⟨he_mem.1.le, (he_mem.2.trans ht_lt).le.trans hb⟩
    ⟨(ht_pos.trans hd_mem.1).le, hd_mem.2.le.trans hb⟩ (he_mem.2.le.trans hd_mem.1.le)]

private lemma integral_phase_tail_nonpos {n : ℕ} {r t₁ : ℝ} (hr : 0 ≤ r) (ht₁0 : 0 < t₁)
    (ht₁pi : t₁ < π) (ht₁_eq : (n : ℝ) * t₁ - r * sin t₁ = π / 2) :
    ∫ t in t₁..π, cos ((n : ℝ) * t - r * sin t) ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ (n : ℝ) * t - r * sin t
  let φ' : ℝ → ℝ := fun t ↦ (n : ℝ) - r * cos t
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (((hasDerivAt_id' t).const_mul (n : ℝ)).sub ((hasDerivAt_sin t).const_mul r)).congr_deriv
      (by dsimp only [φ']; ring)
  have hφ'_d : ∀ t : ℝ, HasDerivAt φ' (r * sin t) t := fun t ↦
    (((hasDerivAt_cos t).const_mul r).const_sub (n : ℝ)).congr_deriv (by ring)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht₁0 (by fun_prop)
    (fun t _ ↦ hφ_d t)
  have hφ'c_pos : 0 < φ' c := by
    rw [hc_eq]; dsimp only [φ]
    rw [ht₁_eq, mul_zero, sin_zero, mul_zero, sub_zero, sub_zero, sub_zero]; positivity
  have hφ'_mono : MonotoneOn φ' (Icc 0 π) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π)
    (fun t _ ↦ (hφ'_d t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ'_d t).hasDerivWithinAt)
    fun t ht ↦ mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (interior_subset ht).1
      (interior_subset ht).2)
  have hφ'_pos : ∀ t ∈ Icc t₁ π, 0 < φ' t := fun t ht ↦
    hφ'c_pos.trans_le (hφ'_mono ⟨hc_mem.1.le, hc_mem.2.le.trans ht₁pi.le⟩
      ⟨ht₁0.le.trans ht.1, ht.2⟩ (hc_mem.2.le.trans ht.1))
  let G : ℝ → ℝ := fun t ↦ (sin (φ t) - 1) / φ' t
  let g : ℝ → ℝ := fun t ↦ cos (φ t) + (1 - sin (φ t)) * (r * sin t) / φ' t ^ 2
  have hG_d : ∀ t ∈ uIcc t₁ π, HasDerivAt G (g t) t := fun t ht ↦ by
    rw [uIcc_of_le ht₁pi.le] at ht; have hpos := hφ'_pos t ht
    exact ((((hasDerivAt_sin (φ t)).comp t (hφ_d t)).sub_const 1).fun_div (hφ'_d t)
      hpos.ne').congr_deriv (by dsimp only [Function.comp_def, g]; field_simp [hpos.ne']; ring)
  have hg_cont : ContinuousOn g (Icc t₁ π) :=
    (by fun_prop : Continuous fun t ↦ cos (φ t)).continuousOn.add
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ pow_ne_zero 2 (hφ'_pos t ht).ne')
  have hmono : ∫ t in t₁..π, cos (φ t) ≤ ∫ t in t₁..π, g t :=
    intervalIntegral.integral_mono_on ht₁pi.le
      ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable_of_Icc ht₁pi.le) fun t ht ↦ by
      have : 0 ≤ 1 - sin (φ t) := by linarith [sin_le_one (φ t)]
      have : 0 ≤ r * sin t := mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi
        (ht₁0.le.trans ht.1) ht.2)
      have : 0 ≤ (1 - sin (φ t)) * (r * sin t) / φ' t ^ 2 := by positivity
      dsimp only [g]; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d
    (hg_cont.intervalIntegrable_of_Icc ht₁pi.le)
  have hG_t₁ : G t₁ = 0 := by dsimp only [G, φ]; rw [ht₁_eq, sin_pi_div_two, sub_self, zero_div]
  have hG_pi : G π ≤ 0 := by
    dsimp only [G, φ]; rw [sin_pi, mul_zero, sub_zero, sin_nat_mul_pi, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (hφ'_pos π ⟨ht₁pi.le, le_rfl⟩).le
  linarith

private lemma besselJ_natCast_le_of_phase_quad {n : ℕ} {r t_a t₀ k₃ δ : ℝ} (hr : 0 ≤ r)
    (hta0 : 0 ≤ t_a) (hta_le : t_a ≤ t₀) (ht₀0 : 0 < t₀) (ht₀pi : t₀ < π) (hk₃ : 0 < k₃)
    (hqa : δ ≤ k₃ * t_a ^ 2)
    (hq_le : ∀ t ∈ Icc t_a t₀, k₃ * t ^ 3 - δ * t ≤ (n : ℝ) * t - r * sin t)
    (hq_top : π / 2 ≤ k₃ * t₀ ^ 3 - δ * t₀)
    (hq_unit : (39 / 100 : ℝ) * (k₃ * t₀ ^ 3 - δ * t₀) ^ 2 ≤ 1) :
    let H : ℝ → ℝ := fun s ↦
      s - (39 / 100 : ℝ) * (k₃ ^ 2 * s ^ 7 / 7 - 2 * k₃ * δ * s ^ 5 / 5 + δ ^ 2 * s ^ 3 / 3)
    besselJ (n : ℝ) r ≤ (t_a + H t₀ - H t_a) / π := by
  intro H
  let φ : ℝ → ℝ := fun t ↦ (n : ℝ) * t - r * sin t
  let q : ℝ → ℝ := fun t ↦ k₃ * t ^ 3 - δ * t
  let w : ℝ → ℝ := fun t ↦ 1 - (39 / 100 : ℝ) * q t ^ 2
  have hJ : besselJ (n : ℝ) r = π⁻¹ * ∫ t in (0 : ℝ)..π, cos (φ t) := by
    have h := besselJ_int_eq_integral (n : ℤ) r; rw [Int.cast_natCast] at h; rw [h]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ]; rw [← cos_neg]; congr 1; ring
  have hφ_cont : Continuous φ := by fun_prop
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc ht₀0.le hφ_cont.continuousOn
    ⟨by dsimp only [φ]; rw [mul_zero, sin_zero, mul_zero, sub_zero]; positivity,
      hq_top.trans (hq_le t₀ ⟨hta_le, le_rfl⟩)⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦ by
    rw [← h] at ht₁_eq; simp [φ] at ht₁_eq; linarith [pi_pos]
  have ht₁_pi : t₁ < π := ht₁_mem.2.trans_lt ht₀pi
  have htail := integral_phase_tail_nonpos hr ht₁_pos ht₁_pi ht₁_eq
  have hq_bounds : ∀ t ∈ Icc t_a t₀, 0 ≤ q t ∧ q t ≤ q t₀ := fun t ht ↦ by
    have ht0 : 0 ≤ t := hta0.trans ht.1
    have h1 : δ ≤ k₃ * t ^ 2 := hqa.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hta0 ht.1 2) hk₃.le)
    have hnn : 0 ≤ q t := by
      dsimp only [q]; rw [show k₃ * t ^ 3 - δ * t = t * (k₃ * t ^ 2 - δ) by ring]
      exact mul_nonneg ht0 (sub_nonneg.mpr h1)
    have hdiff : q t₀ - q t = (t₀ - t) * (k₃ * (t₀ ^ 2 + t₀ * t + t ^ 2) - δ) := by
      dsimp only [q]; ring
    refine ⟨hnn, sub_nonneg.mp ?_⟩
    rw [hdiff]
    refine mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (h1.trans ?_))
    exact mul_le_mul_of_nonneg_left (by nlinarith [ht0, ht.2]) hk₃.le
  have hw_nn : ∀ t ∈ Icc t_a t₀, 0 ≤ w t := fun t ht ↦ by
    have ⟨h1, h2⟩ := hq_bounds t ht
    have hsq := pow_le_pow_left₀ h1 h2 2
    dsimp only [w]; linarith
  have hhead : ∫ t in (0 : ℝ)..t₁, cos (φ t) ≤ t_a + ∫ t in t_a..t₀, w t := by
    by_cases hle : t₁ ≤ t_a
    · have hm : ∫ t in (0 : ℝ)..t₁, cos (φ t) ≤ ∫ _ in (0 : ℝ)..t₁, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht₁_pos.le
          ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t _ ↦ cos_le_one _
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hm
      have h2 : 0 ≤ ∫ t in t_a..t₀, w t :=
        intervalIntegral.integral_nonneg hta_le fun t ht ↦ hw_nn t ht
      linarith
    · push Not at hle
      have hi1 : ∫ t in (0 : ℝ)..t_a, cos (φ t) ≤ ∫ _ in (0 : ℝ)..t_a, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hta0
          ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t _ ↦ cos_le_one _
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hi1
      have hi2 : ∫ t in t_a..t₁, cos (φ t) ≤ ∫ t in t_a..t₁, w t :=
        intervalIntegral.integral_mono_on hle.le
          ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable _ _)
          ((by fun_prop : Continuous w).intervalIntegrable _ _) fun t ht ↦ by
          have ht_sub : t ∈ Icc t_a t₀ := ⟨ht.1, ht.2.trans ht₁_mem.2⟩
          have hq_nn := (hq_bounds t ht_sub).1
          have hφ_lo : 0 ≤ φ t := hq_nn.trans (hq_le t ht_sub)
          have hφ_hi : φ t ≤ π / 2 := (phase_le_max_of_monotone_deriv hr ht₁_pi.le
            (hta0.trans ht.1) ht.2).trans_eq
            (by change max 0 (φ t₁) = π / 2; rw [ht₁_eq, max_eq_right (by positivity)])
          have hcos := cos_le_one_sub_sq_of_abs_le_pi_div_two (x := φ t)
            (by rw [abs_of_nonneg hφ_lo]; exact hφ_hi)
          have hsq := pow_le_pow_left₀ hq_nn (hq_le t ht_sub) 2
          dsimp only [w]; linarith
      have hi3 : 0 ≤ ∫ t in t₁..t₀, w t := intervalIntegral.integral_nonneg ht₁_mem.2
        fun t ht ↦ hw_nn t ⟨hle.le.trans ht.1, ht.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable 0 t_a)
          ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable t_a t₁),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous w).intervalIntegrable t_a t₁)
          ((by fun_prop : Continuous w).intervalIntegrable t₁ t₀)]
      linarith
  have hH_ftc : ∫ t in t_a..t₀, w t = H t₀ - H t_a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
      refine ((hasDerivAt_id' s).sub ((((((hasDerivAt_pow 7 s).const_mul (k₃ ^ 2)).div_const 7
        ).sub (((hasDerivAt_pow 5 s).const_mul (2 * k₃ * δ)).div_const 5)).add
        (((hasDerivAt_pow 3 s).const_mul (δ ^ 2)).div_const 3)).const_mul (39 / 100))
        ).congr_deriv ?_
      dsimp only [w, q]; ring) ((by fun_prop : Continuous w).intervalIntegrable t_a t₀)
  rw [hJ, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable 0 t₁)
      ((by fun_prop : Continuous fun t ↦ cos (φ t)).intervalIntegrable t₁ π), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr pi_pos.le)

/-- Sharpened turning-point upper bound: for `8 ≤ n`,
`J_n(n) ≤ (60 / 100) * n ^ (-1 / 3)`. -/
theorem besselJ_natCast_self_le_sixty_div_hundred {n : ℕ} (hn : 8 ≤ n) :
    besselJ (n : ℝ) n ≤ (60 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set s₀ : ℝ := 54 / 25
  set κ : ℝ := 11771 / 75000
  set ε : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hε_pos : 0 < ε := rpow_pos_of_pos hn_pos _
  have hε_cube : ε ^ 3 = ((n : ℝ))⁻¹ := by
    dsimp only [ε]; rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
    exact rpow_neg_one _
  have hε_le : ε ≤ 1 / 2 := by
    by_contra! hgt
    have h3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
    rw [hε_cube] at h3
    have := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < (1 / 2) ^ 3) hn_pos).mp h3
    linarith
  set t₀ : ℝ := s₀ * ε
  have ht₀_le : t₀ ≤ 27 / 25 := by dsimp only [t₀, s₀]; linarith
  have hmain := besselJ_natCast_le_of_phase_quad (n := n) (r := (n : ℝ)) (t_a := 0) (t₀ := t₀)
    (k₃ := κ * (n : ℝ)) (δ := 0) hn_pos.le le_rfl (by positivity) (by positivity)
    (ht₀_le.trans_lt (by linarith [pi_gt_three])) (by dsimp [κ]; positivity) (by simp)
    (fun t ht ↦ by
      rw [zero_mul, sub_zero]
      have ht_hi : t ≤ 27 / 25 := ht.2.trans ht₀_le
      have ht2 : t ^ 2 ≤ (27 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 ht_hi 2
      have hsin := (sin_taylor_bounds ht.1).2.1
      have hsub : κ * t ^ 3 ≤ t - sin t := by
        have ht5 : t ^ 5 ≤ (27 / 25 : ℝ) ^ 2 * t ^ 3 := by
          rw [show t ^ 5 = t ^ 2 * t ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right ht2 (pow_nonneg ht.1 3)
        dsimp only [κ]; linarith
      have := mul_le_mul_of_nonneg_left hsub hn_pos.le
      linarith)
    (by
      rw [zero_mul, sub_zero, show κ * (n : ℝ) * t₀ ^ 3 = κ * s₀ ^ 3 by
        dsimp only [t₀]; rw [mul_pow, hε_cube]; field_simp [hn_pos.ne']]
      dsimp only [κ, s₀]; linarith [pi_lt_d4])
    (by
      rw [zero_mul, sub_zero, show κ * (n : ℝ) * t₀ ^ 3 = κ * s₀ ^ 3 by
        dsimp only [t₀]; rw [mul_pow, hε_cube]; field_simp [hn_pos.ne']]
      dsimp only [κ, s₀]; norm_num)
  refine hmain.trans ?_
  have hp7 : (κ * (n : ℝ)) ^ 2 * t₀ ^ 7 = κ ^ 2 * s₀ ^ 7 * ε := by
    dsimp only [t₀]
    rw [mul_pow, mul_pow, show ε ^ 7 = (ε ^ 3) ^ 2 * ε by ring, hε_cube]
    field_simp [hn_pos.ne']
  simp only [zero_add, zero_pow (by omega : 7 ≠ 0), zero_pow (by omega : 5 ≠ 0),
    zero_pow (by omega : 3 ≠ 0), mul_zero, zero_div, sub_zero, add_zero, hp7]
  dsimp only [t₀, κ, s₀]
  rw [div_le_iff₀ pi_pos]
  have hpi : (60 / 100 : ℝ) * ε * 3.1415 ≤ (60 / 100 : ℝ) * ε * π :=
    mul_le_mul_of_nonneg_left pi_gt_d4.le (by positivity)
  linarith [hε_pos]

/-- Turning-point upper bound: for `n ≥ 20`, `J_n(n) ≤ (72 / 100) * n ^ (-1 / 3)`. -/
theorem besselJ_natCast_self_le {n : ℕ} (hn : 20 ≤ n) :
    besselJ (n : ℝ) n ≤ (72 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) :=
  (besselJ_natCast_self_le_sixty_div_hundred (by omega)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg (Nat.cast_nonneg n) _))

private lemma besselJ_natCast_pos_of_le_add_half {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    0 < besselJ (n : ℝ) r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine besselJ_pos_of_pos_of_lt_first_zero (by linarith) hr0 ?_
  rw [besselJOrderZero_natCast]; refine hr.trans_lt ?_
  set j₁ : ℝ := besselJNatZero n 1
  have hj₁_pos : 0 < j₁ := besselJNatZero_pos n le_rfl
  have hj₁_zero : besselJ (n : ℝ) j₁ = 0 := besselJ_besselJNatZero n le_rfl
  have hj₁_gt : (n : ℝ) < j₁ := by
    by_contra! hle
    exact (besselJ_natCast_pos_le_self hn hj₁_pos hle).ne' hj₁_zero
  by_contra! hle
  let u : ℝ → ℝ := fun y ↦ √y * besselJ (n : ℝ) y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y
  set K : ℝ := (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let W : ℝ → ℝ := fun y ↦ u' y * cos (K * (y - (n : ℝ))) + K * u y * sin (K * (y - (n : ℝ)))
  have hW_d : ∀ y : ℝ, 0 < y → HasDerivAt W
      ((K ^ 2 - (1 - ((n : ℝ) ^ 2 - 1 / 4) / y ^ 2)) * u y * cos (K * (y - (n : ℝ)))) y :=
    fun y hy ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ K * (z - (n : ℝ))) K y := by
        simpa using ((hasDerivAt_id' y).sub_const (n : ℝ)).const_mul K
      exact (((hasDerivAt_deriv_sqrt_mul_besselJ_natCast n hy).fun_mul hlin.cos).fun_add
        (((hasDerivAt_sqrt_mul_besselJ_natCast n hy).const_mul K).fun_mul hlin.sin)).congr_deriv
        (by dsimp only [u, u']; ring)
  have hcos_nn : ∀ y ∈ Icc (n : ℝ) j₁, 0 ≤ cos (K * (y - (n : ℝ))) := fun y hy ↦ by
    have hprod : K * (y - (n : ℝ)) ≤ 3 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hy.2.trans hle)) hK_pos.le
      dsimp only [K] at h1 ⊢
      have hp : (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = 1 := by
        rw [← rpow_add hn_pos]; norm_num
      have hrew : (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) =
          (3 / 4 : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      linarith
    have hnn : 0 ≤ K * (y - (n : ℝ)) := mul_nonneg hK_pos.le (sub_nonneg.mpr hy.1)
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], hprod.trans (by linarith [pi_gt_three])⟩
  have hW_mono : MonotoneOn W (Icc (n : ℝ) j₁) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun y hy ↦ (hW_d y (hn_pos.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy ↦ by rw [interior_Icc] at hy; exact (hW_d y (hn_pos.trans hy.1)).hasDerivWithinAt)
    fun y hy ↦ by
      rw [interior_Icc] at hy
      have hy_pos : 0 < y := hn_pos.trans hy.1
      have hu_pos : 0 < u y := mul_pos (sqrt_pos.mpr hy_pos)
        (besselJ_pos_of_pos_of_lt_first_zero (by linarith) hy_pos
          (by rw [besselJOrderZero_natCast]; exact hy.2))
      have hω_le : 1 - ((n : ℝ) ^ 2 - 1 / 4) / y ^ 2 ≤ K ^ 2 := by
        rw [show 1 - ((n : ℝ) ^ 2 - 1 / 4) / y ^ 2 = (y ^ 2 - (n : ℝ) ^ 2 + 1 / 4) / y ^ 2 by
          field_simp [hy_pos.ne']; ring, div_le_iff₀ (sq_pos_of_pos hy_pos)]
        have hcbrt_le : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) :=
          (rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (rpow_one _)
        have hy_hi : y ≤ (3 / 2 : ℝ) * (n : ℝ) := by linarith [hy.2.le.trans hle]
        have hdiff : y ^ 2 - (n : ℝ) ^ 2 ≤ (5 / 4 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
          have hm := mul_le_mul (show y - (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) by
            linarith [hy.2.le.trans hle]) (show y + (n : ℝ) ≤ (5 / 2 : ℝ) * (n : ℝ) by linarith)
            (by positivity) (by positivity)
          have hp : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
            nth_rw 2 [← rpow_one (n : ℝ)]; rw [← rpow_add hn_pos]; norm_num
          linarith [show ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) * ((5 / 2 : ℝ) * (n : ℝ)) =
            (5 / 4 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ)) by ring]
        have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
          have := one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 4 / 3); linarith
        have hK2 : K ^ 2 * (n : ℝ) ^ 2 = (9 / 4 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
          dsimp only [K]
          rw [mul_pow, mul_assoc, ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le,
            ← rpow_natCast (n : ℝ), ← rpow_add hn_pos]; norm_num
        have hny : K ^ 2 * (n : ℝ) ^ 2 ≤ K ^ 2 * y ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn_pos.le hy.1.le 2) (sq_nonneg K)
        linarith [rpow_nonneg hn_pos.le ((4 : ℝ) / 3)]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hω_le) hu_pos.le)
        (hcos_nn y ⟨hy.1.le, hy.2.le⟩)
  have hdJn_nn : 0 ≤ deriv (besselJ (n : ℝ)) (n : ℝ) :=
    ge_of_tendsto ((analyticAt_besselJ_natCast n (n : ℝ)).deriv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT hn_pos] with y hy
      have hric := besselJ_riccati_ge_sqrt hn hy.1 hy.2
      have hpos := besselJ_natCast_pos_le_self hn hy.1 hy.2.le
      have hmul := (le_div_iff₀ hpos).mp ((sqrt_nonneg _).trans hric)
      exact nonneg_of_mul_nonneg_right (by linarith) hy.1)
  have hWn_pos : 0 < W (n : ℝ) := by
    dsimp only [W, u']
    rw [sub_self, mul_zero, cos_zero, sin_zero, mul_one, mul_zero, add_zero]
    have hJn := besselJ_natCast_pos_le_self hn hn_pos le_rfl
    have : 0 ≤ √(n : ℝ) * deriv (besselJ (n : ℝ)) (n : ℝ) := mul_nonneg (sqrt_nonneg _) hdJn_nn
    have : 0 < 1 / (2 * √(n : ℝ)) * besselJ (n : ℝ) (n : ℝ) := by positivity
    linarith
  have hu'j₁_le : u' j₁ ≤ 0 := by
    have hsub : Iio j₁ ⊆ {j₁}ᶜ := fun _ (hy : _ < j₁) ↦ hy.ne
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_sqrt_mul_besselJ_natCast n hj₁_pos)).mono_left (nhdsWithin_mono j₁ hsub)) ?_
    filter_upwards [Ioo_mem_nhdsLT hj₁_gt] with y hy
    rw [slope_def_field, hj₁_zero, mul_zero, sub_zero]
    have hu_pos : 0 < √y * besselJ (n : ℝ) y := mul_pos (sqrt_pos.mpr (hn_pos.trans hy.1))
      (besselJ_pos_of_pos_of_lt_first_zero (by linarith) (hn_pos.trans hy.1)
        (by rw [besselJOrderZero_natCast]; exact hy.2))
    exact div_nonpos_of_nonneg_of_nonpos hu_pos.le (sub_nonpos.mpr hy.2.le)
  have hWj₁_le : W j₁ ≤ 0 := by
    dsimp only [W, u]; rw [hj₁_zero, mul_zero, mul_zero, zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hu'j₁_le (hcos_nn j₁ ⟨hj₁_gt.le, le_rfl⟩)
  linarith [hW_mono ⟨le_rfl, hj₁_gt.le⟩ ⟨hj₁_gt.le, le_rfl⟩ hj₁_gt.le]

private lemma besselJ_natCast_le_transition {n : ℕ} (hn : 20 ≤ n) {r d s_a s₀ M : ℝ}
    (hnr : (n : ℝ) < r) (hr : r ≤ (n : ℝ) + d * (n : ℝ) ^ ((1 : ℝ) / 3))
    (hd0 : 0 < d) (hsa0 : 0 ≤ s_a) (hsa_le : s_a ≤ s₀) (hs₀0 : 0 < s₀) (hs₀_cube : s₀ ^ 3 < 20)
    (hM0 : 0 ≤ M) (hqa : d ≤ (19 / 120 : ℝ) * s_a ^ 2)
    (hq_top : (3.1416 / 2 : ℝ) ≤ (19 / 120 : ℝ) * s₀ ^ 3 - d * s₀)
    (hq_unit : (39 / 100 : ℝ) * ((19 / 120 : ℝ) * s₀ ^ 3 - d * s₀) ^ 2 ≤ 1)
    (hM : (s_a + (s₀ - (39 / 100 : ℝ) * ((19 / 120 : ℝ) ^ 2 * s₀ ^ 7 / 7 -
        2 * (19 / 120 : ℝ) * d * s₀ ^ 5 / 5 + d ^ 2 * s₀ ^ 3 / 3)) -
      (s_a - (39 / 100 : ℝ) * ((19 / 120 : ℝ) ^ 2 * s_a ^ 7 / 7 -
        2 * (19 / 120 : ℝ) * d * s_a ^ 5 / 5 + d ^ 2 * s_a ^ 3 / 3))) ≤ M * 3.1415) :
    besselJ (n : ℝ) r ≤ M * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set ε : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hε_pos : 0 < ε := rpow_pos_of_pos hn_pos _
  have hε_cube : ε ^ 3 = ((n : ℝ))⁻¹ := by
    dsimp only [ε]; rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num
    exact rpow_neg_one _
  have hn13_inv : (n : ℝ) ^ ((1 : ℝ) / 3) * ε = 1 := by
    dsimp only [ε]; rw [← rpow_add hn_pos]; norm_num
  set t_a : ℝ := s_a * ε
  set t₀ : ℝ := s₀ * ε
  have ht₀_lt1 : t₀ < 1 := by
    by_contra! h1; have h3 := one_le_pow₀ h1 (n := 3)
    dsimp only [t₀] at h3; rw [mul_pow, hε_cube, ← div_eq_mul_inv, one_le_div hn_pos] at h3
    linarith
  set k₃ : ℝ := (19 / 120 : ℝ) * (n : ℝ)
  set δ : ℝ := d * (n : ℝ) ^ ((1 : ℝ) / 3)
  have hq_eval : ∀ s : ℝ, k₃ * (s * ε) ^ 3 - δ * (s * ε) = (19 / 120 : ℝ) * s ^ 3 - d * s :=
    fun s ↦ by
      dsimp only [k₃, δ]
      rw [mul_pow, hε_cube, show d * (n : ℝ) ^ ((1 : ℝ) / 3) * (s * ε) =
        d * s * ((n : ℝ) ^ ((1 : ℝ) / 3) * ε) by ring, hn13_inv]
      field_simp [hn_pos.ne']
  have hH_eval : ∀ s : ℝ, (s * ε) - (39 / 100 : ℝ) *
      (k₃ ^ 2 * (s * ε) ^ 7 / 7 - 2 * k₃ * δ * (s * ε) ^ 5 / 5 + δ ^ 2 * (s * ε) ^ 3 / 3) =
      (s - (39 / 100 : ℝ) * ((19 / 120 : ℝ) ^ 2 * s ^ 7 / 7 -
        2 * (19 / 120 : ℝ) * d * s ^ 5 / 5 + d ^ 2 * s ^ 3 / 3)) * ε := fun s ↦ by
    dsimp only [k₃, δ]
    have hp7 : (n : ℝ) ^ 2 * (s * ε) ^ 7 = s ^ 7 * ε := by
      rw [mul_pow, show ε ^ 7 = (ε ^ 3) ^ 2 * ε by ring, hε_cube]; field_simp [hn_pos.ne']
    have hp5 : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) * (s * ε) ^ 5 = s ^ 5 * ε := by
      rw [mul_pow, show ε ^ 5 = ε ^ 3 * ε * ε by ring, hε_cube,
        show (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) * (s ^ 5 * (((n : ℝ))⁻¹ * ε * ε)) =
          ((n : ℝ) * ((n : ℝ))⁻¹) * ((n : ℝ) ^ ((1 : ℝ) / 3) * ε) * (s ^ 5 * ε) by ring,
        mul_inv_cancel₀ hn_pos.ne', hn13_inv]; ring
    have hp3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (s * ε) ^ 3 = s ^ 3 * ε := by
      rw [mul_pow, show ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (s ^ 3 * ε ^ 3) =
        ((n : ℝ) ^ ((1 : ℝ) / 3) * ε) ^ 2 * (s ^ 3 * ε) by ring, hn13_inv]; ring
    linear_combination -(39 / 100 : ℝ) * (19 / 120 : ℝ) ^ 2 / 7 * hp7 +
      (39 / 100 : ℝ) * 2 * (19 / 120 : ℝ) * d / 5 * hp5 -
      (39 / 100 : ℝ) * d ^ 2 / 3 * hp3
  have hmain := besselJ_natCast_le_of_phase_quad (n := n) (r := r) (t_a := t_a) (t₀ := t₀)
    (k₃ := k₃) (δ := δ) (hn_pos.trans hnr).le (mul_nonneg hsa0 hε_pos.le)
    (mul_le_mul_of_nonneg_right hsa_le hε_pos.le) (mul_pos hs₀0 hε_pos)
    (ht₀_lt1.trans (by linarith [pi_gt_three])) (by dsimp [k₃]; positivity)
    (by
      dsimp only [k₃, δ, t_a]
      have hp2 : (n : ℝ) * ε ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have : (n : ℝ) * ε ^ 3 = 1 := by rw [hε_cube, mul_inv_cancel₀ hn_pos.ne']
        calc (n : ℝ) * ε ^ 2 = (n : ℝ) * ε ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * ε) := by
              rw [hn13_inv, mul_one]
          _ = ((n : ℝ) * ε ^ 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
          _ = (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [this, one_mul]
      rw [mul_pow, show (19 / 120 : ℝ) * (n : ℝ) * (s_a ^ 2 * ε ^ 2) =
        ((19 / 120 : ℝ) * s_a ^ 2) * ((n : ℝ) * ε ^ 2) by ring, hp2]
      exact mul_le_mul_of_nonneg_right hqa (rpow_nonneg hn_pos.le _))
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (mul_nonneg hsa0 hε_pos.le).trans ht.1
      have ht1 : t ≤ 1 := ht.2.trans ht₀_lt1.le
      have hsin := (sin_taylor_bounds ht0).2.1
      have ht5 : t ^ 5 ≤ t ^ 3 := by
        rw [show t ^ 5 = t ^ 2 * t ^ 3 by ring]
        exact mul_le_of_le_one_left (pow_nonneg ht0 3) (by nlinarith)
      have h1 : k₃ * t ^ 3 ≤ (n : ℝ) * (t - sin t) := by
        dsimp only [k₃]
        have : (19 / 120 : ℝ) * t ^ 3 ≤ t - sin t := by linarith
        have := mul_le_mul_of_nonneg_left this hn_pos.le; linarith
      have h2 : (r - (n : ℝ)) * sin t ≤ δ * t :=
        mul_le_mul (by dsimp [δ]; linarith) (sin_le ht0)
          (sin_nonneg_of_nonneg_of_le_pi ht0 (ht1.trans (by linarith [pi_gt_three])))
          (by dsimp [δ]; positivity)
      linarith)
    (by rw [hq_eval s₀]; linarith [pi_lt_d4])
    (by rw [hq_eval s₀]; exact hq_unit)
  refine hmain.trans ?_
  dsimp only [t_a, t₀]
  rw [hH_eval s₀, hH_eval s_a, div_le_iff₀ pi_pos]
  have h1 := mul_le_mul_of_nonneg_right hM hε_pos.le
  have h2 : M * 3.1415 * ε ≤ M * ε * π := by
    rw [show M * ε * π = M * π * ε by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_gt_d4.le hM0) hε_pos.le
  linarith

/-- Transition-layer amplitude bound on `(0, n + (1/4) n^{1/3}]`: for `20 ≤ n`,
`|J_n(r)| ≤ (685 / 1000) * n ^ (-1 / 3)`. -/
theorem abs_besselJ_natCast_le_of_le_add_quarter {n : ℕ} (hn : 20 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (n : ℝ) + (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    |besselJ (n : ℝ) r| ≤ (685 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hn_nn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := rpow_nonneg (Nat.cast_nonneg n) _
  rw [abs_of_pos (besselJ_natCast_pos_of_le_add_half (by omega) hr0
    (hr.trans (by linarith [rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ((1 : ℝ) / 3)])))]
  rcases le_or_gt r (n : ℝ) with hrn | hnr
  · obtain ⟨_, hdec⟩ := besselJ_natCast_le_exp_sub_turning (by omega) hr0 hrn
    have hexp1 : exp (-(2 / (3 * √(n : ℝ))) * ((n : ℝ) - r) ^ ((3 : ℝ) / 2)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (rpow_nonneg (sub_nonneg.mpr hrn) _))
    have hJn_nn : 0 ≤ besselJ (n : ℝ) n :=
      (besselJ_natCast_pos_le_self (by omega) (by exact_mod_cast (show 0 < n by omega)) le_rfl).le
    exact (hdec.trans (mul_le_of_le_one_right hJn_nn hexp1)).trans
      ((besselJ_natCast_self_le_sixty_div_hundred (by omega)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hn_nn))
  · exact besselJ_natCast_le_transition hn hnr hr (s_a := 63 / 50) (s₀ := 12 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Transition-layer amplitude bound on `(0, n + (1/2) n^{1/3}]`: for `20 ≤ n`,
`|J_n(r)| ≤ (772 / 1000) * n ^ (-1 / 3)`. -/
theorem abs_besselJ_natCast_le_of_le_add_half {n : ℕ} (hn : 20 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    |besselJ (n : ℝ) r| ≤ (772 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hn_nn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := rpow_nonneg (Nat.cast_nonneg n) _
  rcases le_or_gt r (n : ℝ) with hrn | hnr
  · exact (abs_besselJ_natCast_le_of_le_add_quarter hn hr0
      (hrn.trans (by linarith [rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ((1 : ℝ) / 3)]))).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hn_nn)
  · rw [abs_of_pos (besselJ_natCast_pos_of_le_add_half (by omega) hr0 hr)]
    exact besselJ_natCast_le_transition hn hnr hr (s_a := 89 / 50) (s₀ := 66 / 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Uniform global `O(n^{-1/3})` bound: for `n ≥ 20` and every `r : ℝ`,
`|J_n(r)| ≤ (85 / 100) * n ^ (-1 / 3)`. -/
theorem abs_besselJ_natCast_le_rpow_neg_third {n : ℕ} (hn : 20 ≤ n) (r : ℝ) :
    |besselJ (n : ℝ) r| ≤ (85 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine (abs_besselJ_le_abs_besselJ_first_deriv_zero hn1 r).trans ?_
  set r₀ : ℝ := besselJDerivNatZero n 0
  have hr₀_gt : (n : ℝ) < r₀ := natCast_lt_besselJDerivNatZero hn1 0
  have hr₀_pos : 0 < r₀ := hn_pos.trans hr₀_gt
  by_cases hcase : r₀ ≤ (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)
  · exact (abs_besselJ_natCast_le_of_le_add_half hn hr₀_pos hcase).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg hn_pos.le _))
  · push Not at hcase
    have hdiff : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ r₀ ^ 2 - (n : ℝ) ^ 2 := by
      have h1 := mul_le_mul (by linarith : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ r₀ - (n : ℝ))
        (by linarith : 2 * (n : ℝ) ≤ r₀ + (n : ℝ)) (by positivity) (by linarith)
      have h2 : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) * (2 * (n : ℝ)) =
          (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [show (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) * (2 * (n : ℝ)) =
          (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (1 : ℝ) by rw [rpow_one]; ring,
          ← rpow_add hn_pos]; norm_num
      linarith
    have hrt : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ √(r₀ ^ 2 - (n : ℝ) ^ 2) := by
      rw [← sqrt_sq (rpow_nonneg hn_pos.le _),
        show ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) by
          rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le]; norm_num]
      exact sqrt_le_sqrt hdiff
    have hsq_le : |besselJ (n : ℝ) r₀| ^ 2 ≤
        ((85 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 := by
      rw [sq_abs]
      calc besselJ (n : ℝ) r₀ ^ 2 ≤ 2 / (π * √(r₀ ^ 2 - (n : ℝ) ^ 2)) :=
            besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub hn1 hr₀_gt
        _ ≤ 2 / (π * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            div_le_div_of_nonneg_left zero_le_two (mul_pos pi_pos (rpow_pos_of_pos hn_pos _))
              (mul_le_mul_of_nonneg_left hrt pi_pos.le)
        _ = (2 / π) * ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 := by
            rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le,
              show (-(1 : ℝ) / 3) * (2 : ℕ) = -((2 : ℝ) / 3) by norm_num, rpow_neg hn_pos.le]; ring
        _ ≤ ((85 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right
              (by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d2]) (sq_nonneg _)
    have hroot := sqrt_le_sqrt hsq_le
    rwa [sqrt_sq (abs_nonneg _), sqrt_sq (by positivity)] at hroot

/-! ### Weber–Schafheitlin integral -/

/-- Parity invariance of `J_n(r)^2` under `n ↦ -n` for `n : ℤ`. -/
theorem besselJ_sq_neg_int (n : ℤ) (r : ℝ) : besselJ (-n : ℤ) r ^ 2 = besselJ n r ^ 2 := by
  have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast ((-1 : ℝ) ^ n), ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [besselJ_neg_int, mul_pow, h1, one_mul]

/-- Reduction of `J_n(r)^2` for `n : ℤ` to nonnegative order `n.natAbs`. -/
theorem besselJ_sq_eq_natAbs (n : ℤ) (r : ℝ) :
    besselJ n r ^ 2 = besselJ (n.natAbs : ℝ) r ^ 2 := by
  rcases Int.natAbs_eq n with h | h <;> conv_lhs => rw [h]
  · rw [Int.cast_natCast]
  · rw [besselJ_sq_neg_int, Int.cast_natCast]

/-- Large-argument `O(r^{-1/2})` decay bound for integer-order Bessel functions `J_n(r)`. -/
theorem exists_abs_besselJ_int_le_rpow_neg_half (n : ℤ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → |besselJ n r| ≤ C * r ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, hbd⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half
    (ν := (n.natAbs : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs])
  refine ⟨C, hC.le, fun r hr ↦ ?_⟩
  have := congrArg sqrt (besselJ_sq_eq_natAbs n r)
  rw [sqrt_sq_eq_abs, sqrt_sq_eq_abs] at this
  rw [this, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]; exact hbd r hr

/-- Integrability of `J_n(r)^2 / r` on `(0, ∞)` for `1 ≤ n`. -/
theorem integrableOn_besselJ_sq_div {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun r : ℝ ↦ besselJ (n : ℝ) r ^ 2 / r) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · let g : ℝ → ℝ := fun r ↦
      (1 / 4 : ℝ) * r * (r / 2) ^ (2 * (n - 1)) * besselJReduced n (r ^ 2) ^ 2
    have hg_cont : Continuous g :=
      (by fun_prop : Continuous fun r : ℝ ↦ (1 / 4 : ℝ) * r * (r / 2) ^ (2 * (n - 1))).mul
        (((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).pow 2)
    refine (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioc
    have hpow : (r / 2) ^ n = (r / 2) * (r / 2) ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp [pow_succ']
    dsimp only [g]
    rw [besselJ_natCast_eq_pow_mul_besselJReduced, hpow, mul_pow, mul_pow, ← pow_mul,
      mul_comm (n - 1)]; field_simp [hr.1.ne']; ring
  · obtain ⟨C, _, hbd⟩ := exists_abs_besselJ_int_le_rpow_neg_half (n : ℤ)
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      (C ^ 2)).mono' (((continuous_besselJ_natCast n).continuousOn.pow 2 |>.div continuousOn_id
        fun r hr ↦ (zero_lt_one.trans hr).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    have h1 := hbd r hr.le; rw [Int.cast_natCast] at h1
    have hsq : besselJ (n : ℝ) r ^ 2 ≤ C ^ 2 * r ^ (-1 : ℝ) := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq
        (by rw [mul_pow, ← rpow_natCast (r ^ _), ← rpow_mul hr0.le]; norm_num)
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hr0.le), div_eq_mul_inv,
      ← rpow_neg_one r, show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, rpow_add hr0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (rpow_nonneg hr0.le _)

/-- **Weber–Schafheitlin integral**: for `1 ≤ n`,
`∫ r in Ioi 0, J_n(r)^2 / r = 1 / (2 n)`. -/
theorem integral_Ioi_besselJ_sq_div {n : ℕ} (hn : 1 ≤ n) :
    ∫ r in Ioi (0 : ℝ), besselJ (n : ℝ) r ^ 2 / r = 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let T : ℕ → ℝ → ℝ := fun m r ↦
    besselJ 0 r ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 m, besselJ (k : ℝ) r ^ 2
  have hT_deriv : ∀ m : ℕ, 1 ≤ m → ∀ r : ℝ,
      HasDerivAt (T m) (-2 * besselJ ((m - 1 : ℕ) : ℝ) r * besselJ (m : ℝ) r) r := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base =>
      intro r; rw [show T 1 = fun y : ℝ ↦ besselJ 0 y ^ 2 by ext y; simp [T]]
      have hd0 : HasDerivAt (besselJ 0) (-besselJ 1 r) r := by
        simpa [deriv_besselJ_zero_eq_neg_besselJ_one] using
          (analyticAt_besselJ_natCast 0 r).differentiableAt.hasDerivAt
      exact (hd0.pow 2).congr_deriv (by simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one]; ring)
    | succ m hm ih =>
      intro r
      rw [show T (m + 1) = fun y : ℝ ↦ T m y + 2 * besselJ (m : ℝ) y ^ 2 by
        ext y; simp [T, Finset.sum_Ico_succ_top hm]; ring]
      have hdm : HasDerivAt (besselJ (m : ℝ))
          ((besselJ ((m - 1 : ℕ) : ℝ) r - besselJ ((m + 1 : ℕ) : ℝ) r) / 2) r := by
        have h := hasDerivAt_besselJ_int (m : ℤ) r; rw [Int.cast_natCast] at h
        exact h.congr_deriv (by rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_add, Nat.cast_one])
      exact ((ih r).fun_add ((hdm.pow 2).const_mul 2)).congr_deriv
        (by simp only [Nat.add_sub_cancel]; ring)
  let S : ℝ → ℝ := fun r ↦ T n r + besselJ (n : ℝ) r ^ 2
  let F : ℝ → ℝ := fun r ↦ -S r / (2 * (n : ℝ))
  have hS_deriv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt S (-2 * (n : ℝ) * (besselJ (n : ℝ) r ^ 2 / r)) r := fun r hr ↦ by
    have hdn : HasDerivAt (besselJ (n : ℝ))
        ((besselJ ((n - 1 : ℕ) : ℝ) r - besselJ ((n + 1 : ℕ) : ℝ) r) / 2) r := by
      have h := hasDerivAt_besselJ_int (n : ℤ) r; rw [Int.cast_natCast] at h
      exact h.congr_deriv (by rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_add, Nat.cast_one])
    refine ((hT_deriv n hn r).fun_add (hdn.pow 2)).congr_deriv ?_
    rcases hr.eq_or_lt with rfl | hr0
    · have hJn0 : besselJ (n : ℝ) 0 = 0 := by
        rw [besselJ_natCast_eq_pow_mul_besselJReduced, zero_div, zero_pow (by omega), zero_mul]
      simp [hJn0]
    · have hrec := two_mul_self_mul_besselJ (n : ℝ) r
      rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one],
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      change -2 * besselJ ((n : ℝ) - 1) r * besselJ (n : ℝ) r +
          2 * besselJ (n : ℝ) r ^ (2 - 1) *
            ((besselJ ((n : ℝ) - 1) r - besselJ ((n : ℝ) + 1) r) / 2) =
        -2 * (n : ℝ) * (besselJ (n : ℝ) r ^ 2 / r)
      field_simp [hr0.ne']; linear_combination besselJ (n : ℝ) r * hrec
  have hF_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (besselJ (n : ℝ) r ^ 2 / r) r := fun r hr ↦
    (((hS_deriv r hr).neg).div_const (2 * (n : ℝ))).congr_deriv (by field_simp [hn_pos.ne'])
  have hJ_tend0 : ∀ k : ℕ, Tendsto (fun r : ℝ ↦ besselJ (k : ℝ) r ^ 2) atTop (𝓝 0) := fun k ↦ by
    obtain ⟨C, _, hbd⟩ := exists_abs_besselJ_int_le_rpow_neg_half (k : ℤ)
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ C ^ 2 * r⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (C ^ 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have h1 := hbd r hr; rw [Int.cast_natCast] at h1
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by
      rw [mul_pow, ← rpow_natCast (r ^ _), ← rpow_mul hr0.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, rpow_neg_one])
  have hsum_tend : ∀ s : Finset ℕ,
      Tendsto (fun r : ℝ ↦ ∑ k ∈ s, besselJ (k : ℝ) r ^ 2) atTop (𝓝 0) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hJ_tend0 a).add ih
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa [S, T] using ((hJ_tend0 0).add ((hsum_tend (Finset.Ico 1 n)).const_mul 2)).add
      (hJ_tend0 n)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (integrableOn_besselJ_sq_div hn)
    (by simpa [F] using (hS.neg).div_const (2 * (n : ℝ)))
  have hJk : ∀ k : ℕ, 1 ≤ k → besselJ (k : ℝ) 0 = 0 := fun k hk ↦ by
    rw [besselJ_natCast_eq_pow_mul_besselJReduced, zero_div, zero_pow (by omega), zero_mul]
  have hS0 : S 0 = 1 := by
    dsimp only [S, T]
    rw [show besselJ 0 0 = 1 by simp [besselJ_zero], Finset.sum_eq_zero fun k hk ↦ by
      rw [hJk k (Finset.mem_Ico.mp hk).1, zero_pow two_ne_zero], hJk n hn]; ring
  rw [hval]; dsimp only [F]; rw [hS0]; ring

end Real

end
