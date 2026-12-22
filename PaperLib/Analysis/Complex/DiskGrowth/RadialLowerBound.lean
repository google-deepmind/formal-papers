module

public import PaperLib.Analysis.Complex.DiskGrowth.ConformalMajorant
public import PaperLib.Analysis.Complex.DiskGrowth.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial Interval Lower Bounds for Disk Growth Classes

This module proves the Borwein--Erdélyi--Kós radial interval lower bound for functions in the
disk growth class $\mathcal{S}_M$ (`Complex.IsDiskGrowth`): if $f \in \mathcal{S}_1$ and
$b \in (0, 1]$, then $\|f(0)\|^{c_1 / b} \le e^{c_2 / b} \sup_{x \in [1 - b, 1 - b / 2]} \|f(x)\|$
for explicit absolute constants $c_1, c_2 > 0$.

## Main declarations

* `Complex.IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc_half`: radial interval lower bound on
  `[1 - b, 1 - b / 2]` for functions in `Complex.IsDiskGrowth 1`.
* `Complex.IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Ico`,
  `Complex.IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc`: monotonicity corollaries on
  `[1 - b, 1)` and `[1 - b, 1]` under explicit `BddAbove` totalization guards.
* `Complex.IsDiskGrowth.exp_neg_div_le_sSup_Icc_sub_five_fourths`: rescaled lower bound on
  `[1 - 5 * a / 4, 1 - a]` for `f ∈ Complex.IsDiskGrowth M` (`1 ≤ M`) with `‖f 0‖ = 1`.
* `Complex.isDiskGrowth_one_rpow_witness`, `Complex.isDiskGrowth_monomial_rpow_witness`:
  non-vacuity and decay-rate sharpness witnesses in `Complex.IsDiskGrowth 1`.

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  arXiv:2409.09553 (2024) (source licensed under CC BY 4.0).
-/

public section

open Metric Set InnerProductSpace

namespace Complex

/-! ### Private macroscopic and microscopic regime helpers -/

/-- Macroscopic regime `1 / 16 ≤ b ≤ 1`: single Möbius and Joukowsky three-circles step. -/
private lemma rpow_norm_zero_le_of_ge_sixteenth {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f)
    {b : ℝ} (hb_ge : 1 / 16 ≤ b) (hb_le : b ≤ 1)
    {M₀ : ℝ} (hM₀_pos : 0 < M₀) (hM₀_lt : M₀ < 1)
    (hM₀_bound : ∀ x ∈ Icc (1 - b) (1 - b / 2), ‖f (x : ℂ)‖ ≤ M₀) :
    ‖f 0‖ ^ ((2 * Real.log 28) / b) ≤
      Real.exp (((2 * Real.log 28) * Real.log 11000) / b) * M₀ := by
  have hb_pos : 0 < b := by linarith
  obtain ⟨hR_gt, hR_lt, hR_sum⟩ := add_inv_quad_root (by linarith : 1 < 14 * (1 - b / 4))
  set R : ℝ := 14 * (1 - b / 4) + Real.sqrt ((14 * (1 - b / 4)) ^ 2 - 1)
  have hR_lt28 : R < 28 := by linarith
  obtain ⟨ht_gt, _, ht_sum⟩ := add_inv_quad_root (by linarith : 1 < 14 * (1 - 3 * b / 4))
  set t : ℝ := 14 * (1 - 3 * b / 4) + Real.sqrt ((14 * (1 - 3 * b / 4)) ^ 2 - 1)
  have ht_lt_R : t < R := by
    have hsq := Real.sqrt_lt_sqrt (by nlinarith : 0 ≤ (14 * (1 - 3 * b / 4)) ^ 2 - 1)
      (by nlinarith : (14 * (1 - 3 * b / 4)) ^ 2 - 1 < (14 * (1 - b / 4)) ^ 2 - 1)
    dsimp [t, R]; linarith
  let a : ℝ := 1 - 3 * b / 4
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha2_pos : 3 * b / 4 ≤ 1 - a ^ 2 := by dsimp [a]; nlinarith
  let g : ℂ → ℂ := fun w ↦ f (realMobiusDisk a w)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := fun w hw ↦
    (hf.analyticOnNhd _ (realMobiusDisk_mapsTo_ball ha_abs hw)).comp
      (analyticOnNhd_realMobiusDisk ha_abs w hw)
  have hg_bdd : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ (32 / (3 * b)) / (1 - ‖w‖) := by
    intro w hw; have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    calc ‖g w‖ ≤ 1 / (1 - ‖realMobiusDisk a w‖) :=
        hf.norm_le (realMobiusDisk_mapsTo_ball ha_abs hw)
      _ ≤ 1 / (((1 - a ^ 2) / 8) * (1 - ‖w‖)) :=
        one_div_le_one_div_of_le (mul_pos (div_pos (by linarith) (by norm_num)) h1w)
          (one_sub_norm_realMobiusDisk_ge ha_abs hw)
      _ ≤ 1 / ((3 * b / 32) * (1 - ‖w‖)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by linarith) h1w.le)
      _ = (32 / (3 * b)) / (1 - ‖w‖) := by field_simp [(by positivity : 3 * b ≠ 0), h1w.ne']
  let φR : ℝ → ℝ := fun x ↦ (a - x) / (1 - a * x)
  have hden_pos : ∀ x ∈ Icc (1 - b) (1 - b / 2), 0 < 1 - a * x := fun x hx ↦ by
    have := hx.1; have := hx.2; dsimp [a]; nlinarith
  have hφ_cont : ContinuousOn φR (Icc (1 - b) (1 - b / 2)) :=
    ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun x hx ↦ (hden_pos x hx).ne')
  have hφ_left : 1 / 14 ≤ φR (1 - b) := by
    have hd := hden_pos (1 - b) (left_mem_Icc.mpr (by linarith))
    dsimp [φR, a] at hd ⊢; rw [le_div_iff₀ hd]; nlinarith
  have hφ_right : φR (1 - b / 2) ≤ -(1 / 14 : ℝ) := by
    have hd := hden_pos (1 - b / 2) (right_mem_Icc.mpr (by linarith))
    dsimp [φR, a] at hd ⊢; rw [div_le_iff₀ hd]; nlinarith
  have hg_seg : ∀ s ∈ Icc (-(1 / 14 : ℝ)) (1 / 14), ‖g (s : ℂ)‖ ≤ M₀ := by
    intro s hs
    obtain ⟨x, hx_mem, hxs⟩ := intermediate_value_Icc' (by linarith : 1 - b ≤ 1 - b / 2)
      hφ_cont ⟨hφ_right.trans hs.1, hs.2.trans hφ_left⟩
    have hinv : realMobiusDisk a (s : ℂ) = (x : ℂ) := by
      rw [realMobiusDisk_real, ← hxs]
      exact congrArg (fun r : ℝ ↦ (r : ℂ))
        (realMobiusDisk_involutive (by linarith) (hden_pos x hx_mem).ne')
    change ‖f (realMobiusDisk a (s : ℂ))‖ ≤ M₀; rw [hinv]; exact hM₀_bound x hx_mem
  let ψ : ℂ → ℂ := fun ζ ↦ ((1 / 28 : ℝ) : ℂ) * (ζ + ζ⁻¹)
  have hψ_norm : ∀ ζ ∈ closedAnnulusAt 0 1 R, ‖ψ ζ‖ ≤ 1 - b / 4 := fun ζ hζ ↦ by
    dsimp [ψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [joukowsky_norm_le_of_mem_closedAnnulusAt hR_gt.le hζ]
  have hψ_maps : MapsTo ψ (closedAnnulusAt 0 1 R) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff]; linarith [hψ_norm ζ hζ]
  obtain ⟨hh_cont, hh_diff⟩ := analytic_comp_joukowsky hg_an hψ_maps
  let h : ℂ → ℂ := fun ζ ↦ g (ψ ζ)
  have hh_inner : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖h ζ‖ ≤ M₀ := by
    intro ζ hζ; dsimp [h, ψ]; rw [joukowsky_unit_sphere hζ]
    rw [show ((1 / 28 : ℝ) : ℂ) * ((2 * ζ.re : ℝ) : ℂ) = (((1 / 14) * ζ.re : ℝ) : ℂ) by
      push_cast; ring]
    apply hg_seg; rw [mem_sphere_zero_iff_norm] at hζ
    have hre := abs_le.mp (hζ ▸ Complex.abs_re_le_norm ζ); constructor <;> nlinarith
  have hh_outer : ∀ ζ ∈ sphere (0 : ℂ) R, ‖h ζ‖ ≤ 11000 := by
    intro ζ hζ; have hζ_ann := sphere_subset_closedAnnulusAt ⟨hR_gt.le, le_rfl⟩ hζ
    calc ‖h ζ‖ ≤ (32 / (3 * b)) / (1 - ‖ψ ζ‖) := hg_bdd _ (hψ_maps hζ_ann)
      _ ≤ (32 / (3 * b)) / (b / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hψ_norm ζ hζ_ann])
      _ = 128 / (3 * b ^ 2) := by ring
      _ ≤ 11000 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have ht_le_sub : t ≤ R - 14 * b := by
    have hid : (R + R⁻¹) - (t + t⁻¹) = (R - t) * (1 - 1 / (R * t)) := by
      field_simp [(zero_lt_one.trans hR_gt).ne', (zero_lt_one.trans ht_gt).ne']; ring
    have hprod_gt : 1 < R * t := by nlinarith
    have hfac_le : 1 - 1 / (R * t) ≤ 1 := sub_le_self 1 (by positivity)
    nlinarith
  have ht_div_R : t / R ≤ 1 - b / 2 := by rw [div_le_iff₀ (zero_lt_one.trans hR_gt)]; nlinarith
  have hR_div_t : (1 - b / 2)⁻¹ ≤ R / t := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (zero_lt_one.trans ht_gt), one_mul]
    linarith [(div_le_iff₀ (zero_lt_one.trans hR_gt)).mp ht_div_R]
  have hh_t : h (t : ℂ) = f 0 := by
    change f (realMobiusDisk a (((1 / 28 : ℝ) : ℂ) * ((t : ℂ) + (t : ℂ)⁻¹))) = f 0
    have hreal : (1 / 28 : ℝ) * (t + t⁻¹) = a := by rw [ht_sum]; dsimp [a]; ring
    rw [show ((1 / 28 : ℝ) : ℂ) * ((t : ℂ) + (t : ℂ)⁻¹) = (((1 / 28) * (t + t⁻¹) : ℝ) : ℂ) by
      push_cast; ring, hreal, realMobiusDisk_real]
    have ha0 : (a - a) / (1 - a * a) = 0 := by ring
    rw [ha0, ofReal_zero]
  have ht_ann : (t : ℂ) ∈ closedAnnulusAt 0 1 R := by
    rw [mem_closedAnnulusAt, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans ht_gt)]
    exact ⟨ht_gt.le, ht_lt_R.le⟩
  have h3c := norm_le_rpow_annulusExponent zero_lt_one hR_gt
    hh_cont hh_diff hh_inner hh_outer ht_ann
  change ‖h (t : ℂ)‖ ≤ _ at h3c
  rw [hh_t, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans ht_gt)] at h3c
  let θ : ℝ := annulusExponent 1 R t
  have hθ_mem := annulusExponent_mem_Ioo zero_lt_one ⟨ht_gt, ht_lt_R⟩
  have hθ_eq : 1 - θ = Real.log (R / t) / Real.log R := by
    dsimp [θ]; rw [annulusExponent_def, div_one, div_one, one_sub_div (Real.log_pos hR_gt).ne',
      Real.log_div (zero_lt_one.trans hR_gt).ne' (zero_lt_one.trans ht_gt).ne']
  let c₁ : ℝ := 2 * Real.log 28
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]; have := Real.log_pos (by norm_num : (1 : ℝ) < 28); linarith
  have h1θ_ge : b / c₁ ≤ 1 - θ := by
    rw [hθ_eq]; dsimp [c₁]
    have hlog_inv : b / 2 ≤ Real.log ((1 - b / 2)⁻¹) := by
      rw [Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - b / 2)]
    calc b / (2 * Real.log 28) = (b / 2) / Real.log 28 := by ring
      _ ≤ (b / 2) / Real.log R := div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos hR_gt) (Real.log_le_log (zero_lt_one.trans hR_gt) hR_lt28.le)
      _ ≤ Real.log (R / t) / Real.log R := div_le_div_of_nonneg_right
        (hlog_inv.trans (Real.log_le_log (inv_pos.mpr (by linarith)) hR_div_t))
        (Real.log_pos hR_gt).le
  have h11k_pow : (11000 : ℝ) ^ θ ≤ 11000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_mem.2.le).trans_eq (Real.rpow_one _)
  have hf0_le : ‖f 0‖ ≤ M₀ ^ (b / c₁) * 11000 := h3c.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hM₀_pos hM₀_lt.le h1θ_ge) h11k_pow
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hM₀_pos.le _))
  have hrpow_le : ‖f 0‖ ^ (c₁ / b) ≤ (M₀ ^ (b / c₁) * 11000) ^ (c₁ / b) :=
    Real.rpow_le_rpow (norm_nonneg _) hf0_le (div_pos hc₁_pos hb_pos).le
  have hexp1 : (b / c₁) * (c₁ / b) = 1 := by field_simp [hc₁_pos.ne', hb_pos.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hM₀_pos.le _) (by norm_num), ← Real.rpow_mul hM₀_pos.le,
    hexp1, Real.rpow_one, mul_comm M₀,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 11000)] at hrpow_le
  rwa [show Real.log 11000 * (c₁ / b) = (c₁ * Real.log 11000) / b by ring] at hrpow_le

private lemma shiftedDisk_maps_and_analytic {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f) :
    MapsTo (fun w : ℂ ↦ (1 / 4 : ℂ) - w) (ball (0 : ℂ) (3 / 4)) (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun w : ℂ ↦ f ((1 / 4 : ℂ) - w)) (ball (0 : ℂ) (3 / 4)) := by
  have hmaps : MapsTo (fun w : ℂ ↦ (1 / 4 : ℂ) - w) (ball (0 : ℂ) (3 / 4)) (ball (0 : ℂ) 1) := by
    intro w hw; rw [mem_ball_zero_iff] at hw ⊢
    calc ‖(1 / 4 : ℂ) - w‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ < 1 := by rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; linarith
  exact ⟨hmaps, fun w hw ↦
    (hf.analyticOnNhd _ (hmaps hw)).comp (analyticAt_const.sub analyticAt_id)⟩

/-- Small-arc logarithmic bound near `ζ = -1` for the slit-half-disk pullback. -/
private lemma small_arc_log_bound {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f)
    {b R_b a_s M₀ : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1 / 16)
    (hRb_lo : 3 / 4 - b ^ 2 < R_b) (hRb_upper : R_b < 3 / 4 - b ^ 2 / 2)
    (has_abs : |a_s| < 1) (has_lo : 7 * b / 8 ≤ 1 + a_s) (has_hi : 1 + a_s ≤ 17 * b / 16)
    (hM₀_pos : 0 < M₀) (hM₀_lt : M₀ < 1)
    (hM₀_bound : ∀ x ∈ Icc (1 - b) (1 - b / 2), ‖f (x : ℂ)‖ ≤ M₀)
    {ζ : ℂ} (hζ_ball : ζ ∈ ball (0 : ℂ) 1) (hnear : ‖(1 : ℂ) + ζ‖ ≤ 1 / 18) :
    let F₀ : ℂ → ℂ := fun w ↦ f ((1 / 4 : ℂ) - w)
    let ψ : ℂ → ℂ := fun z ↦ (R_b : ℂ) * realMobiusDisk a_s (-(slitHalfDiskMap z) ^ 2)
    F₀ (ψ ζ) ≠ 0 → Real.log ‖F₀ (ψ ζ)‖ ≤
      (Real.log (3 / 2) / Real.log 2) * Real.log M₀ +
        (1 - Real.log (3 / 2) / Real.log 2) * Real.log (2 / b ^ 2) := by
  intro F₀ ψ hne; obtain ⟨hF₀_maps, hF₀_an⟩ := shiftedDisk_maps_and_analytic hf
  have hRb_gt : 11 / 16 < R_b := by linarith [hRb_lo, show b ^ 2 < 1 / 16 by nlinarith]
  have hRb_lt : R_b < 3 / 4 := by linarith [hRb_upper, sq_pos_of_pos hb_pos]
  have hRb_pos : 0 < R_b := by linarith
  have hw_le := norm_slitHalfDiskMap_le_of_near_neg_one hζ_ball hnear
  let H : ℂ → ℂ := fun y' ↦ F₀ ((R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * y'))
  have hH_maps : MapsTo (fun y' : ℂ ↦ (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * y'))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) R_b) := fun y' hy' ↦ by
    rw [mem_ball_zero_iff] at hy' ⊢
    have hq_mem : ((1 / 16 : ℝ) : ℂ) * y' ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRb_pos]
    have hm := mem_ball_zero_iff.mp (realMobiusDisk_mapsTo_ball has_abs hq_mem); nlinarith
  have hH_sub : ∀ y' ∈ ball (0 : ℂ) 1,
      (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * y') ∈
        ball (0 : ℂ) (3 / 4) := fun y' hy' ↦ by
    have := mem_ball_zero_iff.mp (hH_maps hy'); rw [mem_ball_zero_iff]; linarith
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) := fun y' hy' ↦ by
    have hq_mem : ((1 / 16 : ℝ) : ℂ) * y' ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hy' ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ ((1 / 16 : ℝ) : ℂ) * z) y' :=
      analyticAt_const.mul analyticAt_id
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * z)) y' :=
      (analyticOnNhd_realMobiusDisk has_abs _ hq_mem).comp
        (g := realMobiusDisk a_s) (f := fun z : ℂ ↦ ((1 / 16 : ℝ) : ℂ) * z) h1
    exact (hF₀_an _ (hH_sub y' hy')).comp
      (g := F₀) (f := fun z : ℂ ↦ (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * z))
      (analyticAt_const.mul h2)
  have hH_bdd : ∀ y' ∈ ball (0 : ℂ) 1, ‖H y'‖ ≤ 2 / b ^ 2 := fun y' hy' ↦ by
    have hw_mem := mem_ball_zero_iff.mp (hH_maps hy')
    have htri : ‖(1 / 4 : ℂ) - (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * y')‖ ≤
        1 / 4 + R_b :=
      (norm_sub_le _ _).trans (by rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; linarith)
    calc ‖H y'‖ ≤
        1 / (1 - ‖(1 / 4 : ℂ) - (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * y')‖) :=
        hf.norm_le (hF₀_maps (hH_sub y' hy'))
      _ ≤ 1 / (b ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 2 / b ^ 2 := one_div_div _ _
  have hH_seg : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖H (x : ℂ)‖ ≤ M₀ := fun x hx ↦ by
    change ‖F₀ ((R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * (x : ℂ)))‖ ≤ M₀
    have harg : (1 / 4 : ℂ) - (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * (x : ℂ)) =
        ((1 / 4 - R_b * ((a_s - x / 16) / (1 - a_s * (x / 16))) : ℝ) : ℂ) := by
      rw [← ofReal_mul, realMobiusDisk_real]; push_cast; ring
    change ‖f ((1 / 4 : ℂ) - (R_b : ℂ) * realMobiusDisk a_s (((1 / 16 : ℝ) : ℂ) * (x : ℂ)))‖ ≤ M₀
    rw [harg]
    apply hM₀_bound
    let y : ℝ := (a_s - x / 16) / (1 - a_s * (x / 16))
    have ha_lo : -1 < a_s := (abs_lt.mp has_abs).1
    have ha_hi : a_s < 1 := (abs_lt.mp has_abs).2
    have hden_lo : 31 / 32 ≤ 1 - a_s * (x / 16) := by
      nlinarith only [hx.1, hx.2, ha_lo, ha_hi]
    have hden_hi : 1 - a_s * (x / 16) ≤ 33 / 32 := by
      nlinarith only [hx.1, hx.2, ha_lo, ha_hi]
    have hden_pos : 0 < 1 - a_s * (x / 16) := by linarith
    have h16 : 16 - a_s * x ≠ 0 := by linarith
    have h1y_id : 1 + y = (1 + a_s) * (1 - x / 16) / (1 - a_s * (x / 16)) := by
      dsimp [y]; field_simp [hden_pos.ne', h16]; ring
    have h1y_pos : 0 < 1 + y := by
      rw [h1y_id]; exact div_pos (mul_pos (by linarith) (by linarith [hx.2])) hden_pos
    have hnum_lo : (7 * b / 8) * (31 / 32) ≤ (1 + a_s) * (1 - x / 16) :=
      mul_le_mul has_lo (by linarith [hx.2]) (by norm_num) (by linarith)
    have hnum_hi : (1 + a_s) * (1 - x / 16) ≤ (17 * b / 16) * (33 / 32) :=
      mul_le_mul has_hi (by linarith [hx.1]) (by linarith [hx.2]) (by positivity)
    have h1y_lo : (4 / 5) * b ≤ 1 + y := by
      have hden_b : (4 / 5) * b * (1 - a_s * (x / 16)) ≤ (4 / 5) * b * (33 / 32) :=
        mul_le_mul_of_nonneg_left hden_hi (by positivity)
      rw [h1y_id, le_div_iff₀ hden_pos]; linarith [hb_pos]
    have h1y_hi : 1 + y ≤ (6 / 5) * b := by
      have hden_b : (6 / 5) * b * (31 / 32) ≤ (6 / 5) * b * (1 - a_s * (x / 16)) :=
        mul_le_mul_of_nonneg_left hden_lo (by positivity)
      rw [h1y_id, div_le_iff₀ hden_pos]; linarith [hb_pos]
    have hRy_lo : b / 2 ≤ R_b * (1 + y) := by
      have hm := mul_le_mul hRb_gt.le h1y_lo (by positivity) hRb_pos.le; linarith
    have hRy_hi : R_b * (1 + y) ≤ (9 / 10) * b := by
      have hm := mul_le_mul hRb_lt.le h1y_hi h1y_pos.le (by positivity); linarith
    have hb_sq_lt : b ^ 2 < b / 16 := by nlinarith only [hb_pos, hb_lt]
    have hval : 1 / 4 - R_b * y = (1 / 4 + R_b) - R_b * (1 + y) := by ring
    dsimp [y] at hval hRy_lo hRy_hi; rw [hval]
    exact ⟨by linarith, by linarith⟩
  let y' : ℂ := ((16 : ℝ) : ℂ) * (-(slitHalfDiskMap ζ) ^ 2)
  have hy'_mem : y' ∈ ball (0 : ℂ) (1 / 30) := by
    rw [mem_ball_zero_iff]; dsimp [y']
    rw [norm_mul, norm_ofNat, norm_neg, norm_pow]; nlinarith [norm_nonneg (slitHalfDiskMap ζ)]
  have hHy'_eq : H y' = F₀ (ψ ζ) := by
    dsimp [H, y', ψ]; congr 2; push_cast; ring
  have hinterp := norm_le_rpow_of_bdd_ball_complex hH_an (by positivity) hH_bdd hM₀_pos
    (by rw [le_div_iff₀ (by positivity)]; nlinarith) hH_seg hy'_mem
  rw [hHy'_eq] at hinterp
  have hlog := Real.log_le_log (norm_pos_iff.mpr hne) hinterp
  have h2b_pos : 0 < 2 / b ^ 2 := by positivity
  rwa [Real.log_mul (Real.rpow_pos_of_pos hM₀_pos _).ne' (Real.rpow_pos_of_pos h2b_pos _).ne',
    Real.log_rpow hM₀_pos, Real.log_rpow h2b_pos] at hlog

/-- Parameter inequalities for the shifted-disk Möbius pullback and slit-half-disk preimage. -/
private lemma slit_param_bounds {b R_b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1 / 16)
    (hRb_lo : 3 / 4 - b ^ 2 < R_b) (hRb_upper : R_b < 3 / 4 - b ^ 2 / 2) :
    let a_s := ((b / 2 - 3 / 4) / R_b + (b - 3 / 4) / R_b) / 2
    let z'₀ := 1 / (4 * R_b)
    let a₀ := (a_s - z'₀) / (1 - a_s * z'₀)
    |a_s| < 1 ∧ 7 * b / 8 ≤ 1 + a_s ∧ 1 + a_s ≤ 17 * b / 16 ∧
      1 - a_s * z'₀ ≠ 0 ∧ 1 / 2 < -a₀ ∧ -a₀ < 1 ∧
      1 - b ≤ 1 - (3 / 2) * (1 - (-a₀)) ∧ 1 - (2 / 3) * (1 - (-a₀)) ≤ 1 - (2 / 15) * b := by
  intro a_s z'₀ a₀
  have hRb_gt : 1 / 2 < R_b := by linarith [show b ^ 2 < 1 / 4 by nlinarith]
  have hRb_lt : R_b < 3 / 4 := by linarith [sq_pos_of_pos hb_pos]
  have hRb_pos : 0 < R_b := by linarith
  have has_eq : a_s = (b / 2 - 3 / 4 + (b - 3 / 4)) / (2 * R_b) := by
    dsimp [a_s]; field_simp [hRb_pos.ne']
  have hb_sq_lt : b ^ 2 < b / 16 := by nlinarith
  have has_abs : |a_s| < 1 := abs_lt.mpr
    ⟨by rw [has_eq, lt_div_iff₀ (by positivity)]; nlinarith,
     by rw [has_eq, div_lt_iff₀ (by positivity)]; nlinarith⟩
  have has_plus1_le : 1 + a_s ≤ 17 * b / 16 := by
    rw [has_eq, one_add_div (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  have has_plus1_ge : 7 * b / 8 ≤ 1 + a_s := by
    rw [has_eq, one_add_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  have hz'₀_gt : 1 / 3 < z'₀ := by dsimp [z'₀]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hz'₀_lt : z'₀ < 1 / 2 := by dsimp [z'₀]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hden₀_gt : 5 / 4 < 1 - a_s * z'₀ := by nlinarith [abs_lt.mp has_abs]
  have hden₀_lt : 1 - a_s * z'₀ < 3 / 2 := by nlinarith [abs_lt.mp has_abs]
  have ha₀_plus1_gt : b / 5 < 1 + a₀ := by
    dsimp [a₀]; rw [one_add_div (by linarith), lt_div_iff₀ (by linarith)]; nlinarith
  have ha₀_plus1_lt : 1 + a₀ < (2 / 3) * b := by
    dsimp [a₀]; rw [one_add_div (by linarith), div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨has_abs, has_plus1_ge, has_plus1_le, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- Microscopic regime `0 < b < 1 / 16`: shifted-disk Poisson majorant combined with conformal
pullback to the slit half-disk and Poisson--Jensen harmonic majorization. -/
private lemma rpow_norm_zero_le_of_lt_sixteenth {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f)
    {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1 / 16)
    {M₀ : ℝ} (hM₀_pos : 0 < M₀) (hM₀_lt : M₀ < 1)
    (hM₀_bound : ∀ x ∈ Icc (1 - b) (1 - b / 2), ‖f (x : ℂ)‖ ≤ M₀) :
    ‖f 0‖ ^ ((12800 * Real.pi / (Real.log (3 / 2) / Real.log 2)) / b) ≤
      Real.exp (((12800 * Real.pi / (Real.log (3 / 2) / Real.log 2)) * 1404) / b) * M₀ := by
  by_cases hf0 : f 0 = 0
  · rw [hf0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.exp_nonneg _) hM₀_pos.le
  let F₀ : ℂ → ℂ := fun w ↦ f ((1 / 4 : ℂ) - w)
  obtain ⟨hF₀_maps, hF₀_an⟩ := shiftedDisk_maps_and_analytic hf
  have hF₀_quarter : F₀ ((1 / 4 : ℝ) : ℂ) = f 0 := by dsimp [F₀]; norm_num
  obtain ⟨R_b, hRb_ioo, U, hU_harm_Rb, hU_nonneg, hlogF₀_le_U, hU_quarter_le⟩ :=
    exists_shifted_disk_poisson_majorant hf hf0 hb_pos hb_lt
  have hRb_gt : 1 / 2 < R_b := by linarith [hRb_ioo.1, show b ^ 2 < 1 / 4 by nlinarith]
  have hRb_lt : R_b < 3 / 4 := by linarith [hRb_ioo.2, sq_pos_of_pos hb_pos]
  have hRb_pos : 0 < R_b := by linarith
  have hcb_Rb_sub : closedBall (0 : ℂ) R_b ⊆ ball (0 : ℂ) (3 / 4) := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff]; linarith
  let p : ℝ := (b / 2 - 3 / 4) / R_b; let q : ℝ := (b - 3 / 4) / R_b
  let a_s : ℝ := (p + q) / 2; let z'₀ : ℝ := 1 / (4 * R_b)
  let a₀ : ℝ := (a_s - z'₀) / (1 - a_s * z'₀)
  obtain ⟨has_abs, has_plus1_ge, has_plus1_le, hden₀_ne, hna₀_gt, hna₀_lt, hζ₀_b1, hζ₀_b2⟩ :=
    slit_param_bounds hb_pos hb_lt hRb_ioo.1 hRb_ioo.2
  obtain ⟨ζ₀, hζ₀_lo_raw, hζ₀_hi_raw, hζ₀_eq⟩ := exists_slitHalfDiskMap_eq_sqrt hna₀_gt hna₀_lt
  have hζ₀_lo : 1 - b ≤ ζ₀ := hζ₀_b1.trans hζ₀_lo_raw
  have hζ₀_hi : ζ₀ ≤ 1 - (2 / 15) * b := hζ₀_hi_raw.trans hζ₀_b2
  have hζ₀_pos : 0 < ζ₀ := by linarith
  let ψ : ℂ → ℂ := fun ζ ↦ (R_b : ℂ) * realMobiusDisk a_s (-(slitHalfDiskMap ζ) ^ 2)
  have hneg_sq_maps : MapsTo (fun ζ ↦ -(slitHalfDiskMap ζ) ^ 2)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, norm_neg, norm_pow]
    obtain ⟨_, hw_lt, _⟩ := slitHalfDiskMap_props hζ; nlinarith [norm_nonneg (slitHalfDiskMap ζ)]
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) R_b) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff]
    change ‖(R_b : ℂ) * realMobiusDisk a_s (-(slitHalfDiskMap ζ) ^ 2)‖ < R_b
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRb_pos]
    have hm := mem_ball_zero_iff.mp (realMobiusDisk_mapsTo_ball has_abs (hneg_sq_maps hζ))
    dsimp only at hm; nlinarith only [hm, hRb_pos]
  have hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ -(slitHalfDiskMap z) ^ 2) ζ :=
      ((analyticOnNhd_slitHalfDiskMap ζ hζ).pow 2).neg
    exact analyticAt_const.mul ((analyticOnNhd_realMobiusDisk has_abs _ (hneg_sq_maps hζ)).comp
      (g := realMobiusDisk a_s) (f := fun z : ℂ ↦ -(slitHalfDiskMap z) ^ 2) h1)
  have hψ_ζ₀ : ψ (ζ₀ : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
    change (R_b : ℂ) * realMobiusDisk a_s (-(slitHalfDiskMap (ζ₀ : ℂ)) ^ 2) = ((1 / 4 : ℝ) : ℂ)
    rw [hζ₀_eq, ← ofReal_pow, Real.sq_sqrt (by linarith), ← ofReal_neg, neg_neg]
    rw [realMobiusDisk_real, realMobiusDisk_involutive (by nlinarith [abs_lt.mp has_abs]) hden₀_ne,
      ← ofReal_mul, ofReal_inj]
    field_simp [hRb_pos.ne']
  let G : ℂ → ℂ := fun ζ ↦ F₀ (ψ ζ)
  have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) := fun ζ hζ ↦
    (hF₀_an _ (hcb_Rb_sub (ball_subset_closedBall (hψ_maps hζ)))).comp (hψ_an ζ hζ)
  have hG_ζ₀ : G (ζ₀ : ℂ) = f 0 := by dsimp [G]; rw [hψ_ζ₀, hF₀_quarter]
  obtain ⟨r, hr_ioo, hG_sph_ne⟩ := exists_zero_free_radius hG_an
    (by linarith : 1 - b / 16 < 1 - b / 32)
    (by linarith : 1 - b / 32 < 1) (by rw [abs_of_pos hζ₀_pos]; linarith)
    (by rw [hG_ζ₀]; exact hf0)
  obtain ⟨G_U, hGU_an, hGU_re⟩ := hU_harm_Rb.exists_analyticOnNhd_ball_re_eq
  let U_holo : ℂ → ℝ := fun z ↦ (G_U (ψ z)).re
  have hUψ_harm : HarmonicOnNhd U_holo (ball (0 : ℂ) 1) := fun ζ hζ ↦
    ((hGU_an _ (hψ_maps hζ)).comp (hψ_an ζ hζ)).harmonicAt_re
  have hUψ_eq : ∀ ζ ∈ ball (0 : ℂ) 1, U_holo ζ = U (ψ ζ) := fun ζ hζ ↦ hGU_re (hψ_maps hζ)
  have hlog_comb := tent_poisson_lower_bound hb_pos hb_lt hr_ioo hζ₀_lo hζ₀_hi hM₀_pos hM₀_lt
    hG_an hG_sph_ne (by rw [hG_ζ₀]; exact hf0) hUψ_harm
    (fun ζ hζ ↦ by rw [hUψ_eq ζ hζ]; exact hU_nonneg _ (hψ_maps hζ))
    (by rw [hUψ_eq _ (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hζ₀_pos]
          linarith), hψ_ζ₀]; exact hU_quarter_le)
    (fun ζ hζ ↦ by rw [hUψ_eq ζ hζ]; exact hlogF₀_le_U _ (hψ_maps hζ))
    (fun ζ hζ hnear ↦ small_arc_log_bound hf hb_pos hb_lt hRb_ioo.1 hRb_ioo.2 has_abs
      has_plus1_ge has_plus1_le hM₀_pos hM₀_lt hM₀_bound
      (by have hm := mem_sphere_zero_iff_norm.mp hζ; rw [mem_ball_zero_iff]; linarith [hr_ioo.2])
      (by linarith) (hG_sph_ne ζ hζ))
  rw [hG_ζ₀] at hlog_comb
  let η₀ : ℝ := Real.log (3 / 2) / Real.log 2
  let κ : ℝ := η₀ / (12800 * Real.pi)
  have hκ_pos : 0 < κ := by dsimp [κ, η₀]; positivity
  let C₁ : ℝ := 12800 * Real.pi / η₀
  let C₂ : ℝ := (C₁ * 1404) / b
  have hmul : (C₁ / b) * Real.log ‖f 0‖ ≤ C₂ + Real.log M₀ := by
    have h1 := mul_le_mul_of_nonneg_left hlog_comb (show 0 ≤ C₁ / b by positivity)
    have h2 : (C₁ / b) * ((Real.log (3 / 2) / Real.log 2) / (12800 * Real.pi) * b *
        Real.log M₀) = Real.log M₀ := by
      have hκb : (Real.log (3 / 2) / Real.log 2) / (12800 * Real.pi) * b = κ * b := rfl
      rw [hκb]; dsimp [C₁, κ]; field_simp [(by positivity : η₀ ≠ 0), hb_pos.ne']
    have h3 : (C₁ / b) * 1404 = C₂ := by dsimp [C₂]; ring
    linarith
  rw [← Real.log_rpow (norm_pos_iff.mpr hf0), ← Real.log_exp C₂,
    ← Real.log_mul (Real.exp_pos _).ne' hM₀_pos.ne'] at hmul
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (norm_pos_iff.mpr hf0) _)
    (mul_pos (Real.exp_pos _) hM₀_pos)).mp hmul

/-! ### Public radial interval lower bounds and witnesses -/

/-- **Borwein--Erdélyi--Kós Radial Interval Lower Bound**: there exist absolute constants
`c₁ > 0` and `c₂ > 0` such that every function `f` in `Complex.IsDiskGrowth 1` and every
`b ∈ (0, 1]` satisfy
`‖f 0‖ ^ (c₁ / b) ≤ Real.exp (c₂ / b) * sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc (1 - b) (1 - b / 2))`.
-/
theorem IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc_half :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {f : ℂ → ℂ}, IsDiskGrowth 1 f → ∀ {b : ℝ}, b ∈ Ioc 0 1 →
      ‖f 0‖ ^ (c₁ / b) ≤
        Real.exp (c₂ / b) * sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - b) (1 - b / 2)) := by
  let c₁_mac : ℝ := 2 * Real.log 28
  let c₁_mic : ℝ := 12800 * Real.pi / (Real.log (3 / 2) / Real.log 2)
  let c₁ : ℝ := max c₁_mac c₁_mic
  let c₂ : ℝ := max (c₁_mac * Real.log 11000) (c₁_mic * 1404)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by
    dsimp [c₁_mac]; have := Real.log_pos (by norm_num : (1 : ℝ) < 28); linarith) (le_max_left _ _)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by
    dsimp [c₁_mac]; have := Real.log_pos (by norm_num : (1 : ℝ) < 28)
    have := Real.log_pos (by norm_num : (1 : ℝ) < 11000); positivity) (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun {f} hf {b} hb ↦ ?_⟩
  have hb_pos : 0 < b := hb.1; have hb_le1 : b ≤ 1 := hb.2
  let M₀ : ℝ := sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - b) (1 - b / 2))
  have hI_sub : Icc (1 - b) (1 - b / 2) ⊆ {x : ℝ | (x : ℂ) ∈ ball (0 : ℂ) 1} := fun x hx ↦ by
    rw [mem_ofPred_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖f x‖) (Icc (1 - b) (1 - b / 2)) :=
    continuous_norm.comp_continuousOn
      (hf.analyticOnNhd.continuousOn.comp continuous_ofReal.continuousOn hI_sub)
  have hbdd : BddAbove ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - b) (1 - b / 2)) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hM₀_bound : ∀ x ∈ Icc (1 - b) (1 - b / 2), ‖f (x : ℂ)‖ ≤ M₀ := fun x hx ↦
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hM₀_nonneg : 0 ≤ M₀ :=
    (norm_nonneg _).trans (hM₀_bound (1 - b) (left_mem_Icc.mpr (by linarith)))
  by_cases hM₀_ge1 : 1 ≤ M₀
  · calc ‖f 0‖ ^ (c₁ / b) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hf.norm_zero_le (by positivity)
      _ = 1 * 1 := by norm_num
      _ ≤ Real.exp (c₂ / b) * M₀ :=
        mul_le_mul (Real.one_le_exp (by positivity)) hM₀_ge1 zero_le_one (Real.exp_pos _).le
  push Not at hM₀_ge1
  by_cases hM₀_le0 : M₀ ≤ 0
  · have hM₀_eq0 : M₀ = 0 := le_antisymm hM₀_le0 hM₀_nonneg
    have hzero_on : ∀ x ∈ Icc (1 - b) (1 - b / 2), f (x : ℂ) = 0 := fun x hx ↦
      norm_le_zero_iff.mp (hM₀_eq0 ▸ hM₀_bound x hx)
    let mid : ℂ := ((1 - 3 * b / 4 : ℝ) : ℂ)
    have hmid_ball : mid ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hacc : mid ∈ closure ({z : ℂ | f z = 0} \ {mid}) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      let δ : ℝ := min (b / 4) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨((1 - 3 * b / 4 + δ : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ofPred_eq]; apply hzero_on; dsimp [δ]
        exact ⟨by linarith [min_le_left (b / 4) (ε / 2)], by linarith [min_le_left (b / 4) (ε / 2)]⟩
      · intro heq; have hre := congrArg Complex.re heq; simp [mid] at hre; linarith
      · rw [dist_eq_norm, show mid - ((1 - 3 * b / 4 + δ : ℝ) : ℂ) = ((-δ : ℝ) : ℂ) by
          dsimp [mid]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    have hf0 : f 0 = 0 := hf.analyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure
      (convex_ball (0 : ℂ) 1).isPreconnected hmid_ball hacc (mem_ball_self zero_lt_one)
    change ‖f 0‖ ^ (c₁ / b) ≤ Real.exp (c₂ / b) * M₀
    rw [hf0, norm_zero, Real.zero_rpow (by positivity), hM₀_eq0, mul_zero]
  push Not at hM₀_le0
  by_cases hf0 : f 0 = 0
  · change ‖f 0‖ ^ (c₁ / b) ≤ Real.exp (c₂ / b) * M₀
    rw [hf0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.exp_pos _).le hM₀_nonneg
  by_cases hb_ge16 : 1 / 16 ≤ b
  · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hf0) hf.norm_zero_le
      (div_le_div_of_nonneg_right (le_max_left _ _) hb_pos.le)).trans
      ((rpow_norm_zero_le_of_ge_sixteenth hf hb_ge16 hb_le1 hM₀_le0 hM₀_ge1 hM₀_bound).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (le_max_left _ _) hb_pos.le)) hM₀_nonneg))
  · push Not at hb_ge16
    exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hf0) hf.norm_zero_le
      (div_le_div_of_nonneg_right (le_max_right _ _) hb_pos.le)).trans
      ((rpow_norm_zero_le_of_lt_sixteenth hf hb_pos hb_ge16 hM₀_le0 hM₀_ge1 hM₀_bound).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (le_max_right _ _) hb_pos.le)) hM₀_nonneg))

private lemma rpow_norm_zero_le_of_superset {S : ℝ → Set ℝ}
    (hsub : ∀ {b : ℝ}, b ∈ Ioc 0 1 → Icc (1 - b) (1 - b / 2) ⊆ S b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {f : ℂ → ℂ}, IsDiskGrowth 1 f → ∀ {b : ℝ}, b ∈ Ioc 0 1 →
      BddAbove ((fun x : ℝ ↦ ‖f x‖) '' S b) →
      ‖f 0‖ ^ (c₁ / b) ≤ Real.exp (c₂ / b) * sSup ((fun x : ℝ ↦ ‖f x‖) '' S b) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hmain⟩ := IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc_half
  refine ⟨c₁, hc₁, c₂, hc₂, fun {f} hf {b} hb hbdd ↦ (hmain hf hb).trans ?_⟩
  have hne : ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - b) (1 - b / 2)).Nonempty :=
    (nonempty_Icc.mpr (by linarith [hb.1])).image _
  exact mul_le_mul_of_nonneg_left
    (csSup_le_csSup hbdd hne (image_mono (hsub hb))) (Real.exp_pos _).le

/-- Radial interval lower bound on `[1 - b, 1)` under the `BddAbove` totalization guard for
`csSup`. -/
theorem IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Ico :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {f : ℂ → ℂ}, IsDiskGrowth 1 f → ∀ {b : ℝ}, b ∈ Ioc 0 1 →
      BddAbove ((fun x : ℝ ↦ ‖f x‖) '' Ico (1 - b) 1) →
      ‖f 0‖ ^ (c₁ / b) ≤
        Real.exp (c₂ / b) * sSup ((fun x : ℝ ↦ ‖f x‖) '' Ico (1 - b) 1) :=
  rpow_norm_zero_le_of_superset fun hb _ hx ↦ ⟨hx.1, by linarith [hb.1, hx.2]⟩

/-- Radial interval lower bound on `[1 - b, 1]` under the `BddAbove` totalization guard for
`csSup`. -/
theorem IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {f : ℂ → ℂ}, IsDiskGrowth 1 f → ∀ {b : ℝ}, b ∈ Ioc 0 1 →
      BddAbove ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - b) 1) →
      ‖f 0‖ ^ (c₁ / b) ≤
        Real.exp (c₂ / b) * sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - b) 1) :=
  rpow_norm_zero_le_of_superset fun hb _ hx ↦ ⟨hx.1, by linarith [hb.1, hx.2]⟩

/-- Rescaled radial interval lower bound on `[1 - 5 * a / 4, 1 - a]` for normalized functions
`f ∈ Complex.IsDiskGrowth M` (`1 ≤ M`, `‖f 0‖ = 1`). -/
theorem IsDiskGrowth.exp_neg_div_le_sSup_Icc_sub_five_fourths :
    ∃ c₃ > 0, ∀ {M : ℝ}, 1 ≤ M → ∀ {f : ℂ → ℂ}, IsDiskGrowth M f → ‖f 0‖ = 1 →
      ∀ {a : ℝ}, a ∈ Ioc 0 (4 / 5) →
      (Real.exp 1 * M) ^ (-c₃ / a) ≤
        sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - 5 * a / 4) (1 - a)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hmain⟩ := IsDiskGrowth.rpow_norm_zero_le_exp_mul_sSup_Icc
  let c₃ : ℝ := max (4 * c₁) (4 * c₂)
  refine ⟨c₃, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {M} hM {f} hf hf0 {a} ha ↦ ?_⟩
  have ha_pos : 0 < a := ha.1; have ha_le : a ≤ 4 / 5 := ha.2
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let g : ℂ → ℂ := fun z ↦ f (((1 - a : ℝ) : ℂ) * z) / (M : ℂ)
  have hg_growth : IsDiskGrowth 1 g := by
    have hcomp := hf.comp_mul_of_norm_le_one (r := ((1 - a : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
    exact hcomp.div_const hM_pos
  let b : ℝ := a / 4
  have hb_mem : b ∈ Ioc 0 1 := ⟨by positivity, by dsimp [b]; linarith⟩
  have hI_f_sub : Icc (1 - 5 * a / 4) (1 - a) ⊆ {x : ℝ | (x : ℂ) ∈ ball (0 : ℂ) 1} := fun x hx ↦ by
    rw [mem_ofPred_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbdd_f : BddAbove ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - 5 * a / 4) (1 - a)) :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn
      (hf.analyticOnNhd.continuousOn.comp continuous_ofReal.continuousOn hI_f_sub))).bddAbove
  let S : ℝ := sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc (1 - 5 * a / 4) (1 - a))
  have hg_bound : ∀ x ∈ Icc (1 - b) 1, ‖g x‖ ≤ S / M := by
    intro x hx; dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, ← ofReal_mul]
    refine div_le_div_of_nonneg_right (le_csSup hbdd_f ⟨(1 - a) * x, ⟨?_, ?_⟩, rfl⟩) hM_pos.le
    · dsimp [b] at hx; nlinarith [hx.1, hx.2]
    · nlinarith [hx.1, hx.2]
  have hbdd_g : BddAbove ((fun x : ℝ ↦ ‖g x‖) '' Icc (1 - b) 1) :=
    ⟨S / M, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hg_bound x hx⟩
  have hsup_g_le : sSup ((fun x : ℝ ↦ ‖g x‖) '' Icc (1 - b) 1) ≤ S / M :=
    csSup_le ((nonempty_Icc.mpr (by dsimp [b]; linarith)).image _)
      (fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hg_bound x hx)
  have hstep := hmain hg_growth hb_mem hbdd_g
  have hg0 : ‖g 0‖ = 1 / M := by
    dsimp [g]; rw [mul_zero, norm_div, hf0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
  rw [hg0] at hstep
  have hstep' : (1 / M) ^ (c₁ / b) ≤ Real.exp (c₂ / b) * (S / M) :=
    hstep.trans (mul_le_mul_of_nonneg_left hsup_g_le (Real.exp_pos _).le)
  have hrearr : M * Real.exp (-(c₂ / b)) * (1 / M) ^ (c₁ / b) ≤ S := by
    have hmul := mul_le_mul_of_nonneg_left hstep' (show 0 ≤ M * Real.exp (-(c₂ / b)) by positivity)
    have hcancel : M * Real.exp (-(c₂ / b)) * (Real.exp (c₂ / b) * (S / M)) = S := by
      calc M * Real.exp (-(c₂ / b)) * (Real.exp (c₂ / b) * (S / M))
          = (M * (S / M)) * (Real.exp (-(c₂ / b)) * Real.exp (c₂ / b)) := by ring
        _ = S * Real.exp (-(c₂ / b) + c₂ / b) := by
            rw [mul_div_cancel₀ _ hM_pos.ne', ← Real.exp_add]
        _ = S := by simp
    linarith
  have hexp_part : Real.exp (-c₃ / a) ≤ Real.exp (-(c₂ / b)) := by
    apply Real.exp_le_exp.mpr
    rw [show c₂ / b = (4 * c₂) / a by dsimp [b]; field_simp [ha_pos.ne'], neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right (le_max_right _ _) ha_pos.le)
  have hM_part : M ^ (-c₃ / a) ≤ M * (1 / M) ^ (c₁ / b) := by
    rw [one_div, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    have h2 : M ^ (-c₃ / a) ≤ M ^ (-(c₁ / b)) := by
      apply Real.rpow_le_rpow_of_exponent_le hM
      rw [show c₁ / b = (4 * c₁) / a by dsimp [b]; field_simp [ha_pos.ne'], neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (le_max_left _ _) ha_pos.le)
    calc M ^ (-c₃ / a) ≤ M ^ (-(c₁ / b)) := h2
      _ = 1 * M ^ (-(c₁ / b)) := (one_mul _).symm
      _ ≤ M * M ^ (-(c₁ / b)) := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hM_pos.le _)
  have hprod_le : (Real.exp 1 * M) ^ (-c₃ / a) ≤ M * Real.exp (-(c₂ / b)) * (1 / M) ^ (c₁ / b) := by
    rw [Real.mul_rpow (Real.exp_pos 1).le hM_pos.le, ← Real.exp_mul, one_mul]
    calc Real.exp (-c₃ / a) * M ^ (-c₃ / a)
        ≤ Real.exp (-(c₂ / b)) * (M * (1 / M) ^ (c₁ / b)) :=
          mul_le_mul hexp_part hM_part (Real.rpow_nonneg hM_pos.le _) (Real.exp_pos _).le
      _ = M * Real.exp (-(c₂ / b)) * (1 / M) ^ (c₁ / b) := by ring
  exact hprod_le.trans hrearr

/-- Non-vacuity witness: the constant function `1` lies in `Complex.IsDiskGrowth 1` and saturates
the normalized bound `‖f 0‖ ^ (c₁ / b) = 1 ≤ Real.exp (c₂ / b) * 1`. -/
theorem isDiskGrowth_one_rpow_witness {c₁ c₂ b : ℝ} (_hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hb : b ∈ Ioc 0 1) :
    IsDiskGrowth 1 (fun _ : ℂ ↦ (1 : ℂ)) ∧
      ‖(fun _ : ℂ ↦ (1 : ℂ)) 0‖ ^ (c₁ / b) ≤
        Real.exp (c₂ / b) *
          sSup ((fun x : ℝ ↦ ‖(fun _ : ℂ ↦ (1 : ℂ)) x‖) '' Icc (1 - b) (1 - b / 2)) := by
  refine ⟨isDiskGrowth_one, ?_⟩
  have hb_pos : 0 < b := hb.1
  have himg : ((fun x : ℝ ↦ ‖(fun _ : ℂ ↦ (1 : ℂ)) x‖) '' Icc (1 - b) (1 - b / 2)) = {1} := by
    ext y; simp only [mem_image, norm_one, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1 - b, left_mem_Icc.mpr (by linarith), h.symm⟩⟩
  rw [himg, csSup_singleton, norm_one, Real.one_rpow, mul_one]
  exact Real.one_le_exp (by positivity)

/-- Decay-rate sharpness witness: for every `n : ℕ` and `b ∈ (0, 1]`, the polynomial
`f_n(z) = ((1 + z) / 2) ^ n` lies in `Complex.IsDiskGrowth 1`, satisfies `‖f_n 0‖ = (1 / 2) ^ n`,
and has interval supremum on `[1 - b, 1 - b / 2]` bounded above by `(1 - b / 4) ^ n`. -/
theorem isDiskGrowth_monomial_rpow_witness (n : ℕ) {b : ℝ} (hb : b ∈ Ioc 0 1) :
    IsDiskGrowth 1 (fun z : ℂ ↦ ((1 + z) / 2) ^ n) ∧
      ‖(fun z : ℂ ↦ ((1 + z) / 2) ^ n) 0‖ = (1 / 2 : ℝ) ^ n ∧
      sSup ((fun x : ℝ ↦ ‖(fun z : ℂ ↦ ((1 + z) / 2) ^ n) x‖) '' Icc (1 - b) (1 - b / 2)) ≤
        (1 - b / 4) ^ n := by
  have hb_pos : 0 < b := hb.1; have hb_le1 : b ≤ 1 := hb.2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ (((analyticAt_const.add analyticAt_id).div_const).pow n), ?_⟩
    intro z hz; rw [mem_ball_zero_iff] at hz
    have hbase : ‖(1 + z) / 2‖ ≤ 1 := by
      rw [norm_div, norm_ofNat, div_le_one (by norm_num)]
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    rw [norm_pow, le_div_iff₀ (sub_pos.mpr hz)]
    have hmul : ‖(1 + z) / 2‖ ^ n * (1 - ‖z‖) ≤ 1 * (1 - ‖z‖) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hbase) (sub_nonneg.mpr hz.le)
    exact hmul.trans (by linarith [norm_nonneg z])
  · simp [norm_pow]
  · apply csSup_le ((nonempty_Icc.mpr (by linarith)).image _)
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show ((1 + (x : ℂ)) / 2) = (((1 + x) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]

end Complex
