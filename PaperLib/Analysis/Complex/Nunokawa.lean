module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Nunokawa's Non-Carathéodory Lemma and Sectorial Starlikeness

Reusable geometric function theory infrastructure on `Metric.ball (0 : ℂ) R`:
sectorial argument bounds and Euclidean disc-in-sector inclusions, principal power argument scaling,
minimum-modulus zero extraction, logarithmic-derivative pole blow-up and half-plane nonvanishing,
boundary-crossing existence, Nunokawa's Non-Carathéodory Lemma (1992) via the Cayley transform and
Jack's Lemma, and the classical Alexander–Marx inclusion $\mathcal{C} \subseteq \mathcal{S}^\star$.

## Main declarations

- `PaperLib.Complex.arg_eq_arctan_of_re_pos`, `PaperLib.Complex.abs_arg_lt_iff_of_re_pos`,
  `PaperLib.Complex.abs_arg_le_iff_of_re_pos`, `PaperLib.Complex.mem_sector_of_norm_sub_lt`,
  `PaperLib.Complex.mem_sector_of_norm_sub_le`, `PaperLib.Complex.arg_cpow_of_re_pos`,
  `PaperLib.Complex.abs_arg_cpow_of_re_pos`.
- `PaperLib.Complex.exists_min_norm_zero_of_exists_eq_zero`,
  `PaperLib.Complex.exists_re_lt_mul_deriv_div_of_exists_eq_zero`,
  `PaperLib.Complex.exists_gt_re_mul_deriv_div_of_exists_eq_zero`,
  `PaperLib.Complex.ne_zero_of_re_add_mul_deriv_div_pos`,
  `PaperLib.Complex.ne_zero_of_re_sub_mul_deriv_div_pos`,
  `PaperLib.Complex.exists_re_neg_near_zero_of_analytic`.
- `PaperLib.Complex.exists_boundary_re_zero_of_not_re_pos`, `PaperLib.Complex.nunokawa_lemma_ball`,
  `PaperLib.Complex.nunokawa_lemma`, `PaperLib.Complex.exists_nunokawa_witness_poly`,
  `PaperLib.Complex.not_nunokawa_of_zero_at_boundary`.
- `PaperLib.Complex.IsConvexAnalytic.isStarlikeOfOrder_zero`.

## References

* Molla Basir Ahamed, Partha Pratim Roy, *The third Hankel determinant for inverse coefficients
  of starlike functions of order 1/2*, arXiv:2307.02746 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Complex

open _root_.Complex Filter Metric Set Topology

/-! ### 1. Sectorial argument geometry and principal power scaling -/

section SectorGeometry

private lemma abs_arctan_eq (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]
  · rw [abs_of_neg (Real.arctan_lt_zero.mpr hx), abs_of_neg hx, Real.arctan_neg]

private lemma sector_sq_identity (u c θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    u ^ 2 * Real.tan θ ^ 2 + (u - c) ^ 2 - (c * Real.sin θ) ^ 2 =
      (u / Real.cos θ - c * Real.cos θ) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hcos]
  linear_combination (u ^ 2 - c ^ 2 * Real.cos θ ^ 2) * hsc

private lemma sector_re_pos_and_ne_zero {w : ℂ} {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) (hw : ‖w - (c : ℂ)‖ ≤ c * Real.sin θ) : 0 < w.re ∧ w ≠ 0 := by
  have hsin : Real.sin θ < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hθ
  have hre : c - w.re ≤ ‖w - (c : ℂ)‖ := by
    rw [← norm_sub_rev (c : ℂ) w]
    simpa [sub_re, ofReal_re] using re_le_norm ((c : ℂ) - w)
  have hw_re : 0 < w.re := by nlinarith
  exact ⟨hw_re, fun h ↦ by simp [h] at hw_re⟩

private lemma sector_im_sq_sub_re_sq {w : ℂ} {c θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ‖w - (c : ℂ)‖ ^ 2 = (w.re - c) ^ 2 + w.im ^ 2 ∧
      w.im ^ 2 - w.re ^ 2 * Real.tan θ ^ 2 ≤ ‖w - (c : ℂ)‖ ^ 2 - (c * Real.sin θ) ^ 2 := by
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ⟩).ne'
  have hnorm : ‖w - (c : ℂ)‖ ^ 2 = (w.re - c) ^ 2 + w.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  refine ⟨hnorm, ?_⟩
  have hid := sector_sq_identity w.re c θ hcos
  have hsq : 0 ≤ (w.re / Real.cos θ - c * Real.cos θ) ^ 2 := sq_nonneg _
  linarith

/-- For `w : ℂ` in the open right half-plane `0 < w.re`, `w.arg = Real.arctan (w.im / w.re)`. -/
theorem arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w.arg = Real.arctan (w.im / w.re) := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  rw [← tan_arg w, Real.arctan_tan h.1 h.2]

/-- Sectorial argument characterization for `0 < w.re` and `0 < θ < π / 2`:
`|w.arg| < θ ↔ |w.im / w.re| < Real.tan θ`. -/
theorem abs_arg_lt_iff_of_re_pos {w : ℂ} {θ : ℝ} (hw : 0 < w.re) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) : |w.arg| < θ ↔ |w.im / w.re| < Real.tan θ := by
  rw [arg_eq_arctan_of_re_pos hw, abs_arctan_eq]
  conv_lhs => rw [← Real.arctan_tan (by linarith [Real.pi_pos]) hθ]
  exact Real.arctan_lt_arctan_iff

/-- Closed sectorial argument characterization for `0 < w.re` and `0 < θ < π / 2`:
`|w.arg| ≤ θ ↔ |w.im / w.re| ≤ Real.tan θ`. -/
theorem abs_arg_le_iff_of_re_pos {w : ℂ} {θ : ℝ} (hw : 0 < w.re) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) : |w.arg| ≤ θ ↔ |w.im / w.re| ≤ Real.tan θ := by
  rw [arg_eq_arctan_of_re_pos hw, abs_arctan_eq]
  conv_lhs => rw [← Real.arctan_tan (by linarith [Real.pi_pos]) hθ]
  exact Real.arctan_le_arctan_iff

/-- Open Euclidean disc-in-sector inclusion: for `c > 0` and `0 < θ < π / 2`, the open disc
`‖w - c‖ < c * sin θ` lies inside `{w : ℂ | 0 < w.re ∧ w ≠ 0 ∧ |w.arg| < θ}`. -/
theorem mem_sector_of_norm_sub_lt {w : ℂ} {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) (hw : ‖w - (c : ℂ)‖ < c * Real.sin θ) :
    0 < w.re ∧ w ≠ 0 ∧ |w.arg| < θ := by
  obtain ⟨hw_re, hw_ne⟩ := sector_re_pos_and_ne_zero hc hθ0 hθ hw.le
  refine ⟨hw_re, hw_ne, (abs_arg_lt_iff_of_re_pos hw_re hθ0 hθ).mpr ?_⟩
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ
  have hsq : ‖w - (c : ℂ)‖ ^ 2 < (c * Real.sin θ) ^ 2 :=
    pow_lt_pow_left₀ hw (norm_nonneg _) (by decide : 2 ≠ 0)
  have him_lt : w.im ^ 2 < w.re ^ 2 * Real.tan θ ^ 2 := by
    linarith [(sector_im_sq_sub_re_sq (w := w) (c := c) hθ0 hθ).2]
  have hdiv : (w.im / w.re) ^ 2 < (Real.tan θ) ^ 2 := by
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hw_re)]; linarith
  rw [← abs_of_pos htan]
  exact sq_lt_sq.mp hdiv

/-- Closed Euclidean disc-in-sector inclusion: for `c > 0` and `0 < θ < π / 2`, the closed disc
`‖w - c‖ ≤ c * sin θ` lies inside `{w : ℂ | 0 < w.re ∧ w ≠ 0 ∧ |w.arg| ≤ θ}`. -/
theorem mem_sector_of_norm_sub_le {w : ℂ} {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) (hw : ‖w - (c : ℂ)‖ ≤ c * Real.sin θ) :
    0 < w.re ∧ w ≠ 0 ∧ |w.arg| ≤ θ := by
  obtain ⟨hw_re, hw_ne⟩ := sector_re_pos_and_ne_zero hc hθ0 hθ hw
  refine ⟨hw_re, hw_ne, (abs_arg_le_iff_of_re_pos hw_re hθ0 hθ).mpr ?_⟩
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ
  have hsq : ‖w - (c : ℂ)‖ ^ 2 ≤ (c * Real.sin θ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw 2
  have him_le : w.im ^ 2 ≤ w.re ^ 2 * Real.tan θ ^ 2 := by
    linarith [(sector_im_sq_sub_re_sq (w := w) (c := c) hθ0 hθ).2]
  have hdiv : (w.im / w.re) ^ 2 ≤ (Real.tan θ) ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hw_re)]; linarith
  rw [← abs_of_pos htan]
  exact sq_le_sq.mp hdiv

/-- Principal power argument scaling for `0 < w.re` and `|α| ≤ 1`:
`(w ^ (α : ℂ)).arg = α * w.arg`. -/
theorem arg_cpow_of_re_pos {w : ℂ} {α : ℝ} (hw : 0 < w.re) (hα : |α| ≤ 1) :
    (w ^ (α : ℂ)).arg = α * w.arg := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hprod : |α * w.arg| < Real.pi := by
    calc |α * w.arg| = |α| * |w.arg| := abs_mul α w.arg
      _ ≤ 1 * |w.arg| := mul_le_mul_of_nonneg_right hα (abs_nonneg _)
      _ = |w.arg| := one_mul _
      _ < Real.pi / 2 := harg
      _ < Real.pi := half_lt_self Real.pi_pos
  have him : (Complex.log w * (α : ℂ)).im = α * w.arg := by
    simp [mul_im, Complex.log_im, mul_comm]
  have him_bounds := abs_lt.mp (him ▸ hprod)
  rw [cpow_def_of_ne_zero hw_ne, ← Complex.log_im, Complex.log_exp him_bounds.1 him_bounds.2.le,
    him]

/-- Absolute argument scaling for principal real powers when `0 < w.re` and `|α| ≤ 1`:
`|(w ^ (α : ℂ)).arg| = |α| * |w.arg|`. -/
theorem abs_arg_cpow_of_re_pos {w : ℂ} {α : ℝ} (hw : 0 < w.re) (hα : |α| ≤ 1) :
    |(w ^ (α : ℂ)).arg| = |α| * |w.arg| := by
  rw [arg_cpow_of_re_pos hw hα, abs_mul]

end SectorGeometry

/-! ### 2. Minimum-modulus zeros, logarithmic-derivative pole blow-up, and nonvanishing -/

section PoleBlowUp

private lemma exists_ball_pos_of_continuousOn {f : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.ball 0 R)) (hf0 : 0 < f 0) :
    ∃ δ > 0, ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 < f z :=
  Metric.eventually_nhds_iff.mp
    ((hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).eventually (lt_mem_nhds hf0))

/-- **Minimum-modulus zero extraction**: if `g` is holomorphic on `Metric.ball (0 : ℂ) R`
(`0 < R`) with `g 0 ≠ 0` and has a zero in `Metric.ball 0 R`, then it has a zero `z₁` of minimal
modulus (`0 < ‖z₁‖ < R`) such that `g` is nowhere vanishing on `Metric.ball 0 ‖z₁‖`. -/
theorem exists_min_norm_zero_of_exists_eq_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0)
    (hex : ∃ z ∈ Metric.ball (0 : ℂ) R, g z = 0) :
    ∃ z₁ ∈ Metric.ball (0 : ℂ) R,
      0 < ‖z₁‖ ∧ g z₁ = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) ‖z₁‖, g z ≠ 0 := by
  obtain ⟨w, hw, hgw⟩ := hex
  have hw_lt : ‖w‖ < R := mem_ball_zero_iff.mp hw
  let S : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) ‖w‖ | g z = 0}
  have hg_cont : ContinuousOn g (Metric.closedBall 0 ‖w‖) :=
    (hg.mono (Metric.closedBall_subset_ball hw_lt)).continuousOn
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : ℂ) ‖w‖).of_isClosed_subset
    (hg_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) fun _ hz ↦ hz.1
  have hw_S : w ∈ S := ⟨mem_closedBall_zero_iff.mpr le_rfl, hgw⟩
  obtain ⟨z₁, hz₁_S, hz₁_min⟩ := hS_compact.exists_isMinOn ⟨w, hw_S⟩ continuous_norm.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_pos_of_continuousOn hR hg.continuousOn.norm
    (norm_pos_iff.mpr hg0)
  have hz₁_pos : 0 < ‖z₁‖ := by
    by_contra hle; push Not at hle
    have hmem : z₁ ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (hle.trans_lt hδ_pos)
    have hnorm := hδ z₁ hmem
    rw [hz₁_S.2, norm_zero] at hnorm
    exact lt_irrefl 0 hnorm
  refine ⟨z₁, Metric.closedBall_subset_ball hw_lt hz₁_S.1, hz₁_pos, hz₁_S.2, fun z hz hgz ↦ ?_⟩
  have hz_S : z ∈ S := ⟨mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans
    (mem_closedBall_zero_iff.mp hz₁_S.1)), hgz⟩
  exact (mem_ball_zero_iff.mp hz).not_ge (hz₁_min hz_S)

private lemma exists_pow_mul_analyticAt_of_eq_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R) (hgz₁ : g z₁ = 0) :
    ∃ (n : ℕ) (g₁ : ℂ → ℂ), AnalyticAt ℂ g₁ z₁ ∧ g₁ z₁ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₁, g z = (z - z₁) ^ (n + 1) * g₁ z := by
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R) := hg.analyticOnNhd isOpen_ball
  have h0_ord : analyticOrderAt g 0 ≠ ⊤ := by
    rw [(hg_an 0 (mem_ball_self hR)).analyticOrderAt_eq_zero.mpr hg0]
    exact ENat.zero_ne_top
  have hz₁_ne_top : analyticOrderAt g z₁ ≠ ⊤ :=
    hg_an.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) R).isPreconnected
      (mem_ball_self hR) hz₁ h0_ord
  have hz₁_ne_zero : analyticOrderAt g z₁ ≠ 0 :=
    (hg_an z₁ hz₁).analyticOrderAt_ne_zero.mpr hgz₁
  have hm_ne : analyticOrderNatAt g z₁ ≠ 0 := by
    intro hm0
    have heq := Nat.cast_analyticOrderNatAt hz₁_ne_top
    rw [hm0, Nat.cast_zero] at heq
    exact hz₁_ne_zero heq.symm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hord : analyticOrderAt g z₁ = ((n + 1 : ℕ) : ℕ∞) := by
    rw [← Nat.cast_analyticOrderNatAt hz₁_ne_top, hn]
  obtain ⟨g₁, hg₁_an, hg₁_ne, hfg⟩ := (hg_an z₁ hz₁).analyticOrderAt_eq_natCast.mp hord
  exact ⟨n, g₁, hg₁_an, hg₁_ne, by simpa [smul_eq_mul] using hfg⟩

private lemma exists_lt_and_gt_re_mul_deriv_div_of_eq_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R) (hgz₁ : g z₁ = 0) (M : ℝ) :
    (∃ z ∈ Metric.ball (0 : ℂ) ‖z₁‖, z ≠ 0 ∧ g z ≠ 0 ∧ (z * deriv g z / g z).re < M) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) R, z ≠ 0 ∧ g z ≠ 0 ∧ M < (z * deriv g z / g z).re) := by
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ hg0 (h ▸ hgz₁)
  have hz₁_norm_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁_ne
  obtain ⟨n, g₁, hg₁_an, hg₁_ne, hfg⟩ := exists_pow_mul_analyticAt_of_eq_zero hR hg hg0 hz₁ hgz₁
  set B : ℝ := |(z₁ * deriv g₁ z₁ / g₁ z₁).re| + 1
  have hcont : ContinuousAt (fun w : ℂ ↦ (w * deriv g₁ w / g₁ w).re) z₁ :=
    continuous_re.continuousAt.comp
      ((continuousAt_id.mul hg₁_an.deriv.continuousAt).div hg₁_an.continuousAt hg₁_ne)
  have hbound_ev : ∀ᶠ w in 𝓝 z₁, |(w * deriv g₁ w / g₁ w).re| < B := by
    filter_upwards [(hcont.tendsto).eventually (Metric.ball_mem_nhds _ one_pos)] with w hw
    rw [Real.dist_eq] at hw
    have htr := abs_sub_abs_le_abs_sub (w * deriv g₁ w / g₁ w).re (z₁ * deriv g₁ z₁ / g₁ z₁).re
    dsimp only [B]
    linarith
  have hev : ∀ᶠ w in 𝓝 z₁, w ∈ Metric.ball (0 : ℂ) R ∧
      (∀ᶠ u in 𝓝 w, g u = (u - z₁) ^ (n + 1) * g₁ u) ∧
      DifferentiableAt ℂ g₁ w ∧ g₁ w ≠ 0 ∧ |(w * deriv g₁ w / g₁ w).re| < B := by
    have hfg_nhds := eventually_eventually_nhds.mpr hfg
    have hg₁_diff := hg₁_an.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt
    filter_upwards [isOpen_ball.mem_nhds hz₁, hfg_nhds, hg₁_diff,
      hg₁_an.continuousAt.eventually_ne hg₁_ne, hbound_ev] with w h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hformula : ∀ {w : ℂ}, dist w z₁ < δ → w ≠ z₁ →
      w ∈ Metric.ball (0 : ℂ) R ∧ g w ≠ 0 ∧
        w * deriv g w / g w =
          ((n + 1 : ℕ) : ℂ) * w / (w - z₁) + w * deriv g₁ w / g₁ w ∧
        |(w * deriv g₁ w / g₁ w).re| < B := by
    intro w hwδ hwz₁
    obtain ⟨hw_ball, hgu_ev, hg₁_diff, hg₁_w_ne, hBw⟩ := hδ hwδ
    have hsub : w - z₁ ≠ 0 := sub_ne_zero.mpr hwz₁
    have hpow_ne : (w - z₁) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hsub
    have hgu_eq : g =ᶠ[𝓝 w] fun u ↦ (u - z₁) ^ (n + 1) * g₁ u := hgu_ev
    have hgw_eq : g w = (w - z₁) ^ (n + 1) * g₁ w := hgu_eq.self_of_nhds
    have hgw_ne : g w ≠ 0 := hgw_eq ▸ mul_ne_zero hpow_ne hg₁_w_ne
    have hderiv_pow : HasDerivAt (fun u : ℂ ↦ (u - z₁) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (w - z₁) ^ n) w := by
      simpa using ((hasDerivAt_id' w).sub_const z₁).fun_pow (n + 1)
    have hderiv_prod : HasDerivAt (fun u : ℂ ↦ (u - z₁) ^ (n + 1) * g₁ u)
        (((n + 1 : ℕ) : ℂ) * (w - z₁) ^ n * g₁ w + (w - z₁) ^ (n + 1) * deriv g₁ w) w :=
      hderiv_pow.fun_mul hg₁_diff.hasDerivAt
    have hdg : deriv g w =
        ((n + 1 : ℕ) : ℂ) * (w - z₁) ^ n * g₁ w + (w - z₁) ^ (n + 1) * deriv g₁ w :=
      hgu_eq.deriv_eq.trans hderiv_prod.deriv
    refine ⟨hw_ball, hgw_ne, ?_, hBw⟩
    rw [hgw_eq, hdg]
    field_simp [hsub, hg₁_w_ne]
    rw [pow_succ]; ring
  let K : ℝ := max (|M| + (n + 1 : ℝ) + B + 1) 1
  have hK_ge : |M| + (n + 1 : ℝ) + B + 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t : ℝ := min (1 / 2) (min (δ / (2 * ‖z₁‖)) (1 / (2 * K)))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (lt_min (div_pos hδ_pos (by positivity)) (div_pos one_pos (by positivity)))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_δ : t ≤ δ / (2 * ‖z₁‖) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_K : t ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hK_lt_inv : K < 1 / t := by
    have hmul : 2 * K * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht_K (by positivity)).trans_eq
        (mul_div_cancel₀ 1 (by positivity))
    have h1 : 2 * K ≤ 1 / t := (le_div_iff₀ ht_pos).mpr hmul
    linarith
  have hn_div : K < (n + 1 : ℝ) / t := by
    have h1 : 1 ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc K < 1 / t := hK_lt_inv
      _ ≤ (n + 1 : ℝ) / t := div_le_div_of_nonneg_right h1 ht_pos.le
  have hdist_mul : ∀ s : ℝ, |s| ≤ t → dist (((1 + s : ℝ) : ℂ) * z₁) z₁ < δ := fun s hs ↦ by
    rw [dist_eq_norm, show ((1 + s : ℝ) : ℂ) * z₁ - z₁ = (s : ℂ) * z₁ by push_cast; ring,
      norm_mul, norm_real, Real.norm_eq_abs]
    calc |s| * ‖z₁‖ ≤ t * ‖z₁‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ (δ / (2 * ‖z₁‖)) * ‖z₁‖ := mul_le_mul_of_nonneg_right ht_δ (norm_nonneg _)
      _ = δ / 2 := by field_simp [hz₁_norm_pos.ne']
      _ < δ := half_lt_self hδ_pos
  constructor
  · let z := ((1 - t : ℝ) : ℂ) * z₁
    have hz_dist : dist z z₁ < δ := by
      rw [show z = ((1 + (-t) : ℝ) : ℂ) * z₁ by dsimp only [z]; ring_nf]
      exact hdist_mul (-t) (by simp [abs_of_pos ht_pos])
    have hz_ne_z₁ : z ≠ z₁ := fun h ↦ by
      have h0 : ((-t : ℝ) : ℂ) * z₁ = 0 := by
        simpa [z, sub_eq_add_neg, add_mul] using sub_eq_zero.mpr h
      rcases mul_eq_zero.mp h0 with ht0 | hz10
      · exact ht_pos.ne' (neg_eq_zero.mp (ofReal_eq_zero.mp ht0))
      · exact hz₁_ne hz10
    obtain ⟨_, hgz_ne, hform, hBz⟩ := hformula hz_dist hz_ne_z₁
    have hz_ball : z ∈ Metric.ball (0 : ℂ) ‖z₁‖ := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hz_ne : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) hz₁_ne
    have hpole : ((n + 1 : ℕ) : ℂ) * z / (z - z₁) =
        (((n + 1 : ℝ) * (1 - t) / (-t) : ℝ) : ℂ) := by
      dsimp only [z]
      rw [show ((1 - t : ℝ) : ℂ) * z₁ - z₁ = ((-t : ℝ) : ℂ) * z₁ by push_cast; ring]
      push_cast; field_simp [hz₁_ne, ht_pos.ne']
    have hre : (z * deriv g z / g z).re =
        (n + 1 : ℝ) - (n + 1 : ℝ) / t + (z * deriv g₁ z / g₁ z).re := by
      rw [hform, add_re, hpole, ofReal_re]
      have hdiv : (n + 1 : ℝ) * (1 - t) / (-t) = (n + 1 : ℝ) - (n + 1 : ℝ) / t := by
        field_simp [ht_pos.ne']; ring
      rw [hdiv]
    have hre_lt : (z * deriv g z / g z).re < M := by
      have hBb := (abs_lt.mp hBz).2
      have hMb := neg_abs_le M
      linarith
    exact ⟨z, hz_ball, hz_ne, hgz_ne, hre_lt⟩
  · let z := ((1 + t : ℝ) : ℂ) * z₁
    have hz_dist : dist z z₁ < δ := hdist_mul t (abs_of_pos ht_pos).le
    have hz_ne_z₁ : z ≠ z₁ := fun h ↦ by
      have h0 : (t : ℂ) * z₁ = 0 := by
        simpa [z, add_mul] using sub_eq_zero.mpr h
      rcases mul_eq_zero.mp h0 with ht0 | hz10
      · exact ht_pos.ne' (ofReal_eq_zero.mp ht0)
      · exact hz₁_ne hz10
    obtain ⟨hz_ball, hgz_ne, hform, hBz⟩ := hformula hz_dist hz_ne_z₁
    have hz_ne : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) hz₁_ne
    have hpole : ((n + 1 : ℕ) : ℂ) * z / (z - z₁) =
        (((n + 1 : ℝ) * (1 + t) / t : ℝ) : ℂ) := by
      dsimp only [z]
      rw [show ((1 + t : ℝ) : ℂ) * z₁ - z₁ = (t : ℂ) * z₁ by push_cast; ring]
      push_cast; field_simp [hz₁_ne, ht_pos.ne']
    have hre : (z * deriv g z / g z).re =
        (n + 1 : ℝ) + (n + 1 : ℝ) / t + (z * deriv g₁ z / g₁ z).re := by
      rw [hform, add_re, hpole, ofReal_re]
      have hdiv : (n + 1 : ℝ) * (1 + t) / t = (n + 1 : ℝ) + (n + 1 : ℝ) / t := by
        field_simp [ht_pos.ne']; ring
      rw [hdiv]
    have hgt_re : M < (z * deriv g z / g z).re := by
      have hBb := (abs_lt.mp hBz).1
      have hMb := le_abs_self M
      linarith
    exact ⟨z, hz_ball, hz_ne, hgz_ne, hgt_re⟩

/-- **Logarithmic-derivative pole blow-up ($-\infty$)**: if `g` is holomorphic on `Metric.ball 0 R`
(`0 < R`) with `g 0 ≠ 0` and has a zero in `Metric.ball 0 R`, then `(z * deriv g z / g z).re`
attains arbitrarily negative values at nonzero points of `Metric.ball 0 R` where `g z ≠ 0`. -/
theorem exists_re_lt_mul_deriv_div_of_exists_eq_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0)
    (hex : ∃ z₁ ∈ Metric.ball (0 : ℂ) R, g z₁ = 0) (M : ℝ) :
    ∃ z ∈ Metric.ball (0 : ℂ) R, z ≠ 0 ∧ g z ≠ 0 ∧ (z * deriv g z / g z).re < M := by
  obtain ⟨z₁, hz₁, hgz₁⟩ := hex
  obtain ⟨z, hz, hz0, hgz, hlt⟩ :=
    (exists_lt_and_gt_re_mul_deriv_div_of_eq_zero hR hg hg0 hz₁ hgz₁ M).1
  exact ⟨z, Metric.ball_subset_ball (mem_ball_zero_iff.mp hz₁).le hz, hz0, hgz, hlt⟩

/-- **Logarithmic-derivative pole blow-up ($+\infty$)**: if `g` is holomorphic on `Metric.ball 0 R`
(`0 < R`) with `g 0 ≠ 0` and has a zero in `Metric.ball 0 R`, then `(z * deriv g z / g z).re`
attains arbitrarily large positive values at nonzero points of `Metric.ball 0 R` where `g z ≠ 0`. -/
theorem exists_gt_re_mul_deriv_div_of_exists_eq_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0)
    (hex : ∃ z₁ ∈ Metric.ball (0 : ℂ) R, g z₁ = 0) (M : ℝ) :
    ∃ z ∈ Metric.ball (0 : ℂ) R, z ≠ 0 ∧ g z ≠ 0 ∧ M < (z * deriv g z / g z).re := by
  obtain ⟨z₁, hz₁, hgz₁⟩ := hex
  exact (exists_lt_and_gt_re_mul_deriv_div_of_eq_zero hR hg hg0 hz₁ hgz₁ M).2

/-- **One-sided half-plane nonvanishing (`+` form)**: if `g` is holomorphic on `Metric.ball 0 R`
(`0 < R`) with `g 0 ≠ 0` and `0 < (M + z * deriv g z / g z).re` wherever `g z ≠ 0`, then `g` is
nowhere vanishing on `Metric.ball 0 R`. -/
theorem ne_zero_of_re_add_mul_deriv_div_pos {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0) (M : ℂ)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0 → 0 < (M + z * deriv g z / g z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0 := by
  intro z₁ hz₁ hgz₁
  obtain ⟨z, hz, _, hgz, hlt⟩ :=
    exists_re_lt_mul_deriv_div_of_exists_eq_zero hR hg hg0 ⟨z₁, hz₁, hgz₁⟩ (-M.re)
  have h := hpos z hz hgz
  rw [add_re] at h
  linarith

/-- **One-sided half-plane nonvanishing (`-` form)**: if `g` is holomorphic on `Metric.ball 0 R`
(`0 < R`) with `g 0 ≠ 0` and `0 < (M - z * deriv g z / g z).re` wherever `g z ≠ 0`, then `g` is
nowhere vanishing on `Metric.ball 0 R`. -/
theorem ne_zero_of_re_sub_mul_deriv_div_pos {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0) (M : ℂ)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0 → 0 < (M - z * deriv g z / g z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0 := by
  intro z₁ hz₁ hgz₁
  obtain ⟨z, hz, _, hgz, hgt⟩ :=
    exists_gt_re_mul_deriv_div_of_exists_eq_zero hR hg hg0 ⟨z₁, hz₁, hgz₁⟩ M.re
  have h := hpos z hz hgz
  rw [sub_re] at h
  linarith

/-- **Negative-real-part attainment near any zero**: if `h` is holomorphic on `Metric.ball 0 R`
(`0 < R`) with `h 0 ≠ 0` and vanishes somewhere in `Metric.ball 0 R`, then `(h z).re < 0` at some
point `z ∈ Metric.ball 0 R`. -/
theorem exists_re_neg_near_zero_of_analytic {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hh0 : h 0 ≠ 0)
    (hex : ∃ z₁ ∈ Metric.ball (0 : ℂ) R, h z₁ = 0) :
    ∃ z ∈ Metric.ball (0 : ℂ) R, (h z).re < 0 := by
  obtain ⟨z₁, hz₁, hhz₁⟩ := hex
  obtain ⟨n, g₁, hg₁_an, hg₁_ne, hfg⟩ := exists_pow_mul_analyticAt_of_eq_zero hR hh hh0 hz₁ hhz₁
  let c : ℂ := -(g₁ z₁)⁻¹
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hg₁_ne)
  let u : ℂ := Complex.exp (((Complex.arg c / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hum : u ^ (n + 1) = Complex.exp ((Complex.arg c : ℂ) * I) := by
    dsimp only [u]
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn0]
  have hval : (u ^ (n + 1) * g₁ z₁).re = -‖c‖⁻¹ := by
    have hnorm_mul : (‖c‖ : ℂ) * u ^ (n + 1) = c := by
      rw [hum]; exact norm_mul_exp_arg_mul_I c
    have hprod : (‖c‖ : ℂ) * (u ^ (n + 1) * g₁ z₁) = -1 := by
      rw [← mul_assoc, hnorm_mul]; dsimp only [c]; field_simp [hg₁_ne]
    have hc_pos : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc_ne
    have heq : u ^ (n + 1) * g₁ z₁ = (-(‖c‖⁻¹ : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr hc_pos)
      rw [hprod]; push_cast; field_simp [hc_pos]
    rw [heq, neg_re, ofReal_re]
  have hneg0 : (u ^ (n + 1) * g₁ z₁).re < 0 := by
    rw [hval]; exact neg_lt_zero.mpr (inv_pos.mpr (norm_pos_iff.mpr hc_ne))
  have hcont : ContinuousAt (fun z : ℂ ↦ (u ^ (n + 1) * g₁ z).re) z₁ :=
    continuous_re.continuousAt.comp (continuous_const.continuousAt.mul hg₁_an.continuousAt)
  have hev : ∀ᶠ z in 𝓝 z₁, z ∈ Metric.ball (0 : ℂ) R ∧
      h z = (z - z₁) ^ (n + 1) * g₁ z ∧ (u ^ (n + 1) * g₁ z).re < 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₁, hfg,
      (hcont.tendsto).eventually (gt_mem_nhds hneg0)] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  let z : ℂ := z₁ + (t : ℂ) * u
  have hz_dist : dist z z₁ < δ := by
    dsimp only [z]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg ht_pos.le,
      hu_norm, mul_one]
    exact half_lt_self hδ_pos
  obtain ⟨hz_ball, hhz_eq, hz_neg⟩ := hδ hz_dist
  refine ⟨z, hz_ball, ?_⟩
  have hz_sub : z - z₁ = (t : ℂ) * u := by dsimp only [z]; ring
  rw [hhz_eq, hz_sub, mul_pow, ← ofReal_pow, mul_assoc, re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (pow_pos ht_pos _) hz_neg

end PoleBlowUp

/-! ### 3. Boundary-crossing existence, Nunokawa's lemma, and witnesses -/

section NunokawaLemma

/-- **Boundary-crossing existence**: if `p` is holomorphic on `Metric.ball (0 : ℂ) R` (`0 < R`)
with `p 0 = 1` and `(p z).re ≤ 0` at some point `z ∈ Metric.ball 0 R`, then there exists a point
`z₀ ∈ Metric.ball 0 R` of minimal modulus (`0 < ‖z₀‖`) such that `0 < (p z).re` for all
`z ∈ Metric.ball 0 ‖z₀‖` and `(p z₀).re = 0`. -/
theorem exists_boundary_re_zero_of_not_re_pos {p : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 R)) (hp0 : p 0 = 1)
    (hnot : ∃ z ∈ Metric.ball (0 : ℂ) R, (p z).re ≤ 0) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) R,
      0 < ‖z₀‖ ∧ (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re) ∧ (p z₀).re = 0 := by
  obtain ⟨w, hw, hpw⟩ := hnot
  have hw_lt : ‖w‖ < R := mem_ball_zero_iff.mp hw
  let S : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) ‖w‖ | (p z).re ≤ 0}
  have hp_cont : ContinuousOn (fun z ↦ (p z).re) (Metric.closedBall 0 ‖w‖) :=
    continuous_re.comp_continuousOn (hp.mono (Metric.closedBall_subset_ball hw_lt)).continuousOn
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : ℂ) ‖w‖).of_isClosed_subset
    (hp_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) fun _ hz ↦ hz.1
  have hw_S : w ∈ S := ⟨mem_closedBall_zero_iff.mpr le_rfl, hpw⟩
  obtain ⟨z₀, hz₀_S, hz₀_min⟩ := hS_compact.exists_isMinOn ⟨w, hw_S⟩ continuous_norm.continuousOn
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hw_lt hz₀_S.1
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_pos_of_continuousOn hR
    (continuous_re.comp_continuousOn hp.continuousOn) (by dsimp; rw [hp0, one_re]; norm_num)
  have hz₀_pos : 0 < ‖z₀‖ := by
    by_contra hle; push Not at hle
    have hmem : z₀ ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (hle.trans_lt hδ_pos)
    have hre0 := hδ z₀ hmem; dsimp only [Function.comp_apply] at hre0
    linarith [hre0, hz₀_S.2]
  have hball_pos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re := fun z hz ↦ by
    by_contra hle; push Not at hle
    have hz_S : z ∈ S := ⟨mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans
        (mem_closedBall_zero_iff.mp hz₀_S.1)), hle⟩
    exact (mem_ball_zero_iff.mp hz).not_ge (hz₀_min hz_S)
  have hre_nonneg : 0 ≤ (p z₀).re := by
    have hcont : ContinuousOn (fun z ↦ (p z).re) (Metric.closedBall 0 ‖z₀‖) :=
      continuous_re.comp_continuousOn
        (hp.mono (Metric.closedBall_subset_ball (mem_ball_zero_iff.mp hz₀_mem))).continuousOn
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hz₀_pos.ne').symm ▸ mem_closedBall_zero_iff.mpr le_rfl)
    exact ge_of_tendsto
      ((hcont z₀ (mem_closedBall_zero_iff.mpr le_rfl)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_mem n))))
      (Eventually.of_forall fun n ↦ (hball_pos (u n) (hu_mem n)).le)
  exact ⟨z₀, hz₀_mem, hz₀_pos, hball_pos, le_antisymm hz₀_S.2 hre_nonneg⟩

/-- **Nunokawa's Non-Carathéodory Lemma (1992)** on `Metric.ball (0 : ℂ) R` (`0 < R`): if `p` is
holomorphic on `Metric.ball 0 R` with `p 0 = 1`, `0 < (p z).re` for `‖z‖ < ‖z₀‖`, `(p z₀).re = 0`,
and `p z₀ ≠ 0` (so `p z₀ = i a` with `a ∈ ℝ \ {0}`), then `z₀ * deriv p z₀ / p z₀ = i k` for
some real `k` satisfying `k ≥ (a + a⁻¹) / 2` when `a > 0` and `k ≤ -(|a| + |a|⁻¹) / 2` when
`a < 0`. -/
theorem nunokawa_lemma_ball {p : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 R)) (hp0 : p 0 = 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re)
    (hz₀_re : (p z₀).re = 0) (hz₀_ne : p z₀ ≠ 0) :
    ∃ k : ℝ, z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I ∧
      (0 < (p z₀).im → ((p z₀).im + ((p z₀).im)⁻¹) / 2 ≤ k) ∧
      ((p z₀).im < 0 → k ≤ -((|(p z₀).im| + |(p z₀).im|⁻¹) / 2)) := by
  set r : ℝ := ‖z₀‖
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_pos_of_continuousOn hR
    (continuous_re.comp_continuousOn hp.continuousOn) (by dsimp; rw [hp0, one_re]; norm_num)
  have hr : 0 < r := by
    by_contra hle; push Not at hle
    have hmem : z₀ ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (hle.trans_lt hδ_pos)
    have hre0 := hδ z₀ hmem; dsimp only [Function.comp_apply] at hre0
    linarith [hre0, hz₀_re]
  have hrR : r < R := mem_ball_zero_iff.mp hz₀
  have hclosed_nonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re := fun z hz ↦ by
    have hcont : ContinuousOn (fun w ↦ (p w).re) (Metric.closedBall 0 r) :=
      continuous_re.comp_continuousOn (hp.mono (Metric.closedBall_subset_ball hrR)).continuousOn
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hr.ne').symm ▸ hz)
    exact ge_of_tendsto
      ((hcont z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_mem n))))
      (Eventually.of_forall fun n ↦ (hre (u n) (hu_mem n)).le)
  have hshrunk : ∃ R' : ℝ, r < R' ∧ R' < R ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R', 1 + p z ≠ 0 := by
    let r₁ : ℝ := (r + R) / 2
    have hr₁ : r < r₁ ∧ r₁ < R := by dsimp only [r₁]; exact ⟨by linarith, by linarith⟩
    let S₁ : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) r₁ | (1 + p z).re ≤ 0}
    by_cases hne : S₁.Nonempty
    · have hp_cont₁ : ContinuousOn (fun z ↦ (1 + p z).re) (Metric.closedBall 0 r₁) :=
        continuous_re.comp_continuousOn
          ((differentiableOn_const 1).add
            (hp.mono (Metric.closedBall_subset_ball hr₁.2))).continuousOn
      have hS₁_compact : IsCompact S₁ := (isCompact_closedBall (0 : ℂ) r₁).of_isClosed_subset
        (hp_cont₁.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) fun _ hz ↦ hz.1
      obtain ⟨w₀, hw₀_S, hw₀_min⟩ := hS₁_compact.exists_isMinOn hne continuous_norm.continuousOn
      have hr_lt_w₀ : r < ‖w₀‖ := by
        by_contra hle; push Not at hle
        have hpos : 0 ≤ (p w₀).re := hclosed_nonneg w₀ (mem_closedBall_zero_iff.mpr hle)
        have hbad := hw₀_S.2
        rw [add_re, one_re] at hbad
        linarith
      have hw₀_le : ‖w₀‖ ≤ r₁ := mem_closedBall_zero_iff.mp hw₀_S.1
      refine ⟨(r + ‖w₀‖) / 2, by linarith, by linarith, fun z hz h0 ↦ ?_⟩
      have hz_lt : ‖z‖ < ‖w₀‖ := (mem_ball_zero_iff.mp hz).trans (by linarith)
      have hz_S : z ∈ S₁ :=
        ⟨mem_closedBall_zero_iff.mpr (hz_lt.le.trans hw₀_le), by rw [h0, zero_re]⟩
      exact hz_lt.not_ge (hw₀_min hz_S)
    · refine ⟨r₁, hr₁.1, hr₁.2, fun z hz h0 ↦ hne ⟨z, ?_⟩⟩
      exact ⟨Metric.ball_subset_closedBall hz, by rw [h0, zero_re]⟩
  obtain ⟨R', hrR', hR'R, hden_ne⟩ := hshrunk
  let ω : ℂ → ℂ := fun z ↦ (1 - p z) / (1 + p z)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R') :=
    ((differentiableOn_const (1 : ℂ)).sub (hp.mono (Metric.ball_subset_ball hR'R.le))).div
      ((differentiableOn_const (1 : ℂ)).add (hp.mono (Metric.ball_subset_ball hR'R.le))) hden_ne
  have hω0 : ω 0 = 0 := by simp [ω, hp0]
  have hnorm_diff : ∀ w : ℂ, normSq (1 + w) - normSq (1 - w) = 4 * w.re := fun w ↦ by
    simp only [normSq_apply, add_re, sub_re, add_im, sub_im, one_re, one_im, zero_add, zero_sub]
    ring
  have hω_le : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖ω z‖ ≤ 1 := fun z hz ↦ by
    have hden : 1 + p z ≠ 0 := hden_ne z (Metric.closedBall_subset_ball hrR' hz)
    have hpos : 0 < normSq (1 + p z) := normSq_pos.mpr hden
    have hns_le : normSq (1 - p z) ≤ normSq (1 + p z) := by
      linarith [hnorm_diff (p z), hclosed_nonneg z hz]
    have hns_div : normSq (ω z) ≤ 1 := by
      dsimp only [ω]; rw [map_div₀]; exact (div_le_one hpos).mpr hns_le
    rw [normSq_eq_norm_sq] at hns_div
    nlinarith [norm_nonneg (ω z)]
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    have hden : 1 + p z₀ ≠ 0 := hden_ne z₀ (mem_ball_zero_iff.mpr hrR')
    have hpos : 0 < normSq (1 + p z₀) := normSq_pos.mpr hden
    have hns_eq : normSq (1 - p z₀) = normSq (1 + p z₀) := by
      linarith [hnorm_diff (p z₀), hz₀_re]
    have hns_div : normSq (ω z₀) = 1 := by
      dsimp only [ω]; rw [map_div₀, hns_eq, div_self hpos.ne']
    rw [normSq_eq_norm_sq] at hns_div
    nlinarith [norm_nonneg (ω z₀)]
  have hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀ := fun z hz ↦
    (hω_le z hz).trans_eq hωz₀_norm.symm
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨m, hm1, hm_eq⟩ := jacks_lemma hr hrR' hω_diff hω0 rfl hmax hωz₀_ne
  set a : ℝ := (p z₀).im
  have ha_ne : a ≠ 0 := fun ha0 ↦ hz₀_ne (Complex.ext hz₀_re ha0)
  have hpz₀_eq : p z₀ = (a : ℂ) * I := by
    apply Complex.ext
    · simpa using hz₀_re
    · simp [a]
  have hden0 : 1 + p z₀ ≠ 0 := hden_ne z₀ (mem_ball_zero_iff.mpr hrR')
  have hnum0 : 1 - p z₀ ≠ 0 := fun h ↦ by
    have hre0 := congrArg re h; rw [sub_re, one_re, hz₀_re, zero_re] at hre0; norm_num at hre0
  have hp_at : HasDerivAt p (deriv p z₀) z₀ :=
    (hp.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hdω : deriv ω z₀ = -2 * deriv p z₀ / (1 + p z₀) ^ 2 := by
    have hq := (hp_at.const_sub 1).fun_div (hp_at.const_add 1) hden0
    dsimp only [ω]
    rw [hq.deriv]; ring
  have hm_rel : (m : ℂ) = -2 * z₀ * deriv p z₀ / (1 - p z₀ ^ 2) := by
    rw [← hm_eq, hdω, show 1 - p z₀ ^ 2 = (1 - p z₀) * (1 + p z₀) by ring]
    dsimp only [ω]
    field_simp [hden0, hnum0]
  have h1p2 : 1 - p z₀ ^ 2 = ((1 + a ^ 2 : ℝ) : ℂ) := by
    rw [hpz₀_eq, mul_pow, I_sq]; push_cast; ring
  have hmul_p : z₀ * deriv p z₀ = -(((m * (1 + a ^ 2) / 2 : ℝ) : ℂ)) := by
    have h1p2_ne : 1 - p z₀ ^ 2 ≠ 0 := by
      rw [h1p2]; exact ofReal_ne_zero.mpr (by positivity)
    rw [eq_div_iff h1p2_ne, h1p2] at hm_rel
    push_cast at hm_rel ⊢
    linear_combination hm_rel / 2
  let k : ℝ := m * ((a + a⁻¹) / 2)
  have hk_eq : z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I := by
    rw [hmul_p, hpz₀_eq]
    have hk_id : k = -(m * (1 + a ^ 2) / 2) / (-a) := by
      dsimp only [k]; field_simp [ha_ne]; ring
    rw [hk_id]
    push_cast
    field_simp [ofReal_ne_zero.mpr ha_ne, I_ne_zero]
    rw [I_sq]; ring
  refine ⟨k, hk_eq, fun ha_pos ↦ ?_, fun ha_neg ↦ ?_⟩
  · have hpos_sum : 0 ≤ (a + a⁻¹) / 2 := by positivity
    simpa [k] using mul_le_mul_of_nonneg_right hm1 hpos_sum
  · have hneg_a : |a| = -a := abs_of_neg ha_neg
    have hpos_sum : 0 ≤ (|a| + |a|⁻¹) / 2 := by positivity
    have hk_neg : k = -(m * ((|a| + |a|⁻¹) / 2)) := by
      dsimp only [k]; rw [hneg_a]; ring
    rw [hk_neg]
    linarith [mul_le_mul_of_nonneg_right hm1 hpos_sum]

/-- **Nunokawa's Non-Carathéodory Lemma (1992)** on the unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem nunokawa_lemma {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re)
    (hz₀_re : (p z₀).re = 0) (hz₀_ne : p z₀ ≠ 0) :
    ∃ k : ℝ, z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I ∧
      (0 < (p z₀).im → ((p z₀).im + ((p z₀).im)⁻¹) / 2 ≤ k) ∧
      ((p z₀).im < 0 → k ≤ -((|(p z₀).im| + |(p z₀).im|⁻¹) / 2)) :=
  nunokawa_lemma_ball one_pos hp hp0 hz₀ hre hz₀_re hz₀_ne

/-- Positive active witness for `PaperLib.Complex.nunokawa_lemma` using `p z = 1 + I * z - z ^ 2`
at `z₀ = (Real.sqrt 13 + I) / 4` (`p z₀ = (Real.sqrt 13 / 8) * I` and
`z₀ * deriv p z₀ / p z₀ = (14 / Real.sqrt 13) * I`). -/
theorem exists_nunokawa_witness_poly :
    ∃ (p : ℂ → ℂ) (z₀ : ℂ) (k : ℝ),
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      z₀ ∈ Metric.ball (0 : ℂ) 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re) ∧
      (p z₀).re = 0 ∧ p z₀ = ((Real.sqrt 13 / 8 : ℝ) : ℂ) * I ∧
      z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I ∧
      ((p z₀).im + ((p z₀).im)⁻¹) / 2 ≤ k ∧ k = 14 / Real.sqrt 13 := by
  let p : ℂ → ℂ := fun z ↦ 1 + I * z - z ^ 2
  let z₀ : ℂ := ((Real.sqrt 13 : ℂ) + I) / 4
  let k : ℝ := 14 / Real.sqrt 13
  have hs13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hs13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hz₀_ns : normSq z₀ = 7 / 8 := by
    have hre : z₀.re = Real.sqrt 13 / 4 := by simp [z₀]
    have him : z₀.im = 1 / 4 := by simp [z₀]
    rw [normSq_apply, hre, him]
    linarith [hs13_sq]
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 < 1 := by rw [← normSq_eq_norm_sq, hz₀_ns]; norm_num
    nlinarith [norm_nonneg z₀]
  have hre_ball : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re := fun z hz ↦ by
    have hsq : z.re ^ 2 + z.im ^ 2 < 7 / 8 := by
      have h1 : ‖z‖ ^ 2 < ‖z₀‖ ^ 2 :=
        pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz) (norm_nonneg z) (by decide : 2 ≠ 0)
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, hz₀_ns, normSq_apply] at h1
      linarith
    have hpre : (p z).re = 1 - z.im - z.re ^ 2 + z.im ^ 2 := by
      simp [p, sq, mul_re]; ring
    have hcomplete : 0 ≤ 2 * (z.im - 1 / 4) ^ 2 := by positivity
    linarith
  have hpz₀_val : p z₀ = ((Real.sqrt 13 / 8 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · have hre : (p z₀).re = 1 - z₀.im - z₀.re ^ 2 + z₀.im ^ 2 := by
        simp [p, sq, mul_re]; ring
      have hzre : z₀.re = Real.sqrt 13 / 4 := by simp [z₀]
      have hzim : z₀.im = 1 / 4 := by simp [z₀]
      rw [hre, hzre, hzim]; simp; linarith [hs13_sq]
    · have him : (p z₀).im = z₀.re - 2 * z₀.re * z₀.im := by
        simp [p, sq, mul_im]; ring
      have hzre : z₀.re = Real.sqrt 13 / 4 := by simp [z₀]
      have hzim : z₀.im = 1 / 4 := by simp [z₀]
      rw [him, hzre, hzim]; simp; ring
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    ((differentiableOn_const 1).add ((differentiableOn_const I).mul differentiableOn_id)).sub
      (differentiableOn_id.pow 2)
  have hp_deriv : deriv p z₀ = I - 2 * z₀ := by
    have hd : HasDerivAt p (I - 2 * z₀) z₀ := by
      simpa using (((hasDerivAt_id' z₀).const_mul I).const_add 1).fun_sub
        ((hasDerivAt_id' z₀).fun_pow 2)
    exact hd.deriv
  have hquot : z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I := by
    have hpz₀_ne : p z₀ ≠ 0 := by
      rw [hpz₀_val]; exact mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero
    rw [hp_deriv, hpz₀_val]
    dsimp only [z₀, k]
    have hs13_c_ne : (Real.sqrt 13 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs13_pos.ne'
    have hsqc : (Real.sqrt 13 : ℂ) ^ 2 = 13 := by exact_mod_cast hs13_sq
    push_cast
    field_simp [hs13_c_ne, I_ne_zero]
    ring_nf; rw [hsqc, I_sq]; norm_num
  have hk_bound : ((p z₀).im + ((p z₀).im)⁻¹) / 2 ≤ k := by
    rw [hpz₀_val]
    simp only [im_ofReal_mul, I_im, mul_one]
    dsimp only [k]
    rw [div_le_div_iff₀ two_pos hs13_pos]
    field_simp [hs13_pos.ne']
    nlinarith [hs13_sq]
  exact ⟨p, z₀, k, hp_diff, by simp [p], hz₀_ball, hre_ball,
    by rw [hpz₀_val]; simp, hpz₀_val, hquot, hk_bound, rfl⟩

/-- Boundary-zero sharpness for `PaperLib.Complex.nunokawa_lemma`: `p z = 1 - 2 * z` is holomorphic
on `Metric.ball 0 1` with `p 0 = 1`, `0 < (p z).re` for `‖z‖ < ‖(1 / 2 : ℂ)‖`, and
`(p (1 / 2)).re = 0`, yet `p (1 / 2) = 0` and `(1 / 2) * deriv p (1 / 2) ≠ (k * I) * p (1 / 2)`
for every `k : ℝ`. -/
theorem not_nunokawa_of_zero_at_boundary :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 - 2 * z) (Metric.ball 0 1) ∧
      (fun z : ℂ ↦ 1 - 2 * z) 0 = 1 ∧
      (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ‖(1 / 2 : ℂ)‖, 0 < (1 - 2 * z).re) ∧
      (1 - 2 * (1 / 2 : ℂ)).re = 0 ∧ (1 - 2 * (1 / 2 : ℂ)) = 0 ∧
      ¬ ∃ k : ℝ, (1 / 2 : ℂ) * deriv (fun z : ℂ ↦ 1 - 2 * z) (1 / 2 : ℂ) =
        ((k : ℂ) * I) * (1 - 2 * (1 / 2 : ℂ)) := by
  have hp_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - 2 * z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const 2).mul differentiableOn_id)
  have hderiv : deriv (fun z : ℂ ↦ 1 - 2 * z) (1 / 2 : ℂ) = -2 := by
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - 2 * z) (-2) (1 / 2 : ℂ) := by
      simpa using ((hasDerivAt_id' (1 / 2 : ℂ)).const_mul 2).const_sub 1
    exact hd.deriv
  refine ⟨hp_diff, by norm_num, by rw [mem_ball_zero_iff]; norm_num, fun z hz ↦ ?_,
    by norm_num, by norm_num, ?_⟩
  · have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [mem_ball_zero_iff, hnorm] at hz
    have hre : z.re < 1 / 2 := (re_le_norm z).trans_lt hz
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  · rintro ⟨k, hk⟩
    rw [hderiv] at hk
    norm_num at hk

end NunokawaLemma

/-! ### 4. Classical Alexander–Marx inclusion $\mathcal{C} \subseteq \mathcal{S}^\star$ -/

section AlexanderMarx

private lemma re_logDerivNormalized_pos_of_dslope_ne_zero {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (logDerivNormalized f z).re := by
  by_contra hnot; push Not at hnot
  let p : ℂ → ℂ := logDerivNormalized f
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    hf.isNormalizedAnalytic.differentiableOn.mono (Metric.ball_subset_ball hr1)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 r) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self hr) hf_diff hne
  have hp0 : p 0 = 1 := logDerivNormalized_zero f
  obtain ⟨z₀, hz₀, hz₀_pos, hre_ball, hz₀_re⟩ :=
    exists_boundary_re_zero_of_not_re_pos hr hp_diff hp0 hnot
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1 hz₀
  have hfz₀_ne : f z₀ ≠ 0 := by
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z₀]
    exact mul_ne_zero hz₀_ne (hne z₀ hz₀)
  have hfz₀_at : DifferentiableAt ℂ f z₀ :=
    hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)
  have hpz₀_eq : p z₀ = z₀ * deriv f z₀ / f z₀ :=
    logDerivNormalized_eq_mul_deriv_div hfz₀_at hf.isNormalizedAnalytic.map_zero hz₀_ne hfz₀_ne
  have hpz₀_ne : p z₀ ≠ 0 := by
    rw [hpz₀_eq]
    exact div_ne_zero (mul_ne_zero hz₀_ne (hf.deriv_ne_zero hz₀_ball)) hfz₀_ne
  obtain ⟨k, hk_eq, _⟩ := nunokawa_lemma_ball hr hp_diff hp0 hz₀ hre_ball hz₀_re hpz₀_ne
  have hne_ev : ∀ᶠ z in 𝓝 z₀, dslope f 0 z ≠ 0 :=
    ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hf.isNormalizedAnalytic.differentiableOn).continuousOn.continuousAt
      (isOpen_ball.mem_nhds hz₀_ball) |>.eventually_ne (hne z₀ hz₀)
  have hf_ne_ev : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 := by
    filter_upwards [isOpen_ne.mem_nhds hz₀_ne, hne_ev] with z hz hdz
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
    exact mul_ne_zero hz hdz
  have hp_ev : p =ᶠ[𝓝 z₀] fun z ↦ z * deriv f z / f z := by
    filter_upwards [isOpen_ball.mem_nhds hz₀_ball, isOpen_ne.mem_nhds hz₀_ne, hf_ne_ev]
      with z hz hzn hfz
    exact logDerivNormalized_eq_mul_deriv_div
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      hf.isNormalizedAnalytic.map_zero hzn hfz
  have hf'_at : DifferentiableAt ℂ (deriv f) z₀ :=
    (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz₀_ball)
  have hnum_d : HasDerivAt (fun z : ℂ ↦ z * deriv f z)
      (1 * deriv f z₀ + z₀ * deriv (deriv f) z₀) z₀ :=
    (hasDerivAt_id' z₀).mul hf'_at.hasDerivAt
  have hquot_d : HasDerivAt (fun z : ℂ ↦ z * deriv f z / f z)
      (((1 * deriv f z₀ + z₀ * deriv (deriv f) z₀) * f z₀ -
        z₀ * deriv f z₀ * deriv f z₀) / f z₀ ^ 2) z₀ :=
    hnum_d.div hfz₀_at.hasDerivAt hfz₀_ne
  have hdp : deriv p z₀ =
      ((deriv f z₀ + z₀ * deriv (deriv f) z₀) * f z₀ -
        z₀ * deriv f z₀ * deriv f z₀) / f z₀ ^ 2 := by
    simpa [one_mul] using hp_ev.deriv_eq.trans hquot_d.deriv
  have hconv_eq : 1 + z₀ * deriv (deriv f) z₀ / deriv f z₀ = p z₀ + z₀ * deriv p z₀ / p z₀ := by
    rw [hdp, hpz₀_eq]
    have hdf_ne := hf.deriv_ne_zero hz₀_ball
    field_simp [hz₀_ne, hfz₀_ne, hdf_ne]
    ring
  have hre_zero : (1 + z₀ * deriv (deriv f) z₀ / deriv f z₀).re = 0 := by
    rw [hconv_eq, hk_eq, add_re, hz₀_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  linarith [hf.re_one_add_mul_deriv_div_pos hz₀_ball]

/-- **Alexander–Marx theorem ($\mathcal{C} \subseteq \mathcal{S}^\star$)**: every analytic convex
function in `Complex.IsConvexAnalytic` belongs to `Complex.IsStarlikeOfOrder 0`. -/
theorem IsConvexAnalytic.isStarlikeOfOrder_zero {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder 0 f := by
  have hg_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hf.isNormalizedAnalytic.differentiableOn
  have hg0 : dslope f 0 0 = 1 := hf.isNormalizedAnalytic.dslope_zero
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    by_contra hex; push Not at hex
    obtain ⟨z₁, hz₁, hz₁_pos, hgz₁, hball_ne⟩ :=
      exists_min_norm_zero_of_exists_eq_zero one_pos hg_diff (by rw [hg0]; exact one_ne_zero) hex
    have hpos_ball := re_logDerivNormalized_pos_of_dslope_ne_zero hf hz₁_pos
      (mem_ball_zero_iff.mp hz₁).le hball_ne
    obtain ⟨z, hz, _, _, hlt⟩ := (exists_lt_and_gt_re_mul_deriv_div_of_eq_zero one_pos hg_diff
      (by rw [hg0]; exact one_ne_zero) hz₁ hgz₁ (-1)).1
    have hlog := hpos_ball z hz
    rw [logDerivNormalized_def, add_re, one_re] at hlog
    linarith
  exact (isStarlikeOfOrder_iff).mpr ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic,
    hne, re_logDerivNormalized_pos_of_dslope_ne_zero hf one_pos le_rfl hne⟩

end AlexanderMarx

end PaperLib.Complex
