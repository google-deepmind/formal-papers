module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Bieberbach's Bound, Koebe's Quarter Theorem, and Distortion Inequalities

This module proves Bieberbach's second-coefficient bound $|f''(0)/2| \le 2$ together with its
rigidity characterization by rotated Koebe functions, Koebe's $1/4$-theorem, pre-Schwarzian bounds,
Koebe's derivative, growth, and ratio distortion theorems on `Metric.ball (0 : ℂ) 1`, and radial
sharpness evaluations of the Koebe function.

## Main declarations

* `Complex.norm_iteratedDeriv_two_zero_div_two_le_two`,
  `Complex.norm_iteratedDeriv_two_zero_le_four`,
  `Complex.norm_iteratedDeriv_two_zero_div_two_eq_two_iff`: Bieberbach's $|a_2| \le 2$ bound and
  equality characterization by rotated Koebe functions.
* `Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht`,
  `Complex.ball_one_fourth_subset_image_of_isSchlicht`: Koebe's $1/4$-theorem.
* `Complex.norm_mul_iteratedDeriv_two_div_deriv_sub_le`,
  `Complex.re_mul_iteratedDeriv_two_div_deriv_bounds`: pre-Schwarzian bounds on $B(0, 1)$.
* `Complex.norm_deriv_bounds_of_isSchlicht`, `Complex.norm_bounds_of_isSchlicht`,
  `Complex.norm_mul_deriv_div_bounds_of_isSchlicht`: Koebe's derivative, growth, and ratio
  distortion theorems.
* `Complex.koebeFun_ofReal`, `Complex.koebeFun_neg_ofReal`, `Complex.deriv_koebeFun_ofReal`,
  `Complex.deriv_koebeFun_neg_ofReal`: radial sharpness evaluations of the Koebe function.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Bieberbach's second-coefficient bound, Koebe's quarter theorem, and distortion bounds -/

/-- **Bieberbach's theorem for $a_2$:** $|f''(0) / 2| \le 2$ for every $f \in \mathcal{S}$. -/
theorem norm_iteratedDeriv_two_zero_div_two_le_two {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2 := by
  obtain ⟨_, _, _, _, _, b, hg, hb1⟩ := exists_odd_isSchlicht_sq_eq hf
  have hle := norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion hg
  rw [show iteratedDeriv 2 f 0 / 2 = -2 * b 1 by linear_combination 2 * hb1,
    norm_mul, norm_neg, Complex.norm_ofNat]
  linarith

/-- Second-derivative form of Bieberbach's bound: $|f''(0)| \le 4$ for $f \in \mathcal{S}$. -/
theorem norm_iteratedDeriv_two_zero_le_four {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖iteratedDeriv 2 f 0‖ ≤ 4 := by
  have h := norm_iteratedDeriv_two_zero_div_two_le_two hf
  rw [norm_div, Complex.norm_ofNat] at h; linarith

private lemma surj_sq_unitBall {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, z ^ 2 = w := by
  refine ⟨Complex.sqrt w, ?_, Complex.sq_sqrt w⟩
  rw [mem_ball_zero_iff] at hw ⊢
  nlinarith [sq_nonneg ‖Complex.sqrt w‖, norm_nonneg (Complex.sqrt w),
    show ‖Complex.sqrt w‖ ^ 2 = ‖w‖ by rw [← norm_pow, Complex.sq_sqrt]]

/-- **Rigidity in Bieberbach's theorem:** $|f''(0) / 2| = 2$ holds if and only if $f$ agrees on
`Metric.ball (0 : ℂ) 1` with a rotated Koebe function $k_\theta$. -/
theorem norm_iteratedDeriv_two_zero_div_two_eq_two_iff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖iteratedDeriv 2 f 0 / 2‖ = 2 ↔
      ∃ θ : ℝ, Set.EqOn f (rotatedKoebeFun θ) (Metric.ball 0 1) := by
  constructor
  · intro heq2
    obtain ⟨h, hh, _, hhsq, _, b, hg, hb1⟩ := exists_odd_isSchlicht_sq_eq hf
    have hb1_norm : ‖b 1‖ = 1 := by
      rw [show iteratedDeriv 2 f 0 / 2 = -2 * b 1 by linear_combination 2 * hb1,
        norm_mul, norm_neg, Complex.norm_ofNat] at heq2; linarith
    have hjouk := eq_joukowski_of_hasExteriorSchlichtExpansion_of_norm_eq_one hg hb1_norm
    let u : ℂ := -b 1
    have hu_norm : ‖u‖ = 1 := by simp [u, hb1_norm]
    let θ : ℝ := Complex.arg u
    have hexp_θ : Complex.exp (θ * I) = u := by
      have h1 := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu_norm, ofReal_one, one_mul] at h1
    refine ⟨θ, fun w hw ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := surj_sq_unitBall hw
    rw [← hhsq z hz]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hh.map_zero, rotatedKoebeFun_apply]
    · have h1_lt : 1 < ‖z⁻¹‖ := by
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr (mem_ball_zero_iff.mp hz)
      have hgz := hjouk z⁻¹ h1_lt
      simp only [inv_inv, add_zero] at hgz
      have hhz_eq : h z = z / (1 - Complex.exp (θ * I) * z ^ 2) := by
        have h1 : (h z)⁻¹ = (1 - Complex.exp (θ * I) * z ^ 2) / z := by
          rw [hgz, hexp_θ]; dsimp [u]; field_simp [hz0]; ring
        rw [← inv_inv (h z), h1, inv_div]
      rw [hhz_eq, rotatedKoebeFun_apply, div_pow]
  · rintro ⟨θ, hfeq⟩
    have hev : f =ᶠ[𝓝 0] rotatedKoebeFun θ :=
      hfeq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_rotatedKoebeFun_zero, norm_mul,
      Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Koebe's One-Quarter Theorem (omitted-value form):** if $f \in \mathcal{S}$ omits
$w \in \mathbb{C}$ on `Metric.ball (0 : ℂ) 1`, then $1 / 4 \le \|w\|$. -/
theorem one_fourth_le_norm_of_notMem_image_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∉ f '' Metric.ball 0 1) : (1 : ℝ) / 4 ≤ ‖w‖ := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw0 : w ≠ 0 := fun h0 ↦ hw ⟨0, h0_mem, hf.map_zero.trans h0.symm⟩
  let g : ℂ → ℂ := fun z ↦ w * f z / (w - f z)
  have hsub_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, w - f z ≠ 0 :=
    fun z hz hsub ↦ hw ⟨z, hz, (sub_eq_zero.mp hsub).symm⟩
  have hd_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (w ^ 2 * deriv f z / (w - f z) ^ 2) z := by
    intro z hz
    have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hden := hsub_ne z hz
    exact ((hdf.const_mul w).div (hdf.const_sub w) hden).congr_deriv (by field_simp [hden]; ring)
  have hg_sch : IsSchlicht g := by
    refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hd_g z hz).differentiableAt.differentiableWithinAt, ?_,
      by simp [g, hf.map_zero], ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp [g] at heq; rw [div_eq_div_iff (hsub_ne z₁ hz₁) (hsub_ne z₂ hz₂)] at heq
      have hdiff : w ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination heq
      exact hf.injOn hz₁ hz₂
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 hw0)))
    · rw [(hd_g 0 h0_mem).deriv, hf.map_zero, hf.deriv_zero, sub_zero, mul_one,
        div_self (pow_ne_zero 2 hw0)]
  have han_f : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hd2_g : iteratedDeriv 2 g 0 / 2 = iteratedDeriv 2 f 0 / 2 + w⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv g =ᶠ[𝓝 0] fun z ↦ w ^ 2 * deriv f z / (w - f z) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz using (hd_g z hz).deriv
    have p1 : HasDerivAt (fun z ↦ w ^ 2 * deriv f z) (w ^ 2 * deriv (deriv f) 0) 0 :=
      (han_f.deriv.differentiableAt.hasDerivAt).const_mul (w ^ 2)
    have p2 : HasDerivAt (fun z ↦ (w - f z) ^ 2) (2 * (w - f 0) ^ 1 * (-deriv f 0)) 0 :=
      ((han_f.differentiableAt.hasDerivAt).const_sub w).pow 2
    have hdiv : HasDerivAt (fun z ↦ w ^ 2 * deriv f z / (w - f z) ^ 2)
        ((w ^ 2 * deriv (deriv f) 0 * (w - f 0) ^ 2 -
            w ^ 2 * deriv f 0 * (2 * (w - f 0) ^ 1 * (-deriv f 0))) /
          ((w - f 0) ^ 2) ^ 2) 0 := p1.div p2 (pow_ne_zero 2 (hsub_ne 0 h0_mem))
    rw [hev.deriv_eq, hdiv.deriv, hf.map_zero, hf.deriv_zero]; field_simp [hw0]; ring
  have hb_f := norm_iteratedDeriv_two_zero_div_two_le_two hf
  have hb_g := norm_iteratedDeriv_two_zero_div_two_le_two hg_sch
  have hinv_le : ‖w⁻¹‖ ≤ 4 := by
    rw [show w⁻¹ = iteratedDeriv 2 g 0 / 2 - iteratedDeriv 2 f 0 / 2 by linear_combination -hd2_g]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_inv] at hinv_le
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have := mul_le_mul_of_nonneg_right hinv_le hw_pos.le
  rwa [inv_mul_cancel₀ hw_pos.ne', mul_comm] at this

/-- **Koebe's One-Quarter Theorem:** $B(0, 1 / 4) \subseteq f(B(0, 1))$ for $f \in \mathcal{S}$. -/
theorem ball_one_fourth_subset_image_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ f '' Metric.ball 0 1 := by
  intro w hw
  by_contra hnot
  linarith [one_fourth_le_norm_of_notMem_image_of_isSchlicht hf hnot, mem_ball_zero_iff.mp hw]

private lemma norm_one_sub_ofReal_norm_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 : ℂ) - (‖z‖ : ℂ) ^ 2‖ = 1 - ‖z‖ ^ 2 := by
  simpa [Complex.conj_mul'] using TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz

/-- **Pre-Schwarzian inequality:** $|z f''(z) / f'(z) - 2 |z|^2 / (1 - |z|^2)| \le
4 |z| / (1 - |z|^2)$ for $f \in \mathcal{S}$ and $z \in B(0, 1)$. -/
theorem norm_mul_iteratedDeriv_two_div_deriv_sub_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * (iteratedDeriv 2 f z / deriv f z) - ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤
      4 * ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
  have h1_ne : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1_pos.ne'
  have hb := norm_iteratedDeriv_two_zero_div_two_le_two (isSchlicht_moebiusRenorm hf hz)
  rw [iteratedDeriv_two_moebiusRenorm_zero_div_two hf hz] at hb
  have hid : z * (iteratedDeriv 2 f z / deriv f z) - ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ) =
      (2 * z / (1 - (‖z‖ : ℂ) ^ 2)) *
        ((1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z / deriv f z) -
          starRingEnd ℂ z) := by
    push_cast; field_simp [h1_ne]; linear_combination 2 * Complex.mul_conj' z
  rw [hid, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_one_sub_ofReal_norm_sq hz_lt.le]
  calc
    2 * ‖z‖ / (1 - ‖z‖ ^ 2) *
        ‖(1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z / deriv f z) -
          starRingEnd ℂ z‖
      ≤ 2 * ‖z‖ / (1 - ‖z‖ ^ 2) * 2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 4 * ‖z‖ / (1 - ‖z‖ ^ 2) := by ring

/-- Two-sided real-part bounds on $z f''(z) / f'(z)$ for $f \in \mathcal{S}$ on $B(0, 1)$. -/
theorem re_mul_iteratedDeriv_two_div_deriv_bounds {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (2 * ‖z‖ ^ 2 - 4 * ‖z‖) / (1 - ‖z‖ ^ 2) ≤ (z * (iteratedDeriv 2 f z / deriv f z)).re ∧
      (z * (iteratedDeriv 2 f z / deriv f z)).re ≤ (2 * ‖z‖ ^ 2 + 4 * ‖z‖) / (1 - ‖z‖ ^ 2) := by
  have hnorm := norm_mul_iteratedDeriv_two_div_deriv_sub_le hf hz
  have habs : |(z * (iteratedDeriv 2 f z / deriv f z)).re - 2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)| ≤
      4 * ‖z‖ / (1 - ‖z‖ ^ 2) := by
    have hre := Complex.abs_re_le_norm
      (z * (iteratedDeriv 2 f z / deriv f z) - ((2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) : ℝ) : ℂ))
    rw [sub_re, ofReal_re] at hre; exact hre.trans hnorm
  rw [abs_le] at habs
  exact ⟨by rw [sub_div]; linarith [habs.1], by rw [add_div]; linarith [habs.2]⟩

private lemma hasDerivAt_ofReal_mul (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t :=
  (((hasDerivAt_id t).ofReal_comp).mul_const u).congr_deriv (one_mul u)

private lemma hasDerivAt_log_norm_deriv {f : ℂ → ℂ} {u : ℂ} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : InjOn f (Metric.ball 0 1))
    (hρu : (ρ : ℂ) * u ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖)
      ((u * (iteratedDeriv 2 f ((ρ : ℂ) * u) / deriv f ((ρ : ℂ) * u))).re) ρ := by
  have han : AnalyticAt ℂ f ((ρ : ℂ) * u) := hf.analyticAt (isOpen_ball.mem_nhds hρu)
  have hd_ne : deriv f ((ρ : ℂ) * u) ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hρu
  have hdf : HasDerivAt (deriv f ∘ fun t : ℝ ↦ (t : ℂ) * u)
      (u • deriv (deriv f) ((ρ : ℂ) * u)) ρ :=
    (han.deriv.differentiableAt.hasDerivAt).scomp ρ (hasDerivAt_ofReal_mul u ρ)
  have hlog_sq : HasDerivAt (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2))
      (2 * inner ℝ (deriv f ((ρ : ℂ) * u)) (u • deriv (deriv f) ((ρ : ℂ) * u)) /
        ‖deriv f ((ρ : ℂ) * u)‖ ^ 2) ρ :=
    hdf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne))
  have hev : (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖) =ᶠ[𝓝 ρ]
      (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2) / 2) := by
    filter_upwards with t
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  refine (hlog_sq.div_const 2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [smul_eq_mul, Complex.inner, ← Complex.normSq_eq_norm_sq, iteratedDeriv_succ,
    iteratedDeriv_one]
  have hdiv : u * (deriv (deriv f) ((ρ : ℂ) * u) / deriv f ((ρ : ℂ) * u)) =
      (starRingEnd ℂ (deriv f ((ρ : ℂ) * u)) * (u * deriv (deriv f) ((ρ : ℂ) * u))) /
        (Complex.normSq (deriv f ((ρ : ℂ) * u)) : ℂ) := by
    rw [_root_.div_eq_mul_inv, Complex.inv_def, ofReal_inv]; ring
  rw [hdiv, div_ofReal_re]
  have hns : Complex.normSq (deriv f ((ρ : ℂ) * u)) ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  field_simp [hns]

private lemma radial_unit_ray {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z ∧
      ∀ t ∈ Icc (0 : ℝ) ‖z‖, (t : ℂ) * (z / (‖z‖ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  refine ⟨hu, by field_simp [ofReal_ne_zero.mpr hr_pos.ne'], fun t ht ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu, mul_one]
  exact ht.2.trans_lt (mem_ball_zero_iff.mp hz)

/-- **Koebe's Derivative Distortion Theorem:** for every $f \in \mathcal{S}$ and $z \in B(0, 1)$,
$\frac{1 - |z|}{(1 + |z|)^3} \le |f'(z)| \le \frac{1 + |z|}{(1 - |z|)^3}$. -/
theorem norm_deriv_bounds_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.deriv_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
  let u : ℂ := z / (r : ℂ)
  let L : ℝ → ℝ := fun t ↦ Real.log ‖deriv f ((t : ℂ) * u)‖
  have hL_deriv : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt L ((u * (iteratedDeriv 2 f ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re) t :=
    fun t ht ↦ hasDerivAt_log_norm_deriv hf.differentiableOn hf.injOn (hmem t ht)
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt
  have hL0 : L 0 = 0 := by simp [L, hf.deriv_zero]
  let B_up : ℝ → ℝ := fun t ↦ -3 * Real.log (1 - t) + Real.log (1 + t)
  let B_low : ℝ → ℝ := fun t ↦ Real.log (1 - t) - 3 * Real.log (1 + t)
  have hB_derivs : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt B_up ((2 * t + 4) / (1 - t ^ 2)) t ∧
        HasDerivAt B_low ((2 * t - 4) / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : 1 + t ≠ 0 := by linarith [ht.1]
    have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log h1
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h2
    exact ⟨((d1.const_mul (-3)).add d2).congr_deriv (by field_simp [h1, h2, h3]; ring),
      (d1.sub (d2.const_mul 3)).congr_deriv (by field_simp [h1, h2, h3]; ring)⟩
  have hre_bounds : ∀ t ∈ Ico (0 : ℝ) r,
      (2 * t - 4) / (1 - t ^ 2) ≤
        (u * (iteratedDeriv 2 f ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ∧
      (u * (iteratedDeriv 2 f ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ≤
        (2 * t + 4) / (1 - t ^ 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [ofReal_zero, zero_mul, hf.deriv_zero, div_one, mul_zero, zero_sub, zero_add,
        zero_pow two_ne_zero, sub_zero]
      have habs : |(u * iteratedDeriv 2 f 0).re| ≤ 4 :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, hu_norm, one_mul]; exact norm_iteratedDeriv_two_zero_le_four hf)
      rw [abs_le] at habs; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    · have htu_norm : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      have hb := re_mul_iteratedDeriv_two_div_deriv_bounds hf (hmem t ⟨ht.1, ht.2.le⟩)
      rw [htu_norm, mul_assoc, Complex.re_ofReal_mul] at hb
      exact ⟨le_of_mul_le_mul_left (by linarith [hb.1, show (2 * t ^ 2 - 4 * t) / (1 - t ^ 2) =
          t * ((2 * t - 4) / (1 - t ^ 2)) by ring]) ht_pos,
        le_of_mul_le_mul_left (by linarith [hb.2, show (2 * t ^ 2 + 4 * t) / (1 - t ^ 2) =
          t * ((2 * t + 4) / (1 - t ^ 2)) by ring]) ht_pos⟩
  have h_up := image_le_of_deriv_right_le_deriv_boundary hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [hL0, B_up])
    (fun t ht ↦ (hB_derivs t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).2) ⟨hr_pos.le, le_rfl⟩
  have h_low := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hB_derivs t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).2.hasDerivWithinAt) (by simp [hL0, B_low]) hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).1) ⟨hr_pos.le, le_rfl⟩
  have hdfz_pos : 0 < ‖deriv f z‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz)
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have hLr_val : L r = Real.log ‖deriv f z‖ := by dsimp [L, u, r]; rw [hru]
  rw [hLr_val, show B_up r = Real.log ((1 + r) / (1 - r) ^ 3) by
    dsimp [B_up]; rw [Real.log_div h1pr.ne' (pow_ne_zero 3 h1mr.ne'), Real.log_pow]
    push_cast; ring] at h_up
  rw [hLr_val, show B_low r = Real.log ((1 - r) / (1 + r) ^ 3) by
    dsimp [B_low]; rw [Real.log_div h1mr.ne' (pow_ne_zero 3 h1pr.ne'), Real.log_pow]
    push_cast; ring] at h_low
  exact ⟨(Real.log_le_log_iff (by positivity) hdfz_pos).mp h_low,
    (Real.log_le_log_iff hdfz_pos (by positivity)).mp h_up⟩

/-- **Koebe's Growth Distortion Theorem:** for every $f \in \mathcal{S}$ and $z \in B(0, 1)$,
$\frac{|z|}{(1 + |z|)^2} \le |f(z)| \le \frac{|z|}{(1 - |z|)^2}$. -/
theorem norm_bounds_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.map_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  constructor
  · by_cases hfz_ge : (1 : ℝ) / 4 ≤ ‖f z‖
    · exact (by rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
                nlinarith [sq_nonneg (1 - ‖z‖)] : ‖z‖ / (1 + ‖z‖) ^ 2 ≤ 1 / 4).trans hfz_ge
    push Not at hfz_ge
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * f z ∈ f '' Metric.ball 0 1 := fun t ht ↦ by
      apply ball_one_fourth_subset_image_of_isSchlicht hf
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by linarith)
    let β : ℝ → ℂ := fun t ↦ Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z)
    have hβ0 : β 0 = 0 := by
      simpa [β, hf.map_zero] using hf.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
    have hβ1 : β 1 = z := by simpa [β] using hf.injOn.leftInvOn_invFunOn hz
    have hβ_mem : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ Metric.ball (0 : ℂ) 1 := by
      intro t ht; obtain ⟨w, hw, hw_eq⟩ := hseg t ht
      change Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z) ∈ Metric.ball 0 1
      rwa [← hw_eq, hf.injOn.leftInvOn_invFunOn hw]
    have hβ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (f z * (deriv f (β t))⁻¹) t := by
      intro t ht
      have hg_at := TauCeti.hasDerivAt_invFunOn hf.differentiableOn isOpen_ball hf.injOn
        (hβ_mem t ht)
      rw [Function.invFunOn_eq (hseg t ht)] at hg_at
      exact (hg_at.scomp t (hasDerivAt_ofReal_mul (f z) t)).congr_deriv (smul_eq_mul _ _)
    let Φ : ℝ → ℝ := fun t ↦ ‖β t‖ / (1 + ‖β t‖) ^ 2
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
      have hnc : ContinuousOn (fun t ↦ ‖β t‖) (Icc 0 1) :=
        continuous_norm.comp_continuousOn fun t ht ↦ (hβ_deriv t ht).continuousAt.continuousWithinAt
      exact hnc.div ((continuousOn_const.add hnc).pow 2) fun t _ ↦ by positivity
    have hliminf : ∀ t ∈ Ico (0 : ℝ) 1, ∀ bnd : ℝ, ‖f z‖ < bnd →
        ∃ᶠ s in 𝓝[>] t, slope Φ t s < bnd := by
      intro t ht bnd hbnd
      have hmem_t := hβ_mem t ⟨ht.1, ht.2.le⟩
      have ht_lt1 : ‖β t‖ < 1 := mem_ball_zero_iff.mp hmem_t
      let c : ℝ := (1 - ‖β t‖) / (1 + ‖β t‖) ^ 3
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have hnorm_v : ‖f z * (deriv f (β t))⁻¹‖ ≤ ‖f z‖ / c := by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hc_pos
          (norm_deriv_bounds_of_isSchlicht hf hmem_t).1
      have hβ_at : ContinuousAt (fun s : ℝ ↦ ‖β s‖) t :=
        (hβ_deriv t ⟨ht.1, ht.2.le⟩).continuousAt.norm
      have h2 : ContinuousAt (fun s : ℝ ↦
          (1 - ‖β s‖ * ‖β t‖) / ((1 + ‖β s‖) ^ 2 * (1 + ‖β t‖) ^ 2)) t :=
        (continuousAt_const.sub (hβ_at.mul continuousAt_const)).div
          (((continuousAt_const.add hβ_at).pow 2).mul continuousAt_const) (by positivity)
      have h2_val : (1 - ‖β t‖ * ‖β t‖) / ((1 + ‖β t‖) ^ 2 * (1 + ‖β t‖) ^ 2) = c := by
        dsimp [c]; have hden : 1 + ‖β t‖ ≠ 0 := by positivity
        field_simp [hden]; ring
      have hlim_prod : Tendsto (fun s : ℝ ↦
          ‖slope β t s‖ * ((1 - ‖β s‖ * ‖β t‖) / ((1 + ‖β s‖) ^ 2 * (1 + ‖β t‖) ^ 2)))
          (𝓝[>] t) (𝓝 (‖f z * (deriv f (β t))⁻¹‖ * c)) :=
        (((hasDerivAt_iff_tendsto_slope.mp (hβ_deriv t ⟨ht.1, ht.2.le⟩)).mono_left
          (nhdsWithin_mono t fun s hs ↦ ne_of_gt hs)).norm).mul
          (h2_val ▸ h2.tendsto.mono_left nhdsWithin_le_nhds)
      have hprod_lt : ‖f z * (deriv f (β t))⁻¹‖ * c < bnd := by
        have := mul_le_mul_of_nonneg_right hnorm_v hc_pos.le
        rw [div_mul_cancel₀ _ hc_pos.ne'] at this; exact this.trans_lt hbnd
      refine Filter.Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht.2,
        hlim_prod.eventually (gt_mem_nhds hprod_lt)] with s hs_gt hs_Ioo hs_lt
      have hs_lt1 := mem_ball_zero_iff.mp (hβ_mem s ⟨ht.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩)
      have hst_pos : 0 < s - t := sub_pos.mpr hs_gt
      have hnum_pos : 0 ≤ (1 - ‖β s‖ * ‖β t‖) / ((1 + ‖β s‖) ^ 2 * (1 + ‖β t‖) ^ 2) :=
        div_nonneg (by nlinarith [norm_nonneg (β s), norm_nonneg (β t)]) (by positivity)
      have hΦ_diff : Φ s - Φ t =
          (‖β s‖ - ‖β t‖) * ((1 - ‖β s‖ * ‖β t‖) / ((1 + ‖β s‖) ^ 2 * (1 + ‖β t‖) ^ 2)) := by
        dsimp [Φ]; have hd1 : 1 + ‖β s‖ ≠ 0 := by positivity
        have hd2 : 1 + ‖β t‖ ≠ 0 := by positivity
        field_simp [hd1, hd2]; ring
      have hsl_le : slope Φ t s ≤
          ‖slope β t s‖ * ((1 - ‖β s‖ * ‖β t‖) / ((1 + ‖β s‖) ^ 2 * (1 + ‖β t‖) ^ 2)) := by
        rw [slope_def_field, hΦ_diff, mul_div_right_comm]
        have hdiv_le : (‖β s‖ - ‖β t‖) / (s - t) ≤ ‖slope β t s‖ := by
          rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le),
            div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.mpr hst_pos.le)
        exact mul_le_mul_of_nonneg_right hdiv_le hnum_pos
      exact hsl_le.trans_lt hs_lt
    have hB_cont : ContinuousOn (fun s : ℝ ↦ ‖f z‖ * s) (Icc 0 1) :=
      continuousOn_const.mul continuousOn_id
    have hB_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ ‖f z‖ * s) ‖f z‖ (Ici t) t :=
      fun t _ ↦ (((hasDerivAt_id t).const_mul ‖f z‖).congr_deriv (mul_one _)).hasDerivWithinAt
    simpa [Φ, hβ1] using image_le_of_liminf_slope_right_le_deriv_boundary hΦ_cont
      (by simp [Φ, hβ0]) hB_cont hB_deriv hliminf (right_mem_Icc.mpr zero_le_one)
  · obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
    let u : ℂ := z / (r : ℂ)
    let γ : ℝ → ℂ := fun t ↦ f ((t : ℂ) * u)
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt γ (u • deriv f ((t : ℂ) * u)) t := fun t ht ↦
      ((hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).scomp t
        (hasDerivAt_ofReal_mul u t)
    let B : ℝ → ℝ := fun t ↦ t / (1 - t) ^ 2
    have hB_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt B ((1 + t) / (1 - t) ^ 3) t := by
      intro t ht
      have h1 : 1 - t ≠ 0 := by linarith [ht.2]
      have dden : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
        ((hasDerivAt_id t).const_sub 1).pow 2
      exact ((hasDerivAt_id (𝕜 := ℝ) t).div dden (pow_ne_zero 2 h1)).congr_deriv
        (by dsimp [id]; field_simp [h1]; ring)
    simpa [γ, u, hru, B, r] using image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [γ, hf.map_zero, B])
      (fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (fun t ht ↦ by
        rw [norm_smul, hu_norm, one_mul]
        have hd_up := (norm_deriv_bounds_of_isSchlicht hf (hmem t ⟨ht.1, ht.2.le⟩)).2
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one] at hd_up)
      ⟨hr_pos.le, le_rfl⟩

/-- **Koebe's Ratio Distortion Theorem:** for every $f \in \mathcal{S}$ and nonzero $z \in B(0, 1)$,
$\frac{1 - |z|}{1 + |z|} \le \bigl|\frac{z f'(z)}{f(z)}\bigr| \le \frac{1 + |z|}{1 - |z|}$. -/
theorem norm_mul_deriv_div_bounds_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ ‖z * deriv f z / f z‖ ∧
      ‖z * deriv f z / f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  obtain ⟨hlow, hup⟩ := norm_bounds_of_isSchlicht (isSchlicht_moebiusRenorm hf hz) hnz
  have hval : moebiusRenorm f z (-z) = -f z / ((1 - (‖z‖ : ℂ) ^ 2) * deriv f z) := by
    simp [moebiusRenorm_apply, hf.map_zero]
  have h1_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
  rw [hval, norm_div, norm_neg, norm_mul, norm_one_sub_ofReal_norm_sq hz_lt.le,
    norm_neg] at hlow hup
  have hfz_pos : 0 < ‖f z‖ :=
    norm_pos_iff.mpr fun h0 ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (h0.trans hf.map_zero.symm))
  have hdfz_pos : 0 < ‖deriv f z‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz)
  have h1mr : 0 < 1 - ‖z‖ := by linarith
  have h1pr : 0 < 1 + ‖z‖ := by positivity
  rw [norm_div, norm_mul]
  constructor
  · rw [div_le_div_iff₀ (mul_pos h1_pos hdfz_pos) (sq_pos_of_pos h1mr)] at hup
    rw [div_le_div_iff₀ h1pr hfz_pos]
    exact le_of_mul_le_mul_left (a := 1 - ‖z‖) (by linarith [hup]) h1mr
  · rw [div_le_div_iff₀ (sq_pos_of_pos h1pr) (mul_pos h1_pos hdfz_pos)] at hlow
    rw [div_le_div_iff₀ hfz_pos h1mr]
    exact le_of_mul_le_mul_left (a := 1 + ‖z‖) (by linarith [hlow]) h1pr

/-! ### Radial sharpness of the Koebe function -/

/-- Radial evaluation $k(r) = r / (1 - r)^2$ attaining the upper Koebe growth bound. -/
theorem koebeFun_ofReal (r : ℝ) : koebeFun (r : ℂ) = ((r / (1 - r) ^ 2 : ℝ) : ℂ) := by simp

/-- Radial evaluation $k(-r) = -r / (1 + r)^2$ attaining the lower Koebe growth bound. -/
theorem koebeFun_neg_ofReal (r : ℝ) : koebeFun (-(r : ℂ)) = ((-r / (1 + r) ^ 2 : ℝ) : ℂ) := by
  rw [← ofReal_neg, koebeFun_ofReal, sub_neg_eq_add]

/-- Radial derivative evaluation $k'(r) = (1 + r) / (1 - r)^3$ for $r < 1$. -/
theorem deriv_koebeFun_ofReal {r : ℝ} (hr : r < 1) :
    deriv koebeFun (r : ℂ) = (((1 + r) / (1 - r) ^ 3 : ℝ) : ℂ) := by
  have hne : 1 - Complex.exp ((0 : ℝ) * I) * (r : ℂ) ≠ 0 := by
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    exact sub_ne_zero.mpr (by exact_mod_cast hr.ne')
  have hd := (hasDerivAt_rotatedKoebeFun 0 hne).deriv
  rw [funext rotatedKoebeFun_zero] at hd; simpa using hd

/-- Radial derivative evaluation $k'(-r) = (1 - r) / (1 + r)^3$ for $-1 < r$. -/
theorem deriv_koebeFun_neg_ofReal {r : ℝ} (hr : -1 < r) :
    deriv koebeFun (-(r : ℂ)) = (((1 - r) / (1 + r) ^ 3 : ℝ) : ℂ) := by
  simpa [sub_neg_eq_add, ← sub_eq_add_neg] using deriv_koebeFun_ofReal (r := -r) (by linarith)

end Complex
