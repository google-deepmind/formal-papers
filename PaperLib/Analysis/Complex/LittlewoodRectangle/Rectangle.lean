module

public import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Littlewood's Rectangle Lemma

This module proves **Littlewood's rectangle lemma** (`Complex.littlewood_rectangle`) and its
real-part inequality form (`Complex.littlewood_rectangle_le`):

For `z w : ℂ` with `z.re ≤ w.re` and `z.im ≤ w.im`, let `f` be analytic on an open set `U`
containing `Rectangle z w`, nonvanishing on the bottom (`y = z.im`), top (`y = w.im`), and right
(`x = w.re`) edges, and nonzero somewhere on `Rectangle z w`. Given continuous argument lifts
`θ_bot`, `θ_top`, and `θ_right` matching at the right corners `w.re + z.im * I` and
`w.re + w.im * I`,
```
2 * π * ∑' ρ ∈ Rectangle z w, (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re) =
  (∫ y in z.im..w.im,
    Real.log ‖f (z.re + y * I)‖ - Real.log ‖f (w.re + y * I)‖) +
  (∫ x in z.re..w.re, θ_top x - θ_bot x).
```
Here `Real.log 0 = 0` is used only at isolated zeros on the left edge `x = z.re`, which form a
finite set of measure zero (and have `ρ.re - z.re = 0`).

## Main declarations

* `Complex.littlewood_rectangle`
* `Complex.littlewood_rectangle_le`

## References

* Arindam Roy, Kevin You, *Non-zero values of a family of approximations of a class of
  $L$-functions*, arXiv:2411.08364 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Complex

private lemma im_integral_boundary_rect_of_differentiableOn
    {L : ℂ → ℂ} {z w : ℂ} (hL : DifferentiableOn ℂ L (Rectangle z w)) :
    (∫ y : ℝ in z.im..w.im, (L ((z.re : ℂ) + (y : ℂ) * I)).re -
        (L ((w.re : ℂ) + (y : ℂ) * I)).re) +
      (∫ x : ℝ in z.re..w.re, (L ((x : ℂ) + (w.im : ℂ) * I)).im -
        (L ((x : ℂ) + (z.im : ℂ) * I)).im) = 0 := by
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn L z w hL
  have hcont := hL.continuousOn
  have hcont_bot : ContinuousOn (fun x : ℝ ↦ L ((x : ℂ) + (z.im : ℂ) * I)) (uIcc z.re w.re) :=
    hcont.comp (by fun_prop) fun x hx ↦ ⟨by simp [hx], by simp [left_mem_uIcc]⟩
  have hcont_top : ContinuousOn (fun x : ℝ ↦ L ((x : ℂ) + (w.im : ℂ) * I)) (uIcc z.re w.re) :=
    hcont.comp (by fun_prop) fun x hx ↦ ⟨by simp [hx], by simp [right_mem_uIcc]⟩
  have hcont_right : ContinuousOn (fun y : ℝ ↦ L ((w.re : ℂ) + (y : ℂ) * I)) (uIcc z.im w.im) :=
    hcont.comp (by fun_prop) fun y hy ↦ ⟨by simp [right_mem_uIcc], by simp [hy]⟩
  have hcont_left : ContinuousOn (fun y : ℝ ↦ L ((z.re : ℂ) + (y : ℂ) * I)) (uIcc z.im w.im) :=
    hcont.comp (by fun_prop) fun y hy ↦ ⟨by simp [left_mem_uIcc], by simp [hy]⟩
  have hint_bot := hcont_bot.intervalIntegrable (μ := volume)
  have hint_top := hcont_top.intervalIntegrable (μ := volume)
  have hint_right := hcont_right.intervalIntegrable (μ := volume)
  have hint_left := hcont_left.intervalIntegrable (μ := volume)
  have hre_left : IntervalIntegrable (fun y : ℝ ↦ (L ((z.re : ℂ) + (y : ℂ) * I)).re)
      volume z.im w.im :=
    (Complex.continuous_re.comp_continuousOn hcont_left).intervalIntegrable
  have hre_right : IntervalIntegrable (fun y : ℝ ↦ (L ((w.re : ℂ) + (y : ℂ) * I)).re)
      volume z.im w.im :=
    (Complex.continuous_re.comp_continuousOn hcont_right).intervalIntegrable
  have him_top : IntervalIntegrable (fun x : ℝ ↦ (L ((x : ℂ) + (w.im : ℂ) * I)).im)
      volume z.re w.re :=
    (Complex.continuous_im.comp_continuousOn hcont_top).intervalIntegrable
  have him_bot : IntervalIntegrable (fun x : ℝ ↦ (L ((x : ℂ) + (z.im : ℂ) * I)).im)
      volume z.re w.re :=
    (Complex.continuous_im.comp_continuousOn hcont_bot).intervalIntegrable
  have him := congrArg Complex.im hrect
  simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, smul_eq_mul, mul_im,
    I_re, I_im, one_mul, zero_mul, zero_add] at him
  have hbot_eq : imCLM (∫ (x : ℝ) in z.re..w.re, L ((x : ℂ) + (z.im : ℂ) * I)) =
      ∫ (x : ℝ) in z.re..w.re, (L ((x : ℂ) + (z.im : ℂ) * I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint_bot).symm
  have htop_eq : imCLM (∫ (x : ℝ) in z.re..w.re, L ((x : ℂ) + (w.im : ℂ) * I)) =
      ∫ (x : ℝ) in z.re..w.re, (L ((x : ℂ) + (w.im : ℂ) * I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint_top).symm
  have hright_eq : reCLM (∫ (y : ℝ) in z.im..w.im, L ((w.re : ℂ) + (y : ℂ) * I)) =
      ∫ (y : ℝ) in z.im..w.im, (L ((w.re : ℂ) + (y : ℂ) * I)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_right).symm
  have hleft_eq : reCLM (∫ (y : ℝ) in z.im..w.im, L ((z.re : ℂ) + (y : ℂ) * I)) =
      ∫ (y : ℝ) in z.im..w.im, (L ((z.re : ℂ) + (y : ℂ) * I)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_left).symm
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hbot_eq htop_eq hright_eq hleft_eq
  rw [intervalIntegral.integral_sub hre_left hre_right,
    intervalIntegral.integral_sub him_top him_bot]
  linarith [him, hbot_eq, htop_eq, hright_eq, hleft_eq]

private lemma im_branch_eq_argLift_sub_const {g L : ℝ → ℂ} {a b c₀ : ℝ}
    (hab : a ≤ b) (hLcont : ContinuousOn L (Icc a b))
    (hLexp : ∀ x ∈ Icc a b, Complex.exp (L x) = g x)
    {θ : ℝ → ℝ} (hθ : IsArgLift g a b θ) (hpt : c₀ ∈ Icc a b) :
    ∀ x ∈ Icc a b, (L x).im = θ x + ((L c₀).im - θ c₀) := by
  have hgnz : ∀ x ∈ Icc a b, g x ≠ 0 := fun x hx ↦ hLexp x hx ▸ Complex.exp_ne_zero (L x)
  have him_lift : IsArgLift g a b (fun x ↦ (L x).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn hLcont, fun x hx ↦ ?_⟩
    have hexp_eq : Complex.exp (L x) =
        Complex.exp ((L x).re : ℂ) * Complex.exp (((L x).im : ℂ) * I) := by
      rw [← Complex.exp_add, Complex.re_add_im]
    have hnorm : (‖g x‖ : ℂ) = Complex.exp ((L x).re : ℂ) := by
      rw [← hLexp x hx, Complex.norm_exp, ← Complex.ofReal_exp]
    dsimp only
    rw [hnorm]
    exact (hLexp x hx).symm.trans hexp_eq
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_isArgLift hab hgnz him_lift hθ
  intro x hx
  have hx' := hm x hx
  have hc' := hm c₀ hpt
  linarith

private lemma littlewood_exp_branch {g L : ℂ → ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hL : DifferentiableOn ℂ L (Rectangle z w))
    (hLexp : ∀ s ∈ Rectangle z w, Complex.exp (L s) = g s)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ g ((x : ℂ) + (z.im : ℂ) * I)) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ g ((x : ℂ) + (w.im : ℂ) * I)) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ g ((w.re : ℂ) + (y : ℂ) * I)) z.im w.im θ_right)
    (h_bot_right : θ_bot w.re = θ_right z.im)
    (h_top_right : θ_top w.re = θ_right w.im) :
    (∫ y : ℝ in z.im..w.im,
        Real.log ‖g ((z.re : ℂ) + (y : ℂ) * I)‖ - Real.log ‖g ((w.re : ℂ) + (y : ℂ) * I)‖) +
      (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) = 0 := by
  have hcont := hL.continuousOn
  have hbot_mem : ∀ x ∈ Icc z.re w.re, (x : ℂ) + (z.im : ℂ) * I ∈ Rectangle z w := fun x hx ↦
    ⟨by rw [uIcc_of_le hre]; simpa using hx, by simp [left_mem_uIcc]⟩
  have htop_mem : ∀ x ∈ Icc z.re w.re, (x : ℂ) + (w.im : ℂ) * I ∈ Rectangle z w := fun x hx ↦
    ⟨by rw [uIcc_of_le hre]; simpa using hx, by simp [right_mem_uIcc]⟩
  have hright_mem : ∀ y ∈ Icc z.im w.im, (w.re : ℂ) + (y : ℂ) * I ∈ Rectangle z w := fun y hy ↦
    ⟨by simp [right_mem_uIcc], by rw [uIcc_of_le him]; simpa using hy⟩
  have hbot_eq := im_branch_eq_argLift_sub_const hre
    (hcont.comp (by fun_prop) hbot_mem) (fun x hx ↦ hLexp _ (hbot_mem x hx))
    h_bot (right_mem_Icc.mpr hre)
  have htop_eq := im_branch_eq_argLift_sub_const hre
    (hcont.comp (by fun_prop) htop_mem) (fun x hx ↦ hLexp _ (htop_mem x hx))
    h_top (right_mem_Icc.mpr hre)
  have hright_eq := im_branch_eq_argLift_sub_const him
    (hcont.comp (by fun_prop) hright_mem) (fun y hy ↦ hLexp _ (hright_mem y hy))
    h_right (left_mem_Icc.mpr him)
  have hbot_c : (L ((w.re : ℂ) + (z.im : ℂ) * I)).im - θ_bot w.re =
      (L ((w.re : ℂ) + (w.im : ℂ) * I)).im - θ_top w.re := by
    have htr : (L ((w.re : ℂ) + (w.im : ℂ) * I)).im =
        θ_right w.im + ((L ((w.re : ℂ) + (z.im : ℂ) * I)).im - θ_right z.im) :=
      hright_eq w.im (right_mem_Icc.mpr him)
    linarith [h_bot_right, h_top_right]
  have hrect := im_integral_boundary_rect_of_differentiableOn hL
  have h1 : (∫ y : ℝ in z.im..w.im,
        (L ((z.re : ℂ) + (y : ℂ) * I)).re - (L ((w.re : ℂ) + (y : ℂ) * I)).re) =
      ∫ y : ℝ in z.im..w.im,
        Real.log ‖g ((z.re : ℂ) + (y : ℂ) * I)‖ - Real.log ‖g ((w.re : ℂ) + (y : ℂ) * I)‖ := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hl : (L ((z.re : ℂ) + (y : ℂ) * I)).re = Real.log ‖g ((z.re : ℂ) + (y : ℂ) * I)‖ := by
      rw [← hLexp _ ⟨by simp [left_mem_uIcc], by simp [hy]⟩, Complex.norm_exp, Real.log_exp]
    have hr : (L ((w.re : ℂ) + (y : ℂ) * I)).re = Real.log ‖g ((w.re : ℂ) + (y : ℂ) * I)‖ := by
      rw [← hLexp _ ⟨by simp [right_mem_uIcc], by simp [hy]⟩, Complex.norm_exp, Real.log_exp]
    rw [hl, hr]
  have h2 : (∫ x : ℝ in z.re..w.re,
        (L ((x : ℂ) + (w.im : ℂ) * I)).im - (L ((x : ℂ) + (z.im : ℂ) * I)).im) =
      ∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hre] at hx
    have ht : (L ((x : ℂ) + (w.im : ℂ) * I)).im =
        θ_top x + ((L ((w.re : ℂ) + (w.im : ℂ) * I)).im - θ_top w.re) := htop_eq x hx
    have hb : (L ((x : ℂ) + (z.im : ℂ) * I)).im =
        θ_bot x + ((L ((w.re : ℂ) + (z.im : ℂ) * I)).im - θ_bot w.re) := hbot_eq x hx
    linarith
  linarith

private lemma littlewood_linear_exterior {z w ρ : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hρ : ρ ∉ Rectangle z w)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ (x : ℂ) + (z.im : ℂ) * I - ρ) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ (x : ℂ) + (w.im : ℂ) * I - ρ) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ (w.re : ℂ) + (y : ℂ) * I - ρ) z.im w.im θ_right)
    (h_bot_right : θ_bot w.re = θ_right z.im)
    (h_top_right : θ_top w.re = θ_right w.im) :
    (∫ y : ℝ in z.im..w.im,
        Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ‖ - Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ‖) +
      (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) = 0 := by
  let r₀ : ℝ := Metric.infDist ρ (Rectangle z w)
  have hne_R : (Rectangle z w).Nonempty :=
    ⟨z, by rw [Rectangle]; exact ⟨left_mem_uIcc, left_mem_uIcc⟩⟩
  have hr₀ : 0 < r₀ :=
    (Complex.isClosed_rectangle z w).notMem_iff_infDist_pos hne_R |>.mp hρ
  let V : Set ℂ := Ioo (z.re - r₀ / 2) (w.re + r₀ / 2) ×ℂ Ioo (z.im - r₀ / 2) (w.im + r₀ / 2)
  have hRV : Rectangle z w ⊆ V := by
    rintro s ⟨hsre, hsim⟩
    rw [uIcc_of_le hre] at hsre
    rw [uIcc_of_le him] at hsim
    exact ⟨⟨by linarith [hsre.1], by linarith [hsre.2]⟩,
      ⟨by linarith [hsim.1], by linarith [hsim.2]⟩⟩
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hV_conv : Convex ℝ V := by
    have hprod : V = Complex.equivRealProdCLM.symm ''
        (Ioo (z.re - r₀ / 2) (w.re + r₀ / 2) ×ˢ Ioo (z.im - r₀ / 2) (w.im + r₀ / 2)) := by
      ext s
      simp only [V, mem_image, mem_prod, mem_reProdIm, Prod.exists]
      constructor
      · intro hs
        exact ⟨s.re, s.im, hs, Complex.ext rfl rfl⟩
      · rintro ⟨a, b, hab, rfl⟩
        exact hab
    rw [hprod]
    exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_image _
  have hV_sc : IsSimplyConnected V :=
    hV_conv.isSimplyConnected ⟨z, hRV ⟨left_mem_uIcc, left_mem_uIcc⟩⟩
  have hρV : ρ ∉ V := by
    intro hmem
    have hex_re : ∃ x ∈ Icc z.re w.re, |ρ.re - x| < r₀ / 2 := by
      rcases le_total ρ.re z.re with h1 | h1
      · exact ⟨z.re, ⟨le_rfl, hre⟩, by rw [abs_of_nonpos (by linarith)]; linarith [hmem.1.1]⟩
      · rcases le_total ρ.re w.re with h2 | h2
        · exact ⟨ρ.re, ⟨h1, h2⟩, by rw [sub_self, abs_zero]; positivity⟩
        · exact ⟨w.re, ⟨hre, le_rfl⟩, by rw [abs_of_nonneg (by linarith)]; linarith [hmem.1.2]⟩
    have hex_im : ∃ y ∈ Icc z.im w.im, |ρ.im - y| < r₀ / 2 := by
      rcases le_total ρ.im z.im with h1 | h1
      · exact ⟨z.im, ⟨le_rfl, him⟩, by rw [abs_of_nonpos (by linarith)]; linarith [hmem.2.1]⟩
      · rcases le_total ρ.im w.im with h2 | h2
        · exact ⟨ρ.im, ⟨h1, h2⟩, by rw [sub_self, abs_zero]; positivity⟩
        · exact ⟨w.im, ⟨him, le_rfl⟩, by rw [abs_of_nonneg (by linarith)]; linarith [hmem.2.2]⟩
    obtain ⟨x, hx, hdx⟩ := hex_re
    obtain ⟨y, hy, hdy⟩ := hex_im
    have hpR : (x : ℂ) + (y : ℂ) * I ∈ Rectangle z w := by
      refine ⟨?_, ?_⟩
      · rw [uIcc_of_le hre]; simpa using hx
      · rw [uIcc_of_le him]; simpa using hy
    have hinf_le : r₀ ≤ dist ρ ((x : ℂ) + (y : ℂ) * I) := Metric.infDist_le_dist_of_mem hpR
    have hdist_lt : dist ρ ((x : ℂ) + (y : ℂ) * I) < r₀ := by
      rw [Complex.dist_eq]
      calc ‖ρ - ((x : ℂ) + (y : ℂ) * I)‖
          = ‖((ρ.re - x : ℝ) : ℂ) + ((ρ.im - y : ℝ) : ℂ) * I‖ := by
            congr 1; apply Complex.ext <;> simp
        _ ≤ ‖((ρ.re - x : ℝ) : ℂ)‖ + ‖((ρ.im - y : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |ρ.re - x| + |ρ.im - y| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hdx hdy
        _ = r₀ := add_halves r₀
    linarith
  obtain ⟨L, hLd, hLexp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hV_sc hV_open
    (g := fun s ↦ s - ρ) ((differentiableOn_id.sub (differentiableOn_const ρ)))
    (by rintro ⟨s, hs, h0⟩; exact hρV (sub_eq_zero.mp h0 ▸ hs))
  exact littlewood_exp_branch hre him (hLd.mono hRV) (fun s hs ↦ hLexp (hRV hs))
    h_bot h_top h_right h_bot_right h_top_right

private lemma intervalIntegrable_log_norm_vert (α β a y₀ y₁ : ℝ) :
    IntervalIntegrable
      (fun y : ℝ ↦ Real.log ‖(a : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖)
      volume y₀ y₁ := by
  by_cases haα : a = α
  · subst haα
    have hcongr : (fun y : ℝ ↦ Real.log ‖(a : ℂ) + (y : ℂ) * I - ((a : ℂ) + (β : ℂ) * I)‖) =
        fun y : ℝ ↦ Real.log (y - β) := by
      ext y
      have h1 : (a : ℂ) + (y : ℂ) * I - ((a : ℂ) + (β : ℂ) * I) = ((y - β : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h1, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        Real.log_abs]
    rw [hcongr]
    simpa [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := y₀ - β) (b := y₁ - β)).comp_sub_right β
  · refine Continuous.intervalIntegrable ?_ y₀ y₁
    refine Real.continuousOn_log.comp_continuous (by fun_prop) fun y ↦ ?_
    have hne0 : (a : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I) ≠ 0 := fun h ↦ haα (by
      have hre := congrArg Complex.re h
      simpa [sub_eq_zero] using hre)
    exact norm_ne_zero_iff.mpr hne0

private lemma intervalIntegrable_arg_horiz (α β x₀ x₁ y : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg)
      volume x₀ x₁ := by
  have hme : Measurable (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) :=
    Complex.measurable_arg.comp ((Complex.continuous_ofReal.add continuous_const).sub
      continuous_const).measurable
  exact intervalIntegrable_iff.mpr
    (Measure.integrableOn_of_bounded
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
      hme.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Complex.abs_arg_le_pi _))

private lemma integral_log_norm_re_pos_rect {α β a y₀ y₁ : ℝ} (hαa : α < a) (hy : y₀ ≤ y₁) :
    (∫ y : ℝ in y₀..y₁, Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
        Real.log ‖(a : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) +
      (∫ x : ℝ in α..a, ((x : ℂ) + (y₁ : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
        ((x : ℂ) + (y₀ : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) = 0 := by
  let ρ : ℂ := (α : ℂ) + (β : ℂ) * I
  let F : ℝ → ℝ := fun δ ↦
    (∫ y : ℝ in y₀..y₁, Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖ -
        Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖) +
      (∫ x : ℝ in (α + δ)..a, ((x : ℂ) + (y₁ : ℂ) * I - ρ).arg -
        ((x : ℂ) + (y₀ : ℂ) * I - ρ).arg)
  have hF0 : ∀ δ ∈ Ioo (0 : ℝ) (a - α), F δ = 0 := by
    intro δ hδ
    let z' : ℂ := ((α + δ : ℝ) : ℂ) + (y₀ : ℂ) * I
    let w' : ℂ := (a : ℂ) + (y₁ : ℂ) * I
    have hre' : z'.re ≤ w'.re := by simp [z', w']; linarith [hδ.2]
    have hlog_diff : DifferentiableOn ℂ (fun s ↦ Complex.log (s - ρ)) (Rectangle z' w') :=
      fun s hs ↦ by
        have hre_pos : 0 < (s - ρ).re := by
          have hx := hs.1
          rw [uIcc_of_le hre'] at hx
          simp only [sub_re, ρ, z', add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero] at hx ⊢
          linarith [hx.1, hδ.1]
        exact (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))).comp
          s (differentiableAt_id.sub (differentiableAt_const ρ)) |>.differentiableWithinAt
    have hrect := im_integral_boundary_rect_of_differentiableOn hlog_diff
    dsimp only [F]
    have h1 : (∫ y : ℝ in y₀..y₁,
          (Complex.log (((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ)).re -
          (Complex.log ((a : ℂ) + (y : ℂ) * I - ρ)).re) =
        ∫ y : ℝ in y₀..y₁,
          Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖ -
          Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖ := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [Complex.log_re]
    have h2 : (∫ x : ℝ in (α + δ)..a,
          (Complex.log ((x : ℂ) + (y₁ : ℂ) * I - ρ)).im -
          (Complex.log ((x : ℂ) + (y₀ : ℂ) * I - ρ)).im) =
        ∫ x : ℝ in (α + δ)..a,
          ((x : ℂ) + (y₁ : ℂ) * I - ρ).arg - ((x : ℂ) + (y₀ : ℂ) * I - ρ).arg := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [Complex.log_im]
    rw [← h1, ← h2]
    simpa [z', w'] using hrect
  have hlim_left : Tendsto
      (fun δ : ℝ ↦ ∫ y : ℝ in y₀..y₁, Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖)
      (𝓝[>] 0) (𝓝 (∫ y : ℝ in y₀..y₁, Real.log ‖(α : ℂ) + (y : ℂ) * I - ρ‖)) := by
    let g : ℝ → ℝ → ℝ := fun δ y ↦ Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖
    let f₀ : ℝ → ℝ := fun y ↦ Real.log ‖(α : ℂ) + (y : ℂ) * I - ρ‖
    let R_max : ℝ := Real.log ((a - α) + max |y₁ - β| |y₀ - β| + 1)
    let bound : ℝ → ℝ := fun y ↦ |Real.log (|y - β|)| + |R_max|
    have hint_bound : IntervalIntegrable bound volume y₀ y₁ := by
      have hlog : IntervalIntegrable (fun y ↦ Real.log (y - β)) volume y₀ y₁ := by
        simpa [sub_add_cancel] using
          (intervalIntegral.intervalIntegrable_log' (a := y₀ - β) (b := y₁ - β)).comp_sub_right β
      have hlog_abs : IntervalIntegrable (fun y ↦ |Real.log (|y - β|)|) volume y₀ y₁ :=
        (hlog.congr fun y _ ↦ (Real.log_abs (y - β)).symm).abs
      exact hlog_abs.add intervalIntegrable_const
    have hmeas_g : ∀ᶠ δ in 𝓝[>] 0,
        AEStronglyMeasurable (g δ) (volume.restrict (Ι y₀ y₁)) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hαa)] with δ hδ
      have hcont : Continuous (g δ) := by
        refine Real.continuousOn_log.comp_continuous (by fun_prop) fun y ↦
          norm_ne_zero_iff.mpr fun h ↦ by
            have hre := congrArg Complex.re h
            simp [ρ] at hre
            linarith [hδ.1]
      exact hcont.aestronglyMeasurable
    have htend : ∀ᵐ y ∂volume, y ∈ Ι y₀ y₁ → Tendsto (fun δ : ℝ ↦ g δ y) (𝓝[>] 0) (𝓝 (f₀ y)) := by
      filter_upwards [Measure.ae_ne volume β] with y hy _
      have hne0 : ‖(α : ℂ) + (y : ℂ) * I - ρ‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hy (by
        have him := congrArg Complex.im h0
        simp [ρ] at him
        linarith)
      have hnorm_cont : ContinuousAt
          (fun δ : ℝ ↦ ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖) 0 := by
        have hc : Continuous (fun δ : ℝ ↦ ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖) := by fun_prop
        exact hc.continuousAt
      have hcont_at : ContinuousAt (fun δ : ℝ ↦ Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖) 0 :=
        (Real.continuousAt_log (by simpa using hne0)).comp hnorm_cont
      simpa [g, f₀] using hcont_at.continuousWithinAt.tendsto
    have hbd_ev : ∀ᶠ δ in 𝓝[>] 0, ∀ᵐ y ∂volume, y ∈ Ι y₀ y₁ → ‖g δ y‖ ≤ bound y := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hαa)] with δ hδ
      filter_upwards [Measure.ae_ne volume β] with y hy_ne hy_mem
      rw [uIoc_of_le hy] at hy_mem
      have hy_icc : y ∈ Icc y₀ y₁ := Ioc_subset_Icc_self hy_mem
      have hyβ_pos : 0 < |y - β| := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
      have hy_le : |y - β| ≤ max |y₁ - β| |y₀ - β| := by
        rw [abs_le]
        rcases le_total β y with hby | hyb
        · constructor
          · linarith [le_max_left |y₁ - β| |y₀ - β|, abs_nonneg (y₁ - β)]
          · have h1 : y - β ≤ y₁ - β := by linarith [hy_icc.2]
            exact h1.trans ((le_abs_self _).trans (le_max_left _ _))
        · constructor
          · have h1 : y₀ - β ≤ y - β := by linarith [hy_icc.1]
            have h2 : -(max |y₁ - β| |y₀ - β|) ≤ -|y₀ - β| :=
              neg_le_neg (le_max_right _ _)
            linarith [neg_abs_le (y₀ - β)]
          · linarith [le_max_right |y₁ - β| |y₀ - β|, abs_nonneg (y₀ - β)]
      have hnorm_eq : ((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ =
          (δ : ℂ) + ((y - β : ℝ) : ℂ) * I := by
        dsimp [ρ]; push_cast; ring
      have hlo : |y - β| ≤ ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖ := by
        rw [hnorm_eq, Complex.norm_add_mul_I]
        have hsq : |y - β| ^ 2 ≤ δ ^ 2 + (y - β) ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg δ]
        exact Real.le_sqrt_of_sq_le hsq
      have hhi : ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖ ≤
          (a - α) + max |y₁ - β| |y₀ - β| + 1 := by
        rw [hnorm_eq]
        calc ‖(δ : ℂ) + ((y - β : ℝ) : ℂ) * I‖
            ≤ ‖(δ : ℂ)‖ + ‖((y - β : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = δ + |y - β| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg hδ.1.le, Real.norm_eq_abs]
          _ ≤ (a - α) + max |y₁ - β| |y₀ - β| + 1 := by linarith [hδ.2]
      have hlog_lo : Real.log |y - β| ≤ g δ y := Real.log_le_log hyβ_pos hlo
      have hlog_hi : g δ y ≤ R_max :=
        Real.log_le_log (hyβ_pos.trans_le hlo) hhi
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have hneg_abs : -|Real.log (|y - β|)| ≤ Real.log (|y - β|) := neg_abs_le _
        linarith [abs_nonneg R_max]
      · have hpos_abs : R_max ≤ |R_max| := le_abs_self _
        linarith [abs_nonneg (Real.log (|y - β|))]
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      hmeas_g hbd_ev hint_bound htend
  have hlim_vert : Tendsto
      (fun δ : ℝ ↦ ∫ y : ℝ in y₀..y₁,
        Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖ - Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖)
      (𝓝[>] 0)
      (𝓝 (∫ y : ℝ in y₀..y₁, Real.log ‖(α : ℂ) + (y : ℂ) * I - ρ‖ -
        Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖)) := by
    have hrhs_int : IntervalIntegrable (fun y : ℝ ↦ Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖)
        volume y₀ y₁ := intervalIntegrable_log_norm_vert α β a y₀ y₁
    have hlhs_int0 : IntervalIntegrable (fun y : ℝ ↦ Real.log ‖(α : ℂ) + (y : ℂ) * I - ρ‖)
        volume y₀ y₁ := intervalIntegrable_log_norm_vert α β α y₀ y₁
    have hsub_ev : (fun δ : ℝ ↦ ∫ y : ℝ in y₀..y₁,
          Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖ -
            Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ (∫ y : ℝ in y₀..y₁, Real.log ‖((α + δ : ℝ) : ℂ) + (y : ℂ) * I - ρ‖) -
          ∫ y : ℝ in y₀..y₁, Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖ := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hαa)] with δ hδ
      exact intervalIntegral.integral_sub
        (intervalIntegrable_log_norm_vert α β (α + δ) y₀ y₁) hrhs_int
    rw [intervalIntegral.integral_sub hlhs_int0 hrhs_int]
    exact (hlim_left.sub tendsto_const_nhds).congr' hsub_ev.symm
  have hlim_horiz : Tendsto
      (fun δ : ℝ ↦ ∫ x : ℝ in (α + δ)..a,
        ((x : ℂ) + (y₁ : ℂ) * I - ρ).arg - ((x : ℂ) + (y₀ : ℂ) * I - ρ).arg)
      (𝓝[>] 0)
      (𝓝 (∫ x : ℝ in α..a,
        ((x : ℂ) + (y₁ : ℂ) * I - ρ).arg - ((x : ℂ) + (y₀ : ℂ) * I - ρ).arg)) := by
    let φ : ℝ → ℝ := fun x ↦
      ((x : ℂ) + (y₁ : ℂ) * I - ρ).arg - ((x : ℂ) + (y₀ : ℂ) * I - ρ).arg
    have hφ_int : IntegrableOn φ (uIcc α a) volume := by
      have hint_φ : IntervalIntegrable φ volume α a :=
        (intervalIntegrable_arg_horiz α β α a y₁).sub
          (intervalIntegrable_arg_horiz α β α a y₀)
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαa.le] at hint_φ
      rwa [uIcc_of_le hαa.le]
    have hcont_prim : ContinuousOn (fun t : ℝ ↦ ∫ x in t..a, φ x) (uIcc α a) :=
      intervalIntegral.continuousOn_primitive_interval_left hφ_int
    have hcont_at : ContinuousWithinAt (fun t : ℝ ↦ ∫ x in t..a, φ x) (Ici α) α := by
      have h1 : ContinuousWithinAt (fun t : ℝ ↦ ∫ x in t..a, φ x) (Icc α a) α := by
        have hc := hcont_prim α (by rw [uIcc_of_le hαa.le]; exact left_mem_Icc.mpr hαa.le)
        rwa [uIcc_of_le hαa.le] at hc
      exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hαa)
    have hcomp : Tendsto (fun δ : ℝ ↦ α + δ) (𝓝[>] 0) (𝓝[Ici α] α) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun δ : ℝ ↦ α + δ) (𝓝 0) (𝓝 α) := by
          have h1 : Tendsto (fun δ : ℝ ↦ α + δ) (𝓝 0) (𝓝 (α + 0)) :=
            Filter.Tendsto.add tendsto_const_nhds tendsto_id
          rwa [add_zero] at h1
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact show α ≤ α + δ by linarith [mem_Ioi.mp hδ]
    exact hcont_at.tendsto.comp hcomp
  have hF_tendsto : Tendsto F (𝓝[>] 0)
      (𝓝 ((∫ y : ℝ in y₀..y₁, Real.log ‖(α : ℂ) + (y : ℂ) * I - ρ‖ -
          Real.log ‖(a : ℂ) + (y : ℂ) * I - ρ‖) +
        (∫ x : ℝ in α..a,
          ((x : ℂ) + (y₁ : ℂ) * I - ρ).arg - ((x : ℂ) + (y₀ : ℂ) * I - ρ).arg))) :=
    hlim_vert.add hlim_horiz
  have hF_zero_nhds : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hαa)] with δ hδ
      exact (hF0 δ hδ).symm)
  exact tendsto_nhds_unique hF_tendsto hF_zero_nhds

private lemma arg_add_reflect_top_bot_eq {α β x z_im w_im : ℝ}
    (hzβ : z_im < β) (hβw : β < w_im) :
    (((x : ℂ) + (w_im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
      ((x : ℂ) + (z_im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) +
    ((((2 * α - x : ℝ) : ℂ) + ((2 * β - z_im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
      (((2 * α - x : ℝ) : ℂ) + ((2 * β - w_im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) =
      2 * π := by
  let ρ : ℂ := (α : ℂ) + (β : ℂ) * I
  have hneg_top : (x : ℂ) + (w_im : ℂ) * I - ρ =
      -((((2 * α - x : ℝ) : ℂ) + ((2 * β - w_im : ℝ) : ℂ) * I - ρ)) := by
    dsimp [ρ]; apply Complex.ext <;> simp <;> ring
  have hneg_bot : (x : ℂ) + (z_im : ℂ) * I - ρ =
      -((((2 * α - x : ℝ) : ℂ) + ((2 * β - z_im : ℝ) : ℂ) * I - ρ)) := by
    dsimp [ρ]; apply Complex.ext <;> simp <;> ring
  have him_top_neg : (((2 * α - x : ℝ) : ℂ) + ((2 * β - w_im : ℝ) : ℂ) * I - ρ).im < 0 := by
    dsimp [ρ]; simp; linarith
  have him_bot_pos : 0 < (((2 * α - x : ℝ) : ℂ) + ((2 * β - z_im : ℝ) : ℂ) * I - ρ).im := by
    dsimp [ρ]; simp; linarith
  change ((x : ℂ) + (w_im : ℂ) * I - ρ).arg - ((x : ℂ) + (z_im : ℂ) * I - ρ).arg +
      ((((2 * α - x : ℝ) : ℂ) + ((2 * β - z_im : ℝ) : ℂ) * I - ρ).arg -
        (((2 * α - x : ℝ) : ℂ) + ((2 * β - w_im : ℝ) : ℂ) * I - ρ).arg) =
    2 * π
  rw [hneg_top, Complex.arg_neg_eq_arg_add_pi_of_im_neg him_top_neg,
    hneg_bot, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_bot_pos]
  ring

private lemma littlewood_linear_interior {z w ρ : ℂ}
    (hre_lo : z.re ≤ ρ.re) (hre_hi : ρ.re < w.re) (him_lo : z.im < ρ.im) (him_hi : ρ.im < w.im)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ (x : ℂ) + (z.im : ℂ) * I - ρ) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ (x : ℂ) + (w.im : ℂ) * I - ρ) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ (w.re : ℂ) + (y : ℂ) * I - ρ) z.im w.im θ_right)
    (h_bot_right : θ_bot w.re = θ_right z.im)
    (h_top_right : θ_top w.re = θ_right w.im) :
    2 * π * (ρ.re - z.re) =
      (∫ y : ℝ in z.im..w.im,
        Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ‖ - Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ‖) +
      (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) := by
  have hre : z.re ≤ w.re := hre_lo.trans hre_hi.le
  have him : z.im ≤ w.im := (him_lo.trans him_hi).le
  let α : ℝ := ρ.re
  let β : ℝ := ρ.im
  have hρ_eq : ρ = (α : ℂ) + (β : ℂ) * I := (Complex.re_add_im ρ).symm
  rw [hρ_eq] at h_bot h_top h_right ⊢
  rw [show ((α : ℂ) + (β : ℂ) * I).re = α by simp]
  have hslit_bot : ∀ x ∈ Icc z.re w.re,
      (x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I) ∈ slitPlane :=
    fun x _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have hslit_top : ∀ x ∈ Icc z.re w.re,
      (x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I) ∈ slitPlane :=
    fun x _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have hslit_right : ∀ y ∈ Icc z.im w.im,
      (w.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I) ∈ slitPlane :=
    fun y _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hlift_bot_arg := isArgLift_arg_of_mapsTo_slitPlane (by fun_prop) hslit_bot
  have hlift_top_arg := isArgLift_arg_of_mapsTo_slitPlane (by fun_prop) hslit_top
  have hlift_right_arg := isArgLift_arg_of_mapsTo_slitPlane (by fun_prop) hslit_right
  obtain ⟨mb, hmb⟩ := exists_int_forall_eq_add_of_isArgLift hre
    (fun x hx ↦ Complex.slitPlane_ne_zero (hslit_bot x hx)) h_bot hlift_bot_arg
  obtain ⟨mt, hmt⟩ := exists_int_forall_eq_add_of_isArgLift hre
    (fun x hx ↦ Complex.slitPlane_ne_zero (hslit_top x hx)) h_top hlift_top_arg
  have hC_eq : (θ_top w.re - ((w.re : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) -
      (θ_bot w.re - ((w.re : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) = 0 := by
    have hsub_r := h_right.sub_eq him
      (fun y hy ↦ Complex.slitPlane_ne_zero (hslit_right y hy)) hlift_right_arg
    linarith [h_bot_right, h_top_right]
  have hθ_congr : (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) =
      ∫ x : ℝ in z.re..w.re,
        ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
          ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hre] at hx
    have ht := hmt x hx
    have ht_w := hmt w.re (right_mem_Icc.mpr hre)
    have hb := hmb x hx
    have hb_w := hmb w.re (right_mem_Icc.mpr hre)
    linarith
  rw [hθ_congr]
  have hR_rect := integral_log_norm_re_pos_rect (α := α) (β := β) (a := w.re) (y₀ := z.im)
    (y₁ := w.im) hre_hi (him_lo.trans him_hi).le
  rcases eq_or_lt_of_le hre_lo with hzeq | hz_lt
  · have hzeq' : z.re = α := hzeq
    rw [← hzeq'] at hR_rect ⊢
    linarith
  · have hL_rect := integral_log_norm_re_pos_rect (α := α) (β := β) (a := 2 * α - z.re)
      (y₀ := 2 * β - w.im) (y₁ := 2 * β - z.im) (by linarith) (by linarith)
    have hv_refl :
        (∫ y : ℝ in (2 * β - w.im)..(2 * β - z.im),
            Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
              Real.log ‖((2 * α - z.re : ℝ) : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) =
          ∫ y : ℝ in z.im..w.im,
            Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
              Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ := by
      have hcomp := intervalIntegral.integral_comp_sub_left (a := z.im) (b := w.im)
        (fun y : ℝ ↦ Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
          Real.log ‖((2 * α - z.re : ℝ) : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) (2 * β)
      have hswap :
          (∫ y in (2 * β - w.im)..(2 * β - z.im),
              Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
                Real.log ‖((2 * α - z.re : ℝ) : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) =
            ∫ y in z.im..w.im,
              Real.log ‖(α : ℂ) + ((2 * β - y : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
                Real.log ‖((2 * α - z.re : ℝ) : ℂ) + ((2 * β - y : ℝ) : ℂ) * I -
                  ((α : ℂ) + (β : ℂ) * I)‖ := hcomp.symm
      rw [hswap]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have h1 : ‖(α : ℂ) + ((2 * β - y : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ =
          ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ := by
        have heq : (α : ℂ) + ((2 * β - y : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I) =
            -(((α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I))) := by
          refine Complex.ext (by simp) (by simp; ring)
        rw [heq, norm_neg]
      have h2 : ‖((2 * α - z.re : ℝ) : ℂ) + ((2 * β - y : ℝ) : ℂ) * I -
            ((α : ℂ) + (β : ℂ) * I)‖ =
          ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ := by
        have heq : ((2 * α - z.re : ℝ) : ℂ) + ((2 * β - y : ℝ) : ℂ) * I -
              ((α : ℂ) + (β : ℂ) * I) =
            -(((z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I))) := by
          refine Complex.ext (by simp; ring) (by simp; ring)
        rw [heq, norm_neg]
      rw [h1, h2]
    have hh_refl :
        (∫ x : ℝ in α..(2 * α - z.re),
            ((x : ℂ) + ((2 * β - z.im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
              ((x : ℂ) + ((2 * β - w.im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) =
          ∫ x : ℝ in z.re..α,
            (((2 * α - x : ℝ) : ℂ) + ((2 * β - z.im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
              (((2 * α - x : ℝ) : ℂ) + ((2 * β - w.im : ℝ) : ℂ) * I -
                ((α : ℂ) + (β : ℂ) * I)).arg := by
      have hcomp := intervalIntegral.integral_comp_sub_left (a := z.re) (b := α)
        (fun x : ℝ ↦ ((x : ℂ) + ((2 * β - z.im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
          ((x : ℂ) + ((2 * β - w.im : ℝ) : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) (2 * α)
      have h2 : 2 * α - α = α := by ring
      rw [h2] at hcomp
      exact hcomp.symm
    have hL_sum :
        (∫ y : ℝ in z.im..w.im,
            Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
              Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) +
          (∫ x : ℝ in z.re..α,
            ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
              ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) = 2 * π * (α - z.re) := by
      rw [hv_refl, hh_refl] at hL_rect
      have hv_flip :
          (∫ y : ℝ in z.im..w.im,
              Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
                Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) =
            -(∫ y : ℝ in z.im..w.im,
              Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
                Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        ring
      have hdiff_int :
          (∫ x : ℝ in z.re..α,
              ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
                ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) +
            (∫ x : ℝ in z.re..α,
              (((2 * α - x : ℝ) : ℂ) + ((2 * β - z.im : ℝ) : ℂ) * I -
                ((α : ℂ) + (β : ℂ) * I)).arg -
                (((2 * α - x : ℝ) : ℂ) + ((2 * β - w.im : ℝ) : ℂ) * I -
                  ((α : ℂ) + (β : ℂ) * I)).arg) =
            2 * π * (α - z.re) := by
        have hint1 : IntervalIntegrable (fun x : ℝ ↦
              ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
                ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg)
            volume z.re α :=
          (intervalIntegrable_arg_horiz α β z.re α w.im).sub
            (intervalIntegrable_arg_horiz α β z.re α z.im)
        have hint2 : IntervalIntegrable (fun x : ℝ ↦
              (((2 * α - x : ℝ) : ℂ) + ((2 * β - z.im : ℝ) : ℂ) * I -
                ((α : ℂ) + (β : ℂ) * I)).arg -
                (((2 * α - x : ℝ) : ℂ) + ((2 * β - w.im : ℝ) : ℂ) * I -
                  ((α : ℂ) + (β : ℂ) * I)).arg)
            volume z.re α := by
          have ha1 :=
            (intervalIntegrable_arg_horiz α β (2 * α - z.re) α (2 * β - z.im)).comp_sub_left
              (2 * α)
          have ha2 :=
            (intervalIntegrable_arg_horiz α β (2 * α - z.re) α (2 * β - w.im)).comp_sub_left
              (2 * α)
          have h2a : 2 * α - α = α := by ring
          simp only [sub_sub_cancel, h2a] at ha1 ha2
          exact ha1.sub ha2
        rw [← intervalIntegral.integral_add hint1 hint2]
        calc (∫ x : ℝ in z.re..α,
              (((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
                ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) +
              ((((2 * α - x : ℝ) : ℂ) + ((2 * β - z.im : ℝ) : ℂ) * I -
                ((α : ℂ) + (β : ℂ) * I)).arg -
                (((2 * α - x : ℝ) : ℂ) + ((2 * β - w.im : ℝ) : ℂ) * I -
                  ((α : ℂ) + (β : ℂ) * I)).arg))
            = ∫ _x : ℝ in z.re..α, 2 * π :=
              intervalIntegral.integral_congr fun x _ ↦
                arg_add_reflect_top_bot_eq him_lo him_hi
          _ = 2 * π * (α - z.re) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              ring
      rw [hv_flip] at hL_rect
      linarith
    have hv_split :
        (∫ y : ℝ in z.im..w.im,
            Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
              Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) =
          (∫ y : ℝ in z.im..w.im,
            Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
              Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) +
          (∫ y : ℝ in z.im..w.im,
            Real.log ‖(α : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖ -
              Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)‖) := by
      have hi1 := (intervalIntegrable_log_norm_vert α β z.re z.im w.im).sub
        (intervalIntegrable_log_norm_vert α β α z.im w.im)
      have hi2 := (intervalIntegrable_log_norm_vert α β α z.im w.im).sub
        (intervalIntegrable_log_norm_vert α β w.re z.im w.im)
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    have hh_split :
        (∫ x : ℝ in z.re..w.re,
            ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
              ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) =
          (∫ x : ℝ in z.re..α,
            ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
              ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) +
          (∫ x : ℝ in α..w.re,
            ((x : ℂ) + (w.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg -
              ((x : ℂ) + (z.im : ℂ) * I - ((α : ℂ) + (β : ℂ) * I)).arg) := by
      have hi1 := (intervalIntegrable_arg_horiz α β z.re α w.im).sub
        (intervalIntegrable_arg_horiz α β z.re α z.im)
      have hi2 := (intervalIntegrable_arg_horiz α β α w.re w.im).sub
        (intervalIntegrable_arg_horiz α β α w.re z.im)
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    linarith

private lemma littlewood_linear_factor {z w ρ : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hρ_bot : ∀ x ∈ Icc z.re w.re, (x : ℂ) + (z.im : ℂ) * I - ρ ≠ 0)
    (hρ_top : ∀ x ∈ Icc z.re w.re, (x : ℂ) + (w.im : ℂ) * I - ρ ≠ 0)
    (hρ_right : ∀ y ∈ Icc z.im w.im, (w.re : ℂ) + (y : ℂ) * I - ρ ≠ 0)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ (x : ℂ) + (z.im : ℂ) * I - ρ) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ (x : ℂ) + (w.im : ℂ) * I - ρ) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ (w.re : ℂ) + (y : ℂ) * I - ρ) z.im w.im θ_right)
    (h_bot_right : θ_bot w.re = θ_right z.im)
    (h_top_right : θ_top w.re = θ_right w.im) :
    (Rectangle z w).indicator (fun ρ ↦ 2 * π * (ρ.re - z.re)) ρ =
      (∫ y : ℝ in z.im..w.im,
        Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ‖ - Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ‖) +
      (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) := by
  by_cases hmem : ρ ∈ Rectangle z w
  · rw [indicator_of_mem hmem]
    have hre_bounds : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by
      have hx := hmem.1; rwa [uIcc_of_le hre] at hx
    have him_bounds : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by
      have hy := hmem.2; rwa [uIcc_of_le him] at hy
    have hre_lt : ρ.re < w.re := lt_of_le_of_ne hre_bounds.2 fun h ↦
      hρ_right ρ.im him_bounds (Complex.ext (by simp [h]) (by simp))
    have him_lo : z.im < ρ.im := lt_of_le_of_ne him_bounds.1 fun h ↦
      hρ_bot ρ.re hre_bounds (Complex.ext (by simp) (by simp [h]))
    have him_hi : ρ.im < w.im := lt_of_le_of_ne him_bounds.2 fun h ↦
      hρ_top ρ.re hre_bounds (Complex.ext (by simp) (by simp [h]))
    exact littlewood_linear_interior hre_bounds.1 hre_lt him_lo him_hi
      h_bot h_top h_right h_bot_right h_top_right
  · rw [indicator_of_notMem hmem]
    exact (littlewood_linear_exterior hre him hmem h_bot h_top h_right h_bot_right h_top_right).symm

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_fn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hsum_fn]
    exact h1.add (ih h2)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 (intervalIntegrable_finset_sum s h2), ih h2]

private lemma analyticOrderAt_id_sub (s : ℂ) :
    analyticOrderAt (id - fun _ : ℂ ↦ s) s = 1 := by
  rw [← Nat.cast_one, (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_natCast]
  exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
    Eventually.of_forall fun w ↦ show w - s = (w - s) ^ 1 • (1 : ℂ) by simp⟩

/-- **Littlewood's rectangle lemma.**
Let `z w : ℂ` with `z.re ≤ w.re` and `z.im ≤ w.im`. Suppose `f : ℂ → ℂ` is analytic on an open
set `U` containing `Rectangle z w`, nonvanishing on the bottom (`y = z.im`), top (`y = w.im`), and
right (`x = w.re`) edges of `Rectangle z w`, and nonzero somewhere on `Rectangle z w`.
Given continuous argument lifts `θ_bot`, `θ_top`, and `θ_right` of `f` on the bottom, top, and
right edges that agree at the two right corners (`θ_bot w.re = θ_right z.im` and
`θ_top w.re = θ_right w.im`),
```
2 * π * ∑ᶠ ρ ∈ Rectangle z w, (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re) =
  (∫ y in z.im..w.im,
    Real.log ‖f (z.re + y * I)‖ - Real.log ‖f (w.re + y * I)‖) +
  (∫ x in z.re..w.re, θ_top x - θ_bot x).
```
-/
theorem littlewood_rectangle {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hU : IsOpen U) (hRU : Rectangle z w ⊆ U)
    (hf : AnalyticOnNhd ℂ f U)
    (hbot_nz : ∀ x ∈ Icc z.re w.re, f ((x : ℂ) + (z.im : ℂ) * I) ≠ 0)
    (htop_nz : ∀ x ∈ Icc z.re w.re, f ((x : ℂ) + (w.im : ℂ) * I) ≠ 0)
    (hright_nz : ∀ y ∈ Icc z.im w.im, f ((w.re : ℂ) + (y : ℂ) * I) ≠ 0)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ f ((x : ℂ) + (z.im : ℂ) * I)) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ f ((x : ℂ) + (w.im : ℂ) * I)) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ f ((w.re : ℂ) + (y : ℂ) * I)) z.im w.im θ_right)
    (h_bot_right : θ_bot w.re = θ_right z.im)
    (h_top_right : θ_top w.re = θ_right w.im) :
    2 * π * (∑ᶠ ρ ∈ Rectangle z w, (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)) =
      (∫ y : ℝ in z.im..w.im,
        Real.log ‖f ((z.re : ℂ) + (y : ℂ) * I)‖ - Real.log ‖f ((w.re : ℂ) + (y : ℂ) * I)‖) +
      (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) := by
  classical
  have hs₀ne : f w ≠ 0 := by
    have heq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
    rw [← heq]
    exact hright_nz w.im (right_mem_Icc.mpr him)
  have hcon_R : IsConnected (Rectangle z w) :=
    ⟨⟨w, ⟨right_mem_uIcc, right_mem_uIcc⟩⟩, (Complex.convex_rectangle z w).isPreconnected⟩
  let V := connectedComponentIn U w
  have hV_open : IsOpen V := hU.connectedComponentIn
  have hRV : Rectangle z w ⊆ V :=
    hcon_R.isPreconnected.subset_connectedComponentIn ⟨right_mem_uIcc, right_mem_uIcc⟩ hRU
  have hcomp_R : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨r, hr, hth⟩ := hcomp_R.exists_thickening_subset_open hV_open hRV
  let K : Set ℂ := Icc (z.re - r / 4) (w.re + r / 4) ×ℂ Icc (z.im - r / 4) (w.im + r / 4)
  let V' : Set ℂ := Ioo (z.re - r / 4) (w.re + r / 4) ×ℂ Ioo (z.im - r / 4) (w.im + r / 4)
  have hKV : K ⊆ V := fun s hs ↦ hth (by
    rw [Metric.mem_thickening_iff]
    let x' := max z.re (min w.re s.re)
    let y' := max z.im (min w.im s.im)
    have hx' : x' ∈ Icc z.re w.re := ⟨le_max_left _ _, max_le hre (min_le_left _ _)⟩
    have hy' : y' ∈ Icc z.im w.im := ⟨le_max_left _ _, max_le him (min_le_left _ _)⟩
    refine ⟨(x' : ℂ) + (y' : ℂ) * I,
      ⟨by rw [uIcc_of_le hre]; simpa using hx', by rw [uIcc_of_le him]; simpa using hy'⟩, ?_⟩
    have hdx : |s.re - x'| ≤ r / 4 := by
      rcases le_total s.re z.re with h1 | h1
      · have hx'eq : x' = z.re := max_eq_left (min_le_of_right_le h1)
        rw [hx'eq, abs_of_nonpos (by linarith)]; linarith [hs.1.1]
      · rcases le_total s.re w.re with h2 | h2
        · have hx'eq : x' = s.re := by dsimp [x']; rw [min_eq_right h2, max_eq_right h1]
          rw [hx'eq, sub_self, abs_zero]; linarith
        · have hx'eq : x' = w.re := by
            dsimp [x']; rw [min_eq_left h2, max_eq_right hre]
          rw [hx'eq, abs_of_nonneg (by linarith)]; linarith [hs.1.2]
    have hdy : |s.im - y'| ≤ r / 4 := by
      rcases le_total s.im z.im with h1 | h1
      · have hy'eq : y' = z.im := max_eq_left (min_le_of_right_le h1)
        rw [hy'eq, abs_of_nonpos (by linarith)]; linarith [hs.2.1]
      · rcases le_total s.im w.im with h2 | h2
        · have hy'eq : y' = s.im := by dsimp [y']; rw [min_eq_right h2, max_eq_right h1]
          rw [hy'eq, sub_self, abs_zero]; linarith
        · have hy'eq : y' = w.im := by
            dsimp [y']; rw [min_eq_left h2, max_eq_right him]
          rw [hy'eq, abs_of_nonneg (by linarith)]; linarith [hs.2.2]
    rw [Complex.dist_eq]
    calc ‖s - ((x' : ℂ) + (y' : ℂ) * I)‖
        = ‖((s.re - x' : ℝ) : ℂ) + ((s.im - y' : ℝ) : ℂ) * I‖ := by
          congr 1; apply Complex.ext <;> simp
      _ ≤ ‖((s.re - x' : ℝ) : ℂ)‖ + ‖((s.im - y' : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |s.re - x'| + |s.im - y'| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r / 4 + r / 4 := add_le_add hdx hdy
      _ < r := by linarith)
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hV'K : V' ⊆ K := fun _ hs ↦ ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hs.2⟩
  have hRV' : Rectangle z w ⊆ V' := by
    rintro s ⟨hsre, hsim⟩
    rw [uIcc_of_le hre] at hsre
    rw [uIcc_of_le him] at hsim
    exact ⟨⟨by linarith [hsre.1], by linarith [hsre.2]⟩,
      ⟨by linarith [hsim.1], by linarith [hsim.2]⟩⟩
  have hfin_K : {s ∈ K | f s = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
      (hf.mono (connectedComponentIn_subset U w))
      isPreconnected_connectedComponentIn (hRV ⟨right_mem_uIcc, right_mem_uIcc⟩) hs₀ne hK_comp hKV
  let S : Finset ℂ := hfin_K.toFinset.filter (· ∈ V')
  let Q : ℂ → ℂ := fun s ↦ ∏ ρ ∈ S, (s - ρ) ^ analyticOrderNatAt f ρ
  have hQ_an : AnalyticOnNhd ℂ Q univ :=
    Finset.analyticOnNhd_fun_prod S fun ρ _ ↦ (analyticOnNhd_id.sub analyticOnNhd_const).pow _
  have hV'_open : IsOpen V' := isOpen_Ioo.reProdIm isOpen_Ioo
  have hV'_conv : Convex ℝ V' := by
    have hprod : V' = Complex.equivRealProdCLM.symm ''
        (Ioo (z.re - r / 4) (w.re + r / 4) ×ˢ Ioo (z.im - r / 4) (w.im + r / 4)) := by
      ext s; simp only [V', mem_image, mem_prod, mem_reProdIm, Prod.exists]
      exact ⟨fun hs ↦ ⟨s.re, s.im, hs, Complex.ext rfl rfl⟩, fun ⟨_, _, h, heq⟩ ↦ heq ▸ h⟩
    rw [hprod]; exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_image _
  have hw_V' : w ∈ V' := hRV' ⟨right_mem_uIcc, right_mem_uIcc⟩
  have hV'_sc : IsSimplyConnected V' := hV'_conv.isSimplyConnected ⟨w, hw_V'⟩
  have hf_V' : AnalyticOnNhd ℂ f V' :=
    hf.mono (fun s hs ↦ connectedComponentIn_subset U w (hKV (hV'K hs)))
  have hf0_V' : ∃ s ∈ V', f s ≠ 0 := ⟨w, hw_V', hs₀ne⟩
  have hQ0_V' : ∃ s ∈ V', Q s ≠ 0 := by
    by_contra h0
    push Not at h0
    let Rmax : ℝ := 1 + ∑ ρ ∈ S, ‖ρ‖
    have hQ_large : Q (Rmax : ℂ) ≠ 0 := by
      dsimp only [Q]
      rw [Finset.prod_ne_zero_iff]
      intro ρ hρ
      refine pow_ne_zero _ (sub_ne_zero.mpr (fun heq : (Rmax : ℂ) = ρ ↦ ?_))
      have hn : ‖(Rmax : ℂ)‖ = ‖ρ‖ := congrArg norm heq
      have hle : ‖ρ‖ ≤ ∑ σ ∈ S, ‖σ‖ :=
        Finset.single_le_sum (f := fun σ : ℂ ↦ ‖σ‖) (fun _ _ ↦ norm_nonneg _) hρ
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
      linarith
    have hev0 : Q =ᶠ[𝓝 w] 0 := Eventually.mono (hV'_open.mem_nhds hw_V') h0
    exact hQ_large (hQ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ _) hev0 (mem_univ (Rmax : ℂ)))
  have hprod_ord : ∀ (T : Finset ℂ) (s : ℂ),
      analyticOrderNatAt (fun w ↦ ∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt f ρ) s =
        ∑ ρ ∈ T, analyticOrderNatAt (fun w ↦ (w - ρ) ^ analyticOrderNatAt f ρ) s := by
    intro T s
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [analyticOrderNatAt,
        (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (1 : ℂ)) s).analyticOrderAt_eq_zero.mpr
          one_ne_zero,
        ENat.toNat_zero]
    | @insert ρ₀ S' hρ₀ ih =>
      have hprod_eq : (fun w ↦ ∏ ρ ∈ insert ρ₀ S', (w - ρ) ^ analyticOrderNatAt f ρ) =
          (fun w ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) *
            (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) := by
        ext w; exact Finset.prod_insert hρ₀
      rw [hprod_eq, Finset.sum_insert hρ₀, ← ih]
      have h1 : AnalyticAt ℂ (fun w ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) s :=
        (analyticAt_id.sub analyticAt_const).pow _
      have h2 : AnalyticAt ℂ (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) s :=
        Finset.analyticOnNhd_fun_prod S' (fun ρ _ ↦
          (analyticOnNhd_id.sub analyticOnNhd_const).pow _) s (mem_univ _)
      have hm1 : analyticOrderAt (fun w ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) s ≠ ⊤ := by
        have hlin : AnalyticAt ℂ (id - fun _ : ℂ ↦ ρ₀) s := analyticAt_id.sub analyticAt_const
        have hfun : (fun w : ℂ ↦ (w - ρ₀) ^ analyticOrderNatAt f ρ₀) =
            (id - fun _ : ℂ ↦ ρ₀) ^ analyticOrderNatAt f ρ₀ := rfl
        rw [hfun, analyticOrderAt_pow hlin, nsmul_eq_mul]
        refine WithTop.mul_ne_top (ENat.natCast_ne_top _) ?_
        rcases eq_or_ne s ρ₀ with rfl | hsne
        · rw [analyticOrderAt_id_sub s]; exact ENat.natCast_ne_top 1
        · rw [hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hsne)]
          intro h; cases h
      have hm2 : analyticOrderAt (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) s ≠ ⊤ := by
        let R' : ℝ := 1 + ∑ ρ ∈ S', ‖ρ‖
        refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
          (Finset.analyticOnNhd_fun_prod S' fun ρ _ ↦
            (analyticOnNhd_id.sub analyticOnNhd_const).pow _)
          isPreconnected_univ (mem_univ (R' : ℂ)) (mem_univ s) ?_)
        have hR'_an : AnalyticAt ℂ (fun w ↦ ∏ ρ ∈ S', (w - ρ) ^ analyticOrderNatAt f ρ) (R' : ℂ) :=
          Finset.analyticOnNhd_fun_prod S' (fun ρ _ ↦
            (analyticOnNhd_id.sub analyticOnNhd_const).pow _) (R' : ℂ) (mem_univ _)
        rw [hR'_an.analyticOrderAt_eq_zero.mpr]
        · simp
        · rw [Finset.prod_ne_zero_iff]
          intro ρ hρ
          refine pow_ne_zero _ (sub_ne_zero.mpr (fun heq : (R' : ℂ) = ρ ↦ ?_))
          have hn : ‖(R' : ℂ)‖ = ‖ρ‖ := congrArg norm heq
          have hle : ‖ρ‖ ≤ ∑ σ ∈ S', ‖σ‖ :=
            Finset.single_le_sum (f := fun σ : ℂ ↦ ‖σ‖) (fun _ _ ↦ norm_nonneg _) hρ
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
          linarith
      exact analyticOrderNatAt_mul h1 h2 hm1 hm2
  have hdiv_eq : MeromorphicOn.divisor f V' = MeromorphicOn.divisor Q V' := by
    ext s
    by_cases hs : s ∈ V'
    · rw [hf_V'.meromorphicOn.divisor_eq_analyticOrderNatAt (hf_V' s hs) hs,
        (hQ_an.mono (subset_univ V')).meromorphicOn.divisor_eq_analyticOrderNatAt
          (hQ_an s (mem_univ _)) hs]
      congr 1
      have hterm : ∀ ρ ∈ S, analyticOrderNatAt (fun w ↦ (w - ρ) ^ analyticOrderNatAt f ρ) s =
          if s = ρ then analyticOrderNatAt f ρ else 0 := by
        intro ρ _
        have hlin : AnalyticAt ℂ (id - fun _ : ℂ ↦ ρ) s := analyticAt_id.sub analyticAt_const
        have hfun : (fun w : ℂ ↦ (w - ρ) ^ analyticOrderNatAt f ρ) =
            (id - fun _ : ℂ ↦ ρ) ^ analyticOrderNatAt f ρ := rfl
        rw [hfun, analyticOrderNatAt_pow hlin, smul_eq_mul]
        split_ifs with heq
        · subst heq
          simp [analyticOrderNatAt, analyticOrderAt_id_sub s]
        · have hord0 : analyticOrderAt (id - fun _ : ℂ ↦ ρ) s = 0 :=
            hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr heq)
          simp [analyticOrderNatAt, hord0]
      rw [hprod_ord S s, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      split_ifs with hsS
      · rfl
      · by_contra hne0
        have hf0 : f s = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hne0
        exact hsS (Finset.mem_filter.mpr ⟨hfin_K.mem_toFinset.mpr ⟨hV'K hs, hf0⟩, hs⟩)
    · simp [(MeromorphicOn.divisor f V').apply_eq_zero_of_notMem hs,
        (MeromorphicOn.divisor Q V').apply_eq_zero_of_notMem hs]
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hV'_sc hV'_open hf_V' (hQ_an.mono (subset_univ V')) hf0_V' hQ0_V' hdiv_eq
  have hsupp_eq : Rectangle z w ∩
      Function.support (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)) =
      ((S.filter (· ∈ Rectangle z w) : Finset ℂ) : Set ℂ) ∩
        Function.support (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)) := by
    ext ρ
    constructor
    · rintro ⟨hmem, hρ⟩
      rw [Function.mem_support, ne_eq] at hρ
      have hord_ne : analyticOrderNatAt f ρ ≠ 0 := fun h0 ↦ hρ (by simp [h0])
      have hf0 : f ρ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hfin_K.mem_toFinset.mpr ⟨hV'K (hRV' hmem), hf0⟩, hRV' hmem⟩, hmem⟩), hρ⟩
    · rintro ⟨hρS, hρ⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hρS
      exact ⟨hρS.2, hρ⟩
  rw [finsum_mem_eq_sum_of_inter_support_eq _ hsupp_eq, Finset.sum_filter]
  have hρ_bot_nz : ∀ ρ ∈ S, ∀ x ∈ Icc z.re w.re, (x : ℂ) + (z.im : ℂ) * I - ρ ≠ 0 := by
    intro ρ hρ x hx heq
    have hρ0 : f ρ = 0 := (hfin_K.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have heq' : (x : ℂ) + (z.im : ℂ) * I = ρ := sub_eq_zero.mp heq
    exact hbot_nz x hx (heq' ▸ hρ0)
  have hρ_top_nz : ∀ ρ ∈ S, ∀ x ∈ Icc z.re w.re, (x : ℂ) + (w.im : ℂ) * I - ρ ≠ 0 := by
    intro ρ hρ x hx heq
    have hρ0 : f ρ = 0 := (hfin_K.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have heq' : (x : ℂ) + (w.im : ℂ) * I = ρ := sub_eq_zero.mp heq
    exact htop_nz x hx (heq' ▸ hρ0)
  have hρ_right_nz : ∀ ρ ∈ S, ∀ y ∈ Icc z.im w.im, (w.re : ℂ) + (y : ℂ) * I - ρ ≠ 0 := by
    intro ρ hρ y hy heq
    have hρ0 : f ρ = 0 := (hfin_K.mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2
    have heq' : (w.re : ℂ) + (y : ℂ) * I = ρ := sub_eq_zero.mp heq
    exact hright_nz y hy (heq' ▸ hρ0)
  have hex_lifts : ∀ ρ : ℂ, ρ ∈ S → ∃ θb θt θr : ℝ → ℝ,
      IsArgLift (fun x ↦ (x : ℂ) + (z.im : ℂ) * I - ρ) z.re w.re θb ∧
      IsArgLift (fun x ↦ (x : ℂ) + (w.im : ℂ) * I - ρ) z.re w.re θt ∧
      IsArgLift (fun y ↦ (w.re : ℂ) + (y : ℂ) * I - ρ) z.im w.im θr ∧
      θb w.re = θr z.im ∧ θt w.re = θr w.im := by
    intro ρ hρ
    obtain ⟨θr, hθr⟩ := exists_isArgLift him (by fun_prop) (hρ_right_nz ρ hρ)
    obtain ⟨θb0, hθb0⟩ := exists_isArgLift hre (by fun_prop) (hρ_bot_nz ρ hρ)
    obtain ⟨θt0, hθt0⟩ := exists_isArgLift hre (by fun_prop) (hρ_top_nz ρ hρ)
    have hexp_b : Complex.exp ((θr z.im - θb0 w.re : ℝ) * I) = 1 := by
      have hz1 : (w.re : ℂ) + (z.im : ℂ) * I - ρ ≠ 0 :=
        hρ_bot_nz ρ hρ w.re (right_mem_Icc.mpr hre)
      have heq1 := hθb0.2 w.re (right_mem_Icc.mpr hre)
      have heq2 := hθr.2 z.im (left_mem_Icc.mpr him)
      have heq_norm : (‖(w.re : ℂ) + (z.im : ℂ) * I - ρ‖ : ℂ) *
          Complex.exp ((θr z.im : ℂ) * I) =
          (‖(w.re : ℂ) + (z.im : ℂ) * I - ρ‖ : ℂ) * Complex.exp ((θb0 w.re : ℂ) * I) :=
        heq2.symm.trans heq1
      have hnorm_ne : (‖(w.re : ℂ) + (z.im : ℂ) * I - ρ‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
      have hce := mul_left_cancel₀ hnorm_ne heq_norm
      push_cast
      rw [sub_mul, Complex.exp_sub, hce, div_self (Complex.exp_ne_zero _)]
    have hexp_t : Complex.exp ((θr w.im - θt0 w.re : ℝ) * I) = 1 := by
      have hz1 : (w.re : ℂ) + (w.im : ℂ) * I - ρ ≠ 0 :=
        hρ_top_nz ρ hρ w.re (right_mem_Icc.mpr hre)
      have heq1 := hθt0.2 w.re (right_mem_Icc.mpr hre)
      have heq2 := hθr.2 w.im (right_mem_Icc.mpr him)
      have heq_norm : (‖(w.re : ℂ) + (w.im : ℂ) * I - ρ‖ : ℂ) *
          Complex.exp ((θr w.im : ℂ) * I) =
          (‖(w.re : ℂ) + (w.im : ℂ) * I - ρ‖ : ℂ) * Complex.exp ((θt0 w.re : ℂ) * I) :=
        heq2.symm.trans heq1
      have hnorm_ne : (‖(w.re : ℂ) + (w.im : ℂ) * I - ρ‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
      have hce := mul_left_cancel₀ hnorm_ne heq_norm
      push_cast
      rw [sub_mul, Complex.exp_sub, hce, div_self (Complex.exp_ne_zero _)]
    let cb := θr z.im - θb0 w.re
    let ct := θr w.im - θt0 w.re
    refine ⟨fun x ↦ θb0 x + cb, fun x ↦ θt0 x + ct, θr, ?_, ?_, hθr, by simp [cb], by simp [ct]⟩
    · exact (hθb0.add_const cb).congr fun _ _ ↦ by
        rw [show Complex.exp ((cb : ℂ) * I) = 1 from hexp_b, mul_one]
    · exact (hθt0.add_const ct).congr fun _ _ ↦ by
        rw [show Complex.exp ((ct : ℂ) * I) = 1 from hexp_t, mul_one]
  choose θb_ρ θt_ρ θr_ρ hlift_b hlift_t hlift_r hbr_ρ htr_ρ using hex_lifts
  let m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  let ψ_bot : ℝ → ℝ :=
    fun x ↦ θ_bot x - ∑ ρ ∈ S.attach, (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x
  let ψ_top : ℝ → ℝ :=
    fun x ↦ θ_top x - ∑ ρ ∈ S.attach, (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x
  let ψ_right : ℝ → ℝ :=
    fun y ↦ θ_right y - ∑ ρ ∈ S.attach, (m ρ.val : ℝ) * θr_ρ ρ.val ρ.property y
  have hQ_lift_bot : IsArgLift (fun x ↦ Q ((x : ℂ) + (z.im : ℂ) * I)) z.re w.re
      (fun x ↦ ∑ ρ ∈ S.attach, (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x) := by
    have hprod_fn : (fun x : ℝ ↦ Q ((x : ℂ) + (z.im : ℂ) * I)) =
        fun x : ℝ ↦ ∏ ρ ∈ S.attach, ((x : ℂ) + (z.im : ℂ) * I - ρ.val) ^ m ρ.val :=
      funext fun x ↦ by dsimp only [Q, m]; exact (Finset.prod_attach S _).symm
    rw [hprod_fn]
    exact isArgLift_prod_pow S.attach _ _ _ z.re w.re fun ρ _ ↦ hlift_b ρ.val ρ.property
  have hQ_lift_top : IsArgLift (fun x ↦ Q ((x : ℂ) + (w.im : ℂ) * I)) z.re w.re
      (fun x ↦ ∑ ρ ∈ S.attach, (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x) := by
    have hprod_fn : (fun x : ℝ ↦ Q ((x : ℂ) + (w.im : ℂ) * I)) =
        fun x : ℝ ↦ ∏ ρ ∈ S.attach, ((x : ℂ) + (w.im : ℂ) * I - ρ.val) ^ m ρ.val :=
      funext fun x ↦ by dsimp only [Q, m]; exact (Finset.prod_attach S _).symm
    rw [hprod_fn]
    exact isArgLift_prod_pow S.attach _ _ _ z.re w.re fun ρ _ ↦ hlift_t ρ.val ρ.property
  have hQ_lift_right : IsArgLift (fun y ↦ Q ((w.re : ℂ) + (y : ℂ) * I)) z.im w.im
      (fun y ↦ ∑ ρ ∈ S.attach, (m ρ.val : ℝ) * θr_ρ ρ.val ρ.property y) := by
    have hprod_fn : (fun y : ℝ ↦ Q ((w.re : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ ∏ ρ ∈ S.attach, ((w.re : ℂ) + (y : ℂ) * I - ρ.val) ^ m ρ.val :=
      funext fun y ↦ by dsimp only [Q, m]; exact (Finset.prod_attach S _).symm
    rw [hprod_fn]
    exact isArgLift_prod_pow S.attach _ _ _ z.im w.im fun ρ _ ↦ hlift_r ρ.val ρ.property
  have hE_bot : IsArgLift (fun x ↦ Complex.exp (L ((x : ℂ) + (z.im : ℂ) * I)))
      z.re w.re ψ_bot := by
    refine (h_bot.div hQ_lift_bot).congr fun x hx ↦ ?_
    have hmem : (x : ℂ) + (z.im : ℂ) * I ∈ V' :=
      hRV' ⟨by rw [uIcc_of_le hre]; simpa using hx, by simp [left_mem_uIcc]⟩
    have hQnz : Q ((x : ℂ) + (z.im : ℂ) * I) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hρ_bot_nz ρ hρ x hx)
    rw [hLeq hmem, mul_div_cancel_left₀ _ hQnz]
  have hE_top : IsArgLift (fun x ↦ Complex.exp (L ((x : ℂ) + (w.im : ℂ) * I)))
      z.re w.re ψ_top := by
    refine (h_top.div hQ_lift_top).congr fun x hx ↦ ?_
    have hmem : (x : ℂ) + (w.im : ℂ) * I ∈ V' :=
      hRV' ⟨by rw [uIcc_of_le hre]; simpa using hx, by simp [right_mem_uIcc]⟩
    have hQnz : Q ((x : ℂ) + (w.im : ℂ) * I) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hρ_top_nz ρ hρ x hx)
    rw [hLeq hmem, mul_div_cancel_left₀ _ hQnz]
  have hE_right : IsArgLift (fun y ↦ Complex.exp (L ((w.re : ℂ) + (y : ℂ) * I)))
      z.im w.im ψ_right := by
    refine (h_right.div hQ_lift_right).congr fun y hy ↦ ?_
    have hmem : (w.re : ℂ) + (y : ℂ) * I ∈ V' :=
      hRV' ⟨by simp [right_mem_uIcc], by rw [uIcc_of_le him]; simpa using hy⟩
    have hQnz : Q ((w.re : ℂ) + (y : ℂ) * I) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hρ_right_nz ρ hρ y hy)
    rw [hLeq hmem, mul_div_cancel_left₀ _ hQnz]
  have hE_br : ψ_bot w.re = ψ_right z.im := by
    dsimp only [ψ_bot, ψ_right]
    rw [h_bot_right]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [hbr_ρ ρ.val ρ.property]
  have hE_tr : ψ_top w.re = ψ_right w.im := by
    dsimp only [ψ_top, ψ_right]
    rw [h_top_right]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [htr_ρ ρ.val ρ.property]
  have hE_rect := littlewood_exp_branch hre him (g := fun s ↦ Complex.exp (L s))
    (hLd.mono hRV') (fun _ _ ↦ rfl) hE_bot hE_top hE_right hE_br hE_tr
  have hlin_rect : ∀ ρ ∈ S.attach,
      (Rectangle z w).indicator (fun σ ↦ 2 * π * ((m σ : ℝ) * (σ.re - z.re))) ρ.val =
        (∫ y : ℝ in z.im..w.im,
          (m ρ.val : ℝ) * Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ.val‖ -
          (m ρ.val : ℝ) * Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ.val‖) +
        (∫ x : ℝ in z.re..w.re,
          (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x -
          (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x) := fun ρ _ ↦ by
    have hl := littlewood_linear_factor hre him (hρ_bot_nz ρ.val ρ.property)
      (hρ_top_nz ρ.val ρ.property) (hρ_right_nz ρ.val ρ.property)
      (hlift_b ρ.val ρ.property) (hlift_t ρ.val ρ.property) (hlift_r ρ.val ρ.property)
      (hbr_ρ ρ.val ρ.property) (htr_ρ ρ.val ρ.property)
    have hmul := congrArg (fun t ↦ (m ρ.val : ℝ) * t) hl
    rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      at hmul
    have hsimp_lhs :
        (m ρ.val : ℝ) * (Rectangle z w).indicator (fun σ ↦ 2 * π * (σ.re - z.re)) ρ.val =
          (Rectangle z w).indicator
            (fun σ ↦ 2 * π * ((m σ : ℝ) * (σ.re - z.re))) ρ.val := by
      by_cases hmem : ρ.val ∈ Rectangle z w
      · simp [indicator_of_mem hmem]; ring
      · simp [indicator_of_notMem hmem]
    rw [hsimp_lhs] at hmul
    refine hmul.trans ?_
    congr 1
    · refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
  have hsum_eq :
      2 * π * (∑ ρ ∈ S, if ρ ∈ Rectangle z w then (m ρ : ℝ) * (ρ.re - z.re) else 0) =
      ∑ ρ ∈ S.attach,
        (Rectangle z w).indicator (fun σ ↦ 2 * π * ((m σ : ℝ) * (σ.re - z.re))) ρ.val := by
    rw [Finset.mul_sum, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    by_cases hmem : ρ.val ∈ Rectangle z w
    · simp [hmem]
    · simp [hmem]
  rw [show ∑ ρ ∈ S, (if ρ ∈ Rectangle z w then (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)
      else 0) =
      ∑ ρ ∈ S, if ρ ∈ Rectangle z w then (m ρ : ℝ) * (ρ.re - z.re) else 0 from rfl, hsum_eq]
  rw [Finset.sum_congr rfl hlin_rect, Finset.sum_add_distrib]
  have hint_E_v : IntervalIntegrable (fun y : ℝ ↦
        Real.log ‖Complex.exp (L ((z.re : ℂ) + (y : ℂ) * I))‖ -
          Real.log ‖Complex.exp (L ((w.re : ℂ) + (y : ℂ) * I))‖)
      volume z.im w.im := by
    have hc1 : ContinuousOn (fun y : ℝ ↦ (L ((z.re : ℂ) + (y : ℂ) * I)).re) (uIcc z.im w.im) :=
      Complex.continuous_re.comp_continuousOn
        (hLd.continuousOn.comp (by fun_prop) fun y hy ↦
          hRV' ⟨by simp, by simpa using hy⟩)
    have hc2 : ContinuousOn (fun y : ℝ ↦ (L ((w.re : ℂ) + (y : ℂ) * I)).re) (uIcc z.im w.im) :=
      Complex.continuous_re.comp_continuousOn
        (hLd.continuousOn.comp (by fun_prop) fun y hy ↦
          hRV' ⟨by simp, by simpa using hy⟩)
    have heq_fn : (fun y : ℝ ↦ Real.log ‖Complex.exp (L ((z.re : ℂ) + (y : ℂ) * I))‖ -
          Real.log ‖Complex.exp (L ((w.re : ℂ) + (y : ℂ) * I))‖) =
        fun y : ℝ ↦ (L ((z.re : ℂ) + (y : ℂ) * I)).re -
          (L ((w.re : ℂ) + (y : ℂ) * I)).re :=
      funext fun y ↦ by simp [Complex.norm_exp]
    rw [heq_fn]
    exact (hc1.sub hc2).intervalIntegrable
  have hint_E_h : IntervalIntegrable (fun x : ℝ ↦ ψ_top x - ψ_bot x) volume z.re w.re :=
    ((hE_top.1.sub hE_bot.1).mono (by rw [uIcc_of_le hre])).intervalIntegrable
  have hint_ρ_v : ∀ ρ ∈ S.attach, IntervalIntegrable (fun y : ℝ ↦
        (m ρ.val : ℝ) * Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ.val‖ -
          (m ρ.val : ℝ) * Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ.val‖)
      volume z.im w.im := fun ρ _ ↦ by
    have h1 := (intervalIntegrable_log_norm_vert ρ.val.re ρ.val.im z.re z.im w.im).const_mul
      (m ρ.val : ℝ)
    have h2 := (intervalIntegrable_log_norm_vert ρ.val.re ρ.val.im w.re z.im w.im).const_mul
      (m ρ.val : ℝ)
    have heq : (fun y : ℝ ↦ (m ρ.val : ℝ) * Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ.val‖ -
          (m ρ.val : ℝ) * Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ.val‖) =
        fun y : ℝ ↦
          (m ρ.val : ℝ) * Real.log
            ‖(z.re : ℂ) + (y : ℂ) * I - ((ρ.val.re : ℂ) + (ρ.val.im : ℂ) * I)‖ -
          (m ρ.val : ℝ) * Real.log
            ‖(w.re : ℂ) + (y : ℂ) * I - ((ρ.val.re : ℂ) + (ρ.val.im : ℂ) * I)‖ :=
      funext fun y ↦ by rw [Complex.re_add_im]
    rw [heq]
    exact h1.sub h2
  have hint_ρ_h : ∀ ρ ∈ S.attach, IntervalIntegrable (fun x : ℝ ↦
        (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x -
          (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x)
      volume z.re w.re := fun ρ _ ↦
    (((continuousOn_const.mul (hlift_t ρ.val ρ.property).1).sub
      (continuousOn_const.mul (hlift_b ρ.val ρ.property).1)).mono
        (by rw [uIcc_of_le hre])).intervalIntegrable
  have hcomb : (∑ ρ ∈ S.attach, ∫ y : ℝ in z.im..w.im,
        (m ρ.val : ℝ) * Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ.val‖ -
        (m ρ.val : ℝ) * Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ.val‖) +
      (∑ ρ ∈ S.attach, ∫ x : ℝ in z.re..w.re,
        (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x -
        (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x) =
      ((∑ ρ ∈ S.attach, ∫ y : ℝ in z.im..w.im,
        (m ρ.val : ℝ) * Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ.val‖ -
        (m ρ.val : ℝ) * Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ.val‖) +
      (∫ y : ℝ in z.im..w.im,
        Real.log ‖Complex.exp (L ((z.re : ℂ) + (y : ℂ) * I))‖ -
          Real.log ‖Complex.exp (L ((w.re : ℂ) + (y : ℂ) * I))‖)) +
      ((∑ ρ ∈ S.attach, ∫ x : ℝ in z.re..w.re,
        (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x -
        (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x) +
        (∫ x : ℝ in z.re..w.re, ψ_top x - ψ_bot x)) := by
    linarith [hE_rect]
  rw [hcomb]
  have hv_all :
      (∑ ρ ∈ S.attach, ∫ y : ℝ in z.im..w.im,
        (m ρ.val : ℝ) * Real.log ‖(z.re : ℂ) + (y : ℂ) * I - ρ.val‖ -
        (m ρ.val : ℝ) * Real.log ‖(w.re : ℂ) + (y : ℂ) * I - ρ.val‖) +
      (∫ y : ℝ in z.im..w.im,
        Real.log ‖Complex.exp (L ((z.re : ℂ) + (y : ℂ) * I))‖ -
          Real.log ‖Complex.exp (L ((w.re : ℂ) + (y : ℂ) * I))‖) =
      ∫ y : ℝ in z.im..w.im,
        Real.log ‖f ((z.re : ℂ) + (y : ℂ) * I)‖ - Real.log ‖f ((w.re : ℂ) + (y : ℂ) * I)‖ := by
    rw [← intervalIntegral_finset_sum _ hint_ρ_v, ← intervalIntegral.integral_add
      (intervalIntegrable_finset_sum _ hint_ρ_v) hint_E_v]
    refine intervalIntegral.integral_congr_ae ?_
    let Zpts : Set ℝ := (S.image Complex.im : Set ℝ)
    have hZ_null : volume Zpts = 0 := (S.image Complex.im).finite_toSet.measure_zero volume
    have hae : ∀ᵐ y : ℝ ∂volume, y ∉ Zpts := by
      simpa [ae_iff] using hZ_null
    filter_upwards [hae] with y hy_notZ hy_mem
    have hy_uicc : y ∈ uIcc z.im w.im := uIoc_subset_uIcc hy_mem
    have hfl := hLeq (@hRV' ((z.re : ℂ) + (y : ℂ) * I) ⟨by simp, by simpa using hy_uicc⟩)
    have hfr := hLeq (@hRV' ((w.re : ℂ) + (y : ℂ) * I) ⟨by simp, by simpa using hy_uicc⟩)
    have hlog_eq : ∀ (x₀ : ℝ) (_ : f ((x₀ : ℂ) + (y : ℂ) * I) =
          Q ((x₀ : ℂ) + (y : ℂ) * I) * Complex.exp (L ((x₀ : ℂ) + (y : ℂ) * I))),
        Real.log ‖f ((x₀ : ℂ) + (y : ℂ) * I)‖ =
          (∑ ρ ∈ S.attach, (m ρ.val : ℝ) * Real.log ‖(x₀ : ℂ) + (y : ℂ) * I - ρ.val‖) +
            Real.log ‖Complex.exp (L ((x₀ : ℂ) + (y : ℂ) * I))‖ := by
      intro x₀ hxf
      rw [hxf, norm_mul]
      have hQ_pos : 0 < ‖Q ((x₀ : ℂ) + (y : ℂ) * I)‖ := by
        refine norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ ?_)
        refine pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hy_notZ ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨ρ, hρ, by simpa using (congrArg Complex.im heq).symm⟩)
      rw [Real.log_mul hQ_pos.ne' (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]
      congr 1
      dsimp only [Q]
      rw [← Finset.prod_attach S, norm_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [norm_pow, Real.log_pow]
      · intro ρ _
        rw [norm_pow]
        refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ hy_notZ ?_))
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨ρ.val, ρ.property, by simpa using (congrArg Complex.im heq).symm⟩)
    rw [hlog_eq z.re hfl, hlog_eq w.re hfr, Finset.sum_sub_distrib]
    ring
  have hh_all :
      (∑ ρ ∈ S.attach, ∫ x : ℝ in z.re..w.re,
        (m ρ.val : ℝ) * θt_ρ ρ.val ρ.property x -
        (m ρ.val : ℝ) * θb_ρ ρ.val ρ.property x) +
      (∫ x : ℝ in z.re..w.re, ψ_top x - ψ_bot x) =
      ∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x := by
    rw [← intervalIntegral_finset_sum _ hint_ρ_h, ← intervalIntegral.integral_add
      (intervalIntegrable_finset_sum _ hint_ρ_h) hint_E_h]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [ψ_top, ψ_bot]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hv_all, hh_all]

/-- **Inequality form of Littlewood's rectangle lemma**: if `f` is analytic on `U ⊇ Rectangle z w`
(`z.re ≤ w.re`, `z.im ≤ w.im`) and nonvanishing on the bottom, top, and right edges, then every
finite subset `T` of zeros in `Rectangle z w` satisfies the same bound against the boundary
integrals.
-/
theorem littlewood_rectangle_le {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hU : IsOpen U) (hRU : Rectangle z w ⊆ U)
    (hf : AnalyticOnNhd ℂ f U)
    (hbot_nz : ∀ x ∈ Icc z.re w.re, f ((x : ℂ) + (z.im : ℂ) * I) ≠ 0)
    (htop_nz : ∀ x ∈ Icc z.re w.re, f ((x : ℂ) + (w.im : ℂ) * I) ≠ 0)
    (hright_nz : ∀ y ∈ Icc z.im w.im, f ((w.re : ℂ) + (y : ℂ) * I) ≠ 0)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ f ((x : ℂ) + (z.im : ℂ) * I)) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ f ((x : ℂ) + (w.im : ℂ) * I)) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ f ((w.re : ℂ) + (y : ℂ) * I)) z.im w.im θ_right)
    (h_bot_right : θ_bot w.re = θ_right z.im)
    (h_top_right : θ_top w.re = θ_right w.im)
    (T : Finset ℂ) (hTR : ↑T ⊆ Rectangle z w) :
    2 * π * (∑ ρ ∈ T, (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)) ≤
      (∫ y : ℝ in z.im..w.im,
        Real.log ‖f ((z.re : ℂ) + (y : ℂ) * I)‖ - Real.log ‖f ((w.re : ℂ) + (y : ℂ) * I)‖) +
      (∫ x : ℝ in z.re..w.re, θ_top x - θ_bot x) := by
  classical
  rw [← littlewood_rectangle hre him hU hRU hf hbot_nz htop_nz hright_nz
    h_bot h_top h_right h_bot_right h_top_right]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsupp : (Rectangle z w ∩
      Function.support fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)).Finite := by
    have heq : f w ≠ 0 := by
      have heqw : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      rw [← heqw]; exact hright_nz w.im (right_mem_Icc.mpr him)
    let V := connectedComponentIn U w
    have hRV : Rectangle z w ⊆ V :=
      (Complex.convex_rectangle z w).isPreconnected.subset_connectedComponentIn
        ⟨right_mem_uIcc, right_mem_uIcc⟩ hRU
    have hfin := AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
      (hf.mono (connectedComponentIn_subset U w)) isPreconnected_connectedComponentIn
      (hRV ⟨right_mem_uIcc, right_mem_uIcc⟩) heq
      (isCompact_uIcc.reProdIm isCompact_uIcc) hRV
    refine hfin.subset fun ρ ⟨hmem, hρ⟩ ↦ ?_
    rw [Function.mem_support, ne_eq] at hρ
    exact ⟨hmem, apply_eq_zero_of_analyticOrderNatAt_ne_zero fun h0 ↦ hρ (by simp [h0])⟩
  let S : Finset ℂ := T ∪ hsupp.toFinset
  have hS_eq : Rectangle z w ∩
      Function.support (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)) =
      ((S.filter (· ∈ Rectangle z w) : Finset ℂ) : Set ℂ) ∩
        Function.support (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)) := by
    ext ρ
    constructor
    · intro hρ
      refine ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_union_right T (hsupp.mem_toFinset.mpr hρ), hρ.1⟩), hρ.2⟩
    · rintro ⟨hρS, hρ⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hρS
      exact ⟨hρS.2, hρ⟩
  have hS_fin : ∑ᶠ ρ ∈ Rectangle z w, (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re) =
      ∑ ρ ∈ S, if ρ ∈ Rectangle z w then (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re) else 0 := by
    rw [finsum_mem_eq_sum_of_inter_support_eq _ hS_eq, Finset.sum_filter]
  rw [hS_fin]
  calc ∑ ρ ∈ T, (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re)
      = ∑ ρ ∈ T, if ρ ∈ Rectangle z w then (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re) else 0 :=
        Finset.sum_congr rfl fun ρ hρ ↦ by simp [hTR hρ]
    _ ≤ ∑ ρ ∈ S, if ρ ∈ Rectangle z w then (analyticOrderNatAt f ρ : ℝ) * (ρ.re - z.re) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun ρ _ _ ↦ ?_
        by_cases hmem : ρ ∈ Rectangle z w
        · simp only [hmem, ↓reduceIte]
          have hre_ge : z.re ≤ ρ.re := by
            have hx : ρ.re ∈ Icc z.re w.re := by simpa [uIcc_of_le hre] using hmem.1
            exact hx.1
          exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hre_ge)
        · simp only [hmem, ↓reduceIte, le_rfl]

end Complex
