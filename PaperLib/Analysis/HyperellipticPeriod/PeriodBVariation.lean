/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.FamilyVariation

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Holomorphic Variation of Hyperelliptic $B$-Periods and the Normalized Period Map

Building on `PaperLib.Analysis.HyperellipticPeriod.FamilyVariation`, this module proves complex
differentiability of the canonical hyperelliptic $B$-period matrix `periodB` and the normalized
period matrix `normalizedPeriodMatrix = A⁻¹ B` along holomorphic families of odd-degree
hyperelliptic curves with ordered branch-point moduli.

The proof decomposes each odd-segment $B$-period integral along `spiralSeg (r w) (2m + 1)` into two
quadratic endpoint caps anchored at separating-collar points `p₁, p₂` plus a fixed smooth polar-arc
bridge connecting `p₁` to `p₂` inside the separating collar `(R_in m, R_out m)`, equates the two
contours via `contourIntegral_eq_on_slitAnnulus`, and passes to the endpoint limits via
`exists_quadraticCap_holomorphic`. For `normalizedPeriodMatrix`, the common local branch sign
`ε(w) ∈ {1, -1}` cancels between `A_loc = ε • periodA` and `B_loc = ε • periodB`, removing the
slit restriction on the leading coefficient `c`.

## Main declarations

- `Hyperelliptic.exists_ball_periodB_anchored`: local anchored-branch holomorphicity of the full
  $B$-period matrix `periodB` near any `w₀ ∈ U`, returning a holomorphic matrix `B_loc` matching
  `ε(w) • periodB (c w) (r w)` with the uniform separating-collar sign `ε(w) ∈ {1, -1}`.
- `Hyperelliptic.differentiableOn_periodB`: complex differentiability of
  `w ↦ periodB (c w) (r w)` on open sets `U ⊆ ℂ` when `c w ∈ Complex.slitPlane`,
  `IsOrderedModuli (r w)`, and every non-initial branch point `r w k` (`k ≠ 0`) lies in
  `Complex.slitPlane`.
- `Hyperelliptic.differentiableOn_normalizedPeriodMatrix`: complex differentiability of
  `w ↦ normalizedPeriodMatrix (c w) (r w)` on open sets `U ⊆ ℂ` for arbitrary nowhere-vanishing
  holomorphic `c` (independent of the principal-branch slit of `c`) and ordered-moduli holomorphic
  `r` whose non-initial branch points lie in `Complex.slitPlane`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Matrix Matrix.Norms.Elementwise Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Local anchored-branch holomorphicity of `periodB` -/

section PeriodBHolomorphicity

private lemma convex_lt_right {a b c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a < c) (hb : b < c) :
    (1 - t) * a + t * b < c := by
  have h1 : (1 - t) * (c - a) + t * (c - b) > 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [ht.2]
  linarith

private lemma convex_gt_left {a b c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : c < a) (hb : c < b) :
    c < (1 - t) * a + t * b := by
  have := convex_lt_right ht (neg_lt_neg ha) (neg_lt_neg hb)
  linarith

private lemma mem_slitPlane_of_positive_mul {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {α : ℝ} (hα : 0 < α) : ((α : ℂ) * z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left; simp [mul_pos hα hre]
  · right; simp [mul_ne_zero hα.ne' him]

private lemma arg_mem_Ioo_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.arg z ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) fun hpi ↦ ?_⟩
  have hre_im := Complex.arg_eq_pi_iff.mp hpi
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · linarith [hre_im.1]
  · exact him hre_im.2

private lemma exp_I_mem_slitPlane_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hθ0 : θ = 0
  · left; simp [hθ0]
  · right
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    rcases lt_or_gt_of_ne hθ0 with hlt | hgt
    · have hneg := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (neg_lt.mp hθ.1)
      rw [Real.sin_neg] at hneg; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt hθ.2).ne'

private lemma spiralSeg_mem_slitPlane {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) (hk0 : k.castSucc ≠ 0)
    (h0 : r k.castSucc ∈ Complex.slitPlane) (h1 : r k.succ ∈ Complex.slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spiralSeg r k t ∈ Complex.slitPlane := by
  have hk0_val : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
  have harg0 : spiralArg r k.castSucc = Complex.arg (r k.castSucc) := by
    rw [spiralArg_def]; simp [hk0_val]
  have harg1 : spiralArg r k.succ = Complex.arg (r k.succ) := by
    rw [spiralArg_def]; simp
  have ha0 := arg_mem_Ioo_of_slitPlane h0
  have ha1 := arg_mem_Ioo_of_slitPlane h1
  have hθ : (1 - t) * spiralArg r k.castSucc + t * spiralArg r k.succ ∈ Ioo (-Real.pi) Real.pi := by
    rw [harg0, harg1]
    exact ⟨convex_gt_left ht ha0.1 ha1.1, convex_lt_right ht ha0.2 ha1.2⟩
  have hρ_pos : 0 < (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ :=
    convex_gt_left ht (hr.norm_pos_of_ne_zero hk0) (hr.norm_pos_of_ne_zero (Fin.succ_ne_zero k))
  rw [spiralSeg_def]
  exact mem_slitPlane_of_positive_mul (exp_I_mem_slitPlane_of_Ioo hθ) hρ_pos

private lemma radial_segment_norm_and_slit {a : ℂ} (ha : a ∈ Complex.slitPlane)
    {R : ℝ} (hR : 0 < R) :
    let p : ℂ := ((R / ‖a‖ : ℝ) : ℂ) * a
    p ∈ Complex.slitPlane ∧ ‖p‖ = R ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        a + (u : ℂ) ^ 2 * (p - a) = (((1 - u ^ 2) + u ^ 2 * (R / ‖a‖) : ℝ) : ℂ) * a) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero ha)
  refine ⟨mem_slitPlane_of_positive_mul ha (div_pos hR ha_pos), ?_, fun u _ ↦ ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hR ha_pos).le,
      div_mul_cancel₀ _ ha_pos.ne']
  · push_cast; ring

/-- Circular-arc primitive bound: for `f` holomorphic on the open slit-annulus `(r₁, r₂)` with
primitive `F_prim`, any two points `z₁, z₂ ∈ Complex.slitPlane` of common modulus `ρ ∈ (r₁, r₂)`
satisfy `‖F_prim z₂ - F_prim z₁‖ ≤ ρ * |arg z₂ - arg z₁| * M` when `‖f‖ ≤ M` on `‖z‖ = ρ`. -/
private lemma norm_sub_primitive_circularArc {r₁ r₂ ρ M : ℝ} {z₁ z₂ : ℂ} {f F_prim : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hρ1 : r₁ < ρ) (hρ2 : ρ < r₂)
    (hz₁ : ‖z₁‖ = ρ) (hz₂ : ‖z₂‖ = ρ)
    (hs₁ : z₁ ∈ Complex.slitPlane) (hs₂ : z₂ ∈ Complex.slitPlane)
    (hM : ∀ x : ℂ, ‖x‖ = ρ → ‖f x‖ ≤ M)
    (hF_prim : ∀ {a b : ℝ} {γ γ' : ℝ → ℂ}, a ≤ b →
      (∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s ∧
        γ s ∈ Complex.slitPlane ∧ r₁ < ‖γ s‖ ∧ ‖γ s‖ < r₂) →
      ContinuousOn γ' (Icc a b) →
      (∫ s in a..b, f (γ s) * γ' s) = F_prim (γ b) - F_prim (γ a)) :
    ‖F_prim z₂ - F_prim z₁‖ ≤ ρ * |Complex.arg z₂ - Complex.arg z₁| * M := by
  have hρ_pos : 0 < ρ := hr₁.trans hρ1
  let α₁ : ℝ := Complex.arg z₁
  let α₂ : ℝ := Complex.arg z₂
  have hα₁ := arg_mem_Ioo_of_slitPlane hs₁
  have hα₂ := arg_mem_Ioo_of_slitPlane hs₂
  let γ : ℝ → ℂ := fun s ↦
    (ρ : ℂ) * Complex.exp (Complex.I * (((1 - s) * α₁ + s * α₂ : ℝ) : ℂ))
  let γ' : ℝ → ℂ := fun s ↦ Complex.I * ((α₂ - α₁ : ℝ) : ℂ) * γ s
  have hγ_d : ∀ s : ℝ, HasDerivAt γ (γ' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * α₁ + τ * α₂) (α₂ - α₁) s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const α₁
      have h2 := (hasDerivAt_id s).mul_const α₂
      simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
    exact (((hlin.ofReal_comp.const_mul Complex.I).cexp).const_mul (ρ : ℂ)).congr_deriv
      (by dsimp only [γ', γ]; ring)
  have hγ_norm : ∀ s : ℝ, ‖γ s‖ = ρ := fun s ↦ by
    dsimp only [γ]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hγ_slit : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Complex.slitPlane := fun s hs ↦
    mem_slitPlane_of_positive_mul
      (exp_I_mem_slitPlane_of_Ioo ⟨convex_gt_left hs hα₁.1 hα₂.1, convex_lt_right hs hα₁.2 hα₂.2⟩)
      hρ_pos
  have hγ0 : γ 0 = z₁ := by
    dsimp only [γ, α₁]
    simp only [sub_zero, one_mul, zero_mul, add_zero, ← hz₁, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z₁
  have hγ1 : γ 1 = z₂ := by
    dsimp only [γ, α₂]
    simp only [sub_self, zero_mul, one_mul, zero_add, ← hz₂, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z₂
  have heq : (∫ s in (0 : ℝ)..1, f (γ s) * γ' s) = F_prim z₂ - F_prim z₁ := by
    rw [← hγ0, ← hγ1]
    exact hF_prim zero_le_one
      (fun s hs ↦ ⟨hγ_d s, hγ_slit s hs, (hγ_norm s).symm ▸ hρ1, (hγ_norm s).symm ▸ hρ2⟩)
      (by dsimp [γ', γ]; fun_prop : Continuous γ').continuousOn
  rw [← heq]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ f (γ s) * γ' s) (C := ρ * |α₂ - α₁| * M) fun s _ ↦ by
    have hγ'_norm : ‖γ' s‖ = ρ * |α₂ - α₁| := by
      dsimp only [γ']
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        hγ_norm s, mul_comm]
    rw [norm_mul, hγ'_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM (γ s) (hγ_norm s)) (mul_nonneg hρ_pos.le (abs_nonneg _))
  simpa [sub_zero, abs_one, mul_one] using hbd

/-- Norm bound for `x^i / spiralSqrt c r x` on a circle `‖x‖ = ρ` inside the separating annulus
`(‖r (2m+1)‖, ‖r (2m+2)‖)`. -/
private lemma norm_omega_le_on_circle {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g) {ρ : ℝ}
    (hρ1 : ‖r ⟨2 * m.val + 1, by omega⟩‖ < ρ) (hρ2 : ρ < ‖r ⟨2 * m.val + 2, by omega⟩‖)
    {x : ℂ} (hx : ‖x‖ = ρ) :
    ‖x ^ i.val / spiralSqrt c r x‖ ≤
      ρ ^ i.val / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |ρ - ‖r k‖|) := by
  have hnot : x ∉ spiralBranchCuts r :=
    notMem_spiralBranchCuts_of_norm_mem_Ioo hr m ⟨hx.symm ▸ hρ1, hx.symm ▸ hρ2⟩
  have hprod_le : (∏ k : Fin (2 * g + 1), |ρ - ‖r k‖|) ≤ ∏ k : Fin (2 * g + 1), ‖x - r k‖ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
      rw [← hx]; exact abs_norm_sub_norm_le x (r k)
  have hprod_pos : 0 < ∏ k : Fin (2 * g + 1), |ρ - ‖r k‖| :=
    Finset.prod_pos fun k _ ↦ abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ by
      by_cases hle : k.val ≤ 2 * m.val + 1
      · linarith [hr.monotone (show k ≤ ⟨2 * m.val + 1, by omega⟩ from hle)]
      · linarith [hr.monotone (show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)) ≤ k from
          by change 2 * m.val + 2 ≤ k.val; omega)])
  have hden_ge : Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |ρ - ‖r k‖|) ≤ ‖spiralSqrt c r x‖ := by
    have hsp_norm : ‖spiralSqrt c r x‖ = Real.sqrt (‖evalPoly c r x‖) := by
      rw [← Real.sqrt_sq (norm_nonneg (spiralSqrt c r x)), ← norm_pow, spiralSqrt_sq c hr hnot,
        ← evalPoly_def]
    rw [hsp_norm, norm_evalPoly]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
  rw [norm_div, norm_pow, hx]
  exact div_le_div_of_nonneg_left (pow_nonneg ((norm_nonneg _).trans_lt hρ1).le _)
    (Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hc) hprod_pos)) hden_ge

/-- Local Lipschitz bound for `Complex.arg` around any point `a ∈ Complex.slitPlane`. -/
private lemma exists_arg_lipschitz_nhds {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    ∃ L > 0, ∀ᶠ z in 𝓝 a, |Complex.arg z - Complex.arg a| ≤ L * ‖z - a‖ := by
  obtain ⟨L, hL⟩ := (Complex.hasDerivAt_log ha).isBigO_sub.bound
  refine ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [hL] with z hz
  have hdiff : Complex.arg z - Complex.arg a = (Complex.log z - Complex.log a).im := by
    simp [Complex.log_im]
  rw [hdiff]
  calc |(Complex.log z - Complex.log a).im|
      ≤ ‖Complex.log z - Complex.log a‖ := Complex.abs_im_le_norm _
    _ ≤ L * ‖z - a‖ := by simpa [Real.norm_eq_abs] using hz
    _ ≤ max L 1 * ‖z - a‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Compact tube lemma: if the base quadratic cap `a + u^2 (p - a)` (`u ∈ [0, 1]`) lies in
`Complex.slitPlane`, then `b + u^2 (p - b) ∈ Complex.slitPlane` for all `b` close to `a`. -/
private lemma exists_quadraticCap_slit_tube (a p : ℂ)
    (h_slit : ∀ u ∈ Icc (0 : ℝ) 1, a + (u : ℂ) ^ 2 * (p - a) ∈ Complex.slitPlane) :
    ∃ ε > 0, ∀ b : ℂ, ‖b - a‖ < ε → ∀ u ∈ Icc (0 : ℝ) 1,
      b + (u : ℂ) ^ 2 * (p - b) ∈ Complex.slitPlane := by
  let φ : ℝ → ℂ := fun u ↦ a + (u : ℂ) ^ 2 * (p - a)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hsub : φ '' Icc (0 : ℝ) 1 ⊆ Complex.slitPlane := by
    rintro _ ⟨u, hu, rfl⟩; exact h_slit u hu
  obtain ⟨ε, hε_pos, hthick⟩ :=
    (isCompact_Icc.image hφ_cont).exists_thickening_subset_open Complex.isOpen_slitPlane hsub
  refine ⟨ε, hε_pos, fun b hb u hu ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨φ u, ⟨u, hu, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hdiff : b + (u : ℂ) ^ 2 * (p - b) - φ u = ((1 - u ^ 2 : ℝ) : ℂ) * (b - a) := by
    dsimp only [φ]; push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hu.1, hu.2])]
  calc (1 - u ^ 2) * ‖b - a‖ ≤ 1 * ‖b - a‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith [hu.1, hu.2]) (norm_nonneg _)
    _ < ε := by simpa using hb

/-- Truncated integral limit `∫ s in t..(1 - t), f s → ∫ s in 0..1, f s` as `t → 0⁺` for any
interval-integrable function `f` on `[0, 1]`. -/
private lemma tendsto_truncated_integral_Ioo {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun t : ℝ ↦ ∫ s in t..(1 - t), f s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, f s)) := by
  let g_ext : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator f
  have hg_int : Integrable g_ext volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf)
  have hprim_cont : Continuous (fun a : ℝ ↦ ∫ s in (0 : ℝ)..a, g_ext s) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) 0
  have htend_ext : Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..(1 - t), g_ext s) -
      ∫ s in (0 : ℝ)..t, g_ext s) (𝓝[>] 0) (𝓝 ((∫ s in (0 : ℝ)..1, g_ext s) - 0)) := by
    have h1 : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(1 - t), g_ext s) (𝓝 0)
        (𝓝 (∫ s in (0 : ℝ)..1, g_ext s)) :=
      hprim_cont.continuousAt.tendsto.comp (show Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝 0) (𝓝 1) by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ))))
    have h0 : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g_ext s) (𝓝 0) (𝓝 0) := by
      simpa [intervalIntegral.integral_same] using hprim_cont.tendsto 0
    exact (h1.sub h0).mono_left nhdsWithin_le_nhds
  have hg_eq01 : (∫ s in (0 : ℝ)..1, g_ext s) = ∫ s in (0 : ℝ)..1, f s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact Set.indicator_of_mem hs _
  rw [sub_zero, hg_eq01] at htend_ext
  refine htend_ext.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have hsub_add := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := t) (c := 1 - t) hg_int.intervalIntegrable hg_int.intervalIntegrable
  have hdiff : (∫ s in (0 : ℝ)..(1 - t), g_ext s) - (∫ s in (0 : ℝ)..t, g_ext s) =
      ∫ s in t..(1 - t), g_ext s := by rw [← hsub_add]; ring
  rw [hdiff]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (by linarith [ht.2])] at hs
  exact Set.indicator_of_mem (s := Icc (0 : ℝ) 1)
    ⟨ht.1.le.trans hs.1, hs.2.trans (by linarith [ht.1])⟩ _

/-- Convergence to `0` of the lower-endpoint circular-arc remainder
`F_prim (q₁ (u₁ t)) - F_prim (σ t)` as `t → 0⁺`. -/
private lemma tendsto_lower_arc_remainder_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (i m : Fin g) {R_mid : ℝ}
    (hR_mid_w1 : ‖r ⟨2 * m.val + 1, by omega⟩‖ < R_mid)
    (hR_mid_w2 : R_mid < ‖r ⟨2 * m.val + 2, by omega⟩‖)
    {p₁ : ℂ} (hr_slit1 : r ⟨2 * m.val + 1, by omega⟩ ∈ Complex.slitPlane)
    (hr_slit2 : r ⟨2 * m.val + 2, by omega⟩ ∈ Complex.slitPlane)
    (hq₁_slit : ∀ u ∈ Icc (0 : ℝ) 1,
      r ⟨2 * m.val + 1, by omega⟩ + (u : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩) ∈
        Complex.slitPlane)
    {F_prim : ℂ → ℂ}
    (hcirc_arc_bound :
      ∀ {ρ : ℝ} {z₁ z₂ : ℂ},
        ‖r ⟨2 * m.val + 1, by omega⟩‖ < ρ → ρ < ‖r ⟨2 * m.val + 2, by omega⟩‖ →
        ‖z₁‖ = ρ → ‖z₂‖ = ρ → z₁ ∈ Complex.slitPlane → z₂ ∈ Complex.slitPlane →
        ‖F_prim z₂ - F_prim z₁‖ ≤ ρ * |Complex.arg z₂ - Complex.arg z₁| *
          (ρ ^ i.val / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |ρ - ‖r k‖|)))
    {t_max C₁_sq : ℝ} (ht_max_pos : 0 < t_max) (hC₁_nn : 0 ≤ C₁_sq)
    (ht_le12 : t_max ≤ 1 / 2)
    (ht_le_mid : t_max ≤ (R_mid - ‖r ⟨2 * m.val + 1, by omega⟩‖) /
      (‖r ⟨2 * m.val + 2, by omega⟩‖ - ‖r ⟨2 * m.val + 1, by omega⟩‖))
    {u₁ : ℝ → ℝ} (hu₁_ioo : ∀ t ∈ Ioo (0 : ℝ) t_max, u₁ t ∈ Ioo (0 : ℝ) 1)
    (hu₁_norm : ∀ t ∈ Ioo (0 : ℝ) t_max,
      ‖r ⟨2 * m.val + 1, by omega⟩ + (u₁ t : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩)‖ =
        ‖spiralSeg r ⟨2 * m.val + 1, by omega⟩ t‖)
    (hu₁_sq : ∀ t ∈ Ioo (0 : ℝ) t_max, (u₁ t) ^ 2 ≤ C₁_sq * t)
    (hu₁_tendsto : Tendsto u₁ (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun t : ℝ ↦
      F_prim (r ⟨2 * m.val + 1, by omega⟩ + (u₁ t : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩)) -
      F_prim (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t)) (𝓝[>] 0) (𝓝 0) := by
  let k₁ : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
  let k₂ : Fin (2 * g + 1) := ⟨2 * m.val + 2, by omega⟩
  let k_odd : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k₁] at this
  have hk_odd_cast : k_odd.castSucc = k₁ := Fin.ext rfl
  have hk_odd_succ : k_odd.succ = k₂ := Fin.ext rfl
  have hR_mid_pos : 0 < R_mid := (hr.norm_pos_of_ne_zero hk₁_ne).trans hR_mid_w1
  have hΔw_pos : 0 < ‖r k₂‖ - ‖r k₁‖ := sub_pos.mpr (hR_mid_w1.trans hR_mid_w2)
  let σ : ℝ → ℂ := spiralSeg r k_odd
  let q₁ : ℝ → ℂ := fun u ↦ r k₁ + (u : ℂ) ^ 2 * (p₁ - r k₁)
  obtain ⟨L₁, hL₁_pos, hL₁_ev⟩ := exists_arg_lipschitz_nhds hr_slit1
  have hσ_t0 : Tendsto σ (𝓝[>] 0) (𝓝 (r k₁)) := by
    rw [← (show σ 0 = r k₁ by dsimp [σ]; rw [spiralSeg_zero r k_odd, hk_odd_cast])]
    exact (continuous_spiralSeg r k_odd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq₁_t0 : Tendsto (fun t ↦ q₁ (u₁ t)) (𝓝[>] 0) (𝓝 (r k₁)) := by
    rw [← (show q₁ 0 = r k₁ by simp [q₁])]
    exact ((by dsimp [q₁]; fun_prop : Continuous q₁).continuousAt.tendsto).comp
      (hu₁_tendsto.mono_right nhdsWithin_le_nhds)
  obtain ⟨M, hM⟩ := (hasDerivAt_spiralSeg r k_odd 0).isBigO_sub.bound
  let Mσ : ℝ := max M 1
  have hMσ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖σ t - r k₁‖ ≤ Mσ * t := by
    filter_upwards [hM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht_pos
    have h0 : spiralSeg r k_odd 0 = r k₁ := by rw [spiralSeg_zero r k_odd, hk_odd_cast]
    have ht' : ‖σ t - r k₁‖ ≤ M * t := by
      simpa only [σ, h0, sub_zero, Real.norm_of_nonneg (le_of_lt ht_pos)] using ht
    exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt ht_pos))
  let P₁_other : ℝ := ∏ k ∈ Finset.univ.erase k₁, min (|‖r k₁‖ - ‖r k‖|) (|R_mid - ‖r k‖|)
  have hP₁_pos : 0 < P₁_other := Finset.prod_pos fun k hk ↦ by
    refine lt_min (abs_pos.mpr (sub_ne_zero.mpr fun h ↦
        Finset.ne_of_mem_erase hk (StrictMono.injective (f := fun j ↦ ‖r j‖) hr h.symm)))
      (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ ?_))
    by_cases hle : k.val ≤ 2 * m.val + 1
    · linarith [hr.monotone (show k ≤ k₁ from hle)]
    · linarith [hr.monotone (show k₂ ≤ k from by change 2 * m.val + 2 ≤ k.val; omega)]
  let K₁ : ℝ := R_mid * (L₁ * (C₁_sq * ‖p₁ - r k₁‖ + Mσ)) *
    (R_mid ^ i.val / Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₁_other))
  refine squeeze_zero_norm' (a := fun t ↦ K₁ * Real.sqrt t) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT ht_max_pos, hσ_t0 hL₁_ev, hq₁_t0 hL₁_ev, hMσ_ev]
      with t ht harg_σ harg_q hσ_sub
    have hu_ioo := hu₁_ioo t ht
    have ht_lt12 : t < 1 / 2 := ht.2.trans_le ht_le12
    have hρ_eq : ‖σ t‖ = ‖r k₁‖ + t * (‖r k₂‖ - ‖r k₁‖) := by
      have := norm_spiralSeg_eq r k_odd (t := t) ⟨ht.1.le, by linarith⟩
      rw [hk_odd_cast, hk_odd_succ] at this; linarith
    have hρ_lo : ‖r k₁‖ < ‖σ t‖ := by rw [hρ_eq]; nlinarith [ht.1]
    have hρ_mid : ‖σ t‖ < R_mid := by
      have := (lt_div_iff₀ hΔw_pos).mp (ht.2.trans_le ht_le_mid)
      rw [hρ_eq]; linarith
    have hbd := hcirc_arc_bound hρ_lo (hρ_mid.trans hR_mid_w2) rfl (hu₁_norm t ht)
      (spiralSeg_mem_slitPlane hr k_odd (hk_odd_cast.symm ▸ hk₁_ne)
        (hk_odd_cast.symm ▸ hr_slit1) (hk_odd_succ.symm ▸ hr_slit2) ⟨ht.1.le, by linarith⟩)
      (hq₁_slit (u₁ t) ⟨hu_ioo.1.le, hu_ioo.2.le⟩)
    have harg_diff : |Complex.arg (q₁ (u₁ t)) - Complex.arg (σ t)| ≤
        L₁ * (C₁_sq * ‖p₁ - r k₁‖ + Mσ) * t := by
      have htri := abs_sub_le (Complex.arg (q₁ (u₁ t))) (Complex.arg (r k₁)) (Complex.arg (σ t))
      rw [abs_sub_comm (Complex.arg (r k₁))] at htri
      have hq1_sub : ‖q₁ (u₁ t) - r k₁‖ ≤ C₁_sq * ‖p₁ - r k₁‖ * t := by
        have heq : q₁ (u₁ t) - r k₁ = ((u₁ t ^ 2 : ℝ) : ℂ) * (p₁ - r k₁) := by
          dsimp [q₁]; push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        calc (u₁ t) ^ 2 * ‖p₁ - r k₁‖ ≤ (C₁_sq * t) * ‖p₁ - r k₁‖ :=
              mul_le_mul_of_nonneg_right (hu₁_sq t ht) (norm_nonneg _)
          _ = C₁_sq * ‖p₁ - r k₁‖ * t := by ring
      have harg_σ' : |Complex.arg (σ t) - Complex.arg (r k₁)| ≤ L₁ * ‖σ t - r k₁‖ := harg_σ
      have harg_q' : |Complex.arg (q₁ (u₁ t)) - Complex.arg (r k₁)| ≤ L₁ * ‖q₁ (u₁ t) - r k₁‖ :=
        harg_q
      nlinarith [htri, harg_q', harg_σ', hL₁_pos, hq1_sub, hσ_sub]
    have hprod_ge : t * (‖r k₂‖ - ‖r k₁‖) * P₁_other ≤
        ∏ k : Fin (2 * g + 1), |‖σ t‖ - ‖r k‖| := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁)]
      have hk1_term : |‖σ t‖ - ‖r k₁‖| = t * (‖r k₂‖ - ‖r k₁‖) := by
        rw [show ‖σ t‖ - ‖r k₁‖ = t * (‖r k₂‖ - ‖r k₁‖) by linarith [hρ_eq],
          abs_of_pos (mul_pos ht.1 hΔw_pos)]
      rw [hk1_term]
      refine mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ le_min (abs_nonneg _) (abs_nonneg _)) fun k hk ↦ ?_)
        (mul_pos ht.1 hΔw_pos).le
      by_cases hlt : k < k₁
      · have hk_lt : ‖r k‖ < ‖r k₁‖ := hr hlt
        refine (min_le_left _ _).trans ?_
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · have hk_ge : ‖r k₂‖ ≤ ‖r k‖ := hr.monotone (by
          have hne := Finset.ne_of_mem_erase hk
          change 2 * m.val + 2 ≤ k.val
          have : ¬ k.val < 2 * m.val + 1 := hlt
          have : k.val ≠ 2 * m.val + 1 := fun h ↦ hne (Fin.ext h); omega)
        refine (min_le_right _ _).trans ?_
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    have hbase_pos : 0 < Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₁_other) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (norm_pos_iff.mpr hc) hΔw_pos) hP₁_pos)
    have hden_ge : Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₁_other) * Real.sqrt t ≤
        Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖σ t‖ - ‖r k‖|) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg c); linarith)
    have hdiv_le : ‖σ t‖ ^ i.val / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖σ t‖ - ‖r k‖|) ≤
        R_mid ^ i.val / (Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₁_other) * Real.sqrt t) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hρ_mid.le _)
        (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (pow_nonneg hR_mid_pos.le _)
          (mul_pos hbase_pos (Real.sqrt_pos.mpr ht.1)) hden_ge)
    calc ‖F_prim (q₁ (u₁ t)) - F_prim (σ t)‖
        ≤ ‖σ t‖ * |Complex.arg (q₁ (u₁ t)) - Complex.arg (σ t)| *
            (‖σ t‖ ^ i.val / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖σ t‖ - ‖r k‖|)) := hbd
      _ ≤ R_mid * (L₁ * (C₁_sq * ‖p₁ - r k₁‖ + Mσ) * t) *
            (R_mid ^ i.val /
              (Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₁_other) * Real.sqrt t)) := by
          have hMσ_nn : 0 ≤ Mσ := le_trans zero_le_one (le_max_right _ _)
          exact mul_le_mul (mul_le_mul hρ_mid.le harg_diff (abs_nonneg _) hR_mid_pos.le)
            hdiv_le (div_nonneg (pow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _))
            (mul_nonneg hR_mid_pos.le (mul_nonneg (mul_nonneg hL₁_pos.le (by positivity)) ht.1.le))
      _ = K₁ * Real.sqrt t := by
          have hmul_div : t / Real.sqrt t = Real.sqrt t := by
            rw [div_eq_iff (Real.sqrt_pos.mpr ht.1).ne', Real.mul_self_sqrt ht.1.le]
          calc _ = K₁ * (t / Real.sqrt t) := by dsimp only [K₁]; ring
            _ = K₁ * Real.sqrt t := by rw [hmul_div]
  · have hlim : Tendsto (fun t : ℝ ↦ K₁ * Real.sqrt t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K₁)).mul (Real.continuous_sqrt.tendsto 0)
    exact hlim.mono_left nhdsWithin_le_nhds

/-- Convergence to `0` of the upper-endpoint circular-arc remainder
`F_prim (σ (1 - t)) - F_prim (q₂ (u₂ t))` as `t → 0⁺`. -/
private lemma tendsto_upper_arc_remainder_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (i m : Fin g) {R_mid : ℝ}
    (hR_mid_w1 : ‖r ⟨2 * m.val + 1, by omega⟩‖ < R_mid)
    (hR_mid_w2 : R_mid < ‖r ⟨2 * m.val + 2, by omega⟩‖)
    {p₂ : ℂ} (hr_slit1 : r ⟨2 * m.val + 1, by omega⟩ ∈ Complex.slitPlane)
    (hr_slit2 : r ⟨2 * m.val + 2, by omega⟩ ∈ Complex.slitPlane)
    (hq₂_slit : ∀ u ∈ Icc (0 : ℝ) 1,
      r ⟨2 * m.val + 2, by omega⟩ + (u : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩) ∈
        Complex.slitPlane)
    {F_prim : ℂ → ℂ}
    (hcirc_arc_bound :
      ∀ {ρ : ℝ} {z₁ z₂ : ℂ},
        ‖r ⟨2 * m.val + 1, by omega⟩‖ < ρ → ρ < ‖r ⟨2 * m.val + 2, by omega⟩‖ →
        ‖z₁‖ = ρ → ‖z₂‖ = ρ → z₁ ∈ Complex.slitPlane → z₂ ∈ Complex.slitPlane →
        ‖F_prim z₂ - F_prim z₁‖ ≤ ρ * |Complex.arg z₂ - Complex.arg z₁| *
          (ρ ^ i.val / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |ρ - ‖r k‖|)))
    {t_max C₂_sq : ℝ} (ht_max_pos : 0 < t_max) (hC₂_nn : 0 ≤ C₂_sq)
    (ht_le12 : t_max ≤ 1 / 2)
    (ht_le_mid : t_max ≤ (‖r ⟨2 * m.val + 2, by omega⟩‖ - R_mid) /
      (‖r ⟨2 * m.val + 2, by omega⟩‖ - ‖r ⟨2 * m.val + 1, by omega⟩‖))
    {u₂ : ℝ → ℝ} (hu₂_ioo : ∀ t ∈ Ioo (0 : ℝ) t_max, u₂ t ∈ Ioo (0 : ℝ) 1)
    (hu₂_norm : ∀ t ∈ Ioo (0 : ℝ) t_max,
      ‖r ⟨2 * m.val + 2, by omega⟩ + (u₂ t : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩)‖ =
        ‖spiralSeg r ⟨2 * m.val + 1, by omega⟩ (1 - t)‖)
    (hu₂_sq : ∀ t ∈ Ioo (0 : ℝ) t_max, (u₂ t) ^ 2 ≤ C₂_sq * t)
    (hu₂_tendsto : Tendsto u₂ (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun t : ℝ ↦
      F_prim (spiralSeg r ⟨2 * m.val + 1, by omega⟩ (1 - t)) -
      F_prim (r ⟨2 * m.val + 2, by omega⟩ + (u₂ t : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩)))
      (𝓝[>] 0) (𝓝 0) := by
  let k₁ : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
  let k₂ : Fin (2 * g + 1) := ⟨2 * m.val + 2, by omega⟩
  let k_odd : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k₁] at this
  have hk_odd_cast : k_odd.castSucc = k₁ := Fin.ext rfl
  have hk_odd_succ : k_odd.succ = k₂ := Fin.ext rfl
  have hΔw_pos : 0 < ‖r k₂‖ - ‖r k₁‖ := sub_pos.mpr (hR_mid_w1.trans hR_mid_w2)
  let σ : ℝ → ℂ := spiralSeg r k_odd
  let σ' : ℝ → ℂ := spiralSegDeriv r k_odd
  let q₂ : ℝ → ℂ := fun u ↦ r k₂ + (u : ℂ) ^ 2 * (p₂ - r k₂)
  obtain ⟨L₂, hL₂_pos, hL₂_ev⟩ := exists_arg_lipschitz_nhds hr_slit2
  have hσ_t1 : Tendsto (fun t : ℝ ↦ σ (1 - t)) (𝓝[>] 0) (𝓝 (r k₂)) := by
    rw [← (show σ 1 = r k₂ by dsimp [σ]; rw [spiralSeg_one r k_odd, hk_odd_succ])]
    have hsub : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact ((continuous_spiralSeg r k_odd).continuousAt.tendsto.comp hsub).mono_left
      nhdsWithin_le_nhds
  have hq₂_t0 : Tendsto (fun t ↦ q₂ (u₂ t)) (𝓝[>] 0) (𝓝 (r k₂)) := by
    rw [← (show q₂ 0 = r k₂ by simp [q₂])]
    exact ((by dsimp [q₂]; fun_prop : Continuous q₂).continuousAt.tendsto).comp
      (hu₂_tendsto.mono_right nhdsWithin_le_nhds)
  have hd1 : HasDerivAt (fun t : ℝ ↦ σ (1 - t)) (-σ' 1) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1 : ℝ) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)
    have hσ1 : HasDerivAt σ (σ' 1) ((1 : ℝ) - 0) := by
      simpa only [sub_zero] using hasDerivAt_spiralSeg r k_odd 1
    simpa [Function.comp_def, smul_eq_mul] using HasDerivAt.scomp 0 hσ1 hlin
  obtain ⟨M, hM⟩ := hd1.isBigO_sub.bound
  let Mσ2 : ℝ := max M 1
  have hMσ2_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖σ (1 - t) - r k₂‖ ≤ Mσ2 * t := by
    filter_upwards [hM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht_pos
    have h1 : σ 1 = r k₂ := by dsimp [σ]; rw [spiralSeg_one r k_odd, hk_odd_succ]
    have ht' : ‖σ (1 - t) - r k₂‖ ≤ M * t := by
      simpa [sub_zero, h1, Real.norm_of_nonneg (le_of_lt ht_pos)] using ht
    exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt ht_pos))
  let P₂_other : ℝ := ∏ k ∈ Finset.univ.erase k₂, min (|R_mid - ‖r k‖|) (|‖r k₂‖ - ‖r k‖|)
  have hP₂_pos : 0 < P₂_other := Finset.prod_pos fun k hk ↦ by
    refine lt_min (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ ?_))
      (abs_pos.mpr (sub_ne_zero.mpr fun h ↦
        Finset.ne_of_mem_erase hk (StrictMono.injective (f := fun j ↦ ‖r j‖) hr h.symm)))
    by_cases hle : k.val ≤ 2 * m.val + 1
    · linarith [hr.monotone (show k ≤ k₁ from hle)]
    · linarith [hr.monotone (show k₂ ≤ k from by change 2 * m.val + 2 ≤ k.val; omega)]
  let K₂ : ℝ := ‖r k₂‖ * (L₂ * (Mσ2 + C₂_sq * ‖p₂ - r k₂‖)) *
    (‖r k₂‖ ^ i.val / Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₂_other))
  refine squeeze_zero_norm' (a := fun t ↦ K₂ * Real.sqrt t) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT ht_max_pos, hσ_t1 hL₂_ev, hq₂_t0 hL₂_ev, hMσ2_ev]
      with t ht harg_σ harg_q hσ_sub
    have hu_ioo := hu₂_ioo t ht
    have ht_lt12 : t < 1 / 2 := ht.2.trans_le ht_le12
    have hρ_eq : ‖σ (1 - t)‖ = ‖r k₂‖ - t * (‖r k₂‖ - ‖r k₁‖) := by
      have := norm_spiralSeg_eq r k_odd (t := 1 - t) ⟨by linarith, by linarith [ht.1]⟩
      rw [hk_odd_cast, hk_odd_succ, sub_sub_cancel] at this; linarith
    have hρ_hi : ‖σ (1 - t)‖ < ‖r k₂‖ := by rw [hρ_eq]; nlinarith [ht.1]
    have hρ_mid : R_mid < ‖σ (1 - t)‖ := by
      have := (lt_div_iff₀ hΔw_pos).mp (ht.2.trans_le ht_le_mid); rw [hρ_eq]; linarith
    have hbd := hcirc_arc_bound (hR_mid_w1.trans hρ_mid) hρ_hi (hu₂_norm t ht) rfl
      (hq₂_slit (u₂ t) ⟨hu_ioo.1.le, hu_ioo.2.le⟩)
      (spiralSeg_mem_slitPlane hr k_odd (hk_odd_cast.symm ▸ hk₁_ne)
        (hk_odd_cast.symm ▸ hr_slit1) (hk_odd_succ.symm ▸ hr_slit2)
        ⟨by linarith, by linarith [ht.1]⟩)
    have harg_diff : |Complex.arg (σ (1 - t)) - Complex.arg (q₂ (u₂ t))| ≤
        L₂ * (Mσ2 + C₂_sq * ‖p₂ - r k₂‖) * t := by
      have htri := abs_sub_le (Complex.arg (σ (1 - t))) (Complex.arg (r k₂))
        (Complex.arg (q₂ (u₂ t)))
      rw [abs_sub_comm (Complex.arg (r k₂))] at htri
      have hq2_sub : ‖q₂ (u₂ t) - r k₂‖ ≤ C₂_sq * ‖p₂ - r k₂‖ * t := by
        have heq : q₂ (u₂ t) - r k₂ = ((u₂ t ^ 2 : ℝ) : ℂ) * (p₂ - r k₂) := by
          dsimp [q₂]; push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        calc (u₂ t) ^ 2 * ‖p₂ - r k₂‖ ≤ (C₂_sq * t) * ‖p₂ - r k₂‖ :=
              mul_le_mul_of_nonneg_right (hu₂_sq t ht) (norm_nonneg _)
          _ = C₂_sq * ‖p₂ - r k₂‖ * t := by ring
      have harg_σ' : |Complex.arg (σ (1 - t)) - Complex.arg (r k₂)| ≤ L₂ * ‖σ (1 - t) - r k₂‖ :=
        harg_σ
      have harg_q' : |Complex.arg (q₂ (u₂ t)) - Complex.arg (r k₂)| ≤ L₂ * ‖q₂ (u₂ t) - r k₂‖ :=
        harg_q
      nlinarith [htri, harg_σ', harg_q', hL₂_pos, hq2_sub, hσ_sub]
    have hprod_ge : t * (‖r k₂‖ - ‖r k₁‖) * P₂_other ≤
        ∏ k : Fin (2 * g + 1), |‖σ (1 - t)‖ - ‖r k‖| := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₂)]
      have hk2_term : |‖σ (1 - t)‖ - ‖r k₂‖| = t * (‖r k₂‖ - ‖r k₁‖) := by
        rw [show ‖σ (1 - t)‖ - ‖r k₂‖ = -(t * (‖r k₂‖ - ‖r k₁‖)) by linarith [hρ_eq],
          abs_neg, abs_of_pos (mul_pos ht.1 hΔw_pos)]
      rw [hk2_term]
      refine mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ le_min (abs_nonneg _) (abs_nonneg _)) fun k hk ↦ ?_)
        (mul_pos ht.1 hΔw_pos).le
      by_cases hgt : k₂ < k
      · have hk_gt : ‖r k₂‖ < ‖r k‖ := hr hgt
        refine (min_le_right _ _).trans ?_
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have hk_le : ‖r k‖ ≤ ‖r k₁‖ := hr.monotone (by
          have hne := Finset.ne_of_mem_erase hk
          change k.val ≤ 2 * m.val + 1
          have : ¬ 2 * m.val + 2 < k.val := hgt
          have : k.val ≠ 2 * m.val + 2 := fun h ↦ hne (Fin.ext h); omega)
        refine (min_le_left _ _).trans ?_
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    have hbase_pos : 0 < Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₂_other) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (norm_pos_iff.mpr hc) hΔw_pos) hP₂_pos)
    have hden_ge : Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₂_other) * Real.sqrt t ≤
        Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖σ (1 - t)‖ - ‖r k‖|) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg c); linarith)
    have hdiv_le : ‖σ (1 - t)‖ ^ i.val /
          Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖σ (1 - t)‖ - ‖r k‖|) ≤
        ‖r k₂‖ ^ i.val / (Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₂_other) * Real.sqrt t) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hρ_hi.le _)
        (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
          (mul_pos hbase_pos (Real.sqrt_pos.mpr ht.1)) hden_ge)
    calc ‖F_prim (σ (1 - t)) - F_prim (q₂ (u₂ t))‖
        ≤ ‖σ (1 - t)‖ * |Complex.arg (σ (1 - t)) - Complex.arg (q₂ (u₂ t))| *
            (‖σ (1 - t)‖ ^ i.val /
              Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖σ (1 - t)‖ - ‖r k‖|)) := hbd
      _ ≤ ‖r k₂‖ * (L₂ * (Mσ2 + C₂_sq * ‖p₂ - r k₂‖) * t) *
            (‖r k₂‖ ^ i.val /
              (Real.sqrt (‖c‖ * (‖r k₂‖ - ‖r k₁‖) * P₂_other) * Real.sqrt t)) := by
          have hMσ2_nn : 0 ≤ Mσ2 := le_trans zero_le_one (le_max_right _ _)
          have ht_pos : 0 < t := ht.1
          exact mul_le_mul (mul_le_mul hρ_hi.le harg_diff (abs_nonneg _) (norm_nonneg _))
            hdiv_le (div_nonneg (pow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)) (by positivity)
      _ = K₂ * Real.sqrt t := by
          have hmul_div : t / Real.sqrt t = Real.sqrt t := by
            rw [div_eq_iff (Real.sqrt_pos.mpr ht.1).ne', Real.mul_self_sqrt ht.1.le]
          calc _ = K₂ * (t / Real.sqrt t) := by dsimp only [K₂]; ring
            _ = K₂ * Real.sqrt t := by rw [hmul_div]
  · exact (show Tendsto (fun t : ℝ ↦ K₂ * Real.sqrt t) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_const_nhds (x := K₂)).mul (Real.continuous_sqrt.tendsto 0)).mono_left
      nhdsWithin_le_nhds

private lemma norm_sq_quadraticCap (a p : ℂ) (u : ℝ) :
    ‖a + (u : ℂ) ^ 2 * (p - a)‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * u ^ 2 * (conj a * (p - a)).re + u ^ 4 * ‖p - a‖ ^ 2 := by
  set d := p - a
  have hq : a + (u : ℂ) ^ 2 * d = a + ((u ^ 2 : ℝ) : ℂ) * d := by push_cast; ring
  rw [hq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Construction of modulus-matching parameters `u₁(t), u₂(t) ∈ (0, 1)` on `(0, t_max)` such that
`‖q₁ (u₁ t)‖ = ‖σ t‖` and `‖q₂ (u₂ t)‖ = ‖σ (1 - t)‖`, with quadratic upper bounds
`u₁(t)^2 ≤ C₁_sq * t`, `u₂(t)^2 ≤ C₂_sq * t` and `u₁(t), u₂(t) → 0⁺` as `t → 0⁺`. -/
private lemma exists_matched_cap_params {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (m : Fin g) {R_mid : ℝ}
    (hR_mid_w1 : ‖r ⟨2 * m.val + 1, by omega⟩‖ < R_mid)
    (hR_mid_w2 : R_mid < ‖r ⟨2 * m.val + 2, by omega⟩‖)
    {p₁ p₂ : ℂ} (hp₁_norm : ‖p₁‖ = R_mid) (hp₂_norm : ‖p₂‖ = R_mid)
    (hre1 : 0 < (conj (r ⟨2 * m.val + 1, by omega⟩) * (p₁ - r ⟨2 * m.val + 1, by omega⟩)).re) :
    let k₁ : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
    let k₂ : Fin (2 * g + 1) := ⟨2 * m.val + 2, by omega⟩
    let k_odd : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
    let t_max : ℝ := min (1 / 2) (min ((R_mid - ‖r k₁‖) / (‖r k₂‖ - ‖r k₁‖))
      ((‖r k₂‖ - R_mid) / (‖r k₂‖ - ‖r k₁‖)))
    ∃ (C₁_sq C₂_sq : ℝ) (u₁ u₂ : ℝ → ℝ),
      0 ≤ C₁_sq ∧ 0 ≤ C₂_sq ∧
      (∀ t ∈ Ioo (0 : ℝ) t_max, u₁ t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) t_max,
        ‖r k₁ + (u₁ t : ℂ) ^ 2 * (p₁ - r k₁)‖ = ‖spiralSeg r k_odd t‖) ∧
      (∀ t ∈ Ioo (0 : ℝ) t_max, (u₁ t) ^ 2 ≤ C₁_sq * t) ∧
      Tendsto u₁ (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) t_max, u₂ t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) t_max,
        ‖r k₂ + (u₂ t : ℂ) ^ 2 * (p₂ - r k₂)‖ = ‖spiralSeg r k_odd (1 - t)‖) ∧
      (∀ t ∈ Ioo (0 : ℝ) t_max, (u₂ t) ^ 2 ≤ C₂_sq * t) ∧
      Tendsto u₂ (𝓝[>] 0) (𝓝[>] 0) := by
  intro k₁ k₂ k_odd t_max
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k₁] at this
  have hRw1_pos : 0 < ‖r k₁‖ := hr.norm_pos_of_ne_zero hk₁_ne
  have hRw12 : ‖r k₁‖ < ‖r k₂‖ := hR_mid_w1.trans hR_mid_w2
  have hΔw_pos : 0 < ‖r k₂‖ - ‖r k₁‖ := sub_pos.mpr hRw12
  have hk_odd_cast : k_odd.castSucc = k₁ := Fin.ext rfl
  have hk_odd_succ : k_odd.succ = k₂ := Fin.ext rfl
  have ht_max_pos : 0 < t_max :=
    lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hR_mid_w1) hΔw_pos)
      (div_pos (sub_pos.mpr hR_mid_w2) hΔw_pos))
  let q₁ : ℝ → ℂ := fun u ↦ r k₁ + (u : ℂ) ^ 2 * (p₁ - r k₁)
  let q₂ : ℝ → ℂ := fun u ↦ r k₂ + (u : ℂ) ^ 2 * (p₂ - r k₂)
  let σ : ℝ → ℂ := spiralSeg r k_odd
  have hu₁_exists : ∀ t ∈ Ioo (0 : ℝ) t_max, ∃ u ∈ Ioo (0 : ℝ) 1, ‖q₁ u‖ = ‖σ t‖ := fun t ht ↦ by
    have ht_lt12 : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
    have hρ1_eq : ‖σ t‖ = (1 - t) * ‖r k₁‖ + t * ‖r k₂‖ := by
      have := norm_spiralSeg_eq r k_odd (t := t) ⟨ht.1.le, by linarith⟩
      rwa [hk_odd_cast, hk_odd_succ] at this
    have hρ1_lo : ‖r k₁‖ < ‖σ t‖ := by rw [hρ1_eq]; nlinarith [ht.1]
    have hρ1_hi : ‖σ t‖ < R_mid := by
      have hmul := (lt_div_iff₀ hΔw_pos).mp
        (ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [hρ1_eq]; linarith
    have h0 : ‖q₁ 0‖ = ‖r k₁‖ := by simp [q₁]
    have h1 : ‖q₁ 1‖ = R_mid := by
      have : q₁ 1 = p₁ := by dsimp [q₁]; ring
      rw [this, hp₁_norm]
    exact intermediate_value_Ioo zero_le_one
      (by dsimp [q₁]; fun_prop : Continuous fun u : ℝ ↦ ‖q₁ u‖).continuousOn
      ⟨h0.symm ▸ hρ1_lo, h1.symm ▸ hρ1_hi⟩
  have hu₂_exists : ∀ t ∈ Ioo (0 : ℝ) t_max,
      ∃ u ∈ Ioo (0 : ℝ) 1, ‖q₂ u‖ = ‖σ (1 - t)‖ := fun t ht ↦ by
    have ht_lt12 : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
    have hρ2_eq : ‖σ (1 - t)‖ = t * ‖r k₁‖ + (1 - t) * ‖r k₂‖ := by
      have := norm_spiralSeg_eq r k_odd (t := 1 - t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [hk_odd_cast, hk_odd_succ, sub_sub_cancel] at this
    have hρ2_hi : ‖σ (1 - t)‖ < ‖r k₂‖ := by rw [hρ2_eq]; nlinarith [ht.1]
    have hρ2_lo : R_mid < ‖σ (1 - t)‖ := by
      have hmul := (lt_div_iff₀ hΔw_pos).mp
        (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [hρ2_eq]; linarith
    have h0 : ‖q₂ 0‖ = ‖r k₂‖ := by simp [q₂]
    have h1 : ‖q₂ 1‖ = R_mid := by
      have : q₂ 1 = p₂ := by dsimp [q₂]; ring
      rw [this, hp₂_norm]
    exact intermediate_value_Ioo' zero_le_one
      (by dsimp [q₂]; fun_prop : Continuous fun u : ℝ ↦ ‖q₂ u‖).continuousOn
      ⟨h1.symm ▸ hρ2_lo, h0.symm ▸ hρ2_hi⟩
  obtain ⟨u₁, hu₁_ioo, hu₁_norm⟩ :
      ∃ u₁ : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) t_max, u₁ t ∈ Ioo (0 : ℝ) 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) t_max, ‖q₁ (u₁ t)‖ = ‖σ t‖) :=
    ⟨fun t ↦ if ht : t ∈ Ioo (0 : ℝ) t_max then (hu₁_exists t ht).choose else 1 / 2,
      fun t ht ↦ by simpa [ht] using (hu₁_exists t ht).choose_spec.1,
      fun t ht ↦ by simpa [ht] using (hu₁_exists t ht).choose_spec.2⟩
  obtain ⟨u₂, hu₂_ioo, hu₂_norm⟩ :
      ∃ u₂ : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) t_max, u₂ t ∈ Ioo (0 : ℝ) 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) t_max, ‖q₂ (u₂ t)‖ = ‖σ (1 - t)‖) :=
    ⟨fun t ↦ if ht : t ∈ Ioo (0 : ℝ) t_max then (hu₂_exists t ht).choose else 1 / 2,
      fun t ht ↦ by simpa [ht] using (hu₂_exists t ht).choose_spec.1,
      fun t ht ↦ by simpa [ht] using (hu₂_exists t ht).choose_spec.2⟩
  let c₁_re : ℝ := (conj (r k₁) * (p₁ - r k₁)).re
  let C₁_sq : ℝ := ((‖r k₂‖ + ‖r k₁‖) * (‖r k₂‖ - ‖r k₁‖)) / (2 * c₁_re)
  let C₂_sq : ℝ := (‖r k₂‖ - ‖r k₁‖) / (‖r k₂‖ - R_mid)
  have hu₁_sq_le : ∀ t ∈ Ioo (0 : ℝ) t_max, (u₁ t) ^ 2 ≤ C₁_sq * t := fun t ht ↦ by
    have hu_ioo := hu₁_ioo t ht
    have ht_lt12 : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
    have hρ1_eq : ‖σ t‖ = ‖r k₁‖ + t * (‖r k₂‖ - ‖r k₁‖) := by
      have := norm_spiralSeg_eq r k_odd (t := t) ⟨ht.1.le, by linarith⟩
      rw [hk_odd_cast, hk_odd_succ] at this; linarith
    have hexp : ‖q₁ (u₁ t)‖ ^ 2 =
        ‖r k₁‖ ^ 2 + 2 * (u₁ t) ^ 2 * c₁_re + (u₁ t) ^ 4 * ‖p₁ - r k₁‖ ^ 2 :=
      norm_sq_quadraticCap (r k₁) p₁ (u₁ t)
    have h2u : 2 * c₁_re * (u₁ t) ^ 2 ≤ ‖σ t‖ ^ 2 - ‖r k₁‖ ^ 2 := by
      have hnonneg : 0 ≤ (u₁ t) ^ 4 * ‖p₁ - r k₁‖ ^ 2 :=
        mul_nonneg (pow_nonneg hu_ioo.1.le 4) (sq_nonneg _)
      rw [← hu₁_norm t ht, hexp]; linarith
    have hdiff_sq : ‖σ t‖ ^ 2 - ‖r k₁‖ ^ 2 ≤ (‖r k₂‖ + ‖r k₁‖) * (‖r k₂‖ - ‖r k₁‖) * t := by
      have hle2 : ‖σ t‖ ≤ ‖r k₂‖ := by
        have hmul := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) hΔw_pos.le
        linarith [hρ1_eq]
      have hsub1 : ‖σ t‖ - ‖r k₁‖ = t * (‖r k₂‖ - ‖r k₁‖) := by linarith [hρ1_eq]
      have hfac : ‖σ t‖ ^ 2 - ‖r k₁‖ ^ 2 = (‖σ t‖ + ‖r k₁‖) * (‖σ t‖ - ‖r k₁‖) := by ring
      have hmul := mul_le_mul_of_nonneg_right (show ‖σ t‖ + ‖r k₁‖ ≤ ‖r k₂‖ + ‖r k₁‖ by linarith)
        (mul_nonneg ht.1.le hΔw_pos.le)
      rw [hfac, hsub1]; linarith
    dsimp only [C₁_sq]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * c₁_re)]
    linarith
  have hu₂_sq_le : ∀ t ∈ Ioo (0 : ℝ) t_max, (u₂ t) ^ 2 ≤ C₂_sq * t := fun t ht ↦ by
    have hu_ioo := hu₂_ioo t ht
    have ht_lt12 : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
    have hρ2_eq : ‖σ (1 - t)‖ = ‖r k₂‖ - t * (‖r k₂‖ - ‖r k₁‖) := by
      have := norm_spiralSeg_eq r k_odd (t := 1 - t) ⟨by linarith, by linarith [ht.1]⟩
      rw [hk_odd_cast, hk_odd_succ, sub_sub_cancel] at this; linarith
    have hconv : q₂ (u₂ t) = ((1 - (u₂ t) ^ 2 : ℝ) : ℂ) * r k₂ + (((u₂ t) ^ 2 : ℝ) : ℂ) * p₂ := by
      dsimp only [q₂]; push_cast; ring
    have htri := norm_add_le (((1 - (u₂ t) ^ 2 : ℝ) : ℂ) * r k₂) ((((u₂ t) ^ 2 : ℝ) : ℂ) * p₂)
    rw [← hconv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [hu_ioo.1, hu_ioo.2]),
      Real.norm_of_nonneg (sq_nonneg _), hp₂_norm, hu₂_norm t ht, hρ2_eq] at htri
    dsimp only [C₂_sq]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hR_mid_w2)]
    linarith
  have hu₁_tendsto : Tendsto u₁ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨squeeze_zero_norm' (a := fun t ↦ Real.sqrt (C₁_sq * t)) ?_ ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
      rw [Real.norm_of_nonneg (hu₁_ioo t ht).1.le]; exact Real.le_sqrt_of_sq_le (hu₁_sq_le t ht)
    · have h : Tendsto (fun t : ℝ ↦ Real.sqrt (C₁_sq * t)) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
          (show Tendsto (fun t : ℝ ↦ C₁_sq * t) (𝓝 0) (𝓝 0) by
            simpa using (tendsto_const_nhds (x := C₁_sq)).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht; exact (hu₁_ioo t ht).1
  have hu₂_tendsto : Tendsto u₂ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨squeeze_zero_norm' (a := fun t ↦ Real.sqrt (C₂_sq * t)) ?_ ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
      rw [Real.norm_of_nonneg (hu₂_ioo t ht).1.le]; exact Real.le_sqrt_of_sq_le (hu₂_sq_le t ht)
    · have h : Tendsto (fun t : ℝ ↦ Real.sqrt (C₂_sq * t)) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
          (show Tendsto (fun t : ℝ ↦ C₂_sq * t) (𝓝 0) (𝓝 0) by
            simpa using (tendsto_const_nhds (x := C₂_sq)).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht; exact (hu₂_ioo t ht).1
  exact ⟨C₁_sq, C₂_sq, u₁, u₂, div_nonneg (by nlinarith [hRw1_pos, hRw12]) (by positivity),
    div_nonneg hΔw_pos.le (sub_pos.mpr hR_mid_w2).le, hu₁_ioo, hu₁_norm, hu₁_sq_le, hu₁_tendsto,
    hu₂_ioo, hu₂_norm, hu₂_sq_le, hu₂_tendsto⟩

/-- Fixed-`w` contour deformation equating the canonical `B`-period integral along
`spiralSeg (r w) (2m + 1)` with the sum of the two quadratic endpoint caps and the separating
collar arc `γ_arc`, proved by passing to `t → 0⁺` on a 5-piece contour in the open slit-annulus. -/
private lemma periodB_contour_eq_of_caps {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g) {R_mid : ℝ}
    (hR_mid_w1 : ‖r ⟨2 * m.val + 1, by omega⟩‖ < R_mid)
    (hR_mid_w2 : R_mid < ‖r ⟨2 * m.val + 2, by omega⟩‖)
    {p₁ p₂ : ℂ} (hp₁_norm : ‖p₁‖ = R_mid) (hp₂_norm : ‖p₂‖ = R_mid)
    (hr_slit1 : r ⟨2 * m.val + 1, by omega⟩ ∈ Complex.slitPlane)
    (hr_slit2 : r ⟨2 * m.val + 2, by omega⟩ ∈ Complex.slitPlane)
    (hq₁_slit : ∀ u ∈ Icc (0 : ℝ) 1,
      r ⟨2 * m.val + 1, by omega⟩ + (u : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩) ∈
        Complex.slitPlane)
    (hq₂_slit : ∀ u ∈ Icc (0 : ℝ) 1,
      r ⟨2 * m.val + 2, by omega⟩ + (u : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩) ∈
        Complex.slitPlane)
    (hq₁_norm : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖r ⟨2 * m.val + 1, by omega⟩‖ <
        ‖r ⟨2 * m.val + 1, by omega⟩ + (u : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩)‖ ∧
      ‖r ⟨2 * m.val + 1, by omega⟩ + (u : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩)‖ <
        ‖r ⟨2 * m.val + 2, by omega⟩‖)
    (hq₂_norm : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖r ⟨2 * m.val + 1, by omega⟩‖ <
        ‖r ⟨2 * m.val + 2, by omega⟩ + (u : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩)‖ ∧
      ‖r ⟨2 * m.val + 2, by omega⟩ + (u : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩)‖ <
        ‖r ⟨2 * m.val + 2, by omega⟩‖)
    (hre1 : 0 < (conj (r ⟨2 * m.val + 1, by omega⟩) * (p₁ - r ⟨2 * m.val + 1, by omega⟩)).re)
    {γ_arc γ_arc' : ℝ → ℂ} (hγ_d : ∀ s : ℝ, HasDerivAt γ_arc (γ_arc' s) s)
    (hγ'_cont : ContinuousOn γ_arc' (Icc 0 1))
    (hγ_slit : ∀ s ∈ Icc (0 : ℝ) 1, γ_arc s ∈ Complex.slitPlane)
    (hγ_norm : ∀ s : ℝ, ‖γ_arc s‖ = R_mid) (hγ0 : γ_arc 0 = p₁) (hγ1 : γ_arc 1 = p₂)
    {L₁ L₂ : ℂ}
    (hlim1 : Tendsto (fun η : ℝ ↦
        ∫ u in η..1,
          (r ⟨2 * m.val + 1, by omega⟩ + (u : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩)) ^ i.val /
            spiralSqrt c r
              (r ⟨2 * m.val + 1, by omega⟩ + (u : ℂ) ^ 2 * (p₁ - r ⟨2 * m.val + 1, by omega⟩)) *
            (2 * (u : ℂ) * (p₁ - r ⟨2 * m.val + 1, by omega⟩))) (𝓝[>] 0) (𝓝 L₁))
    (hlim2 : Tendsto (fun η : ℝ ↦
        ∫ u in η..1,
          (r ⟨2 * m.val + 2, by omega⟩ + (u : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩)) ^ i.val /
            spiralSqrt c r
              (r ⟨2 * m.val + 2, by omega⟩ + (u : ℂ) ^ 2 * (p₂ - r ⟨2 * m.val + 2, by omega⟩)) *
            (2 * (u : ℂ) * (p₂ - r ⟨2 * m.val + 2, by omega⟩))) (𝓝[>] 0) (𝓝 L₂)) :
    (∫ t in (0 : ℝ)..1,
      (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) ^ i.val /
        spiralSqrt c r (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) *
        spiralSegDeriv r ⟨2 * m.val + 1, by omega⟩ t) =
      L₁ + (∫ t in (0 : ℝ)..1, (γ_arc t) ^ i.val / spiralSqrt c r (γ_arc t) * γ_arc' t) - L₂ := by
  let k₁ : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
  let k₂ : Fin (2 * g + 1) := ⟨2 * m.val + 2, by omega⟩
  let k_odd : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k₁] at this
  have hRw1_pos : 0 < ‖r k₁‖ := hr.norm_pos_of_ne_zero hk₁_ne
  have hRw12 : ‖r k₁‖ < ‖r k₂‖ := hR_mid_w1.trans hR_mid_w2
  have hΔw_pos : 0 < ‖r k₂‖ - ‖r k₁‖ := sub_pos.mpr hRw12
  let ω : ℂ → ℂ := fun x ↦ x ^ i.val / spiralSqrt c r x
  have hω_diff : DifferentiableOn ℂ ω
      {x : ℂ | x ∈ Complex.slitPlane ∧ ‖r k₁‖ < ‖x‖ ∧ ‖x‖ < ‖r k₂‖} := fun x hx ↦ by
    have hnot : x ∉ spiralBranchCuts r := notMem_spiralBranchCuts_of_norm_mem_Ioo hr m hx.2
    exact ((differentiableAt_id.pow i.val).div (differentiableAt_spiralSqrt c r hnot)
      (spiralSqrt_ne_zero hc hr hnot)).differentiableWithinAt
  obtain ⟨F_prim, hF_prim⟩ := exists_primitive_on_slitAnnulus hRw1_pos hRw12 hω_diff
  have hcirc_arc_bound :
      ∀ {ρ : ℝ} {z₁ z₂ : ℂ}, ‖r k₁‖ < ρ → ρ < ‖r k₂‖ →
        ‖z₁‖ = ρ → ‖z₂‖ = ρ → z₁ ∈ Complex.slitPlane → z₂ ∈ Complex.slitPlane →
        ‖F_prim z₂ - F_prim z₁‖ ≤ ρ * |Complex.arg z₂ - Complex.arg z₁| *
          (ρ ^ i.val / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |ρ - ‖r k‖|)) :=
    fun {ρ z₁ z₂} hρ1 hρ2 hz₁ hz₂ hs₁ hs₂ ↦
      norm_sub_primitive_circularArc hRw1_pos hρ1 hρ2 hz₁ hz₂ hs₁ hs₂
        (fun x hx ↦ norm_omega_le_on_circle hc hr i m hρ1 hρ2 hx)
        (fun hab hγ hγ' ↦ hF_prim hab hγ hγ')
  let q₁ : ℝ → ℂ := fun u ↦ r k₁ + (u : ℂ) ^ 2 * (p₁ - r k₁)
  let q₂ : ℝ → ℂ := fun u ↦ r k₂ + (u : ℂ) ^ 2 * (p₂ - r k₂)
  have hI_arc_prim :
      (∫ t in (0 : ℝ)..1, ω (γ_arc t) * γ_arc' t) = F_prim p₂ - F_prim p₁ := by
    rw [← hγ0, ← hγ1]
    exact hF_prim zero_le_one (fun s hs ↦ ⟨hγ_d s, hγ_slit s hs,
      (hγ_norm s).symm ▸ hR_mid_w1, (hγ_norm s).symm ▸ hR_mid_w2⟩) hγ'_cont
  have hq₁_prim : ∀ {u : ℝ}, 0 < u → u ≤ 1 →
      (∫ s in u..1, ω (q₁ s) * (2 * (s : ℂ) * (p₁ - r k₁))) = F_prim p₁ - F_prim (q₁ u) :=
    fun {u} hu0 hu1 ↦ by
      have h1 : q₁ 1 = p₁ := by dsimp [q₁]; ring
      have heval := hF_prim hu1 (γ := q₁) (γ' := fun s ↦ 2 * (s : ℂ) * (p₁ - r k₁))
        (fun s hs ↦ ⟨(((hasDerivAt_id s).ofReal_comp.pow 2).mul_const (p₁ - r k₁)
            |>.const_add (r k₁)).congr_deriv (by simp [mul_assoc]),
          hq₁_slit s ⟨hu0.le.trans hs.1, hs.2⟩,
          (hq₁_norm s ⟨hu0.trans_le hs.1, hs.2⟩).1, (hq₁_norm s ⟨hu0.trans_le hs.1, hs.2⟩).2⟩)
        (by fun_prop : Continuous fun s : ℝ ↦ 2 * (s : ℂ) * (p₁ - r k₁)).continuousOn
      rwa [h1] at heval
  have hq₂_prim : ∀ {u : ℝ}, 0 < u → u ≤ 1 →
      (∫ s in u..1, ω (q₂ s) * (2 * (s : ℂ) * (p₂ - r k₂))) = F_prim p₂ - F_prim (q₂ u) :=
    fun {u} hu0 hu1 ↦ by
      have h1 : q₂ 1 = p₂ := by dsimp [q₂]; ring
      have heval := hF_prim hu1 (γ := q₂) (γ' := fun s ↦ 2 * (s : ℂ) * (p₂ - r k₂))
        (fun s hs ↦ ⟨(((hasDerivAt_id s).ofReal_comp.pow 2).mul_const (p₂ - r k₂)
            |>.const_add (r k₂)).congr_deriv (by simp [mul_assoc]),
          hq₂_slit s ⟨hu0.le.trans hs.1, hs.2⟩,
          (hq₂_norm s ⟨hu0.trans_le hs.1, hs.2⟩).1, (hq₂_norm s ⟨hu0.trans_le hs.1, hs.2⟩).2⟩)
        (by fun_prop : Continuous fun s : ℝ ↦ 2 * (s : ℂ) * (p₂ - r k₂)).continuousOn
      rwa [h1] at heval
  let σ : ℝ → ℂ := spiralSeg r k_odd
  let σ' : ℝ → ℂ := spiralSegDeriv r k_odd
  have hk_odd_cast : k_odd.castSucc = k₁ := Fin.ext rfl
  have hk_odd_succ : k_odd.succ = k₂ := Fin.ext rfl
  have hσ_prim : ∀ {t : ℝ}, 0 < t → t < 1 / 2 →
      (∫ s in t..(1 - t), ω (σ s) * σ' s) = F_prim (σ (1 - t)) - F_prim (σ t) :=
    fun {t} ht0 ht12 ↦ by
      refine hF_prim (by linarith) (fun s hs ↦ ?_) (continuous_spiralSegDeriv r k_odd).continuousOn
      have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
      have hnorm_s := norm_spiralSeg_mem_Ioo hr k_odd hs_ioo
      rw [hk_odd_cast, hk_odd_succ] at hnorm_s
      exact ⟨hasDerivAt_spiralSeg r k_odd s,
        spiralSeg_mem_slitPlane hr k_odd (hk_odd_cast.symm ▸ hk₁_ne)
          (hk_odd_cast.symm ▸ hr_slit1) (hk_odd_succ.symm ▸ hr_slit2)
          ⟨hs_ioo.1.le, hs_ioo.2.le⟩, hnorm_s.1, hnorm_s.2⟩
  let t_max : ℝ := min (1 / 2) (min ((R_mid - ‖r k₁‖) / (‖r k₂‖ - ‖r k₁‖))
    ((‖r k₂‖ - R_mid) / (‖r k₂‖ - ‖r k₁‖)))
  have ht_max_pos : 0 < t_max :=
    lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hR_mid_w1) hΔw_pos)
      (div_pos (sub_pos.mpr hR_mid_w2) hΔw_pos))
  obtain ⟨C₁_sq, C₂_sq, u₁, u₂, hC₁_nn, hC₂_nn, hu₁_ioo, hu₁_norm, hu₁_sq_le, hu₁_tendsto,
      hu₂_ioo, hu₂_norm, hu₂_sq_le, hu₂_tendsto⟩ :=
    exists_matched_cap_params hr m hR_mid_w1 hR_mid_w2 hp₁_norm hp₂_norm hre1
  have harc1_zero : Tendsto (fun t : ℝ ↦ F_prim (q₁ (u₁ t)) - F_prim (σ t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_lower_arc_remainder_zero hc hr i m hR_mid_w1 hR_mid_w2 hr_slit1 hr_slit2 hq₁_slit
      hcirc_arc_bound ht_max_pos hC₁_nn (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) hu₁_ioo hu₁_norm hu₁_sq_le hu₁_tendsto
  have harc2_zero : Tendsto (fun t : ℝ ↦ F_prim (σ (1 - t)) - F_prim (q₂ (u₂ t))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_upper_arc_remainder_zero hc hr i m hR_mid_w1 hR_mid_w2 hr_slit1 hr_slit2 hq₂_slit
      hcirc_arc_bound ht_max_pos hC₂_nn (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_right _ _)) hu₂_ioo hu₂_norm hu₂_sq_le hu₂_tendsto
  have hσ_lim : Tendsto (fun t : ℝ ↦ ∫ s in t..(1 - t), ω (σ s) * σ' s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..1, ω (σ s) * σ' s)) :=
    tendsto_truncated_integral_Ioo (intervalIntegrable_periodB hc hr i m)
  have hcomb_lim : Tendsto (fun t : ℝ ↦ ∫ s in t..(1 - t), ω (σ s) * σ' s) (𝓝[>] 0)
      (𝓝 (L₁ + (∫ t in (0 : ℝ)..1, ω (γ_arc t) * γ_arc' t) - L₂)) := by
    have h1 : Tendsto (fun t : ℝ ↦
        (F_prim (q₁ (u₁ t)) - F_prim (σ t)) +
        (∫ s in (u₁ t)..1, ω (q₁ s) * (2 * (s : ℂ) * (p₁ - r k₁))) +
        (∫ s in (0 : ℝ)..1, ω (γ_arc s) * γ_arc' s) -
        (∫ s in (u₂ t)..1, ω (q₂ s) * (2 * (s : ℂ) * (p₂ - r k₂))) +
        (F_prim (σ (1 - t)) - F_prim (q₂ (u₂ t)))) (𝓝[>] 0)
        (𝓝 (0 + L₁ + (∫ s in (0 : ℝ)..1, ω (γ_arc s) * γ_arc' s) - L₂ + 0)) :=
      (((harc1_zero.add (hlim1.comp hu₁_tendsto)).add tendsto_const_nhds).sub
        (hlim2.comp hu₂_tendsto)).add harc2_zero
    rw [zero_add, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
    rw [hq₁_prim (hu₁_ioo t ht).1 (hu₁_ioo t ht).2.le, hI_arc_prim,
      hq₂_prim (hu₂_ioo t ht).1 (hu₂_ioo t ht).2.le, hσ_prim ht.1 (ht.2.trans_le (min_le_left _ _))]
    ring
  exact tendsto_nhds_unique hσ_lim hcomb_lim

/-- Local anchored-branch holomorphicity of a single `(i, m)` entry of `periodB`. -/
private lemma exists_ball_periodB_entry_anchored {g : ℕ}
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (i m : Fin g) :
    ∃ δ > 0, ball w₀ δ ⊆ U ∧
      ∃ B_im : ℂ → ℂ, DifferentiableOn ℂ B_im (ball w₀ δ) ∧
        ∀ w ∈ ball w₀ δ, ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
          (let Δ_m := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
           let R_in := ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ + Δ_m / 4
           let R_out := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - Δ_m / 4
           ‖r w ⟨2 * m.val + 1, by omega⟩‖ < R_in ∧
           R_out < ‖r w ⟨2 * m.val + 2, by omega⟩‖ ∧
           (∀ x : ℂ, R_in < ‖x‖ → ‖x‖ < R_out →
             anchoredSqrt c r w₀ w x = ε * spiralSqrt (c w) (r w) x)) →
          B_im w = ε * periodB (c w) (r w) i m := by
  have hc₀ : c w₀ ≠ 0 := hc_ne w₀ hw₀
  have hr₀ : IsOrderedModuli (r w₀) := hr_mod w₀ hw₀
  let k₁ : Fin (2 * g + 1) := ⟨2 * m.val + 1, by omega⟩
  let k₂ : Fin (2 * g + 1) := ⟨2 * m.val + 2, by omega⟩
  let k_odd : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k₁] at this
  have hk₂_ne : k₂ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k₂] at this
  have hk₁_slit : r w₀ k₁ ∈ Complex.slitPlane := hr_slit w₀ hw₀ k₁ hk₁_ne
  have hk₂_slit : r w₀ k₂ ∈ Complex.slitPlane := hr_slit w₀ hw₀ k₂ hk₂_ne
  have hR₁_pos : 0 < ‖r w₀ k₁‖ := hr₀.norm_pos_of_ne_zero hk₁_ne
  have hR₂_pos : 0 < ‖r w₀ k₂‖ := hr₀.norm_pos_of_ne_zero hk₂_ne
  let Δ_m : ℝ := ‖r w₀ k₂‖ - ‖r w₀ k₁‖
  have hΔ_pos : 0 < Δ_m := sub_pos.mpr
    (hr₀ (show k₁ < k₂ from Nat.lt_succ_self _))
  let R_in : ℝ := ‖r w₀ k₁‖ + Δ_m / 4
  let R_out : ℝ := ‖r w₀ k₂‖ - Δ_m / 4
  let R_mid : ℝ := midRadius (r w₀) m
  have hR_mid_pos : 0 < R_mid := (norm_nonneg _).trans_lt (midRadius_mem_Ioo hr₀ m).1
  have hR_mid_in : R_in < R_mid := by dsimp [R_in, R_mid, Δ_m]; rw [midRadius_def]; linarith
  have hR_mid_out : R_mid < R_out := by dsimp [R_out, R_mid, Δ_m]; rw [midRadius_def]; linarith
  -- Anchor points `p₁, p₂` on `‖x‖ = R_mid` aligned radially with `r w₀ k₁, r w₀ k₂`.
  let p₁ : ℂ := ((R_mid / ‖r w₀ k₁‖ : ℝ) : ℂ) * r w₀ k₁
  let p₂ : ℂ := ((R_mid / ‖r w₀ k₂‖ : ℝ) : ℂ) * r w₀ k₂
  have hp₁_prop := radial_segment_norm_and_slit hk₁_slit hR_mid_pos
  have hp₂_prop := radial_segment_norm_and_slit hk₂_slit hR_mid_pos
  have hp₁_slit : p₁ ∈ Complex.slitPlane := hp₁_prop.1
  have hp₁_norm : ‖p₁‖ = R_mid := hp₁_prop.2.1
  have hp₂_slit : p₂ ∈ Complex.slitPlane := hp₂_prop.1
  have hp₂_norm : ‖p₂‖ = R_mid := hp₂_prop.2.1
  have h1_lt_mid : ‖r w₀ k₁‖ < R_mid := (midRadius_mem_Ioo hr₀ m).1
  have hmid_lt_2 : R_mid < ‖r w₀ k₂‖ := (midRadius_mem_Ioo hr₀ m).2
  -- Avoidance of other roots along base radial segments `q₁(w₀, u)` and `q₂(w₀, u)`.
  have hq₁_avoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : Fin (2 * g + 1), k ≠ k₁ →
      r w₀ k₁ + (u : ℂ) ^ 2 * (p₁ - r w₀ k₁) ≠ r w₀ k := fun u hu k hne heq ↦ by
    have hu_sq : u ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩
    have halpha : 0 < (1 - u ^ 2) + u ^ 2 * (R_mid / ‖r w₀ k₁‖) := by
      simpa only [mul_one] using convex_gt_left hu_sq zero_lt_one (div_pos hR_mid_pos hR₁_pos)
    have hnorm_q : ‖r w₀ k₁ + (u : ℂ) ^ 2 * (p₁ - r w₀ k₁)‖ =
        (1 - u ^ 2) * ‖r w₀ k₁‖ + u ^ 2 * R_mid := by
      rw [hp₁_prop.2.2 u hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg halpha.le]
      field_simp [hR₁_pos.ne']
    have hnorm_k : (1 - u ^ 2) * ‖r w₀ k₁‖ + u ^ 2 * R_mid = ‖r w₀ k‖ :=
      hnorm_q ▸ congrArg norm heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hr₀ hlt; nlinarith [hu_sq.1, hu_sq.2]
    · have hge := hr₀.monotone (show k₂ ≤ k by
        change 2 * m.val + 2 ≤ k.val; have : 2 * m.val + 1 < k.val := hgt; omega)
      nlinarith [hu_sq.1, hu_sq.2]
  have hq₂_avoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : Fin (2 * g + 1), k ≠ k₂ →
      r w₀ k₂ + (u : ℂ) ^ 2 * (p₂ - r w₀ k₂) ≠ r w₀ k := fun u hu k hne heq ↦ by
    have hu_sq : u ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩
    have halpha : 0 < (1 - u ^ 2) + u ^ 2 * (R_mid / ‖r w₀ k₂‖) := by
      simpa only [mul_one] using convex_gt_left hu_sq zero_lt_one (div_pos hR_mid_pos hR₂_pos)
    have hnorm_q : ‖r w₀ k₂ + (u : ℂ) ^ 2 * (p₂ - r w₀ k₂)‖ =
        (1 - u ^ 2) * ‖r w₀ k₂‖ + u ^ 2 * R_mid := by
      rw [hp₂_prop.2.2 u hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg halpha.le]
      field_simp [hR₂_pos.ne']
    have hnorm_k : (1 - u ^ 2) * ‖r w₀ k₂‖ + u ^ 2 * R_mid = ‖r w₀ k‖ :=
      hnorm_q ▸ congrArg norm heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hr₀.monotone (show k ≤ k₁ by
        change k.val ≤ 2 * m.val + 1; have : k.val < 2 * m.val + 2 := hlt; omega)
      nlinarith [hu_sq.1, hu_sq.2]
    · have := hr₀ hgt; nlinarith [hu_sq.1, hu_sq.2]
  -- Apply `exists_quadraticCap_holomorphic` at both endpoints `k₁` and `k₂`.
  obtain ⟨δ_cap1, hδ_cap1_pos, hsub_cap1, I_cap1, hI_cap1_diff, hI_cap1_lim⟩ :=
    exists_quadraticCap_holomorphic hU hc hc_ne hr hr_mod hw₀ m k₁ p₁
      (hp₁_norm.symm ▸ hR_mid_in) (hp₁_norm.symm ▸ hR_mid_out) hq₁_avoid i
  obtain ⟨δ_cap2, hδ_cap2_pos, hsub_cap2, I_cap2, hI_cap2_diff, hI_cap2_lim⟩ :=
    exists_quadraticCap_holomorphic hU hc hc_ne hr hr_mod hw₀ m k₂ p₂
      (hp₂_norm.symm ▸ hR_mid_in) (hp₂_norm.symm ▸ hR_mid_out) hq₂_avoid i
  -- Smooth arc `γ_arc` on `‖x‖ = R_mid` in `Complex.slitPlane` joining `p₁` to `p₂`.
  let θ₁ : ℝ := Complex.arg (r w₀ k₁)
  let θ₂ : ℝ := Complex.arg (r w₀ k₂)
  have hθ₁_ioo : θ₁ ∈ Ioo (-Real.pi) Real.pi := arg_mem_Ioo_of_slitPlane hk₁_slit
  have hθ₂_ioo : θ₂ ∈ Ioo (-Real.pi) Real.pi := arg_mem_Ioo_of_slitPlane hk₂_slit
  let γ_arc : ℝ → ℂ := fun t ↦
    (R_mid : ℂ) * Complex.exp (Complex.I * (((1 - t) * θ₁ + t * θ₂ : ℝ) : ℂ))
  let γ_arc' : ℝ → ℂ := fun t ↦ Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ) * γ_arc t
  have hγ_arc_deriv : ∀ t : ℝ, HasDerivAt γ_arc (γ_arc' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * θ₁ + s * θ₂) (θ₂ - θ₁) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const θ₁
      simpa [sub_eq_add_neg, add_comm] using h1.fun_add ((hasDerivAt_id t).mul_const θ₂)
    exact (((hlin.ofReal_comp.const_mul Complex.I).cexp).const_mul (R_mid : ℂ)).congr_deriv
      (by dsimp only [γ_arc', γ_arc]; ring)
  have hγ_arc_0 : γ_arc 0 = p₁ := by
    dsimp only [γ_arc, p₁, θ₁]; simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [mul_comm Complex.I]
    conv_lhs => rw [← div_mul_cancel₀ R_mid hR₁_pos.ne']
    rw [Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  have hγ_arc_1 : γ_arc 1 = p₂ := by
    dsimp only [γ_arc, p₂, θ₂]; simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [mul_comm Complex.I]
    conv_lhs => rw [← div_mul_cancel₀ R_mid hR₂_pos.ne']
    rw [Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  have hγ_arc_norm : ∀ t : ℝ, ‖γ_arc t‖ = R_mid := fun t ↦ by
    dsimp only [γ_arc]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hR_mid_pos.le]
  have hγ_arc_slit : ∀ t ∈ Icc (0 : ℝ) 1, γ_arc t ∈ Complex.slitPlane := fun t ht ↦
    mem_slitPlane_of_positive_mul
      (exp_I_mem_slitPlane_of_Ioo ⟨convex_gt_left ht hθ₁_ioo.1 hθ₂_ioo.1,
        convex_lt_right ht hθ₁_ioo.2 hθ₂_ioo.2⟩) hR_mid_pos
  -- Tube neighborhoods keeping `q₁ w u` and `q₂ w u` in `Complex.slitPlane` for `u ∈ [0, 1]`.
  obtain ⟨ε_s1, hε_s1_pos, htube1⟩ := exists_quadraticCap_slit_tube (r w₀ k₁) p₁ fun u hu ↦ by
    rw [hp₁_prop.2.2 u hu]
    refine mem_slitPlane_of_positive_mul hk₁_slit ?_
    have hr1 : 1 < R_mid / ‖r w₀ k₁‖ :=
      (one_lt_div hR₁_pos).mpr (by dsimp [R_mid]; rw [midRadius_def]; linarith)
    nlinarith [hu.1, hu.2]
  obtain ⟨ε_s2, hε_s2_pos, htube2⟩ := exists_quadraticCap_slit_tube (r w₀ k₂) p₂ fun u hu ↦ by
    rw [hp₂_prop.2.2 u hu]
    refine mem_slitPlane_of_positive_mul hk₂_slit ?_
    have h := convex_gt_left ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩ zero_lt_one
      (div_pos hR_mid_pos hR₂_pos)
    linarith
  -- Positivity of `Re (conj (r w k₁) * (p₁ - r w k₁))` near `w₀`.
  have hre_pos0 : 0 < (conj (r w₀ k₁) * (p₁ - r w₀ k₁)).re := by
    have hp_sub : p₁ - r w₀ k₁ = ((R_mid / ‖r w₀ k₁‖ - 1 : ℝ) : ℂ) * r w₀ k₁ := by
      dsimp only [p₁]; push_cast; ring
    rw [hp_sub, show conj (r w₀ k₁) * (((R_mid / ‖r w₀ k₁‖ - 1 : ℝ) : ℂ) * r w₀ k₁) =
        ((R_mid / ‖r w₀ k₁‖ - 1 : ℝ) : ℂ) * (r w₀ k₁ * conj (r w₀ k₁)) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hgt1 : 1 < R_mid / ‖r w₀ k₁‖ :=
      (one_lt_div hR₁_pos).mpr (by dsimp [R_mid]; rw [midRadius_def]; linarith)
    exact mul_pos (sub_pos.mpr hgt1) (sq_pos_of_pos hR₁_pos)
  have hev_re1 : {w : ℂ | 0 < (conj (r w k₁) * (p₁ - r w k₁)).re} ∈ 𝓝 w₀ := by
    have hr1_at : ContinuousAt (fun w ↦ r w k₁) w₀ :=
      ((hr k₁).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
    have hcont_re : ContinuousAt (fun w ↦ (conj (r w k₁) * (p₁ - r w k₁)).re) w₀ :=
      Complex.continuous_re.continuousAt.comp
        ((Complex.conjCLE.continuous.continuousAt.comp hr1_at).mul
          (continuousAt_const.sub hr1_at))
    exact hcont_re.eventually (isOpen_Ioi.mem_nhds hre_pos0)
  let η_B : ℝ := min (Δ_m / 8) (min ε_s1 ε_s2)
  have hη_B_pos : 0 < η_B := lt_min (by positivity) (lt_min hε_s1_pos hε_s2_pos)
  have hev_all :
      (ball w₀ δ_cap1 ∩ ball w₀ δ_cap2) ∩
      (U ∩ {w | ‖c w - c w₀‖ < ‖c w₀‖ / 2}) ∩
      ({w | 0 < (conj (r w k₁) * (p₁ - r w k₁)).re} ∩
        ⋂ k : Fin (2 * g + 1), {w | ‖r w k - r w₀ k‖ < η_B}) ∈ 𝓝 w₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
        (ball_mem_nhds w₀ hδ_cap1_pos) (ball_mem_nhds w₀ hδ_cap2_pos))
      (Filter.inter_mem (hU.mem_nhds hw₀) ?_)) (Filter.inter_mem hev_re1 ?_)
    · have hc_at := (hc.continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      exact Filter.mem_of_superset (hc_at (ball_mem_nhds _ (half_pos (norm_pos_iff.mpr hc₀))))
        fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
    · refine Filter.iInter_mem.mpr fun k ↦ ?_
      have hr_at := ((hr k).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      exact Filter.mem_of_superset (hr_at (ball_mem_nhds _ hη_B_pos))
        fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨δ, hδ_pos, hball_all⟩ := Metric.mem_nhds_iff.mp hev_all
  let V : Set ℂ := ball w₀ δ
  have hV_cap1 : V ⊆ ball w₀ δ_cap1 := fun w hw ↦ (hball_all hw).1.1.1
  have hV_cap2 : V ⊆ ball w₀ δ_cap2 := fun w hw ↦ (hball_all hw).1.1.2
  have hV_U : V ⊆ U := fun w hw ↦ (hball_all hw).1.2.1
  have hV_c : ∀ w ∈ V, ‖c w - c w₀‖ < ‖c w₀‖ / 2 := fun w hw ↦ (hball_all hw).1.2.2
  have hV_re1 : ∀ w ∈ V, 0 < (conj (r w k₁) * (p₁ - r w k₁)).re := fun w hw ↦ (hball_all hw).2.1
  have hV_r : ∀ w ∈ V, ∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < η_B :=
    fun w hw k ↦ Set.mem_iInter.mp (hball_all hw).2.2 k
  -- Holomorphic bridge integral `I_arc w` along `γ_arc` inside `(R_in, R_out)`.
  let I_arc : ℂ → ℂ := fun w ↦
    ∫ t in (0 : ℝ)..1, γ_arc' t * ((γ_arc t) ^ i.val / anchoredSqrt c r w₀ w (γ_arc t))
  have hI_arc_diff : DifferentiableOn ℂ I_arc V :=
    differentiableOn_collarCurveIntegral_anchoredSqrt hc hc₀ hr hr₀ i m
      isOpen_ball hV_U (fun w hw ↦ hc_ne w (hV_U hw))
      (fun w hw ↦ (hV_c w hw).trans (half_lt_self (norm_pos_iff.mpr hc₀)))
      (fun w hw k ↦ (hV_r w hw k).trans_le (min_le_left _ _))
      (by dsimp [γ_arc]; fun_prop : Continuous γ_arc).continuousOn
      (by dsimp [γ_arc', γ_arc]; fun_prop : Continuous γ_arc').continuousOn
      (fun t _ ↦ by rw [hγ_arc_norm t]; exact ⟨hR_mid_in, hR_mid_out⟩)
  let B_im : ℂ → ℂ := fun w ↦ -2 * (I_cap1 w + I_arc w - I_cap2 w)
  have hB_im_diff : DifferentiableOn ℂ B_im V :=
    (differentiableOn_const (-2 : ℂ)).mul
      (((hI_cap1_diff.mono hV_cap1).add hI_arc_diff).sub (hI_cap2_diff.mono hV_cap2))
  refine ⟨δ, hδ_pos, hV_U, B_im, hB_im_diff, fun w hw ε hε_pm hcol_w ↦ ?_⟩
  have hcw : c w ≠ 0 := hc_ne w (hV_U hw)
  have hrw : IsOrderedModuli (r w) := hr_mod w (hV_U hw)
  have hε_inv : ε⁻¹ = ε := by rcases hε_pm with rfl | rfl <;> norm_num
  have hRw12 : ‖r w k₁‖ < ‖r w k₂‖ := hrw (show k₁ < k₂ from Nat.lt_succ_self _)
  -- Norm bounds for `q₁ u` and `q₂ u` on `u ∈ (0, 1]`.
  let q₁ : ℝ → ℂ := fun u ↦ r w k₁ + (u : ℂ) ^ 2 * (p₁ - r w k₁)
  let q₂ : ℝ → ℂ := fun u ↦ r w k₂ + (u : ℂ) ^ 2 * (p₂ - r w k₂)
  have hq₁_norm : ∀ u ∈ Ioc (0 : ℝ) 1, ‖r w k₁‖ < ‖q₁ u‖ ∧ ‖q₁ u‖ < ‖r w k₂‖ := fun u hu ↦ by
    have hu_sq_mem : u ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩
    have hsq_gt : ‖r w k₁‖ ^ 2 < ‖q₁ u‖ ^ 2 := by
      have hexp := norm_sq_quadraticCap (r w k₁) p₁ u
      have hre := hV_re1 w hw
      nlinarith [sq_pos_of_pos hu.1, pow_nonneg hu.1.le 4, sq_nonneg ‖p₁ - r w k₁‖]
    have hlo : ‖r w k₁‖ < ‖q₁ u‖ := by nlinarith [norm_nonneg (r w k₁), norm_nonneg (q₁ u)]
    have hhi : ‖q₁ u‖ < ‖r w k₂‖ := by
      have hconv : q₁ u = ((1 - u ^ 2 : ℝ) : ℂ) * r w k₁ + ((u ^ 2 : ℝ) : ℂ) * p₁ := by
        dsimp only [q₁]; push_cast; ring
      have htri : ‖q₁ u‖ ≤ (1 - u ^ 2) * ‖r w k₁‖ + u ^ 2 * R_mid := by
        have h := norm_add_le (((1 - u ^ 2 : ℝ) : ℂ) * r w k₁) (((u ^ 2 : ℝ) : ℂ) * p₁)
        rw [← hconv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hu_sq_mem.2),
          Real.norm_of_nonneg hu_sq_mem.1, hp₁_norm] at h
        exact h
      exact htri.trans_lt (convex_lt_right hu_sq_mem hRw12 (hR_mid_out.trans hcol_w.2.1))
    exact ⟨hlo, hhi⟩
  have hq₂_norm : ∀ u ∈ Ioc (0 : ℝ) 1, ‖r w k₁‖ < ‖q₂ u‖ ∧ ‖q₂ u‖ < ‖r w k₂‖ := fun u hu ↦ by
    have hu_sq_mem : u ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩
    have hconv : q₂ u = ((1 - u ^ 2 : ℝ) : ℂ) * r w k₂ + ((u ^ 2 : ℝ) : ℂ) * p₂ := by
      dsimp only [q₂]; push_cast; ring
    have hhi : ‖q₂ u‖ < ‖r w k₂‖ := by
      have htri : ‖q₂ u‖ ≤ (1 - u ^ 2) * ‖r w k₂‖ + u ^ 2 * R_mid := by
        have h := norm_add_le (((1 - u ^ 2 : ℝ) : ℂ) * r w k₂) (((u ^ 2 : ℝ) : ℂ) * p₂)
        rw [← hconv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hu_sq_mem.2),
          Real.norm_of_nonneg hu_sq_mem.1, hp₂_norm] at h
        exact h
      have hmid_lt2 : R_mid < ‖r w k₂‖ := hR_mid_out.trans hcol_w.2.1
      nlinarith [sq_pos_of_pos hu.1]
    have hlo : ‖r w k₁‖ < ‖q₂ u‖ := by
      have hq20 : ‖r w₀ k₂ + (u : ℂ) ^ 2 * (p₂ - r w₀ k₂)‖ =
          (1 - u ^ 2) * ‖r w₀ k₂‖ + u ^ 2 * R_mid := by
        have hfac := hp₂_prop.2.2 u ⟨hu.1.le, hu.2⟩
        have halpha : 0 < (1 - u ^ 2) + u ^ 2 * (R_mid / ‖r w₀ k₂‖) := by
          have h := convex_gt_left hu_sq_mem zero_lt_one (div_pos hR_mid_pos hR₂_pos); linarith
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg halpha.le]
        field_simp [hR₂_pos.ne']
      have hdiff_q : ‖q₂ u - (r w₀ k₂ + (u : ℂ) ^ 2 * (p₂ - r w₀ k₂))‖ ≤ ‖r w k₂ - r w₀ k₂‖ := by
        have heq : q₂ u - (r w₀ k₂ + (u : ℂ) ^ 2 * (p₂ - r w₀ k₂)) =
            ((1 - u ^ 2 : ℝ) : ℂ) * (r w k₂ - r w₀ k₂) := by
          dsimp only [q₂]; push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu_sq_mem.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu_sq_mem.1])
      have hrev := norm_sub_norm_le (r w₀ k₂ + (u : ℂ) ^ 2 * (p₂ - r w₀ k₂)) (q₂ u)
      rw [norm_sub_rev] at hrev
      have hr2_sm : ‖r w k₂ - r w₀ k₂‖ < Δ_m / 8 := (hV_r w hw k₂).trans_le (min_le_left _ _)
      have hmid_ge : R_mid ≤ (1 - u ^ 2) * ‖r w₀ k₂‖ + u ^ 2 * R_mid := by
        have hlt2 : R_mid < ‖r w₀ k₂‖ := by dsimp [R_mid]; rw [midRadius_def]; linarith
        nlinarith [hu_sq_mem.1, hu_sq_mem.2]
      have h1_lt_in : ‖r w k₁‖ < R_in := hcol_w.1
      have hR_mid_eq : R_mid = (‖r w₀ k₁‖ + ‖r w₀ k₂‖) / 2 := midRadius_def (r w₀) m
      dsimp only [R_in, Δ_m] at h1_lt_in hr2_sm ⊢
      linarith
    exact ⟨hlo, hhi⟩
  -- Apply `hI_cap1_lim`, `hI_cap2_lim`, and express `I_arc w` in terms of `spiralSqrt`.
  have hlim1 := hI_cap1_lim w (hV_cap1 hw) ε hε_pm
    (hcol_w.2.2 p₁ (hp₁_norm.symm ▸ hR_mid_in) (hp₁_norm.symm ▸ hR_mid_out))
    (fun u hu ↦ notMem_spiralBranchCuts_of_norm_mem_Ioo hrw m (hq₁_norm u hu))
  have hlim2 := hI_cap2_lim w (hV_cap2 hw) ε hε_pm
    (hcol_w.2.2 p₂ (hp₂_norm.symm ▸ hR_mid_in) (hp₂_norm.symm ▸ hR_mid_out))
    (fun u hu ↦ notMem_spiralBranchCuts_of_norm_mem_Ioo hrw m (hq₂_norm u hu))
  have hI_arc_sp : ε * I_arc w =
      ∫ t in (0 : ℝ)..1,
        (γ_arc t) ^ i.val / spiralSqrt (c w) (r w) (γ_arc t) * γ_arc' t := by
    dsimp only [I_arc]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hanc := hcol_w.2.2 (γ_arc t)
      ((hγ_arc_norm t).symm ▸ hR_mid_in) ((hγ_arc_norm t).symm ▸ hR_mid_out)
    rw [hanc, div_mul_eq_div_div_swap, div_eq_mul_inv, hε_inv]
    have hε2 : ε * ε = 1 := by rcases hε_pm with rfl | rfl <;> norm_num
    linear_combination ((γ_arc' t) * ((γ_arc t) ^ i.val / spiralSqrt (c w) (r w) (γ_arc t))) * hε2
  -- Deform `σ[t..1-t]` via `periodB_contour_eq_of_caps` on the slit-annulus `(‖r w k₁‖, ‖r w k₂‖)`.
  have hq₁_slit : ∀ u ∈ Icc (0 : ℝ) 1, q₁ u ∈ Complex.slitPlane := fun u hu ↦
    htube1 (r w k₁) ((hV_r w hw k₁).trans_le ((min_le_right _ _).trans (min_le_left _ _))) u hu
  have hq₂_slit : ∀ u ∈ Icc (0 : ℝ) 1, q₂ u ∈ Complex.slitPlane := fun u hu ↦
    htube2 (r w k₂) ((hV_r w hw k₂).trans_le ((min_le_right _ _).trans (min_le_right _ _))) u hu
  have hperiod_eq := periodB_contour_eq_of_caps hcw hrw i m
    (hcol_w.1.trans hR_mid_in) (hR_mid_out.trans hcol_w.2.1) hp₁_norm hp₂_norm
    (hr_slit w (hV_U hw) k₁ hk₁_ne) (hr_slit w (hV_U hw) k₂ hk₂_ne)
    hq₁_slit hq₂_slit hq₁_norm hq₂_norm (hV_re1 w hw)
    hγ_arc_deriv (by dsimp [γ_arc', γ_arc]; fun_prop : Continuous γ_arc').continuousOn
    hγ_arc_slit hγ_arc_norm hγ_arc_0 hγ_arc_1 hlim1 hlim2
  rw [← hI_arc_sp] at hperiod_eq
  rw [periodB_apply]
  dsimp only [B_im]
  rw [hperiod_eq]
  have hε2 : ε * ε = 1 := by rcases hε_pm with rfl | rfl <;> norm_num
  linear_combination (-2 * (I_cap1 w + I_arc w - I_cap2 w)) * hε2.symm

/-- Local anchored-branch holomorphicity of the full `B`-period matrix: near any `w₀ ∈ U`, there
is a ball `ball w₀ δ ⊆ U` and a holomorphic matrix-valued function `B_loc : ℂ → Matrix (Fin g)
(Fin g) ℂ` such that `B_loc w = ε(w) • periodB (c w) (r w)` for every `w ∈ ball w₀ δ` with the
exact uniform collar sign `ε(w) ∈ {1, -1}` (and `ε(w) = 1` when `c w₀ ∈ Complex.slitPlane`). -/
theorem exists_ball_periodB_anchored {g : ℕ}
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    ∃ δ > 0, ball w₀ δ ⊆ U ∧
      ∃ B_loc : ℂ → Matrix (Fin g) (Fin g) ℂ,
        DifferentiableOn ℂ B_loc (ball w₀ δ) ∧
        ∀ w ∈ ball w₀ δ, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
          (c w₀ ∈ Complex.slitPlane → ε = 1) ∧
          B_loc w = ε • periodB (c w) (r w) ∧
          (∀ m : Fin g,
            let Δ_m := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
            let R_in := ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ + Δ_m / 4
            let R_out := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - Δ_m / 4
            ∀ x : ℂ, R_in < ‖x‖ → ‖x‖ < R_out →
              anchoredSqrt c r w₀ w x = ε * spiralSqrt (c w) (r w) x) := by
  classical
  by_cases hg0 : g = 0
  · subst hg0
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
    refine ⟨δ, hδ_pos, hδ_sub, fun _ ↦ 0, differentiableOn_const 0, fun w _ ↦
      ⟨1, Or.inl rfl, fun _ ↦ rfl, by ext i; exact Fin.elim0 i, fun m ↦ Fin.elim0 m⟩⟩
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    obtain ⟨δ_col, hδ_col_pos, hcol_sub, hcol_sign⟩ :=
      exists_anchoredSqrt_collar_and_sign hg1 hU hc hc_ne hr hr_mod hr_slit hw₀
    choose δ_e hδ_e_pos _ B_e hB_e_diff hB_e_eq using fun p : Fin g × Fin g ↦
      exists_ball_periodB_entry_anchored hU hc hc_ne hr hr_mod hr_slit hw₀ p.1 p.2
    let hpair_ne : (Finset.univ : Finset (Fin g × Fin g)).Nonempty :=
      ⟨(⟨0, hg1⟩, ⟨0, hg1⟩), Finset.mem_univ _⟩
    let δ_entries : ℝ := Finset.univ.inf' hpair_ne δ_e
    have hδ_entries_pos : 0 < δ_entries := (Finset.lt_inf'_iff hpair_ne).mpr fun p _ ↦ hδ_e_pos p
    let δ : ℝ := min δ_col δ_entries
    have hδ_pos : 0 < δ := lt_min hδ_col_pos hδ_entries_pos
    have hsub_col : ball w₀ δ ⊆ ball w₀ δ_col := Metric.ball_subset_ball (min_le_left _ _)
    have hsub_U : ball w₀ δ ⊆ U := hsub_col.trans hcol_sub
    have hsub_e : ∀ p : Fin g × Fin g, ball w₀ δ ⊆ ball w₀ (δ_e p) := fun p ↦
      Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le δ_e (Finset.mem_univ p)))
    let B_loc : ℂ → Matrix (Fin g) (Fin g) ℂ := fun w ↦ Matrix.of fun i m ↦ B_e (i, m) w
    have hB_loc_diff : DifferentiableOn ℂ B_loc (ball w₀ δ) := fun w hw ↦ by
      have hda : DifferentiableAt ℂ B_loc w := by
        change DifferentiableAt ℂ (fun z : ℂ ↦ fun i m ↦ B_e (i, m) z) w
        rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro m
        exact ((hB_e_diff (i, m)).mono (hsub_e (i, m)) w hw).differentiableAt
          (isOpen_ball.mem_nhds hw)
      exact hda.differentiableWithinAt
    refine ⟨δ, hδ_pos, hsub_U, B_loc, hB_loc_diff, fun w hw ↦ ?_⟩
    obtain ⟨_, ε, hε_pm, hε_slit, hε_col⟩ := hcol_sign w (hsub_col hw)
    refine ⟨ε, hε_pm, hε_slit, ?_, fun m ↦ (hε_col m).2.2⟩
    ext i m
    simp only [B_loc, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hB_e_eq (i, m) w (hsub_e (i, m) hw) ε hε_pm (hε_col m)

/-- Complex differentiability of the canonical hyperelliptic $B$-period matrix `periodB` along a
holomorphic family `(c w, r w)` on an open set `U ⊆ ℂ` when `c w ∈ Complex.slitPlane`,
`IsOrderedModuli (r w)`, and all non-initial branch points `r w k` (`k ≠ 0`) lie in
`Complex.slitPlane`. -/
theorem differentiableOn_periodB {g : ℕ}
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U)
    (hc_slit : ∀ w ∈ U, c w ∈ Complex.slitPlane)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (fun w ↦ periodB (c w) (r w)) U := by
  intro w₀ hw₀
  obtain ⟨δ, hδ_pos, _, B_loc, hB_loc_diff, hB_loc_eq⟩ :=
    exists_ball_periodB_anchored hU hc (fun w hw ↦ Complex.slitPlane_ne_zero (hc_slit w hw))
      hr hr_mod hr_slit hw₀
  have hda : DifferentiableAt ℂ B_loc w₀ :=
    (hB_loc_diff w₀ (Metric.mem_ball_self hδ_pos)).differentiableAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  have heq : (fun w ↦ periodB (c w) (r w)) =ᶠ[𝓝 w₀] B_loc := by
    filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with w hw
    obtain ⟨ε, _, hε_one, hB_eq, _⟩ := hB_loc_eq w hw
    rw [hB_eq, hε_one (hc_slit w₀ hw₀), one_smul]
  exact (hda.congr_of_eventuallyEq heq).differentiableWithinAt

/-! ### 2. Holomorphicity of the normalized period matrix `normalizedPeriodMatrix` -/

/-- Complex differentiability of the normalized hyperelliptic period matrix
`normalizedPeriodMatrix (c w) (r w) = (periodA (c w) (r w))⁻¹ * periodB (c w) (r w)` on an open
set `U ⊆ ℂ` for any nowhere-vanishing holomorphic leading coefficient `c` and ordered-moduli
holomorphic branch points `r` whose non-initial branch points lie in `Complex.slitPlane`.
Because the local branch sign `ε(w) ∈ {1, -1}` cancels between `A_loc = ε • periodA` and
`B_loc = ε • periodB`, no slit-plane restriction on `c` is required. -/
theorem differentiableOn_normalizedPeriodMatrix {g : ℕ}
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (fun w ↦ normalizedPeriodMatrix (c w) (r w)) U := by
  intro w₀ hw₀
  by_cases hg0 : g = 0
  · subst hg0
    have hconst : (fun w ↦ normalizedPeriodMatrix (c w) (r w)) = fun _ ↦ 0 := by
      ext w i; exact Fin.elim0 i
    rw [hconst]; exact (differentiableOn_const 0) w₀ hw₀
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    obtain ⟨δ_A, hδ_A_pos, hsub_A, A_loc, hA_diff, hA_eq⟩ :=
      exists_ball_periodA_anchored hg1 hU hc hc_ne hr hr_mod hr_slit hw₀
    obtain ⟨δ_B, hδ_B_pos, _, B_loc, hB_diff, hB_eq⟩ :=
      exists_ball_periodB_anchored hU hc hc_ne hr hr_mod hr_slit hw₀
    let δ : ℝ := min δ_A δ_B
    have hδ_pos : 0 < δ := lt_min hδ_A_pos hδ_B_pos
    have hA_at : DifferentiableAt ℂ A_loc w₀ :=
      (hA_diff w₀ (Metric.mem_ball_self hδ_A_pos)).differentiableAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_A_pos))
    have hB_at : DifferentiableAt ℂ B_loc w₀ :=
      (hB_diff w₀ (Metric.mem_ball_self hδ_B_pos)).differentiableAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_B_pos))
    have hA0_unit : IsUnit (A_loc w₀).det := by
      obtain ⟨ε₀, hε₀_pm, _, hA0, _⟩ := hA_eq w₀ (Metric.mem_ball_self hδ_A_pos)
      rw [hA0, Matrix.det_smul]
      have hε₀_unit : IsUnit (ε₀ ^ Fintype.card (Fin g)) := by
        rcases hε₀_pm with rfl | rfl
        · simp
        · exact (isUnit_one.neg).pow _
      exact hε₀_unit.mul (isUnit_det_periodA (hc_ne w₀ hw₀) (hr_mod w₀ hw₀))
    have hdet_at : DifferentiableAt ℂ (fun w ↦ (A_loc w).det) w₀ := by
      have hdet_eq : (fun w ↦ (A_loc w).det) = fun w ↦
          ∑ σ : Equiv.Perm (Fin g), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin g, A_loc w (σ i) i := by
        ext w; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet_eq]
      exact DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul
        (DifferentiableAt.fun_finsetProd fun i _ ↦
          differentiableAt_pi.mp (differentiableAt_pi.mp hA_at (σ i)) i)
    have hadj_at : DifferentiableAt ℂ (fun w ↦ (A_loc w).adjugate) w₀ := by
      change DifferentiableAt ℂ (fun w : ℂ ↦ fun i j ↦ (A_loc w).adjugate i j) w₀
      rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
      have hadj_eq : (fun w ↦ (A_loc w).adjugate i j) = fun w ↦
          ∑ σ : Equiv.Perm (Fin g),
            (Equiv.Perm.sign σ : ℂ) *
              ∏ k : Fin g, (Matrix.updateRow (A_loc w) j (Pi.single i (1 : ℂ))) (σ k) k := by
        ext w; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [hadj_eq]
      refine DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul
        (DifferentiableAt.fun_finsetProd fun k _ ↦ ?_)
      by_cases hk : σ k = j
      · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
        exact differentiableAt_pi.mp (differentiableAt_pi.mp hA_at (σ k)) k
    have hinv_at : DifferentiableAt ℂ (fun w ↦ (A_loc w)⁻¹) w₀ := by
      have heq_inv : (fun w ↦ (A_loc w)⁻¹) = fun w ↦ (A_loc w).det⁻¹ • (A_loc w).adjugate := by
        funext w; rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq_inv]
      exact (hdet_at.inv hA0_unit.ne_zero).smul hadj_at
    have hprod_at : DifferentiableAt ℂ (fun w ↦ (A_loc w)⁻¹ * B_loc w) w₀ := by
      change DifferentiableAt ℂ (fun w : ℂ ↦ fun i j ↦ ((A_loc w)⁻¹ * B_loc w) i j) w₀
      rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
      have hm : (fun w ↦ ((A_loc w)⁻¹ * B_loc w) i j) =
          fun w ↦ ∑ k : Fin g, (A_loc w)⁻¹ i k * B_loc w k j := by
        funext w; exact Matrix.mul_apply
      rw [hm]
      exact DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_pi.mp (differentiableAt_pi.mp hinv_at i) k).mul
          (differentiableAt_pi.mp (differentiableAt_pi.mp hB_at k) j)
    let m₀ : Fin g := ⟨0, hg1⟩
    let k₁ : Fin (2 * g + 1) := ⟨2 * m₀.val + 1, by omega⟩
    let k₂ : Fin (2 * g + 1) := ⟨2 * m₀.val + 2, by omega⟩
    let R_mid₀ : ℝ := midRadius (r w₀) m₀
    have hr₀ := hr_mod w₀ hw₀
    have hΔ₀ : 0 < ‖r w₀ k₂‖ - ‖r w₀ k₁‖ :=
      sub_pos.mpr (hr₀ (show k₁ < k₂ from Nat.lt_succ_self _))
    have heq_loc : (fun w ↦ normalizedPeriodMatrix (c w) (r w)) =ᶠ[𝓝 w₀]
        fun w ↦ (A_loc w)⁻¹ * B_loc w := by
      filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with w hw
      have hwA : w ∈ ball w₀ δ_A := Metric.ball_subset_ball (min_le_left _ _) hw
      have hwB : w ∈ ball w₀ δ_B := Metric.ball_subset_ball (min_le_right _ _) hw
      obtain ⟨ε_A, _, _, hAw, hA_col⟩ := hA_eq w hwA
      obtain ⟨ε_B, hεB_pm, _, hBw, hB_col⟩ := hB_eq w hwB
      have hε_eq : ε_A = ε_B := by
        have hR_pos : 0 < R_mid₀ := (norm_nonneg _).trans_lt (midRadius_mem_Ioo hr₀ m₀).1
        have hx_norm : ‖(R_mid₀ : ℂ)‖ = R_mid₀ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        have hR_mid_eq : R_mid₀ = (‖r w₀ k₁‖ + ‖r w₀ k₂‖) / 2 := midRadius_def (r w₀) m₀
        have hx_in : ‖r w₀ k₁‖ + (‖r w₀ k₂‖ - ‖r w₀ k₁‖) / 4 < ‖(R_mid₀ : ℂ)‖ := by
          rw [hx_norm, hR_mid_eq]; linarith [hΔ₀]
        have hx_out : ‖(R_mid₀ : ℂ)‖ < ‖r w₀ k₂‖ - (‖r w₀ k₂‖ - ‖r w₀ k₁‖) / 4 := by
          rw [hx_norm, hR_mid_eq]; linarith [hΔ₀]
        have hA_m := hA_col m₀
        have h1 := hA_m.2.2 (R_mid₀ : ℂ) hx_in hx_out
        have h2 := hB_col m₀ (R_mid₀ : ℂ) hx_in hx_out
        have hsp_ne : spiralSqrt (c w) (r w) (R_mid₀ : ℂ) ≠ 0 :=
          spiralSqrt_ne_zero (hc_ne w (hsub_A hwA)) (hr_mod w (hsub_A hwA))
            (notMem_spiralBranchCuts_of_norm_mem_Ioo (hr_mod w (hsub_A hwA)) m₀
              ⟨hA_m.1.trans hx_in, hx_out.trans hA_m.2.1⟩)
        exact mul_right_cancel₀ hsp_ne (h1.symm.trans h2)
      rw [normalizedPeriodMatrix_def, hAw, hBw, hε_eq]
      have hε_sq : ε_B * ε_B = 1 := by rcases hεB_pm with rfl | rfl <;> norm_num
      have hinv_smul : (ε_B • periodA (c w) (r w))⁻¹ = ε_B • (periodA (c w) (r w))⁻¹ := by
        have hmul_one : (ε_B • (periodA (c w) (r w))⁻¹) * (ε_B • periodA (c w) (r w)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε_sq, one_smul,
            Matrix.nonsing_inv_mul _ (isUnit_det_periodA (hc_ne w (hsub_A hwA))
              (hr_mod w (hsub_A hwA)))]
        exact Matrix.inv_eq_left_inv hmul_one
      rw [hinv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε_sq, one_smul]
    exact (hprod_at.congr_of_eventuallyEq heq_loc).differentiableWithinAt

end PeriodBHolomorphicity

end Hyperelliptic

end
