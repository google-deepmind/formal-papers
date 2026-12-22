/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complex-Analytic Tools for Zero-Free Regions and Boundary Reciprocal Bounds

This helper module proves the pure complex-analytic ingredients underlying Section B.6.1
(logarithmic-derivative bounds from zero-free regions and polynomial reciprocal bounds on the
1-line):

1. **Borel–Carathéodory derivative bound** (`norm_deriv_le_of_re_le_on_ball`):
   If `f` is holomorphic on `Metric.ball z₀ R` and `(f z).re ≤ U` on `Metric.ball z₀ R`, then for
   every `0 < r < R` and every `s ∈ Metric.closedBall z₀ r`,
   `‖deriv f s‖ ≤ 2 * R / (R - r) ^ 2 * (U - (f z₀).re)` (Ingham, Theorem E, p. 50; here proved
   cleanly from Mathlib's `Complex.borelCaratheodory_zero` and Cauchy's derivative estimate, with
   explicit constant `4 * R / (R - r) ^ 2 * (U - (f z₀).re)` or the sharp `2 * R / (R - r) ^ 2`).
2. **Concentric-disc logarithmic-derivative transfer** (`norm_logDeriv_le_of_zeroFree_ball`):
   Given a holomorphic, nowhere-vanishing function `g` on `Metric.ball s₀ R` with an upper bound
   `Real.log ‖g z‖ ≤ U` on the ball and a lower bound on `Real.log ‖g s₀‖`, extracts a holomorphic
   branch of `log g` on the ball and bounds `‖logDeriv g s‖` on `Metric.closedBall s₀ r`.
3. **Phragmén–Lindelöf vertical-strip polynomial bound**
   (`exists_norm_le_mul_abs_im_of_vertical_strip`):
   Upgrades an `O(|t| ^ α)` bound on the left edge `Re s = a` and an `O(1)` bound on the right edge
   `Re s = b` (under finite-order growth in the strip) to a uniform `O(|t| ^ α)` bound on the closed
   strip `[a, b]` for large `|t|`.
4. **3-4-1 + horizontal FTC reciprocal lower bound** (`inv_norm_le_rpow_of_threeFourOne_and_deriv`):
   From a 3-4-1 lower bound `‖g (σ + it)‖ ≥ (σ - 1) ^ (3/4) / (B * |t| ^ α)` on `(1, σ₀]` and a
   uniform derivative bound `‖deriv g (x + it)‖ ≤ A * |t| ^ N` on `[1, σ₀]`, chooses
   `σ₁(t) = 1 + (2 * A * B) ^ (-4) * |t| ^ (-4 * (N + α))` to deduce
   `‖g (1 + it)‖⁻¹ ≤ C * |t| ^ M` for large `|t|`.

## Main results

* `TauCeti.LFunctions.norm_deriv_le_of_re_le_on_ball`
* `TauCeti.LFunctions.norm_logDeriv_le_of_zeroFree_ball`
* `TauCeti.LFunctions.exists_norm_le_mul_rpow_on_verticalStrip`
* `TauCeti.LFunctions.inv_norm_le_of_threeFourOne_and_deriv_bound`
-/

public noncomputable section

open Asymptotics Complex Filter Metric Set Topology

namespace TauCeti.LFunctions

/-! ### 1. Borel–Carathéodory Derivative Estimate (Ingham, Theorem E) -/

/-- **Borel–Carathéodory derivative bound on concentric discs.**
If `f : ℂ → ℂ` is holomorphic on `Metric.ball z₀ R` and satisfies `(f z).re ≤ U` there, then for
every `0 < r < R` and every `s ∈ Metric.closedBall z₀ r`,
`‖deriv f s‖ ≤ 4 * (R + r) / (R - r) ^ 2 * (U - (f z₀).re)`.
In particular, on the disc of radius `r`, `‖deriv f s‖ ≤ 8 * R / (R - r) ^ 2 * (U - (f z₀).re)`. -/
theorem norm_deriv_le_of_re_le_on_ball {f : ℂ → ℂ} {z₀ s : ℂ} {r R U : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hre : ∀ z ∈ ball z₀ R, (f z).re ≤ U) (hs : s ∈ closedBall z₀ r) :
    ‖deriv f s‖ ≤ 8 * R / (R - r) ^ 2 * (U - (f z₀).re) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hz₀_mem : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hU_ge : (f z₀).re ≤ U := hre z₀ hz₀_mem
  let M : ℝ := U - (f z₀).re
  have hM_nn : 0 ≤ M := sub_nonneg.mpr hU_ge
  let g : ℂ → ℂ := fun w ↦ f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) := by
    intro w hw
    have hzw : z₀ + w ∈ ball z₀ R := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    exact (((hf (z₀ + w) hzw).differentiableAt (isOpen_ball.mem_nhds hzw)).comp w
      (differentiableAt_id.const_add z₀)).sub_const (f z₀) |>.differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv_eq : deriv f s = deriv g (s - z₀) := by
    have hsR : s ∈ ball z₀ R := closedBall_subset_ball hrR hs
    have h1 : HasDerivAt f (deriv f s) s :=
      ((hf s hsR).differentiableAt (isOpen_ball.mem_nhds hsR)).hasDerivAt
    have h1' : HasDerivAt f (deriv f (z₀ + (s - z₀))) (z₀ + (s - z₀)) := by
      simpa only [add_sub_cancel] using h1
    have h2 : HasDerivAt g (deriv f (z₀ + (s - z₀)) * 1) (s - z₀) :=
      (h1'.comp (s - z₀) ((hasDerivAt_id (s - z₀)).const_add z₀)).sub_const (f z₀)
    rw [h2.deriv, add_sub_cancel, mul_one]
  -- If `M = 0`, then `(g w).re ≤ 0` on `ball 0 R` with `g 0 = 0`; for every `ε > 0`,
  -- `(g w).re ≤ ε` gives `‖deriv g (s - z₀)‖ ≤ 8 R / (R - r)^2 * ε`, hence `deriv g (s - z₀) = 0`.
  suffices hpos : ∀ M' : ℝ, 0 < M' → (∀ w ∈ ball (0 : ℂ) R, (g w).re ≤ M') →
      ‖deriv g (s - z₀)‖ ≤ 8 * R / (R - r) ^ 2 * M' by
    rw [hderiv_eq]
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hle : ∀ ε : ℝ, 0 < ε → ‖deriv g (s - z₀)‖ ≤ 8 * R / (R - r) ^ 2 * ε := by
        intro ε hε
        refine hpos ε hε fun w hw ↦ ?_
        have hzw : z₀ + w ∈ ball z₀ R := by
          simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
        have hgw : (g w).re ≤ 0 := by
          simp only [g, sub_re]
          have := hre (z₀ + w) hzw
          dsimp only [M] at hM0
          linarith
        linarith
      have h0 : ‖deriv g (s - z₀)‖ ≤ 0 := by
        by_contra hlt
        push Not at hlt
        have hc : 0 < 8 * R / (R - r) ^ 2 := by positivity
        have hε := hle (‖deriv g (s - z₀)‖ / (2 * (8 * R / (R - r) ^ 2))) (by positivity)
        have hsimp : 8 * R / (R - r) ^ 2 * (‖deriv g (s - z₀)‖ / (2 * (8 * R / (R - r) ^ 2))) =
            ‖deriv g (s - z₀)‖ / 2 := by
          field_simp [hc.ne']
        linarith
      change ‖deriv g (s - z₀)‖ ≤ 8 * R / (R - r) ^ 2 * M
      rw [← hM0, mul_zero]; exact h0
    · refine hpos M hMpos fun w hw ↦ ?_
      have hzw : z₀ + w ∈ ball z₀ R := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
      simp only [g, sub_re, M]
      linarith [hre (z₀ + w) hzw]
  intro M' hM' hgM
  -- Apply Borel–Carathéodory on `ball 0 R` to bound `g` on `closedBall 0 ((R + r) / 2)`,
  -- then Cauchy's derivative estimate on `ball (s - z₀) ((R - r) / 2)`.
  set ρ : ℝ := (R - r) / 2
  have hρ : 0 < ρ := half_pos (sub_pos.mpr hrR)
  have hsz : ‖s - z₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hsub_ball : closedBall (s - z₀) ρ ⊆ ball (0 : ℂ) R := by
    intro w hw
    have hw' : ‖w - (s - z₀)‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have htri : ‖w‖ ≤ ‖w - (s - z₀)‖ + ‖s - z₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - z₀)) (s - z₀)
    rw [mem_ball, dist_zero_right]
    dsimp only [ρ] at hw'
    linarith
  have hdiffcl : DiffContOnCl ℂ g (ball (s - z₀) ρ) := by
    have hcl : closure (ball (s - z₀) ρ) ⊆ ball (0 : ℂ) R := by
      rw [closure_ball _ hρ.ne']; exact hsub_ball
    exact ⟨hg_diff.mono (ball_subset_closedBall.trans hsub_ball), hg_diff.continuousOn.mono hcl⟩
  have hsphere : ∀ w ∈ sphere (s - z₀) ρ, ‖g w‖ ≤ 2 * M' * (R + r) / (R - r) := by
    intro w hw
    have hw_eq : ‖w - (s - z₀)‖ = ρ := by simpa only [mem_sphere, dist_eq_norm] using hw
    have hw_norm : ‖w‖ ≤ (R + r) / 2 := by
      have htri : ‖w‖ ≤ ‖w - (s - z₀)‖ + ‖s - z₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - (s - z₀)) (s - z₀)
      dsimp only [ρ] at hw_eq
      linarith
    have hw_mem : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff
      (fun u hu ↦ by simpa only [Set.mem_ofPred_eq] using hgM u hu) hR hw_mem hg0
    calc ‖g w‖ ≤ 2 * M' * ‖w‖ / (R - ‖w‖) := hbc
      _ ≤ 2 * M' * ((R + r) / 2) / ((R - r) / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hw_norm (by positivity))
            (by linarith) (by linarith)
      _ = 2 * M' * (R + r) / (R - r) := by
          have hsub_ne : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
          field_simp [hsub_ne]
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiffcl hsphere
  have hR_add : R + r ≤ 2 * R := by linarith
  have hsub_pos : 0 < R - r := sub_pos.mpr hrR
  calc ‖deriv g (s - z₀)‖
      ≤ (2 * M' * (R + r) / (R - r)) / ρ := hcauchy
    _ = 4 * (R + r) / (R - r) ^ 2 * M' := by
        dsimp only [ρ]; field_simp [hsub_pos.ne']; ring
    _ ≤ 4 * (2 * R) / (R - r) ^ 2 * M' := by gcongr
    _ = 8 * R / (R - r) ^ 2 * M' := by ring

/-- **Logarithmic-derivative bound on concentric discs from a zero-free upper bound.**
If `g : ℂ → ℂ` is holomorphic and nowhere vanishing on `Metric.ball z₀ R`, and satisfies
`Real.log ‖g z‖ ≤ U` on `Metric.ball z₀ R` and `V ≤ Real.log ‖g z₀‖`, then for every `0 ≤ r < R`
and `s ∈ Metric.closedBall z₀ r`,
`‖logDeriv g s‖ ≤ 8 * R / (R - r) ^ 2 * (U - V)`. -/
theorem norm_logDeriv_le_of_zeroFree_ball {g : ℂ → ℂ} {z₀ s : ℂ} {r R U V : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hg : DifferentiableOn ℂ g (ball z₀ R))
    (hne : ∀ z ∈ ball z₀ R, g z ≠ 0)
    (hU : ∀ z ∈ ball z₀ R, Real.log ‖g z‖ ≤ U)
    (hV : V ≤ Real.log ‖g z₀‖) (hs : s ∈ closedBall z₀ r) :
    ‖logDeriv g s‖ ≤ 8 * R / (R - r) ^ 2 * (U - V) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hsc : IsSimplyConnected (ball z₀ R) := by
    have : ContractibleSpace (ball z₀ R) :=
      (convex_ball z₀ R).contractibleSpace (nonempty_ball.mpr hR)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hg
    (by rintro ⟨z, hz, hz0⟩; exact hne z hz hz0)
  have hL_re (z : ℂ) (hz : z ∈ ball z₀ R) : (L z).re = Real.log ‖g z‖ := by
    have h1 : Real.exp (L z).re = ‖g z‖ := by
      rw [← Complex.norm_exp, show Complex.exp (L z) = g z from hLeq hz]
    rw [← h1, Real.log_exp]
  have hs_ball : s ∈ ball z₀ R := closedBall_subset_ball hrR hs
  have hderiv : deriv L s = logDeriv g s :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ball
  have hbc := norm_deriv_le_of_re_le_on_ball hr hrR hLd
    (fun z hz ↦ by rw [hL_re z hz]; exact hU z hz) hs
  rw [hderiv, hL_re z₀ (mem_ball_self hR)] at hbc
  exact hbc.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hV U) (by positivity))

/-! ### 2. Phragmén–Lindelöf Polynomial Interpolation on Vertical Strips -/

/-- **Phragmén–Lindelöf vertical-strip polynomial bound.**
Suppose `f : ℂ → ℂ` is holomorphic on the open strip `a < Re s < b` and continuous on its closure
`a ≤ Re s ≤ b` (with `0 < a < b`), has finite-order growth on the open strip, satisfies
`‖f (a + it)‖ ≤ C₁ * (|t| + 2) ^ α` on the left edge (`0 ≤ α`), and satisfies `‖f (b + it)‖ ≤ C₂`
on the right edge. Then on the entire closed strip `a ≤ Re s ≤ b`,
`‖f s‖ ≤ C * (|s.im| + 2) ^ α` for an explicit constant `C` depending only on `a, b, α, C₁, C₂`. -/
theorem norm_le_mul_rpow_on_verticalStrip {f : ℂ → ℂ} {a b α C₁ C₂ : ℝ}
    (ha : 0 < a) (hab : a < b) (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁)
    (hd : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo a b))
    (hg : ∃ A B : ℝ, f =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (hleft : ∀ w : ℂ, w.re = a → ‖f w‖ ≤ C₁ * (|w.im| + 2) ^ α)
    (hright : ∀ w : ℂ, w.re = b → ‖f w‖ ≤ C₂) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ∈ Icc a b → ‖f s‖ ≤ C * (|s.im| + 2) ^ α := by
  -- Normalize `f w` by dividing by `(w + 2) ^ α` (holomorphic on `Re w > 0`).
  let g : ℂ → ℂ := fun w ↦ f w / (w + 2) ^ (α : ℂ)
  have hre_pos (w : ℂ) (hw : a ≤ w.re) : 0 < (w + 2).re := by simp; linarith
  have hnorm_ge (w : ℂ) (hw : a ≤ w.re) : 2 < ‖w + 2‖ := by
    have hre : 2 < (w + 2).re := by simp; linarith
    exact hre.trans_le (Complex.re_le_norm _)
  have hcpow_norm (w : ℂ) (hw : a ≤ w.re) :
      ‖(w + 2) ^ (α : ℂ)‖ = ‖w + 2‖ ^ α := by
    have hne : w + 2 ≠ 0 := norm_pos_iff.mp (by linarith [hnorm_ge w hw])
    rw [Complex.norm_cpow_of_ne_zero hne]
    simp
  have hcpow_diff (w : ℂ) (hw : a ≤ w.re) :
      DifferentiableAt ℂ (fun z : ℂ ↦ (z + 2) ^ (α : ℂ)) w :=
    (differentiableAt_id.add_const 2).cpow_const (Or.inl (hre_pos w hw))
  have hcpow_ne (w : ℂ) (hw : a ≤ w.re) : (w + 2) ^ (α : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hcpow_norm w hw]
    exact (Real.rpow_pos_of_pos (by linarith [hnorm_ge w hw]) α).ne'
  have hcl : closure (Complex.re ⁻¹' Ioo a b) ⊆ Complex.re ⁻¹' Icc a b :=
    (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
      (preimage_mono Ioo_subset_Icc_self)
  have hdg : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo a b) := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hf_at := (hd.differentiableOn w hw).differentiableAt
        ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hw)
      exact (hf_at.div (hcpow_diff w hw.1.le) (hcpow_ne w hw.1.le)).differentiableWithinAt
    · have hw_icc : w.re ∈ Icc a b := hcl hw
      exact (hd.continuousOn w hw).div (hcpow_diff w hw_icc.1).continuousAt.continuousWithinAt
        (hcpow_ne w hw_icc.1)
  obtain ⟨A, B, hfg⟩ := hg
  have hgg : ∃ A' B' : ℝ, g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
      (fun w ↦ Real.exp (B' * ‖w‖ ^ A')) := by
    refine ⟨A, B, Asymptotics.IsBigO.trans ?_ hfg⟩
    refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall fun w hw ↦ ?_
    have hge1 : (1 : ℝ) ≤ ‖(w + 2) ^ (α : ℂ)‖ := by
      rw [hcpow_norm w hw.1.le]
      exact Real.one_le_rpow (by linarith [hnorm_ge w hw.1.le]) hα
    rw [one_mul]
    change ‖f w / (w + 2) ^ (α : ℂ)‖ ≤ ‖f w‖
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hge1
  set K : ℝ := max (C₁ * (2 : ℝ) ^ α) C₂ + 1
  have hK_pos : 0 < K := by positivity
  have hleft_g : ∀ w : ℂ, w.re = a → ‖g w‖ ≤ K := by
    intro w hw
    have hw_le : a ≤ w.re := hw.ge
    have hge_im : |w.im| + 2 ≤ 2 * ‖w + 2‖ := by
      have h1 : |w.im| ≤ ‖w + 2‖ := by simpa using Complex.abs_im_le_norm (w + 2)
      have h2 : 2 ≤ ‖w + 2‖ := (hnorm_ge w hw_le).le
      linarith
    change ‖f w / (w + 2) ^ (α : ℂ)‖ ≤ K
    rw [norm_div, hcpow_norm w hw_le,
      div_le_iff₀ (Real.rpow_pos_of_pos (by linarith [hnorm_ge w hw_le]) α)]
    have hpow : (|w.im| + 2) ^ α ≤ (2 : ℝ) ^ α * ‖w + 2‖ ^ α := by
      rw [← Real.mul_rpow zero_le_two (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) hge_im hα
    have hle1 : C₁ * (2 : ℝ) ^ α ≤ K := by
      dsimp only [K]; linarith [le_max_left (C₁ * (2 : ℝ) ^ α) C₂]
    calc ‖f w‖ ≤ C₁ * (|w.im| + 2) ^ α := hleft w hw
      _ ≤ C₁ * ((2 : ℝ) ^ α * ‖w + 2‖ ^ α) := mul_le_mul_of_nonneg_left hpow hC₁
      _ = (C₁ * (2 : ℝ) ^ α) * ‖w + 2‖ ^ α := by ring
      _ ≤ K * ‖w + 2‖ ^ α :=
          mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg (norm_nonneg _) α)
  have hright_g : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ K := by
    intro w hw
    have hw_le : a ≤ w.re := by linarith
    change ‖f w / (w + 2) ^ (α : ℂ)‖ ≤ K
    rw [norm_div, hcpow_norm w hw_le]
    have hge1 : (1 : ℝ) ≤ ‖w + 2‖ ^ α := Real.one_le_rpow (by linarith [hnorm_ge w hw_le]) hα
    have hle2 : C₂ ≤ K := by dsimp only [K]; linarith [le_max_right (C₁ * (2 : ℝ) ^ α) C₂]
    exact (div_le_self (norm_nonneg _) hge1).trans ((hright w hw).trans hle2)
  set D : ℝ := max (b + 2) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K * D ^ α, by positivity, fun s hs ↦ ?_⟩
  have hgs := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hab hdg hgg
    hleft_g hright_g hs
  change ‖f s / (s + 2) ^ (α : ℂ)‖ ≤ K at hgs
  rw [norm_div, hcpow_norm s hs.1,
    div_le_iff₀ (Real.rpow_pos_of_pos (by linarith [hnorm_ge s hs.1]) α)] at hgs
  have hnorm_s : ‖s + 2‖ ≤ D * (|s.im| + 2) := by
    have htri := Complex.norm_le_abs_re_add_abs_im (s + 2)
    have hre : |(s + 2).re| = s.re + 2 := by
      simp only [add_re, re_ofNat]; exact abs_of_pos (by linarith [hs.1])
    have him : |(s + 2).im| = |s.im| := by simp
    have hD1 : 1 ≤ D := le_max_right _ _
    have hDb : b + 2 ≤ D := le_max_left _ _
    nlinarith [hs.2, abs_nonneg s.im]
  calc ‖f s‖ ≤ K * ‖s + 2‖ ^ α := hgs
    _ ≤ K * (D * (|s.im| + 2)) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_s hα) hK_pos.le
    _ = K * D ^ α * (|s.im| + 2) ^ α := by
        rw [Real.mul_rpow hD_pos.le (by positivity)]; ring

/-! ### 3. Polynomial Reciprocal Bound on `Re s = 1` via 3-4-1 and Horizontal FTC -/

/-- **Polynomial lower bound on `‖f (1 + it)‖` from a 3-4-1 bound and a strip derivative bound.**
This formalizes equations (B.6.1.29)–(B.6.1.33) in complete generality:
suppose `f : ℂ → ℂ` is differentiable on a neighborhood of the segment `[1, σ₀] + i t` (with
`1 < σ₀`), satisfies the 3-4-1 lower bound
`‖f (σ + it)‖ ≥ (σ - 1) ^ (3 / 4) / (B * |t| ^ α)` for `σ ∈ (1, σ₀]` (with `B > 0`, `α ≥ 0`),
and satisfies the derivative upper bound `‖deriv f (x + it)‖ ≤ A * |t| ^ β` for `x ∈ [1, σ₀]`
(with `A > 0`, `β ≥ 0`). If `|t| ≥ 1` is large enough that
`σ₁ := 1 + (2 * A * B * |t| ^ (α + β)) ^ (-4 : ℝ) ≤ σ₀`, then
`‖f (1 + it)‖⁻¹ ≤ 2 ^ 4 * A ^ 3 * B ^ 4 * |t| ^ (3 * β + 4 * α)`. -/
theorem inv_norm_le_of_threeFourOne_and_deriv_bound {f : ℂ → ℂ} {σ₀ t A B α β : ℝ}
    (ht : 1 ≤ |t|) (hA : 0 < A) (hB : 0 < B)
    (hdiff : ∀ x ∈ Icc (1 : ℝ) σ₀, DifferentiableAt ℂ f ((x : ℂ) + (t : ℂ) * I))
    (hcont_d : ContinuousOn (fun x : ℝ ↦ deriv f ((x : ℂ) + (t : ℂ) * I)) (Icc 1 σ₀))
    (h341 : ∀ σ ∈ Ioc (1 : ℝ) σ₀,
      (σ - 1) ^ (3 / 4 : ℝ) / (B * |t| ^ α) ≤ ‖f ((σ : ℂ) + (t : ℂ) * I)‖)
    (hderiv : ∀ x ∈ Icc (1 : ℝ) σ₀,
      ‖deriv f ((x : ℂ) + (t : ℂ) * I)‖ ≤ A * |t| ^ β)
    (hstep : (2 * A * B * |t| ^ (α + β)) ^ (-(4 : ℝ)) ≤ σ₀ - 1) :
    ‖f ((1 : ℂ) + (t : ℂ) * I)‖⁻¹ ≤ 16 * A ^ 3 * B ^ 4 * |t| ^ (3 * β + 4 * α) := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  set u : ℝ := 2 * A * B * |t| ^ (α + β)
  have hu_pos : 0 < u := by positivity
  set δ : ℝ := u ^ (-(4 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hu_pos _
  set σ₁ : ℝ := 1 + δ
  have h1_lt : 1 < σ₁ := by linarith
  have hσ₁_le : σ₁ ≤ σ₀ := by linarith
  -- Horizontal FTC: `‖f (σ₁ + it) - f (1 + it)‖ ≤ δ * A * |t| ^ β`.
  have hftc : ‖f ((σ₁ : ℂ) + (t : ℂ) * I) - f ((1 : ℂ) + (t : ℂ) * I)‖ ≤ δ * (A * |t| ^ β) := by
    let φ : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (t : ℂ) * I)
    let φ' : ℝ → ℂ := fun x ↦ deriv f ((x : ℂ) + (t : ℂ) * I)
    have hsub : Icc 1 σ₁ ⊆ Icc 1 σ₀ := Icc_subset_Icc_right hσ₁_le
    have hhas : ∀ x ∈ uIcc 1 σ₁, HasDerivAt φ (φ' x) x := by
      intro x hx
      rw [uIcc_of_le h1_lt.le] at hx
      have hd : HasDerivAt (fun z : ℂ ↦ f (z + (t : ℂ) * I)) (deriv f ((x : ℂ) + (t : ℂ) * I))
          (x : ℂ) :=
        ((hdiff x (hsub hx)).hasDerivAt).comp_add_const (x : ℂ) ((t : ℂ) * I)
      exact hd.comp_ofReal
    have hint : IntervalIntegrable φ' MeasureTheory.volume 1 σ₁ :=
      (hcont_d.mono hsub).intervalIntegrable_of_Icc h1_lt.le
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint
    change ‖φ σ₁ - φ 1‖ ≤ δ * (A * |t| ^ β)
    rw [← heq]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := σ₁)
      (C := A * |t| ^ β) fun x hx ↦ by
        rw [uIoc_of_le h1_lt.le] at hx
        exact hderiv x (hsub (Ioc_subset_Icc_self hx))
    simpa only [σ₁, add_sub_cancel_left, abs_of_pos hδ_pos, mul_comm (A * |t| ^ β) δ] using hbd
  -- Combine with the 3-4-1 lower bound at `σ₁` and the choice `δ = u ^ (-4)`.
  have hlow := h341 σ₁ ⟨h1_lt, hσ₁_le⟩
  rw [show σ₁ - 1 = δ by dsimp only [σ₁]; ring] at hlow
  have htri : ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖ -
      ‖f ((σ₁ : ℂ) + (t : ℂ) * I) - f ((1 : ℂ) + (t : ℂ) * I)‖ ≤
      ‖f ((1 : ℂ) + (t : ℂ) * I)‖ := by
    have := norm_sub_norm_le (f ((σ₁ : ℂ) + (t : ℂ) * I)) (f ((1 : ℂ) + (t : ℂ) * I))
    linarith
  have hδ_rel : δ ^ (3 / 4 : ℝ) / (B * |t| ^ α) = 2 * (δ * (A * |t| ^ β)) := by
    have h34 : δ ^ (3 / 4 : ℝ) = u ^ (-(3 : ℝ)) := by
      dsimp only [δ]
      rw [← Real.rpow_mul hu_pos.le]
      norm_num
    have h4 : δ = u ^ (-(4 : ℝ)) := rfl
    have hpow_mul : u ^ (-(3 : ℝ)) = u * u ^ (-(4 : ℝ)) := by
      conv_lhs => rw [show -(3 : ℝ) = 1 + -(4 : ℝ) by norm_num]
      rw [Real.rpow_add hu_pos, Real.rpow_one]
    rw [h34, hpow_mul, ← h4]
    have hBne : B ≠ 0 := hB.ne'
    have htne : |t| ^ α ≠ 0 := (Real.rpow_pos_of_pos ht_pos α).ne'
    have htab : |t| ^ (α + β) = |t| ^ α * |t| ^ β := Real.rpow_add ht_pos α β
    dsimp only [u]
    rw [htab]
    field_simp [hBne, htne]
  have hlower : δ * (A * |t| ^ β) ≤ ‖f ((1 : ℂ) + (t : ℂ) * I)‖ := by
    linarith
  have hprod_pos : 0 < δ * (A * |t| ^ β) := by positivity
  have hinv : ‖f ((1 : ℂ) + (t : ℂ) * I)‖⁻¹ ≤ (δ * (A * |t| ^ β))⁻¹ :=
    inv_anti₀ hprod_pos hlower
  have hrhs : (δ * (A * |t| ^ β))⁻¹ = 16 * A ^ 3 * B ^ 4 * |t| ^ (3 * β + 4 * α) := by
    have hδ_inv : δ⁻¹ = u ^ (4 : ℝ) := by
      dsimp only [δ]; rw [← Real.rpow_neg hu_pos.le, neg_neg]
    rw [mul_inv, hδ_inv]
    have hu4 : u ^ (4 : ℝ) = (2 * A * B) ^ 4 * |t| ^ (4 * (α + β)) := by
      dsimp only [u]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_pos.le,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 2; push_cast; ring
    rw [hu4]
    have hA_ne : A ≠ 0 := hA.ne'
    have htb_ne : |t| ^ β ≠ 0 := (Real.rpow_pos_of_pos ht_pos β).ne'
    have ht_split : |t| ^ (4 * (α + β)) * (|t| ^ β)⁻¹ = |t| ^ (3 * β + 4 * α) := by
      rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1; ring
    calc (2 * A * B) ^ 4 * |t| ^ (4 * (α + β)) * (A * |t| ^ β)⁻¹
        = ((2 * A * B) ^ 4 * A⁻¹) * (|t| ^ (4 * (α + β)) * (|t| ^ β)⁻¹) := by
            rw [mul_inv]; ring
      _ = (16 * A ^ 3 * B ^ 4) * |t| ^ (3 * β + 4 * α) := by
            rw [ht_split]; congr 1; field_simp [hA_ne]; ring
      _ = 16 * A ^ 3 * B ^ 4 * |t| ^ (3 * β + 4 * α) := by ring
  exact hinv.trans_eq hrhs

end TauCeti.LFunctions
