module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.LFunctions.WeylSubconvexity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Hardy--Littlewood--Weyl Subconvexity Bound for the Riemann Zeta Function

This module establishes the classical Hardy--Littlewood--Weyl subconvexity estimate for
`riemannZeta s` on vertical half-planes `Re s ≥ 1 - 2 ^ (-ℓ)`: for every `ℓ : ℕ`, there exists
`C > 0` such that for all `s : ℂ` with `1 - 2 ^ (-ℓ) ≤ s.re` and `1 ≤ |s.im|`,
`‖riemannZeta s‖ ≤ C * |s.im| ^ (1 / ((ℓ + 2) * 2 ^ ℓ)) * (Real.log (|s.im| + 2)) ^ (ℓ + 1)`.

## Main declarations

- `RiemannZeta.exists_norm_riemannZeta_weyl_hardy_littlewood`: Hardy--Littlewood--Weyl
  subconvexity bound on `Re s ≥ 1 - 2 ^ (-ℓ)` for all `ℓ : ℕ`.

## References

* Janos Pintz, *A remark on density theorems for Riemann's zeta-function*, arXiv:2310.04544
  (2023) (source licensed under CC BY 4.0).
-/

open Complex Real Filter
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Base Case `ℓ = 0` via Vertical-Strip Phragmen--Lindelof -/

private theorem norm_riemannZeta_weyl_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      1 - (2 : ℝ) ^ (-(0 : ℤ)) ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤
        C * |s.im| ^ (1 / (((0 : ℝ) + 2) * (2 : ℝ) ^ (0 : ℕ))) *
          (Real.log (|s.im| + 2)) ^ (0 + 1) := by
  obtain ⟨C_im, hC_im, h_im⟩ := exists_norm_riemannZeta_im_le
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := exists_norm_riemannZeta_le_on_strip 0 2
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set C_zero : ℝ := max (2 / Real.log 3)
    (8 * Real.exp 4 * max 1 C_im * Real.sqrt 2 * (1 + 1 / Real.log 3))
  refine ⟨C_zero, by positivity, fun s hs_re hs_im ↦ ?_⟩
  simp only [neg_zero, zpow_zero, sub_self, zero_add, pow_zero, mul_one, pow_one] at hs_re ⊢
  have hlog_ge3 : Real.log 3 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_nn : 0 ≤ Real.log (|s.im| + 2) := le_trans hlog3.le hlog_ge3
  have hpow_ge1 : (1 : ℝ) ≤ |s.im| ^ (1 / 2 : ℝ) := Real.one_le_rpow hs_im (by norm_num)
  by_cases hs2 : 2 ≤ s.re
  · have hz := norm_riemannZeta_le_one_add_inv (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc ‖riemannZeta s‖ ≤ 2 := by linarith
      _ = (2 / Real.log 3) * 1 * Real.log 3 := by rw [mul_one, div_mul_cancel₀ _ hlog3.ne']
      _ ≤ C_zero * |s.im| ^ (1 / 2 : ℝ) * Real.log (|s.im| + 2) := by
          gcongr
          exact le_max_left _ _
  · push Not at hs2
    set t : ℝ := s.im
    have ht : 1 ≤ |t| := hs_im
    set h : ℂ → ℂ := fun w ↦ Complex.exp ((w - s) ^ 2) * riemannZeta₁ w / (w + 2)
    have h_diff_strip : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc 0 2) := by
      intro w hw
      have hw2 : w + 2 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, re_ofNat, zero_re] at this
        have : 0 ≤ w.re := hw.1
        linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (((differentiableAt_id.sub_const _).pow 2).cexp.mul
        (differentiable_riemannZeta₁ w)).div (differentiableAt_id.add_const 2) hw2
    have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo 0 2) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo 0 2) ⊆ Complex.re ⁻¹' Set.Icc 0 2 := by
        refine closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self) ?_
        exact isClosed_Icc.preimage Complex.continuous_re
      exact ⟨h_diff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
        (h_diff_strip.continuousOn).mono hcl⟩
    have hrat_le : ∀ w : ℂ, 0 ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := by
      intro w hw
      rw [norm_div, div_le_one (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      nlinarith
    have h_growth : ∃ A B : ℝ,
        h =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo 0 2)]
          (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
      refine ⟨1, As, Asymptotics.IsBigO.of_bound (Real.exp 4 * (M₁ + Cs * 2 ^ As)) ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)]
        with w hw_norm hw_mem
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - s.im) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq]
        have hre_diff : (w.re - s.re) ^ 2 ≤ 4 := by nlinarith [hw_mem.1, hw_mem.2]
        nlinarith [sq_nonneg (w.im - s.im)]
      have hzeta_bd : ‖riemannZeta₁ w / (w + 2)‖ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
        by_cases him1 : |w.im| ≤ 1
        · have hmem : w ∈ Set.Icc (0 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 :=
            ⟨⟨hw_mem.1.le, hw_mem.2.le⟩, by have := abs_le.mp him1; constructor <;> linarith⟩
          have hw2 : (1 : ℝ) ≤ ‖w + 2‖ := by
            calc (1 : ℝ) ≤ w.re + 2 := by linarith [hw_mem.1]
              _ ≤ |w.re + 2| := le_abs_self _
              _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
          rw [norm_div]
          have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ w hmem)
          calc ‖riemannZeta₁ w‖ / ‖w + 2‖ ≤ M₀ / 1 :=
                  div_le_div₀ hM0_nn (hM₀ w hmem) zero_lt_one hw2
            _ = M₀ := div_one _
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
                  have : 0 ≤ Cs * (1 + |w.im|) ^ As := by positivity
                  linarith [le_max_right 1 M₀]
        · push Not at him1
          have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him1; linarith
          have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
            rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
          rw [hz1, mul_div_right_comm, norm_mul]
          calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
              ≤ 1 * (Cs * (1 + |w.im|) ^ As) :=
                mul_le_mul (hrat_le w hw_mem.1.le) (hstrip w hw_mem.1.le hw_mem.2.le him1.le)
                  (norm_nonneg _) zero_le_one
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by linarith [le_max_left 1 M₀]
      have hpow_le_exp : (1 + |w.im|) ^ As ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by
        have h1 : 1 + |w.im| ≤ 2 * ‖w‖ := by linarith [Complex.abs_im_le_norm w]
        have h2 : ‖w‖ ^ As ≤ Real.exp (As * ‖w‖) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlog hAs
        calc (1 + |w.im|) ^ As ≤ (2 * ‖w‖) ^ As := Real.rpow_le_rpow (by positivity) h1 hAs
          _ = 2 ^ As * ‖w‖ ^ As := Real.mul_rpow zero_le_two (by linarith)
          _ ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
      have hexp_ge1 : 1 ≤ Real.exp (As * ‖w‖ ^ (1 : ℝ)) :=
        Real.one_le_exp (by positivity)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [h]
      rw [mul_div_assoc, norm_mul]
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖riemannZeta₁ w / (w + 2)‖
          ≤ Real.exp 4 * (M₁ + Cs * (1 + |w.im|) ^ As) := by gcongr
        _ ≤ Real.exp 4 * (M₁ * Real.exp (As * ‖w‖ ^ (1 : ℝ)) +
            Cs * (2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)))) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hexp_ge1
        _ = Real.exp 4 * (M₁ + Cs * 2 ^ As) * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by ring
    set C_edge : ℝ := 2 * Real.exp 4 * max 1 C_im *
      (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) * (1 + 1 / Real.log 3)
    have h_right : ∀ w : ℂ, w.re = 2 → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hzeta := norm_riemannZeta_le_one_add_inv (by linarith : 1 < w.re)
      rw [hw] at hzeta
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - s.im) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq, hw]
        nlinarith [sq_nonneg (w.im - s.im)]
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - s) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - s) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      have hpow1 : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ Real.exp 4 * 1 * 2 := by
            gcongr
            · exact hrat_le w (by linarith)
            · linarith
        _ = (2 * Real.exp 4) * 1 * 1 * Real.log 3 * (1 / Real.log 3) := by
            field_simp [hlog3.ne']
        _ ≤ C_edge := by
            dsimp only [C_edge]
            have hmax1 : (1 : ℝ) ≤ max 1 C_im := le_max_left _ _
            have hlog_ge : Real.log 3 ≤ Real.log (|t| + 2) :=
              Real.log_le_log (by norm_num) (by linarith)
            have h1 : 2 * Real.exp 4 * 1 * 1 * Real.log 3 ≤
                2 * Real.exp 4 * max 1 C_im * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by
              gcongr
            exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h_left : ∀ w : ℂ, w.re = 0 → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hw_eq : w = (w.im : ℂ) * I := by
        have := Complex.re_add_im w
        rw [hw, Complex.ofReal_zero, zero_add] at this
        exact this.symm
      have hζw : ‖riemannZeta w‖ ≤
          C_im * (1 + |w.im|) ^ (1 / 2 : ℝ) * Real.log (2 + |w.im|) := by
        rw [hw_eq]; simpa using h_im w.im
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤
          Real.exp 4 * Real.exp (-((w.im - t) ^ 2)) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re, t]
        rw [hsq, hw]
        nlinarith
      have htri_im : |w.im| ≤ |t| + |w.im - t| := by
        calc |w.im| = |t + (w.im - t)| := by ring_nf
          _ ≤ |t| + |w.im - t| := abs_add_le _ _
      have him_split : (1 + |w.im|) ^ (1 / 2 : ℝ) ≤
          (1 + |t|) ^ (1 / 2 : ℝ) * (1 + |w.im - t|) := by
        have h1 : 1 + |w.im| ≤ (1 + |t|) * (1 + |w.im - t|) := by
          nlinarith [abs_nonneg t, abs_nonneg (w.im - t)]
        calc (1 + |w.im|) ^ (1 / 2 : ℝ)
            ≤ ((1 + |t|) * (1 + |w.im - t|)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = (1 + |t|) ^ (1 / 2 : ℝ) * (1 + |w.im - t|) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (1 + |t|) ^ (1 / 2 : ℝ) * (1 + |w.im - t|) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - t)])
                (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have hlog_split : Real.log (2 + |w.im|) ≤
          Real.log (|t| + 2) * (1 + 1 / Real.log 3) * (1 + |w.im - t|) := by
        have h2_le : 2 + |w.im| ≤ (|t| + 2) * (1 + |w.im - t|) := by
          nlinarith [abs_nonneg t, abs_nonneg (w.im - t)]
        have hlog1 : Real.log (2 + |w.im|) ≤ Real.log (|t| + 2) + |w.im - t| := by
          calc Real.log (2 + |w.im|)
              ≤ Real.log ((|t| + 2) * (1 + |w.im - t|)) := Real.log_le_log (by positivity) h2_le
            _ = Real.log (|t| + 2) + Real.log (1 + |w.im - t|) :=
                Real.log_mul (by positivity) (by positivity)
            _ ≤ Real.log (|t| + 2) + |w.im - t| := by
                linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |w.im - t|)]
        have hlog_t : Real.log 3 ≤ Real.log (|t| + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h1 : |w.im - t| ≤ (Real.log (|t| + 2) / Real.log 3) * (1 + |w.im - t|) := by
          have hdiv1 : 1 ≤ Real.log (|t| + 2) / Real.log 3 := by
            rw [le_div_iff₀ hlog3]; linarith
          nlinarith [abs_nonneg (w.im - t)]
        have h2 : Real.log (|t| + 2) ≤ Real.log (|t| + 2) * (1 + |w.im - t|) :=
          le_mul_of_one_le_right hlog_nn (by linarith [abs_nonneg (w.im - t)])
        have h3 : Real.log (|t| + 2) * (1 + 1 / Real.log 3) * (1 + |w.im - t|) =
            Real.log (|t| + 2) * (1 + |w.im - t|) +
              (Real.log (|t| + 2) / Real.log 3) * (1 + |w.im - t|) := by ring
        linarith
      have hgauss_w : Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ^ 2 ≤ 2 := by
        set u : ℝ := |w.im - t|
        have hu : 0 ≤ u := abs_nonneg _
        have h1 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
        have h2 : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
        rw [show (w.im - t) ^ 2 = u ^ 2 by simp [u, sq_abs], Real.exp_neg,
          inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      have hlog_w_nn : 0 ≤ Real.log (2 + |w.im|) := Real.log_nonneg (by linarith [abs_nonneg w.im])
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - s) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - s) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ (Real.exp 4 * Real.exp (-((w.im - t) ^ 2))) * 1 *
              (C_im * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |w.im - t|)) *
                (Real.log (|t| + 2) * (1 + 1 / Real.log 3) * (1 + |w.im - t|))) := by
            gcongr
            · exact hrat_le w (by linarith)
            · exact hζw.trans (by gcongr)
        _ = (Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ^ 2) * Real.exp 4 * C_im *
              (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) * (1 + 1 / Real.log 3) := by ring
        _ ≤ 2 * Real.exp 4 * max 1 C_im *
              (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) * (1 + 1 / Real.log 3) := by
            gcongr
            exact le_max_right _ _
    have h_mid := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
      (by norm_num : (0 : ℝ) < 2) h_diffCont h_growth h_left h_right (z := s) ⟨hs_re, hs2.le⟩
    have hs_ne1 : s ≠ 1 := fun h0 ↦ by
      have : t = 0 := by simp [t, h0]
      rw [this, abs_zero] at ht; linarith
    have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs_ne1]; field_simp [sub_ne_zero.mpr hs_ne1]
    have hrat_ge : (1 / 4 : ℝ) ≤ ‖(s - 1) / (s + 2)‖ := by
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      have ht_sq : 1 ≤ s.im ^ 2 := by
        have h1 : 1 ≤ |s.im| := ht
        have h2 : 1 ≤ |s.im| ^ 2 := one_le_pow₀ h1
        rwa [sq_abs] at h2
      nlinarith
    have heq_hs : h s = ((s - 1) / (s + 2)) * riemannZeta s := by
      dsimp only [h]; rw [sub_self, sq, mul_zero, Complex.exp_zero, one_mul, hz1]; ring
    rw [heq_hs, norm_mul] at h_mid
    have hζs_le : ‖riemannZeta s‖ ≤ 4 * C_edge := by
      have h1 := (mul_le_mul_of_nonneg_right hrat_ge (norm_nonneg _)).trans h_mid
      linarith
    have h1t_le : (1 + |t|) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * |t| ^ (1 / 2 : ℝ) := by
      have h1 : 1 + |t| ≤ 2 * |t| := by linarith
      calc (1 + |t|) ^ (1 / 2 : ℝ) ≤ (2 * |t|) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ) := Real.mul_rpow zero_le_two (by positivity)
        _ = Real.sqrt 2 * |t| ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
    calc ‖riemannZeta s‖ ≤ 4 * C_edge := hζs_le
      _ = 8 * Real.exp 4 * max 1 C_im * (1 + |t|) ^ (1 / 2 : ℝ) *
            Real.log (|t| + 2) * (1 + 1 / Real.log 3) := by dsimp only [C_edge]; ring
      _ ≤ 8 * Real.exp 4 * max 1 C_im * (Real.sqrt 2 * |t| ^ (1 / 2 : ℝ)) *
            Real.log (|t| + 2) * (1 + 1 / Real.log 3) := by gcongr
      _ = (8 * Real.exp 4 * max 1 C_im * Real.sqrt 2 * (1 + 1 / Real.log 3)) *
            |t| ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by ring
      _ ≤ C_zero * |t| ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by
          gcongr
          exact le_max_right _ _

/-! ### Section 2: Abel Partial Summation and Kusmin--Landau Tail Bounds -/

private lemma cpow_neg_eq_rpow_mul_cpow_neg_I (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(s.im : ℂ) * I) := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : -s = ((-s.re : ℝ) : ℂ) + (-(s.im : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hexp, Complex.cpow_add _ _ hnne, ← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]

private lemma sum_Ioc_cpow_neg_abel_identity (M N : ℕ) (hMN : M ≤ N) (s : ℂ) :
    ∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
        (((N + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ) +
      ∑ k ∈ Finset.Ioc M N,
        (∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
          ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hMk ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih,
      Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    set S_k : ℂ := ∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)
    set a_k1 : ℂ := ((k + 1 : ℕ) : ℂ) ^ (-(s.im : ℂ) * I)
    have hSk1 : ∑ n ∈ Finset.Ioc M (k + 1), (n : ℂ) ^ (-(s.im : ℂ) * I) = S_k + a_k1 :=
      Finset.sum_Ioc_succ_top (by omega) _
    have hterm : ((k + 1 : ℕ) : ℂ) ^ (-s) = (((k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ) * a_k1 := by
      simpa [a_k1] using cpow_neg_eq_rpow_mul_cpow_neg_I s (by omega : 1 ≤ k + 1)
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
    have hk2_cast : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hterm, hSk1, hk1_cast, hk2_cast, Complex.ofReal_sub]
    ring

private lemma norm_sum_Ioc_cpow_neg_le_abel {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {s : ℂ} (hre : 0 ≤ s.re) {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ k ∈ Finset.Ioc M N,
      ‖∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-s)‖ ≤ B * (M : ℝ) ^ (-s.re) := by
  have htelescope :
      ∑ k ∈ Finset.Ioc M N, ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) =
        (M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re) := by
    clear hpartial
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ m hMm ih =>
      rw [Finset.sum_Ioc_succ_top (by omega), ih]
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      have hm2_cast : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [hm1_cast, hm2_cast]
      ring
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [le_refl, Finset.Ioc_eq_empty_of_le, Finset.sum_empty, norm_zero]
    positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [sum_Ioc_cpow_neg_abel_identity M N hMN s]
  have hdiff_nonneg : ∀ k ∈ Finset.Ioc M N, 0 ≤ (k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) := by
    intro k hk
    have hk_gt : M < k := (Finset.mem_Ioc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (k + 1 : ℝ) ^ (-s.re) ≤ (k : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hkpos (by linarith) (by linarith)
    linarith
  have hsum_bd :
      ‖∑ k ∈ Finset.Ioc M N,
          (∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
            ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ))‖ ≤
        B * ((M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re)) := by
    calc _ ≤ ∑ k ∈ Finset.Ioc M N,
            ‖(∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
              ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc M N, B * ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff_nonneg k hk)]
            exact mul_le_mul_of_nonneg_right (hpartial k hk) (hdiff_nonneg k hk)
      _ = B * ((M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re)) := by
            rw [← Finset.mul_sum, htelescope]
  have hlast_bd :
      ‖(∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
          (((N + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ)‖ ≤ B * (N + 1 : ℝ) ^ (-s.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_mul_of_nonneg_right (hpartial N (Finset.right_mem_Ioc.mpr hlt))
      (Real.rpow_nonneg (by positivity) _)
  have hM1_le : (M + 1 : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hMpos (by linarith) (by linarith)
  calc ‖_‖ ≤ ‖(∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
            (((N + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ)‖ +
          ‖∑ k ∈ Finset.Ioc M N,
            (∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
              ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ B * (N + 1 : ℝ) ^ (-s.re) +
          B * ((M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re)) := add_le_add hlast_bd hsum_bd
    _ = B * (M + 1 : ℝ) ^ (-s.re) := by ring
    _ ≤ B * (M : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_left hM1_le hB

private lemma log_diff_mvt_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hxpos : 0 < x := by linarith
  have hderiv : ∀ y ∈ Set.Icc x (x + 1), HasDerivAt Real.log y⁻¹ y := fun y hy ↦
    Real.hasDerivAt_log (by linarith [hy.1])
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun y ↦ y⁻¹)
    (by linarith : x < x + 1)
    (fun y hy ↦ (Real.continuousAt_log (by linarith [hy.1])).continuousWithinAt)
    (fun y hy ↦ hderiv y (Set.Ioo_subset_Icc_self hy))
  rw [add_sub_cancel_left, div_one] at hξ_eq
  rw [← hξ_eq]
  exact ⟨(one_div_le_one_div_of_le (by linarith [hξ.1]) hξ.2.le).trans_eq (one_div _),
    (one_div _).symm.trans_le (one_div_le_one_div_of_le hxpos hξ.1.le)⟩

private lemma log_diff_antitone :
    AntitoneOn (fun x : ℝ ↦ Real.log (x + 1) - Real.log x) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun x hx ↦ ((Real.continuousAt_log (by dsimp; have : (1 : ℝ) ≤ x := hx; linarith)).comp
      (continuous_id.add continuous_const).continuousAt).sub
      (Real.continuousAt_log (by have : (1 : ℝ) ≤ x := hx; linarith)) |>.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      have h1 : HasDerivAt (fun y ↦ Real.log (y + 1)) ((x + 1)⁻¹ * 1) x :=
        (Real.hasDerivAt_log (by linarith [show (1 : ℝ) < x from hx])).comp x
          ((hasDerivAt_id x).add_const 1)
      have h2 : HasDerivAt Real.log x⁻¹ x :=
        Real.hasDerivAt_log (by linarith [show (1 : ℝ) < x from hx])
      exact (h1.sub h2).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : (1 : ℝ) < x := hx
  have hd := ((Real.hasDerivAt_log (by linarith : x + 1 ≠ 0)).comp x
    ((hasDerivAt_id x).add_const 1)).sub (Real.hasDerivAt_log (by linarith : x ≠ 0))
  have hderiv_eq : deriv (fun y ↦ Real.log (y + 1) - Real.log y) x = (x + 1)⁻¹ * 1 - x⁻¹ := hd.deriv
  rw [hderiv_eq, mul_one, inv_sub_inv (by linarith) (by linarith)]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma norm_sum_Ioc_cpow_neg_I_kusmin_le {M N : ℕ} (hM : 1 ≤ M)
    (hN2M : N ≤ 2 * M) {t : ℝ} (ht : 1 ≤ |t|) (hMt : 2 * |t| ≤ (M : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 30 * (M : ℝ) / |t| := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htpos : 0 < |t| := by linarith
  have h2pi_pos : 0 < 2 * π := by positivity
  have hpi4 : π < 4 := Real.pi_lt_four
  have hpi2 : 2 < π := by linarith [Real.pi_gt_three]
  set f : ℕ → ℝ := fun n ↦ -(t / (2 * π)) * Real.log n
  have hconv : ∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I) =
      ∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (f n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [CircleMethod.stdExp_def, Complex.cpow_def_of_ne_zero hnne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le]
    dsimp only [f]
    congr 1; push_cast; field_simp [hpi_ne]
  rw [hconv]
  set θ : ℝ := |t| / (4 * π * (M : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hdiff_eq : ∀ m : ℕ, f (m + 1) - f m =
      -(t / (2 * π)) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := fun m ↦ by
    dsimp only [f]; push_cast; ring
  have hkl : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (f n)‖ ≤ 1 + 1 / θ := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have habs_t : |t| = t := abs_of_nonneg ht0
      have hc_nonpos : -(t / (2 * π)) ≤ 0 := by linarith [div_nonneg ht0 h2pi_pos.le]
      refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ_pos hθ_le
        (fun n hn ↦ ?_) (Or.inl fun a ha b hb hab ↦ ?_)
      · obtain ⟨hMn1, hnN⟩ := Finset.mem_Ico.mp hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        obtain ⟨hlo, hhi⟩ := log_diff_mvt_bounds hn1
        have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have hn1_le_2M : (n : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * M)
        have hinv_lo : 1 / (2 * (M : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hn1_le_2M
        have hinv_hi : 1 / (n : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMpos hn_ge_M
        have hneg_hi : -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ -θ := by
          have h1 : (t / (2 * π)) * (1 / (2 * (M : ℝ))) ≤
              (t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinv_lo.trans hlo) (by positivity)
          have h2 : (t / (2 * π)) * (1 / (2 * (M : ℝ))) = θ := by dsimp only [θ]; rw [habs_t]; ring
          linarith
        have hneg_lo : -(1 / 4 : ℝ) ≤
            -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
          have h1 : (t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤
              (t / (2 * π)) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hhi.trans hinv_hi) (by positivity)
          have h2 : (t / (2 * π)) * (1 / (M : ℝ)) ≤ 1 / 4 := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        rw [hdiff_eq n]; push_cast; exact ⟨by linarith, by linarith⟩
      · simp only [Finset.mem_Ico] at ha hb
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        rw [hdiff_eq a, hdiff_eq b]
        exact mul_le_mul_of_nonpos_left (log_diff_antitone ha1 hb1 (Nat.cast_le.mpr hab)) hc_nonpos
    · have habs_t : |t| = -t := abs_of_neg ht0
      have hc_nonneg : 0 ≤ -(t / (2 * π)) := by linarith [div_neg_of_neg_of_pos ht0 h2pi_pos]
      refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ_pos hθ_le
        (fun n hn ↦ ?_) (Or.inr fun a ha b hb hab ↦ ?_)
      · obtain ⟨hMn1, hnN⟩ := Finset.mem_Ico.mp hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        obtain ⟨hlo, hhi⟩ := log_diff_mvt_bounds hn1
        have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have hn1_le_2M : (n : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * M)
        have hinv_lo : 1 / (2 * (M : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hn1_le_2M
        have hinv_hi : 1 / (n : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMpos hn_ge_M
        have hpos_lo : θ ≤ -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
          have h1 : (|t| / (2 * π)) * (1 / (2 * (M : ℝ))) ≤
              (|t| / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinv_lo.trans hlo) (by positivity)
          have h2 : (|t| / (2 * π)) * (1 / (2 * (M : ℝ))) = θ := by dsimp only [θ]; ring
          have h3 : -(t / (2 * π)) = |t| / (2 * π) := by rw [habs_t]; ring
          rw [h3]; linarith
        have hpos_hi : -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 / 4 := by
          have h1 : (|t| / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤
              (|t| / (2 * π)) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hhi.trans hinv_hi) (by positivity)
          have h2 : (|t| / (2 * π)) * (1 / (M : ℝ)) ≤ 1 / 4 := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have h3 : -(t / (2 * π)) = |t| / (2 * π) := by rw [habs_t]; ring
          rw [h3]; linarith
        rw [hdiff_eq n]; push_cast; exact ⟨by linarith, by linarith⟩
      · simp only [Finset.mem_Ico] at ha hb
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        rw [hdiff_eq a, hdiff_eq b]
        exact mul_le_mul_of_nonneg_left (log_diff_antitone ha1 hb1 (Nat.cast_le.mpr hab)) hc_nonneg
  refine hkl.trans ?_
  dsimp only [θ]
  rw [one_div_div]
  have h1 : 1 ≤ (M : ℝ) / |t| := by rw [le_div_iff₀ htpos]; linarith
  have h2 : 4 * π * (M : ℝ) / |t| ≤ 16 * ((M : ℝ) / |t|) := by
    calc 4 * π * (M : ℝ) / |t| = (4 * π) * ((M : ℝ) / |t|) := by ring
      _ ≤ 16 * ((M : ℝ) / |t|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 30 * (M : ℝ) / |t| = 30 * ((M : ℝ) / |t|) := by ring
  linarith [h1, h2, h3]

/-! ### Section 3: Main Hardy--Littlewood--Weyl Theorem -/

/-- **Hardy--Littlewood--Weyl subconvexity bound** for `riemannZeta`: for every `ℓ : ℕ`, there
exists `C > 0` such that for all `s : ℂ` with `1 - 2 ^ (-ℓ) ≤ s.re` and `1 ≤ |s.im|`,
`‖riemannZeta s‖ ≤ C * |s.im| ^ (1 / ((ℓ + 2) * 2 ^ ℓ)) * (Real.log (|s.im| + 2)) ^ (ℓ + 1)`. -/
public theorem exists_norm_riemannZeta_weyl_hardy_littlewood (ℓ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      1 - (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤
        C * |s.im| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
          (Real.log (|s.im| + 2)) ^ (ℓ + 1) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simpa using norm_riemannZeta_weyl_zero
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
  obtain ⟨C_weyl, hC_weyl, hweyl⟩ := exists_norm_sum_Ioc_cpow_neg_I_weyl_le ℓ hℓ1
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 2
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set T₀ : ℝ := (2 : ℝ) ^ (ℓ + 2)
  set M_small : ℝ := max 2 (Cs * (1 + T₀) ^ As)
  set C_big : ℝ := max (M_small / (Real.log 3) ^ (ℓ + 1))
    (12 / Real.log 3 + 4 * (C_weyl * (2 : ℝ) ^ ℓ + 30) / Real.log 2)
  refine ⟨C_big, by positivity, fun s hs_re hs_im ↦ ?_⟩
  set t : ℝ := s.im
  have ht : 1 ≤ |t| := hs_im
  have htpos : 0 < |t| := by linarith
  have hexp_pos : 0 < 1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ) := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) :=
    Real.one_le_rpow ht hexp_pos.le
  have hlog_ge3 : Real.log 3 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_t_nn : 0 ≤ Real.log (|t| + 2) := le_trans hlog3.le hlog_ge3
  have hlog_pow_ge : (Real.log 3) ^ (ℓ + 1) ≤ (Real.log (|t| + 2)) ^ (ℓ + 1) :=
    pow_le_pow_left₀ hlog3.le hlog_ge3 (ℓ + 1)
  have h2ℓ_le_half : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ1
    exact (inv_anti₀ (by norm_num) h2).trans_eq (one_div 2).symm
  have hs_half : (1 / 2 : ℝ) ≤ s.re := by linarith
  by_cases hs2 : 2 ≤ s.re
  · have hz := norm_riemannZeta_le_one_add_inv (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc ‖riemannZeta s‖ ≤ M_small := le_trans (by linarith) (le_max_left _ _)
      _ = (M_small / (Real.log 3) ^ (ℓ + 1)) * 1 * (Real.log 3) ^ (ℓ + 1) := by
          rw [mul_one, div_mul_cancel₀ _ (pow_pos hlog3 _).ne']
      _ ≤ C_big * |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
            (Real.log (|t| + 2)) ^ (ℓ + 1) := by
          gcongr
          exact le_max_left _ _
  · push Not at hs2
    by_cases ht_small : |t| ≤ T₀
    · have hz := hstrip s hs_half hs2.le ht
      have hpow_As : (1 + |t|) ^ As ≤ (1 + T₀) ^ As :=
        Real.rpow_le_rpow (by positivity) (by linarith) hAs
      have hz_le : ‖riemannZeta s‖ ≤ M_small := by
        calc ‖riemannZeta s‖ ≤ Cs * (1 + |t|) ^ As := hz
          _ ≤ Cs * (1 + T₀) ^ As := by gcongr
          _ ≤ M_small := le_max_right _ _
      calc ‖riemannZeta s‖ ≤ M_small := hz_le
        _ = (M_small / (Real.log 3) ^ (ℓ + 1)) * 1 * (Real.log 3) ^ (ℓ + 1) := by
            rw [mul_one, div_mul_cancel₀ _ (pow_pos hlog3 _).ne']
        _ ≤ C_big * |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
              (Real.log (|t| + 2)) ^ (ℓ + 1) := by
            gcongr
            exact le_max_left _ _
    · push Not at ht_small
      set N : ℕ := ⌊|t| ^ 2⌋₊
      have ht_ge8 : (8 : ℝ) ≤ |t| := by
        have h3 : (8 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 2) := by
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (2 : ℝ) ^ (ℓ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hlt8 : (8 : ℝ) < |t| := lt_of_le_of_lt h3 ht_small
        linarith
      have hN_ge : (16 : ℝ) ≤ (N : ℝ) := by
        have h1 : |t| ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor (|t| ^ 2)
        nlinarith
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast this
      have hN_le_tsq : (N : ℝ) ≤ |t| ^ 2 := Nat.floor_le (sq_nonneg |t|)
      have hN_ge_half_tsq : |t| ^ 2 / 2 ≤ (N : ℝ) := by
        have h1 : |t| ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor (|t| ^ 2)
        linarith
      have hem := norm_riemannZeta_sub_sum_le hN1 (by linarith : 0 < s.re)
        (fun h0 ↦ by have ht0 : t = 0 := h0; rw [ht0, abs_zero] at ht; linarith)
      have hrem1 : (N : ℝ) ^ (1 - s.re) / |t| ≤ 1 := by
        have hNpow : (N : ℝ) ^ (1 - s.re) ≤ |t| := by
          calc (N : ℝ) ^ (1 - s.re) ≤ (|t| ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith) |>.trans
                  (Real.rpow_le_rpow (by positivity) hN_le_tsq (by norm_num))
            _ = |t| := by rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
        rw [div_le_one htpos]; exact hNpow
      have hrem2 : ‖s‖ / s.re * (N : ℝ) ^ (-s.re) ≤ 10 := by
        have hs_norm : ‖s‖ ≤ 2 + |t| := by
          calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
            _ = s.re + |t| := by rw [abs_of_pos (by linarith : 0 < s.re)]
            _ ≤ 2 + |t| := by linarith
        have hNpow : (N : ℝ) ^ (-s.re) ≤ 2 / |t| := by
          have h1 : (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have h2 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (|t| ^ 2 / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge_half_tsq (by norm_num)
          have h3 : (|t| ^ 2 / 2) ^ (-(1 / 2 : ℝ)) ≤ 2 / |t| := by
            rw [Real.rpow_neg (by positivity),
              inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (by positivity) _)]
            have hsq : |t| ≤ 2 * (|t| ^ 2 / 2) ^ (1 / 2 : ℝ) := by
              rw [← sq_le_sq₀ htpos.le (by positivity), mul_pow,
                ← Real.rpow_natCast ((|t| ^ 2 / 2) ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_mul (by positivity)]
              norm_num; nlinarith
            rw [div_mul_eq_mul_div, one_le_div htpos]
            exact hsq
          exact h1.trans (h2.trans h3)
        calc ‖s‖ / s.re * (N : ℝ) ^ (-s.re)
            ≤ ((2 + |t|) / (1 / 2)) * (2 / |t|) := by gcongr
          _ = 4 * (2 / |t| + 1) := by field_simp [htpos.ne']; ring
          _ ≤ 10 := by
              have : 2 / |t| ≤ 1 := by rw [div_le_one htpos]; linarith
              linarith
      -- Dyadic decomposition of `Finset.Icc 1 N`
      set K : ℕ := Nat.log 2 N + 1
      have hN_lt_pow : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) N
      have hdecomp : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
          (1 : ℂ) + ∑ k ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (2 ^ k) (min N (2 ^ (k + 1))), (n : ℂ) ^ (-s) := by
        have hstep_sum : ∀ m : ℕ,
            ∑ n ∈ Finset.Icc 1 (min N (2 ^ m)), (n : ℂ) ^ (-s) =
              (1 : ℂ) + ∑ k ∈ Finset.range m,
                ∑ n ∈ Finset.Ioc (2 ^ k) (min N (2 ^ (k + 1))), (n : ℂ) ^ (-s) := by
          intro m
          induction m with
          | zero => simp [Nat.min_eq_right hN1]
          | succ m ih =>
            rw [Finset.sum_range_succ, ← add_assoc, ← ih]
            have hle : min N (2 ^ m) ≤ min N (2 ^ (m + 1)) :=
              min_le_min_left N (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
            have h1 : 1 ≤ min N (2 ^ m) := le_min hN1 Nat.one_le_two_pow
            have hdisj : Disjoint (Finset.Icc 1 (min N (2 ^ m)))
                (Finset.Ioc (min N (2 ^ m)) (min N (2 ^ (m + 1)))) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
                simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
            have hunion : Finset.Icc 1 (min N (2 ^ m)) ∪
                Finset.Ioc (min N (2 ^ m)) (min N (2 ^ (m + 1))) =
                Finset.Icc 1 (min N (2 ^ (m + 1))) := by
              ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
            have hsplit : ∑ n ∈ Finset.Icc 1 (min N (2 ^ (m + 1))), (n : ℂ) ^ (-s) =
                (∑ n ∈ Finset.Icc 1 (min N (2 ^ m)), (n : ℂ) ^ (-s)) +
                  ∑ n ∈ Finset.Ioc (min N (2 ^ m)) (min N (2 ^ (m + 1))), (n : ℂ) ^ (-s) := by
              rw [← Finset.sum_union hdisj, hunion]
            rcases min_choice N (2 ^ m) with hm | hm
            · have h2m : N ≤ 2 ^ m := hm ▸ min_le_right N (2 ^ m)
              have hm2 : min N (2 ^ (m + 1)) = N :=
                min_eq_left (h2m.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))
              rw [hsplit, hm, hm2]
              simp [Finset.Ioc_eq_empty_of_le h2m]
            · rw [hsplit]
              congr 1
              rw [hm]
        have hK_min : min N (2 ^ K) = N := min_eq_left hN_lt_pow.le
        simpa [hK_min] using hstep_sum K
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (|t| + 2) := by
        have h1 := Real.log_two_gt_d9
        have h2 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log (|t| + 2) :=
          Real.log_le_log (by positivity) (by norm_num; linarith)
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith
      have hblock_bd : ∀ k ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc (2 ^ k) (min N (2 ^ (k + 1))), (n : ℂ) ^ (-s)‖ ≤
            (C_weyl * (2 : ℝ) ^ ℓ + 30) *
              |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
              (Real.log (|t| + 2)) ^ ℓ := by
        intro k _
        set M_k : ℕ := 2 ^ k
        set N_k : ℕ := min N (2 ^ (k + 1))
        by_cases hMN_k : M_k ≤ N_k
        · have hM_k1 : 1 ≤ M_k := Nat.one_le_two_pow
          have hN_k_le : N_k ≤ 2 * M_k := by
            calc N_k ≤ 2 ^ (k + 1) := min_le_right _ _
              _ = 2 * 2 ^ k := by ring
          have hM_k_le_N : (M_k : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (hMN_k.trans (min_le_left _ _))
          by_cases hM_weyl : (M_k : ℝ) ≤ |t| ^ (1 + 1 / ((ℓ : ℝ) + 2))
          · have hlog_Mk_nn : 0 ≤ Real.log ((M_k : ℝ) + 2) := Real.log_nonneg (by linarith)
            have habel := norm_sum_Ioc_cpow_neg_le_abel hM_k1 hMN_k (by linarith : 0 ≤ s.re)
              (B := C_weyl * (M_k : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) *
                |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                (Real.log ((M_k : ℝ) + 2)) ^ ℓ) (by positivity) fun m hm ↦ by
              obtain ⟨hMm, hmN⟩ := Finset.mem_Ioc.mp hm
              exact hweyl M_k m t hM_k1 hMm.le (hmN.trans hN_k_le) ht hM_weyl
            have hM_exp : (M_k : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ)) - s.re) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM_k1) (by linarith)
            have hlog_M : Real.log ((M_k : ℝ) + 2) ≤ 2 * Real.log (|t| + 2) := by
              have hM_sq : (M_k : ℝ) + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
              calc Real.log ((M_k : ℝ) + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
                    Real.log_le_log (by positivity) hM_sq
                _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num
            have hlog_M_pow : (Real.log ((M_k : ℝ) + 2)) ^ ℓ ≤
                (2 : ℝ) ^ ℓ * (Real.log (|t| + 2)) ^ ℓ := by
              calc (Real.log ((M_k : ℝ) + 2)) ^ ℓ ≤ (2 * Real.log (|t| + 2)) ^ ℓ :=
                    pow_le_pow_left₀ hlog_Mk_nn hlog_M ℓ
                _ = (2 : ℝ) ^ ℓ * (Real.log (|t| + 2)) ^ ℓ := mul_pow _ _ _
            refine habel.trans ?_
            have hcomb :
                C_weyl * (M_k : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) *
                  |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                  (Real.log ((M_k : ℝ) + 2)) ^ ℓ * (M_k : ℝ) ^ (-s.re) =
                C_weyl * (M_k : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ)) - s.re) *
                  |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                  (Real.log ((M_k : ℝ) + 2)) ^ ℓ := by
              rw [show 1 - (2 : ℝ) ^ (-(ℓ : ℤ)) - s.re =
                  (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) + (-s.re) by ring,
                Real.rpow_add (Nat.cast_pos.mpr hM_k1)]
              ring
            rw [hcomb]
            calc _ ≤ C_weyl * 1 * |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                    ((2 : ℝ) ^ ℓ * (Real.log (|t| + 2)) ^ ℓ) := by gcongr
              _ ≤ (C_weyl * (2 : ℝ) ^ ℓ + 30) *
                    |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                    (Real.log (|t| + 2)) ^ ℓ := by
                  have hnn : 0 ≤ |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                      (Real.log (|t| + 2)) ^ ℓ := by positivity
                  nlinarith
          · push Not at hM_weyl
            have h2_le_tpow : (2 : ℝ) ≤ |t| ^ (1 / ((ℓ : ℝ) + 2)) := by
              calc (2 : ℝ) = ((2 : ℝ) ^ (ℓ + 2)) ^ (1 / ((ℓ : ℝ) + 2)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
                    push_cast; field_simp [(by positivity : (ℓ : ℝ) + 2 ≠ 0)]; simp
                _ ≤ |t| ^ (1 / ((ℓ : ℝ) + 2)) :=
                    Real.rpow_le_rpow (by positivity) ht_small.le (by positivity)
            have hMk_ge_2t : 2 * |t| ≤ (M_k : ℝ) := by
              have htsplit : |t| ^ (1 + 1 / ((ℓ : ℝ) + 2)) =
                  |t| * |t| ^ (1 / ((ℓ : ℝ) + 2)) := by
                rw [Real.rpow_add htpos, Real.rpow_one]
              nlinarith
            have habel := norm_sum_Ioc_cpow_neg_le_abel hM_k1 hMN_k (by linarith : 0 ≤ s.re)
              (B := 30 * (M_k : ℝ) / |t|) (by positivity) fun m hm ↦ by
              obtain ⟨hMm, hmN⟩ := Finset.mem_Ioc.mp hm
              exact norm_sum_Ioc_cpow_neg_I_kusmin_le hM_k1 (hmN.trans hN_k_le) ht hMk_ge_2t
            have hMk_pow : (M_k : ℝ) ^ (1 - s.re) ≤ |t| := by
              calc (M_k : ℝ) ^ (1 - s.re) ≤ (|t| ^ 2) ^ (1 / 2 : ℝ) :=
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM_k1) (by linarith)).trans
                      (Real.rpow_le_rpow (by positivity) (hM_k_le_N.trans hN_le_tsq) (by norm_num))
                _ = |t| := by rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
            have hlog_pow1 : 1 ≤ (Real.log (|t| + 2)) ^ ℓ := one_le_pow₀ hlog_ge1
            refine habel.trans ?_
            have hcomb : 30 * (M_k : ℝ) / |t| * (M_k : ℝ) ^ (-s.re) =
                30 * (M_k : ℝ) ^ (1 - s.re) / |t| := by
              rw [show 1 - s.re = 1 + (-s.re) by ring,
                Real.rpow_add (Nat.cast_pos.mpr hM_k1), Real.rpow_one]
              ring
            rw [hcomb]
            have h30 : 30 * (M_k : ℝ) ^ (1 - s.re) / |t| ≤ 30 := by
              rw [div_le_iff₀ htpos]; linarith
            calc 30 * (M_k : ℝ) ^ (1 - s.re) / |t| ≤ 30 * 1 * 1 := by linarith
              _ ≤ (C_weyl * (2 : ℝ) ^ ℓ + 30) *
                    |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                    (Real.log (|t| + 2)) ^ ℓ := by
                  gcongr
                  linarith [mul_pos hC_weyl (pow_pos (zero_lt_two (α := ℝ)) ℓ)]
        · have hempty : Finset.Ioc M_k N_k = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
          rw [hempty, Finset.sum_empty, norm_zero]
          positivity
      have hK_le : (K : ℝ) ≤ 4 * Real.log (|t| + 2) / Real.log 2 := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have h2logN : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
        have hlogN : (Nat.log 2 N : ℝ) * Real.log 2 ≤ 2 * Real.log (|t| + 2) := by
          calc (Nat.log 2 N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 N) := by
                rw [Real.log_pow]
            _ ≤ Real.log (|t| ^ 2) := Real.log_le_log (by positivity) (h2logN.trans hN_le_tsq)
            _ = 2 * Real.log |t| := by rw [Real.log_pow]; norm_num
            _ ≤ 2 * Real.log (|t| + 2) := by gcongr; linarith
        have h1 : Real.log 2 ≤ 2 * Real.log (|t| + 2) := by
          have := Real.log_two_lt_d9
          linarith
        dsimp only [K]
        push_cast
        rw [le_div_iff₀ hlog2]
        linarith
      have hsum_all :
          ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
            1 + (4 * (C_weyl * (2 : ℝ) ^ ℓ + 30) / Real.log 2) *
              |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
              (Real.log (|t| + 2)) ^ (ℓ + 1) := by
        rw [hdecomp]
        calc ‖(1 : ℂ) + ∑ k ∈ Finset.range K,
                ∑ n ∈ Finset.Ioc (2 ^ k) (min N (2 ^ (k + 1))), (n : ℂ) ^ (-s)‖
            ≤ ‖(1 : ℂ)‖ + ∑ k ∈ Finset.range K,
                ‖∑ n ∈ Finset.Ioc (2 ^ k) (min N (2 ^ (k + 1))), (n : ℂ) ^ (-s)‖ :=
              (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
          _ ≤ 1 + (K : ℝ) * ((C_weyl * (2 : ℝ) ^ ℓ + 30) *
                |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                (Real.log (|t| + 2)) ^ ℓ) := by
              rw [norm_one]
              gcongr
              exact (Finset.sum_le_sum hblock_bd).trans_eq (by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
          _ ≤ 1 + (4 * Real.log (|t| + 2) / Real.log 2) * ((C_weyl * (2 : ℝ) ^ ℓ + 30) *
                |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                (Real.log (|t| + 2)) ^ ℓ) := by gcongr
          _ = 1 + (4 * (C_weyl * (2 : ℝ) ^ ℓ + 30) / Real.log 2) *
                |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                (Real.log (|t| + 2)) ^ (ℓ + 1) := by rw [pow_succ]; ring
      have htri := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
      have hconst12 : (12 : ℝ) ≤ (12 / Real.log 3) *
          |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) * (Real.log (|t| + 2)) ^ (ℓ + 1) := by
        calc (12 : ℝ) = (12 / Real.log 3) * 1 * Real.log 3 := by
              rw [mul_one, div_mul_cancel₀ _ hlog3.ne']
          _ ≤ (12 / Real.log 3) * |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
                (Real.log (|t| + 2)) ^ (ℓ + 1) := by
              gcongr
              exact hlog_ge3.trans (le_self_pow₀ hlog_ge1 (by omega))
      calc ‖riemannZeta s‖ ≤ 12 + (4 * (C_weyl * (2 : ℝ) ^ ℓ + 30) / Real.log 2) *
              |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
              (Real.log (|t| + 2)) ^ (ℓ + 1) := by linarith
        _ ≤ (12 / Real.log 3 + 4 * (C_weyl * (2 : ℝ) ^ ℓ + 30) / Real.log 2) *
              |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
              (Real.log (|t| + 2)) ^ (ℓ + 1) := by linarith
        _ ≤ C_big * |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
              (Real.log (|t| + 2)) ^ (ℓ + 1) := by
              gcongr
              exact le_max_right _ _

end RiemannZeta
