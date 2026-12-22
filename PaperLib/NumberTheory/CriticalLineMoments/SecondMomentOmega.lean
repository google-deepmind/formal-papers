/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Defs

import PaperLib.NumberTheory.RiemannZeta.CriticalLineMoments.ComplexLaplaceEnergy
import PaperLib.NumberTheory.RiemannZeta.CriticalLineMoments.ComplexLaplaceMellin
import PaperLib.NumberTheory.RiemannZeta.CriticalLineMoments.VoronoiMellinLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Good's Critical-Line Second-Moment Omega Theorem

This module proves Good's (1977) $\Omega(T^{1/4})$ lower bound for the critical-line
second-moment error term $E(T) = \int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt - H(T)$
unconditionally under standard Lean axioms, establishes general $\Omega$/little-$o$ and
power-exponent terminal properties, and derives quantitative lower-bound consequences.

## Main results

- `RiemannZeta.good_secondMoment_omega`: Good's (1977) theorem that
  $E(T) = \int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt - H(T)$ is not $o(T^{1/4})$ as
  $T \to \infty$, i.e., $E(T) = \Omega(T^{1/4})$, proved under standard Lean axioms.
- `RiemannZeta.exists_pos_frequently_lt_norm_iff_not_isLittleO`,
  `RiemannZeta.not_isBigO_rpow_of_not_isLittleO_rpow`,
  `RiemannZeta.hardyLittlewoodMain_isEquivalent_mul_log`: general $\Omega$-characterization,
  exponent-terminal criterion, and main-term asymptotic proved under standard Lean axioms.
- `RiemannZeta.exists_pos_frequently_le_abs_zetaMeanSq_sub_hardyLittlewoodMain`,
  `RiemannZeta.not_zetaMeanSq_sub_hardyLittlewoodMain_isBigO_of_lt_quarter`:
  quantitative lower-bound and terminal-exponent consequences.

## References

- A. Good (1977), *Ein $\Omega$-Resultat für das quadratische Mittel der Riemannschen Zetafunktion
  auf der kritischen Linie*, Invent. Math. 41 (3), 233–251.
- E. C. Titchmarsh (1986), *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University
  Press, Chapter VII.
* Jan Moser, *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the
  $ζ$-Platonic cube form of equivalent of the Fermat-Wiles theorem*, arXiv:2610.37723 (2026)
  (source licensed under CC BY 4.0).
-/

open Asymptotics Complex Filter MeasureTheory Real Set Topology

namespace RiemannZeta

open PaperLib.RiemannZeta

public section

/-! ### 1. Good's Critical-Line Second-Moment $\Omega$-Theorem -/

/-- **Good's critical-line second-moment $\Omega$-theorem** (proved under standard Lean axioms):
the remainder
$E(T) = \int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt -
\bigl(T \log T + (2\gamma - 1 - \log(2\pi)) T\bigr)$ satisfies $E(T) = \Omega(T^{1/4})$ as
$T \to \infty$, i.e., $E(T)$ is not $o(T^{1/4})$.

Reference: A. Good (1977), *Ein $\Omega$-Resultat für das quadratische Mittel der Riemannschen
Zetafunktion auf der kritischen Linie*, Invent. Math. 41 (3), 233–251; see also
E. C. Titchmarsh (1986), *The Theory of the Riemann Zeta-Function*, 2nd ed., Chapter VII. -/
theorem good_secondMoment_omega :
    ¬ ((fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =o[atTop]
      fun T : ℝ ↦ T ^ (1 / 4 : ℝ)) := by
  intro hlo
  have h_energy := intervalIntegral_norm_zetaRemainderLaplace_sq_isLittleO hlo
  obtain ⟨C_mellin, hCmellin_pos, h_mellin⟩ := exists_complexLaplace_mellin_error_le
  obtain ⟨c_vor, δ₀, hc_vor, hδ₀, hδ₀_le, h_vor⟩ := exists_voronoi_lower_bound
  let κ : ℝ := c_vor / (8 * C_mellin + 1)
  have hκ_pos : 0 < κ := by positivity
  let δ₁ : ℝ := min δ₀ (κ ^ 4)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (pow_pos hκ_pos 4)
  have h_ev := Asymptotics.isLittleO_iff.mp h_energy (by positivity : (0 : ℝ) < c_vor ^ 2 / 64)
  have h_both := h_ev.and (Ioo_mem_nhdsGT hδ₁_pos)
  obtain ⟨δ, h_upper, hδ_pos, hδ_lt⟩ := h_both.exists
  have hδ_lt_δ₀ : δ < δ₀ := hδ_lt.trans_le (min_le_left _ _)
  have hδ_lt_κ : δ < κ ^ 4 := hδ_lt.trans_le (min_le_right _ _)
  have hδ_16 : δ < 1 / 16 := hδ_lt_δ₀.trans_le hδ₀_le
  have hsqrt_lt : Real.sqrt δ < 1 / 4 := by
    have hlt : δ < (1 / 4 : ℝ) ^ 2 := hδ_16.trans_eq (by norm_num)
    exact (Real.sqrt_lt' (by norm_num)).mpr hlt
  have h_ab : (1 : ℝ) * Real.sqrt δ ≤ (3 / 2 : ℝ) * Real.sqrt δ :=
    mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have h_rpow_quarter : δ ^ (1 / 4 : ℝ) < κ := by
    have h1 : (δ ^ (1 / 4 : ℝ)) ^ 4 = δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
      norm_num
    have h2 : (δ ^ (1 / 4 : ℝ)) ^ 4 < κ ^ 4 := h1.symm ▸ hδ_lt_κ
    by_contra! hge
    have hpow := pow_le_pow_left₀ hκ_pos.le hge 4
    linarith [h2, hpow]
  have h_log_le : Real.log (1 / δ) ≤ 4 * δ ^ (-(1 / 4 : ℝ)) := by
    let u : ℝ := δ ^ (-(1 / 4 : ℝ))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hδ_pos _
    have hu4 : u ^ (4 : ℕ) = 1 / δ := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le,
        show (-(1 / 4 : ℝ)) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [← hu4, Real.log_pow]
    have hlog_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    push_cast
    linarith
  have h_mellin_bd : C_mellin * Real.log (1 / δ) ≤ (c_vor / 2) * δ ^ (-(1 / 2 : ℝ)) := by
    have hsplit : δ ^ (-(1 / 4 : ℝ)) = δ ^ (1 / 4 : ℝ) * δ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hδ_pos]
      congr 1
      norm_num
    have hκ_bd : 4 * C_mellin * δ ^ (1 / 4 : ℝ) ≤ c_vor / 2 := by
      have h1 : 4 * C_mellin * κ ≤ c_vor / 2 := by
        dsimp only [κ]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2 : 4 * C_mellin * δ ^ (1 / 4 : ℝ) ≤ 4 * C_mellin * κ :=
        mul_le_mul_of_nonneg_left h_rpow_quarter.le (by positivity)
      linarith
    calc C_mellin * Real.log (1 / δ)
        ≤ C_mellin * (4 * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_log_le hCmellin_pos.le
      _ = (4 * C_mellin * δ ^ (1 / 4 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) := by rw [hsplit]; ring
      _ ≤ (c_vor / 2) * δ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hκ_bd (Real.rpow_nonneg hδ_pos.le _)
  have h_ptwise : ∀ α ∈ Set.Icc ((1 : ℝ) * Real.sqrt δ) ((3 / 2 : ℝ) * Real.sqrt δ),
      (c_vor ^ 2 / 16) * δ ^ (-2 : ℝ) ≤ ‖zetaRemainderLaplace δ α‖ ^ 2 := by
    intro α hα
    have hα_lo : Real.sqrt δ ≤ α := by linarith [hα.1]
    have hα_hi : α ≤ (3 / 2 : ℝ) * Real.sqrt δ := hα.2
    have hα_pos : 0 < α := lt_of_lt_of_le (Real.sqrt_pos.mpr hδ_pos) hα_lo
    have hδα : δ ≤ α := by
      have h1 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
      have h2 : Real.sqrt δ * Real.sqrt δ ≤ 1 * Real.sqrt δ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hα_half : α ≤ 1 / 2 := by linarith
    have h_mel := h_mellin δ α hδ_pos hδ_16 hδα hα_half
    have h_vor_bd := h_vor δ α hδ_pos hδ_lt_δ₀ hα_lo hα_hi
    set z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
    set M : ℂ := ∫ y : ℝ, mellinZetaSqIntegrand
      (Complex.log (complexLaplaceW z)) (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)
    have hexp_ge1 : (1 : ℝ) ≤ ‖Complex.exp (-Complex.I * z / 2)‖ := by
      have hre : (-Complex.I * z / 2).re = α / 2 := by simp [z]
      rw [Complex.norm_exp, hre]
      exact Real.one_le_exp (by linarith)
    have h_mul_vor : c_vor * δ ^ (-(1 / 2 : ℝ)) ≤ ‖Complex.exp (-Complex.I * z / 2) * M‖ := by
      rw [norm_mul]
      calc c_vor * δ ^ (-(1 / 2 : ℝ))
          = 1 * (c_vor * δ ^ (-(1 / 2 : ℝ))) := (one_mul _).symm
        _ ≤ ‖Complex.exp (-Complex.I * z / 2)‖ * ‖M‖ :=
            mul_le_mul hexp_ge1 h_vor_bd (by positivity) (by positivity)
    have h_rev := norm_sub_norm_le
      (Complex.exp (-Complex.I * z / 2) * M) (z * zetaRemainderLaplace δ α)
    rw [norm_sub_rev] at h_rev
    have h_prod_lo : (c_vor / 2) * δ ^ (-(1 / 2 : ℝ)) ≤ ‖z * zetaRemainderLaplace δ α‖ := by
      linarith [show ‖z * zetaRemainderLaplace δ α - Complex.exp (-Complex.I * z / 2) * M‖ ≤
        C_mellin * Real.log (1 / δ) from h_mel]
    have hz_sq_le : ‖z‖ ^ 2 ≤ 4 * δ := by
      have hnormSq : ‖z‖ ^ 2 = δ ^ 2 + α ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [z, sq]
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
      have hα_sq : α ^ 2 ≤ (9 / 4 : ℝ) * δ := by
        have h1 : α ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
        have h2 : ((3 / 2 : ℝ) * Real.sqrt δ) ^ 2 = (9 / 4 : ℝ) * δ := by
          rw [mul_pow, Real.sq_sqrt hδ_pos.le]; ring
        linarith
      linarith
    have h_sq_lo : (c_vor ^ 2 / 4) * δ ^ (-1 : ℝ) ≤ ‖z‖ ^ 2 * ‖zetaRemainderLaplace δ α‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) h_prod_lo 2
      rw [norm_mul, mul_pow] at h1
      have hrpow_sq : (δ ^ (-(1 / 2 : ℝ))) ^ 2 = δ ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
        norm_num
      rw [mul_pow, hrpow_sq] at h1
      linarith
    have h_four_δ : (c_vor ^ 2 / 4) * δ ^ (-1 : ℝ) ≤ (4 * δ) * ‖zetaRemainderLaplace δ α‖ ^ 2 :=
      h_sq_lo.trans (mul_le_mul_of_nonneg_right hz_sq_le (sq_nonneg _))
    have hδ_neg2 : δ ^ (-1 : ℝ) * δ⁻¹ = δ ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hδ_pos]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right h_four_δ (inv_pos.mpr (mul_pos four_pos hδ_pos)).le
    have hlhs : ((c_vor ^ 2 / 4) * δ ^ (-1 : ℝ)) * (4 * δ)⁻¹ = (c_vor ^ 2 / 16) * δ ^ (-2 : ℝ) := by
      rw [mul_inv, show (c_vor ^ 2 / 4) * δ ^ (-1 : ℝ) * ((4 : ℝ)⁻¹ * δ⁻¹) =
          (c_vor ^ 2 / 16) * (δ ^ (-1 : ℝ) * δ⁻¹) by ring, hδ_neg2]
    have hrhs : (4 * δ * ‖zetaRemainderLaplace δ α‖ ^ 2) * (4 * δ)⁻¹ =
        ‖zetaRemainderLaplace δ α‖ ^ 2 := by
      field_simp [hδ_pos.ne']
    linarith
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (c_vor ^ 2 / 16) * δ ^ (-2 : ℝ)) volume
      ((1 : ℝ) * Real.sqrt δ) ((3 / 2 : ℝ) * Real.sqrt δ) :=
    intervalIntegrable_const
  have hint_lap : IntervalIntegrable (fun α : ℝ ↦ ‖zetaRemainderLaplace δ α‖ ^ 2) volume
      ((1 : ℝ) * Real.sqrt δ) ((3 / 2 : ℝ) * Real.sqrt δ) :=
    ((continuous_zetaRemainderLaplace hδ_pos).norm.pow 2).intervalIntegrable _ _
  have h_int_lo : (c_vor ^ 2 / 32) * δ ^ (-(3 / 2 : ℝ)) ≤
      ∫ α in ((1 : ℝ) * Real.sqrt δ)..((3 / 2 : ℝ) * Real.sqrt δ),
        ‖zetaRemainderLaplace δ α‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on h_ab hint_const hint_lap h_ptwise
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h_len : (3 / 2 : ℝ) * Real.sqrt δ - (1 : ℝ) * Real.sqrt δ =
        (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      ring
    have hrpow_comb : δ ^ (1 / 2 : ℝ) * δ ^ (-2 : ℝ) = δ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hδ_pos]
      norm_num
    rw [h_len] at hmono
    have h_eq : ((1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * ((c_vor ^ 2 / 16) * δ ^ (-2 : ℝ)) =
        (c_vor ^ 2 / 32) * δ ^ (-(3 / 2 : ℝ)) := by
      calc ((1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * ((c_vor ^ 2 / 16) * δ ^ (-2 : ℝ))
          = (c_vor ^ 2 / 32) * (δ ^ (1 / 2 : ℝ) * δ ^ (-2 : ℝ)) := by ring
        _ = (c_vor ^ 2 / 32) * δ ^ (-(3 / 2 : ℝ)) := by rw [hrpow_comb]
    linarith
  have h_int_nn : 0 ≤ ∫ α in ((1 : ℝ) * Real.sqrt δ)..((3 / 2 : ℝ) * Real.sqrt δ),
      ‖zetaRemainderLaplace δ α‖ ^ 2 :=
    intervalIntegral.integral_nonneg h_ab fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg h_int_nn, Real.norm_of_nonneg (Real.rpow_nonneg hδ_pos.le _)] at h_upper
  have h_diff : (c_vor ^ 2 / 64) * δ ^ (-(3 / 2 : ℝ)) ≤ 0 := by linarith
  have h_pos_prod : 0 < (c_vor ^ 2 / 64) * δ ^ (-(3 / 2 : ℝ)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hδ_pos _)
  linarith [h_diff, h_pos_prod]

/-! ### 2. Standard-Axiom $\Omega$-Characterization, Terminal Exponent, and Main-Term Asymptotic -/

/-- General filter-theoretic characterization of Hardy–Littlewood $\Omega$-bounds:
`¬ (f =o[l] g)` iff there exists `c > 0` such that `c * ‖g x‖ < ‖f x‖` frequently along `l`. -/
theorem exists_pos_frequently_lt_norm_iff_not_isLittleO
    {α : Type*} {E : Type*} {F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (l : Filter α) (f : α → E) (g : α → F) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ < ‖f x‖) ↔ ¬ (f =o[l] g) := by
  rw [isLittleO_iff]
  push Not
  rfl

/-- General exponent-terminal lemma: if `f` is not $o(T^\alpha)$ as $T \to \infty$, then `f`
cannot be $O(T^\beta)$ for any strictly smaller exponent $\beta < \alpha$. -/
theorem not_isBigO_rpow_of_not_isLittleO_rpow {f : ℝ → ℝ} {α β : ℝ} (hβα : β < α)
    (hf : ¬ (f =o[atTop] fun T : ℝ ↦ T ^ α)) :
    ¬ (f =O[atTop] fun T : ℝ ↦ T ^ β) := by
  intro hO
  have hlo : (fun T : ℝ ↦ T ^ β) =o[atTop] fun T : ℝ ↦ T ^ α := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
      exact absurd h0 (Real.rpow_pos_of_pos hT _).ne'
    · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hβα)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [neg_sub, Real.rpow_sub hT]
  exact hf (hO.trans_isLittleO hlo)

/-- Leading-order asymptotic of the Hardy–Littlewood main term:
`hardyLittlewoodMain T ~ T * Real.log T` as $T \to \infty$, proved under standard Lean axioms. -/
theorem hardyLittlewoodMain_isEquivalent_mul_log :
    hardyLittlewoodMain ~[atTop] fun T : ℝ ↦ T * Real.log T := by
  let c₀ : ℝ := 2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)
  have hconst_o : (fun _ : ℝ ↦ c₀) =o[atTop] Real.log :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
  have hmul_o : (fun T : ℝ ↦ c₀ * T) =o[atTop] fun T : ℝ ↦ T * Real.log T := by
    have h1 := hconst_o.mul_isBigO (isBigO_refl (fun T : ℝ ↦ T) atTop)
    exact h1.congr' (EventuallyEq.refl _ _) (Eventually.of_forall fun T ↦ mul_comm _ _)
  rw [Asymptotics.IsEquivalent]
  refine hmul_o.congr' (Eventually.of_forall fun T ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only [Pi.sub_apply]
  rw [hardyLittlewoodMain_def]
  dsimp only [c₀]
  ring

/-! ### 3. Quantitative Lower-Bound and Terminal-Exponent Consequences -/

/-- Explicit $\Omega(T^{1/4})$ frequency witness for the critical-line remainder: there exists
$c > 0$ such that $\lvert \zeta\text{-meanSq}(T) - H(T) \rvert \ge c T^{1/4}$ for arbitrarily
large $T$. -/
theorem exists_pos_frequently_le_abs_zetaMeanSq_sub_hardyLittlewoodMain :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ T : ℝ in atTop,
      c * T ^ (1 / 4 : ℝ) ≤ |zetaMeanSq T - hardyLittlewoodMain T| := by
  obtain ⟨c, hc_pos, hfreq⟩ :=
    (exists_pos_frequently_lt_norm_iff_not_isLittleO atTop
      (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T)
      (fun T : ℝ ↦ T ^ (1 / 4 : ℝ))).mpr good_secondMoment_omega
  refine ⟨c, hc_pos, ?_⟩
  refine (hfreq.and_eventually (eventually_gt_atTop (0 : ℝ))).mono fun T ⟨hT_lt, hT_pos⟩ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hT_pos.le _)] at hT_lt
  exact hT_lt.le

/-- Exact-terminal property of Good's exponent $1/4$: the critical-line remainder
`zetaMeanSq T - hardyLittlewoodMain T` cannot be $O(T^\theta)$ for any $\theta < 1/4$. -/
theorem not_zetaMeanSq_sub_hardyLittlewoodMain_isBigO_of_lt_quarter {θ : ℝ}
    (hθ : θ < 1 / 4) :
    ¬ ((fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ θ) :=
  not_isBigO_rpow_of_not_isLittleO_rpow hθ good_secondMoment_omega

end

end RiemannZeta
