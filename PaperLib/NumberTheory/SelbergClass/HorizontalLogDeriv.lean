/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergClass.BilateralFourier
public import PaperLib.NumberTheory.SelbergClass.ZeroDensity

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Horizontal Logarithmic-Derivative Bounds Avoiding Zeros in the Selberg Class

Horizontal contour bounds for the logarithmic derivative $\xi_F'/\xi_F$ of completed
$L$-functions $F$ in the Selberg class $\mathcal{S}$:

- `IsSelbergClass.exists_norm_logDeriv_xiFunction_le_log_sq`: for every $F \in \mathcal{S}$,
  there exists $C > 0$ such that for every $k \in \mathbb{N}$ there is a height
  $T \in [k, k + 1]$ avoiding all zero ordinates of $\xi_F$ with
  $$\|(\xi_F'/\xi_F)(x \pm i T)\| \le C \log^2(k + 4) \qquad (-1 \le x \le 2),$$
  proved via vertical Stirling bounds, Phragmén–Lindelöf on $[-5, 6]$, Borel–Carathéodory on
  a locally logarithm-free factorization of $\xi_F$, and pigeonhole separation from zeros.

## References

* Michael Farmer, *Strong multiplicity one for the Selberg class*, arXiv:2101.02771 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace SelbergClass

namespace SelbergLFunction

section HorizontalBound

variable {F : SelbergLFunction}

private lemma one_le_two_mul_log_add_two (t : ℝ) : (1 : ℝ) ≤ 2 * Real.log (|t| + 2) := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ |t| + 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ), abs_nonneg t]
  linarith [(Real.le_log_iff_exp_le (by positivity)).mpr hexp]

private lemma xiFunction_analyticOrderAt_ne_top (hF : F.IsSelbergClass) (z : ℂ) :
    analyticOrderAt F.xiFunction z ≠ ⊤ := fun htop ↦
  hF.xiFunction_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hF.xiEntire.analyticAt).mp htop)
      2)

private lemma xiFunction_divisor_toNat_eq (hF : F.IsSelbergClass) (z : ℂ) :
    (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat = analyticOrderNatAt F.xiFunction z ∧
      (F.xiFunction z = 0 ↔ 0 < (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat) := by
  have hmer : MeromorphicOn F.xiFunction Set.univ :=
    fun w _ ↦ (hF.xiEntire.analyticAt w).meromorphicAt
  have hntop := xiFunction_analyticOrderAt_ne_top hF z
  have hdiv : (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat =
      analyticOrderNatAt F.xiFunction z := by
    rw [MeromorphicOn.divisor_apply hmer (Set.mem_univ z),
      (hF.xiEntire.analyticAt z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hntop]; simp
  refine ⟨hdiv, ?_⟩; rw [hdiv]; constructor
  · intro hz0; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hne0 : analyticOrderAt F.xiFunction z ≠ 0 := by
      rw [ne_eq, analyticOrderAt_eq_zero]; push Not; exact ⟨hF.xiEntire.analyticAt z, hz0⟩
    exact hne0 (by rw [← Nat.cast_analyticOrderNatAt hntop, h0, Nat.cast_zero])
  · intro hpos; by_contra hne
    have h0 : analyticOrderAt F.xiFunction z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
    simp [analyticOrderNatAt, h0] at hpos

private lemma norm_LSeries_term_eq (c : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term c s n‖ = if n = 0 then 0 else ‖c n‖ * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    simp [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]

private lemma norm_LSeries_le_tsum {c : ℕ → ℂ} {s : ℂ} (hs : s.re ≠ 0)
    (hsum : LSeriesSummable c s) :
    ‖LSeries c s‖ ≤ ∑' n : ℕ, ‖c n‖ * (n : ℝ) ^ (-s.re) :=
  (norm_tsum_le_tsum_norm hsum.norm).trans_eq (tsum_congr fun n ↦ by
    rw [norm_LSeries_term_eq]; rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (neg_ne_zero.mpr hs)]
    · simp [hn])

private lemma im_mul_arg_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Real.pi / 2 * |w.im| - w.re ≤ w.im * w.arg ∧ w.im * w.arg ≤ Real.pi / 2 * |w.im| := by
  have hpos : ∀ (x y : ℝ), 0 < x → 0 < y →
      Real.pi / 2 * y - x ≤ y * ((x : ℂ) + (y : ℂ) * I).arg ∧
        y * ((x : ℂ) + (y : ℂ) * I).arg ≤ Real.pi / 2 * y := fun x y hx hy ↦ by
    rw [Complex.arg_add_mul_I_of_pos hy]
    have h1 : 0 ≤ Real.arctan (x / y) := (Real.arctan_pos.mpr (div_pos hx hy)).le
    have h2 : y * Real.arctan (x / y) ≤ x :=
      (mul_le_mul_of_nonneg_left (Real.arctan_le_self (div_nonneg hx.le hy.le)) hy.le).trans_eq
        (mul_div_cancel₀ x hy.ne')
    constructor <;> nlinarith
  rcases lt_trichotomy w.im 0 with hy_neg | hy_zero | hy_pos
  · have hmy : 0 < -w.im := neg_pos.mpr hy_neg
    let z₀ : ℂ := (w.re : ℂ) + ((-w.im : ℝ) : ℂ) * I
    have hconj_eq : w = starRingEnd ℂ z₀ := by apply Complex.ext <;> simp [z₀]
    have harg_w : w.arg = -z₀.arg := by
      rw [hconj_eq, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦
        absurd h (Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [z₀, hmy.ne']))).ne]
    rw [abs_of_neg hy_neg, harg_w, show w.im * -z₀.arg = (-w.im) * z₀.arg by ring]
    exact hpos w.re (-w.im) hw hmy
  · simp [hy_zero, hw.le]
  · have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp
    rw [abs_of_pos hy_pos, congrArg Complex.arg hw_eq]; exact hpos w.re w.im hw hy_pos

private lemma exists_vertical_gamma_prod_bounds (hF : F.IsSelbergClass) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ c₂ A : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ A ∧ ∀ b : ℝ,
      c₁ * (|b| + 2) ^ (-A) * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) ≤
        (∏ j : Fin F.numGamma,
          ‖Complex.Gamma ((F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j)‖) ∧
      (∏ j : Fin F.numGamma,
          ‖Complex.Gamma ((F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j)‖) ≤
        c₂ * (|b| + 2) ^ A * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := by
  have hγ_j : ∀ j : Fin F.numGamma, ∃ c₁j c₂j A_j : ℝ, 0 < c₁j ∧ 0 < c₂j ∧ 0 ≤ A_j ∧ ∀ b : ℝ,
      c₁j * (|b| + 2) ^ (-A_j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) ≤
        ‖Complex.Gamma ((F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j)‖ ∧
      ‖Complex.Gamma ((F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j)‖ ≤
        c₂j * (|b| + 2) ^ A_j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := fun j ↦ by
    set α_j : ℝ := F.gammaScale j * a + (F.gammaShift j).re
    have hα_pos : 0 < α_j :=
      add_pos_of_pos_of_nonneg (mul_pos (hF.gammaScale_pos j) ha) (hF.gammaShift_re_nonneg j)
    obtain ⟨k₁, k₂, hk₁, hk₂, hst⟩ := Complex.exists_vertical_Gamma_bounds α_j
    let g_j : ℝ → ℝ := fun u ↦ ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖
    have hg_cont : Continuous g_j := Continuous.norm (continuous_iff_continuousAt.mpr fun u ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
        (f := fun v : ℝ ↦ (α_j : ℂ) + (v : ℂ) * I) (by fun_prop))
    obtain ⟨u_min, _, hu_min⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by norm_num⟩ hg_cont.continuousOn
    obtain ⟨u_max, _, hu_max⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, by norm_num⟩ hg_cont.continuousOn
    have hm_pos : 0 < g_j u_min := norm_pos_iff.mpr (Complex.Gamma_ne_zero fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
    set M_K : ℝ := max (g_j u_max) 1; set μ_im : ℝ := |(F.gammaShift j).im|
    set A_j : ℝ := |α_j - 1 / 2| + 1; have hAj_nn : 0 ≤ A_j := by dsimp [A_j]; positivity
    set K_j : ℝ := F.gammaScale j + μ_im + 1
    have hKj_pos : 0 < K_j := by dsimp [K_j]; have := hF.gammaScale_pos j; positivity
    set c₁j : ℝ := min (k₁ * K_j ^ (-A_j) * Real.exp (-Real.pi * μ_im / 2)) (g_j u_min)
    set c₂j : ℝ := max (k₂ * K_j ^ A_j * Real.exp (Real.pi * μ_im / 2))
      (M_K * Real.exp (Real.pi * (1 + μ_im) / 2))
    refine ⟨c₁j, c₂j, A_j, lt_min (by positivity) hm_pos,
      lt_of_lt_of_le (by positivity) (le_max_left _ _), hAj_nn, fun b ↦ ?_⟩
    set u : ℝ := F.gammaScale j * b + (F.gammaShift j).im
    set E_b : ℝ := Real.exp (-Real.pi * F.gammaScale j * |b| / 2)
    rw [show (F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j =
        (α_j : ℂ) + (u : ℂ) * I by apply Complex.ext <;> simp [α_j, u]]
    have htri : |u| ≤ F.gammaScale j * |b| + μ_im :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (hF.gammaScale_pos j)])
    have hlam_abs : F.gammaScale j * |b| ≤ |u| + μ_im := by
      have h2 := congrArg abs (show F.gammaScale j * b = u - (F.gammaShift j).im by dsimp [u]; ring)
      rw [abs_mul, abs_of_pos (hF.gammaScale_pos j)] at h2; linarith [abs_sub u (F.gammaShift j).im]
    by_cases hu1 : 1 ≤ |u|
    · have hu_le : |u| ≤ K_j * (|b| + 2) := by
        dsimp only [K_j]
        nlinarith [abs_nonneg b, abs_nonneg (F.gammaShift j).im, (hF.gammaScale_pos j).le]
      have hpow_lo : K_j ^ (-A_j) * (|b| + 2) ^ (-A_j) ≤ |u| ^ (α_j - 1 / 2) :=
        ((Real.mul_rpow hKj_pos.le (by positivity)).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos (by positivity) hu_le (by linarith))).trans
          (Real.rpow_le_rpow_of_exponent_le hu1 (by
            have := neg_le_abs (α_j - 1 / 2); dsimp [A_j]; linarith))
      have hpow_hi : |u| ^ (α_j - 1 / 2) ≤ K_j ^ A_j * (|b| + 2) ^ A_j :=
        (Real.rpow_le_rpow_of_exponent_le hu1
          (by dsimp [A_j]; linarith [le_abs_self (α_j - 1 / 2)])).trans
          ((Real.rpow_le_rpow (abs_nonneg _) hu_le hAj_nn).trans_eq
            (Real.mul_rpow hKj_pos.le (by positivity)))
      refine ⟨?_, ?_⟩
      · calc c₁j * (|b| + 2) ^ (-A_j) * E_b
            ≤ (k₁ * K_j ^ (-A_j) * Real.exp (-Real.pi * μ_im / 2)) *
                (|b| + 2) ^ (-A_j) * E_b := by gcongr; exact min_le_left _ _
          _ = k₁ * (K_j ^ (-A_j) * (|b| + 2) ^ (-A_j)) *
                (Real.exp (-Real.pi * μ_im / 2) * E_b) := by ring
          _ ≤ k₁ * |u| ^ (α_j - 1 / 2) * Real.exp (-Real.pi * |u| / 2) := by
              gcongr; dsimp only [E_b]; rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          _ ≤ ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖ := (hst u hu1).1
      · calc ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖
            ≤ k₂ * |u| ^ (α_j - 1 / 2) * Real.exp (-Real.pi * |u| / 2) := (hst u hu1).2
          _ ≤ k₂ * (K_j ^ A_j * (|b| + 2) ^ A_j) * (Real.exp (Real.pi * μ_im / 2) * E_b) := by
              gcongr; dsimp only [E_b]; rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          _ = (k₂ * K_j ^ A_j * Real.exp (Real.pi * μ_im / 2)) * (|b| + 2) ^ A_j * E_b := by ring
          _ ≤ c₂j * (|b| + 2) ^ A_j * E_b := by gcongr; exact le_max_left _ _
    · push Not at hu1
      have hMK_nn : 0 ≤ M_K := zero_le_one.trans (le_max_right _ _)
      refine ⟨?_, ?_⟩
      · calc c₁j * (|b| + 2) ^ (-A_j) * E_b ≤ g_j u_min * 1 * 1 :=
              mul_le_mul (mul_le_mul (min_le_right _ _)
                (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg b]) (by linarith))
                (Real.rpow_nonneg (by positivity) _) (by positivity))
                (by dsimp only [E_b]; rw [Real.exp_le_one_iff]
                    have := mul_nonneg Real.pi_pos.le
                      (mul_nonneg (hF.gammaScale_pos j).le (abs_nonneg b)); linarith)
                (Real.exp_nonneg _) (by positivity)
          _ ≤ ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖ := by
              simpa [g_j] using hu_min (abs_le.mp hu1.le)
      · calc ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖ ≤ M_K :=
              (hu_max (abs_le.mp hu1.le)).trans (le_max_left _ _)
          _ ≤ M_K * (|b| + 2) ^ A_j * (Real.exp (Real.pi * (1 + μ_im) / 2) * E_b) := by
              simpa using mul_le_mul
                (mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith [abs_nonneg b]) hAj_nn)
                  hMK_nn)
                (by dsimp only [E_b]; rw [← Real.exp_add, Real.one_le_exp_iff]
                    nlinarith [Real.pi_pos])
                zero_le_one (by positivity)
          _ = (M_K * Real.exp (Real.pi * (1 + μ_im) / 2)) * (|b| + 2) ^ A_j * E_b := by ring
          _ ≤ c₂j * (|b| + 2) ^ A_j * E_b := by gcongr; exact le_max_right _ _
  choose c₁j c₂j A_j hc₁j hc₂j hA_j hγ_bd using hγ_j
  refine ⟨∏ j : Fin F.numGamma, c₁j j, ∏ j : Fin F.numGamma, c₂j j, ∑ j : Fin F.numGamma, A_j j,
    Finset.prod_pos fun j _ ↦ hc₁j j, Finset.prod_pos fun j _ ↦ hc₂j j,
    Finset.sum_nonneg fun j _ ↦ hA_j j, fun b ↦ ?_⟩
  have hfac : ∀ (c A_fn : Fin F.numGamma → ℝ),
      (∏ j : Fin F.numGamma,
        (c j * (|b| + 2) ^ A_fn j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2))) =
      (∏ j : Fin F.numGamma, c j) * (|b| + 2) ^ (∑ j : Fin F.numGamma, A_fn j) *
        Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := fun c A_fn ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < |b| + 2), ← Real.exp_sum, degree_def]
    congr 2; simp_rw [show ∀ j : Fin F.numGamma, -Real.pi * F.gammaScale j * |b| / 2 =
      (-Real.pi * |b| / 2) * F.gammaScale j by intro j; ring, ← Finset.mul_sum]; ring
  refine ⟨?_, (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun j _ ↦ (hγ_bd j b).2).trans_eq (hfac c₂j A_j)⟩
  calc (∏ j : Fin F.numGamma, c₁j j) * (|b| + 2) ^ (-∑ j : Fin F.numGamma, A_j j) *
        Real.exp (-Real.pi * (F.degree / 2) * |b| / 2)
      = ∏ j : Fin F.numGamma,
          (c₁j j * (|b| + 2) ^ (-A_j j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2)) := by
        rw [hfac, Finset.sum_neg_distrib]
    _ ≤ _ := Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
        (hc₁j j).le (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _))
        fun j _ ↦ (hγ_bd j b).1

private lemma exists_xiFunction_strip_bound_neg5_6 (hF : F.IsSelbergClass) :
    ∃ C_up A_fin : ℝ, 0 < C_up ∧ 0 ≤ A_fin ∧ ∀ z : ℂ, z.re ∈ Icc (-5 : ℝ) 6 →
      ‖F.xiFunction z‖ ≤ C_up * (|z.im| + 2) ^ A_fin *
        Real.exp (-Real.pi * (F.degree / 2) * |z.im| / 2) := by
  set C_L6 : ℝ := max (∑' n : ℕ, ‖F.coeff n‖ * (n : ℝ) ^ (-6 : ℝ)) 1
  obtain ⟨_, C_γ6, A_γ6, _, hC_γ6, hA_γ6, hγ6⟩ :=
    exists_vertical_gamma_prod_bounds hF (by norm_num : (0 : ℝ) < 6)
  set C₆ : ℝ := (11 : ℝ) ^ (2 * F.poleOrder) * F.conductor ^ (6 : ℝ) * C_γ6 * C_L6
  set A₆ : ℝ := (2 * F.poleOrder : ℕ) + A_γ6
  have hA₆_nn : 0 ≤ A₆ := by dsimp [A₆]; positivity
  have hbd6 : ∀ b : ℝ, ‖F.xiFunction ((6 : ℂ) + (b : ℂ) * I)‖ ≤
      C₆ * (|b| + 2) ^ A₆ * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := fun b ↦ by
    set s : ℂ := (6 : ℂ) + (b : ℂ) * I; have hs6 : (1 : ℝ) < s.re := by simp [s]
    have hb2_pos : (0 : ℝ) < |b| + 2 := by positivity
    rw [hF.xiFunction_eq_raw_of_one_lt_re hs6, rawXiFunction_def, rawPhiFunction_def,
      gammaFactor_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
    have hpoly : ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder ≤
        (11 : ℝ) ^ (2 * F.poleOrder) * (|b| + 2) ^ ((2 * F.poleOrder : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have h1 : ‖s‖ ≤ 6 + |b| := (Complex.norm_le_abs_re_add_abs_im s).trans_eq (by simp [s])
      have h2 : ‖s - 1‖ ≤ 11 * (|b| + 2) := by
        have := norm_sub_le s 1; simp only [norm_one] at this; linarith [abs_nonneg b]
      have h1' : ‖s‖ ≤ 11 * (|b| + 2) := by linarith [abs_nonneg b]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1' _)
        (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add, ← two_mul, mul_pow])
    have hF_bd : ‖F.funVal s‖ ≤ C_L6 := by
      rw [← hF.dirichlet_eq s hs6]
      exact (norm_LSeries_le_tsum (by simp [s]) (hF.dirichlet_summable s hs6)).trans
        ((le_of_eq (tsum_congr fun n ↦ by simp [s])).trans (le_max_left _ _))
    rw [show ‖(F.conductor : ℂ) ^ s‖ = F.conductor ^ (6 : ℝ) by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hF.conductor_pos]; simp [s]]
    have hQ6 : 0 ≤ F.conductor ^ (6 : ℝ) := Real.rpow_nonneg hF.conductor_pos.le _
    calc ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder *
          (F.conductor ^ (6 : ℝ) *
            (∏ j : Fin F.numGamma,
              ‖Complex.Gamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)‖) *
            ‖F.funVal s‖)
        ≤ ((11 : ℝ) ^ (2 * F.poleOrder) * (|b| + 2) ^ ((2 * F.poleOrder : ℕ) : ℝ)) *
            (F.conductor ^ (6 : ℝ) * (C_γ6 * (|b| + 2) ^ A_γ6 *
              Real.exp (-Real.pi * (F.degree / 2) * |b| / 2)) * C_L6) := by
          gcongr; exact (hγ6 b).2
      _ = C₆ * (|b| + 2) ^ A₆ * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := by
          dsimp only [C₆, A₆]; rw [Real.rpow_add hb2_pos]; ring
  set d2 : ℝ := F.degree / 2; have hd_nn : 0 ≤ d2 := div_nonneg hF.degree_nonneg zero_le_two
  set B : ℝ := A₆ + d2 * 13
  let g : ℂ → ℂ := fun z ↦ F.xiFunction z *
    Complex.exp (-(d2 : ℂ) * (z + 7) * Complex.log (z + 7) - (B : ℂ) * Complex.log (z + 7))
  have hslit : ∀ z : ℂ, -6 < z.re → z + 7 ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hnorm_g : ∀ z : ℂ, -6 < z.re →
      ‖g z‖ = ‖F.xiFunction z‖ * ‖z + 7‖ ^ (-d2 * (z.re + 7) - B) *
        Real.exp (d2 * (z.im * Complex.arg (z + 7))) := fun z hz ↦ by
    dsimp only [g]; rw [norm_mul, Complex.norm_exp, mul_assoc ‖F.xiFunction z‖,
      Real.rpow_def_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hslit z hz))),
      mul_comm (Real.log ‖z + 7‖), ← Real.exp_add]
    congr 2; rw [show -(d2 : ℂ) * (z + 7) =
      ((-d2 * (z.re + 7) : ℝ) : ℂ) + ((-d2 * z.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp]
    simp [Complex.log_re, Complex.log_im]; ring
  have hd_strip : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-5) 6) := by
    have hcl : closure (Complex.re ⁻¹' Ioo (-5 : ℝ) 6) ⊆ {z : ℂ | -6 < z.re} :=
      ((isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
        fun z (hz : z ∈ Complex.re ⁻¹' Ioo (-5 : ℝ) 6) ↦ ⟨hz.1.le, hz.2.le⟩).trans
        fun z (hz : z ∈ Complex.re ⁻¹' Icc (-5 : ℝ) 6) ↦ by
          simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq] at hz ⊢; linarith [hz.1]
    have hd_strip6 : DifferentiableOn ℂ g {z : ℂ | -6 < z.re} := fun z hz ↦ by
      have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (w + 7)) z :=
        (Complex.differentiableAt_log (hslit z hz)).comp z (differentiableAt_id.add_const (7 : ℂ))
      exact ((hF.xiEntire z).mul ((((differentiableAt_id.add_const (7 : ℂ)).const_mul
        (-(d2 : ℂ))).mul hlog).sub (hlog.const_mul (B : ℂ))).cexp).differentiableWithinAt
    exact (hd_strip6.mono hcl).diffContOnCl
  obtain ⟨ρ, _, C_ord, _, hord⟩ :=
    (TauCeti.isFiniteOrder_iff_exists_bound hF.xiEntire.continuous).mp hF.xi_finiteOrder
  set A_ord : ℝ := max ρ 1
  have hgrowth : ∃ A' B' : ℝ,
      g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-5) 6)]
        (fun w ↦ Real.exp (B' * ‖w‖ ^ A')) := by
    refine ⟨A_ord, 1 + Real.pi * d2 / 2, Asymptotics.IsBigO.of_bound (max C_ord 1) ?_⟩
    filter_upwards
      [((tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left).and
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun z hz ↦ hz))]
      with z ⟨hn1, (hz : -5 < z.re ∧ z.re < 6)⟩
    have h7_ge : 2 ≤ ‖z + 7‖ :=
      (by simp; linarith [hz.1] : (2 : ℝ) ≤ (z + 7).re).trans (Complex.re_le_norm _)
    have harg_le : z.im * Complex.arg (z + 7) ≤ Real.pi / 2 * ‖z‖ := by
      have h1 := (im_mul_arg_of_re_pos (by simp; linarith [hz.1] : 0 < (z + 7).re)).2
      simp only [add_im, im_ofNat, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity))
    rw [Real.norm_eq_abs, Real.abs_exp, hnorm_g z (by linarith [hz.1])]
    calc ‖F.xiFunction z‖ * ‖z + 7‖ ^ (-d2 * (z.re + 7) - B) *
          Real.exp (d2 * (z.im * Complex.arg (z + 7)))
        ≤ (C_ord * Real.exp (‖z‖ ^ ρ)) * 1 * Real.exp (d2 * (Real.pi / 2 * ‖z‖)) := by
          gcongr
          · exact hord z
          · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
              have := mul_nonneg hd_nn (by linarith [hz.1] : 0 ≤ z.re + 7); dsimp [B]; linarith)
      _ ≤ max C_ord 1 * Real.exp ((1 + Real.pi * d2 / 2) * ‖z‖ ^ A_ord) := by
          rw [mul_one, mul_assoc, ← Real.exp_add]; gcongr
          · exact le_max_left _ _
          · have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left ρ 1)
            have h2 := mul_le_mul_of_nonneg_left (by
              simpa using Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right ρ 1) :
                ‖z‖ ≤ ‖z‖ ^ A_ord) (by positivity : 0 ≤ Real.pi * d2 / 2)
            linarith [show d2 * (Real.pi / 2 * ‖z‖) = (Real.pi * d2 / 2) * ‖z‖ by ring]
  set C_bd : ℝ := C₆ * (2 : ℝ) ^ A₆ * Real.exp (d2 * 13)
  have hline_bd : ∀ a ∈ ({(-5 : ℝ), 6} : Set ℝ), ∀ w : ℂ, w.re = a → ‖g w‖ ≤ C_bd := by
    intro a ha w hw
    have ha_ge : -5 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    have h7_ge2 : 2 ≤ ‖w + 7‖ :=
      (by simp [hw]; linarith : (2 : ℝ) ≤ (w + 7).re).trans (Complex.re_le_norm _)
    have hb2_le : |w.im| + 2 ≤ 2 * ‖w + 7‖ := by
      have h1 : |w.im| ≤ ‖w + 7‖ := by simpa using Complex.abs_im_le_norm (w + 7)
      linarith
    have harg_hi := (im_mul_arg_of_re_pos (by simp [hw]; linarith : 0 < (w + 7).re)).2
    simp only [add_im, im_ofNat, add_zero] at harg_hi
    rw [hnorm_g w (by linarith)]
    have hC6_nn : 0 ≤ C₆ := by dsimp [C₆]; have := hF.conductor_pos; positivity
    calc ‖F.xiFunction w‖ * ‖w + 7‖ ^ (-d2 * (w.re + 7) - B) *
          Real.exp (d2 * (w.im * Complex.arg (w + 7)))
        ≤ (C₆ * (|w.im| + 2) ^ A₆ * Real.exp (-Real.pi * d2 * |w.im| / 2)) * ‖w + 7‖ ^ (-A₆) *
            (Real.exp (d2 * 13) * Real.exp (Real.pi * d2 * |w.im| / 2)) := by
          refine mul_le_mul (mul_le_mul ?_
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by
              have := mul_nonneg hd_nn (by linarith [hw] : 0 ≤ w.re + 7); dsimp [B]; linarith))
            (Real.rpow_nonneg (by positivity) _) (by positivity))
            (by rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                have := mul_le_mul_of_nonneg_left harg_hi hd_nn
                linarith [Real.pi_pos,
                  show d2 * (Real.pi / 2 * |w.im|) = Real.pi * d2 * |w.im| / 2 by ring])
            (Real.exp_nonneg _) (by positivity)
          rcases ha with rfl | rfl
          · have hfe := congrArg norm (hF.functionalEquation w)
            rw [norm_mul, hF.rootNumber_norm, one_mul, Complex.norm_conj,
              show 1 - starRingEnd ℂ w = (6 : ℂ) + (w.im : ℂ) * I by
                apply Complex.ext <;> simp [hw]
                norm_num] at hfe
            exact hfe.le.trans ((hbd6 w.im).trans_eq (by simp))
          · rw [show w = (6 : ℂ) + (w.im : ℂ) * I by apply Complex.ext <;> simp [hw]]
            exact (hbd6 w.im).trans_eq (by simp)
      _ = C₆ * ((|w.im| + 2) ^ A₆ * ‖w + 7‖ ^ (-A₆)) * Real.exp (d2 * 13) *
            (Real.exp (-Real.pi * d2 * |w.im| / 2) * Real.exp (Real.pi * d2 * |w.im| / 2)) := by
          ring
      _ ≤ C_bd := by
          rw [← Real.exp_add, show -Real.pi * d2 * |w.im| / 2 + Real.pi * d2 * |w.im| / 2 = 0 by
            ring, Real.exp_zero, mul_one]; dsimp only [C_bd]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ hC6_nn) (Real.exp_nonneg _)
          calc (|w.im| + 2) ^ A₆ * ‖w + 7‖ ^ (-A₆)
              ≤ (2 * ‖w + 7‖) ^ A₆ * ‖w + 7‖ ^ (-A₆) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hb2_le hA₆_nn)
                  (Real.rpow_nonneg (by positivity) _)
            _ = (2 : ℝ) ^ A₆ := by rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc,
                ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
  set A_fin : ℝ := d2 * 13 + B
  set C_up : ℝ := C_bd * (15 : ℝ) ^ A_fin * Real.exp (d2 * 13)
  refine ⟨C_up, A_fin, by dsimp [C_up, C_bd, C₆]; have := hF.conductor_pos; positivity,
    by positivity, fun z hz ↦ ?_⟩
  have h7_ge2 : 2 ≤ ‖z + 7‖ :=
    (by simp; linarith [hz.1] : (2 : ℝ) ≤ (z + 7).re).trans (Complex.re_le_norm _)
  have h7_le : ‖z + 7‖ ≤ 15 * (|z.im| + 2) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z + 7)
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero] at h1
    rw [abs_of_pos (by linarith [hz.1] : 0 < z.re + 7)] at h1; linarith [hz.2, abs_nonneg z.im]
  have harg_lo := (im_mul_arg_of_re_pos (by simp; linarith [hz.1] : 0 < (z + 7).re)).1
  simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero] at harg_lo
  have h15_pos : 0 < 15 * (|z.im| + 2) := by linarith [abs_nonneg z.im]
  have hC_bd : 0 ≤ C_bd := by dsimp [C_bd, C₆]; have := hF.conductor_pos; positivity
  rw [show ‖F.xiFunction z‖ = ‖g z‖ * ‖z + 7‖ ^ (d2 * (z.re + 7) + B) *
      Real.exp (-d2 * (z.im * Complex.arg (z + 7))) by
    rw [hnorm_g z (by linarith [hz.1]),
      mul_right_comm (‖F.xiFunction z‖ * _) (Real.exp _) (‖z + 7‖ ^ _),
      mul_assoc (‖F.xiFunction z‖), ← Real.rpow_add (by positivity),
      show -d2 * (z.re + 7) - B + (d2 * (z.re + 7) + B) = 0 by ring, Real.rpow_zero, mul_one,
      mul_assoc (‖F.xiFunction z‖), ← Real.exp_add,
      show d2 * (z.im * Complex.arg (z + 7)) + -d2 * (z.im * Complex.arg (z + 7)) = 0 by ring,
      Real.exp_zero, mul_one]]
  calc ‖g z‖ * ‖z + 7‖ ^ (d2 * (z.re + 7) + B) * Real.exp (-d2 * (z.im * Complex.arg (z + 7)))
      ≤ C_bd * (15 * (|z.im| + 2)) ^ A_fin *
          (Real.exp (d2 * 13) * Real.exp (-Real.pi * d2 * |z.im| / 2)) := by
        refine mul_le_mul (mul_le_mul
          (TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num : (-5 : ℝ) < 6)
            hd_strip hgrowth (hline_bd (-5) (Or.inl rfl)) (hline_bd 6 (Or.inr rfl)) hz)
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have := mul_le_mul_of_nonneg_left (by linarith [hz.2] : z.re + 7 ≤ 13) hd_nn
            dsimp [A_fin]; linarith)).trans
            (Real.rpow_le_rpow (by positivity) h7_le (by positivity)))
          (Real.rpow_nonneg (by positivity) _) (by positivity))
          (by rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have := mul_le_mul_of_nonneg_left harg_lo hd_nn
              have := mul_le_mul_of_nonneg_left (by linarith [hz.2] : z.re + 7 ≤ 13) hd_nn
              linarith [show d2 * (Real.pi / 2 * |z.im| - (z.re + 7)) =
                Real.pi * d2 * |z.im| / 2 - d2 * (z.re + 7) by ring])
          (Real.exp_nonneg _) (mul_nonneg hC_bd (Real.rpow_nonneg h15_pos.le _))
    _ = C_up * (|z.im| + 2) ^ A_fin * Real.exp (-Real.pi * (F.degree / 2) * |z.im| / 2) := by
        dsimp only [C_up, d2]; rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

private lemma exists_xiFunction_ratio_bound_closedBall_four (hF : F.IsSelbergClass) :
    ∃ C_M > 0, ∀ T : ℝ, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ Real.log M₀ ≤ C_M * Real.log (|T| + 2) ∧
      ∀ w ∈ closedBall ((2 : ℂ) + (T : ℂ) * I) 4,
        ‖F.xiFunction w‖ ≤ M₀ * ‖F.xiFunction ((2 : ℂ) + (T : ℂ) * I)‖ := by
  obtain ⟨C_up, A_fin, hC_up, hA_fin, hstrip⟩ := exists_xiFunction_strip_bound_neg5_6 hF
  set d2 : ℝ := F.degree / 2; have hd_nn : 0 ≤ d2 := div_nonneg hF.degree_nonneg zero_le_two
  set C_L2 : ℝ := ∑' n : ℕ, ‖F.logDerivCoeff n‖ * (n : ℝ) ^ (-2 : ℝ)
  obtain ⟨c_γ2, _, A_γ2, hc_γ2, _, hA_γ2, hγ2⟩ := exists_vertical_gamma_prod_bounds hF zero_lt_two
  set c_lo : ℝ := F.conductor ^ (2 : ℝ) * c_γ2 * Real.exp (-C_L2)
  have hc_lo : 0 < c_lo :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hF.conductor_pos _) hc_γ2) (Real.exp_pos _)
  set K_M : ℝ := max (C_up * Real.exp (2 * Real.pi * d2) / c_lo) 1
  set E_tot : ℝ := A_fin + A_γ2; have hE_tot : 0 ≤ E_tot := by dsimp [E_tot]; positivity
  set C_M : ℝ := 2 * Real.log K_M + 8 * E_tot + 1
  refine ⟨C_M, by dsimp [C_M]; have := Real.log_nonneg (le_max_right
    (C_up * Real.exp (2 * Real.pi * d2) / c_lo) 1); positivity, fun T ↦ ?_⟩
  set c : ℂ := (2 : ℂ) + (T : ℂ) * I; set M₀ : ℝ := K_M * (|T| + 10) ^ E_tot
  set E_T : ℝ := Real.exp (-Real.pi * d2 * |T| / 2)
  have hlog2_ge1 := one_le_two_mul_log_add_two T
  refine ⟨M₀, one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_rpow (by linarith [abs_nonneg T]) hE_tot), ?_, fun w hw ↦ ?_⟩
  · change Real.log (K_M * (|T| + 10) ^ E_tot) ≤ C_M * Real.log (|T| + 2)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have h10 : Real.log (|T| + 10) ≤ 4 * Real.log (|T| + 2) := by
      have hsq : |T| + 10 ≤ (|T| + 2) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : 4 ≤ (|T| + 2) ^ 2 := by nlinarith [abs_nonneg T]
        nlinarith [abs_nonneg T, sq_nonneg (|T| + 2)]
      exact (Real.log_le_log (by positivity) hsq).trans_eq (Real.log_rpow (by positivity) 4)
    have hlogK_nn : 0 ≤ Real.log K_M := Real.log_nonneg (le_max_right _ _)
    have hlogT2_nn : 0 ≤ Real.log (|T| + 2) := Real.log_nonneg (by linarith [abs_nonneg T])
    have := mul_le_mul_of_nonneg_left h10 hE_tot; dsimp only [C_M]; nlinarith
  · rw [mem_closedBall, dist_eq_norm] at hw
    have him_diff : |w.im - T| ≤ 4 := by
      simpa [c] using (Complex.abs_im_le_norm (w - c)).trans hw
    have him_up : |w.im| + 2 ≤ |T| + 10 := by
      have := abs_sub_abs_le_abs_sub w.im T; linarith [(abs_le.mp him_diff).2]
    have him_lo : |T| - 4 ≤ |w.im| := by
      have := abs_sub_abs_le_abs_sub T w.im; rw [abs_sub_comm] at this
      linarith [(abs_le.mp him_diff).2]
    have hc_low : c_lo * (|T| + 2) ^ (-A_γ2) * E_T ≤ ‖F.xiFunction c‖ := by
      have hc2 : (1 : ℝ) < c.re := by simp [c]
      rw [hF.xiFunction_eq_raw_of_one_lt_re hc2, rawXiFunction_def, rawPhiFunction_def,
        gammaFactor_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
      have hs1_ge : 1 ≤ ‖c‖ ^ F.poleOrder * ‖c - 1‖ ^ F.poleOrder := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ ((by simp [c] : (1 : ℝ) ≤ c.re).trans (Complex.re_le_norm c)))
        (one_le_pow₀ ((by simp [c]; norm_num : (1 : ℝ) ≤ (c - 1).re).trans (Complex.re_le_norm _)))
      have hL_low : Real.exp (-C_L2) ≤ ‖F.funVal c‖ := by
        rw [← hF.eulerProduct_eq c hc2, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hnorm_le : ‖LSeries F.logDerivCoeff c‖ ≤ C_L2 :=
          (norm_LSeries_le_tsum (by simp [c]) (hF.lSeriesSummable_logDerivCoeff hc2)).trans_eq
            (tsum_congr fun n ↦ by simp [c])
        linarith [neg_abs_le (LSeries F.logDerivCoeff c).re,
          (Complex.abs_re_le_norm (LSeries F.logDerivCoeff c)).trans hnorm_le]
      rw [show ‖(F.conductor : ℂ) ^ c‖ = F.conductor ^ (2 : ℝ) by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hF.conductor_pos]; simp [c]]
      have hQ2 : 0 ≤ F.conductor ^ (2 : ℝ) := Real.rpow_nonneg hF.conductor_pos.le _
      calc c_lo * (|T| + 2) ^ (-A_γ2) * E_T
          = 1 * (F.conductor ^ (2 : ℝ) * (c_γ2 * (|T| + 2) ^ (-A_γ2) * E_T) *
              Real.exp (-C_L2)) := by dsimp only [c_lo]; ring
        _ ≤ _ := by gcongr; exact (hγ2 T).1
    have hge1 : (1 : ℝ) ≤ (|T| + 10) ^ A_γ2 * (|T| + 2) ^ (-A_γ2) := by
      calc (1 : ℝ) = (|T| + 2) ^ A_γ2 * (|T| + 2) ^ (-A_γ2) := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := by gcongr; linarith
    calc ‖F.xiFunction w‖
        ≤ C_up * (|w.im| + 2) ^ A_fin * Real.exp (-Real.pi * d2 * |w.im| / 2) := by
          refine hstrip w ?_
          have h1 : |w.re - 2| ≤ 4 := by
            simpa [c] using (Complex.abs_re_le_norm (w - c)).trans hw
          constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      _ ≤ C_up * (|T| + 10) ^ A_fin * (Real.exp (2 * Real.pi * d2) * E_T) := by
          gcongr; dsimp only [E_T]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left him_lo (by positivity : 0 ≤ Real.pi * d2 / 2)
          linarith [show Real.pi * d2 / 2 * (|T| - 4) =
            Real.pi * d2 * |T| / 2 - 2 * Real.pi * d2 by ring]
      _ ≤ M₀ * (c_lo * (|T| + 2) ^ (-A_γ2) * E_T) := by
          calc C_up * (|T| + 10) ^ A_fin * (Real.exp (2 * Real.pi * d2) * E_T)
              = (C_up * Real.exp (2 * Real.pi * d2) / c_lo) * (|T| + 10) ^ A_fin * 1 *
                  (c_lo * E_T) := by field_simp [hc_lo.ne']
            _ ≤ K_M * (|T| + 10) ^ A_fin * ((|T| + 10) ^ A_γ2 * (|T| + 2) ^ (-A_γ2)) *
                  (c_lo * E_T) := by gcongr; exact le_max_left _ _
            _ = M₀ * (c_lo * (|T| + 2) ^ (-A_γ2) * E_T) := by
                  dsimp only [M₀, E_tot]; rw [Real.rpow_add (by positivity)]; ring
      _ ≤ M₀ * ‖F.xiFunction c‖ := mul_le_mul_of_nonneg_left hc_low (by positivity)

private lemma xiFunction_zeros_closedBall_finite (hF : F.IsSelbergClass) (T R : ℝ) :
    ({z ∈ closedBall ((2 : ℂ) + (T : ℂ) * I) R | F.xiFunction z = 0}).Finite := by
  have hfin := TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := F.xiFunction) (U := Set.univ)
      (R := closedBall ((2 : ℂ) + (T : ℂ) * I) R ∩
        Function.support (MeromorphicOn.divisor F.xiFunction Set.univ))
      (isCompact_closedBall _ R) (subset_univ _) inter_subset_left)
  refine hfin.subset fun z ⟨hz_ball, hz0⟩ ↦ ?_
  have hpos := (xiFunction_divisor_toNat_eq hF z).2.mp hz0
  exact ⟨⟨hz_ball, Function.mem_support.mpr fun hdiv0 ↦ by simp [hdiv0] at hpos⟩,
    Function.mem_support.mpr hpos.ne'⟩

private lemma exists_zeroCount_closedBall_le_log (hF : F.IsSelbergClass) :
    ∃ C_B > 0, ∀ (T R : ℝ), R ≤ 7 →
      ((∑ ρ ∈ (xiFunction_zeros_closedBall_finite hF T R).toFinset,
          analyticOrderNatAt F.xiFunction ρ : ℕ) : ℝ) ≤ C_B * Real.log (|T| + 10) := by
  obtain ⟨C_z, hC_z, hband⟩ := hF.exists_zeroCount_band_le_log
  refine ⟨16 * C_z, by positivity, fun T R hR7 ↦ ?_⟩
  set Z := (xiFunction_zeros_closedBall_finite hF T R).toFinset
  have hsub : ∀ j ∈ Finset.Icc (-8 : ℤ) 7,
      (∑ ρ ∈ Z.filter (fun ρ ↦ ⌊ρ.im - T⌋ = j), (analyticOrderNatAt F.xiFunction ρ : ℝ)) ≤
        C_z * Real.log (|T + (j : ℝ)| + 2) := fun j hj ↦ by
    have hj_abs : |(j : ℝ)| ≤ 8 := abs_le.mpr
      ⟨by linarith [(show (-8 : ℝ) ≤ (j : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hj).1)],
       by linarith [(show (j : ℝ) ≤ 7 by exact_mod_cast (Finset.mem_Icc.mp hj).2)]⟩
    have hfin_j : ({s : ℂ | T + (j : ℝ) ≤ s.im ∧ s.im ≤ T + (j : ℝ) + 1} ∩
        Function.support
          (fun z ↦ (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat)).Finite := by
      refine (xiFunction_zeros_closedBall_finite hF T 11).subset fun z ⟨hz_band, hz_supp⟩ ↦ ?_
      have hne : F.xiFunction z = 0 := (xiFunction_divisor_toNat_eq hF z).2.mpr
        (Nat.pos_of_ne_zero (Function.mem_support.mp hz_supp))
      have hre := hF.re_mem_Icc_of_xiFunction_eq_zero hne
      refine ⟨?_, hne⟩; rw [mem_closedBall, dist_eq_norm]
      have hre2 : |z.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
      have him9 : |z.im - T| ≤ 9 := abs_le.mpr
        ⟨by linarith [hz_band.1, (abs_le.mp hj_abs).1],
         by linarith [hz_band.2, (abs_le.mp hj_abs).2]⟩
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp; linarith)
    have hord_le : (∑ ρ ∈ Z.filter (fun ρ ↦ ⌊ρ.im - T⌋ = j),
        (analyticOrderNatAt F.xiFunction ρ : ℝ)) ≤
        (TauCeti.zeroCount F.xiFunction Set.univ
          {s : ℂ | T + (j : ℝ) ≤ s.im ∧ s.im ≤ T + (j : ℝ) + 1} : ℝ) := by
      rw [← Nat.cast_sum]; refine Nat.cast_le.mpr ?_; rw [TauCeti.zeroCount_def]
      change _ ≤ ∑ᶠ z ∈ {s : ℂ | T + (j : ℝ) ≤ s.im ∧ s.im ≤ T + (j : ℝ) + 1},
        (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat
      rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum
        (f := fun z ↦ (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat) hfin_j,
        Finset.sum_congr rfl fun ρ _ ↦ ((xiFunction_divisor_toNat_eq hF ρ).1).symm]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
      obtain ⟨hρZ, hfl⟩ := Finset.mem_filter.mp hρ
      have hρ0 := ((xiFunction_zeros_closedBall_finite hF T R).mem_toFinset.mp hρZ).2
      refine hfin_j.mem_toFinset.mpr
        ⟨⟨by have := Int.floor_le (ρ.im - T); rw [hfl] at this; linarith,
          by have := Int.lt_floor_add_one (ρ.im - T); rw [hfl] at this; linarith⟩,
         Function.mem_support.mpr ((xiFunction_divisor_toNat_eq hF ρ).2.mp hρ0).ne'⟩
    exact hord_le.trans (hband (T + (j : ℝ)))
  have hpart : (∑ ρ ∈ Z, (analyticOrderNatAt F.xiFunction ρ : ℝ)) =
      ∑ j ∈ Finset.Icc (-8 : ℤ) 7,
        ∑ ρ ∈ Z.filter (fun ρ ↦ ⌊ρ.im - T⌋ = j), (analyticOrderNatAt F.xiFunction ρ : ℝ) := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hij (h1.symm.trans h2))]
    congr 1; ext ρ; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun hρ ↦ ⟨⌊ρ.im - T⌋, ?_, hρ, rfl⟩, fun ⟨_, _, hρ, _⟩ ↦ hρ⟩
    have hb := ((xiFunction_zeros_closedBall_finite hF T R).mem_toFinset.mp hρ).1
    rw [mem_closedBall, dist_eq_norm] at hb
    have hdist : |ρ.im - T| ≤ 7 := by
      have := (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (T : ℂ) * I))).trans hb
      simp at this; linarith
    have hlo : (-9 : ℤ) < ⌊ρ.im - T⌋ := by exact_mod_cast
      (by linarith [(abs_le.mp hdist).1, Int.lt_floor_add_one (ρ.im - T)] : (-9 : ℝ) < ⌊ρ.im - T⌋)
    have hhi : ⌊ρ.im - T⌋ < (8 : ℤ) := by exact_mod_cast
      (by linarith [(abs_le.mp hdist).2, Int.floor_le (ρ.im - T)] : (⌊ρ.im - T⌋ : ℝ) < 8)
    omega
  rw [Nat.cast_sum, hpart]
  refine (Finset.sum_le_sum fun j hj ↦ hsub j hj).trans
    ((Finset.sum_le_sum (g := fun _ ↦ C_z * Real.log (|T| + 10)) fun j hj ↦ ?_).trans
      (le_of_eq (by rw [Finset.sum_const, Int.card_Icc]; norm_num; ring)))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC_z.le
  have hj_abs : |(j : ℝ)| ≤ 8 := abs_le.mpr
    ⟨by linarith [(show (-8 : ℝ) ≤ (j : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hj).1)],
     by linarith [(show (j : ℝ) ≤ 7 by exact_mod_cast (Finset.mem_Icc.mp hj).2)]⟩
  linarith [abs_add_le T (j : ℝ)]

private lemma exists_logDeriv_xiFunction_line_bound (hF : F.IsSelbergClass) :
    ∃ C_line > 0, ∀ (T δ : ℝ), 0 < δ → δ ≤ 1 →
      (∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ ∈ closedBall ((2 : ℂ) + (T : ℂ) * I) (7 / 2) →
        δ ≤ |T - ρ.im|) →
      ∀ x ∈ Icc (-1 : ℝ) 2,
        ‖logDeriv F.xiFunction ((x : ℂ) + (T : ℂ) * I)‖ ≤
          C_line * Real.log (|T| + 10) * δ⁻¹ := by
  obtain ⟨C_M, hC_M, hM_bd⟩ := exists_xiFunction_ratio_bound_closedBall_four hF
  obtain ⟨C_B, hC_B, hB_bd⟩ := exists_zeroCount_closedBall_le_log hF
  set C_line : ℝ := 104 * (C_M + C_B * Real.log 8 + 1) + C_B
  refine ⟨C_line, by positivity, fun T δ hδ hδ1 hsep x hx ↦ ?_⟩
  set c : ℂ := (2 : ℂ) + (T : ℂ) * I; set z : ℂ := (x : ℂ) + (T : ℂ) * I
  set Z := (xiFunction_zeros_closedBall_finite hF T (7 / 2)).toFinset
  let m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt F.xiFunction ρ
  obtain ⟨M₀, _, hM₀_log, hM₀_bd⟩ := hM_bd T
  obtain ⟨g, hg_an, hg_eq⟩ :=
    (hF.xiEntire.differentiableOn.analyticOnNhd isOpen_univ).exists_eq_prod_pow_smul Z m
      fun ρ _ ↦ (Nat.cast_analyticOrderNatAt (xiFunction_analyticOrderAt_ne_top hF ρ)).le
  have hg_diff : Differentiable ℂ g := fun w ↦ (hg_an w (mem_univ w)).differentiableAt
  let P : ℂ → ℂ := fun w ↦ ∏ ρ ∈ Z, (w - ρ) ^ m ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  have hg_nzero : ∀ w ∈ closedBall c (7 / 2), g w ≠ 0 := fun w hw hw0 ↦ by
    have hgw_pos : 1 ≤ analyticOrderAt g w :=
      Order.one_le_iff_ne_zero.mpr fun h0 ↦ by
        rcases analyticOrderAt_eq_zero.mp h0 with hnot | hne
        · exact hnot (hg_diff.analyticAt w)
        · exact hne hw0
    by_cases hwZ : w ∈ Z
    · have hP_ord : (m w : ℕ∞) ≤ analyticOrderAt P w := by
        have hsplit : P = (fun u : ℂ ↦ u - w) ^ m w *
            (fun u : ℂ ↦ ∏ ρ ∈ Z.erase w, (u - ρ) ^ m ρ) := by
          ext u; dsimp only [P]; rw [← Finset.mul_prod_erase Z _ hwZ]; rfl
        have hrest_diff : Differentiable ℂ (fun u : ℂ ↦ ∏ ρ ∈ Z.erase w, (u - ρ) ^ m ρ) :=
          Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
        have hlin_an : AnalyticAt ℂ (fun u : ℂ ↦ u - w) w :=
          (differentiable_id.sub_const w).analyticAt w
        rw [hsplit, analyticOrderAt_mul (hlin_an.pow _) (hrest_diff.analyticAt w),
          analyticOrderAt_pow hlin_an, analyticOrderAt_id_sub_const_self]
        simp
      have hξ_ord : analyticOrderAt F.xiFunction w = (m w : ℕ∞) :=
        (Nat.cast_analyticOrderNatAt (xiFunction_analyticOrderAt_ne_top hF w)).symm
      have htot := analyticOrderAt_mul (hP_diff.analyticAt w) (hg_diff.analyticAt w)
      rw [← show F.xiFunction = P * g from funext fun u ↦ by simpa [P] using hg_eq u,
        hξ_ord] at htot
      have hlt : (m w : ℕ∞) + 1 ≤ (m w : ℕ∞) := (add_le_add hP_ord hgw_pos).trans_eq htot.symm
      rcases eq_or_ne (analyticOrderAt g w) ⊤ with htop | hntop
      · rw [htop, add_top] at htot
        exact xiFunction_analyticOrderAt_ne_top hF w (by rw [hξ_ord, htot])
      · have : m w + 1 ≤ m w := by
          have h1 : ((m w + 1 : ℕ) : ℕ∞) ≤ ((m w : ℕ) : ℕ∞) := by simpa using hlt
          exact Nat.cast_le.mp h1
        omega
    · have hξ_ne : F.xiFunction w ≠ 0 := fun h0 ↦ hwZ
        ((xiFunction_zeros_closedBall_finite hF T (7 / 2)).mem_toFinset.mpr ⟨hw, h0⟩)
      have h0 := hg_eq w; rw [smul_eq_mul, hw0, mul_zero] at h0; exact hξ_ne h0
  set N : ℕ := ∑ ρ ∈ Z, m ρ
  have hg_ball4 : ∀ w ∈ closedBall c 4, ‖g w‖ ≤ (2 : ℝ) ^ N * (M₀ * ‖F.xiFunction c‖) := by
    intro w hw; rw [← closure_ball c (by norm_num : (4 : ℝ) ≠ 0)] at hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg_diff.differentiableOn.diffContOnCl (fun u hu ↦ ?_) hw
    rw [frontier_ball c (by norm_num : (4 : ℝ) ≠ 0), mem_sphere_iff_norm] at hu
    have hP_lo : (1 / 2 : ℝ) ^ N ≤ ‖P u‖ := by
      dsimp only [P, N]; rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ ?_
      have hρ_ball : ‖ρ - c‖ ≤ 7 / 2 := by simpa [dist_eq_norm] using
        ((xiFunction_zeros_closedBall_finite hF T (7 / 2)).mem_toFinset.mp hρ).1
      have htri : ‖u - c‖ ≤ ‖u - ρ‖ + ‖ρ - c‖ := by simpa using norm_add_le (u - ρ) (ρ - c)
      rw [norm_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hPu_pos : 0 < ‖P u‖ := lt_of_lt_of_le (by positivity) hP_lo
    calc ‖g u‖ = ‖P u * g u‖ / ‖P u‖ := by rw [norm_mul, mul_div_cancel_left₀ _ hPu_pos.ne']
      _ ≤ (M₀ * ‖F.xiFunction c‖) / ((1 / 2 : ℝ) ^ N) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hP_lo
          have h1 := hM₀_bd u (sphere_subset_closedBall (mem_sphere_iff_norm.mpr hu))
          rwa [hg_eq u, smul_eq_mul] at h1
      _ = (2 : ℝ) ^ N * (M₀ * ‖F.xiFunction c‖) := by rw [one_div, inv_pow, div_inv_eq_mul]; ring
  have hgc_pos : 0 < ‖g c‖ := norm_pos_iff.mpr (hg_nzero c (mem_closedBall_self (by norm_num)))
  have hfc_le : ‖F.xiFunction c‖ ≤ (4 : ℝ) ^ N * ‖g c‖ := by
    rw [hg_eq c, smul_eq_mul, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp only [N]; rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
    have hρ_ball : ‖c - ρ‖ ≤ 7 / 2 := by
      have := ((xiFunction_zeros_closedBall_finite hF T (7 / 2)).mem_toFinset.mp hρ).1
      rw [mem_closedBall, dist_comm, dist_eq_norm] at this; exact this
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  obtain ⟨H₀, hH₀_diff, hH₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((convex_ball c (7 / 2)).isSimplyConnected (nonempty_ball.mpr (by norm_num)))
    isOpen_ball hg_diff.differentiableOn
    fun ⟨w, hw, hgw⟩ ↦ hg_nzero w (ball_subset_closedBall hw) hgw
  let H : ℂ → ℂ := fun w ↦ H₀ w - H₀ c
  have hH_diff : DifferentiableOn ℂ H (ball c (7 / 2)) := hH₀_diff.sub (differentiableOn_const _)
  have hlog_T10 : (1 : ℝ) ≤ 2 * Real.log (|T| + 10) := (one_le_two_mul_log_add_two T).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) zero_le_two)
  set M_H : ℝ := (C_M + C_B * Real.log 8 + 1) * Real.log (|T| + 10)
  have hM_H_pos : 0 < M_H := by
    have : 0 < Real.log (|T| + 10) := by linarith
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num); positivity
  have hH_re : ∀ w ∈ ball c (7 / 2), (H w).re ≤ M_H := fun w hw ↦ by
    have hnorm_exp : Real.exp (H w).re ≤ M₀ * (8 : ℝ) ^ N := by
      rw [← Complex.norm_exp, show Complex.exp (H w) = g w / g c by
          dsimp only [H]; rw [Complex.exp_sub]
          exact congrArg₂ (· / ·) (hH₀_exp hw) (hH₀_exp (mem_ball_self (by norm_num))),
        norm_div, div_le_iff₀ hgc_pos]
      calc ‖g w‖ ≤ (2 : ℝ) ^ N * (M₀ * ‖F.xiFunction c‖) :=
            hg_ball4 w ((ball_subset_closedBall.trans
              (closedBall_subset_closedBall (by norm_num))) hw)
        _ ≤ (2 : ℝ) ^ N * (M₀ * ((4 : ℝ) ^ N * ‖g c‖)) := by gcongr
        _ = M₀ * (8 : ℝ) ^ N * ‖g c‖ := by
            rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]; ring
    have hre_log : (H w).re ≤ Real.log M₀ + (N : ℝ) * Real.log 8 := by
      have h1 := (Real.le_log_iff_exp_le (by positivity)).mpr hnorm_exp
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hm1 : Real.log M₀ ≤ C_M * Real.log (|T| + 10) :=
      hM₀_log.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
        hC_M.le)
    have hm2 : (N : ℝ) * Real.log 8 ≤ (C_B * Real.log 8) * Real.log (|T| + 10) :=
      (mul_le_mul_of_nonneg_right (hB_bd T (7 / 2) (by norm_num)) hlog8_nn).trans_eq (by ring)
    dsimp only [M_H]; linarith
  have hz_ball3 : z ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm,
      show z - c = ((x - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [z, c],
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hderivH : ‖deriv H z‖ ≤ 104 * M_H := by
    have hH_bc : ∀ w ∈ closedBall c (13 / 4), ‖H w‖ ≤ 26 * M_H := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw
      have hbc := Complex.borelCaratheodory_zero hM_H_pos
        (hH_diff.comp ((differentiable_const c).add differentiable_id).differentiableOn
          fun u hu ↦ by simpa [dist_eq_norm] using hu)
        (fun u hu ↦ hH_re (c + u) (by simpa [dist_eq_norm] using hu))
        (by norm_num : (0 : ℝ) < 7 / 2)
        (by rw [mem_ball, dist_zero_right]; linarith : w - c ∈ ball (0 : ℂ) (7 / 2)) (by simp [H])
      change ‖H (c + (w - c))‖ ≤ _ at hbc; rw [add_sub_cancel] at hbc
      refine hbc.trans ?_; rw [div_le_iff₀ (by linarith)]; nlinarith
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      ((hH_diff.mono fun w hw ↦ by
        rw [closure_ball z (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_closedBall] at hw
        rw [mem_ball]
        linarith [dist_triangle w z c, show dist z c ≤ 3 from hz_ball3]).diffContOnCl)
      fun w hw ↦ hH_bc w (by
        rw [mem_sphere] at hw; rw [mem_closedBall]
        linarith [dist_triangle w z c, show dist z c ≤ 3 from hz_ball3])).trans_eq (by ring)
  have hρ_ne_z : ∀ ρ ∈ Z, z - ρ ≠ 0 := fun ρ hρ hzeq ↦ by
    have hmem := (xiFunction_zeros_closedBall_finite hF T (7 / 2)).mem_toFinset.mp hρ
    have hsep_ρ := hsep ρ hmem.2 hmem.1
    have hrim : ρ.im = T := by
      have := congrArg Complex.im (sub_eq_zero.mp hzeq); simpa [z] using this.symm
    rw [hrim, sub_self, abs_zero] at hsep_ρ; linarith
  have hlogDeriv_xi : logDeriv F.xiFunction z =
      (∑ ρ ∈ Z, (m ρ : ℂ) * (z - ρ)⁻¹) + deriv H z := by
    conv_lhs => rw [show F.xiFunction = P * g from funext fun u ↦ by simpa [P] using hg_eq u]
    rw [logDeriv_mul z (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hρ_ne_z ρ hρ))
        (hg_nzero z (closedBall_subset_closedBall (by norm_num) hz_ball3))
        (hP_diff z) hg_diff.differentiableAt,
      show logDeriv g z = deriv H z by
        rw [show deriv H z = deriv H₀ z from deriv_sub_const _,
          TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hH₀_diff hH₀_exp
            ((closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) hz_ball3)]]
    congr 1; dsimp only [P]
    rw [show (fun w : ℂ ↦ ∏ ρ ∈ Z, (w - ρ) ^ m ρ) = ∏ ρ ∈ Z, fun w : ℂ ↦ (w - ρ) ^ m ρ from
        funext fun w ↦ by simp,
      logDeriv_prod (s := Z) (f := fun ρ w ↦ (w - ρ) ^ m ρ) (x := z)
        (fun ρ hρ ↦ pow_ne_zero _ (hρ_ne_z ρ hρ))
        (fun ρ _ ↦ ((differentiable_id.sub_const ρ).pow _).differentiableAt)]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w - ρ) z :=
      (differentiable_id.sub_const ρ).differentiableAt
    rw [logDeriv_fun_pow hd (m ρ),
      logDeriv_apply, show deriv (fun w : ℂ ↦ w - ρ) z = 1 by simp]; ring
  rw [hlogDeriv_xi]
  have hsum_le : ‖∑ ρ ∈ Z, (m ρ : ℂ) * (z - ρ)⁻¹‖ ≤ (N : ℝ) * δ⁻¹ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun ρ ↦ (m ρ : ℝ) * δ⁻¹) fun ρ hρ ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hδ ?_) (Nat.cast_nonneg _)
      have hmem := (xiFunction_zeros_closedBall_finite hF T (7 / 2)).mem_toFinset.mp hρ
      exact (hsep ρ hmem.2 hmem.1).trans (by simpa [z] using Complex.abs_im_le_norm (z - ρ))
      ).trans_eq (by dsimp only [N]; rw [Nat.cast_sum, Finset.sum_mul]))
  have h1_le_inv : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  calc ‖(∑ ρ ∈ Z, (m ρ : ℂ) * (z - ρ)⁻¹) + deriv H z‖
      ≤ (N : ℝ) * δ⁻¹ + 104 * M_H * 1 := by
        have := norm_add_le (∑ ρ ∈ Z, (m ρ : ℂ) * (z - ρ)⁻¹) (deriv H z); linarith
    _ ≤ (C_B * Real.log (|T| + 10)) * δ⁻¹ + 104 * M_H * δ⁻¹ := by
        gcongr; exact hB_bd T (7 / 2) (by norm_num)
    _ = C_line * Real.log (|T| + 10) * δ⁻¹ := by dsimp only [C_line, M_H]; ring

/-- Existence of horizontal contour heights $T \in [k, k + 1]$ avoiding all zero ordinates of
$\xi_F$ along which $\|(\xi_F'/\xi_F)(x \pm i T)\| \le C \log^2(k + 4)$ uniformly for
$x \in [-1, 2]$. -/
theorem IsSelbergClass.exists_norm_logDeriv_xiFunction_le_log_sq (hF : F.IsSelbergClass) :
    ∃ C_H > 0, ∀ k : ℕ, ∃ T : ℝ, (k : ℝ) ≤ T ∧ T ≤ (k : ℝ) + 1 ∧
      (∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
      (∀ x ∈ Icc (-1 : ℝ) 2,
        ‖logDeriv F.xiFunction ((x : ℂ) + (T : ℂ) * I)‖ ≤ C_H * (Real.log ((k : ℝ) + 4)) ^ 2) ∧
      (∀ x ∈ Icc (-1 : ℝ) 2,
        ‖logDeriv F.xiFunction ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
          C_H * (Real.log ((k : ℝ) + 4)) ^ 2) := by
  obtain ⟨C_B, hC_B, hB_bd⟩ := exists_zeroCount_closedBall_le_log hF
  obtain ⟨C_line, hC_line, hline⟩ := exists_logDeriv_xiFunction_line_bound hF
  set C_Y : ℝ := 2 * C_B; set C_H : ℝ := C_line * (8 * C_Y + 16)
  refine ⟨C_H, by positivity, fun k ↦ ?_⟩
  let Z_pos := (xiFunction_zeros_closedBall_finite hF (k : ℝ) 7).toFinset
  let Z_neg := (xiFunction_zeros_closedBall_finite hF (-(k : ℝ)) 7).toFinset
  let Y : Finset ℝ := (Z_pos.image Complex.im) ∪ (Z_neg.image fun ρ ↦ -ρ.im)
  have hY_card : (Y.card : ℝ) ≤ C_Y * Real.log ((k : ℝ) + 10) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hcard_le : ∀ (T : ℝ), (((xiFunction_zeros_closedBall_finite hF T 7).toFinset).card : ℝ) ≤
        C_B * Real.log (|T| + 10) := fun T ↦
      (Nat.cast_le.mpr (by
        rw [Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hpos := (xiFunction_divisor_toNat_eq hF ρ).2.mp
          ((xiFunction_zeros_closedBall_finite hF T 7).mem_toFinset.mp hρ).2
        rwa [(xiFunction_divisor_toNat_eq hF ρ).1] at hpos)).trans (hB_bd T 7 (le_refl 7))
    calc (Y.card : ℝ) ≤ (Z_pos.card : ℝ) + (Z_neg.card : ℝ) := by
          have := (Nat.cast_le (α := ℝ).mpr
            (Finset.card_union_le (Z_pos.image Complex.im) (Z_neg.image fun ρ ↦ -ρ.im))).trans_eq
            (Nat.cast_add _ _)
          exact this.trans (add_le_add (Nat.cast_le.mpr Finset.card_image_le)
            (Nat.cast_le.mpr Finset.card_image_le))
      _ ≤ C_B * Real.log (|(k : ℝ)| + 10) + C_B * Real.log (|-(k : ℝ)| + 10) :=
          add_le_add (hcard_le (k : ℝ)) (hcard_le (-(k : ℝ)))
      _ = C_Y * Real.log ((k : ℝ) + 10) := by
          rw [abs_neg, abs_of_nonneg hk_nn]; dsimp only [C_Y]; ring
  set N_Y : ℕ := Y.card; set δ : ℝ := 1 / (2 * ((N_Y : ℝ) + 2))
  let pt : ℕ → ℝ := fun i ↦ (k : ℝ) + ((i : ℝ) + 1) / ((N_Y : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N_Y]
  have hex_good : ∃ i ∈ Finset.range (N_Y + 1), ∀ y ∈ Y, δ ≤ |pt i - y| := by
    by_contra hno; push Not at hno; choose f hfY hflt using hno
    obtain ⟨i₁, hi₁, i₂, hi₂, hne, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N_Y + 1)) (t := Y)
      (f := fun i ↦ if hi : i ∈ Finset.range (N_Y + 1) then f i hi else 0)
      (by simp [N_Y]) fun i hi ↦ by
        have hi' : i ∈ Finset.range (N_Y + 1) := hi; simp [hi', hfY i hi']
    have h2 : (1 : ℝ) ≤ |(i₁ : ℝ) - (i₂ : ℝ)| := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · rw [abs_of_neg (by exact_mod_cast (by omega : (i₁ : ℤ) - i₂ < 0))]
        have h12 : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · exact absurd rfl hne
      · rw [abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < (i₁ : ℤ) - i₂))]
        have h21 : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hgt
        linarith
    have hdiff_ge : 2 * δ ≤ |pt i₁ - pt i₂| := by
      rw [show pt i₁ - pt i₂ = ((i₁ : ℝ) - (i₂ : ℝ)) / ((N_Y : ℝ) + 2) by dsimp only [pt]; ring,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N_Y : ℝ) + 2)]
      dsimp only [δ]; rw [show 2 * (1 / (2 * ((N_Y : ℝ) + 2))) = 1 / ((N_Y : ℝ) + 2) by field_simp]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    have hfeq' : f i₁ hi₁ = f i₂ hi₂ := by simpa [hi₁, hi₂] using hfeq
    have h1 := hflt i₁ hi₁; have h2' := hflt i₂ hi₂; rw [hfeq'] at h1
    have h3 := abs_sub_le (pt i₁) (f i₂ hi₂) (pt i₂); rw [abs_sub_comm (f i₂ hi₂)] at h3; linarith
  obtain ⟨i, hi, hT_sep⟩ := hex_good
  have hi_le : (i : ℝ) ≤ (N_Y : ℝ) := by
    have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i ≤ N_Y)
  have hT₀_lo : (k : ℝ) ≤ pt i := by
    dsimp only [pt]; linarith [show (0 : ℝ) ≤ ((i : ℝ) + 1) / ((N_Y : ℝ) + 2) by positivity]
  have hT₀_hi : pt i ≤ (k : ℝ) + 1 := by
    dsimp only [pt]
    have : ((i : ℝ) + 1) / ((N_Y : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hsep_signed : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 → ∀ ρ : ℂ, F.xiFunction ρ = 0 →
      ρ ∈ closedBall ((2 : ℂ) + ((ε * pt i : ℝ) : ℂ) * I) (7 / 2) →
      δ ≤ |ε * pt i - ρ.im| := fun ε hε ρ hρ0 hρb ↦ by
    have hρ_in7 : ρ ∈ closedBall ((2 : ℂ) + ((ε * (k : ℝ) : ℝ) : ℂ) * I) 7 := by
      rw [mem_closedBall, dist_eq_norm] at hρb ⊢
      have hre := hF.re_mem_Icc_of_xiFunction_eq_zero hρ0
      have him1 : |ρ.im - ε * pt i| ≤ 7 / 2 := by
        simpa using (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + ((ε * pt i : ℝ) : ℂ) * I))).trans hρb
      have him2 : |ρ.im - ε * (k : ℝ)| ≤ 5 := by
        rcases hε with rfl | rfl <;> (rw [abs_le] at *; constructor <;> linarith [him1.1, him1.2])
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp; linarith [(abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩ : |ρ.re - 2| ≤ 2),
          (abs_le.mp him2).1, (abs_le.mp him2).2])
    rcases hε with rfl | rfl
    · simpa using hT_sep ρ.im (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨ρ,
        (xiFunction_zeros_closedBall_finite hF (k : ℝ) 7).mem_toFinset.mpr
          ⟨by simpa using hρ_in7, hρ0⟩, rfl⟩)))
    · have h1 := hT_sep (-ρ.im) (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨ρ,
        (xiFunction_zeros_closedBall_finite hF (-(k : ℝ)) 7).mem_toFinset.mpr
          ⟨by simpa using hρ_in7, hρ0⟩, rfl⟩)))
      rw [show pt i - -ρ.im = -(-1 * pt i - ρ.im) by ring, abs_neg] at h1; exact h1
  have hsep_pos : ∀ ρ : ℂ, F.xiFunction ρ = 0 →
      ρ ∈ closedBall ((2 : ℂ) + (pt i : ℂ) * I) (7 / 2) → δ ≤ |pt i - ρ.im| :=
    fun ρ hρ0 hρb ↦ by simpa using hsep_signed 1 (Or.inl rfl) ρ hρ0 (by simpa using hρb)
  have hsep_neg : ∀ ρ : ℂ, F.xiFunction ρ = 0 →
      ρ ∈ closedBall ((2 : ℂ) + ((-pt i : ℝ) : ℂ) * I) (7 / 2) → δ ≤ |-pt i - ρ.im| :=
    fun ρ hρ0 hρb ↦ by simpa using hsep_signed (-1) (Or.inr rfl) ρ hρ0 (by simpa using hρb)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlog_ge1 : (1 : ℝ) ≤ 2 * Real.log ((k : ℝ) + 4) := by
    have h1 := one_le_two_mul_log_add_two ((k : ℝ) + 2)
    rw [abs_of_nonneg (by linarith)] at h1; convert h1 using 3; ring
  have hlog_T10 : Real.log (|pt i| + 10) ≤ 2 * Real.log ((k : ℝ) + 4) :=
    (Real.log_le_log (by positivity) (by
      rw [Real.rpow_two, abs_of_nonneg (by linarith)]; nlinarith)).trans_eq
      (Real.log_rpow (by positivity) 2)
  have hlog_k10 : Real.log ((k : ℝ) + 10) ≤ 2 * Real.log ((k : ℝ) + 4) :=
    (Real.log_le_log (by positivity) (by rw [Real.rpow_two]; nlinarith)).trans_eq
      (Real.log_rpow (by positivity) 2)
  have hδ_inv : δ⁻¹ ≤ (4 * C_Y + 8) * Real.log ((k : ℝ) + 4) := by
    dsimp only [δ]; rw [one_div, inv_inv]
    have hlog_pos : 0 < Real.log ((k : ℝ) + 4) := by linarith
    have := mul_le_mul_of_nonneg_left hlog_k10 (by dsimp [C_Y]; positivity : 0 ≤ C_Y); linarith
  have hbd_final : C_line * Real.log (|pt i| + 10) * δ⁻¹ ≤ C_H * (Real.log ((k : ℝ) + 4)) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_T10 hC_line.le)
      (inv_nonneg.mpr hδ_pos.le)).trans ((mul_le_mul_of_nonneg_left hδ_inv
      (by positivity)).trans_eq (by dsimp only [C_H]; ring))
  have hne_im : ∀ (y : ℝ), (∀ ρ : ℂ, F.xiFunction ρ = 0 →
      ρ ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (7 / 2) → δ ≤ |y - ρ.im|) →
      ∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ.im ≠ y := fun y hsep_y ρ hρ0 him ↦ by
    have hre := hF.re_mem_Icc_of_xiFunction_eq_zero hρ0
    have := hsep_y ρ hρ0 (by
      rw [mem_closedBall, dist_eq_norm]
      have hre2 : |ρ.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        (by simp [sub_re, add_re, sub_im, add_im, him]; linarith))
    rw [him, sub_self, abs_zero] at this; linarith
  refine ⟨pt i, hT₀_lo, hT₀_hi, fun ρ hρ0 ↦ ⟨hne_im (pt i) hsep_pos ρ hρ0,
      hne_im (-pt i) hsep_neg ρ hρ0⟩,
    fun x hx ↦ (hline (pt i) δ hδ_pos hδ_le1 hsep_pos x hx).trans hbd_final,
    fun x hx ↦ (hline (-pt i) δ hδ_pos hδ_le1 hsep_neg x hx).trans (by
      simpa [abs_neg] using hbd_final)⟩

end HorizontalBound

end SelbergLFunction

end SelbergClass
