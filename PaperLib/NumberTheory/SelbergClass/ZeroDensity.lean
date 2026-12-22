/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergClass.LogDerivative
public import TauCeti.Analysis.Meromorphic.Counting.Jensen

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Local and Cumulative Zero-Counting Bounds in the Selberg Class

Local unit-height and cumulative box zero-counting upper bounds for completed $L$-functions
$\xi_F$ in the Selberg class $\mathcal{S}$:

1. **Local zero-density bound in unit-height bands** (`exists_zeroCount_band_le_log`):
   for every $F \in \mathcal{S}$, there exists $C > 0$ such that the number of zeros of $\xi_F$
   in $[0, 1] \times [T, T + 1]$, counted with multiplicity, is at most $C \log(|T| + 2)$ for
   all $T \in \mathbb{R}$, proved via vertical Stirling bounds, Phragmén–Lindelöf on $[-2, 6]$,
   and Jensen's inequality on `closedBall (2 + I * T) 4`.
2. **Cumulative zero-density bound** (`exists_zeroCount_box_le_mul_log`):
   for every $F \in \mathcal{S}$, there exists $C > 0$ such that the number of zeros of $\xi_F$
   with $|\mathrm{Im}(\rho)| \le T$, counted with multiplicity, is at most $C T \log T$ for all
   $T \ge 2$.

## Main declarations

- `SelbergClass.SelbergLFunction.IsSelbergClass.exists_vertical_gamma_prod_bounds`
- `SelbergClass.SelbergLFunction.IsSelbergClass.exists_vertical_line_xiFunction_bound`
- `SelbergClass.SelbergLFunction.IsSelbergClass.exists_vertical_strip_xiFunction_bound`
- `SelbergClass.SelbergLFunction.IsSelbergClass.exists_center_xiFunction_lower_bound`
- `SelbergClass.SelbergLFunction.IsSelbergClass.exists_zeroCount_band_le_log`
- `SelbergClass.SelbergLFunction.IsSelbergClass.exists_zeroCount_box_le_mul_log`

## References

* Michael Farmer, *Strong multiplicity one for the Selberg class*, arXiv:2101.02771 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace SelbergClass

namespace SelbergLFunction

namespace IsSelbergClass

variable {F : SelbergLFunction}

/-- Norm of `LSeries.term c s n` in terms of `‖c n‖` and `n ^ (-s.re)`. -/
private lemma norm_LSeries_term_eq (c : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term c s n‖ = if n = 0 then 0 else ‖c n‖ * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    simp [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]

/-- Combined vertical-line polynomial-times-exponential lower and upper bounds on the product
of Gamma factors `∏ j, ‖Γ(λ_j (a + b i) + μ_j)‖` for `a > 0`. -/
theorem exists_vertical_gamma_prod_bounds (hF : F.IsSelbergClass) {a : ℝ} (ha : 0 < a) :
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
        c₂j * (|b| + 2) ^ A_j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by
    intro j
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
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn ⟨(0 : ℝ), by norm_num⟩
        hg_cont.continuousOn
    obtain ⟨u_max, _, hu_max⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩
        hg_cont.continuousOn
    have hm_pos : 0 < g_j u_min := norm_pos_iff.mpr (Complex.Gamma_ne_zero fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
    set M_K : ℝ := max (g_j u_max) 1
    set A_j : ℝ := max (|α_j - 1 / 2|) 0
    have hA_j : 0 ≤ A_j := le_max_right _ _
    have hA_ge1 : α_j - 1 / 2 ≤ A_j := (le_abs_self _).trans (le_max_left _ _)
    have hA_ge2 : 1 / 2 - α_j ≤ A_j := by
      have := neg_le_abs (α_j - 1 / 2); linarith [le_max_left (|α_j - 1 / 2|) 0]
    set K_j : ℝ := F.gammaScale j + |(F.gammaShift j).im| + 1
    have hK_j : 1 ≤ K_j := by
      dsimp only [K_j]; linarith [(hF.gammaScale_pos j).le, abs_nonneg (F.gammaShift j).im]
    set c₁j : ℝ := min (k₁ * K_j ^ (-A_j) * Real.exp (-Real.pi * |(F.gammaShift j).im| / 2))
      (g_j u_min)
    set c₂j : ℝ := max (k₂ * K_j ^ A_j * Real.exp (Real.pi * |(F.gammaShift j).im| / 2))
      (M_K * Real.exp (Real.pi * (1 + |(F.gammaShift j).im|) / 2))
    refine ⟨c₁j, c₂j, A_j, lt_min (by positivity) hm_pos,
      lt_of_lt_of_le (by positivity) (le_max_right _ _), hA_j, fun b ↦ ?_⟩
    set u : ℝ := F.gammaScale j * b + (F.gammaShift j).im
    rw [show (F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j =
        (α_j : ℂ) + (u : ℂ) * I by apply Complex.ext <;> simp [α_j, u]]
    have htri : |u| ≤ F.gammaScale j * |b| + |(F.gammaShift j).im| := by
      calc |u| ≤ |F.gammaScale j * b| + |(F.gammaShift j).im| := abs_add_le _ _
        _ = F.gammaScale j * |b| + |(F.gammaShift j).im| := by
            rw [abs_mul, abs_of_pos (hF.gammaScale_pos j)]
    have hlam_abs : F.gammaScale j * |b| ≤ |u| + |(F.gammaShift j).im| := by
      have h2 := congrArg abs (show F.gammaScale j * b = u - (F.gammaShift j).im by dsimp [u]; ring)
      rw [abs_mul, abs_of_pos (hF.gammaScale_pos j)] at h2
      linarith [abs_sub u (F.gammaShift j).im]
    by_cases hu1 : 1 ≤ |u|
    · have hu_le : |u| ≤ K_j * (|b| + 2) := by
        dsimp only [K_j]
        nlinarith [abs_nonneg b, abs_nonneg (F.gammaShift j).im, (hF.gammaScale_pos j).le]
      have hpow_lo : K_j ^ (-A_j) * (|b| + 2) ^ (-A_j) ≤ |u| ^ (α_j - 1 / 2) :=
        ((Real.mul_rpow (by positivity) (by positivity)).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos (by positivity) hu_le (by linarith))).trans
          (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
      have hpow_hi : |u| ^ (α_j - 1 / 2) ≤ K_j ^ A_j * (|b| + 2) ^ A_j :=
        (Real.rpow_le_rpow_of_exponent_le hu1 hA_ge1).trans
          ((Real.rpow_le_rpow (abs_nonneg _) hu_le hA_j).trans_eq
            (Real.mul_rpow (by positivity) (by positivity)))
      have hexp_lo : Real.exp (-Real.pi * |(F.gammaShift j).im| / 2) *
          Real.exp (-Real.pi * F.gammaScale j * |b| / 2) ≤ Real.exp (-Real.pi * |u| / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hexp_hi : Real.exp (-Real.pi * |u| / 2) ≤
          Real.exp (Real.pi * |(F.gammaShift j).im| / 2) *
            Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      refine ⟨?_, ?_⟩
      · calc c₁j * (|b| + 2) ^ (-A_j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2)
            ≤ (k₁ * K_j ^ (-A_j) * Real.exp (-Real.pi * |(F.gammaShift j).im| / 2)) *
                (|b| + 2) ^ (-A_j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by
              have := min_le_left
                (k₁ * K_j ^ (-A_j) * Real.exp (-Real.pi * |(F.gammaShift j).im| / 2)) (g_j u_min)
              dsimp only [c₁j]; gcongr
          _ = k₁ * (K_j ^ (-A_j) * (|b| + 2) ^ (-A_j)) *
                (Real.exp (-Real.pi * |(F.gammaShift j).im| / 2) *
                  Real.exp (-Real.pi * F.gammaScale j * |b| / 2)) := by ring
          _ ≤ k₁ * |u| ^ (α_j - 1 / 2) * Real.exp (-Real.pi * |u| / 2) := by gcongr
          _ ≤ ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖ := (hst u hu1).1
      · calc ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖
            ≤ k₂ * |u| ^ (α_j - 1 / 2) * Real.exp (-Real.pi * |u| / 2) := (hst u hu1).2
          _ ≤ k₂ * (K_j ^ A_j * (|b| + 2) ^ A_j) *
                (Real.exp (Real.pi * |(F.gammaShift j).im| / 2) *
                  Real.exp (-Real.pi * F.gammaScale j * |b| / 2)) := by gcongr
          _ = (k₂ * K_j ^ A_j * Real.exp (Real.pi * |(F.gammaShift j).im| / 2)) *
                (|b| + 2) ^ A_j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by ring
          _ ≤ c₂j * (|b| + 2) ^ A_j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by
              have := le_max_left
                (k₂ * K_j ^ A_j * Real.exp (Real.pi * |(F.gammaShift j).im| / 2))
                (M_K * Real.exp (Real.pi * (1 + |(F.gammaShift j).im|) / 2))
              dsimp only [c₂j]; gcongr
    · push Not at hu1
      have hMK_nn : 0 ≤ M_K := zero_le_one.trans (le_max_right _ _)
      have hpow_le1 : (|b| + 2) ^ (-A_j) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg b]) (by linarith)
      have hpow_ge1 : (1 : ℝ) ≤ (|b| + 2) ^ A_j :=
        Real.one_le_rpow (by linarith [abs_nonneg b]) hA_j
      have hexp_le1 : Real.exp (-Real.pi * F.gammaScale j * |b| / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg Real.pi_pos.le (mul_nonneg (hF.gammaScale_pos j).le (abs_nonneg b))
        nlinarith
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.pi * (1 + |(F.gammaShift j).im|) / 2) *
          Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [Real.pi_pos]
      refine ⟨?_, ?_⟩
      · calc c₁j * (|b| + 2) ^ (-A_j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2)
            ≤ g_j u_min * 1 * 1 := by
              have hcj := min_le_right
                (k₁ * K_j ^ (-A_j) * Real.exp (-Real.pi * |(F.gammaShift j).im| / 2)) (g_j u_min)
              exact mul_le_mul (mul_le_mul hcj hpow_le1 (by positivity) hm_pos.le)
                hexp_le1 (Real.exp_nonneg _) (by positivity)
          _ ≤ ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖ := by
              simpa using hu_min (abs_le.mp hu1.le)
      · calc ‖Complex.Gamma ((α_j : ℂ) + (u : ℂ) * I)‖
            ≤ M_K := (hu_max (abs_le.mp hu1.le)).trans (le_max_left _ _)
          _ ≤ M_K * (|b| + 2) ^ A_j * (Real.exp (Real.pi * (1 + |(F.gammaShift j).im|) / 2) *
                Real.exp (-Real.pi * F.gammaScale j * |b| / 2)) := by
              simpa using mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge1 hMK_nn)
                hexp_ge1 zero_le_one (by positivity)
          _ = (M_K * Real.exp (Real.pi * (1 + |(F.gammaShift j).im|) / 2)) *
                (|b| + 2) ^ A_j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by ring
          _ ≤ c₂j * (|b| + 2) ^ A_j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2) := by
              have := le_max_right
                (k₂ * K_j ^ A_j * Real.exp (Real.pi * |(F.gammaShift j).im| / 2))
                (M_K * Real.exp (Real.pi * (1 + |(F.gammaShift j).im|) / 2))
              dsimp only [c₂j]; gcongr
  choose c₁j c₂j A_j hc₁j hc₂j hA_j hγ_bd using hγ_j
  set C₁ : ℝ := ∏ j : Fin F.numGamma, c₁j j
  set C₂ : ℝ := ∏ j : Fin F.numGamma, c₂j j
  set A_γ : ℝ := ∑ j : Fin F.numGamma, A_j j
  refine ⟨C₁, C₂, A_γ, Finset.prod_pos fun j _ ↦ hc₁j j, Finset.prod_pos fun j _ ↦ hc₂j j,
    Finset.sum_nonneg fun j _ ↦ hA_j j, fun b ↦ ?_⟩
  have hprod_le : ∀ {s : Finset (Fin F.numGamma)} {f g : Fin F.numGamma → ℝ},
      (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _ _ _; simp
    | @insert j s hj ih =>
      intro f g hf hfg
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact mul_le_mul (hfg j (Finset.mem_insert_self _ _))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf j (Finset.mem_insert_self _ _)).trans (hfg j (Finset.mem_insert_self _ _)))
  have hprod_lo : (∏ j : Fin F.numGamma,
        (c₁j j * (|b| + 2) ^ (-A_j j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2))) ≤
      ∏ j : Fin F.numGamma,
        ‖Complex.Gamma ((F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j)‖ :=
    hprod_le (fun j _ ↦ mul_nonneg (mul_nonneg (hc₁j j).le
      (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _)) fun j _ ↦ (hγ_bd j b).1
  have hprod_hi : (∏ j : Fin F.numGamma,
        ‖Complex.Gamma ((F.gammaScale j : ℂ) * ((a : ℂ) + (b : ℂ) * I) + F.gammaShift j)‖) ≤
      ∏ j : Fin F.numGamma,
        (c₂j j * (|b| + 2) ^ A_j j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2)) :=
    hprod_le (fun _ _ ↦ norm_nonneg _) fun j _ ↦ (hγ_bd j b).2
  have hfac : ∀ (c A_fn : Fin F.numGamma → ℝ),
      (∏ j : Fin F.numGamma,
        (c j * (|b| + 2) ^ A_fn j * Real.exp (-Real.pi * F.gammaScale j * |b| / 2))) =
      (∏ j : Fin F.numGamma, c j) * (|b| + 2) ^ (∑ j : Fin F.numGamma, A_fn j) *
        Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := by
    intro c A_fn
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < |b| + 2), ← Real.exp_sum, degree_def]
    congr 2
    simp_rw [show ∀ j : Fin F.numGamma, -Real.pi * F.gammaScale j * |b| / 2 =
      (-Real.pi * |b| / 2) * F.gammaScale j by intro j; ring, ← Finset.mul_sum]; ring
  refine ⟨?_, hprod_hi.trans_eq (hfac c₂j A_j)⟩
  calc C₁ * (|b| + 2) ^ (-A_γ) * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2)
      = (∏ j : Fin F.numGamma, c₁j j) * (|b| + 2) ^ (∑ j : Fin F.numGamma, (-A_j j)) *
          Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := by
        dsimp only [C₁, A_γ]; simp [Finset.sum_neg_distrib]
    _ = ∏ j : Fin F.numGamma,
          (c₁j j * (|b| + 2) ^ (-A_j j) * Real.exp (-Real.pi * F.gammaScale j * |b| / 2)) :=
        (hfac c₁j (fun j ↦ -A_j j)).symm
    _ ≤ _ := hprod_lo

/-- Upper bound on `‖F.xiFunction z‖` along vertical lines `z = a + b * I` in the right
half-plane `a > 1`. -/
theorem exists_vertical_line_xiFunction_bound (hF : F.IsSelbergClass) {a : ℝ}
    (ha : 1 < a) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ b : ℝ,
      ‖F.xiFunction ((a : ℂ) + (b : ℂ) * I)‖ ≤
        C * (|b| + 2) ^ A * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsum_a : Summable fun n : ℕ ↦ ‖F.coeff n‖ * (n : ℝ) ^ (-a) :=
    (hF.dirichlet_summable (a : ℂ) (by simp [ha])).norm.congr fun n ↦ by
      rw [norm_LSeries_term_eq]
      rcases eq_or_ne n 0 with rfl | hn <;> simp [Real.zero_rpow (by linarith : -a ≠ 0), *]
  set C_L : ℝ := max (∑' n : ℕ, ‖F.coeff n‖ * (n : ℝ) ^ (-a)) 1
  obtain ⟨_, C_γ, A_γ, _, hC_γ_pos, hA_γ_nn, hγ_bd⟩ := exists_vertical_gamma_prod_bounds hF ha0
  set K_p : ℝ := a + 3
  set C_tot : ℝ := K_p ^ (2 * F.poleOrder) * F.conductor ^ a * C_γ * C_L
  set A_tot : ℝ := (2 * F.poleOrder : ℕ) + A_γ
  refine ⟨C_tot, A_tot, mul_pos (mul_pos (mul_pos (pow_pos (by positivity) _)
    (Real.rpow_pos_of_pos hF.conductor_pos _)) hC_γ_pos)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), by positivity, fun b ↦ ?_⟩
  set s : ℂ := (a : ℂ) + (b : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, ha]
  rw [hF.xiFunction_eq_raw_of_one_lt_re hs_re, rawXiFunction_def, rawPhiFunction_def,
    gammaFactor_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
  have hs_abs_le : ‖s‖ ≤ a + |b| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at this
    rwa [abs_of_pos ha0] at this
  have hs_norm : ‖s‖ ≤ K_p * (|b| + 2) := by dsimp only [K_p]; nlinarith [abs_nonneg b]
  have hs1_norm : ‖s - 1‖ ≤ K_p * (|b| + 2) := by
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
    dsimp only [K_p]; nlinarith [abs_nonneg b]
  have hpoly_le : ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder ≤
      K_p ^ (2 * F.poleOrder) * (|b| + 2) ^ ((2 * F.poleOrder : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, two_mul, pow_add, pow_add, ← mul_assoc]
    calc ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder
        ≤ (K_p * (|b| + 2)) ^ F.poleOrder * (K_p * (|b| + 2)) ^ F.poleOrder :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs_norm _)
            (pow_le_pow_left₀ (norm_nonneg _) hs1_norm _) (by positivity) (by positivity)
      _ = K_p ^ F.poleOrder * K_p ^ F.poleOrder *
            (|b| + 2) ^ F.poleOrder * (|b| + 2) ^ F.poleOrder := by rw [mul_pow]; ring
  have hF_bd : ‖F.funVal s‖ ≤ C_L := by
    rw [← hF.dirichlet_eq s hs_re]
    have hsum_s := hF.dirichlet_summable s hs_re
    exact (norm_tsum_le_tsum_norm hsum_s.norm).trans ((hsum_s.norm.tsum_le_tsum (fun n ↦ by
      rw [norm_LSeries_term_eq]
      rcases eq_or_ne n 0 with rfl | hn <;> simp [Real.zero_rpow (by linarith : -a ≠ 0), s, *])
      hsum_a).trans (le_max_left _ _))
  rw [show ‖(F.conductor : ℂ) ^ s‖ = F.conductor ^ a by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hF.conductor_pos]; simp [s]]
  have hQa_nn : 0 ≤ F.conductor ^ a := Real.rpow_nonneg hF.conductor_pos.le _
  have hγ_nn : 0 ≤ C_γ * (|b| + 2) ^ A_γ * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) :=
    mul_nonneg (mul_nonneg hC_γ_pos.le (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _)
  calc ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder *
        (F.conductor ^ a *
          (∏ j : Fin F.numGamma, ‖Complex.Gamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)‖) *
          ‖F.funVal s‖)
      ≤ (K_p ^ (2 * F.poleOrder) * (|b| + 2) ^ ((2 * F.poleOrder : ℕ) : ℝ)) *
          (F.conductor ^ a *
            (C_γ * (|b| + 2) ^ A_γ * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2)) * C_L) :=
        mul_le_mul hpoly_le
          (mul_le_mul (mul_le_mul_of_nonneg_left (hγ_bd b).2 hQa_nn)
            hF_bd (norm_nonneg _) (mul_nonneg hQa_nn hγ_nn))
          (by positivity) (by positivity)
    _ = C_tot * (|b| + 2) ^ A_tot * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := by
        dsimp only [C_tot, A_tot]; rw [Real.rpow_add (by positivity : (0 : ℝ) < |b| + 2)]; ring

/-- Argument estimate `π / 2 * |w.im| - w.re ≤ w.im * w.arg ≤ π / 2 * |w.im|` in the open
right half-plane `0 < w.re`. -/
private lemma im_mul_arg_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Real.pi / 2 * |w.im| - w.re ≤ w.im * w.arg ∧ w.im * w.arg ≤ Real.pi / 2 * |w.im| := by
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y →
      Real.pi / 2 * y - x ≤ y * ((x : ℂ) + (y : ℂ) * I).arg ∧
        y * ((x : ℂ) + (y : ℂ) * I).arg ≤ Real.pi / 2 * y := by
    intro x y hx hy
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
    have harg_ne_pi : z₀.arg ≠ Real.pi :=
      (Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [z₀, hmy.ne']))).ne
    have harg_w : w.arg = -z₀.arg := by
      rw [hconj_eq, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h harg_ne_pi]
    rw [abs_of_neg hy_neg, harg_w, show w.im * -z₀.arg = (-w.im) * z₀.arg by ring]
    exact hpos hw hmy
  · simp [hy_zero, hw.le]
  · have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp
    rw [abs_of_pos hy_pos, congrArg Complex.arg hw_eq]; exact hpos hw hy_pos

/-- Phragmén–Lindelöf vertical-strip bound for `‖F.xiFunction z‖` on `-2 ≤ z.re ≤ 6`. -/
theorem exists_vertical_strip_xiFunction_bound (hF : F.IsSelbergClass) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, z.re ∈ Icc (-2 : ℝ) 6 →
      ‖F.xiFunction z‖ ≤
        C * (|z.im| + 2) ^ B * Real.exp (-Real.pi * (F.degree / 2) * |z.im| / 2) := by
  obtain ⟨C₆, A₆, hC₆, hA₆, hbd6⟩ :=
    exists_vertical_line_xiFunction_bound hF (by norm_num : (1 : ℝ) < 6)
  obtain ⟨C₃, A₃, hC₃, hA₃, hbd3⟩ :=
    exists_vertical_line_xiFunction_bound hF (by norm_num : (1 : ℝ) < 3)
  have hbd_neg2 : ∀ b : ℝ, ‖F.xiFunction ((-2 : ℂ) + (b : ℂ) * I)‖ ≤
      C₃ * (|b| + 2) ^ A₃ * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2) := fun b ↦ by
    have hfe := congrArg norm (hF.functionalEquation ((-2 : ℂ) + (b : ℂ) * I))
    rw [norm_mul, hF.rootNumber_norm, one_mul, Complex.norm_conj,
      show 1 - starRingEnd ℂ ((-2 : ℂ) + (b : ℂ) * I) = (3 : ℂ) + (b : ℂ) * I by
        apply Complex.ext <;> simp; norm_num] at hfe
    rw [hfe]; exact hbd3 b
  have hd_nn : 0 ≤ F.degree / 2 := div_nonneg hF.degree_nonneg zero_le_two
  set B : ℝ := max A₆ A₃ + (F.degree / 2) * 10
  have hB_nn : 0 ≤ B := by positivity
  let g : ℂ → ℂ := fun z ↦ F.xiFunction z *
    Complex.exp (-(F.degree / 2 : ℂ) * (z + 4) * Complex.log (z + 4) -
      (B : ℂ) * Complex.log (z + 4))
  have hslit : ∀ z : ℂ, -3 < z.re → z + 4 ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hnorm_g : ∀ z : ℂ, -3 < z.re →
      ‖g z‖ = ‖F.xiFunction z‖ *
        ‖z + 4‖ ^ (-(F.degree / 2) * (z.re + 4) - B) *
        Real.exp ((F.degree / 2) * (z.im * Complex.arg (z + 4))) := by
    intro z hz
    have hpos4 : 0 < ‖z + 4‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hslit z hz))
    dsimp only [g]; rw [norm_mul, Complex.norm_exp, mul_assoc ‖F.xiFunction z‖]
    refine congrArg (‖F.xiFunction z‖ * ·) ?_
    rw [Real.rpow_def_of_pos hpos4, mul_comm (Real.log ‖z + 4‖), ← Real.exp_add]
    refine congrArg Real.exp ?_
    have hcoeff : -(F.degree / 2 : ℂ) * (z + 4) =
        ((-(F.degree / 2) * (z.re + 4) : ℝ) : ℂ) + ((-(F.degree / 2) * z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hre : (-(F.degree / 2 : ℂ) * (z + 4) * Complex.log (z + 4) -
        (B : ℂ) * Complex.log (z + 4)).re =
        -(F.degree / 2) * ((z.re + 4) * Real.log ‖z + 4‖ - z.im * Complex.arg (z + 4)) -
          B * Real.log ‖z + 4‖ := by
      rw [hcoeff]; simp [Complex.log_re, Complex.log_im]; ring
    rw [hre]; ring
  have hdiff_open : DifferentiableOn ℂ g {z : ℂ | -3 < z.re} := fun z hz ↦ by
    refine ((hF.xiEntire z).mul ?_).differentiableWithinAt
    have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (w + 4)) z :=
      (Complex.differentiableAt_log (hslit z hz)).comp z (differentiableAt_id.add_const (4 : ℂ))
    exact ((((differentiableAt_id.add_const (4 : ℂ)).const_mul (-(F.degree / 2 : ℂ))).mul hlog).sub
      (hlog.const_mul (B : ℂ))).cexp
  have hd_strip : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-2) 6) := by
    have hsub : closure (Complex.re ⁻¹' Ioo (-2 : ℝ) 6) ⊆ {z : ℂ | -3 < z.re} := by
      have hcl : IsClosed {z : ℂ | z.re ∈ Icc (-2 : ℝ) 6} :=
        isClosed_Icc.preimage Complex.continuous_re
      refine (hcl.closure_subset_iff.mpr
        fun z (hz : z ∈ Complex.re ⁻¹' Ioo (-2 : ℝ) 6) ↦ ⟨hz.1.le, hz.2.le⟩).trans fun z hz ↦ ?_
      change -3 < z.re; linarith [hz.1]
    exact (hdiff_open.mono hsub).diffContOnCl
  obtain ⟨ρ, _, C_ord, _, hord⟩ :=
    (TauCeti.isFiniteOrder_iff_exists_bound hF.xiEntire.continuous).mp hF.xi_finiteOrder
  set A_ord : ℝ := max ρ 1
  have hgrowth : ∃ A' B' : ℝ,
      g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-2) 6)]
        (fun w ↦ Real.exp (B' * ‖w‖ ^ A')) := by
    refine ⟨A_ord, 1 + Real.pi * (F.degree / 2) / 2,
      Asymptotics.IsBigO.of_bound (max C_ord 1) ?_⟩
    have hcob : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop 1
    filter_upwards [(hcob.filter_mono inf_le_left).and
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun z hz ↦ hz))]
      with z ⟨hn1, (hz : -2 < z.re ∧ z.re < 6)⟩
    have h4_ge : 2 ≤ ‖z + 4‖ :=
      (by simp; linarith [hz.1] : (2 : ℝ) ≤ (z + 4).re).trans (Complex.re_le_norm _)
    have hexp_le1 : ‖z + 4‖ ^ (-(F.degree / 2) * (z.re + 4) - B) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
        dsimp only [B]; nlinarith [hz.1, hz.2, le_max_left A₆ A₃])
    have harg_le : z.im * Complex.arg (z + 4) ≤ Real.pi / 2 * ‖z‖ := by
      have h1 := (im_mul_arg_of_re_pos (by simp; linarith [hz.1] : 0 < (z + 4).re)).2
      simp only [add_im, im_ofNat, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity))
    rw [Real.norm_eq_abs, Real.abs_exp, hnorm_g z (by linarith [hz.1])]
    calc ‖F.xiFunction z‖ * ‖z + 4‖ ^ (-(F.degree / 2) * (z.re + 4) - B) *
          Real.exp ((F.degree / 2) * (z.im * Complex.arg (z + 4)))
        ≤ (C_ord * Real.exp (‖z‖ ^ ρ)) * 1 * Real.exp ((F.degree / 2) * (Real.pi / 2 * ‖z‖)) := by
          gcongr; exact hord z
      _ ≤ max C_ord 1 * Real.exp ((1 + Real.pi * (F.degree / 2) / 2) * ‖z‖ ^ A_ord) := by
          rw [mul_one, mul_assoc, ← Real.exp_add]
          refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
            (by positivity)
          have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left ρ 1)
          have h2 : ‖z‖ ≤ ‖z‖ ^ A_ord := by
            simpa using Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right ρ 1)
          have h3 := mul_le_mul_of_nonneg_left h2 hd_nn
          nlinarith [Real.pi_pos]
  set C_bd : ℝ := max C₆ C₃ * (2 : ℝ) ^ (max A₆ A₃) * Real.exp ((F.degree / 2) * 10)
  have hC_bd_pos : 0 < C_bd := by positivity
  have hline_bd : ∀ a : ℝ, a ∈ Icc (-2 : ℝ) 6 → ∀ (C_a A_a : ℝ),
      0 < C_a → C_a ≤ max C₆ C₃ → 0 ≤ A_a → A_a ≤ max A₆ A₃ →
      (∀ b : ℝ, ‖F.xiFunction ((a : ℂ) + (b : ℂ) * I)‖ ≤
        C_a * (|b| + 2) ^ A_a * Real.exp (-Real.pi * (F.degree / 2) * |b| / 2)) →
      ∀ w : ℂ, w.re = a → ‖g w‖ ≤ C_bd := by
    intro a ha C_a A_a hCa hCa_le hAa hAa_le hξ_line w hw
    have hw_eq : w = (a : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have h4_ge2 : 2 ≤ ‖w + 4‖ :=
      (by simp [hw]; linarith [ha.1] : (2 : ℝ) ≤ (w + 4).re).trans (Complex.re_le_norm _)
    have hb2_le : |w.im| + 2 ≤ 2 * ‖w + 4‖ := by
      have h1 : |w.im| ≤ ‖w + 4‖ := by simpa using Complex.abs_im_le_norm (w + 4)
      linarith
    have hexp_pow : ‖w + 4‖ ^ (-(F.degree / 2) * (w.re + 4) - B) ≤ ‖w + 4‖ ^ (-A_a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        dsimp only [B]; nlinarith [ha.1, ha.2, hAa_le])
    have harg_hi := (im_mul_arg_of_re_pos (by simp [hw]; linarith [ha.1] : 0 < (w + 4).re)).2
    simp only [add_im, im_ofNat, add_zero] at harg_hi
    have hexp_arg : Real.exp ((F.degree / 2) * (w.im * Complex.arg (w + 4))) ≤
        Real.exp ((F.degree / 2) * 10) * Real.exp (Real.pi * (F.degree / 2) * |w.im| / 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left harg_hi hd_nn
      linarith [Real.pi_pos, show (F.degree / 2) * (Real.pi / 2 * |w.im|) =
        Real.pi * (F.degree / 2) * |w.im| / 2 by ring]
    have hξw : ‖F.xiFunction w‖ ≤
        C_a * (|w.im| + 2) ^ A_a * Real.exp (-Real.pi * (F.degree / 2) * |w.im| / 2) := by
      simpa only [← hw_eq] using hξ_line w.im
    rw [hnorm_g w (by linarith [ha.1])]
    calc ‖F.xiFunction w‖ * ‖w + 4‖ ^ (-(F.degree / 2) * (w.re + 4) - B) *
          Real.exp ((F.degree / 2) * (w.im * Complex.arg (w + 4)))
        ≤ (C_a * (|w.im| + 2) ^ A_a * Real.exp (-Real.pi * (F.degree / 2) * |w.im| / 2)) *
            ‖w + 4‖ ^ (-A_a) *
            (Real.exp ((F.degree / 2) * 10) *
              Real.exp (Real.pi * (F.degree / 2) * |w.im| / 2)) := by gcongr
      _ = C_a * ((|w.im| + 2) ^ A_a * ‖w + 4‖ ^ (-A_a)) * Real.exp ((F.degree / 2) * 10) *
            (Real.exp (-Real.pi * (F.degree / 2) * |w.im| / 2) *
              Real.exp (Real.pi * (F.degree / 2) * |w.im| / 2)) := by ring
      _ ≤ max C₆ C₃ * (2 : ℝ) ^ (max A₆ A₃) * Real.exp ((F.degree / 2) * 10) * 1 := by
          rw [← Real.exp_add, show -Real.pi * (F.degree / 2) * |w.im| / 2 +
            Real.pi * (F.degree / 2) * |w.im| / 2 = 0 by ring, Real.exp_zero]
          have hrat : (|w.im| + 2) ^ A_a * ‖w + 4‖ ^ (-A_a) ≤ (2 : ℝ) ^ (max A₆ A₃) := by
            calc (|w.im| + 2) ^ A_a * ‖w + 4‖ ^ (-A_a)
                ≤ (2 * ‖w + 4‖) ^ A_a * ‖w + 4‖ ^ (-A_a) := by gcongr
              _ = (2 : ℝ) ^ A_a * (‖w + 4‖ ^ A_a * ‖w + 4‖ ^ (-A_a)) := by
                  rw [Real.mul_rpow zero_le_two (by positivity)]; ring
              _ = (2 : ℝ) ^ A_a := by
                  rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
              _ ≤ (2 : ℝ) ^ (max A₆ A₃) := Real.rpow_le_rpow_of_exponent_le one_le_two hAa_le
          gcongr
      _ = C_bd := by ring
  have hg_strip : ∀ z : ℂ, z.re ∈ Icc (-2 : ℝ) 6 → ‖g z‖ ≤ C_bd := fun z hz ↦
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num : (-2 : ℝ) < 6)
      hd_strip hgrowth
      (hline_bd (-2) (by norm_num) C₃ A₃ hC₃ (le_max_right _ _) hA₃ (le_max_right _ _)
        (by simpa using hbd_neg2))
      (hline_bd 6 (by norm_num) C₆ A₆ hC₆ (le_max_left _ _) hA₆ (le_max_left _ _) hbd6) hz
  set A_fin : ℝ := (F.degree / 2) * 10 + B
  refine ⟨C_bd * (10 : ℝ) ^ A_fin * Real.exp ((F.degree / 2) * 10), A_fin, by positivity,
    by positivity, fun z hz ↦ ?_⟩
  have h4_ge2 : 2 ≤ ‖z + 4‖ :=
    (by simp; linarith [hz.1] : (2 : ℝ) ≤ (z + 4).re).trans (Complex.re_le_norm _)
  have h4_le : ‖z + 4‖ ≤ 10 * (|z.im| + 2) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z + 4)
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero] at h1
    rw [abs_of_pos (by linarith [hz.1] : 0 < z.re + 4)] at h1; nlinarith [hz.2, abs_nonneg z.im]
  have harg_lo := (im_mul_arg_of_re_pos (by simp; linarith [hz.1] : 0 < (z + 4).re)).1
  simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero] at harg_lo
  have hsolve : ‖F.xiFunction z‖ = ‖g z‖ * ‖z + 4‖ ^ ((F.degree / 2) * (z.re + 4) + B) *
      Real.exp (-(F.degree / 2) * (z.im * Complex.arg (z + 4))) := by
    rw [hnorm_g z (by linarith [hz.1])]
    calc ‖F.xiFunction z‖ = ‖F.xiFunction z‖ *
            (‖z + 4‖ ^ (-(F.degree / 2) * (z.re + 4) - B) *
              ‖z + 4‖ ^ ((F.degree / 2) * (z.re + 4) + B)) *
            (Real.exp ((F.degree / 2) * (z.im * Complex.arg (z + 4))) *
              Real.exp (-(F.degree / 2) * (z.im * Complex.arg (z + 4)))) := by
          rw [← Real.rpow_add (by positivity : 0 < ‖z + 4‖),
            show -(F.degree / 2) * (z.re + 4) - B + ((F.degree / 2) * (z.re + 4) + B) = 0 by ring,
            Real.rpow_zero, mul_one, ← Real.exp_add,
            show (F.degree / 2) * (z.im * Complex.arg (z + 4)) +
              -(F.degree / 2) * (z.im * Complex.arg (z + 4)) = 0 by ring, Real.exp_zero, mul_one]
      _ = ‖F.xiFunction z‖ * ‖z + 4‖ ^ (-(F.degree / 2) * (z.re + 4) - B) *
            Real.exp ((F.degree / 2) * (z.im * Complex.arg (z + 4))) *
            ‖z + 4‖ ^ ((F.degree / 2) * (z.re + 4) + B) *
            Real.exp (-(F.degree / 2) * (z.im * Complex.arg (z + 4))) := by ring
  refine hsolve.trans_le ?_
  calc ‖g z‖ * ‖z + 4‖ ^ ((F.degree / 2) * (z.re + 4) + B) *
        Real.exp (-(F.degree / 2) * (z.im * Complex.arg (z + 4)))
      ≤ C_bd * (10 * (|z.im| + 2)) ^ A_fin *
          (Real.exp ((F.degree / 2) * 10) * Real.exp (-Real.pi * (F.degree / 2) * |z.im| / 2)) := by
        refine mul_le_mul (mul_le_mul (hg_strip z hz)
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            dsimp only [A_fin]; nlinarith [hz.2])).trans
            (Real.rpow_le_rpow (by positivity) h4_le (by positivity)))
          (by positivity) hC_bd_pos.le) ?_ (Real.exp_nonneg _) (by positivity)
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left harg_lo hd_nn
        have h2 : (F.degree / 2) * (z.re + 4) ≤ (F.degree / 2) * 10 := by nlinarith [hz.2, hd_nn]
        linarith [show (F.degree / 2) * (Real.pi / 2 * |z.im| - (z.re + 4)) =
          Real.pi * (F.degree / 2) * |z.im| / 2 - (F.degree / 2) * (z.re + 4) by ring]
    _ = (C_bd * (10 : ℝ) ^ A_fin * Real.exp ((F.degree / 2) * 10)) * (|z.im| + 2) ^ A_fin *
          Real.exp (-Real.pi * (F.degree / 2) * |z.im| / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

/-- Polynomial-times-exponential lower bound on `‖F.xiFunction (2 + T * I)‖`. -/
theorem exists_center_xiFunction_lower_bound (hF : F.IsSelbergClass) :
    ∃ c₀ A₀ : ℝ, 0 < c₀ ∧ 0 ≤ A₀ ∧ ∀ T : ℝ,
      c₀ * (|T| + 2) ^ (-A₀) * Real.exp (-Real.pi * (F.degree / 2) * |T| / 2) ≤
        ‖F.xiFunction ((2 : ℂ) + (T : ℂ) * I)‖ := by
  have hsum2 : Summable fun n : ℕ ↦ ‖F.logDerivCoeff n‖ * (n : ℝ) ^ (-2 : ℝ) :=
    (hF.lSeriesSummable_logDerivCoeff (by norm_num : (1 : ℝ) < (2 : ℂ).re)).norm.congr fun n ↦ by
      rw [norm_LSeries_term_eq]
      rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  set C_L2 : ℝ := ∑' n : ℕ, ‖F.logDerivCoeff n‖ * (n : ℝ) ^ (-2 : ℝ)
  obtain ⟨C_γ, _, A_γ, hC_γ_pos, _, hA_γ_nn, hγ_bd⟩ :=
    exists_vertical_gamma_prod_bounds hF zero_lt_two
  refine ⟨F.conductor ^ (2 : ℝ) * C_γ * Real.exp (-C_L2), A_γ,
    mul_pos (mul_pos (Real.rpow_pos_of_pos hF.conductor_pos _) hC_γ_pos) (Real.exp_pos _),
    hA_γ_nn, fun T ↦ ?_⟩
  set s : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hs2 : (1 : ℝ) < s.re := by simp [s]
  rw [hF.xiFunction_eq_raw_of_one_lt_re hs2, rawXiFunction_def, rawPhiFunction_def,
    gammaFactor_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
  have hs1_ge : 1 ≤ ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((by simp [s] : (1 : ℝ) ≤ s.re).trans (Complex.re_le_norm s)))
      (one_le_pow₀
        ((by simp [s]; norm_num : (1 : ℝ) ≤ (s - 1).re).trans (Complex.re_le_norm (s - 1))))
  have hL_low : Real.exp (-C_L2) ≤ ‖F.funVal s‖ := by
    rw [← hF.eulerProduct_eq s hs2, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hnorm_le : ‖LSeries F.logDerivCoeff s‖ ≤ C_L2 :=
      (norm_tsum_le_tsum_norm (hF.lSeriesSummable_logDerivCoeff hs2).norm).trans
        ((hF.lSeriesSummable_logDerivCoeff hs2).norm.tsum_le_tsum (fun n ↦ by
          rw [norm_LSeries_term_eq]
          rcases eq_or_ne n 0 with rfl | hn <;> simp [s, *]) hsum2)
    linarith [neg_abs_le (LSeries F.logDerivCoeff s).re,
      (Complex.abs_re_le_norm (LSeries F.logDerivCoeff s)).trans hnorm_le]
  rw [show ‖(F.conductor : ℂ) ^ s‖ = F.conductor ^ (2 : ℝ) by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hF.conductor_pos]; simp [s]]
  have hQ2_nn : 0 ≤ F.conductor ^ (2 : ℝ) := Real.rpow_nonneg hF.conductor_pos.le _
  have hγ_nn : 0 ≤ C_γ * (|T| + 2) ^ (-A_γ) * Real.exp (-Real.pi * (F.degree / 2) * |T| / 2) :=
    mul_nonneg (mul_nonneg hC_γ_pos.le (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _)
  calc F.conductor ^ (2 : ℝ) * C_γ * Real.exp (-C_L2) * (|T| + 2) ^ (-A_γ) *
        Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)
      = 1 * (F.conductor ^ (2 : ℝ) *
          (C_γ * (|T| + 2) ^ (-A_γ) * Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)) *
          Real.exp (-C_L2)) := by ring
    _ ≤ ‖s‖ ^ F.poleOrder * ‖s - 1‖ ^ F.poleOrder *
          (F.conductor ^ (2 : ℝ) *
            (∏ j : Fin F.numGamma, ‖Complex.Gamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)‖) *
            ‖F.funVal s‖) :=
        mul_le_mul hs1_ge
          (mul_le_mul (mul_le_mul_of_nonneg_left (hγ_bd T).1 hQ2_nn) hL_low
            (Real.exp_nonneg _) (mul_nonneg hQ2_nn (Finset.prod_nonneg (f := fun j ↦
              ‖Complex.Gamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)‖)
              fun _ _ ↦ norm_nonneg _)))
          (mul_nonneg (mul_nonneg hQ2_nn hγ_nn) (Real.exp_nonneg _))
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))

/-- **Local zero-density bound in unit-height bands**: for every $F \in \mathcal{S}$, there
exists $C > 0$ such that the number of zeros of $\xi_F$ in $[0, 1] \times [T, T + 1]$, counted
with multiplicity, is at most $C \log(|T| + 2)$ for all $T \in \mathbb{R}$. -/
theorem exists_zeroCount_band_le_log (hF : F.IsSelbergClass) :
    ∃ C > 0, ∀ T : ℝ,
      (TauCeti.zeroCount F.xiFunction Set.univ {s : ℂ | T ≤ s.im ∧ s.im ≤ T + 1} : ℝ) ≤
        C * Real.log (|T| + 2) := by
  obtain ⟨C_up, B_up, hC_up, hB_up, hstrip⟩ := exists_vertical_strip_xiFunction_bound hF
  obtain ⟨c_lo, A_lo, hc_lo, hA_lo, hcenter⟩ := exists_center_xiFunction_lower_bound hF
  have hd_nn : 0 ≤ F.degree / 2 := div_nonneg hF.degree_nonneg zero_le_two
  set K_M : ℝ := C_up * Real.exp (2 * Real.pi * (F.degree / 2)) / c_lo
  have hK_M : 0 < K_M := by positivity
  set C_tot : ℝ := (2 * max (Real.log (max K_M 1)) 0 + (B_up + A_lo) * 4 + 1) / Real.log (4 / 3)
  refine ⟨C_tot, div_pos (by positivity) (Real.log_pos (by norm_num)), fun T ↦ ?_⟩
  set c : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hc_ne : F.xiFunction c ≠ 0 := hF.xiFunction_ne_zero_of_one_lt_re (by simp [c])
  have hc_norm_pos : 0 < ‖F.xiFunction c‖ := norm_pos_iff.mpr hc_ne
  let f_sc : ℂ → ℂ := fun z ↦ ((‖F.xiFunction c‖⁻¹ : ℝ) : ℂ) * F.xiFunction z
  have hf_sc_c : f_sc c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_norm_pos.ne')) hc_ne
  have hf_sc_norm_c : ‖f_sc c‖ = 1 := by
    simp [f_sc, Complex.norm_real, inv_mul_cancel₀ hc_norm_pos.ne']
  have hf_sc_an : AnalyticOnNhd ℂ f_sc (closedBall c 4) := fun z _ ↦
    analyticAt_const.mul (hF.xiEntire.analyticAt z)
  set M₀ : ℝ := max K_M 1 * (|T| + 10) ^ (B_up + A_lo)
  have hM₀_ge1 : 1 ≤ M₀ :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_rpow (by linarith [abs_nonneg T]) (by positivity))
  have hbound : ∀ z ∈ sphere c 4, ‖f_sc z‖ ≤ M₀ := by
    intro z hz; rw [mem_sphere_iff_norm] at hz
    have hre_mem : z.re ∈ Icc (-2 : ℝ) 6 := by
      have h1 : |z.re - 2| ≤ 4 := by simpa [c, hz] using Complex.abs_re_le_norm (z - c)
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    have him_diff : |z.im - T| ≤ 4 := by simpa [c, hz] using Complex.abs_im_le_norm (z - c)
    have him_up : |z.im| + 2 ≤ |T| + 10 := by
      have := abs_sub_abs_le_abs_sub z.im T; linarith [(abs_le.mp him_diff).2]
    have him_lo : |T| - 4 ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub T z.im; rw [abs_sub_comm] at this
      linarith [(abs_le.mp him_diff).2]
    dsimp only [f_sc]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_norm_pos),
      inv_mul_le_iff₀ hc_norm_pos]
    calc ‖F.xiFunction z‖
        ≤ C_up * (|z.im| + 2) ^ B_up * Real.exp (-Real.pi * (F.degree / 2) * |z.im| / 2) :=
          hstrip z hre_mem
      _ ≤ C_up * (|T| + 10) ^ B_up *
            (Real.exp (2 * Real.pi * (F.degree / 2)) *
              Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) him_up hB_up) hC_up.le) ?_
            (Real.exp_nonneg _) (by positivity)
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left him_lo (mul_nonneg Real.pi_pos.le hd_nn); linarith
      _ ≤ K_M * (|T| + 10) ^ (B_up + A_lo) *
            (c_lo * (|T| + 2) ^ (-A_lo) * Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)) := by
          have hge1 : (1 : ℝ) ≤ (|T| + 10) ^ A_lo * (|T| + 2) ^ (-A_lo) :=
            (by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero] :
              (1 : ℝ) = (|T| + 2) ^ A_lo * (|T| + 2) ^ (-A_lo)).trans_le (by gcongr; linarith)
          calc C_up * (|T| + 10) ^ B_up *
                (Real.exp (2 * Real.pi * (F.degree / 2)) *
                  Real.exp (-Real.pi * (F.degree / 2) * |T| / 2))
              = (C_up * Real.exp (2 * Real.pi * (F.degree / 2)) / c_lo) * (|T| + 10) ^ B_up *
                  1 * (c_lo * Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)) := by
                field_simp [hc_lo.ne']
            _ ≤ (C_up * Real.exp (2 * Real.pi * (F.degree / 2)) / c_lo) * (|T| + 10) ^ B_up *
                  ((|T| + 10) ^ A_lo * (|T| + 2) ^ (-A_lo)) *
                  (c_lo * Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)) := by gcongr
            _ = K_M * (|T| + 10) ^ (B_up + A_lo) *
                  (c_lo * (|T| + 2) ^ (-A_lo) *
                    Real.exp (-Real.pi * (F.degree / 2) * |T| / 2)) := by
                dsimp only [K_M]; rw [Real.rpow_add (by positivity)]; ring
      _ ≤ M₀ * ‖F.xiFunction c‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (hcenter T) (by positivity) (by positivity)
      _ = ‖F.xiFunction c‖ * M₀ := by ring
  have hdiv_sc : MeromorphicOn.divisor f_sc Set.univ =
      MeromorphicOn.divisor F.xiFunction Set.univ :=
    MeromorphicOn.divisor_const_smul (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_norm_pos.ne'))
  have hmer_ξ : MeromorphicOn F.xiFunction Set.univ := fun z _ ↦
    (hF.xiEntire.analyticAt z).meromorphicAt
  have hzc_eq : TauCeti.zeroCount F.xiFunction Set.univ {s : ℂ | T ≤ s.im ∧ s.im ≤ T + 1} =
      TauCeti.zeroCount f_sc Set.univ {s : ℂ | s.re ∈ Icc (0 : ℝ) 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1} := by
    rw [TauCeti.zeroCount_def, TauCeti.zeroCount_def, hdiv_sc, finsum_mem_def, finsum_mem_def]
    refine finsum_congr fun z ↦ ?_
    by_cases hz_strip : z.re ∈ Icc (0 : ℝ) 1
    · by_cases hz_im : T ≤ z.im ∧ z.im ≤ T + 1 <;>
        simp only [Set.indicator, Set.mem_ofPred_eq, hz_im, and_self, and_false, ↓reduceIte,
          hz_strip]
    · have hne : F.xiFunction z ≠ 0 :=
        fun h0 ↦ hz_strip (hF.re_mem_Icc_of_xiFunction_eq_zero h0)
      have hord0 : MeromorphicOn.divisor F.xiFunction Set.univ z = 0 := by
        rw [MeromorphicOn.divisor_apply hmer_ξ (Set.mem_univ z),
          (hF.xiEntire.analyticAt z).meromorphicOrderAt_eq]
        simp [analyticOrderAt_eq_zero.mpr (Or.inr hne)]
      simp only [Set.indicator, Set.mem_ofPred_eq, hz_strip, false_and, ↓reduceIte, hord0,
        Int.toNat_zero, ite_self]
  have hsub3 : {s : ℂ | s.re ∈ Icc (0 : ℝ) 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1} ⊆ closedBall c 3 := by
    intro s ⟨hre, him1, him2⟩; rw [mem_closedBall, dist_eq_norm]
    calc ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im (s - c)
      _ = |s.re - 2| + |s.im - T| := by simp [c]
      _ ≤ 2 + 1 := add_le_add (abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ = 3 := by norm_num
  have hjensen := AnalyticOnNhd.zeroCount_le (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    hM₀_ge1 hf_sc_an hf_sc_c hbound Set.univ hsub3
  rw [hf_sc_norm_c, div_one] at hjensen; rw [hzc_eq]
  have hlog2_pos : 0 < Real.log (|T| + 2) := Real.log_pos (by linarith [abs_nonneg T])
  have hlog10 : Real.log (|T| + 10) ≤ 4 * Real.log (|T| + 2) := by
    have hle_pow : |T| + 10 ≤ (|T| + 2) ^ (4 : ℕ) := by
      have ha : 0 ≤ |T| := abs_nonneg T; nlinarith [sq_nonneg |T|]
    exact (Real.log_le_log (by positivity) hle_pow).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlogM : Real.log M₀ ≤ (2 * max (Real.log (max K_M 1)) 0 + (B_up + A_lo) * 4 + 1) *
      Real.log (|T| + 2) := by
    dsimp only [M₀]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (|T| + 2) := by
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ |T| + 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith [abs_nonneg T]
      exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp_half
    have hmax_nn : 0 ≤ max (Real.log (max K_M 1)) 0 := le_max_right _ _
    have h1 : Real.log (max K_M 1) ≤
        (2 * max (Real.log (max K_M 1)) 0) * Real.log (|T| + 2) := by
      have h1a : Real.log (max K_M 1) ≤ max (Real.log (max K_M 1)) 0 := le_max_left _ _
      have h1b : 1 ≤ 2 * Real.log (|T| + 2) := by linarith
      nlinarith
    have h2 : 0 ≤ (B_up + A_lo) * 4 := by positivity
    nlinarith
  refine hjensen.trans ?_; dsimp only [C_tot]; rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hlogM (Real.log_pos (by norm_num)).le

/-- **Cumulative zero-density bound**: for every $F \in \mathcal{S}$, there exists $C > 0$ such
that the number of zeros of $\xi_F$ with $|\mathrm{Im}(\rho)| \le T$, counted with
multiplicity, is at most $C T \log T$ for all $T \ge 2$. -/
theorem exists_zeroCount_box_le_mul_log (hF : F.IsSelbergClass) :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T →
      (TauCeti.zeroCount F.xiFunction Set.univ {s : ℂ | |s.im| ≤ T} : ℝ) ≤
        C * T * Real.log T := by
  obtain ⟨C₁, hC₁, hband⟩ := hF.exists_zeroCount_band_le_log
  refine ⟨9 * C₁, by positivity, fun T hT ↦ ?_⟩
  set N : ℕ := ⌊T⌋₊
  have hN_le : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hmer_ξ : MeromorphicOn F.xiFunction Set.univ := fun z _ ↦
    (hF.xiEntire.analyticAt z).meromorphicAt
  have hfin_rect : ∀ M : ℝ, ({s : ℂ | |s.im| ≤ M} ∩
      Function.support
        (fun z ↦ (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat)).Finite := by
    intro M
    have hfin := TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := F.xiFunction) (U := Set.univ)
        (R := closedBall 0 (|M| + 2) ∩
          Function.support (MeromorphicOn.divisor F.xiFunction Set.univ))
        (isCompact_closedBall 0 (|M| + 2)) (subset_univ _) inter_subset_left)
    refine hfin.subset fun z ⟨hzM, hz_supp⟩ ↦ ⟨⟨?_, fun h0 ↦ hz_supp (by simp [h0])⟩, hz_supp⟩
    have hne : F.xiFunction z = 0 := by
      by_contra hne
      have hdiv0 : MeromorphicOn.divisor F.xiFunction Set.univ z = 0 := by
        rw [MeromorphicOn.divisor_apply hmer_ξ (Set.mem_univ z),
          (hF.xiEntire.analyticAt z).meromorphicOrderAt_eq]
        simp [analyticOrderAt_eq_zero.mpr (Or.inr hne)]
      exact hz_supp (by simp [hdiv0])
    have hre := hF.re_mem_Icc_of_xiFunction_eq_zero hne
    rw [mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 1 + |M| := add_le_add (abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩)
          ((Set.mem_ofPred_eq.mp hzM).trans (le_abs_self M))
      _ ≤ |M| + 2 := by linarith
  let I_box : Finset ℤ := Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
  have hcover : {s : ℂ | |s.im| ≤ T} ⊆
      ⋃ k ∈ I_box, {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} := by
    intro s hs; rw [Set.mem_ofPred_eq, abs_le] at hs
    simp only [mem_iUnion, Set.mem_ofPred_eq, I_box, Finset.mem_Icc]
    refine ⟨⌊s.im⌋, ⟨?_, ?_⟩, Int.floor_le s.im, (Int.lt_floor_add_one s.im).le⟩
    · have : ((-(N : ℤ) - 2 : ℤ) : ℝ) < (⌊s.im⌋ : ℝ) := by
        push_cast; linarith [hT_lt, hs.1, Int.lt_floor_add_one s.im]
      have : -(N : ℤ) - 2 < ⌊s.im⌋ := by exact_mod_cast this
      omega
    · have : ((⌊s.im⌋ : ℤ) : ℝ) < (N : ℝ) + 1 :=
        (Int.floor_le s.im).trans_lt (hs.2.trans_lt hT_lt)
      have : ⌊s.im⌋ < (N : ℤ) + 1 := by exact_mod_cast this
      omega
  have hsub_add : ∀ S : Finset ℤ,
      TauCeti.zeroCount F.xiFunction Set.univ
          (⋃ k ∈ S, {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1}) ≤
        ∑ k ∈ S, TauCeti.zeroCount F.xiFunction Set.univ
          {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
      set A := {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1}
      set B := ⋃ j ∈ S, {s : ℂ | (j : ℝ) ≤ s.im ∧ s.im ≤ (j : ℝ) + 1}
      let M_b : ℝ := |(k : ℝ)| + 1 + ∑ j ∈ S, (|(j : ℝ)| + 1)
      have hA_sub : A ⊆ {s : ℂ | |s.im| ≤ M_b} := fun s hs ↦ by
        rw [Set.mem_ofPred_eq, abs_le]
        have hsum_nn : 0 ≤ ∑ j ∈ S, (|(j : ℝ)| + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
        constructor <;> linarith [hs.1, hs.2, neg_abs_le (k : ℝ), le_abs_self (k : ℝ)]
      have hB_sub : B ⊆ {s : ℂ | |s.im| ≤ M_b} := fun s hs ↦ by
        simp only [B, mem_iUnion, Set.mem_ofPred_eq] at hs ⊢
        rcases hs with ⟨j, hjS, hjs1, hjs2⟩
        have hle_sum : |(j : ℝ)| + 1 ≤ ∑ i ∈ S, (|(i : ℝ)| + 1) :=
          Finset.single_le_sum (f := fun i : ℤ ↦ |(i : ℝ)| + 1) (fun _ _ ↦ by positivity) hjS
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (j : ℝ), le_abs_self (j : ℝ), abs_nonneg (k : ℝ)]
      have hfin_A := (hfin_rect M_b).subset (inter_subset_inter_left _ hA_sub)
      have hfin_B := (hfin_rect M_b).subset (inter_subset_inter_left _ hB_sub)
      have hfin_BA := hfin_B.subset (inter_subset_inter_left _ (Set.sdiff_subset (t := A)))
      rw [← union_sdiff_self, TauCeti.zeroCount_union disjoint_sdiff_self_right hfin_A hfin_BA]
      exact Nat.add_le_add_left
        ((TauCeti.zeroCount_mono (Set.sdiff_subset (t := A)) hfin_B).trans ih) _
  have hmono := TauCeti.zeroCount_mono hcover ((hfin_rect ((N : ℝ) + 1)).subset
    (inter_subset_inter_left _ fun s hs ↦ by
      simp only [I_box, mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq] at hs ⊢
      rcases hs with ⟨k, ⟨hk1, hk2⟩, hs1, hs2⟩
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
      have hnk_le : -(N : ℝ) - 1 ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_le]; constructor <;> linarith))
  have hsum_le : (∑ k ∈ I_box, (TauCeti.zeroCount F.xiFunction Set.univ
        {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} : ℝ)) ≤
      (I_box.card : ℝ) * (C₁ * Real.log (T + 3)) := by
    have hterm : ∀ k ∈ I_box,
        (TauCeti.zeroCount F.xiFunction Set.univ
          {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} : ℝ) ≤
        C₁ * Real.log (T + 3) := by
      intro k hk
      have hk_mem : -(N : ℤ) - 1 ≤ k ∧ k ≤ (N : ℤ) := Finset.mem_Icc.mp hk
      have hk_lo : -(N : ℝ) - 1 ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      have hk_hi : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_mem.2
      have hk_abs : |(k : ℝ)| ≤ (N : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (hband (k : ℝ)).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith)) hC₁.le)
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : (I_box.card : ℝ) ≤ 3 * T := by
    have hcard : I_box.card = 2 * N + 2 := by dsimp only [I_box]; rw [Int.card_Icc]; omega
    rw [hcard]; push_cast; linarith
  have hlog_le : Real.log (T + 3) ≤ 3 * Real.log T :=
    (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg T] : T + 3 ≤ T ^ (3 : ℕ))).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hT_pos : 0 < T := by linarith
  calc (TauCeti.zeroCount F.xiFunction Set.univ {s : ℂ | |s.im| ≤ T} : ℝ)
      ≤ (TauCeti.zeroCount F.xiFunction Set.univ
          (⋃ k ∈ I_box, {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1}) : ℝ) :=
        Nat.cast_le.mpr hmono
    _ ≤ (∑ k ∈ I_box, (TauCeti.zeroCount F.xiFunction Set.univ
          {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} : ℝ)) := by exact_mod_cast hsub_add I_box
    _ ≤ (I_box.card : ℝ) * (C₁ * Real.log (T + 3)) := hsum_le
    _ ≤ (3 * T) * (C₁ * (3 * Real.log T)) :=
        mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hlog_le hC₁.le)
          (mul_nonneg hC₁.le (Real.log_nonneg (by linarith))) (mul_nonneg zero_le_three hT_pos.le)
    _ = 9 * C₁ * T * Real.log T := by ring

end IsSelbergClass

end SelbergLFunction

end SelbergClass
