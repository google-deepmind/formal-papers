/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekContour

/-!
# Gonek–Landau Uniform Explicit Formula and Rational Zero Exponential Sums

This module defines `nearestPrimePowerDist x`, the distance from `x : ℝ` to the nearest prime
power `p ^ r ≠ x`, proves strict positivity, rational separation `1 / b ≤ ⟨a / b⟩`, diagonal
evaluations, and `Ω(T log T)` growth sharpness in Lean with standard Lean axioms, proves the
Gonek–Landau uniform explicit formula unconditionally under standard Lean axioms, and deduces under
`RiemannHypothesis` the dyadic rational zero exponential sum estimate over `T < γ ≤ 2T`.

## Main declarations

* `RiemannZeta.DerivativeMoments.nearestPrimePowerDist`,
  `RiemannZeta.DerivativeMoments.nearestPrimePowerDist_def`,
  `RiemannZeta.DerivativeMoments.nearestPrimePowerDist_pos`,
  `RiemannZeta.DerivativeMoments.inv_natCast_le_nearestPrimePowerDist_div`: distance to the
  nearest distinct prime power, strict positivity, and rational separation `1 / b ≤ ⟨a / b⟩`.
* `RiemannZeta.DerivativeMoments.gonek_kirila_landau_zero_exp_sum_diag`,
  `RiemannZeta.DerivativeMoments.not_gonek_landau_diag_isBigO_T`: exact diagonal evaluation
  `a = b` and unconditional failure of an `O(T)` bound at `a = b = 1`.
* `RiemannZeta.DerivativeMoments.gonek_landau_explicit_formula`: unconditional proof of the
  Gonek–Landau uniform explicit formula for `∑_{0 < γ ≤ T} x ^ ρ`.
* `RiemannZeta.DerivativeMoments.gonek_kirila_landau_zero_exp_sum`: conditional dyadic rational
  zero exponential sum bound under `RiemannHypothesis`.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Distance to Nearest Distinct Prime Power and Diagonal Sharpness -/

private def primePowerDistSet (x : ℝ) : Set ℝ :=
  {d : ℝ | ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ ((p ^ r : ℕ) : ℝ) ≠ x ∧
    d = |x - ((p ^ r : ℕ) : ℝ)|}

/-- Distance from `x : ℝ` to the nearest prime power `p ^ r` (`p` prime, `r ≥ 1`) other than
`x` itself. -/
noncomputable def nearestPrimePowerDist (x : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ ((p ^ r : ℕ) : ℝ) ≠ x ∧
    d = |x - ((p ^ r : ℕ) : ℝ)|}

/-- Definitional unfolding of `nearestPrimePowerDist`. -/
theorem nearestPrimePowerDist_def (x : ℝ) :
    nearestPrimePowerDist x =
      sInf {d : ℝ | ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ ((p ^ r : ℕ) : ℝ) ≠ x ∧
        d = |x - ((p ^ r : ℕ) : ℝ)|} := by
  rfl

private lemma primePowerDistSet_nonempty (x : ℝ) : (primePowerDistSet x).Nonempty := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Nat.floor |x| + 2)
  have hx_lt : x < ((p ^ 1 : ℕ) : ℝ) := by
    have h1 : x ≤ |x| := le_abs_self x
    have h2 : |x| < (Nat.floor |x| : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have h3 : (Nat.floor |x| : ℝ) + 2 ≤ ((p ^ 1 : ℕ) : ℝ) := by
      rw [pow_one]; exact_mod_cast hp_ge
    linarith
  exact ⟨|x - ((p ^ 1 : ℕ) : ℝ)|, p, 1, hp, le_rfl, hx_lt.ne', rfl⟩

/-- `nearestPrimePowerDist x` is strictly positive for every `x : ℝ`. -/
theorem nearestPrimePowerDist_pos (x : ℝ) : 0 < nearestPrimePowerDist x := by
  set N : ℕ := Nat.floor |x| + 2
  let F : Finset (ℕ × ℕ) := (Finset.Icc 2 N ×ˢ Finset.Icc 1 N).filter
    fun pr ↦ pr.1.Prime ∧ ((pr.1 ^ pr.2 : ℕ) : ℝ) ≠ x
  let g : ℕ × ℕ → ℝ := fun pr ↦ |x - ((pr.1 ^ pr.2 : ℕ) : ℝ)|
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ pr ∈ F, m ≤ g pr := by
    by_cases hF : F.Nonempty
    · exact ⟨min 1 (F.inf' hF g), lt_min zero_lt_one ((Finset.lt_inf'_iff hF).mpr fun pr hpr ↦
        abs_sub_pos.mpr (Finset.mem_filter.mp hpr).2.2.symm),
        min_le_left _ _, fun pr hpr ↦ (min_le_right _ _).trans (Finset.inf'_le g hpr)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      exact ⟨1, zero_lt_one, le_rfl, fun pr hpr ↦ by simp [hF] at hpr⟩
  refine lt_of_lt_of_le hm_pos (le_csInf (primePowerDistSet_nonempty x) fun d hd ↦ ?_)
  obtain ⟨p, r, hp, hr, hne, rfl⟩ := hd
  rcases le_or_gt (p ^ r) N with hle | hgt
  · have hp_le : p ≤ N := (Nat.le_self_pow (by omega) p).trans hle
    have hr_le : r ≤ N := by
      have h1 : r < 2 ^ r := Nat.lt_pow_self one_lt_two
      have h2 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
      omega
    exact hm_le.2 (p, r) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
        Finset.mem_Icc.mpr ⟨hr, hr_le⟩⟩, hp, hne⟩)
  · have h1 : x ≤ |x| := le_abs_self x
    have h2 : |x| < (Nat.floor |x| : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have h3 : (Nat.floor |x| : ℝ) + 3 ≤ ((p ^ r : ℕ) : ℝ) := by
      have hnat : Nat.floor |x| + 3 ≤ p ^ r := hgt
      exact_mod_cast hnat
    have habs : 1 ≤ |x - ((p ^ r : ℕ) : ℝ)| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    exact hm_le.1.trans habs

/-- Rational separation bound: for natural numbers `a ≠ b` with `1 ≤ b`,
`1 / b ≤ nearestPrimePowerDist (a / b)`. -/
theorem inv_natCast_le_nearestPrimePowerDist_div {a b : ℕ} (hb : 1 ≤ b) (_hab : a ≠ b) :
    (1 : ℝ) / b ≤ nearestPrimePowerDist ((a : ℝ) / b) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  refine le_csInf (primePowerDistSet_nonempty _) fun d hd ↦ ?_
  obtain ⟨p, r, _, _, hne, rfl⟩ := hd
  have hne_nat : a ≠ b * p ^ r := by
    rintro rfl; apply hne; push_cast; field_simp [hb_pos.ne']
  have hnum : (1 : ℝ) ≤ |(a : ℝ) - ((b * p ^ r : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have hle : (a : ℝ) + 1 ≤ ((b * p ^ r : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have hle : ((b * p ^ r : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hdiv_eq : (a : ℝ) / b - ((p ^ r : ℕ) : ℝ) =
      ((a : ℝ) - ((b * p ^ r : ℕ) : ℝ)) / (b : ℝ) := by push_cast; field_simp [hb_pos.ne']
  exact (div_le_div_of_nonneg_right hnum hb_pos.le).trans_eq
    (by rw [hdiv_eq, abs_div, abs_of_pos hb_pos])

/-- Exact diagonal evaluation (`a = b ≥ 1`) of the dyadic zero exponential sum. -/
theorem gonek_kirila_landau_zero_exp_sum_diag (T : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
        RiemannZeta.PairCorrelation.zetaZerosIoc T,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
        ((a : ℂ) / (a : ℂ)) ^ (Complex.I * ρ.im)) =
      ((RiemannZeta.PairCorrelation.zeroCount (2 * T) -
        RiemannZeta.PairCorrelation.zeroCount T : ℝ) : ℂ) := by
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq :
      (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((a : ℂ) / (a : ℂ)) ^ (Complex.I * ρ.im)) =
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) :=
    Finset.sum_congr rfl fun ρ _ ↦ by rw [div_self ha0, Complex.one_cpow, mul_one]
  rw [hsum_eq]
  rcases le_total T 0 with hT | hT
  · have hT2 : 2 * T ≤ 0 := by linarith
    simp [RiemannZeta.PairCorrelation.zetaZerosIoc_eq_empty_of_nonpos hT,
      RiemannZeta.PairCorrelation.zetaZerosIoc_eq_empty_of_nonpos hT2,
      RiemannZeta.PairCorrelation.zeroCount_eq_zero_of_nonpos hT,
      RiemannZeta.PairCorrelation.zeroCount_eq_zero_of_nonpos hT2]
  · have hsdiff := Finset.sum_sdiff
      (RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by linarith : T ≤ 2 * T))
      (f := fun ρ : ℂ ↦ (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ))
    have hzc : ∀ U : ℝ,
        (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ)) =
          ((RiemannZeta.PairCorrelation.zeroCount U : ℝ) : ℂ) := fun U ↦ by
      rw [RiemannZeta.PairCorrelation.zeroCount_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by simp
    rw [hzc T, hzc (2 * T)] at hsdiff
    rw [Complex.ofReal_sub]
    exact eq_sub_of_add_eq hsdiff

/-- Unconditional diagonal sharpness: at `a = b = 1`, the dyadic zero exponential sum grows like
`(T / (2 * π)) * log T` and is not `O(T)` as `T → +∞`. -/
theorem not_gonek_landau_diag_isBigO_T :
    ¬ (∃ C > 0, ∀ᶠ T in Filter.atTop,
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((1 : ℂ) / (1 : ℂ)) ^ (Complex.I * ρ.im))‖ ≤ C * T) := by
  rintro ⟨C, hC, hEv⟩
  set c₀ : ℝ := Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi)
  set c₁ : ℝ := 4 * Real.log 2 + 44
  let g : ℝ → ℝ := fun T ↦
    (1 / (2 * Real.pi)) * Real.log T + (-c₀ - 8 * (Real.log T / T) - c₁ / T)
  have hg_atTop : Tendsto g atTop atTop := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 / (2 * Real.pi)) * Real.log T) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by positivity)
    have h2 : Tendsto (fun T : ℝ ↦ -c₀ - 8 * (Real.log T / T) - c₁ / T) atTop (𝓝 (-c₀)) := by
      have hlog : Tendsto (fun T : ℝ ↦ Real.log T / T) atTop (𝓝 0) := by
        simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using ((tendsto_const_nhds (x := -c₀)).sub (hlog.const_mul 8)).sub
        (tendsto_const_nhds.div_atTop tendsto_id)
    exact h1.atTop_add h2
  have hle_ev : ∀ᶠ T in atTop, g T ≤ C := by
    filter_upwards [hEv, eventually_ge_atTop (10 : ℝ)] with T hT_bd hT10
    have hT_pos : 0 < T := by linarith
    have hdiag : (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((1 : ℂ) / (1 : ℂ)) ^ (Complex.I * ρ.im)) =
        ((RiemannZeta.PairCorrelation.zeroCount (2 * T) -
          RiemannZeta.PairCorrelation.zeroCount T : ℝ) : ℂ) := by
      simpa using gonek_kirila_landau_zero_exp_sum_diag T le_rfl
    rw [hdiag, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      (RiemannZeta.PairCorrelation.zeroCount_mono (by linarith)))] at hT_bd
    have hN2T := (abs_le.mp (RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le
      (by linarith : 10 ≤ 2 * T))).1
    have hNT := (abs_le.mp (RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le hT10)).2
    have hlog_mono : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
        Real.log (2 * T / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hlog1 : Real.log (T / (2 * Real.pi * Real.exp 1)) =
        Real.log T - Real.log (2 * Real.pi * Real.exp 1) :=
      Real.log_div hT_pos.ne' (by positivity)
    have hlog2 : Real.log (2 * T) = Real.log 2 + Real.log T :=
      Real.log_mul two_ne_zero hT_pos.ne'
    have h2T_eq : 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) := by ring
    have hTg : T * g T =
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) -
          (8 * Real.log T + 4 * Real.log 2 + 44) := by
      rw [hlog1]; dsimp only [g, c₀, c₁]; field_simp [hT_pos.ne', Real.pi_pos.ne']; ring
    rw [h2T_eq, mul_assoc, hlog2] at hN2T
    have hmul_le := mul_le_mul_of_nonneg_left hlog_mono (by positivity : 0 ≤ T / (2 * Real.pi))
    have hdiff_ge : T * g T ≤ RiemannZeta.PairCorrelation.zeroCount (2 * T) -
        RiemannZeta.PairCorrelation.zeroCount T := by linarith
    exact le_of_mul_le_mul_left (hdiff_ge.trans (hT_bd.trans_eq (mul_comm C T))) hT_pos
  obtain ⟨T, hg_gt, hg_le⟩ := (hg_atTop.eventually_gt_atTop C).and hle_ev |>.exists
  linarith

/-! ## Section 2: Gonek–Landau Uniform Explicit Formula and Rational Zero Sums -/

/-- **Gonek–Landau uniform explicit formula** (Gonek 1993; Kirila 2020):
uniformly for `1 < x` and `2 ≤ T`, `∑_{0 < γ ≤ T} x ^ ρ = -(T / (2π)) Λ(x)` up to error
`O(x log(2xT) log log(3x) + log x min(T, x / ⟨x⟩) + log(2T) min(T, 1 / log x))`. -/
theorem gonek_landau_explicit_formula :
    ∃ C > 0, ∀ {x T : ℝ}, 1 < x → 2 ≤ T →
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
        ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  obtain ⟨C, hC, hGL⟩ := PaperLib.ZetaDerivativeMoments.gonek_landau_explicit_formula_of_sep
  refine ⟨C, hC, fun {x T} hx hT ↦ hGL hx hT (nearestPrimePowerDist_pos x) fun p r hp hr hne ↦ ?_⟩
  exact csInf_le ⟨0, fun _ hd ↦ by obtain ⟨_, _, _, _, _, rfl⟩ := hd; exact abs_nonneg _⟩
    ⟨p, r, hp, hr, hne, rfl⟩

private lemma cpow_ofReal_eq_sqrt_mul {x : ℝ} (hx : 0 < x) (ρ : ℂ) (hre : ρ.re = 1 / 2) :
    (x : ℂ) ^ ρ = ((Real.sqrt x : ℝ) : ℂ) * (x : ℂ) ^ (Complex.I * ρ.im) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hρ : ρ = (1 / 2 : ℂ) + Complex.I * ρ.im := Complex.ext (by simp [hre]) (by simp)
  nth_rw 1 [hρ]
  rw [Complex.cpow_add _ _ hx0]
  congr 1
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, ← Complex.ofReal_cpow hx.le, ← Real.sqrt_eq_rpow]

private lemma norm_natCast_div_cpow_I_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℝ) :
    ‖((a : ℂ) / (b : ℂ)) ^ (Complex.I * t)‖ = 1 := by
  have hx : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
  have hrew : ((a : ℂ) / (b : ℂ)) ^ (Complex.I * t) =
      Complex.exp (((Real.log ((a : ℝ) / (b : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b, ← Complex.ofReal_div,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
    congr 1; push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma zeroCount_two_mul_le {T : ℝ} (hT : 2 ≤ T) :
    RiemannZeta.PairCorrelation.zeroCount (2 * T) ≤
      (2 / Real.pi + 15 / Real.log 2 +
        RiemannZeta.PairCorrelation.zeroCount 10 / (2 * Real.log 2)) * T * Real.log T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT
  set C_N : ℝ := 2 / Real.pi + 15 / Real.log 2 +
    RiemannZeta.PairCorrelation.zeroCount 10 / (2 * Real.log 2)
  have hC1 : 2 / Real.pi + 15 / Real.log 2 ≤ C_N :=
    le_add_of_nonneg_right
      (div_nonneg (RiemannZeta.PairCorrelation.zeroCount_nonneg 10) (by positivity))
  rcases le_or_gt 5 T with hT5 | hT5
  · have hbd := (abs_le.mp (RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le
      (by linarith : 10 ≤ 2 * T))).2
    have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      nlinarith [Real.two_le_pi, Real.add_one_le_exp (1 : ℝ)]
    have hlog_div : Real.log (2 * T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) h2pie)
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * T ≤ T ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have h1_le : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT
    have hT_ge : 1 ≤ T / 5 := (one_le_div (by norm_num)).mpr hT5
    have ht1 : (2 * T / (2 * Real.pi)) * Real.log (2 * T / (2 * Real.pi * Real.exp 1)) ≤
        (2 / Real.pi) * T * Real.log T :=
      (mul_le_mul_of_nonneg_left (hlog_div.trans hlog2T) (by positivity)).trans_eq (by ring)
    have ht2 : 4 * Real.log (2 * T) + 22 ≤ (15 / Real.log 2) * T * Real.log T := by
      have hdiv : (8 : ℝ) / 5 ≤ 4 / Real.log 2 := by
        rw [div_le_div_iff₀ (by norm_num) hlog2]; linarith [Real.log_two_lt_d9]
      have h8 : 8 * Real.log T ≤ (4 / Real.log 2) * T * Real.log T := calc
        8 * Real.log T = 8 * 1 * Real.log T := by ring
        _ ≤ 8 * (T / 5) * Real.log T := by gcongr
        _ = (8 / 5) * (T * Real.log T) := by ring
        _ ≤ (4 / Real.log 2) * (T * Real.log T) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (4 / Real.log 2) * T * Real.log T := by ring
      have h22 : (22 : ℝ) ≤ (11 / Real.log 2) * T * Real.log T := calc
        (22 : ℝ) = 22 * 1 * 1 := by ring
        _ ≤ 22 * (T / 5) * (Real.log T / Real.log 2) := by gcongr
        _ = ((22 / 5) / Real.log 2) * T * Real.log T := by ring
        _ ≤ (11 / Real.log 2) * T * Real.log T := by gcongr; norm_num
      calc 4 * Real.log (2 * T) + 22 ≤ 8 * Real.log T + 22 := by linarith
        _ ≤ (4 / Real.log 2) * T * Real.log T + (11 / Real.log 2) * T * Real.log T :=
            add_le_add h8 h22
        _ = (15 / Real.log 2) * T * Real.log T := by ring
    have hsum : RiemannZeta.PairCorrelation.zeroCount (2 * T) ≤
        (2 / Real.pi + 15 / Real.log 2) * T * Real.log T := calc
      RiemannZeta.PairCorrelation.zeroCount (2 * T)
        ≤ (2 * T / (2 * Real.pi)) * Real.log (2 * T / (2 * Real.pi * Real.exp 1)) +
            (4 * Real.log (2 * T) + 22) := by linarith
      _ ≤ (2 / Real.pi) * T * Real.log T + (15 / Real.log 2) * T * Real.log T :=
          add_le_add ht1 ht2
      _ = (2 / Real.pi + 15 / Real.log 2) * T * Real.log T := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by linarith))
      hlogT_pos.le)
  · have hmono := RiemannZeta.PairCorrelation.zeroCount_mono (by linarith : 2 * T ≤ 10)
    have h1 : 1 ≤ (T * Real.log T) / (2 * Real.log 2) :=
      (one_le_div (by positivity)).mpr (mul_le_mul hT hlogT hlog2.le (by linarith))
    have h2 : RiemannZeta.PairCorrelation.zeroCount 10 ≤
        (RiemannZeta.PairCorrelation.zeroCount 10 / (2 * Real.log 2)) * T * Real.log T := calc
      RiemannZeta.PairCorrelation.zeroCount 10
        = RiemannZeta.PairCorrelation.zeroCount 10 * 1 := (mul_one _).symm
      _ ≤ RiemannZeta.PairCorrelation.zeroCount 10 * ((T * Real.log T) / (2 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left h1 (RiemannZeta.PairCorrelation.zeroCount_nonneg 10)
      _ = (RiemannZeta.PairCorrelation.zeroCount 10 / (2 * Real.log 2)) * T * Real.log T := by ring
    have h3 : RiemannZeta.PairCorrelation.zeroCount 10 / (2 * Real.log 2) ≤ C_N := by
      dsimp only [C_N]; linarith [show 0 ≤ 2 / Real.pi + 15 / Real.log 2 by positivity]
    exact (hmono.trans h2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (by linarith)) hlogT_pos.le)

private lemma vonMangoldtReal_div_sqrt_le_two {x : ℝ} (hx : 1 < x) :
    vonMangoldtReal x / Real.sqrt x ≤ 2 := by
  have hvm_le : vonMangoldtReal x ≤ Real.log x := by
    rw [vonMangoldtReal_def]; split_ifs with h
    · obtain ⟨n, rfl⟩ := h; rw [Nat.floor_natCast]; exact ArithmeticFunction.vonMangoldt_le_log
    · exact Real.log_nonneg hx.le
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt (by linarith)]; ring
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))]
  exact (div_le_div_of_nonneg_right (hvm_le.trans hlog_le) (Real.sqrt_nonneg x)).trans
    (div_le_of_le_mul₀ (Real.sqrt_nonneg x) zero_le_two le_rfl)

private lemma one_div_natCast_le_log_div {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) :
    (1 : ℝ) / (a : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  have hba : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hab
  have h2 : (b : ℝ) / (a : ℝ) - 1 ≤ -(1 / (a : ℝ)) := by
    rw [div_sub_one ha_pos.ne', ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) ha_pos.le
  have hinv : Real.log ((a : ℝ) / (b : ℝ)) = -Real.log ((b : ℝ) / (a : ℝ)) := by
    rw [← inv_div (b : ℝ) (a : ℝ), Real.log_inv]
  linarith

private lemma gonek_kirila_landau_zero_exp_sum_lt (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T : ℝ} {a b : ℕ}, 2 ≤ T → 1 ≤ b → b < a →
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
        ((-(T / (2 * Real.pi)) *
          (vonMangoldtReal ((a : ℝ) / (b : ℝ)) /
            Real.sqrt ((a : ℝ) / (b : ℝ))) : ℝ) : ℂ)‖ ≤
        C * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
  obtain ⟨C₀, hC₀, hGL⟩ := gonek_landau_explicit_formula
  set C_N : ℝ := 2 / Real.pi + 15 / Real.log 2 +
    RiemannZeta.PairCorrelation.zeroCount 10 / (2 * Real.log 2)
  have hC_N : 0 < C_N := by
    have := RiemannZeta.PairCorrelation.zeroCount_nonneg 10
    have := Real.log_pos one_lt_two; positivity
  set C₁ : ℝ := C_N / Real.log 2 + 1 / (Real.pi * (Real.log 2) ^ 2)
  set C₂ : ℝ := 2 * C₀ * (20 + 5 / Real.log 2)
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {T a b} hT hb hab ↦ ?_⟩
  have ha : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < a := by positivity
  have hb_pos : (0 : ℝ) < b := by positivity
  set x : ℝ := (a : ℝ) / (b : ℝ)
  have hx1 : 1 < x := (one_lt_div hb_pos).mpr (Nat.cast_lt.mpr hab)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT
  have h1_le_logT : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT
  rcases le_or_gt T (Real.sqrt ((a : ℝ) * b)) with hlarge | hsmall
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C₁ C₂) (Real.sqrt_nonneg _)) (sq_nonneg _))
    have hsum_bd :
        ‖∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)‖ ≤
          (C_N / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := calc
      ‖_‖ ≤ ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T,
            ‖(RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
              ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)‖ := norm_sum_le _ _
      _ = ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) :=
          Finset.sum_congr rfl fun ρ _ ↦ by
            rw [norm_mul, norm_natCast_div_cpow_I_mul ha hb, mul_one, Complex.norm_natCast]
      _ ≤ RiemannZeta.PairCorrelation.zeroCount (2 * T) := by
          rw [RiemannZeta.PairCorrelation.zeroCount_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ C_N * T * Real.log T := zeroCount_two_mul_le hT
      _ = C_N * T * 1 * Real.log T := by ring
      _ ≤ C_N * Real.sqrt ((a : ℝ) * b) * (Real.log T / Real.log 2) * Real.log T := by gcongr
      _ = (C_N / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by ring
    have hmain_bd :
        ‖((-(T / (2 * Real.pi)) * (vonMangoldtReal x / Real.sqrt x) : ℝ) : ℂ)‖ ≤
          (1 / (Real.pi * (Real.log 2) ^ 2)) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ T / (2 * Real.pi)),
        abs_of_nonneg (div_nonneg (vonMangoldtReal_nonneg x) (Real.sqrt_nonneg x))]
      calc (T / (2 * Real.pi)) * (vonMangoldtReal x / Real.sqrt x)
          ≤ (T / (2 * Real.pi)) * 2 :=
            mul_le_mul_of_nonneg_left (vonMangoldtReal_div_sqrt_le_two hx1) (by positivity)
        _ = (1 / Real.pi) * T * 1 * 1 := by ring
        _ ≤ (1 / Real.pi) * Real.sqrt ((a : ℝ) * b) * (Real.log T / Real.log 2) *
              (Real.log T / Real.log 2) := by gcongr
        _ = (1 / (Real.pi * (Real.log 2) ^ 2)) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
            ring
    exact ((norm_sub_le _ _).trans (add_le_add hsum_bd hmain_bd)).trans_eq
      (by dsimp only [C₁]; ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right C₁ C₂) (Real.sqrt_nonneg _)) (sq_nonneg _))
    have ha_lt_T2 : (a : ℝ) < T ^ 2 := calc
      (a : ℝ) ≤ (a : ℝ) * b := le_mul_of_one_le_right ha_pos.le (Nat.one_le_cast.mpr hb)
      _ = (Real.sqrt ((a : ℝ) * b)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < T ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((a : ℝ) * b)]) hsmall
    have hx_lt_T2 : x < T ^ 2 :=
      (div_le_self ha_pos.le (Nat.one_le_cast.mpr hb)).trans_lt ha_lt_T2
    have h4T2 : 4 ≤ T ^ 2 := by nlinarith
    have hsqrt_inv_mul_a : (Real.sqrt x)⁻¹ * (a : ℝ) = Real.sqrt ((a : ℝ) * b) := by
      rw [inv_eq_one_div, one_div_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
        ← Real.sqrt_mul (by positivity)]
      have hmul : (a : ℝ) * b * x = (a : ℝ) ^ 2 := by dsimp only [x]; field_simp [hb_pos.ne']
      rw [hmul, Real.sqrt_sq ha_pos.le]
    have hE_bd : ∀ U : ℝ, 2 ≤ U → U ≤ 2 * T →
        (Real.sqrt x)⁻¹ *
          ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((U / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
          C₀ * (20 + 5 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 :=
      fun U hU2 hU2T ↦ by
        have hGL_U := hGL hx1 hU2
        have hmin1 : min U (x / nearestPrimePowerDist x) ≤ (a : ℝ) :=
          (min_le_right _ _).trans ((div_le_div₀ (by positivity) le_rfl (by positivity)
            (inv_natCast_le_nearestPrimePowerDist_div hb (by omega : a ≠ b))).trans_eq
            (by dsimp only [x]; field_simp [hb_pos.ne']))
        have hmin2 : min U (1 / Real.log x) ≤ (a : ℝ) := by
          refine (min_le_right _ _).trans ((div_le_iff₀ (Real.log_pos hx1)).mpr ?_)
          have hmul := mul_le_mul_of_nonneg_left (one_div_natCast_le_log_div hb hab) ha_pos.le
          rwa [mul_one_div_cancel ha_pos.ne'] at hmul
        have hlogx_le : Real.log x ≤ 2 * Real.log T :=
          (Real.log_le_log (by positivity) hx_lt_T2.le).trans_eq (by rw [Real.log_pow]; norm_num)
        have h3x_gt : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
        have hlog3x_gt1 : 1 < Real.log (3 * x) := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h3x_gt
        have hll3x_nn : 0 ≤ Real.log (Real.log (3 * x)) := Real.log_nonneg hlog3x_gt1.le
        have hll3x_le : Real.log (Real.log (3 * x)) ≤ 4 * Real.log T := by
          have h1 : Real.log (Real.log (3 * x)) ≤ Real.log (3 * x) := by
            linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog3x_gt1)]
          exact h1.trans ((Real.log_le_log (by positivity) (by nlinarith : 3 * x ≤ T ^ 4)).trans_eq
            (by rw [Real.log_pow]; norm_num))
        have hlog2xU_le : Real.log (2 * x * U) ≤ 5 * Real.log T := by
          have h1 : 2 * x * U ≤ T ^ 5 := calc
            2 * x * U ≤ 2 * T ^ 2 * (2 * T) := by gcongr
            _ = 4 * T ^ 3 := by ring
            _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right h4T2 (by positivity)
            _ = T ^ 5 := by ring
          exact (Real.log_le_log (by positivity) h1).trans_eq (by rw [Real.log_pow]; norm_num)
        have hlog2U_le : Real.log (2 * U) ≤ 3 * Real.log T := by
          have h1 : 2 * U ≤ T ^ 3 := calc
            2 * U ≤ 2 * (2 * T) := by gcongr
            _ = 4 * T := by ring
            _ ≤ T ^ 2 * T := mul_le_mul_of_nonneg_right h4T2 (by linarith)
            _ = T ^ 3 := by ring
          exact (Real.log_le_log (by positivity) h1).trans_eq (by rw [Real.log_pow]; norm_num)
        have hlog2xU_nn : 0 ≤ Real.log (2 * x * U) := Real.log_nonneg (by nlinarith)
        have hsqrt_x_le : Real.sqrt x ≤ Real.sqrt ((a : ℝ) * b) := by
          refine Real.sqrt_le_sqrt ((div_le_iff₀ hb_pos).mpr ?_)
          rw [mul_assoc]
          exact le_mul_of_one_le_right ha_pos.le (by exact_mod_cast (by nlinarith : 1 ≤ b * b))
        have hsqrt_eq : (Real.sqrt x)⁻¹ * x = Real.sqrt x := by
          rw [inv_eq_one_div, one_div_mul_eq_div,
            div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt (by positivity)]
        have ht1 : (Real.sqrt x)⁻¹ * (x * Real.log (2 * x * U) * Real.log (Real.log (3 * x))) ≤
            20 * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
          rw [show (Real.sqrt x)⁻¹ * (x * Real.log (2 * x * U) * Real.log (Real.log (3 * x))) =
            ((Real.sqrt x)⁻¹ * x) * Real.log (2 * x * U) *
              Real.log (Real.log (3 * x)) by ring, hsqrt_eq]
          exact (by gcongr : Real.sqrt x * Real.log (2 * x * U) * Real.log (Real.log (3 * x)) ≤
            Real.sqrt ((a : ℝ) * b) * (5 * Real.log T) * (4 * Real.log T)).trans_eq (by ring)
        have ht2 : (Real.sqrt x)⁻¹ * (Real.log x * min U (x / nearestPrimePowerDist x)) ≤
            (2 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
          have hmin_nn : 0 ≤ min U (x / nearestPrimePowerDist x) :=
            le_min (by linarith) (div_nonneg (by positivity) (nearestPrimePowerDist_pos x).le)
          calc (Real.sqrt x)⁻¹ * (Real.log x * min U (x / nearestPrimePowerDist x))
              = Real.log x * ((Real.sqrt x)⁻¹ * min U (x / nearestPrimePowerDist x)) := by ring
            _ ≤ (2 * Real.log T) * ((Real.sqrt x)⁻¹ * (a : ℝ)) := by gcongr
            _ = (2 * Real.log T) * Real.sqrt ((a : ℝ) * b) * 1 := by rw [hsqrt_inv_mul_a]; ring
            _ ≤ (2 * Real.log T) * Real.sqrt ((a : ℝ) * b) * (Real.log T / Real.log 2) := by gcongr
            _ = (2 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by ring
        have ht3 : (Real.sqrt x)⁻¹ * (Real.log (2 * U) * min U (1 / Real.log x)) ≤
            (3 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
          have hmin_nn : 0 ≤ min U (1 / Real.log x) :=
            le_min (by linarith) (div_nonneg zero_le_one (Real.log_pos hx1).le)
          calc (Real.sqrt x)⁻¹ * (Real.log (2 * U) * min U (1 / Real.log x))
              = Real.log (2 * U) * ((Real.sqrt x)⁻¹ * min U (1 / Real.log x)) := by ring
            _ ≤ (3 * Real.log T) * ((Real.sqrt x)⁻¹ * (a : ℝ)) := by gcongr
            _ = (3 * Real.log T) * Real.sqrt ((a : ℝ) * b) * 1 := by rw [hsqrt_inv_mul_a]; ring
            _ ≤ (3 * Real.log T) * Real.sqrt ((a : ℝ) * b) * (Real.log T / Real.log 2) := by gcongr
            _ = (3 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by ring
        calc (Real.sqrt x)⁻¹ * ‖_‖
            ≤ (Real.sqrt x)⁻¹ * (C₀ * _) := mul_le_mul_of_nonneg_left hGL_U (by positivity)
          _ = C₀ * ((Real.sqrt x)⁻¹ * (x * Real.log (2 * x * U) * Real.log (Real.log (3 * x))) +
                (Real.sqrt x)⁻¹ * (Real.log x * min U (x / nearestPrimePowerDist x)) +
                (Real.sqrt x)⁻¹ * (Real.log (2 * U) * min U (1 / Real.log x))) := by ring
          _ ≤ C₀ * (20 * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 +
                (2 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 +
                (3 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2) := by gcongr
          _ = C₀ * (20 + 5 / Real.log 2) * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by ring
    have hsum_U : ∀ U : ℝ,
        (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
          ((Real.sqrt x : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
                ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im) := fun U ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hζ, him_pos, _⟩ := RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ
      have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at him_pos
      have hntriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := fun ⟨n, hn⟩ ↦ by
        have him0 : ρ.im = 0 := by simp [hn]
        linarith
      rw [cpow_ofReal_eq_sqrt_mul (by positivity) ρ (hRH ρ hζ hntriv hne1)]
      dsimp only [x]; push_cast; ring
    have hsdiff :
        (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
          ((-(T / (2 * Real.pi)) * (vonMangoldtReal x / Real.sqrt x) : ℝ) : ℂ) =
          (((Real.sqrt x)⁻¹ : ℝ) : ℂ) *
            (((∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T),
                (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
              ((2 * T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)) -
             ((∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
                (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
              ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ))) := by
      have hdiff_sum := eq_sub_of_add_eq (Finset.sum_sdiff
        (RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by linarith : T ≤ 2 * T))
        (f := fun ρ : ℂ ↦ (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)))
      have hsqrt_ne : (Real.sqrt x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hdiff_sum, hsum_U (2 * T), hsum_U T]; push_cast; field_simp [hsqrt_ne]; ring
    rw [hsdiff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg x))]
    exact ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans_eq
      (mul_add _ _ _)).trans ((add_le_add (hE_bd (2 * T) (by linarith) le_rfl)
      (hE_bd T hT (by linarith))).trans_eq (by dsimp only [C₂]; ring))

/-- **Conditional dyadic rational zero exponential sum bound under RH** (Kirila 2020):
assuming `RiemannHypothesis`, uniformly for `2 ≤ T` and `1 ≤ a, b`,
`∑_{T < γ ≤ 2T} (a / b) ^ (i γ)` equals `N(2T) - N(T)` when `a = b`, and
`-(T / (2π)) Λ(max(a,b)/min(a,b)) / √(max(a,b)/min(a,b)) + O(√(ab) (log T)^2)` when `a ≠ b`. -/
theorem gonek_kirila_landau_zero_exp_sum (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T : ℝ} {a b : ℕ}, 2 ≤ T → 1 ≤ a → 1 ≤ b →
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
        (if a = b then
          ((RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T : ℝ) : ℂ)
        else if b < a then
          ((-(T / (2 * Real.pi)) *
            (vonMangoldtReal ((a : ℝ) / (b : ℝ)) / Real.sqrt ((a : ℝ) / (b : ℝ))) : ℝ) : ℂ)
        else
          ((-(T / (2 * Real.pi)) *
            (vonMangoldtReal ((b : ℝ) / (a : ℝ)) / Real.sqrt ((b : ℝ) / (a : ℝ))) : ℝ) : ℂ))‖ ≤
        if a = b then 0 else C * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
  obtain ⟨C, hC, hlt⟩ := gonek_kirila_landau_zero_exp_sum_lt hRH
  refine ⟨C, hC, fun {T a b} hT ha hb ↦ ?_⟩
  by_cases hab_eq : a = b
  · subst hab_eq; simp [gonek_kirila_landau_zero_exp_sum_diag T ha]
  · simp only [hab_eq, ↓reduceIte]
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte]; exact hlt hT hb hba
    · have hab : a < b := by omega
      simp only [hba, ↓reduceIte]
      have hconj :
          star ((∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
              ((b : ℂ) / (a : ℂ)) ^ (Complex.I * ρ.im)) -
            ((-(T / (2 * Real.pi)) *
              (vonMangoldtReal ((b : ℝ) / (a : ℝ)) /
                Real.sqrt ((b : ℝ) / (a : ℝ))) : ℝ) : ℂ)) =
          (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
              ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
            ((-(T / (2 * Real.pi)) *
              (vonMangoldtReal ((b : ℝ) / (a : ℝ)) /
                Real.sqrt ((b : ℝ) / (a : ℝ))) : ℝ) : ℂ) := by
        rw [star_sub, star_sum, Complex.star_def, Complex.conj_ofReal]; congr 1
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [map_mul, Complex.conj_natCast]; congr 1
        have hx : (0 : ℝ) < (b : ℝ) / (a : ℝ) := by positivity
        have hba_cpow : ((b : ℂ) / (a : ℂ)) ^ (Complex.I * ρ.im) =
            Complex.exp (((Real.log ((b : ℝ) / (a : ℝ)) * ρ.im : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_natCast b, ← Complex.ofReal_natCast a, ← Complex.ofReal_div,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
            ← Complex.ofReal_log hx.le]
          congr 1; push_cast; ring
        have hab_cpow : ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im) =
            Complex.exp (((-Real.log ((b : ℝ) / (a : ℝ)) * ρ.im : ℝ) : ℂ) * Complex.I) := by
          have hba_inv : ((a : ℂ) / (b : ℂ)) = ((((b : ℝ) / (a : ℝ))⁻¹ : ℝ) : ℂ) := by
            push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : a ≠ 0),
              Nat.cast_ne_zero.mpr (by omega : b ≠ 0)]
          rw [hba_inv,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx.ne')),
            ← Complex.ofReal_log (inv_nonneg.mpr hx.le), Real.log_inv]
          congr 1; push_cast; ring
        rw [hba_cpow, hab_cpow, ← Complex.exp_conj]; congr 1; simp
      rw [← hconj, norm_star, mul_comm (a : ℝ) (b : ℝ)]
      exact hlt hT ha hab

end RiemannZeta.DerivativeMoments
