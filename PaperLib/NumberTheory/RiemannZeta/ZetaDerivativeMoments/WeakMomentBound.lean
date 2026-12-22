/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.LargeValuesBound
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PointwiseDerivBound
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PrimeSquareTail
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weak Polynomial Moment Bound and Exceptional-Zero Contribution

Assuming the Riemann hypothesis, this module proves a Soundararajan-style weak polynomial moment
bound `∑_{T < Im ρ ≤ 2T} m_ρ ‖ζ'(ρ)‖^{4k} ≪_k T (log T)^{A(k)}` from `PointwiseDerivBound` and
`LargeValuesBound`, and combines it via Cauchy–Schwarz with the initial-block large-values
zero-count bound to show that the exceptional zero set `Z_exc` contributes at most `T` to the
dyadic `2k`-th discrete derivative moment, proved under standard Lean axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.weak_zetaDerivMomentSum_bound`:
  proving `∑_{T < Im ρ ≤ 2T} m_ρ ‖ζ'(ρ)‖^{4k} ≤ C * T * (log T)^A` for all `k > 0`.
* `PaperLib.ZetaDerivativeMoments.exceptional_zero_moment_bound`:
  proving that the initial-block exceptional zero set `Z_exc` contributes at most `T` to
  `∑_{T < Im ρ ≤ 2T} m_ρ ‖ζ'(ρ)‖^{2k}`.

## References

* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, DOI: `10.1112/mtk.12008`, Section 5.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset Real
open RiemannZeta.DerivativeMoments
open scoped ArithmeticFunction

namespace PaperLib.ZetaDerivativeMoments

private lemma sum_prime_inv_le_two_mul_u {T : ℝ}
    (hT : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T) :
    ∑ p ∈ (Finset.Icc 1 ⌊T ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log (Real.log T) := by
  set u₀ : ℝ := max 600 (4 * |EulerProduct.meisselMertensConstant| + 100)
  set u : ℝ := Real.log (Real.log T)
  have hu₀_600 : 600 ≤ u₀ := le_max_left _ _
  have hu₀_M : 4 * |EulerProduct.meisselMertensConstant| + 100 ≤ u₀ := le_max_right _ _
  have hlogT_ge : Real.exp u₀ ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  have hu_ge : u₀ ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hlogT_600 : 600 ≤ Real.log T := by linarith [Real.add_one_le_exp u₀]
  have hT_ge10 : 10 ≤ T := by
    have he3 : (10 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have hle : Real.exp 3 ≤ Real.exp (Real.exp u₀) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp u₀])
    linarith
  have hT2_ge2 : 2 ≤ T ^ 2 := by nlinarith
  have hmert := (abs_le.mp
    (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hT2_ge2)).2
  have hlog_T2 : Real.log (T ^ 2) = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hll_T2 : Real.log (Real.log (T ^ 2)) = Real.log 2 + u := by
    rw [hlog_T2, Real.log_mul two_ne_zero hlogT_pos.ne']
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have herr : 15 / Real.log (T ^ 2) ≤ 1 := by
    rw [hlog_T2, div_le_one (by linarith)]; linarith
  have hM_le : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
    le_abs_self _
  linarith

private lemma smoothed_sum_le_norm_prime_add {T x : ℝ}
    (hT : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    (hx_lo : Real.exp 2 ≤ x) (hx_hi : x ≤ T ^ 2) (t : ℝ) :
    let σ₀ : ℝ := 1 / 2 + 1 / Real.log x
    let P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
    let a : ℕ → ℝ := fun p ↦ (1 / (p : ℝ) ^ σ₀) * (Real.log (x / (p : ℝ)) / Real.log x)
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (t * Real.log n) ≤
      ‖∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ +
        Real.log (Real.log T) + 8 := by
  classical
  intro σ₀ P a
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx_lo
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_lo
  have hσ₀_ge_half : (1 / 2 : ℝ) ≤ σ₀ := by
    dsimp only [σ₀]; linarith [show 0 < 1 / Real.log x by positivity]
  set f : ℕ → ℝ := fun n ↦
    (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
      Real.cos (t * Real.log n)
  set Psq : ℕ → Prop := fun n ↦ ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ⌊x⌋₊) Nat.Prime]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)) Psq]
  -- 1. Prime contribution ≤ ‖∑ p ∈ P, a p * p^{-it}‖.
  have hprime_le : ∑ p ∈ P, f p ≤
      ‖∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
    have hre : ∑ p ∈ P, f p =
        (∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hlogp : (Real.log (p : ℝ)) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      have hcpow : (p : ℂ) ^ (-(t : ℂ) * Complex.I) =
          Complex.exp (((-(t * Real.log p) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
        congr 1; push_cast; ring
      rw [hcpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      dsimp only [f, a]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
      field_simp [hlogp]
    rw [hre]
    exact Complex.re_le_norm _
  -- 2. Prime-square contribution ≤ log (log T).
  have hpsq_le : ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq, f n ≤
      Real.log (Real.log T) := by
    have hterm : ∀ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq,
        f n ≤ (1 / 2 : ℝ) * (1 / (n.minFac : ℝ)) := fun n hn ↦ by
      obtain ⟨hn1, p, hpp, rfl⟩ := Finset.mem_filter.mp hn
      have hnIcc := (Finset.mem_filter.mp hn1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hnIcc).2).trans (Nat.floor_le hx_pos.le)
      have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hpp.pos 2
      have hp2_ge1 : (1 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith [hpp.two_le] : 1 ≤ p ^ 2)
      have hlog_div : 0 ≤ Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x ∧
          Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x ≤ 1 :=
        ⟨div_nonneg (Real.log_nonneg ((one_le_div hp2_pos).mpr hp2_le)) hlogx_pos.le,
          (div_le_one hlogx_pos).mpr (Real.log_le_log (div_pos hx_pos hp2_pos)
            (div_le_self hx_pos.le hp2_ge1))⟩
      have hpow : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) ^ σ₀ := by
        calc (p : ℝ) = ((p ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
              norm_num
          _ ≤ ((p ^ 2 : ℕ) : ℝ) ^ σ₀ :=
              Real.rpow_le_rpow_of_exponent_le hp2_ge1 hσ₀_ge_half
      have hcoef : Λ (p ^ 2) / (((p ^ 2 : ℕ) : ℝ) ^ σ₀ * Real.log ((p ^ 2 : ℕ) : ℝ)) ≤
          (1 / 2 : ℝ) * (1 / (p : ℝ)) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
          ArithmeticFunction.vonMangoldt_apply_prime hpp, Nat.cast_pow, Real.log_pow]
        have hrew : Real.log (p : ℝ) / (((p : ℝ) ^ 2) ^ σ₀ * (((2 : ℕ) : ℝ) * Real.log (p : ℝ))) =
            (1 / 2 : ℝ) * (1 / ((p : ℝ) ^ 2) ^ σ₀) := by
          push_cast
          field_simp [hlogp.ne', (Real.rpow_pos_of_pos (by positivity : 0 < (p : ℝ) ^ 2) σ₀).ne']
        rw [Nat.cast_pow] at hpow
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hp_pos hpow) (by norm_num)
      rw [hpp.pow_minFac (by norm_num)]
      dsimp only [f]
      have hfac_nn : 0 ≤ (Λ (p ^ 2) / (((p ^ 2 : ℕ) : ℝ) ^ σ₀ * Real.log ((p ^ 2 : ℕ) : ℝ))) *
          (Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x) :=
        mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (Real.rpow_nonneg hp2_pos.le _) (Real.log_nonneg hp2_ge1))) hlog_div.1
      have h1 : (Λ (p ^ 2) / (((p ^ 2 : ℕ) : ℝ) ^ σ₀ * Real.log ((p ^ 2 : ℕ) : ℝ))) *
            (Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x) *
            Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ)) ≤
          ((1 / 2 : ℝ) * (1 / (p : ℝ))) * 1 * 1 := by
        refine (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hfac_nn).trans ?_
        rw [mul_one, mul_one]
        exact mul_le_mul hcoef hlog_div.2 hlog_div.1 (by positivity)
      linarith
    have hsub : (((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq).image Nat.minFac ⊆
        (Finset.Icc 1 ⌊T ^ 2⌋₊).filter Nat.Prime := by
      intro q hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hn1, p, hpp, rfl⟩ := Finset.mem_filter.mp hn
      have hnIcc := (Finset.mem_filter.mp hn1).1
      rw [hpp.pow_minFac (by norm_num)]
      have hp_le : p ≤ ⌊T ^ 2⌋₊ :=
        ((Nat.le_self_pow (by norm_num) p).trans (Finset.mem_Icc.mp hnIcc).2).trans
          (Nat.floor_mono hx_hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hp_le⟩, hpp⟩
    have hinj : Set.InjOn Nat.minFac
        ((((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq) : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨_, pa, hpa, rfl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨_, pb, hpb, rfl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      rw [hpa.pow_minFac (by norm_num), hpb.pow_minFac (by norm_num)] at hab
      rw [hab]
    calc ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq, f n
        ≤ ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq,
            (1 / 2 : ℝ) * (1 / (n.minFac : ℝ)) := Finset.sum_le_sum hterm
      _ = ∑ q ∈ (((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter Psq).image Nat.minFac,
            (1 / 2 : ℝ) * (1 / (q : ℝ)) :=
          (Finset.sum_image (f := fun q : ℕ ↦ (1 / 2 : ℝ) * (1 / (q : ℝ))) hinj).symm
      _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊T ^ 2⌋₊).filter Nat.Prime, (1 / 2 : ℝ) * (1 / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 ⌊T ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * (2 * Real.log (Real.log T)) :=
            mul_le_mul_of_nonneg_left (sum_prime_inv_le_two_mul_u hT) (by norm_num)
      _ = Real.log (Real.log T) := by ring
  -- 3. Higher prime-power contribution ≤ 8.
  have hhpp_le : ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter (fun n ↦ ¬ Psq n),
      f n ≤ 8 := by
    have hset : ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime)).filter (fun n ↦ ¬ Psq n) =
        (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n ↦ ¬ n.Prime ∧ ¬ ((Nat.sqrt n).Prime ∧ (Nat.sqrt n) ^ 2 = n)) := by
      ext n
      simp only [Psq, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hIcc, hnp⟩, hnsq⟩
        exact ⟨hIcc, hnp, fun ⟨hp, heq⟩ ↦ hnsq ⟨Nat.sqrt n, hp, heq.symm⟩⟩
      · rintro ⟨hIcc, hnp, hnsq⟩
        refine ⟨⟨hIcc, hnp⟩, ?_⟩
        rintro ⟨p, hp, rfl⟩
        have hsq : Nat.sqrt (p ^ 2) = p := by rw [pow_two, Nat.sqrt_eq]
        exact hnsq ⟨by rwa [hsq], by rw [hsq]⟩
    rw [hset]
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      ((sum_higher_prime_powers_le ⌊x⌋₊).trans (by norm_num))
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hnIcc).2).trans (Nat.floor_le hx_pos.le)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hlog_div : 0 ≤ Real.log (x / (n : ℝ)) / Real.log x ∧
        Real.log (x / (n : ℝ)) / Real.log x ≤ 1 :=
      ⟨div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)) hlogx_pos.le,
        (div_le_one hlogx_pos).mpr (Real.log_le_log (div_pos hx_pos hn_pos)
          (div_le_self hx_pos.le hn_r))⟩
    have hpow : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ σ₀ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn_r hσ₀_ge_half
    have hdiv_le : Λ n / ((n : ℝ) ^ σ₀ * Real.log n) ≤ Λ n / (Real.sqrt (n : ℝ) * Real.log n) := by
      gcongr
    have hfac_nn : 0 ≤ (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) *
        (Real.log (x / (n : ℝ)) / Real.log x) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hlogn.le)) hlog_div.1
    dsimp only [f]
    refine (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hfac_nn).trans ?_
    rw [mul_one]
    exact (mul_le_mul hdiv_le hlog_div.2 hlog_div.1
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans_eq (mul_one _)
  linarith

private lemma weak_tail_zero_count_bound {k C₁ C₂ C_MV A₀ T V : ℝ}
    (hk : 0 < k) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC_MV : 0 < C_MV)
    (hpt : ∀ {T x : ℝ}, 10 ≤ T → Real.exp 2 ≤ x → x ≤ T ^ 2 →
      ∀ {ρ : ℂ}, ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T →
        ‖deriv riemannZeta ρ‖ ≤ C₂ * Real.log T *
          Real.exp (C₁ * Real.log T / Real.log x +
            ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              (Λ n / ((n : ℝ) ^ (1 / 2 + 1 / Real.log x) * Real.log n)) *
                (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (ρ.im * Real.log n)))
    (hMV : ∀ {T : ℝ}, 10 ≤ T → ∀ {U : ℕ}, 1 ≤ U → (U : ℝ) ^ 2 * Real.log T ≤ T →
      ∀ {c : ℕ → ℝ}, (∀ n ∈ Finset.Icc 1 U, 0 ≤ c n) →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖∑ n ∈ Finset.Icc 1 U, ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 ≤
          C_MV * T * Real.log T * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2)
    (hA₀_40 : 40 ≤ A₀) (hA₀_C1 : 16 * C₁ + 10 ≤ A₀)
    (hA₀_exp : (4 / (C₁ * Real.exp 1)) * Real.exp (16 * C₁ * (4 * k + 2)) ≤ A₀)
    (hT_u0 : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    (hT_ge10 : 10 ≤ T) (hlogT_pos : 0 < Real.log T) (hu_ge600 : 600 ≤ Real.log (Real.log T))
    (hT_log_le : Real.log T ≤ T ^ (1 / 2 : ℝ))
    (hV_lo : A₀ * Real.log (Real.log T) ≤ V) (hV_hi : V ≤ C₁ * Real.log T) :
    let Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
      RiemannZeta.PairCorrelation.zetaZerosIoc T
    ∑ ρ ∈ Z.filter (fun ρ ↦ (C₂ * Real.log T) * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
      C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁)) * Real.exp (-(4 * k + 1) * V) := by
  classical
  intro Z
  set u : ℝ := Real.log (Real.log T)
  set B_T : ℝ := C₂ * Real.log T
  have hT_pos : 0 < T := by linarith
  have hu_pos : 0 < u := by linarith
  have hA₀_pos : 0 < A₀ := by linarith
  have hBT_pos : 0 < B_T := by positivity
  have hV_pos : 0 < V := by nlinarith
  set x : ℝ := T ^ (2 * C₁ / V)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hT_pos _
  have hlogx : Real.log x = 2 * C₁ * Real.log T / V := by
    dsimp only [x]; rw [Real.log_rpow hT_pos]; ring
  have hx_lo : Real.exp 2 ≤ x := by
    have h2 : 2 ≤ Real.log x := by rw [hlogx, le_div_iff₀ hV_pos]; linarith
    calc Real.exp 2 ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hx_pos
  have hx_hi : x ≤ T ^ 2 := by
    rw [← Real.rpow_natCast T 2]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [Nat.cast_ofNat, div_le_iff₀ hV_pos]
    nlinarith
  set σ₀ : ℝ := 1 / 2 + 1 / Real.log x
  set P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  set a : ℕ → ℝ := fun p ↦ (1 / (p : ℝ) ^ σ₀) * (Real.log (x / (p : ℝ)) / Real.log x)
  set D : ℝ → ℂ := fun t ↦ ∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hlogx_pos : 0 < Real.log x := by
    have : 2 ≤ Real.log x := by rw [hlogx, le_div_iff₀ hV_pos]; linarith
    linarith
  have ha_nn : ∀ p ∈ P, 0 ≤ a p := fun p hp ↦ by
    have hIcc := (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by have := (Finset.mem_Icc.mp hIcc).1; positivity
    have hp_le : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hx_pos.le)
    exact mul_nonneg (by positivity)
      (div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hp_le)) hlogx_pos.le)
  have ha_sq_sum : ∑ p ∈ P, (a p) ^ 2 ≤ 2 * u := by
    have hterm : ∀ p ∈ P, (a p) ^ 2 ≤ 1 / (p : ℝ) := fun p hp ↦ by
      obtain ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
      have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp_le : (p : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hx_pos.le)
      have hpow : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ σ₀ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp_r
          (by dsimp only [σ₀]; linarith [show 0 < 1 / Real.log x by positivity])
      have hlog_div : Real.log (x / (p : ℝ)) / Real.log x ≤ 1 :=
        (div_le_one hlogx_pos).mpr (Real.log_le_log (div_pos hx_pos hp_pos)
          (div_le_self hx_pos.le hp_r))
      have hale : a p ≤ 1 / Real.sqrt (p : ℝ) := by
        dsimp only [a]
        have h1 : 1 / (p : ℝ) ^ σ₀ ≤ 1 / Real.sqrt (p : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_pos) hpow
        exact (mul_le_of_le_one_right (by positivity) hlog_div).trans h1
      have hsq := pow_le_pow_left₀ (ha_nn p hp) hale 2
      rwa [div_pow, one_pow, Real.sq_sqrt hp_pos.le] at hsq
    have hsub : P ⊆ (Finset.Icc 1 ⌊T ^ 2⌋₊).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, (Finset.mem_Icc.mp hIcc).2.trans (Nat.floor_mono hx_hi)⟩,
          hpp⟩
    exact (Finset.sum_le_sum hterm).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_prime_inv_le_two_mul_u hT_u0))
  have hD_ge : ∀ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
      V / 4 ≤ ‖D ρ.im‖ := fun ρ hρ ↦ by
    obtain ⟨hρZ, hlarge⟩ := Finset.mem_filter.mp hρ
    have hbd := hpt hT_ge10 hx_lo hx_hi hρZ
    have hexp_le : Real.exp V ≤ Real.exp (C₁ * Real.log T / Real.log x +
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
            Real.cos (ρ.im * Real.log n)) :=
      le_of_mul_le_mul_left (hlarge.trans hbd) hBT_pos
    have hV_le := Real.exp_le_exp.mp hexp_le
    have hhalf : C₁ * Real.log T / Real.log x = V / 2 := by
      rw [hlogx]; field_simp [hC₁.ne', hlogT_pos.ne', hV_pos.ne']
    have hsm := smoothed_sum_le_norm_prime_add hT_u0 hx_lo hx_hi ρ.im
    have hu8 : u + 8 ≤ V / 4 := by nlinarith
    linarith
  set r : ℕ := ⌊V / (8 * C₁)⌋₊
  have hr_le : (r : ℝ) ≤ V / (8 * C₁) := Nat.floor_le (by positivity)
  have hr_ge : V / (16 * C₁) ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (V / (8 * C₁))
    have h2 : 2 ≤ V / (8 * C₁) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hdiv2 : V / (8 * C₁) = 2 * (V / (16 * C₁)) := by ring
    linarith
  have hr_pos : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by
      have : 1 ≤ V / (16 * C₁) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast this
  set B : ℕ := ⌊x⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by norm_num; linarith [Real.add_one_le_exp (2 : ℝ)])
  set U : ℕ := B ^ r
  have hU1 : 1 ≤ U := one_le_pow₀ hB1
  have hUT : (U : ℝ) ^ 2 * Real.log T ≤ T := by
    have hU_le : (U : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
      calc (U : ℝ) = (B : ℝ) ^ r := by dsimp only [U]; push_cast; rfl
        _ ≤ x ^ r := pow_le_pow_left₀ (Nat.cast_nonneg B) (Nat.floor_le hx_pos.le) r
        _ = T ^ ((2 * C₁ / V) * (r : ℝ)) := by
              dsimp only [x]; rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hT_pos.le]
        _ ≤ T ^ (1 / 4 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have h1 : (2 * C₁ / V) * (r : ℝ) ≤ (2 * C₁ / V) * (V / (8 * C₁)) :=
                mul_le_mul_of_nonneg_left hr_le (by positivity)
              have h2 : (2 * C₁ / V) * (V / (8 * C₁)) = 1 / 4 := by
                field_simp [hC₁.ne', hV_pos.ne']; ring
              linarith
    have hU2_le : (U : ℝ) ^ 2 ≤ T ^ (1 / 2 : ℝ) := by
      calc (U : ℝ) ^ 2 ≤ (T ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le 2
        _ = T ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num
    calc (U : ℝ) ^ 2 * Real.log T ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul hU2_le hT_log_le hlogT_pos.le (by positivity)
      _ = T := by rw [← Real.rpow_add hT_pos]; norm_num
  obtain ⟨c, hc_nn, hc_exp, hc_sq⟩ := exists_prime_dirichlet_pow_expansion (r := r)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun p hp ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) ha_nn
  have hZ_pow :
      ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2 ≤
        C_MV * T * Real.log T * ((r.factorial : ℝ) * (2 * u) ^ r) := by
    have hcongr :
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2 =
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖∑ n ∈ Finset.Icc 1 U, ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 :=
      Finset.sum_congr rfl fun ρ _ ↦ by dsimp only [D, U]; rw [hc_exp ρ.im]
    rw [hcongr]
    exact (hMV hT_ge10 hU1 hUT hc_nn).trans (mul_le_mul_of_nonneg_left
      (hc_sq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ha_sq_sum r)
        (Nat.cast_nonneg _))) (by positivity))
  have hmarkov : ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
      (16 / V ^ 2) ^ r *
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2 := by
    have hpt_m : ∀ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
          (16 / V ^ 2) ^ r *
            ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2) := by
      intro ρ hρ
      have h1 : (V / 4) ^ r ≤ ‖D ρ.im‖ ^ r := pow_le_pow_left₀ (by positivity) (hD_ge ρ hρ) r
      have h2 : ((V / 4) ^ r) ^ 2 ≤ (‖D ρ.im‖ ^ r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [pow_right_comm, ← norm_pow] at h2
      have hsq : (V / 4) ^ 2 = V ^ 2 / 16 := by ring
      rw [hsq] at h2
      have h1_le : 1 ≤ (16 / V ^ 2) ^ r * ‖(D ρ.im) ^ r‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (16 / V ^ 2) ^ r by positivity)
        have hcancel : (16 / V ^ 2) ^ r * (V ^ 2 / 16) ^ r = 1 := by
          rw [← mul_pow]; field_simp [hV_pos.ne']; exact one_pow r
        linarith
      calc (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)
          = 1 * (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) := (one_mul _).symm
        _ ≤ ((16 / V ^ 2) ^ r * ‖(D ρ.im) ^ r‖ ^ 2) *
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) :=
            mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _)
        _ = (16 / V ^ 2) ^ r *
              ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2) := by
            ring
    calc ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)
        ≤ ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
            (16 / V ^ 2) ^ r *
              ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2) :=
            Finset.sum_le_sum hpt_m
      _ = (16 / V ^ 2) ^ r *
            ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ (16 / V ^ 2) ^ r *
            ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D ρ.im) ^ r‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
                fun _ _ _ ↦ by positivity) (by positivity)
  have hfac := factorial_le_exp_mul_pow hr_pos
  have hbase : (16 / V ^ 2) * ((r : ℝ) / Real.exp 1) * (2 * u) ≤
      Real.exp (-(16 * C₁ * (4 * k + 2))) := by
    have h1 : (16 / V ^ 2) * ((r : ℝ) / Real.exp 1) * (2 * u) ≤
        (16 / V ^ 2) * ((V / (8 * C₁)) / Real.exp 1) * (2 * u) := by gcongr
    have h2 : (16 / V ^ 2) * ((V / (8 * C₁)) / Real.exp 1) * (2 * u) =
        (4 / (C₁ * Real.exp 1)) * (u / V) := by
      field_simp [hV_pos.ne', hC₁.ne', (Real.exp_pos 1).ne']; ring
    have h3 : u / V ≤ 1 / A₀ := by
      rw [div_le_div_iff₀ hV_pos hA₀_pos]; linarith
    have h4 : (4 / (C₁ * Real.exp 1)) * (1 / A₀) ≤ Real.exp (-(16 * C₁ * (4 * k + 2))) := by
      rw [Real.exp_neg, mul_one_div, div_le_iff₀ hA₀_pos]
      have hinv : Real.exp (16 * C₁ * (4 * k + 2)) * (Real.exp (16 * C₁ * (4 * k + 2)))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.exp_pos _).ne'
      have := mul_le_mul_of_nonneg_right hA₀_exp
        (inv_nonneg.mpr (Real.exp_pos (16 * C₁ * (4 * k + 2))).le)
      rw [mul_assoc, hinv, mul_one] at this
      linarith only [this]
    calc (16 / V ^ 2) * ((r : ℝ) / Real.exp 1) * (2 * u)
        ≤ (4 / (C₁ * Real.exp 1)) * (u / V) := h1.trans_eq h2
      _ ≤ (4 / (C₁ * Real.exp 1)) * (1 / A₀) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ Real.exp (-(16 * C₁ * (4 * k + 2))) := h4
  have hpow_exp : ((16 / V ^ 2) * ((r : ℝ) / Real.exp 1) * (2 * u)) ^ r ≤
      Real.exp (-(4 * k + 2) * V) := by
    calc ((16 / V ^ 2) * ((r : ℝ) / Real.exp 1) * (2 * u)) ^ r
        ≤ (Real.exp (-(16 * C₁ * (4 * k + 2)))) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = Real.exp ((r : ℝ) * (-(16 * C₁ * (4 * k + 2)))) := (Real.exp_natCast_mul r _).symm
      _ ≤ Real.exp (-(4 * k + 2) * V) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left hr_ge
              (show 0 ≤ 16 * C₁ * (4 * k + 2) by positivity)
            have hsimp : 16 * C₁ * (4 * k + 2) * (V / (16 * C₁)) = (4 * k + 2) * V := by
              field_simp [hC₁.ne']
            linarith only [hmul, hsimp]
  have her_exp : Real.exp 1 * (r : ℝ) ≤ (Real.exp 1 / (8 * C₁)) * Real.exp V := by
    have hV_exp : V ≤ Real.exp V := by linarith [Real.add_one_le_exp V]
    calc Real.exp 1 * (r : ℝ) ≤ Real.exp 1 * (V / (8 * C₁)) :=
          mul_le_mul_of_nonneg_left hr_le (Real.exp_pos 1).le
      _ = (Real.exp 1 / (8 * C₁)) * V := by ring
      _ ≤ (Real.exp 1 / (8 * C₁)) * Real.exp V :=
          mul_le_mul_of_nonneg_left hV_exp (by positivity)
  have hratio : (16 / V ^ 2) ^ r * ((r.factorial : ℝ) * (2 * u) ^ r) ≤
      (Real.exp 1 / (8 * C₁)) * Real.exp (-(4 * k + 1) * V) := by
    calc (16 / V ^ 2) ^ r * ((r.factorial : ℝ) * (2 * u) ^ r)
        ≤ (16 / V ^ 2) ^ r *
            ((Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) * (2 * u) ^ r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity))
              (by positivity)
      _ = (Real.exp 1 * (r : ℝ)) *
            ((16 / V ^ 2) * ((r : ℝ) / Real.exp 1) * (2 * u)) ^ r := by
            rw [mul_pow, mul_pow]; ring
      _ ≤ ((Real.exp 1 / (8 * C₁)) * Real.exp V) * Real.exp (-(4 * k + 2) * V) :=
            mul_le_mul her_exp hpow_exp (by positivity) (by positivity)
      _ = (Real.exp 1 / (8 * C₁)) * Real.exp (-(4 * k + 1) * V) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)
      ≤ (16 / V ^ 2) ^ r *
          (C_MV * T * Real.log T * ((r.factorial : ℝ) * (2 * u) ^ r)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left hZ_pow (by positivity))
    _ = C_MV * T * Real.log T * ((16 / V ^ 2) ^ r * ((r.factorial : ℝ) * (2 * u) ^ r)) := by ring
    _ ≤ C_MV * T * Real.log T * ((Real.exp 1 / (8 * C₁)) * Real.exp (-(4 * k + 1) * V)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁)) * Real.exp (-(4 * k + 1) * V) := by ring

/-- **Soundararajan-style weak polynomial moment bound**: assuming the Riemann hypothesis, for
every `k > 0`, there exist `C > 0`, `A > 0`, and `T₀ ≥ 10` such that for all `T ≥ T₀`,
`∑_{T < Im ρ ≤ 2T} m_ρ ‖ζ'(ρ)‖^{4k} ≤ C * T * (log T)^A`. -/
theorem weak_zetaDerivMomentSum_bound (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∃ A : ℝ, 0 < A ∧ ∃ T₀ ≥ (10 : ℝ), ∀ {T : ℝ}, T₀ ≤ T →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (4 * k) ≤
        C * T * (Real.log T) ^ A := by
  classical
  obtain ⟨C₁, hC₁, C₂, hC₂, hpt⟩ := exists_norm_deriv_riemannZeta_le_exp_sum hRH
  obtain ⟨C_MV, hC_MV, hMV⟩ := exists_sum_zetaZeros_norm_dirichletPoly_sq_le hRH
  set A₀ : ℝ := max (max 40 (16 * C₁ + 10))
    ((4 / (C₁ * Real.exp 1)) * Real.exp (16 * C₁ * (4 * k + 2)))
  have hA₀_40 : 40 ≤ A₀ := (le_max_left 40 _).trans (le_max_left _ _)
  have hA₀_C1 : 16 * C₁ + 10 ≤ A₀ := (le_max_right 40 _).trans (le_max_left _ _)
  have hA₀_exp : (4 / (C₁ * Real.exp 1)) * Real.exp (16 * C₁ * (4 * k + 2)) ≤ A₀ :=
    le_max_right _ _
  have hA₀_pos : 0 < A₀ := by linarith
  set u₀ : ℝ := max (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))
    (max (14 / C₁ + 20) (A₀ + 20))
  set T₀ : ℝ := Real.exp (Real.exp u₀)
  have hu₀_600 : 600 ≤ u₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₀_ge10 : 10 ≤ T₀ := by
    have he3 : (10 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have hle : Real.exp 3 ≤ T₀ := Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp u₀])
    linarith
  set A : ℝ := 4 * k * (1 + A₀) + 1
  have hA_pos : 0 < A := by positivity
  set C_small : ℝ := 12 * (C₂ * Real.exp 1) ^ (4 * k)
  set C_large : ℝ := 2 * C₂ ^ (4 * k) * Real.exp (4 * k) * C_MV * (Real.exp 1 / (8 * C₁))
  refine ⟨C_small + C_large, by positivity, A, hA_pos, T₀, hT₀_ge10, fun {T} hT ↦ ?_⟩
  have hT_u0 :
      Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hT
  have hT_ge10 : 10 ≤ T := hT₀_ge10.trans hT
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : Real.exp u₀ ≤ Real.log T := by
    simpa [T₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  set u : ℝ := Real.log (Real.log T)
  have hu_ge : u₀ ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hu_ge600 : 600 ≤ u := hu₀_600.trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hlogT_ge_14C1 : 14 / C₁ ≤ Real.log T := by
    have h1 : 14 / C₁ + 20 ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
    linarith [Real.add_one_le_exp u₀]
  have hT_log_le : Real.log T ≤ T ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hT_pos]
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log T * (1 / 2) by positivity)
    have hlogT_600 : 600 ≤ Real.log T := by linarith [Real.add_one_le_exp u₀]
    nlinarith
  set Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  set B_T : ℝ := C₂ * Real.log T
  have hBT_pos : 0 < B_T := by positivity
  -- Global crude upper bound `‖ζ'(ρ)‖ ≤ B_T * exp (C₁ * log T)` for all `ρ ∈ Z`.
  have hcrude : ∀ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ≤ B_T * Real.exp (C₁ * Real.log T) := fun ρ hρ ↦ by
    have hexp2_le : Real.exp 2 ≤ T ^ 2 := by
      have : Real.exp 2 < 10 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      nlinarith
    have hbd := hpt hT_ge10 le_rfl hexp2_le hρ
    rw [Real.log_exp] at hbd
    have hfl_le : ⌊Real.exp 2⌋₊ ≤ 8 := by
      have h1 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      exact Nat.le_of_lt_succ ((Nat.floor_lt (Real.exp_pos 2).le).mpr (by norm_num; linarith))
    have hsum_le7 : ∑ n ∈ Finset.Icc 2 ⌊Real.exp 2⌋₊,
        (Λ n / ((n : ℝ) ^ (1 / 2 + 1 / (2 : ℝ)) * Real.log n)) *
          (Real.log (Real.exp 2 / (n : ℝ)) / 2) * Real.cos (ρ.im * Real.log n) ≤ 7 := by
      calc ∑ n ∈ Finset.Icc 2 ⌊Real.exp 2⌋₊,
            (Λ n / ((n : ℝ) ^ (1 / 2 + 1 / (2 : ℝ)) * Real.log n)) *
              (Real.log (Real.exp 2 / (n : ℝ)) / 2) * Real.cos (ρ.im * Real.log n)
          ≤ ∑ _n ∈ Finset.Icc 2 ⌊Real.exp 2⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
            have hn_le : (n : ℝ) ≤ Real.exp 2 :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos 2).le)
            have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
            have hpow1 : (n : ℝ) ^ (1 / 2 + 1 / (2 : ℝ)) = (n : ℝ) := by norm_num
            have hlog_div : 0 ≤ Real.log (Real.exp 2 / (n : ℝ)) / 2 ∧
                Real.log (Real.exp 2 / (n : ℝ)) / 2 ≤ 1 := by
              refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le))
                (by norm_num), ?_⟩
              rw [div_le_one two_pos]
              calc Real.log (Real.exp 2 / (n : ℝ)) ≤ Real.log (Real.exp 2) :=
                    Real.log_le_log (div_pos (Real.exp_pos 2) hn_pos)
                      (div_le_self (Real.exp_pos 2).le hn_r)
                _ = 2 := Real.log_exp 2
            have hΛ1 : Λ n / ((n : ℝ) * Real.log n) ≤ 1 := by
              rw [show Λ n / ((n : ℝ) * Real.log n) = (Λ n / Real.log n) * (1 / (n : ℝ)) by ring]
              exact (mul_le_mul ((div_le_one hlogn).mpr ArithmeticFunction.vonMangoldt_le_log)
                ((div_le_one hn_pos).mpr hn_r) (by positivity) zero_le_one).trans_eq (one_mul 1)
            rw [hpow1]
            have hfac_nn : 0 ≤ (Λ n / ((n : ℝ) * Real.log n)) *
                (Real.log (Real.exp 2 / (n : ℝ)) / 2) :=
              mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
                hlog_div.1
            refine (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hfac_nn).trans ?_
            rw [mul_one]
            exact (mul_le_mul hΛ1 hlog_div.2 hlog_div.1 zero_le_one).trans_eq (one_mul 1)
        _ ≤ 7 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : ⌊Real.exp 2⌋₊ + 1 - 2 ≤ 7)
    have h7_le : 7 ≤ C₁ * Real.log T / 2 := by
      have := mul_le_mul_of_nonneg_left hlogT_ge_14C1 hC₁.le
      rw [mul_div_cancel₀ _ hC₁.ne'] at this; linarith
    refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hBT_pos.le)
  have htail_count : ∀ V : ℝ, A₀ * u ≤ V → V ≤ C₁ * Real.log T →
      ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp V ≤ ‖deriv riemannZeta ρ‖),
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
        C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁)) * Real.exp (-(4 * k + 1) * V) :=
    fun V hV_lo hV_hi ↦
      weak_tail_zero_count_bound hk hC₁ hC₂ hC_MV hpt hMV hA₀_40 hA₀_C1 hA₀_exp hT_u0 hT_ge10
        hlogT_pos hu_ge600 hT_log_le hV_lo hV_hi
  -- Split `Z` into `‖ζ'(ρ)‖ < B_T * exp m₀` and `B_T * exp m₀ ≤ ‖ζ'(ρ)‖`.
  set m₀ : ℕ := Nat.ceil (A₀ * u)
  set m₁ : ℕ := ⌊C₁ * Real.log T⌋₊
  rw [← Finset.sum_filter_add_sum_filter_not Z
    (fun ρ ↦ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖)]
  -- Small zeros: `‖ζ'(ρ)‖ < B_T * exp m₀ ≤ (C₂ * e) * (log T)^(1 + A₀)`.
  have hsmall : ∑ ρ ∈ Z.filter (fun ρ ↦ ¬ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖),
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k) ≤
      C_small * T * (Real.log T) ^ A := by
    have hm₀_le : (m₀ : ℝ) ≤ A₀ * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hbound_pt : B_T * Real.exp (m₀ : ℝ) ≤ (C₂ * Real.exp 1) * (Real.log T) ^ (1 + A₀) := by
      have hexp_m0 : Real.exp (m₀ : ℝ) ≤ Real.exp 1 * (Real.log T) ^ A₀ := by
        calc Real.exp (m₀ : ℝ) ≤ Real.exp (A₀ * u + 1) := Real.exp_le_exp.mpr hm₀_le
          _ = Real.exp 1 * Real.exp (A₀ * u) := by rw [Real.exp_add]; ring
          _ = Real.exp 1 * (Real.log T) ^ A₀ := by
                congr 1; rw [Real.rpow_def_of_pos hlogT_pos]; dsimp only [u]; ring_nf
      calc B_T * Real.exp (m₀ : ℝ)
          ≤ (C₂ * Real.log T) * (Real.exp 1 * (Real.log T) ^ A₀) :=
              mul_le_mul_of_nonneg_left hexp_m0 hBT_pos.le
        _ = (C₂ * Real.exp 1) * ((Real.log T) ^ (1 : ℝ) * (Real.log T) ^ A₀) := by
              rw [Real.rpow_one]; ring
        _ = (C₂ * Real.exp 1) * (Real.log T) ^ (1 + A₀) := by rw [← Real.rpow_add hlogT_pos]
    have hzc_le : ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
        12 * T * Real.log T := by
      have hle_zc : ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
          RiemannZeta.PairCorrelation.zeroCount (2 * T) := by
        rw [RiemannZeta.PairCorrelation.zeroCount_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hzc2T := zeroCount_le_three_mul_log (by linarith : 10 ≤ 2 * T)
      have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T :=
        (Real.log_le_log (by positivity) (by nlinarith : 2 * T ≤ T ^ 2)).trans_eq
          (by rw [Real.log_pow]; push_cast; ring)
      have hmul : 3 * (2 * T) * Real.log (2 * T) ≤ 12 * T * Real.log T :=
        (mul_le_mul_of_nonneg_left hlog2T (by positivity)).trans_eq (by ring)
      linarith
    calc ∑ ρ ∈ Z.filter (fun ρ ↦ ¬ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖),
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k)
        ≤ ∑ ρ ∈ Z.filter (fun ρ ↦ ¬ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖),
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
              ((C₂ * Real.exp 1) * (Real.log T) ^ (1 + A₀)) ^ (4 * k) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hlt : ‖deriv riemannZeta ρ‖ < B_T * Real.exp (m₀ : ℝ) :=
              not_le.mp (Finset.mem_filter.mp hρ).2
            exact Real.rpow_le_rpow (norm_nonneg _) (hlt.le.trans hbound_pt) (by positivity)
      _ = (∑ ρ ∈ Z.filter (fun ρ ↦ ¬ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖),
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)) *
            ((C₂ * Real.exp 1) * (Real.log T) ^ (1 + A₀)) ^ (4 * k) := by
            rw [← Finset.sum_mul]
      _ ≤ (12 * T * Real.log T) * ((C₂ * Real.exp 1) * (Real.log T) ^ (1 + A₀)) ^ (4 * k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
              fun _ _ _ ↦ Nat.cast_nonneg _).trans hzc_le
      _ = C_small * T * (Real.log T) ^ A := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlogT_pos.le]
            dsimp only [C_small, A]
            rw [Real.rpow_add hlogT_pos, Real.rpow_one]; ring_nf
  -- Large zeros: bin by `m = ⌊log (‖ζ'(ρ)‖ / B_T)⌋₊ ∈ Icc m₀ m₁`.
  have hlarge : ∑ ρ ∈ Z.filter (fun ρ ↦ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖),
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k) ≤
      C_large * T * (Real.log T) ^ A := by
    set Z_big := Z.filter (fun ρ ↦ B_T * Real.exp (m₀ : ℝ) ≤ ‖deriv riemannZeta ρ‖)
    set bin : ℂ → ℕ := fun ρ ↦ ⌊Real.log (‖deriv riemannZeta ρ‖ / B_T)⌋₊
    have hmaps : ∀ ρ ∈ Z_big, bin ρ ∈ Finset.Icc m₀ m₁ := fun ρ hρ ↦ by
      obtain ⟨hρZ, hge⟩ := Finset.mem_filter.mp hρ
      have hpos : 0 < ‖deriv riemannZeta ρ‖ / B_T :=
        div_pos (lt_of_lt_of_le (by positivity) hge) hBT_pos
      have hlog_ge : (m₀ : ℝ) ≤ Real.log (‖deriv riemannZeta ρ‖ / B_T) := by
        rw [← Real.log_exp (m₀ : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hBT_pos).mpr (by linarith))
      have hlog_le : Real.log (‖deriv riemannZeta ρ‖ / B_T) ≤ C₁ * Real.log T := by
        rw [← Real.log_exp (C₁ * Real.log T)]
        exact Real.log_le_log hpos ((div_le_iff₀ hBT_pos).mpr (by linarith [hcrude ρ hρZ]))
      exact Finset.mem_Icc.mpr ⟨Nat.le_floor hlog_ge, Nat.floor_mono hlog_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hbin_bd : ∀ m ∈ Finset.Icc m₀ m₁,
        ∑ ρ ∈ Z_big.filter (fun ρ ↦ bin ρ = m),
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k) ≤
        (B_T ^ (4 * k) * Real.exp (4 * k) * C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁))) *
          Real.exp (-(m : ℝ)) := fun m hm ↦ by
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      have hm_Vlo : A₀ * u ≤ (m : ℝ) := (Nat.le_ceil (A₀ * u)).trans (Nat.cast_le.mpr hm_lo)
      have hm_Vhi : (m : ℝ) ≤ C₁ * Real.log T :=
        (Nat.cast_le.mpr hm_hi).trans (Nat.floor_le (by positivity))
      have hsub : Z_big.filter (fun ρ ↦ bin ρ = m) ⊆
          Z.filter (fun ρ ↦ B_T * Real.exp (m : ℝ) ≤ ‖deriv riemannZeta ρ‖) := by
        intro ρ hρ
        obtain ⟨hρbig, hbin⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρZ, hge0⟩ := Finset.mem_filter.mp hρbig
        have hpos : 0 < ‖deriv riemannZeta ρ‖ / B_T :=
          div_pos (lt_of_lt_of_le (by positivity) hge0) hBT_pos
        have hlog_nn : 0 ≤ Real.log (‖deriv riemannZeta ρ‖ / B_T) := by
          have : 1 ≤ ‖deriv riemannZeta ρ‖ / B_T :=
            (one_le_div hBT_pos).mpr
              (le_trans (le_mul_of_one_le_right hBT_pos.le
                (Real.one_le_exp (Nat.cast_nonneg m₀))) hge0)
          exact Real.log_nonneg this
        have h1 : (m : ℝ) ≤ Real.log (‖deriv riemannZeta ρ‖ / B_T) := by
          rw [← hbin]; exact Nat.floor_le hlog_nn
        have h2 : Real.exp (m : ℝ) ≤ ‖deriv riemannZeta ρ‖ / B_T := by
          simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr h1
        exact Finset.mem_filter.mpr ⟨hρZ, by linarith [(le_div_iff₀ hBT_pos).mp h2]⟩
      have hpt_hi : ∀ ρ ∈ Z_big.filter (fun ρ ↦ bin ρ = m),
          ‖deriv riemannZeta ρ‖ ^ (4 * k) ≤ B_T ^ (4 * k) * Real.exp (4 * k * ((m : ℝ) + 1)) := by
        intro ρ hρ
        obtain ⟨hρbig, hbin⟩ := Finset.mem_filter.mp hρ
        obtain ⟨_, hge0⟩ := Finset.mem_filter.mp hρbig
        have hpos : 0 < ‖deriv riemannZeta ρ‖ / B_T :=
          div_pos (lt_of_lt_of_le (by positivity) hge0) hBT_pos
        have hlt : Real.log (‖deriv riemannZeta ρ‖ / B_T) < (m : ℝ) + 1 := by
          rw [← hbin]; exact Nat.lt_floor_add_one _
        have hle : ‖deriv riemannZeta ρ‖ ≤ B_T * Real.exp ((m : ℝ) + 1) := by
          have := Real.exp_le_exp.mpr hlt.le
          rw [Real.exp_log hpos] at this
          linarith [(div_le_iff₀ hBT_pos).mp this]
        calc ‖deriv riemannZeta ρ‖ ^ (4 * k)
            ≤ (B_T * Real.exp ((m : ℝ) + 1)) ^ (4 * k) :=
                Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
          _ = B_T ^ (4 * k) * Real.exp (4 * k * ((m : ℝ) + 1)) := by
                rw [Real.mul_rpow hBT_pos.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
      calc ∑ ρ ∈ Z_big.filter (fun ρ ↦ bin ρ = m),
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k)
          ≤ ∑ ρ ∈ Z_big.filter (fun ρ ↦ bin ρ = m),
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
                (B_T ^ (4 * k) * Real.exp (4 * k * ((m : ℝ) + 1))) :=
              Finset.sum_le_sum fun ρ hρ ↦
                mul_le_mul_of_nonneg_left (hpt_hi ρ hρ) (Nat.cast_nonneg _)
        _ = (∑ ρ ∈ Z_big.filter (fun ρ ↦ bin ρ = m),
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)) *
              (B_T ^ (4 * k) * Real.exp (4 * k * ((m : ℝ) + 1))) := by rw [← Finset.sum_mul]
        _ ≤ (C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁)) *
              Real.exp (-(4 * k + 1) * (m : ℝ))) *
              (B_T ^ (4 * k) * Real.exp (4 * k * ((m : ℝ) + 1))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
                (htail_count (m : ℝ) hm_Vlo hm_Vhi)
        _ = (B_T ^ (4 * k) * Real.exp (4 * k) * C_MV * T * Real.log T *
              (Real.exp 1 / (8 * C₁))) * Real.exp (-(m : ℝ)) := by
              have hexp_comb : Real.exp (-(4 * k + 1) * (m : ℝ)) *
                  Real.exp (4 * k * ((m : ℝ) + 1)) = Real.exp (4 * k) * Real.exp (-(m : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc (C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁)) *
                      Real.exp (-(4 * k + 1) * (m : ℝ))) *
                    (B_T ^ (4 * k) * Real.exp (4 * k * ((m : ℝ) + 1)))
                  = (B_T ^ (4 * k) * C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁))) *
                      (Real.exp (-(4 * k + 1) * (m : ℝ)) *
                        Real.exp (4 * k * ((m : ℝ) + 1))) := by ring
                _ = (B_T ^ (4 * k) * C_MV * T * Real.log T * (Real.exp 1 / (8 * C₁))) *
                      (Real.exp (4 * k) * Real.exp (-(m : ℝ))) := by rw [hexp_comb]
                _ = _ := by ring
    have hgeom : ∑ m ∈ Finset.Icc m₀ m₁, Real.exp (-(m : ℝ)) ≤ 2 := by
      have hsub : Finset.Icc m₀ m₁ ⊆ Finset.range (m₁ + 1) := fun m hm ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
      have hterm : ∀ m : ℕ, Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ two_pos Real.exp_one_gt_two.le
        calc Real.exp (-(m : ℝ)) = (Real.exp (-1 : ℝ)) ^ m := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1 m
      calc ∑ m ∈ Finset.Icc m₀ m₁, Real.exp (-(m : ℝ))
          ≤ ∑ m ∈ Finset.range (m₁ + 1), Real.exp (-(m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
        _ ≤ ∑ m ∈ Finset.range (m₁ + 1), (1 / 2 : ℝ) ^ m :=
              Finset.sum_le_sum fun m _ ↦ hterm m
        _ = (1 - (1 / 2 : ℝ) ^ (m₁ + 1)) / (1 - 1 / 2) := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              field_simp; ring
        _ ≤ 2 := by
              have : 0 ≤ (1 / 2 : ℝ) ^ (m₁ + 1) := by positivity
              rw [div_le_iff₀ (by norm_num)]; linarith
    have hlog_pow_le : (Real.log T) ^ (4 * k + 1) ≤ (Real.log T) ^ A := by
      have hlogT_ge1 : 1 ≤ Real.log T := by linarith [Real.add_one_le_exp u₀]
      exact Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by dsimp only [A]; nlinarith)
    calc ∑ m ∈ Finset.Icc m₀ m₁, ∑ ρ ∈ Z_big.filter (fun ρ ↦ bin ρ = m),
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k)
        ≤ ∑ m ∈ Finset.Icc m₀ m₁,
            (B_T ^ (4 * k) * Real.exp (4 * k) * C_MV * T * Real.log T *
              (Real.exp 1 / (8 * C₁))) * Real.exp (-(m : ℝ)) := Finset.sum_le_sum hbin_bd
      _ = (B_T ^ (4 * k) * Real.exp (4 * k) * C_MV * T * Real.log T *
            (Real.exp 1 / (8 * C₁))) * ∑ m ∈ Finset.Icc m₀ m₁, Real.exp (-(m : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (B_T ^ (4 * k) * Real.exp (4 * k) * C_MV * T * Real.log T *
            (Real.exp 1 / (8 * C₁))) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_large * T * (Real.log T) ^ (4 * k + 1) := by
            dsimp only [B_T, C_large]
            rw [Real.mul_rpow hC₂.le hlogT_pos.le, Real.rpow_add hlogT_pos, Real.rpow_one]; ring
      _ ≤ C_large * T * (Real.log T) ^ A :=
            mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)
  linarith

/-- **Exceptional-zero moment contribution bound**: assuming the Riemann hypothesis, for every
`k > 0` and integer `M ≥ 1`, there exists `T₀ ≥ exp (exp (10 ^ (M / 2)))` such that for all
`T ≥ T₀`, the initial-block exceptional zeros `Z_exc` contribute at most `T` to
`∑_{T < Im ρ ≤ 2T} m_ρ ‖ζ'(ρ)‖^{2k}`. -/
theorem exceptional_zero_moment_bound (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ T₀ ≥ Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))), ∀ {T : ℝ}, T₀ ≤ T →
      let Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
        RiemannZeta.PairCorrelation.zetaZerosIoc T
      let Z_exc := Z.filter (fun ρ ↦ ∃ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
        kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum (Real.log T) 1 l T ρ.im|)
      ∑ ρ ∈ Z_exc,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤ T := by
  obtain ⟨C_lv, hC_lv, hlv_all⟩ := kirila_large_values_zero_count_bound_proof hRH
  obtain ⟨T_lv, hT_lv_ge, hlv⟩ := hlv_all M hM
  obtain ⟨C_w, hC_w, A, hA, T_w, hT_w_ge, hw⟩ := weak_zetaDerivMomentSum_bound hRH hk
  set u_cut : ℝ := max 100 (20 * (A + 1) + 20 * Real.log (C_lv * C_w + 1) + 40)
  set T₀ : ℝ := max (max T_lv T_w) (Real.exp (Real.exp u_cut))
  refine ⟨T₀, hT_lv_ge.trans ((le_max_left T_lv T_w).trans (le_max_left _ _)), fun {T} hT ↦ ?_⟩
  intro Z Z_exc
  have hT_lv : T_lv ≤ T := ((le_max_left T_lv T_w).trans (le_max_left _ _)).trans hT
  have hT_w : T_w ≤ T := ((le_max_right T_lv T_w).trans (le_max_left _ _)).trans hT
  have hT_ucut : Real.exp (Real.exp u_cut) ≤ T := (le_max_right _ _).trans hT
  have hT_ge10 : 10 ≤ T := hT_w_ge.trans hT_w
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : Real.exp u_cut ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_ucut
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  set u : ℝ := Real.log (Real.log T)
  have hu_ge : u_cut ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hu_100 : 100 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_big : 20 * (A + 1) + 20 * Real.log (C_lv * C_w + 1) + 40 ≤ u :=
    (le_max_right _ _).trans hu_ge
  have hcnt : ∑ ρ ∈ Z_exc, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
      C_lv * T * Real.log T * Real.exp (-u ^ 2 / 10) :=
    hlv hT_lv hlogT_pos.le le_rfl
  have hmom4 : ∑ ρ ∈ Z_exc,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (4 * k) ≤
      C_w * T * (Real.log T) ^ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
      fun _ _ _ ↦ by positivity).trans (hw hT_w)
  -- Cauchy–Schwarz on `Z_exc`: `(∑ m_ρ ‖ζ'(ρ)‖^{2k})^2 ≤ (∑ m_ρ) * (∑ m_ρ ‖ζ'(ρ)‖^{4k})`.
  have hcs : (∑ ρ ∈ Z_exc,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ 2 ≤
      (∑ ρ ∈ Z_exc, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)) *
      (∑ ρ ∈ Z_exc,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖deriv riemannZeta ρ‖ ^ (4 * k)) := by
    have hrew : ∀ ρ ∈ Z_exc,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k) =
          Real.sqrt (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            (Real.sqrt (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
              ‖deriv riemannZeta ρ‖ ^ (2 * k)) := fun ρ _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Z_exc
      (fun ρ ↦ Real.sqrt (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ))
      (fun ρ ↦ Real.sqrt (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
        ‖deriv riemannZeta ρ‖ ^ (2 * k))).trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun ρ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    · refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; push_cast; ring
  have hprod_le : (C_lv * T * Real.log T * Real.exp (-u ^ 2 / 10)) *
      (C_w * T * (Real.log T) ^ A) ≤ T ^ 2 := by
    have hcoeff : C_lv * C_w * (Real.log T) ^ (A + 1) * Real.exp (-u ^ 2 / 10) ≤ 1 := by
      have h1 : C_lv * C_w ≤ Real.exp (Real.log (C_lv * C_w + 1)) := by
        rw [Real.exp_log (by positivity)]; linarith
      have h2 : (Real.log T) ^ (A + 1) = Real.exp ((A + 1) * u) := by
        rw [Real.rpow_def_of_pos hlogT_pos]; dsimp only [u]; ring_nf
      rw [h2]
      calc C_lv * C_w * Real.exp ((A + 1) * u) * Real.exp (-u ^ 2 / 10)
          ≤ Real.exp (Real.log (C_lv * C_w + 1)) * Real.exp ((A + 1) * u) *
              Real.exp (-u ^ 2 / 10) := by gcongr
        _ = Real.exp (Real.log (C_lv * C_w + 1) + (A + 1) * u - u ^ 2 / 10) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := by
              refine Real.exp_le_exp.mpr ?_
              have hlog_nn : 0 ≤ Real.log (C_lv * C_w + 1) :=
                Real.log_nonneg (by linarith [mul_pos hC_lv hC_w])
              nlinarith
        _ = 1 := Real.exp_zero
    calc (C_lv * T * Real.log T * Real.exp (-u ^ 2 / 10)) * (C_w * T * (Real.log T) ^ A)
        = T ^ 2 * (C_lv * C_w * ((Real.log T) ^ A * (Real.log T) ^ (1 : ℝ)) *
            Real.exp (-u ^ 2 / 10)) := by rw [Real.rpow_one]; ring
      _ = T ^ 2 * (C_lv * C_w * (Real.log T) ^ (A + 1) * Real.exp (-u ^ 2 / 10)) := by
            rw [← Real.rpow_add hlogT_pos]
      _ ≤ T ^ 2 * 1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = T ^ 2 := mul_one _
  have hsq_le : (∑ ρ ∈ Z_exc,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ 2 ≤
      T ^ 2 :=
    hcs.trans
      ((mul_le_mul hcnt hmom4 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans
        hprod_le)
  exact le_of_sq_le_sq hsq_le hT_pos.le

end PaperLib.ZetaDerivativeMoments
