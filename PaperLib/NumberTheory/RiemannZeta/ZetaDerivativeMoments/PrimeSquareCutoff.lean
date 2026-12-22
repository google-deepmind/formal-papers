/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PointwiseDerivBound
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PrimeSquareTail

/-!
# Prime-Square Cutoff and Kirila Dyadic Pointwise Bound

Assuming the Riemann hypothesis, this module removes prime cubes and higher prime powers as well as
prime squares exceeding `log T` from the smoothed cosine Dirichlet sum using `PrimeSquareTail`, and
deduces Kirila's dyadic pointwise upper bound for `‖deriv riemannZeta ρ‖ ^ 2` under standard Lean
axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_prime_sq_cutoff_bound`: conditional prime-square cutoff
  bound replacing `Λ n` by `kirilaLambda (Real.log T) n` in the smoothed cosine sum up to `O(1)`.
* `PaperLib.ZetaDerivativeMoments.kirila_pointwise_deriv_bound`: Kirila's conditional dyadic
  pointwise upper bound for `‖deriv riemannZeta ρ‖ ^ 2` over `zetaZerosIoc (2 * T) \ zetaZerosIoc T`
  with prime-square cutoff `Real.log T`.

## References

* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, DOI: `10.1112/mtk.12008`, Section 4.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Metric Real
open scoped ArithmeticFunction Interval Topology

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 3: Prime-Square Cutoff Theorem -/

/-- **Conditional prime-square cutoff bound**: under the Riemann hypothesis, there is an absolute
constant `C > 0` such that for all `exp 4 ≤ T`, `exp 2 ≤ x ≤ T ^ 2`, and `T < γ ≤ 2 * T`,
replacing `Λ n` by `kirilaLambda (Real.log T) n` in the smoothed cosine sum changes the sum by at
most `C`. -/
theorem exists_prime_sq_cutoff_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {T x γ : ℝ}, Real.exp 4 ≤ T → Real.exp 2 ≤ x → x ≤ T ^ 2 →
      T < γ → γ ≤ 2 * T →
      let σ₀ : ℝ := 1 / 2 + 1 / Real.log x
      |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
            Real.cos (γ * Real.log n)) -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (RiemannZeta.DerivativeMoments.kirilaLambda (Real.log T) n /
            ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
            Real.cos (γ * Real.log n))| ≤ C := by
  classical
  obtain ⟨C_tail, hC_tail, htail⟩ := prime_sq_tail_bound hRH
  refine ⟨8 + 5 + (3 * C_tail) / 2, by positivity, fun {T x γ} hT hx_lo _hx_hi hγ_gt hγ_le ↦ ?_⟩
  dsimp only
  set σ₀ : ℝ := 1 / 2 + 1 / Real.log x
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_lo
  have hlogT_ge4 : 4 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hT
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx_lo
  have hlogx_pos : 0 < Real.log x := by linarith
  have hσ₀_ge_half : (1 / 2 : ℝ) ≤ σ₀ := by
    dsimp only [σ₀]; linarith [show 0 < 1 / Real.log x by positivity]
  rw [← Finset.sum_sub_distrib]
  set f : ℕ → ℝ := fun n ↦
    ((Λ n - RiemannZeta.DerivativeMoments.kirilaLambda (Real.log T) n) /
      ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
      Real.cos (γ * Real.log n)
  have hsub_eq : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      ((Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n) -
        (RiemannZeta.DerivativeMoments.kirilaLambda (Real.log T) n /
          ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n)) = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [f]; ring
  rw [hsub_eq]
  -- Split `Icc 2 ⌊x⌋₊` into prime squares (`∃ p, p.Prime ∧ n = p^2`) and the rest.
  set Psq := fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ⌊x⌋₊) Psq]
  -- Part 1: Non-prime-squares contribute `≤ 8` (primes vanish;
  -- higher prime powers bounded by 4 ≤ 8).
  have hhigher_bd : |∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ Psq n), f n| ≤ 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ Psq n))
      Nat.Prime]
    have hprime0 : ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ Psq n)).filter Nat.Prime,
        |f n| = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnp : n.Prime := (Finset.mem_filter.mp hn).2
      dsimp only [f]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hnp,
        RiemannZeta.DerivativeMoments.kirilaLambda_prime hnp]
      simp
    rw [hprime0, zero_add]
    have hset : ((Finset.Icc 2 ⌊x⌋₊).filter (fun n ↦ ¬ Psq n)).filter (fun n ↦ ¬ n.Prime) =
        (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n ↦ ¬ n.Prime ∧ ¬ ((Nat.sqrt n).Prime ∧ (Nat.sqrt n) ^ 2 = n)) := by
      ext n
      simp only [Psq, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hIcc, hnsq⟩, hnp⟩
        exact ⟨hIcc, hnp, fun ⟨hp, heq⟩ ↦ hnsq ⟨Nat.sqrt n, hp, heq.symm⟩⟩
      · rintro ⟨hIcc, hnp, hnsq⟩
        refine ⟨⟨hIcc, ?_⟩, hnp⟩
        rintro ⟨p, hp, rfl⟩
        have hsq : Nat.sqrt (p ^ 2) = p := by rw [pow_two, Nat.sqrt_eq]
        exact hnsq ⟨by rwa [hsq], by rw [hsq]⟩
    rw [hset]
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      ((sum_higher_prime_powers_le ⌊x⌋₊).trans (by norm_num))
    obtain ⟨hnIcc, hnp, hnsq'⟩ := Finset.mem_filter.mp hn
    have hnsq : ¬ Psq n := fun ⟨p, hp, heq⟩ ↦ by
      subst heq
      have hsq : Nat.sqrt (p ^ 2) = p := by rw [pow_two, Nat.sqrt_eq]
      exact hnsq' ⟨by rwa [hsq], by rw [hsq]⟩
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hnIcc).2).trans
      (Nat.floor_le hx_pos.le)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hkl0 : RiemannZeta.DerivativeMoments.kirilaLambda (Real.log T) n = 0 := by
      rw [RiemannZeta.DerivativeMoments.kirilaLambda_def]
      split_ifs with h
      · rcases h with hp | ⟨p, hp, rfl, _⟩
        · exact False.elim (hnp hp)
        · exact False.elim (hnsq ⟨p, hp, rfl⟩)
      · rfl
    have hlog_div : 0 ≤ Real.log (x / (n : ℝ)) / Real.log x ∧
        Real.log (x / (n : ℝ)) / Real.log x ≤ 1 :=
      ⟨div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)) hlogx_pos.le,
        (div_le_one hlogx_pos).mpr (Real.log_le_log (div_pos hx_pos hn_pos)
          (div_le_self hx_pos.le hn_r))⟩
    have hpow : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ σ₀ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn_r hσ₀_ge_half
    dsimp only [f]
    rw [hkl0, sub_zero, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hlog_div.1]
    have hdiv_le : Λ n / ((n : ℝ) ^ σ₀ * Real.log n) ≤
        Λ n / (Real.sqrt (n : ℝ) * Real.log n) := by gcongr
    calc (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          |Real.cos (γ * Real.log n)|
        ≤ (Λ n / (Real.sqrt (n : ℝ) * Real.log n)) * 1 * 1 :=
            mul_le_mul (mul_le_mul hdiv_le hlog_div.2 hlog_div.1 (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = Λ n / (Real.sqrt (n : ℝ) * Real.log n) := by ring
  -- Part 2: Prime squares with `p^2 > log T`.
  set x₁ : ℝ := Real.sqrt x
  have hx₁_pos : 0 < x₁ := Real.sqrt_pos.mpr hx_pos
  have hx₁_sq : x₁ ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hlogx₁ : Real.log x₁ = Real.log x / 2 := by
    dsimp only [x₁]; rw [Real.log_sqrt hx_pos.le]
  have hlogx₁_pos : 0 < Real.log x₁ := by linarith
  set σ₁ : ℝ := 1 + 1 / Real.log x₁
  have h2σ₀ : 2 * σ₀ = σ₁ := by dsimp only [σ₀, σ₁]; rw [hlogx₁]; field_simp [hlogx_pos.ne']
  -- Biject prime squares `p^2 ∈ Icc 2 ⌊x⌋₊` with `p^2 > log T` onto
  -- `p ∈ (Ioc ⌊√(log T)⌋₊ ⌊x₁⌋₊).filter Nat.Prime`.
  set S_psq := (Finset.Ioc ⌊Real.sqrt (Real.log T)⌋₊ ⌊x₁⌋₊).filter Nat.Prime
  have hpsq_eq : ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter Psq, f n =
      (1 / 2 : ℝ) * ∑ p ∈ S_psq,
        (1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log p) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij_ne_zero (fun p _ _ ↦ p ^ 2) ?_ ?_ ?_ ?_).symm
    · intro p hp _
      obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
      have hp2 : 2 ≤ p ^ 2 := by nlinarith [hpp.two_le]
      have hp_le_x₁ : (p : ℝ) ≤ x₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hIoc).2).trans
        (Nat.floor_le hx₁_pos.le)
      have hp2_le_x : ((p ^ 2 : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_pow, ← hx₁_sq]
        exact sq_le_sq' (by linarith) hp_le_x₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, Nat.le_floor hp2_le_x⟩, p, hpp, rfl⟩
    · intro p₁ _ _ p₂ _ _ h; exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    · intro n hn hfn
      obtain ⟨hnIcc, p, hpp, rfl⟩ := Finset.mem_filter.mp hn
      have hgt : Real.log T < ((p ^ 2 : ℕ) : ℝ) := by
        by_contra hle; push Not at hle
        apply hfn
        dsimp only [f]
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
          ArithmeticFunction.vonMangoldt_apply_prime hpp,
          RiemannZeta.DerivativeMoments.kirilaLambda_prime_sq hpp]
        simp only [hle, ↓reduceIte]
        simp
      have hp_gt : Real.sqrt (Real.log T) < (p : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        rw [Real.sqrt_lt' hp_pos]; exact_mod_cast hgt
      have hp_le : p ≤ ⌊x₁⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hnIcc).2).trans (Nat.floor_le hx_pos.le)
        rw [Nat.cast_pow, ← hx₁_sq] at h1
        exact le_of_sq_le_sq h1 hx₁_pos.le
      have hp_mem : p ∈ S_psq := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.sqrt_nonneg _)).mpr hp_gt, hp_le⟩, hpp⟩
      refine ⟨p, hp_mem, ?_, rfl⟩
      intro h0; apply hfn
      have hnot_le : ¬ ((p ^ 2 : ℕ) : ℝ) ≤ Real.log T := not_le.mpr hgt
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hpow : ((p ^ 2 : ℕ) : ℝ) ^ σ₀ = (p : ℝ) ^ σ₁ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
          show ((2 : ℕ) : ℝ) * σ₀ = σ₁ by push_cast; exact h2σ₀]
      have hlog_ratio : Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x =
          Real.log (x₁ / (p : ℝ)) / Real.log x₁ := by
        have hnum : Real.log (x / ((p ^ 2 : ℕ) : ℝ)) = 2 * Real.log (x₁ / (p : ℝ)) := by
          rw [← hx₁_sq, Nat.cast_pow, ← div_pow, Real.log_pow]; push_cast; ring
        rw [hnum, hlogx₁]; field_simp [hlogx_pos.ne']
      dsimp only [f]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
        ArithmeticFunction.vonMangoldt_apply_prime hpp,
        RiemannZeta.DerivativeMoments.kirilaLambda_prime_sq hpp]
      simp only [hnot_le, ↓reduceIte, sub_zero]
      rw [hpow, hlog_ratio, Nat.cast_pow, Real.log_pow]
      have hmul : (1 / 2 : ℝ) * ((1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log (p : ℝ))) = 0 := h0
      rw [show γ * (((2 : ℕ) : ℝ) * Real.log (p : ℝ)) = 2 * γ * Real.log (p : ℝ) by push_cast; ring]
      have hgoal : Real.log (p : ℝ) / ((p : ℝ) ^ σ₁ * (((2 : ℕ) : ℝ) * Real.log (p : ℝ))) *
          (Real.log (x₁ / (p : ℝ)) / Real.log x₁) * Real.cos (2 * γ * Real.log (p : ℝ)) =
          (1 / 2 : ℝ) * ((1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
            Real.cos (2 * γ * Real.log (p : ℝ))) := by
        push_cast; field_simp [hlogp.ne', (Real.rpow_pos_of_pos hp_pos σ₁).ne']
      rw [hgoal, hmul]
    · intro p hp _
      obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hgt : Real.log T < ((p ^ 2 : ℕ) : ℝ) := by
        have h1 : Real.sqrt (Real.log T) < (p : ℝ) :=
          (Nat.floor_lt (Real.sqrt_nonneg _)).mp (Finset.mem_Ioc.mp hIoc).1
        have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.log T)]) h1
        rw [Real.sq_sqrt (by linarith)] at h2
        exact_mod_cast h2
      have hpow : ((p ^ 2 : ℕ) : ℝ) ^ σ₀ = (p : ℝ) ^ σ₁ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
          show ((2 : ℕ) : ℝ) * σ₀ = σ₁ by push_cast; exact h2σ₀]
      have hlog_ratio : Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x =
          Real.log (x₁ / (p : ℝ)) / Real.log x₁ := by
        have hnum : Real.log (x / ((p ^ 2 : ℕ) : ℝ)) = 2 * Real.log (x₁ / (p : ℝ)) := by
          rw [← hx₁_sq, Nat.cast_pow, ← div_pow, Real.log_pow]; push_cast; ring
        rw [hnum, hlogx₁]; field_simp [hlogx_pos.ne']
      dsimp only [f]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
        ArithmeticFunction.vonMangoldt_apply_prime hpp,
        RiemannZeta.DerivativeMoments.kirilaLambda_prime_sq hpp]
      simp only [not_le.mpr hgt, ↓reduceIte, sub_zero]
      rw [hpow, hlog_ratio, Nat.cast_pow, Real.log_pow]
      rw [show γ * (((2 : ℕ) : ℝ) * Real.log (p : ℝ)) = 2 * γ * Real.log (p : ℝ) by push_cast; ring]
      push_cast; field_simp [hlogp.ne', (Real.rpow_pos_of_pos hp_pos σ₁).ne']
  -- Bound `|∑ p ∈ S_psq, ...| ≤ 10 + 3 * C_tail` by splitting at
  -- `y^2 = (log T)^10 = (√(log T))^20`.
  set y : ℝ := Real.log T ^ 5
  have hsqrt_ge2 : 2 ≤ Real.sqrt (Real.log T) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy2_eq_pow20 : y ^ 2 = (Real.sqrt (Real.log T)) ^ (20 : ℝ) := by
    dsimp only [y]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (Real.log T) 5,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]
    norm_num
  have hpsq_sum_bd : |∑ p ∈ S_psq,
      (1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
        Real.cos (2 * γ * Real.log p)| ≤ 10 + 3 * C_tail := by
    have hterm_inv : ∀ p ∈ S_psq,
        |(1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log p)| ≤ 1 / (p : ℝ) := fun p hp ↦ by
      obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
      have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp_le : (p : ℝ) ≤ x₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hIoc).2).trans
        (Nat.floor_le hx₁_pos.le)
      have hpow : (p : ℝ) ≤ (p : ℝ) ^ σ₁ := by
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ σ₁ := Real.rpow_le_rpow_of_exponent_le hp_r
              (by dsimp only [σ₁]; linarith [show 0 < 1 / Real.log x₁ by positivity])
      have hlog_div : 0 ≤ Real.log (x₁ / (p : ℝ)) / Real.log x₁ ∧
          Real.log (x₁ / (p : ℝ)) / Real.log x₁ ≤ 1 :=
        ⟨div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hp_le)) hlogx₁_pos.le,
          (div_le_one hlogx₁_pos).mpr (Real.log_le_log (div_pos hx₁_pos hp_pos)
            (div_le_self hx₁_pos.le hp_r))⟩
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hlog_div.1]
      have hdiv_le : (1 : ℝ) / (p : ℝ) ^ σ₁ ≤ 1 / (p : ℝ) :=
        one_div_le_one_div_of_le hp_pos hpow
      calc (1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
            |Real.cos (2 * γ * Real.log p)|
          ≤ (1 / (p : ℝ)) * 1 * 1 :=
              mul_le_mul (mul_le_mul hdiv_le hlog_div.2 hlog_div.1 (by positivity))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 1 / (p : ℝ) := by ring
    by_cases hsmall : x₁ ≤ y ^ 2
    · by_cases hlt : x₁ < Real.sqrt (Real.log T)
      · have hempty : S_psq = ∅ := by
          ext p; simp only [S_psq, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty,
            iff_false, not_and]
          intro hIoc _
          have := Nat.floor_mono hlt.le
          omega
        rw [hempty, Finset.sum_empty, abs_zero]; positivity
      · push Not at hlt
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum hterm_inv).trans ?_
        have hmert := RiemannZeta.DerivativeMoments.sum_Ioc_prime_one_div_le_ten_of_le_pow
          hsqrt_ge2 hlt (hsmall.trans_eq hy2_eq_pow20)
        linarith
    · push Not at hsmall
      have hfl_le : ⌊Real.sqrt (Real.log T)⌋₊ ≤ ⌊y ^ 2⌋₊ := by
        refine Nat.floor_mono ?_
        rw [hy2_eq_pow20]
        calc Real.sqrt (Real.log T) = (Real.sqrt (Real.log T)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.sqrt (Real.log T)) ^ (20 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hfl_le2 : ⌊y ^ 2⌋₊ ≤ ⌊x₁⌋₊ := Nat.floor_mono hsmall.le
      have hsplit : S_psq = (Finset.Ioc ⌊Real.sqrt (Real.log T)⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime ∪
          (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime := by
        ext p; simp only [S_psq, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases h : p ≤ ⌊y ^ 2⌋₊
          · exact Or.inl ⟨⟨h1, h⟩, hp⟩
          · exact Or.inr ⟨⟨not_le.mp h, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, h2.trans hfl_le2⟩, hp⟩
          · exact ⟨⟨lt_of_le_of_lt hfl_le h1, h2⟩, hp⟩
      have hdisj : Disjoint ((Finset.Ioc ⌊Real.sqrt (Real.log T)⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime)
          ((Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          omega
      have hexp2_le : Real.exp 2 ≤ 9 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have hy_exp2 : Real.exp 2 ≤ y := by
        have hy_ge : (1024 : ℝ) ≤ y :=
          (by norm_num : (1024 : ℝ) ≤ 4 ^ 5).trans
            (pow_le_pow_left₀ (by norm_num) hlogT_ge4 5)
        linarith
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hy_exp2
      have hT_16 : (16 : ℝ) ≤ T := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
            _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        exact h16.trans hT
      have hγ_pos : 0 < γ := hT_pos.trans hγ_gt
      have hγ_abs : (1 / 2 : ℝ) ≤ |γ| := by
        rw [abs_of_pos hγ_pos]
        linarith
      have hσ₁_gt1 : 1 < σ₁ := by
        dsimp only [σ₁]
        linarith [one_div_pos.mpr hlogx₁_pos]
      have hlog_γ_le : Real.log (2 * |γ| + 2) ≤ 2 * Real.log T := by
        have hle : 2 * |γ| + 2 ≤ T ^ 2 := by
          rw [abs_of_pos hγ_pos]
          nlinarith
        exact (Real.log_le_log (by positivity) hle).trans_eq
          (by rw [Real.log_pow]; push_cast; ring)
      have hlogT_le_y : Real.log T ≤ y ^ (1 / 4 : ℝ) := by
        have hpow45 : Real.log T ^ 4 ≤ y := by
          dsimp only [y]
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
        calc Real.log T = (Real.log T ^ 4) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (Real.log T) 4, ← Real.rpow_mul (by linarith)]
              norm_num
          _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow45 (by norm_num)
      have htail_fac : y ^ (-(1 / 4 : ℝ)) * Real.log (2 * |γ| + 2) ≤ 2 := by
        calc y ^ (-(1 / 4 : ℝ)) * Real.log (2 * |γ| + 2)
            ≤ y ^ (-(1 / 4 : ℝ)) * (2 * Real.log T) :=
              mul_le_mul_of_nonneg_left hlog_γ_le (by positivity)
          _ ≤ y ^ (-(1 / 4 : ℝ)) * (2 * y ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * (y ^ (-(1 / 4 : ℝ)) * y ^ (1 / 4 : ℝ)) := by ring
          _ = 2 * y ^ (-(1 / 4 : ℝ) + (1 / 4 : ℝ)) := by rw [← Real.rpow_add hy_pos]
          _ = 2 := by norm_num
      have htail_bd : |∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
          (1 / (p : ℝ) ^ σ₁) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
            Real.cos (2 * γ * Real.log p)| ≤ 3 * C_tail :=
        (htail hy_exp2 hsmall.le hγ_abs hσ₁_gt1).trans
          (by nlinarith only [hC_tail, htail_fac])
      rw [hsplit, Finset.sum_union hdisj]
      refine (abs_add_le _ _).trans (add_le_add ?_ htail_bd)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun p hp ↦ hterm_inv p ?_).trans
        (RiemannZeta.DerivativeMoments.sum_Ioc_prime_one_div_le_ten_of_le_pow
          hsqrt_ge2 ?_ hy2_eq_pow20.le)
      · rw [hsplit]; exact Finset.mem_union_left _ hp
      · rw [hy2_eq_pow20]
        calc Real.sqrt (Real.log T) = (Real.sqrt (Real.log T)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.sqrt (Real.log T)) ^ (20 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [hpsq_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-! ## Section 4: Kirila's Dyadic Pointwise Derivative Bound -/

private lemma sum_Icc_kirilaDirichletSum_eq {Y T t : ℝ} (hT : 1 < T) (j : ℕ) :
    ∑ l ∈ Finset.Icc 1 j, RiemannZeta.DerivativeMoments.kirilaDirichletSum Y l j T t =
      ∑ n ∈ Finset.Icc 2 ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha j T⌋₊,
        (RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n) *
          Real.cos (t * Real.log n) := by
  have hterm : ∀ l ∈ Finset.Icc 1 j,
      RiemannZeta.DerivativeMoments.kirilaDirichletSum Y l j T t =
        ∑ n ∈ Finset.Ioc ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha (l - 1) T⌋₊
            ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊,
          (RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n) *
            Real.cos (t * Real.log n) := fun l _ ↦
    RiemannZeta.DerivativeMoments.kirilaDirichletSum_eq_sum_cos Y l j hT t
  rw [Finset.sum_congr rfl hterm]
  set g : ℕ → ℝ := fun n ↦
    (RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n) *
      Real.cos (t * Real.log n)
  set a : ℕ → ℕ := fun l ↦ ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊
  have ha0 : a 0 = 1 := by
    dsimp only [a]; rw [RiemannZeta.DerivativeMoments.kirilaAlpha_zero_left, Real.rpow_zero]
    norm_num
  have ha_mono : ∀ l₁ l₂ : ℕ, l₁ ≤ l₂ → a l₁ ≤ a l₂ := fun l₁ l₂ h ↦
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le
      (RiemannZeta.DerivativeMoments.kirilaAlpha_mono h T))
  have htel : ∀ m : ℕ, ∑ l ∈ Finset.Icc 1 m, ∑ n ∈ Finset.Ioc (a (l - 1)) (a l), g n =
      ∑ n ∈ Finset.Ioc (a 0) (a m), g n := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ihm, Nat.add_sub_cancel, add_comm]
      have h0m : a 0 ≤ a m := ha_mono 0 m (Nat.zero_le m)
      have hmm1 : a m ≤ a (m + 1) := ha_mono m (m + 1) (Nat.le_succ m)
      have hunion : Finset.Ioc (a 0) (a (m + 1)) =
          Finset.Ioc (a 0) (a m) ∪ Finset.Ioc (a m) (a (m + 1)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc (a 0) (a m)) (Finset.Ioc (a m) (a (m + 1))) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          have := (Finset.mem_Ioc.mp h1).2
          have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hunion, Finset.sum_union hdisj]
  rw [htel j, ha0]
  have hIoc_eq : Finset.Ioc 1 (a j) = Finset.Icc 2 (a j) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc_eq]

/-- **Kirila's conditional dyadic pointwise upper bound for `‖deriv riemannZeta ρ‖ ^ 2`**:
assuming the Riemann hypothesis, there exist absolute constants `C₁, C₂ > 0` such that for every
integer `M ≥ 1` and all sufficiently large `T ≥ exp (exp (10 ^ (M / 2)))`, every critical-strip
zero `ρ ∈ zetaZerosIoc (2 * T) \ zetaZerosIoc T` and every dyadic index `1 ≤ j ≤ kirilaJ M T`
satisfies the smoothed Dirichlet-polynomial upper bound with prime-square cutoff `Real.log T`. -/
theorem kirila_pointwise_deriv_bound (hRH : RiemannHypothesis) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (M : ℕ), 1 ≤ M →
      ∃ T₀ ≥ Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))), ∀ {T : ℝ}, T₀ ≤ T →
        ∀ {j : ℕ}, 1 ≤ j → j ≤ RiemannZeta.DerivativeMoments.kirilaJ M T →
          ∀ {ρ : ℂ}, ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T →
            ‖deriv riemannZeta ρ‖ ^ 2 ≤
              C₂ * (Real.log T) ^ 2 *
                Real.exp (C₁ / RiemannZeta.DerivativeMoments.kirilaAlpha j T +
                  2 * ∑ l ∈ Finset.Icc 1 j,
                    RiemannZeta.DerivativeMoments.kirilaDirichletSum (Real.log T) l j T ρ.im) := by
  obtain ⟨C₁', hC₁', C₂', hC₂', hpt⟩ := exists_norm_deriv_riemannZeta_le_exp_sum hRH
  obtain ⟨C_cut, hC_cut, hcut⟩ := exists_prime_sq_cutoff_bound hRH
  refine ⟨2 * C₁', by positivity, C₂' ^ 2 * Real.exp (2 * C_cut), by positivity, fun M hM ↦ ?_⟩
  refine ⟨max (Real.exp (Real.exp (10 ^ ((M : ℝ) / 2)))) (Real.exp (Real.exp 25)),
    le_max_left _ _, fun {T} hT {j} hj1 hjJ {ρ} hρ ↦ ?_⟩
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := (le_max_left _ _).trans hT
  have hT_25 : Real.exp (Real.exp 25) ≤ T := (le_max_right _ _).trans hT
  have hT_exp4 : Real.exp 4 ≤ T := by
    have h4 : (4 : ℝ) ≤ Real.exp 25 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Real.exp 25 := Real.exp_le_exp.mpr (by norm_num)
    exact (Real.exp_le_exp.mpr h4).trans hT_25
  have hT_10 : 10 ≤ T := by
    have h10 : (10 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      calc (10 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    exact h10.trans hT_exp4
  have hT_pos : 0 < T := by linarith
  have hT_gt1 : 1 < T := by linarith
  have hlogT_ge : Real.exp 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_25
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 25) hlogT_ge
  set α : ℝ := RiemannZeta.DerivativeMoments.kirilaAlpha j T
  have hα_pos : 0 < α := RiemannZeta.DerivativeMoments.kirilaAlpha_pos hj1 (by
    have : Real.exp 1 < 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith)
  have hα_le2 : α ≤ 2 := by
    have h1 := RiemannZeta.DerivativeMoments.kirilaAlpha_le_twenty_mul hT_M hjJ
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10 := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num : (10 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) hM))
    linarith
  set x : ℝ := T ^ α
  have hlogx_eq : Real.log x = α * Real.log T := Real.log_rpow hT_pos α
  have hx_lo : Real.exp 2 ≤ x := by
    set u : ℝ := Real.log (Real.log T)
    have hu_ge : 25 ≤ u := by
      simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hlogT_ge
    have hu_pos : 0 < u := by linarith
    have hexp_u : u ^ 4 / 24 ≤ Real.log T := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
      have hsingle : u ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 5, u ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
      have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
      have hexp : Real.exp u = Real.log T := Real.exp_log hlogT_pos
      linarith
    have hu2 : 625 ≤ u ^ 2 := by nlinarith only [hu_ge]
    have hu4 : 48 * u ^ 2 ≤ u ^ 4 := by nlinarith only [hu2]
    have h2u2 : 2 * u ^ 2 ≤ Real.log T := by linarith only [hu4, hexp_u]
    have hα_ge : 1 / u ^ 2 ≤ α := by
      calc 1 / u ^ 2 = RiemannZeta.DerivativeMoments.kirilaAlpha 1 T := by
            rw [RiemannZeta.DerivativeMoments.kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
        _ ≤ α := RiemannZeta.DerivativeMoments.kirilaAlpha_mono hj1 T
    have hlogx_ge2 : 2 ≤ Real.log x := by
      rw [hlogx_eq]
      calc (2 : ℝ) = (1 / u ^ 2) * (2 * u ^ 2) := by field_simp [hu_pos.ne']
        _ ≤ α * Real.log T := mul_le_mul hα_ge h2u2 (by positivity) hα_pos.le
    calc Real.exp 2 ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlogx_ge2
      _ = x := Real.exp_log (Real.rpow_pos_of_pos hT_pos α)
  have hx_hi : x ≤ T ^ 2 := by
    rw [← Real.rpow_natCast T 2]
    exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num; exact hα_le2)
  -- Apply `exists_norm_deriv_riemannZeta_le_exp_sum` and `exists_prime_sq_cutoff_bound`.
  have hρ_2T := (Finset.mem_sdiff.mp hρ).1
  have hρ_nT := (Finset.mem_sdiff.mp hρ).2
  have hζρ := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).1
  have hγ_pos := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).2.1
  have hγ_le := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).2.2
  have hγ_gt : T < ρ.im := by
    by_contra hle; push Not at hle
    exact hρ_nT (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζρ, hγ_pos, hle⟩)
  have hbound := hpt hT_10 hx_lo hx_hi hρ
  have hcut_bd := (abs_le.mp (hcut hT_exp4 hx_lo hx_hi hγ_gt hγ_le)).2
  -- Rewrite the restricted sum as `∑ l ∈ Icc 1 j, kirilaDirichletSum (Real.log T) l j T ρ.im`.
  have hsum_eq : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      (RiemannZeta.DerivativeMoments.kirilaLambda (Real.log T) n /
        ((n : ℝ) ^ (1 / 2 + 1 / Real.log x) * Real.log n)) *
        (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (ρ.im * Real.log n) =
      ∑ l ∈ Finset.Icc 1 j,
        RiemannZeta.DerivativeMoments.kirilaDirichletSum (Real.log T) l j T ρ.im := by
    rw [sum_Icc_kirilaDirichletSum_eq hT_gt1 j]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
    rw [RiemannZeta.DerivativeMoments.kirilaWeight_def, Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow,
      hlogx_eq]
    ring
  have hdiv_eq : C₁' * Real.log T / Real.log x = C₁' / α := by
    rw [hlogx_eq]; field_simp [hα_pos.ne', hlogT_pos.ne']
  have hexp_le : Real.exp (C₁' * Real.log T / Real.log x +
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (Λ n / ((n : ℝ) ^ (1 / 2 + 1 / Real.log x) * Real.log n)) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (ρ.im * Real.log n)) ≤
      Real.exp C_cut * Real.exp (C₁' / α +
        ∑ l ∈ Finset.Icc 1 j,
          RiemannZeta.DerivativeMoments.kirilaDirichletSum (Real.log T) l j T ρ.im) := by
    rw [← Real.exp_add, hdiv_eq]
    exact Real.exp_le_exp.mpr (by linarith [hsum_eq])
  have hnorm_le : ‖deriv riemannZeta ρ‖ ≤
      C₂' * Real.exp C_cut * Real.log T *
        Real.exp (C₁' / α + ∑ l ∈ Finset.Icc 1 j,
          RiemannZeta.DerivativeMoments.kirilaDirichletSum (Real.log T) l j T ρ.im) := by
    calc ‖deriv riemannZeta ρ‖
        ≤ C₂' * Real.log T *
            (Real.exp C_cut * Real.exp (C₁' / α + ∑ l ∈ Finset.Icc 1 j,
              RiemannZeta.DerivativeMoments.kirilaDirichletSum (Real.log T) l j T ρ.im)) :=
          hbound.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = C₂' * Real.exp C_cut * Real.log T *
            Real.exp (C₁' / α + ∑ l ∈ Finset.Icc 1 j,
              RiemannZeta.DerivativeMoments.kirilaDirichletSum (Real.log T) l j T ρ.im) := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

end PaperLib.ZetaDerivativeMoments
