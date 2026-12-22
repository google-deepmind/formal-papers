/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Binary Shannon and Tsallis Entropies, Uniform Bounds, Concavity, and Derivatives

Binary Shannon and Tsallis entropies $h(p)$ and $h_q(p)$, algebraic symmetries and boundary
values, continuity at the Shannon limit $q = 1$, sharp uniform bounds
$0 \le h_q(p) \le h_q(1/2) < 1$ and the quadratic lower bound $2p(1 - p) < h(p)$, Laplace-integral
representation yielding order anti-monotonicity in $q > 0$, strict concavity and continuity on
$[0, 1]$, and exact interior derivatives for $q \ne 1$.

## Main declarations

- `InformationTheory.binShannonEntropy`, `InformationTheory.binShannonEntropy_def`,
  `InformationTheory.binShannonEntropy_eq_binEntropy`,
  `InformationTheory.binShannonEntropy_eq_finiteShannonEntropy`,
  `InformationTheory.binShannonEntropy_zero`, `InformationTheory.binShannonEntropy_one`,
  `InformationTheory.binShannonEntropy_half`, `InformationTheory.binShannonEntropy_one_sub`.
- `InformationTheory.binTsallisEntropy`, `InformationTheory.binTsallisEntropy_def`,
  `InformationTheory.binTsallisEntropy_one`, `InformationTheory.binTsallisEntropy_of_ne_one`,
  `InformationTheory.binTsallisEntropy_eq_tsallisEntropy`,
  `InformationTheory.binTsallisEntropy_zero_right`,
  `InformationTheory.binTsallisEntropy_one_right`, `InformationTheory.binTsallisEntropy_one_sub`,
  `InformationTheory.binTsallisEntropy_half`, `InformationTheory.tendsto_binTsallisEntropy_one`.
- `InformationTheory.binTsallisEntropy_nonneg`, `InformationTheory.binTsallisEntropy_le_half`,
  `InformationTheory.binTsallisEntropy_lt_one`, `InformationTheory.binTsallisEntropy_le_one`,
  `InformationTheory.binTsallisEntropy_eq_integral`,
  `InformationTheory.binTsallisEntropy_anti_order`,
  `InformationTheory.two_mul_self_mul_one_sub_lt_binShannonEntropy`,
  `InformationTheory.two_mul_self_mul_one_sub_le_binShannonEntropy`,
  `InformationTheory.strictConcaveOn_binTsallisEntropy`,
  `InformationTheory.continuousOn_binTsallisEntropy`,
  `InformationTheory.hasDerivAt_binTsallisEntropy`.

## References

* O. K. Kazemi, S. M. Taheri, *Entropy of spatial network with applications to non-extensive
  statistical mechanics*, arXiv:2502.13225 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Binary Shannon and Tsallis entropies -/

section BinaryEntropy

/-- Natural-base binary Shannon entropy $h(p) = -(p \log p + (1 - p) \log(1 - p))$ of a real
parameter $p \in \mathbb{R}$ (with $0 \log 0 = 0$), coinciding with `Real.binEntropy`. -/
abbrev binShannonEntropy : ℝ → ℝ :=
  Real.binEntropy

/-- Definitional unfolding of `InformationTheory.binShannonEntropy`. -/
lemma binShannonEntropy_def (p : ℝ) :
    binShannonEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  dsimp only [binShannonEntropy]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  ring

/-- Bridge between `InformationTheory.binShannonEntropy` and `Real.binEntropy`. -/
theorem binShannonEntropy_eq_binEntropy (p : ℝ) :
    binShannonEntropy p = Real.binEntropy p :=
  rfl

/-- Bridge between `InformationTheory.binShannonEntropy` and
`InformationTheory.finiteShannonEntropy` on the binary vector `![p, 1 - p]`. -/
theorem binShannonEntropy_eq_finiteShannonEntropy (p : ℝ) :
    binShannonEntropy p = finiteShannonEntropy ![p, 1 - p] := by
  rw [binShannonEntropy_def, finiteShannonEntropy_def, Fin.sum_univ_two]
  simp

@[grind =]
lemma binShannonEntropy_zero : binShannonEntropy 0 = 0 :=
  Real.binEntropy_zero

@[grind =]
lemma binShannonEntropy_one : binShannonEntropy 1 = 0 :=
  Real.binEntropy_one

/-- At $p = 1/2$, binary Shannon entropy equals $\log 2$. -/
theorem binShannonEntropy_half : binShannonEntropy (1 / 2) = Real.log 2 := by
  rw [one_div]
  exact Real.binEntropy_two_inv

/-- Reflection symmetry $h(1 - p) = h(p)$ of binary Shannon entropy. -/
theorem binShannonEntropy_one_sub (p : ℝ) :
    binShannonEntropy (1 - p) = binShannonEntropy p :=
  Real.binEntropy_one_sub p

/-- Binary Tsallis entropy of real order $q \in \mathbb{R}$:
$h_q(p) = (1 - (p^q + (1 - p)^q)) / (q - 1)$ for $q \ne 1$, and
$h_1(p) = h(p)$ at the Shannon limit $q = 1$. -/
@[expose] def binTsallisEntropy (q p : ℝ) : ℝ :=
  if q = 1 then Real.binEntropy p else (1 - (p ^ q + (1 - p) ^ q)) / (q - 1)

/-- Definitional unfolding of `InformationTheory.binTsallisEntropy`. -/
lemma binTsallisEntropy_def (q p : ℝ) :
    binTsallisEntropy q p =
      if q = 1 then binShannonEntropy p else (1 - (p ^ q + (1 - p) ^ q)) / (q - 1) :=
  rfl

@[simp, grind =]
lemma binTsallisEntropy_one (p : ℝ) :
    binTsallisEntropy 1 p = binShannonEntropy p := by
  simp [binTsallisEntropy_def]

/-- Explicit quotient formula for `InformationTheory.binTsallisEntropy` when $q \ne 1$. -/
@[simp, grind =]
lemma binTsallisEntropy_of_ne_one {q : ℝ} (hq : q ≠ 1) (p : ℝ) :
    binTsallisEntropy q p = (1 - (p ^ q + (1 - p) ^ q)) / (q - 1) := by
  simp [binTsallisEntropy_def, hq]

/-- Bridge between `InformationTheory.binTsallisEntropy` and
`InformationTheory.tsallisEntropy` on `![p, 1 - p]`. -/
theorem binTsallisEntropy_eq_tsallisEntropy (q p : ℝ) :
    binTsallisEntropy q p = tsallisEntropy q ![p, 1 - p] := by
  by_cases hq : q = 1
  · subst hq
    rw [binTsallisEntropy_one, tsallisEntropy_one, binShannonEntropy_eq_finiteShannonEntropy]
  · rw [binTsallisEntropy_of_ne_one hq, tsallisEntropy_of_ne_one hq, Fin.sum_univ_two]
    simp

@[simp, grind =]
theorem binTsallisEntropy_zero_right {q : ℝ} (hq : 0 < q) :
    binTsallisEntropy q 0 = 0 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [binTsallisEntropy_of_ne_one hq1, Real.zero_rpow hq.ne', sub_zero, Real.one_rpow,
      zero_add, sub_self, zero_div]

@[simp, grind =]
theorem binTsallisEntropy_one_right {q : ℝ} (hq : 0 < q) :
    binTsallisEntropy q 1 = 0 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [binTsallisEntropy_of_ne_one hq1, Real.one_rpow, sub_self, Real.zero_rpow hq.ne',
      add_zero, sub_self, zero_div]

/-- Reflection symmetry $h_q(1 - p) = h_q(p)$ of binary Tsallis entropy. -/
theorem binTsallisEntropy_one_sub (q p : ℝ) :
    binTsallisEntropy q (1 - p) = binTsallisEntropy q p := by
  by_cases hq : q = 1
  · subst hq; simp
  · simp only [binTsallisEntropy_of_ne_one hq, sub_sub_cancel, add_comm]

/-- Value of `InformationTheory.binTsallisEntropy` at $p = 1/2$ for $q \ne 1$. -/
theorem binTsallisEntropy_half {q : ℝ} (hq : q ≠ 1) :
    binTsallisEntropy q (1 / 2) = (1 - 2 ^ (1 - q)) / (q - 1) := by
  rw [binTsallisEntropy_of_ne_one hq]
  have hhalf : (1 / 2 : ℝ) ^ q + (1 - 1 / 2 : ℝ) ^ q = (2 : ℝ) ^ (1 - q) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← two_mul, one_div,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show (1 : ℝ) - q = 1 + -q by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hhalf]

private lemma isProbDist_binVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist ![p, 1 - p] := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i
  · exact hp0
  · exact sub_nonneg.mpr hp1

/-- **Continuity of binary Tsallis entropy at the Shannon limit**: for every $p \in [0, 1]$,
$\lim_{q \to 1} h_q(p) = h(p)$. -/
theorem tendsto_binTsallisEntropy_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun q : ℝ ↦ binTsallisEntropy q p) (𝓝 1) (𝓝 (binShannonEntropy p)) := by
  simp_rw [binTsallisEntropy_eq_tsallisEntropy, binShannonEntropy_eq_finiteShannonEntropy]
  exact tendsto_tsallisEntropy_one (isProbDist_binVec hp0 hp1)

end BinaryEntropy

/-! ### 2. Binary bounds, integral representation, concavity, and derivative -/

section BinaryBounds

/-- For $q > 0$ and $p \in [0, 1]$, binary Tsallis entropy $h_q(p)$ is nonnegative. -/
theorem binTsallisEntropy_nonneg {q p : ℝ} (hq : 0 < q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binTsallisEntropy q p := by
  rw [binTsallisEntropy_eq_tsallisEntropy]
  exact tsallisEntropy_nonneg hq (isProbDist_binVec hp0 hp1)

/-- For $q > 0$ and $p \in [0, 1]$, binary Tsallis entropy attains its maximum at $p = 1/2$. -/
theorem binTsallisEntropy_le_half {q p : ℝ} (hq : 0 < q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binTsallisEntropy q p ≤ binTsallisEntropy q (1 / 2) := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rw [binTsallisEntropy_eq_tsallisEntropy, binTsallisEntropy_half hlt.ne]
    have hle := tsallisEntropy_le_uniform_of_lt_one hq hlt (isProbDist_binVec hp0 hp1)
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rw [hcard] at hle
    have heq : ((2 : ℝ) ^ (1 - q) - 1) / (1 - q) = (1 - (2 : ℝ) ^ (1 - q)) / (q - 1) := by
      have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hlt.ne.symm
      have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
      field_simp [h1, h2]; ring
    exact hle.trans_eq heq
  · rw [binTsallisEntropy_one, binTsallisEntropy_one, binShannonEntropy_half]
    exact Real.binEntropy_le_log_two
  · rw [binTsallisEntropy_eq_tsallisEntropy, binTsallisEntropy_half hgt.ne']
    have hle := tsallisEntropy_le_uniform_of_one_lt hgt (isProbDist_binVec hp0 hp1)
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rwa [hcard] at hle

private lemma two_rpow_lt_one_add {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (2 : ℝ) ^ y < 1 + y := by
  have hconv := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log 2))
    (Real.log_pos one_lt_two).ne (sub_pos.mpr hy1) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log two_pos] at hconv
  rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2) y]
  linarith

/-- For every $q > 0$ and $p \in [0, 1]$, binary Tsallis entropy satisfies $h_q(p) < 1$. -/
theorem binTsallisEntropy_lt_one {q p : ℝ} (hq : 0 < q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binTsallisEntropy q p < 1 := by
  refine (binTsallisEntropy_le_half hq hp0 hp1).trans_lt ?_
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rw [binTsallisEntropy_half hlt.ne]
    have h2 : (2 : ℝ) ^ (1 - q) < 1 + (1 - q) :=
      two_rpow_lt_one_add (sub_pos.mpr hlt) (by linarith)
    rw [show (1 - (2 : ℝ) ^ (1 - q)) / (q - 1) = ((2 : ℝ) ^ (1 - q) - 1) / (1 - q) by
      have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hlt.ne.symm
      have h2' : q - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
      field_simp [h1, h2']; ring]
    exact (div_lt_one (sub_pos.mpr hlt)).mpr (by linarith)
  · rw [binTsallisEntropy_one, binShannonEntropy_half, Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.add_one_lt_exp one_ne_zero]
  · rw [binTsallisEntropy_half hgt.ne', div_lt_one (sub_pos.mpr hgt)]
    rcases lt_or_ge q 2 with hq2 | hq2
    · set y : ℝ := q - 1
      have hy0 : 0 < y := sub_pos.mpr hgt
      have hy1 : y < 1 := by dsimp only [y]; linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ y := Real.rpow_pos_of_pos two_pos y
      have h2 : (2 : ℝ) ^ y < 1 + y := two_rpow_lt_one_add hy0 hy1
      have hmul : (2 : ℝ) ^ y * (1 - y) < (1 + y) * (1 - y) :=
        mul_lt_mul_of_pos_right h2 (sub_pos.mpr hy1)
      have hsq : (1 + y) * (1 - y) < 1 := by nlinarith [sq_pos_of_pos hy0]
      have hinv : 1 - y < (2 : ℝ) ^ (1 - q) := by
        rw [show (1 : ℝ) - q = -y by dsimp only [y]; ring, Real.rpow_neg (by norm_num)]
        rw [inv_eq_one_div, lt_div_iff₀ hpow_pos, mul_comm]
        linarith
      dsimp only [y] at hinv
      linarith
    · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - q) := Real.rpow_pos_of_pos two_pos _
      linarith

/-- For every $q > 0$ and $p \in [0, 1]$, binary Tsallis entropy satisfies $h_q(p) \le 1$. -/
theorem binTsallisEntropy_le_one {q p : ℝ} (hq : 0 < q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binTsallisEntropy q p ≤ 1 :=
  (binTsallisEntropy_lt_one hq hp0 hp1).le

private lemma mul_intervalIntegral_exp_eq {a : ℝ} (ha0 : 0 < a) (q : ℝ) :
    a * (∫ t in (0 : ℝ)..(-Real.log a), Real.exp (-t * (q - 1))) =
      if q = 1 then -(a * Real.log a) else (a - a ^ q) / (q - 1) := by
  by_cases hq : q = 1
  · subst hq
    simp only [↓reduceIte, sub_self, mul_zero, Real.exp_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
    ring
  · simp only [hq, ↓reduceIte]
    set c : ℝ := -(q - 1)
    have hc : c ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hq)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (-Real.log a),
        HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c) (Real.exp (-t * (q - 1))) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c)
          ((Real.exp (c * t) * c) / c) t :=
        hd1.exp.div_const c
      rw [mul_div_cancel_right₀ _ hc] at hd2
      simpa [c, show -t * (q - 1) = c * t by dsimp only [c]; ring] using hd2
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t * (q - 1))) MeasureTheory.volume
        0 (-Real.log a) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (-Real.log a)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Real.exp (c * -Real.log a) = a ^ (q - 1) := by
      rw [show c * -Real.log a = Real.log a * (q - 1) by dsimp only [c]; ring,
        ← Real.rpow_def_of_pos ha0 (q - 1)]
    rw [mul_zero, Real.exp_zero, hexp]
    have hapow : a * a ^ (q - 1) = a ^ q := by
      conv_lhs => lhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha0, add_sub_cancel]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    have hc' : c = -(q - 1) := rfl
    rw [hc']
    field_simp [hq1]
    linarith [hapow]

/-- **Laplace-integral representation of binary Tsallis entropy**: for every $p \in (0, 1)$ and
$q \in \mathbb{R}$,
$h_q(p) = p \int_0^{-\log p} e^{-t(q - 1)}\,dt + (1 - p) \int_0^{-\log(1 - p)} e^{-t(q - 1)}\,dt$.
-/
theorem binTsallisEntropy_eq_integral (q : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binTsallisEntropy q p =
      p * (∫ t in (0 : ℝ)..(-Real.log p), Real.exp (-t * (q - 1))) +
        (1 - p) * (∫ t in (0 : ℝ)..(-Real.log (1 - p)), Real.exp (-t * (q - 1))) := by
  rw [mul_intervalIntegral_exp_eq hp0 q, mul_intervalIntegral_exp_eq (sub_pos.mpr hp1) q]
  by_cases hq : q = 1
  · subst hq
    simp only [↓reduceIte, binTsallisEntropy_one, binShannonEntropy_def]
    ring
  · simp only [hq, ↓reduceIte, binTsallisEntropy_of_ne_one hq]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hq1]
    ring

private lemma mul_integral_exp_anti {a q₁ q₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hq : q₁ ≤ q₂) :
    a * (∫ t in (0 : ℝ)..(-Real.log a), Real.exp (-t * (q₂ - 1))) ≤
      a * (∫ t in (0 : ℝ)..(-Real.log a), Real.exp (-t * (q₁ - 1))) := by
  refine mul_le_mul_of_nonneg_left ?_ ha0.le
  have hlog : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha0.le ha1.le)
  refine intervalIntegral.integral_mono_on hlog
    (Continuous.intervalIntegrable (by fun_prop) 0 (-Real.log a))
    (Continuous.intervalIntegrable (by fun_prop) 0 (-Real.log a))
    fun t ht ↦ Real.exp_le_exp.mpr ?_
  have ht0 : 0 ≤ t := ht.1
  nlinarith

/-- **Order anti-monotonicity of binary Tsallis entropy**: for $0 < q_1 \le q_2$ and $p \in [0, 1]$,
$h_{q_2}(p) \le h_{q_1}(p)$. -/
theorem binTsallisEntropy_anti_order {q₁ q₂ p : ℝ} (hq1 : 0 < q₁) (hq : q₁ ≤ q₂)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binTsallisEntropy q₂ p ≤ binTsallisEntropy q₁ p := by
  have hq2 : 0 < q₂ := hq1.trans_le hq
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp [binTsallisEntropy_zero_right hq1, binTsallisEntropy_zero_right hq2]
  rcases hp1.eq_or_lt with rfl | hp1'
  · simp [binTsallisEntropy_one_right hq1, binTsallisEntropy_one_right hq2]
  rw [binTsallisEntropy_eq_integral q₂ hp0' hp1', binTsallisEntropy_eq_integral q₁ hp0' hp1']
  exact add_le_add (mul_integral_exp_anti hp0' hp1' hq)
    (mul_integral_exp_anti (sub_pos.mpr hp1') (sub_lt_self 1 hp0') hq)

/-- Strict quadratic lower bound $2p(1 - p) < h(p)$ for $p \in (0, 1)$. -/
theorem two_mul_self_mul_one_sub_lt_binShannonEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 * p * (1 - p) < binShannonEntropy p := by
  have h1 : Real.log p < p - 1 := Real.log_lt_sub_one_of_pos hp0 hp1.ne
  have h2 : Real.log (1 - p) < (1 - p) - 1 :=
    Real.log_lt_sub_one_of_pos (sub_pos.mpr hp1) (by linarith)
  have hp_log : p * Real.log p < p * (p - 1) := mul_lt_mul_of_pos_left h1 hp0
  have hq_log : (1 - p) * Real.log (1 - p) < (1 - p) * ((1 - p) - 1) :=
    mul_lt_mul_of_pos_left h2 (sub_pos.mpr hp1)
  rw [binShannonEntropy_def]
  linarith

/-- Quadratic lower bound $2p(1 - p) \le h(p)$ for $p \in [0, 1]$. -/
theorem two_mul_self_mul_one_sub_le_binShannonEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * p * (1 - p) ≤ binShannonEntropy p := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp
  rcases hp1.eq_or_lt with rfl | hp1'
  · simp
  exact (two_mul_self_mul_one_sub_lt_binShannonEntropy hp0' hp1').le

/-- **Strict concavity of binary Tsallis entropy**: for every $q > 0$, $p \mapsto h_q(p)$ is
strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_binTsallisEntropy {q : ℝ} (hq : 0 < q) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (binTsallisEntropy q) := by
  have hsc : StrictConcaveOn ℝ {ν : Fin 2 → ℝ | ∀ i, 0 ≤ ν i} (tsallisEntropy q) := by
    rcases lt_trichotomy q 1 with hlt | rfl | hgt
    · exact strictConcaveOn_tsallisEntropy_of_pos_lt_one hq hlt
    · rw [show (tsallisEntropy (1 : ℝ) : (Fin 2 → ℝ) → ℝ) = finiteShannonEntropy from
        funext tsallisEntropy_one]
      exact strictConcaveOn_finiteShannonEntropy
    · exact strictConcaveOn_tsallisEntropy_of_one_lt hgt
  refine ⟨convex_Icc 0 1, fun p₁ hp₁ p₂ hp₂ hne a b ha hb hab ↦ ?_⟩
  have hv1 : ![p₁, 1 - p₁] ∈ {ν : Fin 2 → ℝ | ∀ i, 0 ≤ ν i} := fun i ↦ by
    fin_cases i <;> simp [hp₁.1, sub_nonneg.mpr hp₁.2]
  have hv2 : ![p₂, 1 - p₂] ∈ {ν : Fin 2 → ℝ | ∀ i, 0 ≤ ν i} := fun i ↦ by
    fin_cases i <;> simp [hp₂.1, sub_nonneg.mpr hp₂.2]
  have hvne : ![p₁, 1 - p₁] ≠ ![p₂, 1 - p₂] := fun heq ↦
    hne (by simpa using congrFun heq 0)
  have hcomb : ![a * p₁ + b * p₂, 1 - (a * p₁ + b * p₂)] =
      a • ![p₁, 1 - p₁] + b • ![p₂, 1 - p₂] := by
    ext i
    fin_cases i
    · simp [smul_eq_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change 1 - (a * p₁ + b * p₂) = a * (1 - p₁) + b * (1 - p₂)
      linarith [hab]
  have hlt := hsc.2 hv1 hv2 hvne ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  rw [binTsallisEntropy_eq_tsallisEntropy, binTsallisEntropy_eq_tsallisEntropy,
    binTsallisEntropy_eq_tsallisEntropy, hcomb]
  exact hlt

/-- **Continuity of binary Tsallis entropy**: for every $q > 0$, $p \mapsto h_q(p)$ is continuous
on $[0, 1]$. -/
theorem continuousOn_binTsallisEntropy {q : ℝ} (hq : 0 < q) :
    ContinuousOn (binTsallisEntropy q) (Set.Icc (0 : ℝ) 1) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hfun : binTsallisEntropy 1 = Real.binEntropy :=
      funext binTsallisEntropy_one
    rw [hfun]
    exact Real.binEntropy_continuous.continuousOn
  · have hfun : binTsallisEntropy q =
        fun p : ℝ ↦ (1 - (p ^ q + (1 - p) ^ q)) / (q - 1) :=
      funext (binTsallisEntropy_of_ne_one hq1)
    rw [hfun]
    have hc1 : Continuous (fun p : ℝ ↦ p ^ q) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hq.le
    have hc2 : Continuous (fun p : ℝ ↦ (1 - p) ^ q) :=
      (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq.le
    exact ((continuous_const.sub (hc1.add hc2)).div_const (q - 1)).continuousOn

/-- **Derivative of binary Tsallis entropy**: for $q \ne 1$ and $p \in (0, 1)$,
$h_q'(p) = \frac{q((1 - p)^{q - 1} - p^{q - 1})}{q - 1}$. -/
theorem hasDerivAt_binTsallisEntropy {q p : ℝ} (hq : q ≠ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (binTsallisEntropy q)
      ((q * ((1 - p) ^ (q - 1) - p ^ (q - 1))) / (q - 1)) p := by
  have hfun : binTsallisEntropy q =
      fun x : ℝ ↦ (1 - (x ^ q + (1 - x) ^ q)) / (q - 1) :=
    funext (binTsallisEntropy_of_ne_one hq)
  rw [hfun]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * p ^ (q - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ q)
      (q * (1 - p) ^ (q - 1) * (-1)) p :=
    (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hp1).ne')).comp p hd_sub
  have hd_num : HasDerivAt (fun x : ℝ ↦ 1 - (x ^ q + (1 - x) ^ q))
      (0 - (q * p ^ (q - 1) + q * (1 - p) ^ (q - 1) * (-1))) p :=
    (hasDerivAt_const p (1 : ℝ)).fun_sub (hd1.fun_add hd2)
  have hdiv := hd_num.div_const (q - 1)
  convert hdiv using 1
  ring

end BinaryBounds

end InformationTheory
