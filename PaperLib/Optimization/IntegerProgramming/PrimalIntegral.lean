/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Primal Gap and Primal Integral Metrics for Optimization Heuristics

This module formalizes Berthold's primal gap $\gamma$, primal gap function $p(t)$, and primal
integral $P(T)$ for evaluating anytime optimization heuristics and integer programming solvers.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Optimization.IntegerProgramming.primalGap`: normalized relative distance $\gamma(u, v) \in
  [0, 1]$ between a reference/optimal objective value `u` and an incumbent objective value `v`.
- `Optimization.IntegerProgramming.primalGapFun`: time-indexed primal gap trajectory
  $p(t) \in [0, 1]$ taking value `1` before a feasible solution is found and `primalGap optVal v`
  once incumbent value `v` is available.
- `Optimization.IntegerProgramming.primalIntegral`: the Lebesgue interval integral
  $P(T) = \int_0^T p(t)\,dt$.
- `Optimization.IntegerProgramming.primalIntegralSum`: finite Riemann-step sum
  $\sum_{i=1}^{I} p(t_{i-1}) (t_i - t_{i-1})$ for piecewise-constant trajectories.
- `Optimization.IntegerProgramming.benchmarkPrimalIntegral`: average primal integral across a
  finite benchmark suite of instances.

## Main results

- `Optimization.IntegerProgramming.primalGap_self`,
  `Optimization.IntegerProgramming.primalGap_comm`,
  `Optimization.IntegerProgramming.primalGap_nonneg`,
  `Optimization.IntegerProgramming.primalGap_le_one`,
  `Optimization.IntegerProgramming.primalGap_eq_zero_iff`,
  `Optimization.IntegerProgramming.primalGap_mono_of_le`:
  symmetry, $[0, 1]$ bounds, zero characterization, and monotonicity above the optimum.
- `Optimization.IntegerProgramming.primalGapFun_nonneg`,
  `Optimization.IntegerProgramming.primalGapFun_le_one`,
  `Optimization.IntegerProgramming.primalGapFun_antitone_of_improving`:
  $[0, 1]$ bounds and antitonicity of the primal gap trajectory for improving incumbents.
- `Optimization.IntegerProgramming.primalIntegral_eq_sum`,
  `Optimization.IntegerProgramming.primalIntegral_nonneg_and_le`:
  exact step-sum evaluation for piecewise-constant trajectories and $0 \le P(T) \le T$ bound.
- `Optimization.IntegerProgramming.benchmarkPrimalIntegral_mono`:
  monotonicity of the benchmark primal integral under pointwise trajectory dominance.

## References

- T. Berthold, "Measuring the impact of primal heuristics", *Operations Research Letters* **41**
  (2013), no. 6.
* Peng Lin, Shaowei Cai, Mengchuan Zou, Jinkun Lin, *New Characterizations and Efficient Local
  Search for General Integer Linear Programming*, arXiv:2305.00188 (2023) (source licensed under
  CC BY 4.0).

## Tags

primal gap, primal integral, anytime optimization, integer programming, heuristic evaluation
-/

public section

namespace Optimization.IntegerProgramming

/-! ### Primal gap -/

/-- The primal gap $\gamma(u, v) \in [0, 1]$ between a reference/optimal objective value `u` and
an incumbent objective value `v`: `0` when `u = v = 0`, `1` when `u * v < 0`, and
`|u - v| / max |u| |v|` otherwise. -/
@[expose]
noncomputable def primalGap (optVal val : ℝ) : ℝ :=
  if optVal = 0 ∧ val = 0 then 0
  else if optVal * val < 0 then 1
  else |optVal - val| / max |optVal| |val|

/-- Definitional equality for `primalGap`. -/
lemma primalGap_def (optVal val : ℝ) :
    primalGap optVal val =
      if optVal = 0 ∧ val = 0 then 0
      else if optVal * val < 0 then 1
      else |optVal - val| / max |optVal| |val| :=
  rfl

private lemma max_abs_pos_of_not_both_zero {u v : ℝ} (h : ¬ (u = 0 ∧ v = 0)) :
    0 < max |u| |v| := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv ↦ h ⟨hu, hv⟩
    exact lt_of_lt_of_le (abs_pos.mpr hv) (le_max_right _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr hu) (le_max_left _ _)

private lemma primalGap_of_neg_of_neg {u v : ℝ} (hu : u < 0) (hv : v < 0) :
    primalGap u v = |u - v| / max (-u) (-v) := by
  have hne : ¬ (u = 0 ∧ v = 0) := fun h ↦ hu.ne h.1
  have hmul : ¬ u * v < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hu.le hv.le)
  simp only [primalGap_def, hne, hmul, ↓reduceIte]
  rw [abs_of_neg hu, abs_of_neg hv]

private lemma primalGap_of_pos_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    primalGap u v = |u - v| / max u v := by
  have hne : ¬ (u = 0 ∧ v = 0) := fun h ↦ hu.ne' h.1
  have hmul : ¬ u * v < 0 := not_lt.mpr (mul_nonneg hu.le hv.le)
  simp only [primalGap_def, hne, hmul, ↓reduceIte]
  rw [abs_of_pos hu, abs_of_pos hv]

/-- The primal gap between equal objective values is `0`. -/
@[simp]
lemma primalGap_self (v : ℝ) : primalGap v v = 0 := by
  rw [primalGap_def]
  by_cases h0 : v = 0
  · subst h0; simp
  · have hmul : ¬ v * v < 0 := not_lt.mpr (mul_self_nonneg v)
    simp [h0, hmul]

/-- The primal gap is symmetric in its two arguments. -/
lemma primalGap_comm (u v : ℝ) : primalGap u v = primalGap v u := by
  simp only [primalGap_def, and_comm, mul_comm u v, abs_sub_comm u v, max_comm |u| |v|]

/-- The primal gap is `1` whenever the two objective values have opposite signs. -/
lemma primalGap_of_mul_neg {u v : ℝ} (h : u * v < 0) : primalGap u v = 1 := by
  have hne : ¬ (u = 0 ∧ v = 0) := by
    rintro ⟨rfl, rfl⟩
    simp at h
  simp [primalGap_def, hne, h]

/-- The primal gap between `0` and any nonzero objective value is `1`. -/
lemma primalGap_zero_left {v : ℝ} (hv : v ≠ 0) : primalGap 0 v = 1 := by
  simp [primalGap_def, hv]

/-- The primal gap between any nonzero objective value and `0` is `1`. -/
lemma primalGap_zero_right {u : ℝ} (hu : u ≠ 0) : primalGap u 0 = 1 := by
  rw [primalGap_comm, primalGap_zero_left hu]

/-- The primal gap is always nonnegative. -/
lemma primalGap_nonneg (u v : ℝ) : 0 ≤ primalGap u v := by
  rw [primalGap_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · positivity

/-- The primal gap never exceeds `1`. -/
theorem primalGap_le_one (u v : ℝ) : primalGap u v ≤ 1 := by
  rw [primalGap_def]
  split_ifs with h0 hneg
  · exact zero_le_one
  · exact le_rfl
  · push Not at hneg
    rw [div_le_one (max_abs_pos_of_not_both_zero h0)]
    rcases mul_nonneg_iff.mp hneg with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [abs_of_nonneg hu, abs_of_nonneg hv]
      exact abs_le.mpr
        ⟨by linarith [le_max_left u v, le_max_right u v],
          by linarith [le_max_left u v, le_max_right u v]⟩
    · rw [abs_of_nonpos hu, abs_of_nonpos hv]
      exact abs_le.mpr
        ⟨by linarith [le_max_left (-u) (-v), le_max_right (-u) (-v)],
          by linarith [le_max_left (-u) (-v), le_max_right (-u) (-v)]⟩

/-- The primal gap vanishes if and only if the two objective values are equal. -/
theorem primalGap_eq_zero_iff (u v : ℝ) : primalGap u v = 0 ↔ u = v := by
  constructor
  · intro h
    rw [primalGap_def] at h
    split_ifs at h with h0 hneg
    · exact h0.1.trans h0.2.symm
    · exact absurd h one_ne_zero
    · have hpos := max_abs_pos_of_not_both_zero h0
      have hnum : |u - v| = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hpos)
      exact sub_eq_zero.mp (abs_eq_zero.mp hnum)
  · rintro rfl
    exact primalGap_self u

/-- Monotonicity of the primal gap with respect to incumbent objective value: whenever
`optVal ≤ v₁ ≤ v₂`, a worse (larger) objective value has a weakly larger primal gap. -/
theorem primalGap_mono_of_le {optVal v₁ v₂ : ℝ} (h1 : optVal ≤ v₁) (h2 : v₁ ≤ v₂) :
    primalGap optVal v₁ ≤ primalGap optVal v₂ := by
  by_cases hopt : optVal < 0
  · by_cases hv2 : 0 ≤ v₂
    · have hgap2 : primalGap optVal v₂ = 1 := by
        rcases eq_or_lt_of_le hv2 with rfl | hv2pos
        · exact primalGap_zero_right (ne_of_lt hopt)
        · exact primalGap_of_mul_neg (mul_neg_of_neg_of_pos hopt hv2pos)
      rw [hgap2]
      exact primalGap_le_one optVal v₁
    · push Not at hv2
      have hv1 : v₁ < 0 := lt_of_le_of_lt h2 hv2
      rw [primalGap_of_neg_of_neg hopt hv1, primalGap_of_neg_of_neg hopt hv2,
        abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)),
        max_eq_left (by linarith), max_eq_left (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · push Not at hopt
    rcases eq_or_lt_of_le hopt with rfl | hoptpos
    · rcases eq_or_lt_of_le h1 with rfl | hv1pos
      · rw [primalGap_self]
        exact primalGap_nonneg 0 v₂
      · have hv2pos : 0 < v₂ := lt_of_lt_of_le hv1pos h2
        rw [primalGap_zero_left (ne_of_gt hv1pos), primalGap_zero_left (ne_of_gt hv2pos)]
    · have hv1pos : 0 < v₁ := lt_of_lt_of_le hoptpos h1
      have hv2pos : 0 < v₂ := lt_of_lt_of_le hv1pos h2
      rw [primalGap_of_pos_of_pos hoptpos hv1pos, primalGap_of_pos_of_pos hoptpos hv2pos,
        abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)),
        max_eq_right h1, max_eq_right (h1.trans h2), div_le_div_iff₀ hv1pos hv2pos]
      nlinarith

/-! ### Primal gap function -/

/-- The primal gap function $p(t) \in [0, 1]$ for an optimization trajectory
`bestObj : ℝ → Option ℝ` reporting `none` before a feasible solution is found and `some v` for the
best-found objective value `v` at time `t`. -/
@[expose]
noncomputable def primalGapFun (optVal : ℝ) (bestObj : ℝ → Option ℝ) (t : ℝ) : ℝ :=
  match bestObj t with
  | none => 1
  | some v => primalGap optVal v

/-- Definitional equality for `primalGapFun`. -/
lemma primalGapFun_def (optVal : ℝ) (bestObj : ℝ → Option ℝ) (t : ℝ) :
    primalGapFun optVal bestObj t =
      match bestObj t with
      | none => 1
      | some v => primalGap optVal v :=
  rfl

/-- Before any feasible solution is found, `primalGapFun` equals `1`. -/
@[simp]
lemma primalGapFun_of_none (optVal : ℝ) (bestObj : ℝ → Option ℝ) {t : ℝ}
    (ht : bestObj t = none) :
    primalGapFun optVal bestObj t = 1 := by
  simp [primalGapFun, ht]

/-- Once a feasible solution with objective value `v` is known, `primalGapFun` equals
`primalGap optVal v`. -/
@[simp]
lemma primalGapFun_of_some (optVal : ℝ) (bestObj : ℝ → Option ℝ) {t : ℝ} {v : ℝ}
    (ht : bestObj t = some v) :
    primalGapFun optVal bestObj t = primalGap optVal v := by
  simp [primalGapFun, ht]

/-- The primal gap function is always nonnegative. -/
lemma primalGapFun_nonneg (optVal : ℝ) (bestObj : ℝ → Option ℝ) (t : ℝ) :
    0 ≤ primalGapFun optVal bestObj t := by
  rw [primalGapFun_def]
  cases bestObj t with
  | none => exact zero_le_one
  | some v => exact primalGap_nonneg optVal v

/-- The primal gap function never exceeds `1`. -/
lemma primalGapFun_le_one (optVal : ℝ) (bestObj : ℝ → Option ℝ) (t : ℝ) :
    primalGapFun optVal bestObj t ≤ 1 := by
  rw [primalGapFun_def]
  cases bestObj t with
  | none => exact le_rfl
  | some v => exact primalGap_le_one optVal v

/-- If the best-found feasible objective value improves monotonically over time (once found, stays
found with weakly decreasing values bounded below by `optVal`), then `primalGapFun` is antitone. -/
theorem primalGapFun_antitone_of_improving (optVal : ℝ) (bestObj : ℝ → Option ℝ)
    (hbound : ∀ t v, bestObj t = some v → optVal ≤ v)
    (himpr : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → ∀ v₁, bestObj t₁ = some v₁ →
      ∃ v₂, bestObj t₂ = some v₂ ∧ v₂ ≤ v₁) :
    Antitone (primalGapFun optVal bestObj) := by
  intro t₁ t₂ ht
  cases h1 : bestObj t₁ with
  | none =>
    rw [primalGapFun_of_none optVal bestObj h1]
    exact primalGapFun_le_one optVal bestObj t₂
  | some v₁ =>
    rcases himpr ht v₁ h1 with ⟨v₂, h2, hle⟩
    rw [primalGapFun_of_some optVal bestObj h1, primalGapFun_of_some optVal bestObj h2]
    exact primalGap_mono_of_le (hbound t₂ v₂ h2) hle

/-! ### Primal integral and benchmark average -/

/-- The primal integral $P(T) = \int_0^T p(t)\,dt$ of a primal gap function `p : ℝ → ℝ` over
$[0, T]$. -/
@[expose]
noncomputable def primalIntegral (p : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, p t

/-- Definitional equality for `primalIntegral`. -/
lemma primalIntegral_def (p : ℝ → ℝ) (T : ℝ) :
    primalIntegral p T = ∫ t in (0 : ℝ)..T, p t :=
  rfl

/-- The finite Riemann-step sum $\sum_{i=1}^{I} p(t_{i-1}) (t_i - t_{i-1})$ associated to
incumbent-update timestamps `t : Fin (I + 1) → ℝ`. -/
@[expose]
def primalIntegralSum {I : ℕ} (t : Fin (I + 1) → ℝ) (p : ℝ → ℝ) : ℝ :=
  ∑ i : Fin I, p (t i.castSucc) * (t i.succ - t i.castSucc)

/-- Definitional equality for `primalIntegralSum`. -/
lemma primalIntegralSum_def {I : ℕ} (t : Fin (I + 1) → ℝ) (p : ℝ → ℝ) :
    primalIntegralSum t p = ∑ i : Fin I, p (t i.castSucc) * (t i.succ - t i.castSucc) :=
  rfl

private lemma intervalIntegrable_and_integral_piece {a b : ℝ} {p : ℝ → ℝ}
    (hle : a ≤ b) (hconst : ∀ s ∈ Set.Ico a b, p s = p a) :
    IntervalIntegrable p MeasureTheory.volume a b ∧ (∫ s in a..b, p s) = p a * (b - a) := by
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc a b → p s = p a := by
    rw [Set.uIoc_of_le hle]
    have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ b := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with s hs hmem
    exact hconst s ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩
  have hint : IntervalIntegrable p MeasureTheory.volume a b :=
    (intervalIntegrable_const (c := p a)).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (hae.mono fun s hs hmem ↦ (hs hmem).symm))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- Exact evaluation of the primal integral $P(T)$ for a piecewise-constant primal gap function
with update times `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_I = T`:
$\int_0^T p(t)\,dt = \sum_{i=1}^{I} p(t_{i-1}) (t_i - t_{i-1})$. -/
theorem primalIntegral_eq_sum {I : ℕ} {T : ℝ} {t : Fin (I + 1) → ℝ} {p : ℝ → ℝ}
    (ht0 : t 0 = 0) (htI : t (Fin.last I) = T) (hmono : Monotone t)
    (hconst : ∀ i : Fin I, ∀ s ∈ Set.Ico (t i.castSucc) (t i.succ), p s = p (t i.castSucc)) :
    primalIntegral p T = primalIntegralSum t p := by
  have hint_piece : ∀ i : Fin I,
      IntervalIntegrable p MeasureTheory.volume (t i.castSucc) (t i.succ) ∧
        (∫ s in t i.castSucc..t i.succ, p s) = p (t i.castSucc) * (t i.succ - t i.castSucc) :=
    fun i ↦ intervalIntegrable_and_integral_piece (hmono (Fin.castSucc_le_succ i)) (hconst i)
  rw [primalIntegral_def, ← ht0, ← htI, primalIntegralSum_def]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (a := fun k : ℕ ↦ if hk : k ≤ I then t ⟨k, Nat.lt_succ_of_le hk⟩ else T)
    (n := I) (f := p)
    (fun k hk ↦ by
      have hk1 : k ≤ I := Nat.le_of_lt hk
      have hk2 : k + 1 ≤ I := hk
      simp only [hk1, hk2, ↓reduceDIte]
      exact (hint_piece ⟨k, hk⟩).1)
  simp only [Nat.zero_le, le_refl, ↓reduceDIte] at hsum
  have h0eq : (⟨0, Nat.lt_succ_of_le (Nat.zero_le I)⟩ : Fin (I + 1)) = 0 := rfl
  have hIeq : (⟨I, Nat.lt_succ_of_le (le_refl I)⟩ : Fin (I + 1)) = Fin.last I := rfl
  rw [h0eq, hIeq] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi1 : i.val ≤ I := Nat.le_of_lt i.isLt
  have hi2 : i.val + 1 ≤ I := i.isLt
  simp only [hi1, hi2, ↓reduceDIte]
  exact (hint_piece i).2

/-- For a nonnegative primal gap function bounded by `1` on `[0, T]` with `0 ≤ T`, the primal
integral satisfies `0 ≤ P(T) ≤ T`. -/
theorem primalIntegral_nonneg_and_le {p : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable p MeasureTheory.volume 0 T)
    (hp0 : ∀ s ∈ Set.Icc 0 T, 0 ≤ p s) (hp1 : ∀ s ∈ Set.Icc 0 T, p s ≤ 1) :
    0 ≤ primalIntegral p T ∧ primalIntegral p T ≤ T := by
  rw [primalIntegral_def]
  constructor
  · exact intervalIntegral.integral_nonneg hT hp0
  · have hle := intervalIntegral.integral_mono_on hT hint intervalIntegrable_const hp1
    simpa using hle

/-- Average primal integral across a finite benchmark set `S : Finset ι` of instances with
per-instance primal gap trajectory `p : ι → ℝ → ℝ` over horizon `[0, T]` (returning `0` if `S`
is empty). -/
@[expose]
noncomputable def benchmarkPrimalIntegral {ι : Type*} (S : Finset ι)
    (p : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  (∑ k ∈ S, primalIntegral (p k) T) / (S.card : ℝ)

/-- Definitional equality for `benchmarkPrimalIntegral`. -/
lemma benchmarkPrimalIntegral_def {ι : Type*} (S : Finset ι)
    (p : ι → ℝ → ℝ) (T : ℝ) :
    benchmarkPrimalIntegral S p T = (∑ k ∈ S, primalIntegral (p k) T) / (S.card : ℝ) :=
  rfl

/-- If one solver achieves a pointwise weakly smaller primal gap on `[0, T]` than another solver
across every instance in `S` (with both trajectories integrable on `[0, T]`), then its benchmark
primal integral is weakly smaller. -/
theorem benchmarkPrimalIntegral_mono {ι : Type*} {S : Finset ι}
    {p₁ p₂ : ι → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint₁ : ∀ k ∈ S, IntervalIntegrable (p₁ k) MeasureTheory.volume 0 T)
    (hint₂ : ∀ k ∈ S, IntervalIntegrable (p₂ k) MeasureTheory.volume 0 T)
    (hle : ∀ k ∈ S, ∀ s ∈ Set.Icc 0 T, p₁ k s ≤ p₂ k s) :
    benchmarkPrimalIntegral S p₁ T ≤ benchmarkPrimalIntegral S p₂ T := by
  rw [benchmarkPrimalIntegral_def, benchmarkPrimalIntegral_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg S.card)
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact intervalIntegral.integral_mono_on hT (hint₁ k hk) (hint₂ k hk) (hle k hk)

end Optimization.IntegerProgramming
