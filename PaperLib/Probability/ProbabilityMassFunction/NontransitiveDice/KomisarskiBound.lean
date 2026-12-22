/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.NontransitiveDice.Defs

import PaperLib.NumberTheory.AlgebraicIntegers.TrigonometricLehmer

/-!
# The Bogdanov–Komisarski Upper Bound and Niven Rationality Classification

This module formalizes the exact trigonometric upper bound
`komisarskiBound n = 1 - 1 / (4 * Real.cos (Real.pi / (n + 2)) ^ 2)` on the minimum cyclic pairwise
winning probability of an `n`-tuple of independent discrete random variables (`3 ≤ n`), together
with its special values, strict monotonicity, Niven rationality characterization, and complete
proof under standard Lean axioms over arbitrary linearly ordered types:

1. **Special Values, Monotonicity, and Niven Rationality**: closed-form evaluations at
   `n = 1, 2, 3, 4` (`0`, `1 / 2`, `(-1 + √5) / 2`, `2 / 3`), strict monotonicity for `1 ≤ m < n`,
   the range `(1 / 2, 3 / 4)` for `3 ≤ n`, and the rationality classification
   `komisarskiBound_mem_range_ratCast_iff`: among all `3 ≤ n`, `komisarskiBound n` is rational if
   and only if `n = 4`.
2. **Trigonometric Chain Inequalities**: the algebraic chain inequality
   `exists_chain_le_komisarskiBound` showing that for any `u : Fin (r + 1) → ℝ` with values in
   `[0, 1]`, at least one of `1 - u 0`, `1 - (1 - u j.castSucc) * u j.succ`, and `u (Fin.last r)`
   is at most `komisarskiBound (r + 2)`, alongside its cyclic variant for a doubly-constrained
   edge.
3. **Monotone-Antitone Two-Point Pareto Reduction and the Bogdanov–Komisarski Theorem**:
   simultaneous two-point convex-combination domination `exists_twoPoint_pareto_le` for any monotone
   function `f` and antitone function `g` on a finite set, reduction of finite-support `PMF α`
   tuples to two-point distributions, minimal disjoint-interval / cycle-arc analysis, and extension
   to arbitrary `A : Fin n → PMF α` (`exists_pmfWinProb_le_komisarskiBound`,
   `IsBalancedPMFTuple.tupleWinProb_le_komisarskiBound`,
   `IsBalancedDice.diceWinProb_le_komisarskiBound`).

## Main declarations

* `PaperLib.ProbabilityTheory.komisarskiBound`,
  `PaperLib.ProbabilityTheory.komisarskiBound_one`,
  `PaperLib.ProbabilityTheory.komisarskiBound_two`,
  `PaperLib.ProbabilityTheory.komisarskiBound_three`,
  `PaperLib.ProbabilityTheory.komisarskiBound_four`,
  `PaperLib.ProbabilityTheory.komisarskiBound_lt_komisarskiBound`,
  `PaperLib.ProbabilityTheory.komisarskiBound_le_komisarskiBound`,
  `PaperLib.ProbabilityTheory.half_lt_komisarskiBound`,
  `PaperLib.ProbabilityTheory.komisarskiBound_lt_three_quarters`,
  `PaperLib.ProbabilityTheory.komisarskiBound_mem_range_ratCast_iff`: closed forms, strict
  monotonicity, bounds, and Niven rationality classification of `komisarskiBound`.
* `PaperLib.ProbabilityTheory.exists_chain_le_komisarskiBound`,
  `PaperLib.ProbabilityTheory.exists_twoPoint_pareto_le`: chain algebraic inequality and
  monotone-antitone two-point Pareto reduction.
* `PaperLib.ProbabilityTheory.exists_pmfWinProb_le_komisarskiBound`,
  `PaperLib.ProbabilityTheory.IsBalancedPMFTuple.tupleWinProb_le_komisarskiBound`,
  `PaperLib.ProbabilityTheory.IsBalancedDice.diceWinProb_le_komisarskiBound`: the
  Bogdanov–Komisarski upper bound theorem for `PMF α` tuples and `UniformDie α` tuples over any
  `[LinearOrder α]`.

## References

* Joshua Rooney, *Winning Probabilities of Balanced and Nontransitive n-tuples of Dice*,
  arXiv:2505.21950 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Special Values, Monotonicity, and Niven Rationality of `komisarskiBound` -/

section KomisarskiValuesAndNiven

/-- The Bogdanov–Komisarski upper bound `1 - 1 / (4 cos²(π / (n + 2)))` on the cyclic winning
probability of a balanced `n`-tuple of independent random variables. -/
@[expose] noncomputable def komisarskiBound (n : ℕ) : ℝ :=
  1 - 1 / (4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.komisarskiBound`. -/
theorem komisarskiBound_def (n : ℕ) :
    komisarskiBound n = 1 - 1 / (4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2) :=
  rfl

private lemma angle_pos (n : ℕ) : 0 < Real.pi / ((n : ℝ) + 2) := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact div_pos Real.pi_pos hden

private lemma angle_le_pi_div_three {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / ((n : ℝ) + 2) ≤ Real.pi / 3 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hn 2
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'

private lemma cos_angle_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [Real.pi_pos, angle_pos n]
  · calc
      Real.pi / ((n : ℝ) + 2) ≤ Real.pi / 3 := angle_le_pi_div_three hn
      _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- Closed-form value `komisarskiBound 1 = 0`. -/
@[simp, grind =]
theorem komisarskiBound_one : komisarskiBound 1 = 0 := by
  rw [komisarskiBound_def, show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num, Real.cos_pi_div_three]
  norm_num

/-- Closed-form value `komisarskiBound 2 = 1 / 2`. -/
@[simp, grind =]
theorem komisarskiBound_two : komisarskiBound 2 = 1 / 2 := by
  rw [komisarskiBound_def, show ((2 : ℕ) : ℝ) + 2 = 4 by norm_num, Real.cos_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Closed-form value `komisarskiBound 3 = (-1 + √5) / 2` (the reciprocal golden ratio `φ⁻¹`). -/
theorem komisarskiBound_three : komisarskiBound 3 = (-1 + Real.sqrt 5) / 2 := by
  rw [komisarskiBound_def, show ((3 : ℕ) : ℝ) + 2 = 5 by norm_num, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden_pos : 0 < 4 * ((1 + Real.sqrt 5) / 4) ^ 2 := by positivity
  field_simp [hden_pos.ne']
  nlinarith [hsq]

/-- Closed-form value `komisarskiBound 4 = 2 / 3`. -/
@[simp, grind =]
theorem komisarskiBound_four : komisarskiBound 4 = 2 / 3 := by
  rw [komisarskiBound_def, show ((4 : ℕ) : ℝ) + 2 = 6 by norm_num, Real.cos_pi_div_six, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Strict monotonicity of `komisarskiBound` on `1 ≤ m < n`. -/
theorem komisarskiBound_lt_komisarskiBound {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    komisarskiBound m < komisarskiBound n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt_den : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
  have hangle_lt : Real.pi / ((n : ℝ) + 2) < Real.pi / ((m : ℝ) + 2) :=
    div_lt_div_of_pos_left Real.pi_pos hm_pos hlt_den
  have hmem_n : Real.pi / ((n : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨(angle_pos n).le, (angle_le_pi_div_three (hm.trans hmn.le)).trans (by linarith [Real.pi_pos])⟩
  have hmem_m : Real.pi / ((m : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨(angle_pos m).le, (angle_le_pi_div_three hm).trans (by linarith [Real.pi_pos])⟩
  have hcos_lt : Real.cos (Real.pi / ((m : ℝ) + 2)) < Real.cos (Real.pi / ((n : ℝ) + 2)) :=
    Real.strictAntiOn_cos hmem_n hmem_m hangle_lt
  have hcos_m_pos : 0 < Real.cos (Real.pi / ((m : ℝ) + 2)) := cos_angle_pos hm
  have hsq_lt :
      4 * Real.cos (Real.pi / ((m : ℝ) + 2)) ^ 2 < 4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 := by
    nlinarith
  have hdiv_lt :
      1 / (4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2) <
        1 / (4 * Real.cos (Real.pi / ((m : ℝ) + 2)) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hsq_lt
  rw [komisarskiBound_def, komisarskiBound_def]
  linarith

/-- Monotonicity of `komisarskiBound` on `1 ≤ m ≤ n`. -/
theorem komisarskiBound_le_komisarskiBound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    komisarskiBound m ≤ komisarskiBound n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (komisarskiBound_lt_komisarskiBound hm hlt).le

/-- Nonnegativity of `komisarskiBound n` for `1 ≤ n`. -/
theorem komisarskiBound_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ komisarskiBound n := by
  simpa using komisarskiBound_le_komisarskiBound (le_refl 1) hn

/-- For every `3 ≤ n`, `1 / 2 < komisarskiBound n`. -/
theorem half_lt_komisarskiBound {n : ℕ} (hn : 3 ≤ n) : (1 / 2 : ℝ) < komisarskiBound n := by
  simpa using komisarskiBound_lt_komisarskiBound (by omega : 1 ≤ 2) (by omega : 2 < n)

/-- For every `1 ≤ n`, `komisarskiBound n < 3 / 4`. -/
theorem komisarskiBound_lt_three_quarters {n : ℕ} (hn : 1 ≤ n) : komisarskiBound n < 3 / 4 := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hmem : Real.pi / ((n : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨(angle_pos n).le, (angle_le_pi_div_three hn).trans (by linarith [Real.pi_pos])⟩
  have hcos_lt_one : Real.cos (Real.pi / ((n : ℝ) + 2)) < 1 := by
    simpa using Real.strictAntiOn_cos hmem0 hmem (angle_pos n)
  have hcos_pos : 0 < Real.cos (Real.pi / ((n : ℝ) + 2)) := cos_angle_pos hn
  have hsq_lt_four : 4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 < 4 := by nlinarith
  have hdiv_gt : (1 / 4 : ℝ) < 1 / (4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hsq_lt_four
  rw [komisarskiBound_def]
  linarith

/-- **Niven Rationality Classification for `komisarskiBound`**: among all integers `3 ≤ n`, the
bound `komisarskiBound n` is rational if and only if `n = 4` (where `komisarskiBound 4 = 2 / 3`). -/
theorem komisarskiBound_mem_range_ratCast_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ q : ℚ, komisarskiBound n = q) ↔ n = 4 := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra hne4
    have hgt_half : (1 / 2 : ℝ) < (q : ℝ) := hq ▸ half_lt_komisarskiBound hn
    have hlt_34 : (q : ℝ) < 3 / 4 := hq ▸ komisarskiBound_lt_three_quarters (by omega)
    have h1_sub_ne : (1 - q : ℚ) ≠ 0 := by
      intro hzero
      have hreal : (1 : ℝ) - (q : ℝ) = 0 := by exact_mod_cast hzero
      linarith
    have h4cos_eq : 4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 = (((1 - q)⁻¹ : ℚ) : ℝ) := by
      have hsub : 1 / (4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2) = 1 - (q : ℝ) := by
        rw [komisarskiBound_def] at hq
        linarith
      have hc_ne : Real.cos (Real.pi / ((n : ℝ) + 2)) ≠ 0 := (cos_angle_pos (by omega)).ne'
      rw [Rat.cast_inv, Rat.cast_sub, Rat.cast_one]
      have hmul : (1 - (q : ℝ)) * (4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2) = 1 := by
        rw [← hsub]
        field_simp [hc_ne]
      exact eq_inv_of_mul_eq_one_right hmul
    let θ : ℝ := 2 * (Real.pi / ((n : ℝ) + 2))
    have hθ_rat : θ.IsRationalPiMultiple := by
      refine ⟨2 / ((n : ℚ) + 2), ?_⟩
      dsimp [θ]
      push_cast
      ring
    have hcos_θ_eq : Real.cos θ = ((((1 - q)⁻¹ / 2 - 1 : ℚ)) : ℝ) := by
      have h2 : Real.cos θ = 2 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 - 1 :=
        Real.cos_two_mul (Real.pi / ((n : ℝ) + 2))
      rw [h2]
      push_cast at h4cos_eq ⊢
      linarith
    have hniven := hθ_rat.cos_mem_of_exists_rat ⟨(1 - q)⁻¹ / 2 - 1, hcos_θ_eq⟩
    rcases lt_trichotomy n 4 with hn3 | rfl | hn5
    · have hn_eq3 : n = 3 := by omega
      subst hn_eq3
      have hθ_gt : Real.pi / 3 < θ := by dsimp [θ]; linarith [Real.pi_pos]
      have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
      have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos_lt : Real.cos θ < 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_Icc hθ_gt
      have hcos_gt : 0 < Real.cos θ := by
        rw [← Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos hθ_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_lt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hniven
      rcases hniven with h | h | h | h | h <;> linarith
    · exact (hne4 rfl).elim
    · have hn5' : (7 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 7 ≤ n + 2)
      have hθ_pos : 0 < θ := by dsimp [θ]; positivity
      have hθ_lt : θ < Real.pi / 3 := by
        dsimp [θ]
        rw [show 2 * (Real.pi / ((n : ℝ) + 2)) = (2 * Real.pi) / ((n : ℝ) + 2) by ring]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      have hcos_gt : 1 / 2 < Real.cos θ := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos hθ_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_lt
      have hcos_lt : Real.cos θ < 1 := by
        simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hθ_Icc hθ_pos
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hniven
      rcases hniven with h | h | h | h | h <;> linarith
  · rintro rfl
    exact ⟨2 / 3, by simp⟩

end KomisarskiValuesAndNiven

/-! ### Step A: Parameterized Chebyshev-Sine Recurrence and Chain Inequalities -/

section ChainInequalities

private lemma two_mul_cos_mul_sin_sub_sin (θ x : ℝ) :
    2 * Real.cos θ * Real.sin (x + θ) - Real.sin x = Real.sin (x + 2 * θ) := by
  calc
    2 * Real.cos θ * Real.sin (x + θ) - Real.sin x
        = 2 * Real.cos θ * Real.sin (x + θ) - Real.sin ((x + θ) - θ) := by congr 2; ring
    _ = 2 * Real.cos θ * Real.sin (x + θ) -
          (Real.sin (x + θ) * Real.cos θ - Real.cos (x + θ) * Real.sin θ) := by rw [Real.sin_sub]
    _ = Real.sin (x + θ) * Real.cos θ + Real.cos (x + θ) * Real.sin θ := by ring
    _ = Real.sin ((x + θ) + θ) := (Real.sin_add (x + θ) θ).symm
    _ = Real.sin (x + 2 * θ) := by congr 1; ring

private lemma sin_mul_pi_div_pos {M k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < M) :
    0 < Real.sin ((k : ℝ) * (Real.pi / (M : ℝ))) := by
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hk₂)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hk_lt : (k : ℝ) < (M : ℝ) := by exact_mod_cast hk₂
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos (div_pos Real.pi_pos hM)) ?_
  calc
    (k : ℝ) * (Real.pi / (M : ℝ)) < (M : ℝ) * (Real.pi / (M : ℝ)) :=
      mul_lt_mul_of_pos_right hk_lt (div_pos Real.pi_pos hM)
    _ = Real.pi := mul_div_cancel₀ Real.pi hM.ne'

private noncomputable def chebyshevSineSeq (θ α β : ℝ) (k : ℕ) : ℝ :=
  α * Real.sin (((k : ℝ) + 1) * θ) + β * Real.sin ((k : ℝ) * θ)

private lemma chebyshevSineSeq_rec (θ α β : ℝ) (k : ℕ) :
    2 * Real.cos θ * chebyshevSineSeq θ α β (k + 1) - chebyshevSineSeq θ α β k =
      chebyshevSineSeq θ α β (k + 2) := by
  dsimp [chebyshevSineSeq]
  have h₁ := two_mul_cos_mul_sin_sub_sin θ (((k : ℝ) + 1) * θ)
  have h₂ := two_mul_cos_mul_sin_sub_sin θ ((k : ℝ) * θ)
  push_cast
  have h₁' : 2 * Real.cos θ * Real.sin (((k : ℝ) + 1 + 1) * θ) - Real.sin (((k : ℝ) + 1) * θ) =
      Real.sin (((k : ℝ) + 2 + 1) * θ) := by
    rwa [show ((k : ℝ) + 1 + 1) * θ = ((k : ℝ) + 1) * θ + θ by ring,
      show ((k : ℝ) + 2 + 1) * θ = ((k : ℝ) + 1) * θ + 2 * θ by ring]
  have h₂' : 2 * Real.cos θ * Real.sin (((k : ℝ) + 1) * θ) - Real.sin ((k : ℝ) * θ) =
      Real.sin (((k : ℝ) + 2) * θ) := by
    rwa [show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring,
      show ((k : ℝ) + 2) * θ = (k : ℝ) * θ + 2 * θ by ring]
  rw [← h₁', ← h₂']
  ring

private lemma chebyshevRatio_step {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} {k : ℕ}
    (hS₁ : 0 < chebyshevSineSeq (Real.pi / ((n : ℝ) + 2)) α β (k + 1))
    (hS₂ : 0 < chebyshevSineSeq (Real.pi / ((n : ℝ) + 2)) α β (k + 2))
    {u₁ u₂ : ℝ} (hu₂_nn : 0 ≤ u₂)
    (h_u₁ : u₁ ≤ chebyshevSineSeq (Real.pi / ((n : ℝ) + 2)) α β k /
      (2 * Real.cos (Real.pi / ((n : ℝ) + 2)) *
        chebyshevSineSeq (Real.pi / ((n : ℝ) + 2)) α β (k + 1)))
    (h_edge : komisarskiBound n < 1 - (1 - u₁) * u₂) :
    u₂ < chebyshevSineSeq (Real.pi / ((n : ℝ) + 2)) α β (k + 1) /
      (2 * Real.cos (Real.pi / ((n : ℝ) + 2)) *
        chebyshevSineSeq (Real.pi / ((n : ℝ) + 2)) α β (k + 2)) := by
  let θ : ℝ := Real.pi / ((n : ℝ) + 2)
  let c : ℝ := 2 * Real.cos θ
  have hcos_pos : 0 < Real.cos θ := cos_angle_pos (by omega : 1 ≤ n)
  have hc_pos : 0 < c := by positivity
  let v₀ : ℝ := chebyshevSineSeq θ α β k / (c * chebyshevSineSeq θ α β (k + 1))
  let v₁ : ℝ := chebyshevSineSeq θ α β (k + 1) / (c * chebyshevSineSeq θ α β (k + 2))
  have hv₀_one :
      1 - v₀ = chebyshevSineSeq θ α β (k + 2) / (c * chebyshevSineSeq θ α β (k + 1)) := by
    dsimp [v₀]
    rw [one_sub_div (mul_pos hc_pos hS₁).ne', chebyshevSineSeq_rec]
  have hv₀_sub_pos : 0 < 1 - v₀ := by
    rw [hv₀_one]
    exact div_pos hS₂ (mul_pos hc_pos hS₁)
  have hprod : (1 - v₀) * v₁ = 1 / (4 * Real.cos θ ^ 2) := by
    rw [hv₀_one]
    dsimp [v₁, c]
    rw [div_mul_div_comm, mul_comm (chebyshevSineSeq θ α β (k + 2)),
      show (2 * Real.cos θ * chebyshevSineSeq θ α β (k + 1)) *
          (2 * Real.cos θ * chebyshevSineSeq θ α β (k + 2)) =
        (chebyshevSineSeq θ α β (k + 1) * chebyshevSineSeq θ α β (k + 2)) *
          (4 * Real.cos θ ^ 2) by ring,
      ← div_div, div_self (mul_ne_zero hS₁.ne' hS₂.ne')]
  have h_edge' : (1 - u₁) * u₂ < (1 - v₀) * v₁ := by
    rw [komisarskiBound_def] at h_edge
    change 1 - 1 / (4 * Real.cos θ ^ 2) < 1 - (1 - u₁) * u₂ at h_edge
    linarith [hprod]
  have h_le : (1 - v₀) * u₂ ≤ (1 - u₁) * u₂ :=
    mul_le_mul_of_nonneg_right (by linarith [h_u₁]) hu₂_nn
  exact lt_of_mul_lt_mul_left (h_le.trans_lt h_edge') hv₀_sub_pos.le

/-- **Chain Algebraic Inequality**: for any `r : ℕ` and any `u : Fin (r + 1) → ℝ` with values in
`[0, 1]`, at least one of the `r + 2` quantities `1 - u 0`, `1 - (1 - u j.castSucc) * u j.succ`
(`j : Fin r`), and `u (Fin.last r)` is at most `komisarskiBound (r + 2)`. -/
theorem exists_chain_le_komisarskiBound {r : ℕ} {u : Fin (r + 1) → ℝ}
    (hu : ∀ k : Fin (r + 1), u k ∈ Set.Icc 0 1) :
    1 - u 0 ≤ komisarskiBound (r + 2) ∨
      (∃ j : Fin r, 1 - (1 - u j.castSucc) * u j.succ ≤ komisarskiBound (r + 2)) ∨
      u (Fin.last r) ≤ komisarskiBound (r + 2) := by
  by_contra! h
  rcases h with ⟨h0, hmid, hlast⟩
  let n : ℕ := r + 2
  let θ : ℝ := Real.pi / ((n : ℝ) + 2)
  let c : ℝ := 2 * Real.cos θ
  have hcos_pos : 0 < Real.cos θ := cos_angle_pos (by omega : 1 ≤ n)
  have hc_pos : 0 < c := by positivity
  have hS_pos : ∀ m : ℕ, m ≤ r + 2 → 0 < chebyshevSineSeq θ 1 0 m := by
    intro m hm
    dsimp [chebyshevSineSeq, θ, n]
    simp only [one_mul, zero_mul, add_zero]
    have hrew : ((m : ℝ) + 1) * (Real.pi / (((r + 2 : ℕ) : ℝ) + 2)) =
        ((m + 1 : ℕ) : ℝ) * (Real.pi / ((r + 4 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hrew]
    exact sin_mul_pi_div_pos (by omega) (by omega)
  have hind : ∀ k : ℕ, (hk : k < r + 1) →
      u ⟨k, hk⟩ < chebyshevSineSeq θ 1 0 k / (c * chebyshevSineSeq θ 1 0 (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hv0 : chebyshevSineSeq θ 1 0 0 / (c * chebyshevSineSeq θ 1 0 1) =
          1 / (4 * Real.cos θ ^ 2) := by
        dsimp [chebyshevSineSeq, c]
        simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, Nat.cast_one]
        rw [show (1 + 1 : ℝ) * θ = 2 * θ by ring, Real.sin_two_mul]
        have hs0 : Real.sin θ ≠ 0 := by
          have hs := hS_pos 0 (by omega)
          simp only [chebyshevSineSeq, Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero] at hs
          exact hs.ne'
        field_simp [hcos_pos.ne', hs0]
        ring
      have h0' : 1 - 1 / (4 * Real.cos θ ^ 2) < 1 - u 0 := by
        simpa [komisarskiBound_def, θ, n] using h0
      change u 0 < _
      linarith [hv0]
    | succ k ih =>
      intro hk1
      let j : Fin r := ⟨k, by omega⟩
      have hprev := ih (by omega)
      exact chebyshevRatio_step (n := n) (by omega) (hS_pos (k + 1) (by omega))
        (hS_pos (k + 2) (by omega)) (hu j.succ).1 hprev.le (hmid j)
  have hfinal := hind r (Nat.lt_succ_self r)
  have hv_last : chebyshevSineSeq θ 1 0 r / (c * chebyshevSineSeq θ 1 0 (r + 1)) =
      komisarskiBound n := by
    have hpi : ((r : ℝ) + 4) * θ = Real.pi := by
      dsimp [θ, n]
      push_cast
      rw [show (r : ℝ) + 2 + 2 = (r : ℝ) + 4 by ring]
      exact mul_div_cancel₀ Real.pi (by positivity)
    have hsin_r1 : Real.sin (((r : ℝ) + 1) * θ) = Real.sin (3 * θ) := by
      rw [show ((r : ℝ) + 1) * θ = Real.pi - 3 * θ by linarith, Real.sin_pi_sub]
    have hsin_r2 : Real.sin (((r : ℝ) + 2) * θ) = Real.sin (2 * θ) := by
      rw [show ((r : ℝ) + 2) * θ = Real.pi - 2 * θ by linarith, Real.sin_pi_sub]
    have hsin3 : Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
      rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      ring
    have hs0 : Real.sin θ ≠ 0 := by
      have hs := hS_pos 0 (by omega)
      simp only [chebyshevSineSeq, Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero] at hs
      exact hs.ne'
    dsimp [chebyshevSineSeq, c]
    simp only [one_mul, zero_mul, add_zero]
    push_cast
    rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, hsin_r1, hsin_r2, hsin3, Real.sin_two_mul,
      komisarskiBound_def]
    change (Real.sin θ * (4 * Real.cos θ ^ 2 - 1)) /
        (2 * Real.cos θ * (2 * Real.sin θ * Real.cos θ)) =
      1 - 1 / (4 * Real.cos θ ^ 2)
    field_simp [hcos_pos.ne', hs0]
    ring
  have hlast' : komisarskiBound n < u ⟨r, Nat.lt_succ_self r⟩ := hlast
  linarith [hfinal, hv_last]

private lemma exists_doubly_constrained_cycle_le_komisarskiBound {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i : Fin n, w i ∈ Set.Icc 0 1) (i₀ : Fin n) :
    let z : ℕ → Fin n := fun t ↦ (diceCyclicNext^[t]) i₀
    w (z 0) * (1 - w (z 1)) ≤ komisarskiBound n ∨
      ∃ t : Fin (n - 1),
        1 - (1 - w (z (t.val + 1))) * w (z (t.val + 2)) ≤ komisarskiBound n := by
  intro z
  by_contra! h
  rcases h with ⟨h0, hmid⟩
  let θ : ℝ := Real.pi / ((n : ℝ) + 2)
  let c : ℝ := 2 * Real.cos θ
  have hcos_pos : 0 < Real.cos θ := cos_angle_pos (by omega)
  have hc_pos : 0 < c := by positivity
  have hc_sq_gt_two : 2 < c ^ 2 := by
    have hlt_pi4 : θ < Real.pi / 4 := by
      dsimp [θ]
      have hn5 : (4 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 4 < n + 2)
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hn5
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨(angle_pos n).le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt_pi4
    rw [Real.cos_pi_div_four] at hcos_gt
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    dsimp [c]
    nlinarith [Real.sqrt_nonneg 2]
  let w₁ : ℝ := w (z 1)
  have hw₁_Icc : w₁ ∈ Set.Icc 0 1 := hw (z 1)
  have hw₀_Icc : w (z 0) ∈ Set.Icc 0 1 := hw (z 0)
  have h1_sub_w₁_gt : komisarskiBound n < 1 - w₁ := by
    have hle : w (z 0) * (1 - w₁) ≤ 1 * (1 - w₁) :=
      mul_le_mul_of_nonneg_right hw₀_Icc.2 (sub_nonneg.mpr hw₁_Icc.2)
    linarith [h0, hle]
  have hβ_pos : 0 < 1 - c ^ 2 * w₁ := by
    have hK : komisarskiBound n = 1 - 1 / c ^ 2 := by
      rw [komisarskiBound_def]
      dsimp [c, θ]
      ring
    have hw₁_lt : w₁ < 1 / c ^ 2 := by linarith [h1_sub_w₁_gt, hK]
    exact sub_pos.mpr ((lt_div_iff₀' (by positivity)).mp hw₁_lt)
  let α : ℝ := c * w₁
  let β : ℝ := 1 - c ^ 2 * w₁
  have hα_nn : 0 ≤ α := mul_nonneg hc_pos.le hw₁_Icc.1
  have hsin_pos : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → 0 < Real.sin ((m : ℝ) * θ) := by
    intro m hm₁ hm₂
    have hrew : (m : ℝ) * θ = (m : ℝ) * (Real.pi / (((n + 2 : ℕ) : ℝ))) := by
      dsimp [θ]
      push_cast
      rfl
    rw [hrew]
    exact sin_mul_pi_div_pos hm₁ (by omega)
  have hS_pos : ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < chebyshevSineSeq θ α β k := by
    intro k hk₁ hk₂
    dsimp [chebyshevSineSeq]
    have hs1 : 0 < Real.sin (((k : ℝ) + 1) * θ) := by
      simpa using hsin_pos (k + 1) (by omega) (by omega)
    have hs2 : 0 < Real.sin ((k : ℝ) * θ) := hsin_pos k hk₁ (by omega)
    nlinarith
  have hS₁_eq : chebyshevSineSeq θ α β 1 = Real.sin θ := by
    dsimp [chebyshevSineSeq, α, β, c]
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Nat.cast_one, one_mul, Real.sin_two_mul]
    ring
  have hs1 : 0 < Real.sin θ := by
    simpa using hsin_pos 1 (le_refl 1) (by omega)
  have hind : ∀ k : ℕ, k ≤ n - 1 →
      w (z (k + 1)) ≤
        chebyshevSineSeq θ α β k / (c * chebyshevSineSeq θ α β (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hS₁_eq]
      have hS₀_eq : chebyshevSineSeq θ α β 0 = c * w₁ * Real.sin θ := by
        dsimp [chebyshevSineSeq, α]
        rw [Nat.cast_zero, zero_add, one_mul, zero_mul, Real.sin_zero, mul_zero, add_zero]
      rw [hS₀_eq]
      have heq : c * w₁ * Real.sin θ / (c * Real.sin θ) = w₁ := by
        field_simp [hc_pos.ne', hs1.ne']
      exact heq.ge
    | succ k ih =>
      intro hk1
      have hprev := ih (by omega)
      let t : Fin (n - 1) := ⟨k, by omega⟩
      exact (chebyshevRatio_step (n := n) (by omega) (hS_pos (k + 1) (by omega) (by omega))
        (hS_pos (k + 2) (by omega) (by omega)) (hw (z (k + 2))).1
        hprev (hmid t)).le
  have hwn : w (z n) ≤
      chebyshevSineSeq θ α β (n - 1) / (c * chebyshevSineSeq θ α β n) := by
    have hstep := hind (n - 1) le_rfl
    rwa [show n - 1 + 1 = n by omega] at hstep
  have hzn : z n = z 0 := by
    have hiter : ∀ m : ℕ, (i : Fin n) → ((diceCyclicNext^[m]) i).val = (i.val + m) % n := by
      intro m
      induction m with
      | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
      | succ m ihm =>
        intro i
        rw [Function.iterate_succ_apply', val_diceCyclicNext, ihm i, Nat.mod_add_mod, Nat.add_assoc]
    ext
    change ((diceCyclicNext^[n]) i₀).val = i₀.val
    rw [hiter n i₀, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  rw [hzn] at hwn
  have hpi : ((n : ℝ) + 2) * θ = Real.pi := mul_div_cancel₀ Real.pi (by positivity)
  have hsin_n : Real.sin ((n : ℝ) * θ) = c * Real.sin θ := by
    rw [show (n : ℝ) * θ = Real.pi - 2 * θ by linarith, Real.sin_pi_sub, Real.sin_two_mul]
    dsimp [c]
    ring
  have hsin_nm1 : Real.sin (((n - 1 : ℕ) : ℝ) * θ) = (c ^ 2 - 1) * Real.sin θ := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
    rw [hcast, show ((n : ℝ) - 1) * θ = Real.pi - 3 * θ by linarith, Real.sin_pi_sub,
      show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    dsimp [c]
    ring
  have hsin_np1 : Real.sin (((n : ℝ) + 1) * θ) = Real.sin θ := by
    rw [show ((n : ℝ) + 1) * θ = Real.pi - θ by linarith, Real.sin_pi_sub]
  have hSnm1 : chebyshevSineSeq θ α β (n - 1) =
      (c ^ 2 - 1 - c ^ 2 * (c ^ 2 - 2) * w₁) * Real.sin θ := by
    dsimp [chebyshevSineSeq, α, β]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [hcast, hsin_n, hsin_nm1]
    ring
  have hSn : chebyshevSineSeq θ α β n = c * (1 - (c ^ 2 - 1) * w₁) * Real.sin θ := by
    dsimp [chebyshevSineSeq, α, β]
    rw [hsin_np1, hsin_n]
    ring
  have hden_pos : 0 < c ^ 2 * (1 - (c ^ 2 - 1) * w₁) := by
    have hpos_Sn := hS_pos n (by omega) le_rfl
    rw [hSn] at hpos_Sn
    have hmid_pos : 0 < c * (1 - (c ^ 2 - 1) * w₁) := pos_of_mul_pos_left hpos_Sn hs1.le
    have h1_pos : 0 < 1 - (c ^ 2 - 1) * w₁ := pos_of_mul_pos_right hmid_pos hc_pos.le
    positivity
  have hv_last_eq :
      chebyshevSineSeq θ α β (n - 1) / (c * chebyshevSineSeq θ α β n) =
        (c ^ 2 - 1 - c ^ 2 * (c ^ 2 - 2) * w₁) / (c ^ 2 * (1 - (c ^ 2 - 1) * w₁)) := by
    rw [hSnm1, hSn]
    field_simp [hc_pos.ne', hs1.ne', hden_pos.ne']
  have hprod_le_K :
      (1 - w₁) * (chebyshevSineSeq θ α β (n - 1) / (c * chebyshevSineSeq θ α β n)) ≤
        komisarskiBound n := by
    have hK_eq : komisarskiBound n = (c ^ 2 - 1) / c ^ 2 := by
      rw [komisarskiBound_def, show 4 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 = c ^ 2 by
        dsimp [c, θ]; ring]
      field_simp [hc_pos.ne']
    rw [hv_last_eq, hK_eq, ← mul_div_assoc, div_le_div_iff₀ hden_pos (by positivity)]
    have hident :
        (c ^ 2 - 1) * (c ^ 2 * (1 - (c ^ 2 - 1) * w₁)) -
          (1 - w₁) * (c ^ 2 - 1 - c ^ 2 * (c ^ 2 - 2) * w₁) * c ^ 2 =
            c ^ 2 * (c ^ 2 - 2) * w₁ * (1 - c ^ 2 * w₁) := by
      ring
    have hnn : 0 ≤ c ^ 2 * (c ^ 2 - 2) * w₁ * (1 - c ^ 2 * w₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hw₁_Icc.1) hβ_pos.le
    linarith
  have hmul_le : w (z 0) * (1 - w₁) ≤ komisarskiBound n := by
    calc
      w (z 0) * (1 - w₁)
          ≤ (chebyshevSineSeq θ α β (n - 1) / (c * chebyshevSineSeq θ α β n)) * (1 - w₁) :=
            mul_le_mul_of_nonneg_right hwn (sub_nonneg.mpr hw₁_Icc.2)
      _ = (1 - w₁) * (chebyshevSineSeq θ α β (n - 1) / (c * chebyshevSineSeq θ α β n)) :=
            mul_comm _ _
      _ ≤ komisarskiBound n := hprod_le_K
  linarith [h0, hmul_le]

end ChainInequalities

/-! ### Step B: Monotone-Antitone Two-Point Pareto Reduction -/

section TwoPointPareto

private lemma threePoint_pareto_le {α : Type*} [LinearOrder α] {x₁ x₂ x₃ : α}
    (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw_sum : w₁ + w₂ + w₃ = 1)
    {f g : α → ℝ} (hf : Monotone f) (hg : Antitone g) :
    ∃ y₁ ∈ ({x₁, x₂, x₃} : Set α), ∃ y₂ ∈ ({x₁, x₂, x₃} : Set α),
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y₁ ≤ y₂ ∧
        w₁ * f x₁ + w₂ * f x₂ + w₃ * f x₃ ≤ t * f y₁ + (1 - t) * f y₂ ∧
        w₁ * g x₁ + w₂ * g x₂ + w₃ * g x₃ ≤ t * g y₁ + (1 - t) * g y₂ := by
  have hf₁₂ : f x₁ ≤ f x₂ := hf hx₁₂
  have hf₂₃ : f x₂ ≤ f x₃ := hf hx₂₃
  have hg₁₂ : g x₂ ≤ g x₁ := hg hx₁₂
  have hg₂₃ : g x₃ ≤ g x₂ := hg hx₂₃
  set F : ℝ := w₁ * f x₁ + w₂ * f x₂ + w₃ * f x₃ with hF_def
  set G : ℝ := w₁ * g x₁ + w₂ * g x₂ + w₃ * g x₃ with hG_def
  have hF_lo : f x₁ ≤ F := by
    have hid : F - f x₁ = w₂ * (f x₂ - f x₁) + w₃ * (f x₃ - f x₁) := by
      rw [hF_def, show w₁ = 1 - w₂ - w₃ by linarith]
      ring
    nlinarith [hf₁₂.trans hf₂₃]
  have hF_hi : F ≤ f x₃ := by
    have hid : f x₃ - F = w₁ * (f x₃ - f x₁) + w₂ * (f x₃ - f x₂) := by
      rw [hF_def, show w₃ = 1 - w₁ - w₂ by linarith]
      ring
    nlinarith [hf₁₂.trans hf₂₃]
  by_cases hfeq : f x₁ = f x₃
  · refine ⟨x₁, by simp, x₃, by simp, 1, ⟨by norm_num, by norm_num⟩, hx₁₂.trans hx₂₃, ?_, ?_⟩
    · linarith
    · have hid : 1 * g x₁ + (1 - 1) * g x₃ - G =
          w₂ * (g x₁ - g x₂) + w₃ * (g x₁ - g x₃) := by
        rw [hG_def, show w₁ = 1 - w₂ - w₃ by linarith]
        ring
      nlinarith [hg₂₃.trans hg₁₂]
  · have hf₁₃ : f x₁ < f x₃ := lt_of_le_of_ne (hf₁₂.trans hf₂₃) hfeq
    let Δ : ℝ := (f x₃ - f x₁) * g x₂ - ((f x₃ - f x₂) * g x₁ + (f x₂ - f x₁) * g x₃)
    by_cases hΔ : Δ ≤ 0
    · let t : ℝ := (f x₃ - F) / (f x₃ - f x₁)
      have ht₀ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht₁ : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨x₁, by simp, x₃, by simp, t, ⟨ht₀, ht₁⟩, hx₁₂.trans hx₂₃, ?_, ?_⟩
      · have heq : t * f x₁ + (1 - t) * f x₃ = F := by
          dsimp [t]
          field_simp [(sub_pos.mpr hf₁₃).ne']
          ring
        exact heq.ge
      · have hdiff : (f x₃ - f x₁) * (t * g x₁ + (1 - t) * g x₃ - G) = -w₂ * Δ := by
          dsimp [t, F, G, Δ]
          field_simp [(sub_pos.mpr hf₁₃).ne']
          rw [show w₃ = 1 - w₁ - w₂ by linarith]
          ring
        have hnn : 0 ≤ (f x₃ - f x₁) * (t * g x₁ + (1 - t) * g x₃ - G) := by
          rw [hdiff]
          nlinarith
        have hsub : 0 ≤ t * g x₁ + (1 - t) * g x₃ - G :=
          nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hf₁₃)
        linarith
    · push Not at hΔ
      by_cases hF₂ : F ≤ f x₂
      · have hf₁₂_lt : f x₁ < f x₂ := by
          by_contra hnot
          have heq₁₂ : f x₂ = f x₁ := le_antisymm (not_lt.mp hnot) hf₁₂
          have hΔ_le : Δ ≤ 0 := by
            dsimp [Δ]
            rw [heq₁₂]
            nlinarith
          linarith
        let t : ℝ := (f x₂ - F) / (f x₂ - f x₁)
        have ht₀ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht₁ : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        refine ⟨x₁, by simp, x₂, by simp, t, ⟨ht₀, ht₁⟩, hx₁₂, ?_, ?_⟩
        · have heq : t * f x₁ + (1 - t) * f x₂ = F := by
            dsimp [t]
            field_simp [(sub_pos.mpr hf₁₂_lt).ne']
            ring
          exact heq.ge
        · have hdiff : (f x₂ - f x₁) * (t * g x₁ + (1 - t) * g x₂ - G) = w₃ * Δ := by
            dsimp [t, F, G, Δ]
            field_simp [(sub_pos.mpr hf₁₂_lt).ne']
            rw [show w₂ = 1 - w₁ - w₃ by linarith]
            ring
          have hnn : 0 ≤ (f x₂ - f x₁) * (t * g x₁ + (1 - t) * g x₂ - G) := by
            rw [hdiff]
            exact mul_nonneg hw₃ hΔ.le
          have hsub : 0 ≤ t * g x₁ + (1 - t) * g x₂ - G :=
            nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hf₁₂_lt)
          linarith
      · push Not at hF₂
        have hf₂₃_lt : f x₂ < f x₃ := hF₂.trans_le hF_hi
        let t : ℝ := (f x₃ - F) / (f x₃ - f x₂)
        have ht₀ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht₁ : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        refine ⟨x₂, by simp, x₃, by simp, t, ⟨ht₀, ht₁⟩, hx₂₃, ?_, ?_⟩
        · have heq : t * f x₂ + (1 - t) * f x₃ = F := by
            dsimp [t]
            field_simp [(sub_pos.mpr hf₂₃_lt).ne']
            ring
          exact heq.ge
        · have hdiff : (f x₃ - f x₂) * (t * g x₂ + (1 - t) * g x₃ - G) = w₁ * Δ := by
            dsimp [t, F, G, Δ]
            field_simp [(sub_pos.mpr hf₂₃_lt).ne']
            rw [show w₂ = 1 - w₁ - w₃ by linarith]
            ring
          have hnn : 0 ≤ (f x₃ - f x₂) * (t * g x₂ + (1 - t) * g x₃ - G) := by
            rw [hdiff]
            exact mul_nonneg hw₁ hΔ.le
          have hsub : 0 ≤ t * g x₂ + (1 - t) * g x₃ - G :=
            nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hf₂₃_lt)
          linarith

/-- **Monotone-Antitone Two-Point Pareto Reduction**: given a nonempty finite set `S : Finset α` in
a linear order, nonnegative weights `w : α → ℝ` summing to `1` on `S`, a monotone function
`f : α → ℝ`, and an antitone function `g : α → ℝ`, there exist `x₁ ≤ x₂` in `S` and `t ∈ [0, 1]`
simultaneously dominating both `w`-expectations:
`∑ x ∈ S, w x * f x ≤ t * f x₁ + (1 - t) * f x₂` and
`∑ x ∈ S, w x * g x ≤ t * g x₁ + (1 - t) * g x₂`. -/
theorem exists_twoPoint_pareto_le {α : Type*} [LinearOrder α] {S : Finset α} (hS : S.Nonempty)
    {w : α → ℝ} (hw_nn : ∀ x ∈ S, 0 ≤ w x) (hw_sum : ∑ x ∈ S, w x = 1)
    {f g : α → ℝ} (hf : Monotone f) (hg : Antitone g) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, x₁ ≤ x₂ ∧
      ∑ x ∈ S, w x * f x ≤ t * f x₁ + (1 - t) * f x₂ ∧
      ∑ x ∈ S, w x * g x ≤ t * g x₁ + (1 - t) * g x₂ := by
  classical
  revert S w
  suffices hind : ∀ m : ℕ, ∀ (S : Finset α), S.card = m → S.Nonempty →
      ∀ (w : α → ℝ), (∀ x ∈ S, 0 ≤ w x) → ∑ x ∈ S, w x = 1 →
        ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, x₁ ≤ x₂ ∧
          ∑ x ∈ S, w x * f x ≤ t * f x₁ + (1 - t) * f x₂ ∧
          ∑ x ∈ S, w x * g x ≤ t * g x₁ + (1 - t) * g x₂ from
    fun {S} hS {w} hw_nn hw_sum ↦ hind S.card S rfl hS w hw_nn hw_sum
  intro m
  induction m with
  | zero =>
    intro S hcard hS
    exact absurd hcard hS.card_pos.ne'
  | succ m ih =>
    intro S hcard hS w hw_nn hw_sum
    rcases eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [Finset.sum_singleton] at hw_sum ⊢
      exact ⟨a, Finset.mem_singleton_self a, a, Finset.mem_singleton_self a,
        1, ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num [hw_sum], by norm_num [hw_sum]⟩
    · obtain ⟨a, haS⟩ := hS
      let S' : Finset α := S.erase a
      have hcard' : S'.card = m := by
        rw [Finset.card_erase_of_mem haS, hcard]
        omega
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (hcard' ▸ hm_pos)
      have hsplit_w : w a + ∑ x ∈ S', w x = 1 := by
        rw [Finset.add_sum_erase S w haS]
        exact hw_sum
      by_cases hwa1 : ∑ x ∈ S', w x = 0
      · have hw_zero : ∀ x ∈ S', w x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦ hw_nn x (Finset.mem_of_mem_erase hx)).mp hwa1
        have hwa : w a = 1 := by linarith
        have hsum_f : ∑ x ∈ S, w x * f x = f a := by
          rw [← Finset.add_sum_erase S _ haS, hwa, one_mul,
            Finset.sum_eq_zero fun x hx ↦ by simp [hw_zero x hx], add_zero]
        have hsum_g : ∑ x ∈ S, w x * g x = g a := by
          rw [← Finset.add_sum_erase S _ haS, hwa, one_mul,
            Finset.sum_eq_zero fun x hx ↦ by simp [hw_zero x hx], add_zero]
        exact ⟨a, haS, a, haS, 1, ⟨by norm_num, by norm_num⟩, le_rfl,
          by linarith, by linarith⟩
      · set r : ℝ := ∑ x ∈ S', w x
        have hrem_pos : 0 < r :=
          lt_of_le_of_ne (Finset.sum_nonneg fun x hx ↦ hw_nn x (Finset.mem_of_mem_erase hx))
            (Ne.symm hwa1)
        let w' : α → ℝ := fun x ↦ w x / r
        have hw'_nn : ∀ x ∈ S', 0 ≤ w' x := fun x hx ↦
          div_nonneg (hw_nn x (Finset.mem_of_mem_erase hx)) hrem_pos.le
        have hw'_sum : ∑ x ∈ S', w' x = 1 := by
          dsimp [w']
          rw [← Finset.sum_div]
          exact div_self hrem_pos.ne'
        obtain ⟨y₁, hy₁S', y₂, hy₂S', s, hs_Icc, hy₁₂, hf_sub, hg_sub⟩ :=
          ih S' hcard' hS'_ne w' hw'_nn hw'_sum
        have hy₁S : y₁ ∈ S := Finset.mem_of_mem_erase hy₁S'
        have hy₂S : y₂ ∈ S := Finset.mem_of_mem_erase hy₂S'
        have hf_tot :
            ∑ x ∈ S, w x * f x ≤ w a * f a + (r * s) * f y₁ + (r * (1 - s)) * f y₂ := by
          have hmul := mul_le_mul_of_nonneg_left hf_sub hrem_pos.le
          have hrew : r * ∑ x ∈ S', w' x * f x = ∑ x ∈ S', w x * f x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp [w']
            field_simp [hrem_pos.ne']
          rw [← Finset.add_sum_erase S _ haS]
          linarith
        have hg_tot :
            ∑ x ∈ S, w x * g x ≤ w a * g a + (r * s) * g y₁ + (r * (1 - s)) * g y₂ := by
          have hmul := mul_le_mul_of_nonneg_left hg_sub hrem_pos.le
          have hrew : r * ∑ x ∈ S', w' x * g x = ∑ x ∈ S', w x * g x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp [w']
            field_simp [hrem_pos.ne']
          rw [← Finset.add_sum_erase S _ haS]
          linarith
        have hu₁ : 0 ≤ w a := hw_nn a haS
        have hu₂ : 0 ≤ r * s := mul_nonneg hrem_pos.le hs_Icc.1
        have hu₃ : 0 ≤ r * (1 - s) := mul_nonneg hrem_pos.le (sub_nonneg.mpr hs_Icc.2)
        have hu_sum : w a + r * s + r * (1 - s) = 1 := by linarith [hsplit_w]
        rcases le_total a y₁ with hay₁ | hy₁a
        · obtain ⟨z₁, hz₁, z₂, hz₂, t, ht, hz₁₂, hzf, hzg⟩ :=
            threePoint_pareto_le hay₁ hy₁₂ hu₁ hu₂ hu₃ hu_sum hf hg
          have hz₁S : z₁ ∈ S := by rcases hz₁ with rfl | rfl | rfl <;> assumption
          have hz₂S : z₂ ∈ S := by rcases hz₂ with rfl | rfl | rfl <;> assumption
          exact ⟨z₁, hz₁S, z₂, hz₂S, t, ht, hz₁₂, hf_tot.trans hzf, hg_tot.trans hzg⟩
        · rcases le_total a y₂ with hay₂ | hy₂a
          · obtain ⟨z₁, hz₁, z₂, hz₂, t, ht, hz₁₂, hzf, hzg⟩ :=
              threePoint_pareto_le hy₁a hay₂ hu₂ hu₁ hu₃ (by linarith) hf hg
            have hz₁S : z₁ ∈ S := by rcases hz₁ with rfl | rfl | rfl <;> assumption
            have hz₂S : z₂ ∈ S := by rcases hz₂ with rfl | rfl | rfl <;> assumption
            exact ⟨z₁, hz₁S, z₂, hz₂S, t, ht, hz₁₂, by linarith, by linarith⟩
          · obtain ⟨z₁, hz₁, z₂, hz₂, t, ht, hz₁₂, hzf, hzg⟩ :=
              threePoint_pareto_le hy₁₂ hy₂a hu₂ hu₃ hu₁ (by linarith) hf hg
            have hz₁S : z₁ ∈ S := by rcases hz₁ with rfl | rfl | rfl <;> assumption
            have hz₂S : z₂ ∈ S := by rcases hz₂ with rfl | rfl | rfl <;> assumption
            exact ⟨z₁, hz₁S, z₂, hz₂S, t, ht, hz₁₂, by linarith, by linarith⟩

end TwoPointPareto

/-! ### Step C & Main Theorem: Two-Point PMFs and the Bogdanov–Komisarski Upper Bound -/

section BogdanovKomisarski

private noncomputable def bernoulliBoolPMF (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun c : Bool ↦ if c then ENNReal.ofReal w else ENNReal.ofReal (1 - w))
    (by simp [← ENNReal.ofReal_add hw₀ (sub_nonneg.mpr hw₁)])

private noncomputable def twoPointPMF {α : Type*} (a b : α) (w : ℝ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : PMF α :=
  (bernoulliBoolPMF w hw₀ hw₁).map (fun c : Bool ↦ if c then a else b)

private lemma pmfWinProb_twoPointPMF_left {α : Type*} [LinearOrder α] (a b : α) (w : ℝ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (q : PMF α) :
    pmfWinProb (twoPointPMF a b w hw₀ hw₁) q =
      w * pmfWinProb (PMF.pure a) q + (1 - w) * pmfWinProb (PMF.pure b) q := by
  let β : PMF Bool := bernoulliBoolPMF w hw₀ hw₁
  change pmfWinProb (β.map fun c ↦ if c then a else b) q = _
  rw [pmfWinProb_def, PMF.bind_map, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have ht₁ : β true * (q.map fun y ↦ decide (a < y)) true ≠ ⊤ :=
    ENNReal.mul_ne_top (β.apply_ne_top true) (PMF.apply_ne_top _ true)
  have ht₂ : β false * (q.map fun y ↦ decide (b < y)) true ≠ ⊤ :=
    ENNReal.mul_ne_top (β.apply_ne_top false) (PMF.apply_ne_top _ true)
  simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true]
  rw [ENNReal.toReal_add ht₁ ht₂, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hb_true : (β true).toReal = w := ENNReal.toReal_ofReal hw₀
  have hb_false : (β false).toReal = 1 - w := ENNReal.toReal_ofReal (sub_nonneg.mpr hw₁)
  rw [hb_true, hb_false, pmfWinProb_def, PMF.pure_bind, pmfWinProb_def, PMF.pure_bind]

private lemma pmfWinProb_twoPointPMF_right {α : Type*} [LinearOrder α] (p : PMF α)
    (a b : α) (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    pmfWinProb p (twoPointPMF a b w hw₀ hw₁) =
      w * pmfWinProb p (PMF.pure a) + (1 - w) * pmfWinProb p (PMF.pure b) := by
  let β : PMF Bool := bernoulliBoolPMF w hw₀ hw₁
  change pmfWinProb p (β.map fun c ↦ if c then a else b) = _
  have hcomm :
      (p.bind fun x ↦ (β.map fun c ↦ if c then a else b).map fun y ↦ decide (x < y)) =
        β.bind fun c ↦ p.bind fun x ↦ PMF.pure (decide (x < if c then a else b)) := by
    simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    exact PMF.bind_comm p β fun x c ↦ PMF.pure (decide (x < if c then a else b))
  rw [pmfWinProb_def, hcomm, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have ht₁ : β true * (p.bind fun x ↦ PMF.pure (decide (x < a))) true ≠ ⊤ :=
    ENNReal.mul_ne_top (β.apply_ne_top true) (PMF.apply_ne_top _ true)
  have ht₂ : β false * (p.bind fun x ↦ PMF.pure (decide (x < b))) true ≠ ⊤ :=
    ENNReal.mul_ne_top (β.apply_ne_top false) (PMF.apply_ne_top _ true)
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [ENNReal.toReal_add ht₁ ht₂, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hb_true : (β true).toReal = w := ENNReal.toReal_ofReal hw₀
  have hb_false : (β false).toReal = 1 - w := ENNReal.toReal_ofReal (sub_nonneg.mpr hw₁)
  rw [hb_true, hb_false, pmfWinProb_def, pmfWinProb_def]
  simp only [PMF.map, Function.comp_def, PMF.pure_bind]

private lemma pmfWinProb_twoPointPMF {α : Type*} [LinearOrder α]
    (a₁ b₁ : α) (w₁ : ℝ) (hw₁₀ : 0 ≤ w₁) (hw₁₁ : w₁ ≤ 1)
    (a₂ b₂ : α) (w₂ : ℝ) (hw₂₀ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ 1) :
    pmfWinProb (twoPointPMF a₁ b₁ w₁ hw₁₀ hw₁₁) (twoPointPMF a₂ b₂ w₂ hw₂₀ hw₂₁) =
      w₁ * w₂ * (if a₁ < a₂ then 1 else 0) +
        w₁ * (1 - w₂) * (if a₁ < b₂ then 1 else 0) +
        (1 - w₁) * w₂ * (if b₁ < a₂ then 1 else 0) +
        (1 - w₁) * (1 - w₂) * (if b₁ < b₂ then 1 else 0) := by
  rw [pmfWinProb_twoPointPMF_left, pmfWinProb_twoPointPMF_right, pmfWinProb_twoPointPMF_right,
    pmfWinProb_pure_pure, pmfWinProb_pure_pure, pmfWinProb_pure_pure, pmfWinProb_pure_pure]
  ring

private lemma twoPoint_win_eq_zero {α : Type*} [LinearOrder α]
    {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hb₂a₁ : b₂ ≤ a₁)
    {w₁ w₂ : ℝ} (hw₁₀ : 0 ≤ w₁) (hw₁₁ : w₁ ≤ 1) (hw₂₀ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ 1) :
    pmfWinProb (twoPointPMF a₁ b₁ w₁ hw₁₀ hw₁₁) (twoPointPMF a₂ b₂ w₂ hw₂₀ hw₂₁) = 0 := by
  rw [pmfWinProb_twoPointPMF]
  have hna₁a₂ : ¬ a₁ < a₂ := not_lt_of_ge (h₂.trans hb₂a₁)
  have hna₁b₂ : ¬ a₁ < b₂ := not_lt_of_ge hb₂a₁
  have hnb₁a₂ : ¬ b₁ < a₂ := not_lt_of_ge ((h₂.trans hb₂a₁).trans h₁)
  have hnb₁b₂ : ¬ b₁ < b₂ := not_lt_of_ge (hb₂a₁.trans h₁)
  simp [hna₁a₂, hna₁b₂, hnb₁a₂, hnb₁b₂]

private lemma twoPoint_win_le_one_sub_right {α : Type*} [LinearOrder α]
    {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (ha₂a₁ : a₂ ≤ a₁)
    {w₁ w₂ : ℝ} (hw₁₀ : 0 ≤ w₁) (hw₁₁ : w₁ ≤ 1) (hw₂₀ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ 1) :
    pmfWinProb (twoPointPMF a₁ b₁ w₁ hw₁₀ hw₁₁) (twoPointPMF a₂ b₂ w₂ hw₂₀ hw₂₁) ≤ 1 - w₂ := by
  rw [pmfWinProb_twoPointPMF]
  have hna₁a₂ : ¬ a₁ < a₂ := not_lt_of_ge ha₂a₁
  have hnb₁a₂ : ¬ b₁ < a₂ := not_lt_of_ge (ha₂a₁.trans h₁)
  simp only [hna₁a₂, ↓reduceIte, mul_zero, zero_add, hnb₁a₂, add_zero]
  split_ifs <;> nlinarith

private lemma twoPoint_win_le_left {α : Type*} [LinearOrder α]
    {a₁ b₁ a₂ b₂ : α} (h₂ : a₂ ≤ b₂) (hb₂b₁ : b₂ ≤ b₁)
    {w₁ w₂ : ℝ} (hw₁₀ : 0 ≤ w₁) (hw₁₁ : w₁ ≤ 1) (hw₂₀ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ 1) :
    pmfWinProb (twoPointPMF a₁ b₁ w₁ hw₁₀ hw₁₁) (twoPointPMF a₂ b₂ w₂ hw₂₀ hw₂₁) ≤ w₁ := by
  rw [pmfWinProb_twoPointPMF]
  have hnb₁a₂ : ¬ b₁ < a₂ := not_lt_of_ge (h₂.trans hb₂b₁)
  have hnb₁b₂ : ¬ b₁ < b₂ := not_lt_of_ge hb₂b₁
  simp only [hnb₁a₂, ↓reduceIte, mul_zero, add_zero, hnb₁b₂]
  split_ifs <;> nlinarith

private lemma twoPoint_win_le_one_sub_mul {α : Type*} [LinearOrder α]
    {a₁ b₁ a₂ b₂ : α} (ha₂b₁ : a₂ ≤ b₁)
    {w₁ w₂ : ℝ} (hw₁₀ : 0 ≤ w₁) (hw₁₁ : w₁ ≤ 1) (hw₂₀ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ 1) :
    pmfWinProb (twoPointPMF a₁ b₁ w₁ hw₁₀ hw₁₁) (twoPointPMF a₂ b₂ w₂ hw₂₀ hw₂₁) ≤
      1 - (1 - w₁) * w₂ := by
  rw [pmfWinProb_twoPointPMF]
  have hnb₁a₂ : ¬ b₁ < a₂ := not_lt_of_ge ha₂b₁
  simp only [hnb₁a₂, ↓reduceIte, mul_zero, add_zero]
  split_ifs <;> nlinarith

private lemma twoPoint_win_le_mul_one_sub {α : Type*} [LinearOrder α]
    {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≤ b₁) (ha₂a₁ : a₂ ≤ a₁) (hb₂b₁ : b₂ ≤ b₁)
    {w₁ w₂ : ℝ} (hw₁₀ : 0 ≤ w₁) (hw₁₁ : w₁ ≤ 1) (hw₂₀ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ 1) :
    pmfWinProb (twoPointPMF a₁ b₁ w₁ hw₁₀ hw₁₁) (twoPointPMF a₂ b₂ w₂ hw₂₀ hw₂₁) ≤
      w₁ * (1 - w₂) := by
  rw [pmfWinProb_twoPointPMF]
  have hna₁a₂ : ¬ a₁ < a₂ := not_lt_of_ge ha₂a₁
  have hnb₁a₂ : ¬ b₁ < a₂ := not_lt_of_ge (ha₂a₁.trans h₁)
  have hnb₁b₂ : ¬ b₁ < b₂ := not_lt_of_ge hb₂b₁
  simp only [hna₁a₂, ↓reduceIte, mul_zero, zero_add, hnb₁a₂, add_zero, hnb₁b₂]
  split_ifs <;> nlinarith

private def cyclicDist {n : ℕ} (y x : Fin n) : ℕ :=
  (x.val + n - y.val) % n

private lemma cyclicDist_lt {n : ℕ} (y x : Fin n) : cyclicDist y x < n :=
  Nat.mod_lt _ y.pos

private lemma val_iterate_diceCyclicNext {n : ℕ} (k : ℕ) (y : Fin n) :
    ((diceCyclicNext^[k]) y).val = (y.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt y.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', val_diceCyclicNext, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma iterate_diceCyclicNext_cyclicDist {n : ℕ} (y x : Fin n) :
    (diceCyclicNext^[cyclicDist y x]) y = x := by
  ext
  rw [val_iterate_diceCyclicNext]
  dsimp [cyclicDist]
  rw [Nat.add_mod_mod, show y.val + (x.val + n - y.val) = x.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma cyclicDist_eq_of_iterate {n : ℕ} (y : Fin n) {k : ℕ} (hk : k < n) :
    cyclicDist y ((diceCyclicNext^[k]) y) = k := by
  dsimp [cyclicDist]
  rw [val_iterate_diceCyclicNext]
  by_cases hlt : y.val + k < n
  · rw [Nat.mod_eq_of_lt hlt, show y.val + k + n - y.val = k + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hge : n ≤ y.val + k := by omega
    have hlt2 : y.val + k - n < n := by omega
    have h1 : y.val + k = (y.val + k - n) + n := by omega
    have hmod : (y.val + k) % n = y.val + k - n := by
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod, show y.val + k - n + n - y.val = k by omega, Nat.mod_eq_of_lt hk]

private lemma cyclicDist_pos_of_ne {n : ℕ} {y x : Fin n} (hxy : x ≠ y) :
    1 ≤ cyclicDist y x := by
  by_contra h0
  have hzero : cyclicDist y x = 0 := by omega
  have heq := iterate_diceCyclicNext_cyclicDist y x
  rw [hzero, Function.iterate_zero_apply] at heq
  exact hxy heq.symm

private lemma exists_twoPoint_le_komisarskiBound {α : Type*} [LinearOrder α] {n : ℕ} (hn : 3 ≤ n)
    (a b : Fin n → α) (hab : ∀ i : Fin n, a i ≤ b i)
    (w : Fin n → ℝ) (hw₀ : ∀ i : Fin n, 0 ≤ w i) (hw₁ : ∀ i : Fin n, w i ≤ 1) :
    ∃ i : Fin n,
      pmfWinProb (twoPointPMF (a i) (b i) (w i) (hw₀ i) (hw₁ i))
        (twoPointPMF (a (diceCyclicNext i)) (b (diceCyclicNext i))
          (w (diceCyclicNext i)) (hw₀ (diceCyclicNext i)) (hw₁ (diceCyclicNext i))) ≤
          komisarskiBound n := by
  classical
  let P : Fin n → PMF α := fun i ↦ twoPointPMF (a i) (b i) (w i) (hw₀ i) (hw₁ i)
  have hw_Icc : ∀ i : Fin n, w i ∈ Set.Icc 0 1 := fun i ↦ ⟨hw₀ i, hw₁ i⟩
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ b p.1 < a p.2
  by_cases hS : S.Nonempty
  · obtain ⟨p, hpS, hp_min⟩ :=
      Finset.exists_min_image S (fun q : Fin n × Fin n ↦ cyclicDist q.2 q.1) hS
    rcases p with ⟨x, y⟩
    have hbxa_y : b x < a y := (Finset.mem_filter.mp hpS).2
    have hxy : x ≠ y := fun h ↦ by
      subst h
      exact lt_irrefl _ ((hab x).trans_lt hbxa_y)
    let d : ℕ := cyclicDist y x
    have hd_pos : 1 ≤ d := cyclicDist_pos_of_ne hxy
    have hd_lt : d < n := cyclicDist_lt y x
    let v : ℕ → Fin n := fun t ↦ (diceCyclicNext^[t]) y
    have hv0 : v 0 = y := rfl
    have hvd : v d = x := iterate_diceCyclicNext_cyclicDist y x
    have hv_step : ∀ t : ℕ, diceCyclicNext (v t) = v (t + 1) :=
      fun t ↦ (Function.iterate_succ_apply' diceCyclicNext t y).symm
    have hdist_from_y : ∀ t : ℕ, t < n → cyclicDist y (v t) = t :=
      fun t ht ↦ cyclicDist_eq_of_iterate y ht
    have hdist_to_x : ∀ t : ℕ, t ≤ d → cyclicDist (v t) x = d - t := by
      intro t htd
      have hit : (diceCyclicNext^[d - t]) (v t) = x := by
        dsimp [v]
        rw [← Function.iterate_add_apply, show d - t + t = d by omega]
        exact hvd
      rw [← hit]
      exact cyclicDist_eq_of_iterate (v t) (by omega)
    rcases eq_or_lt_of_le hd_pos with hd1 | hd2
    · refine ⟨y, ?_⟩
      have hnext_y : diceCyclicNext y = x := by
        rw [← hv0, hv_step 0, show 0 + 1 = d by omega, hvd]
      rw [hnext_y]
      have hzero : pmfWinProb (P y) (P x) = 0 :=
        twoPoint_win_eq_zero (hab y) (hab x) hbxa_y.le (hw₀ y) (hw₁ y) (hw₀ x) (hw₁ x)
      rw [hzero]
      exact komisarskiBound_nonneg (by omega)
    · let r : ℕ := d - 2
      have hdr : d = r + 2 := by omega
      have h_first : a (v 1) ≤ a (v 0) := by
        have hav1_bx : a (v 1) ≤ b x := by
          by_contra! hlt
          have hmem : (x, v 1) ∈ S := Finset.mem_filter.mpr ⟨by simp, hlt⟩
          have hle := hp_min (x, v 1) hmem
          have hdist1 : cyclicDist (v 1) x = d - 1 := hdist_to_x 1 (by omega)
          dsimp at hle
          omega
        exact hav1_bx.trans hbxa_y.le
      have h_last : b (v (r + 2)) ≤ b (v (r + 1)) := by
        have hay_bprev : a y ≤ b (v (r + 1)) := by
          by_contra! hlt
          have hmem : (v (r + 1), y) ∈ S := Finset.mem_filter.mpr ⟨by simp, hlt⟩
          have hle := hp_min (v (r + 1), y) hmem
          have hdist2 : cyclicDist y (v (r + 1)) = r + 1 := hdist_from_y (r + 1) (by omega)
          dsimp at hle
          omega
        rw [← hdr, hvd]
        exact hbxa_y.le.trans hay_bprev
      have h_mid : ∀ j : Fin r, a (v (j.val + 2)) ≤ b (v (j.val + 1)) := by
        intro j
        by_contra! hlt
        by_cases hcmp : b x < a (v (j.val + 2))
        · have hmem : (x, v (j.val + 2)) ∈ S := Finset.mem_filter.mpr ⟨by simp, hcmp⟩
          have hle := hp_min (x, v (j.val + 2)) hmem
          have hdist3 : cyclicDist (v (j.val + 2)) x = d - (j.val + 2) :=
            hdist_to_x (j.val + 2) (by omega)
          dsimp at hle
          omega
        · push Not at hcmp
          have hmem : (v (j.val + 1), y) ∈ S :=
            Finset.mem_filter.mpr ⟨by simp, lt_trans (lt_of_lt_of_le hlt hcmp) hbxa_y⟩
          have hle := hp_min (v (j.val + 1), y) hmem
          have hdist4 : cyclicDist y (v (j.val + 1)) = j.val + 1 :=
            hdist_from_y (j.val + 1) (by omega)
          dsimp at hle
          omega
      let u : Fin (r + 1) → ℝ := fun k ↦ w (v (k.val + 1))
      have hu_Icc : ∀ k : Fin (r + 1), u k ∈ Set.Icc 0 1 := fun k ↦ hw_Icc (v (k.val + 1))
      have hKb_le : komisarskiBound (r + 2) ≤ komisarskiBound n :=
        komisarskiBound_le_komisarskiBound (by omega) (by omega)
      rcases exists_chain_le_komisarskiBound hu_Icc with hc0 | ⟨j, hcj⟩ | hclast
      · refine ⟨v 0, ?_⟩
        rw [hv_step 0]
        exact (twoPoint_win_le_one_sub_right (hab (v 0)) h_first (hw₀ _) (hw₁ _) (hw₀ _)
          (hw₁ _)).trans (hc0.trans hKb_le)
      · refine ⟨v (j.val + 1), ?_⟩
        rw [hv_step (j.val + 1)]
        exact (twoPoint_win_le_one_sub_mul (h_mid j) (hw₀ _) (hw₁ _) (hw₀ _) (hw₁ _)).trans
          (hcj.trans hKb_le)
      · refine ⟨v (r + 1), ?_⟩
        rw [hv_step (r + 1)]
        exact (twoPoint_win_le_left (hab (v (r + 2))) h_last (hw₀ _) (hw₁ _) (hw₀ _)
          (hw₁ _)).trans (hclast.trans hKb_le)
  · have hall_le : ∀ x y : Fin n, a y ≤ b x := by
      intro x y
      by_contra! hlt
      exact hS ⟨(x, y), Finset.mem_filter.mpr ⟨by simp, hlt⟩⟩
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ a huniv_ne
    obtain ⟨i₂, _, hi₂_max⟩ := Finset.exists_max_image Finset.univ b huniv_ne
    have ha_i₁ : a (diceCyclicNext i₁) ≤ a i₁ := hi₁_max (diceCyclicNext i₁) (Finset.mem_univ _)
    have hb_i₂ : b (diceCyclicNext i₂) ≤ b i₂ := hi₂_max (diceCyclicNext i₂) (Finset.mem_univ _)
    let z : ℕ → Fin n := fun t ↦ (diceCyclicNext^[t]) i₁
    have hz_step : ∀ t : ℕ, diceCyclicNext (z t) = z (t + 1) :=
      fun t ↦ (Function.iterate_succ_apply' diceCyclicNext t i₁).symm
    rcases eq_or_ne i₂ i₁ with rfl | hi₁₂
    · rcases exists_doubly_constrained_cycle_le_komisarskiBound hn hw_Icc i₂ with h0 | ⟨t, ht⟩
      · refine ⟨z 0, ?_⟩
        rw [hz_step 0]
        exact (twoPoint_win_le_mul_one_sub (hab i₂) ha_i₁ hb_i₂
          (hw₀ _) (hw₁ _) (hw₀ _) (hw₁ _)).trans h0
      · refine ⟨z (t.val + 1), ?_⟩
        rw [hz_step (t.val + 1)]
        exact (twoPoint_win_le_one_sub_mul (hall_le _ _) (hw₀ _) (hw₁ _) (hw₀ _) (hw₁ _)).trans ht
    · let L : ℕ := cyclicDist i₁ i₂
      have hL_pos : 1 ≤ L := cyclicDist_pos_of_ne hi₁₂
      have hL_lt : L < n := cyclicDist_lt i₁ i₂
      have hzL : z L = i₂ := iterate_diceCyclicNext_cyclicDist i₁ i₂
      let r : ℕ := L - 1
      have hLr : L = r + 1 := by omega
      let u : Fin (r + 1) → ℝ := fun k ↦ w (z (k.val + 1))
      have hu_Icc : ∀ k : Fin (r + 1), u k ∈ Set.Icc 0 1 := fun k ↦ hw_Icc (z (k.val + 1))
      have hKb_le : komisarskiBound (r + 2) ≤ komisarskiBound n :=
        komisarskiBound_le_komisarskiBound (by omega) (by omega)
      rcases exists_chain_le_komisarskiBound hu_Icc with hc0 | ⟨j, hcj⟩ | hclast
      · refine ⟨z 0, ?_⟩
        rw [hz_step 0]
        exact (twoPoint_win_le_one_sub_right (hab i₁) ha_i₁ (hw₀ _) (hw₁ _) (hw₀ _)
          (hw₁ _)).trans (hc0.trans hKb_le)
      · refine ⟨z (j.val + 1), ?_⟩
        rw [hz_step (j.val + 1)]
        exact (twoPoint_win_le_one_sub_mul (hall_le _ _) (hw₀ _) (hw₁ _) (hw₀ _)
          (hw₁ _)).trans (hcj.trans hKb_le)
      · refine ⟨i₂, ?_⟩
        have hlast_u : u (Fin.last r) = w i₂ := by
          dsimp [u]
          rw [← hLr, hzL]
        rw [hlast_u] at hclast
        exact (twoPoint_win_le_left (hab (diceCyclicNext i₂)) hb_i₂ (hw₀ _) (hw₁ _) (hw₀ _)
          (hw₁ _)).trans (hclast.trans hKb_le)

private lemma pmfWinProb_eq_sum_pure_left {α : Type*} [LinearOrder α] {p : PMF α} {s : Finset α}
    (hp : ∀ x ∉ s, p x = 0) (q : PMF α) :
    pmfWinProb p q = ∑ x ∈ s, (p x).toReal * pmfWinProb (PMF.pure x) q := by
  have hbind : (p.bind fun x ↦ q.map fun y ↦ decide (x < y)) true =
      ∑ x ∈ s, p x * (q.map fun y ↦ decide (x < y)) true := by
    rw [PMF.bind_apply, tsum_eq_sum (s := s) fun x hx ↦ by simp [hp x hx]]
  rw [pmfWinProb_def, hbind, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top x) (PMF.apply_ne_top _ true)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, pmfWinProb_def, PMF.pure_bind]

private lemma pmfWinProb_eq_sum_pure_right {α : Type*} [LinearOrder α] (p : PMF α) {q : PMF α}
    {s : Finset α} (hq : ∀ y ∉ s, q y = 0) :
    pmfWinProb p q = ∑ y ∈ s, (q y).toReal * pmfWinProb p (PMF.pure y) := by
  have hcomm :
      (p.bind fun x ↦ q.map fun y ↦ decide (x < y)) =
        q.bind fun y ↦ p.map fun x ↦ decide (x < y) := by
    simp only [PMF.map]
    exact PMF.bind_comm p q fun x y ↦ PMF.pure (decide (x < y))
  have hbind : (q.bind fun y ↦ p.map fun x ↦ decide (x < y)) true =
      ∑ y ∈ s, q y * (p.map fun x ↦ decide (x < y)) true := by
    rw [PMF.bind_apply, tsum_eq_sum (s := s) fun y hy ↦ by simp [hq y hy]]
  rw [pmfWinProb_def, hcomm, hbind, ENNReal.toReal_sum fun y _ ↦
    ENNReal.mul_ne_top (q.apply_ne_top y) (PMF.apply_ne_top _ true)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, pmfWinProb_def]
  simp [PMF.map]

private lemma monotone_pmfWinProb_pure_right {α : Type*} [LinearOrder α] (p : PMF α) :
    Monotone (fun y : α ↦ pmfWinProb p (PMF.pure y)) := by
  intro y₁ y₂ hy
  dsimp only
  rw [pmfWinProb_pure_right, pmfWinProb_pure_right]
  have hmono : p.toOuterMeasure {a | a < y₁} ≤ p.toOuterMeasure {a | a < y₂} :=
    p.toOuterMeasure.mono fun a ha ↦ lt_of_lt_of_le ha hy
  have htop : p.toOuterMeasure {a | a < y₂} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun a ↦ Set.indicator_le_self _ p a).trans_eq p.tsum_coe
  exact ENNReal.toReal_mono htop hmono

private lemma antitone_pmfWinProb_pure_left {α : Type*} [LinearOrder α] (q : PMF α) :
    Antitone (fun x : α ↦ pmfWinProb (PMF.pure x) q) := by
  intro x₁ x₂ hx
  dsimp only
  rw [pmfWinProb_pure_left, pmfWinProb_pure_left]
  have hmono : q.toOuterMeasure {b | x₂ < b} ≤ q.toOuterMeasure {b | x₁ < b} :=
    q.toOuterMeasure.mono fun b hb ↦ lt_of_le_of_lt hx hb
  have htop : q.toOuterMeasure {b | x₁ < b} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun b ↦ Set.indicator_le_self _ q b).trans_eq q.tsum_coe
  exact ENNReal.toReal_mono htop hmono

private lemma exists_pmfWinProb_le_komisarskiBound_of_finset {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 3 ≤ n) (A : Fin n → PMF α) (S : Fin n → Finset α)
    (hsupp : ∀ (i : Fin n) (x : α), x ∉ S i → A i x = 0) :
    ∃ i : Fin n, pmfWinProb (A i) (A (diceCyclicNext i)) ≤ komisarskiBound n := by
  classical
  have hS_ne : ∀ i : Fin n, (S i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := (A i).support_nonempty
    refine ⟨x, ?_⟩
    by_contra hxS
    exact (A i).mem_support_iff x |>.mp hx (hsupp i x hxS)
  have hsum_one : ∀ i : Fin n, ∑ x ∈ S i, (A i x).toReal = 1 := by
    intro i
    have htsum : ∑ x ∈ S i, A i x = 1 := by
      rw [← (A i).tsum_coe, tsum_eq_sum fun x hx ↦ hsupp i x hx]
    rw [← ENNReal.toReal_sum fun x _ ↦ (A i).apply_ne_top x, htsum, ENNReal.toReal_one]
  suffices hstep : ∀ k : ℕ, k ≤ n →
      ∃ B : Fin n → PMF α,
        (∀ i : Fin n,
          pmfWinProb (A i) (A (diceCyclicNext i)) ≤ pmfWinProb (B i) (B (diceCyclicNext i))) ∧
        (∀ j : Fin n, k ≤ j.val → B j = A j) ∧
        (∀ i : Fin n, i.val < k →
          ∃ (a b : α) (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1),
            a ≤ b ∧ B i = twoPointPMF a b w hw₀ hw₁) by
    obtain ⟨B, hle, _, htwo⟩ := hstep n le_rfl
    have hchoose : ∀ i : Fin n,
        ∃ (a b : α) (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1),
          a ≤ b ∧ B i = twoPointPMF a b w hw₀ hw₁ :=
      fun i ↦ htwo i i.isLt
    choose a b w hw₀ hw₁ hab hBeq using hchoose
    obtain ⟨i, hi⟩ := exists_twoPoint_le_komisarskiBound hn a b hab w hw₀ hw₁
    exact ⟨i, (hle i).trans (by rwa [hBeq i, hBeq (diceCyclicNext i)])⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨A, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk1
    obtain ⟨B, hle, hunmod, htwo⟩ := ih (by omega)
    let idx : Fin n := ⟨k, hk1⟩
    have hidx_val : idx.val = k := rfl
    let prev : Fin n := diceCyclicPrev idx
    let next : Fin n := diceCyclicNext idx
    have hnext_ne : next ≠ idx := diceCyclicNext_ne_self_of_two_le (by omega) idx
    have hprev_ne : prev ≠ idx := by
      intro hp
      have hcongr := congrArg diceCyclicNext hp
      rw [diceCyclicNext_diceCyclicPrev] at hcongr
      exact hnext_ne hcongr.symm
    have hB_idx : B idx = A idx := hunmod idx le_rfl
    obtain ⟨x₁, _, x₂, _, t, ht_Icc, hx₁₂, hf_le, hg_le⟩ :=
      exists_twoPoint_pareto_le (hS_ne idx)
        (fun x _ ↦ ENNReal.toReal_nonneg (a := A idx x))
        (hsum_one idx)
        (monotone_pmfWinProb_pure_right (B prev))
        (antitone_pmfWinProb_pure_left (B next))
    let P_idx : PMF α := twoPointPMF x₁ x₂ t ht_Icc.1 ht_Icc.2
    refine ⟨Function.update B idx P_idx, ?_, ?_, ?_⟩
    · intro i
      refine (hle i).trans ?_
      by_cases hi : i = idx
      · subst hi
        rw [Function.update_self, Function.update_of_ne hnext_ne, hB_idx,
          pmfWinProb_eq_sum_pure_left (hsupp idx), pmfWinProb_twoPointPMF_left]
        exact hg_le
      · by_cases hni : diceCyclicNext i = idx
        · have hiprev : i = prev := by
            dsimp [prev]
            rw [← hni, diceCyclicPrev_diceCyclicNext]
          subst hiprev
          rw [diceCyclicNext_diceCyclicPrev, Function.update_of_ne hprev_ne,
            Function.update_self, hB_idx, pmfWinProb_eq_sum_pure_right (B prev) (hsupp idx),
            pmfWinProb_twoPointPMF_right]
          exact hf_le
        · rw [Function.update_of_ne hi, Function.update_of_ne hni]
    · intro j hj
      have hj_ne : j ≠ idx := fun h ↦ by rw [h, hidx_val] at hj; omega
      rw [Function.update_of_ne hj_ne]
      exact hunmod j (by omega)
    · intro i hi
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with hik | hilt
      · have hi_eq : i = idx := Fin.ext hik
        subst hi_eq
        exact ⟨x₁, x₂, t, ht_Icc.1, ht_Icc.2, hx₁₂, Function.update_self idx P_idx B⟩
      · have hi_ne : i ≠ idx := fun h ↦ by rw [h, hidx_val] at hilt; omega
        rw [Function.update_of_ne hi_ne]
        exact htwo i hilt

/-- **Bogdanov–Komisarski Upper Bound Theorem**: for every linearly ordered type `α`, every integer
`3 ≤ n`, and every `n`-tuple of probability mass functions `A : Fin n → PMF α`, at least one cyclic
pairwise winning probability satisfies
`pmfWinProb (A i) (A (diceCyclicNext i)) ≤ komisarskiBound n`. -/
theorem exists_pmfWinProb_le_komisarskiBound {α : Type*} [LinearOrder α] {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → PMF α) :
    ∃ i : Fin n, pmfWinProb (A i) (A (diceCyclicNext i)) ≤ komisarskiBound n := by
  by_contra! hgt
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ε : ℝ :=
    Finset.univ.inf' huniv_ne fun i ↦ pmfWinProb (A i) (A (diceCyclicNext i)) - komisarskiBound n
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact sub_pos.mpr (hgt i)
  have hε_le : ∀ i : Fin n, komisarskiBound n + ε ≤ pmfWinProb (A i) (A (diceCyclicNext i)) := by
    intro i
    have hinf := Finset.inf'_le
      (fun j ↦ pmfWinProb (A j) (A (diceCyclicNext j)) - komisarskiBound n) (Finset.mem_univ i)
    linarith
  set δ : ℝ := ε / 3 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  choose s hs_supp hs_mass using fun i : Fin n ↦ exists_finset_sum_toReal_gt (A i) hδ_pos
  have hs_supp' : ∀ i : Fin n, ∃ a ∈ (s i : Set α), a ∈ (A i).support := by
    intro i
    rcases hs_supp i with ⟨a, ha₁, ha₂⟩
    exact ⟨a, Finset.mem_coe.mpr ha₁, ha₂⟩
  let A' : Fin n → PMF α := fun i ↦ (A i).filter (s i) (hs_supp' i)
  obtain ⟨i, hi_le⟩ := exists_pmfWinProb_le_komisarskiBound_of_finset hn A' s
    fun j x hx ↦ PMF.filter_apply_eq_zero_of_notMem (hs_supp' j) (Finset.mem_coe.not.mpr hx)
  have happrox := pmfWinProb_le_pmfWinProb_filter_add (A i) (A (diceCyclicNext i))
    (hs_supp' i) (hs_supp' (diceCyclicNext i))
  have hm₁ := hs_mass i
  have hm₂ := hs_mass (diceCyclicNext i)
  have hlo := hε_le i
  change pmfWinProb (A i) (A (diceCyclicNext i)) ≤
      pmfWinProb (A' i) (A' (diceCyclicNext i)) +
        (1 - ∑ a ∈ s i, (A i a).toReal) +
        (1 - ∑ b ∈ s (diceCyclicNext i), (A (diceCyclicNext i) b).toReal) at happrox
  linarith

/-- **Bogdanov–Komisarski Bound for Balanced `PMF` Tuples**: for any `3 ≤ n` and any balanced
`n`-tuple `A : Fin n → PMF α` on a linearly ordered type `α`,
`tupleWinProb A ≤ komisarskiBound n`. -/
theorem IsBalancedPMFTuple.tupleWinProb_le_komisarskiBound {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 3 ≤ n) {A : Fin n → PMF α} (hA : IsBalancedPMFTuple A) :
    tupleWinProb A ≤ komisarskiBound n := by
  obtain ⟨i, hi⟩ := exists_pmfWinProb_le_komisarskiBound hn A
  rwa [hA.tupleWinProb_eq i]

/-- **Bogdanov–Komisarski Bound for Balanced Uniform Dice**: for any `3 ≤ n` and any balanced
`n`-tuple of discrete uniform dice `D : Fin n → UniformDie α` on a linearly ordered type `α`,
`diceWinProb D ≤ komisarskiBound n`. -/
theorem IsBalancedDice.diceWinProb_le_komisarskiBound {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 3 ≤ n) {D : Fin n → UniformDie α} (hD : IsBalancedDice D) :
    diceWinProb D ≤ komisarskiBound n := by
  obtain ⟨i, hi⟩ := exists_pmfWinProb_le_komisarskiBound hn fun i ↦ (D i).toPMF
  rw [hD.diceWinProb_eq i, UniformDie.winProb_def]
  exact hi

end BogdanovKomisarski

end PaperLib.ProbabilityTheory
