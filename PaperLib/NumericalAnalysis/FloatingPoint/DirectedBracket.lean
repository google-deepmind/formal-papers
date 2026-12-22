module

public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRoundingExt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CESTAC Directed-Bracket Midpoints and Stochastic-Rounding Distributions

This module develops bracket distributions on the radix-2 precision-$p$ directed-rounding interval
`[roundDownBinade p x, roundUpBinade p x]` from
`PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding`: the CESTAC equal-weight bracket
midpoint (`cestacRoundingMean`) and the stochastic-rounding selection probability and expectation
(`stochasticRoundingProb`, `stochasticRoundingMean`). We prove exact unbiasedness of stochastic
rounding, characterize when the CESTAC midpoint is unbiased, establish half-ULP and
`FloatingPoint.unitRoundoff` relative-error bounds bridging to `FloatingPoint.IsFloatRound`, and
provide explicit IEEE-754 binary64 strict-bracket and exact-grid witnesses under standard Lean
axioms.

## Main declarations

- `FloatingPoint.cestacRoundingMean`, `FloatingPoint.stochasticRoundingProb`,
  `FloatingPoint.stochasticRoundingMean`, and their `_def` / `@[simp, grind =]` evaluation,
  negation, and power-of-two scaling API.
- `FloatingPoint.stochasticRoundingProb_mem_Icc`, `FloatingPoint.stochasticRoundingMean_eq_self`,
  `FloatingPoint.cestacRoundingMean_eq_self_iff`,
  `FloatingPoint.cestacRoundingMean_eq_self_iff_prob_half`,
  `FloatingPoint.cestacRoundingMean_mem_bracket`,
  `FloatingPoint.abs_cestacRoundingMean_sub_le_half_ulp`,
  `FloatingPoint.isFloatRound_cestacRoundingMean`,
  `FloatingPoint.stochasticRoundingProb_of_isBinaryFloat`.
- `FloatingPoint.roundDownBinade_binary64_witness`,
  `FloatingPoint.roundUpBinade_binary64_witness`,
  `FloatingPoint.stochasticRoundingProb_binary64_witness`,
  `FloatingPoint.exists_strict_directed_bracket_binary64`,
  `FloatingPoint.isBinaryFloat_binary64_one_add_machineEps`,
  `FloatingPoint.roundDownBinade_binary64_one_add_machineEps`,
  `FloatingPoint.roundUpBinade_binary64_one_add_machineEps`,
  `FloatingPoint.directedRound_binary64_one_add_machineEps`,
  `FloatingPoint.cestacRoundingMean_binary64_one_add_machineEps`,
  `FloatingPoint.stochasticRoundingProb_binary64_one_add_machineEps`.

## References

* Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*,
  arXiv:2607.25494 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Bracket midpoint and stochastic-rounding definitions -/

section Definitions

/-- CESTAC equal-weight bracket mean `(roundDownBinade p x + roundUpBinade p x) / 2`. -/
noncomputable def cestacRoundingMean (p : ℕ) (x : ℝ) : ℝ :=
  (roundDownBinade p x + roundUpBinade p x) / 2

/-- Upward-rounding probability `(x - RD(x)) / (RU(x) - RD(x))` for stochastic rounding on the
precision-`p` binade bracket, returning `0` when the bracket is degenerate (`RU(x) = RD(x)`). -/
noncomputable def stochasticRoundingProb (p : ℕ) (x : ℝ) : ℝ :=
  if roundUpBinade p x = roundDownBinade p x then 0
  else (x - roundDownBinade p x) / (roundUpBinade p x - roundDownBinade p x)

/-- Expected value of stochastic rounding on the precision-`p` binade bracket
`[roundDownBinade p x, roundUpBinade p x]`. -/
noncomputable def stochasticRoundingMean (p : ℕ) (x : ℝ) : ℝ :=
  (1 - stochasticRoundingProb p x) * roundDownBinade p x +
    stochasticRoundingProb p x * roundUpBinade p x

/-- Definitional expansion of `FloatingPoint.cestacRoundingMean`. -/
theorem cestacRoundingMean_def (p : ℕ) (x : ℝ) :
    cestacRoundingMean p x = (roundDownBinade p x + roundUpBinade p x) / 2 := by rfl

/-- Definitional expansion of `FloatingPoint.stochasticRoundingProb`. -/
theorem stochasticRoundingProb_def (p : ℕ) (x : ℝ) :
    stochasticRoundingProb p x =
      if roundUpBinade p x = roundDownBinade p x then 0
      else (x - roundDownBinade p x) / (roundUpBinade p x - roundDownBinade p x) := by rfl

/-- Definitional expansion of `FloatingPoint.stochasticRoundingMean`. -/
theorem stochasticRoundingMean_def (p : ℕ) (x : ℝ) :
    stochasticRoundingMean p x =
      (1 - stochasticRoundingProb p x) * roundDownBinade p x +
        stochasticRoundingProb p x * roundUpBinade p x := by rfl

/-- The CESTAC bracket mean vanishes at `0`. -/
@[simp, grind =] theorem cestacRoundingMean_zero (p : ℕ) : cestacRoundingMean p 0 = 0 := by
  simp [cestacRoundingMean_def]

/-- The stochastic-rounding upward probability vanishes at `0`. -/
@[simp, grind =] theorem stochasticRoundingProb_zero (p : ℕ) :
    stochasticRoundingProb p 0 = 0 := by simp [stochasticRoundingProb_def]

/-- Odd symmetry of `cestacRoundingMean`: `cestacRoundingMean p (-x) = -cestacRoundingMean p x`. -/
@[simp, grind =] theorem cestacRoundingMean_neg (p : ℕ) (x : ℝ) :
    cestacRoundingMean p (-x) = -cestacRoundingMean p x := by
  rw [cestacRoundingMean_def, cestacRoundingMean_def, roundDownBinade_neg, roundUpBinade_neg]
  ring

/-- Scaling equivariance of `cestacRoundingMean` under powers of two. -/
theorem cestacRoundingMean_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    cestacRoundingMean p (x * (2 : ℝ) ^ k) = cestacRoundingMean p x * (2 : ℝ) ^ k := by
  rw [cestacRoundingMean_def, cestacRoundingMean_def, roundDownBinade_mul_zpow_two,
    roundUpBinade_mul_zpow_two]
  ring

end Definitions

/-! ### CESTAC vs stochastic-rounding bracket distributions -/

section CestacVsStochasticRounding

/-- The stochastic-rounding upward probability lies in the closed unit interval `[0, 1]`. -/
theorem stochasticRoundingProb_mem_Icc (p : ℕ) (x : ℝ) :
    stochasticRoundingProb p x ∈ Set.Icc 0 1 := by
  rw [stochasticRoundingProb_def]
  split_ifs with heq
  · exact ⟨le_rfl, zero_le_one⟩
  · have hle := roundDownBinade_le p x
    have hup := le_roundUpBinade p x
    have hwid_pos : 0 < roundUpBinade p x - roundDownBinade p x :=
      sub_pos.mpr (lt_of_le_of_ne (le_trans hle hup) (Ne.symm heq))
    exact ⟨div_nonneg (sub_nonneg.mpr hle) hwid_pos.le,
      (div_le_one hwid_pos).mpr (sub_le_sub_right hup _)⟩

/-- Stochastic rounding is an unbiased estimator for every precision `p` and every real `x`:
its expected value equals `x`. -/
@[simp, grind =] theorem stochasticRoundingMean_eq_self (p : ℕ) (x : ℝ) :
    stochasticRoundingMean p x = x := by
  rw [stochasticRoundingMean_def, stochasticRoundingProb_def]
  split_ifs with heq
  · have hle := roundDownBinade_le p x
    have hup := le_roundUpBinade p x
    have hdx : roundDownBinade p x = x := le_antisymm hle (heq ▸ hup)
    have hux : roundUpBinade p x = x := heq.trans hdx
    rw [hdx, hux]; ring
  · have hwid_ne : roundUpBinade p x - roundDownBinade p x ≠ 0 := sub_ne_zero.mpr heq
    field_simp [hwid_ne]; ring

/-- Characterization of unbiasedness for the CESTAC equal-weight bracket mean:
`cestacRoundingMean p x = x` holds if and only if the bracket collapses or `x` is its midpoint. -/
theorem cestacRoundingMean_eq_self_iff (p : ℕ) (x : ℝ) :
    cestacRoundingMean p x = x ↔
      roundUpBinade p x = roundDownBinade p x ∨
        x = (roundDownBinade p x + roundUpBinade p x) / 2 := by
  rw [cestacRoundingMean_def]
  refine ⟨fun h ↦ Or.inr h.symm, fun h ↦ ?_⟩
  rcases h with heq | hmid
  · have hdx : roundDownBinade p x = x :=
      le_antisymm (roundDownBinade_le p x) (heq ▸ le_roundUpBinade p x)
    rw [heq, hdx]; ring
  · exact hmid.symm

/-- For `1 ≤ p`, the CESTAC mean equals `x` if and only if `x` is an exact binary float or the
stochastic-rounding upward probability at `x` is `1 / 2`. -/
theorem cestacRoundingMean_eq_self_iff_prob_half {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    cestacRoundingMean p x = x ↔ IsBinaryFloat p x ∨ stochasticRoundingProb p x = 1 / 2 := by
  rw [cestacRoundingMean_eq_self_iff, roundUpBinade_eq_roundDownBinade_iff hp]
  constructor
  · rintro (hx | hmid)
    · exact Or.inl hx
    · by_cases hbin : IsBinaryFloat p x
      · exact Or.inl hbin
      · refine Or.inr ?_
        rw [stochasticRoundingProb_def]
        split_ifs with heq
        · exact absurd ((roundUpBinade_eq_roundDownBinade_iff hp).mp heq) hbin
        · have hwid_ne : roundUpBinade p x - roundDownBinade p x ≠ 0 := sub_ne_zero.mpr heq
          have hnum : x - roundDownBinade p x = (roundUpBinade p x - roundDownBinade p x) / 2 := by
            linarith
          rw [hnum]
          field_simp [hwid_ne]
  · rintro (hx | hhalf)
    · exact Or.inl hx
    · refine Or.inr ?_
      rw [stochasticRoundingProb_def] at hhalf
      split_ifs at hhalf with heq
      · norm_num at hhalf
      · have hwid_ne : roundUpBinade p x - roundDownBinade p x ≠ 0 := sub_ne_zero.mpr heq
        rw [div_eq_iff hwid_ne] at hhalf
        linarith

/-- The CESTAC mean always lies inside the directed-rounding bracket. -/
theorem cestacRoundingMean_mem_bracket (p : ℕ) (x : ℝ) :
    roundDownBinade p x ≤ cestacRoundingMean p x ∧
      cestacRoundingMean p x ≤ roundUpBinade p x := by
  have hdu := roundDownBinade_le_roundUpBinade p x
  rw [cestacRoundingMean_def]
  constructor <;> linarith

/-- The CESTAC mean approximates `x` within half a ULP:
`|cestacRoundingMean p x - x| ≤ binadeUlp p x / 2`. -/
theorem abs_cestacRoundingMean_sub_le_half_ulp (p : ℕ) (x : ℝ) :
    |cestacRoundingMean p x - x| ≤ binadeUlp p x / 2 := by
  have hle := roundDownBinade_le p x
  have hup := le_roundUpBinade p x
  have hwid := roundUpBinade_sub_roundDownBinade_le_ulp p x
  rw [cestacRoundingMean_def, abs_le]
  constructor <;> linarith

/-- Bridge to `FloatingPoint.IsFloatRound`: `cestacRoundingMean p x` satisfies the standard
relative error bound at `unitRoundoff p = 2 ^ (-p)`. -/
theorem isFloatRound_cestacRoundingMean (p : ℕ) (x : ℝ) :
    IsFloatRound (unitRoundoff p) x (cestacRoundingMean p x) := by
  by_cases hx : x = 0
  · subst hx; rw [cestacRoundingMean_zero]; exact isFloatRound_self (unitRoundoff_pos p).le 0
  · rw [isFloatRound_iff]
    refine ⟨(cestacRoundingMean p x - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact le_trans (abs_cestacRoundingMean_sub_le_half_ulp p x)
      (half_binadeUlp_le_unitRoundoff_mul_abs p x)

/-- At any exact binary float (`1 ≤ p`), `stochasticRoundingProb p x = 0`. -/
theorem stochasticRoundingProb_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : stochasticRoundingProb p x = 0 := by
  rw [stochasticRoundingProb_def]
  exact ite_eq_left_iff.mpr fun hne ↦
    absurd ((roundUpBinade_eq_roundDownBinade_iff hp).mpr hx) hne

end CestacVsStochasticRounding

/-! ### IEEE-754 binary64 strict-bracket and fixed-point witnesses -/

section Binary64Witnesses

private lemma binadeExponent_one_add_three_mul :
    binadeExponent (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) = 0 := by
  have hxpos : 0 < 1 + 3 * (2 : ℝ) ^ (-54 : ℤ) := by norm_num
  rw [binadeExponent_eq_iff hxpos.ne', abs_of_pos hxpos]
  norm_num

private lemma binadeUlp_binary64_witness :
    binadeUlp 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) = (2 : ℝ) ^ (-52 : ℤ) := by
  have hxpos : 0 < 1 + 3 * (2 : ℝ) ^ (-54 : ℤ) := by norm_num
  rw [binadeUlp_of_ne_zero 53 hxpos.ne', binadeExponent_one_add_three_mul]
  norm_num

/-- Downward rounding at the binary64 non-midpoint witness `1 + 3 * 2 ^ (-54)` evaluates to `1`. -/
theorem roundDownBinade_binary64_witness :
    roundDownBinade 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) = 1 := by
  have hxpos : 0 < 1 + 3 * (2 : ℝ) ^ (-54 : ℤ) := by norm_num
  have hdiv : (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) / binadeUlp 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) =
      ((2 ^ 52 : ℤ) : ℝ) + 3 / 4 := by
    rw [binadeUlp_binary64_witness]; norm_num
  have hfl : Int.floor
      ((1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) / binadeUlp 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ))) =
      (2 ^ 52 : ℤ) := by
    rw [hdiv, Int.floor_eq_iff]
    norm_num
  rw [roundDownBinade_of_ne_zero 53 hxpos.ne', hfl, binadeUlp_binary64_witness]
  norm_num

/-- Upward rounding at the binary64 non-midpoint witness `1 + 3 * 2 ^ (-54)` evaluates to
`1 + 2 ^ (-52)`. -/
theorem roundUpBinade_binary64_witness :
    roundUpBinade 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
  have hxpos : 0 < 1 + 3 * (2 : ℝ) ^ (-54 : ℤ) := by norm_num
  have hdiv : (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) / binadeUlp 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) =
      ((2 ^ 52 : ℤ) : ℝ) + 3 / 4 := by
    rw [binadeUlp_binary64_witness]; norm_num
  have hcl : Int.ceil
      ((1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) / binadeUlp 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ))) =
      (2 ^ 52 + 1 : ℤ) := by
    rw [hdiv, Int.ceil_eq_iff]
    norm_num
  rw [roundUpBinade_of_ne_zero 53 hxpos.ne', hcl, binadeUlp_binary64_witness]
  norm_num

/-- The stochastic-rounding upward probability at `1 + 3 * 2 ^ (-54)` is `3 / 4`. -/
theorem stochasticRoundingProb_binary64_witness :
    stochasticRoundingProb 53 (1 + 3 * (2 : ℝ) ^ (-54 : ℤ)) = 3 / 4 := by
  rw [stochasticRoundingProb_def, roundUpBinade_binary64_witness,
    roundDownBinade_binary64_witness]
  norm_num

/-- Non-vacuity witness separating stochastic rounding from CESTAC on IEEE-754 binary64:
at `x = 1 + 3 * 2 ^ (-54)`, the bracket is strict, CESTAC is biased, and stochastic rounding
recovers `x` in expectation. -/
theorem exists_strict_directed_bracket_binary64 :
    ∃ x : ℝ, roundDownBinade 53 x < x ∧ x < roundUpBinade 53 x ∧
      cestacRoundingMean 53 x ≠ x ∧ stochasticRoundingMean 53 x = x := by
  refine ⟨1 + 3 * (2 : ℝ) ^ (-54 : ℤ), ?_, ?_, ?_, stochasticRoundingMean_eq_self 53 _⟩
  · rw [roundDownBinade_binary64_witness]; norm_num
  · rw [roundUpBinade_binary64_witness]; norm_num
  · rw [cestacRoundingMean_def, roundDownBinade_binary64_witness, roundUpBinade_binary64_witness]
    norm_num

/-- Exact binary64 grid membership of `1 + 2 ^ (-52)`. -/
theorem isBinaryFloat_binary64_one_add_machineEps :
    IsBinaryFloat 53 (1 + (2 : ℝ) ^ (-52 : ℤ)) := by
  have heps : (2 : ℝ) ^ (-52 : ℤ) = machineEps 53 := by rw [machineEps_def]; norm_num
  rw [heps]
  exact isBinaryFloat_one_add_machineEps (by omega)

/-- Exact fixed-point property for `roundDownBinade 53` at `1 + 2 ^ (-52)`. -/
theorem roundDownBinade_binary64_one_add_machineEps :
    roundDownBinade 53 (1 + (2 : ℝ) ^ (-52 : ℤ)) = 1 + (2 : ℝ) ^ (-52 : ℤ) :=
  roundDownBinade_eq_self_of_isBinaryFloat (by omega)
    isBinaryFloat_binary64_one_add_machineEps

/-- Exact fixed-point property for `roundUpBinade 53` at `1 + 2 ^ (-52)`. -/
theorem roundUpBinade_binary64_one_add_machineEps :
    roundUpBinade 53 (1 + (2 : ℝ) ^ (-52 : ℤ)) = 1 + (2 : ℝ) ^ (-52 : ℤ) :=
  roundUpBinade_eq_self_of_isBinaryFloat (by omega)
    isBinaryFloat_binary64_one_add_machineEps

/-- Exact fixed-point property for `directedRound 53` at `1 + 2 ^ (-52)`. -/
theorem directedRound_binary64_one_add_machineEps (up : Bool) :
    directedRound 53 up (1 + (2 : ℝ) ^ (-52 : ℤ)) = 1 + (2 : ℝ) ^ (-52 : ℤ) :=
  directedRound_eq_self_of_isBinaryFloat (by omega) up
    isBinaryFloat_binary64_one_add_machineEps

/-- Exact fixed-point property for `cestacRoundingMean 53` at `1 + 2 ^ (-52)`. -/
theorem cestacRoundingMean_binary64_one_add_machineEps :
    cestacRoundingMean 53 (1 + (2 : ℝ) ^ (-52 : ℤ)) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
  rw [cestacRoundingMean_def, roundDownBinade_binary64_one_add_machineEps,
    roundUpBinade_binary64_one_add_machineEps]
  ring

/-- The stochastic-rounding upward probability vanishes at the exact binary64 float
`1 + 2 ^ (-52)`. -/
theorem stochasticRoundingProb_binary64_one_add_machineEps :
    stochasticRoundingProb 53 (1 + (2 : ℝ) ^ (-52 : ℤ)) = 0 :=
  stochasticRoundingProb_of_isBinaryFloat (by omega)
    isBinaryFloat_binary64_one_add_machineEps

end Binary64Witnesses

end FloatingPoint
