module

public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Directed Floating-Point Rounding and ULP Brackets

This module provides `roundDownBinade`, `roundUpBinade`, and Boolean-dispatched `directedRound`
as wrappers around `FloatingPoint.rdBinade` and `FloatingPoint.ruBinade` from
`PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding`, exposing symmetric bracketing,
monotonicity, grid-closure, fixed-point, ULP bracket width, and `FloatingPoint.IsFloatRound`
relative-error APIs together with IEEE-754 binary64 boundary witnesses under standard Lean axioms.

## Main declarations

- `FloatingPoint.roundDownBinade`, `FloatingPoint.roundUpBinade`, `FloatingPoint.directedRound`,
  `FloatingPoint.roundDownBinade_eq_rdBinade`, `FloatingPoint.roundUpBinade_eq_ruBinade`,
  and their `_def` / `@[simp, grind =]` evaluation API.
- `FloatingPoint.roundUpBinade_neg`, `FloatingPoint.roundDownBinade_neg`,
  `FloatingPoint.directedRound_neg`, `FloatingPoint.roundDownBinade_mul_zpow_two`,
  `FloatingPoint.roundUpBinade_mul_zpow_two`, `FloatingPoint.directedRound_mul_zpow_two`.
- `FloatingPoint.roundDownBinade_le`, `FloatingPoint.le_roundUpBinade`,
  `FloatingPoint.roundDownBinade_le_roundUpBinade`, `FloatingPoint.roundDownBinade_mem_binade`,
  `FloatingPoint.roundUpBinade_mem_closed_binade`, `FloatingPoint.roundDownBinade_mono`,
  `FloatingPoint.roundUpBinade_mono`, `FloatingPoint.directedRound_mono`.
- `FloatingPoint.isBinaryFloat_roundDownBinade`, `FloatingPoint.isBinaryFloat_roundUpBinade`,
  `FloatingPoint.isBinaryFloat_directedRound`,
  `FloatingPoint.roundDownBinade_eq_self_of_isBinaryFloat`,
  `FloatingPoint.roundUpBinade_eq_self_of_isBinaryFloat`,
  `FloatingPoint.directedRound_eq_self_of_isBinaryFloat`,
  `FloatingPoint.roundDownBinade_eq_self_iff`, `FloatingPoint.roundUpBinade_eq_self_iff`,
  `FloatingPoint.directedRound_eq_self_iff`, `FloatingPoint.roundDownBinade_idem`,
  `FloatingPoint.roundUpBinade_idem`, `FloatingPoint.roundDownBinade_zpow_two`,
  `FloatingPoint.roundUpBinade_zpow_two`, `FloatingPoint.roundUpBinade_eq_roundDownBinade_iff`.
- `FloatingPoint.roundUpBinade_sub_roundDownBinade_le_ulp`,
  `FloatingPoint.roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat`,
  `FloatingPoint.roundUpBinade_sub_roundDownBinade_eq_ulp_of_not_isBinaryFloat`,
  `FloatingPoint.abs_roundDownBinade_sub_le_ulp`,
  `FloatingPoint.abs_roundUpBinade_sub_le_ulp`,
  `FloatingPoint.abs_directedRound_sub_le_ulp`,
  `FloatingPoint.binadeUlp_le_machineEps_mul_abs`,
  `FloatingPoint.isFloatRound_roundDownBinade`, `FloatingPoint.isFloatRound_roundUpBinade`,
  `FloatingPoint.isFloatRound_directedRound`.
- `FloatingPoint.roundUpBinade_binary64_near_two`,
  `FloatingPoint.roundDownBinade_binary64_near_two`,
  `FloatingPoint.roundDownBinade_binary64_near_neg_two`.

## References

* Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*,
  arXiv:2607.25494 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Directed rounding definitions and evaluation API -/

section Definitions

/-- Radix-2 precision-`p` directed rounding toward `-∞` (`RD`), equal to
`FloatingPoint.rdBinade p x`. -/
@[expose] noncomputable def roundDownBinade (p : ℕ) (x : ℝ) : ℝ :=
  rdBinade p x

/-- Radix-2 precision-`p` directed rounding toward `+∞` (`RU`), equal to
`FloatingPoint.ruBinade p x`. -/
@[expose] noncomputable def roundUpBinade (p : ℕ) (x : ℝ) : ℝ :=
  ruBinade p x

/-- Radix-2 precision-`p` directed rounding parameterized by direction `up : Bool`
(`true` for round-up `RU`, `false` for round-down `RD`). -/
@[expose] noncomputable def directedRound (p : ℕ) (up : Bool) (x : ℝ) : ℝ :=
  if up then roundUpBinade p x else roundDownBinade p x

/-- Identification of `roundDownBinade` with canonical `FloatingPoint.rdBinade`. -/
theorem roundDownBinade_eq_rdBinade (p : ℕ) (x : ℝ) :
    roundDownBinade p x = rdBinade p x := rfl

/-- Identification of `roundUpBinade` with canonical `FloatingPoint.ruBinade`. -/
theorem roundUpBinade_eq_ruBinade (p : ℕ) (x : ℝ) :
    roundUpBinade p x = ruBinade p x := rfl

/-- Definitional expansion of `FloatingPoint.roundDownBinade`. -/
theorem roundDownBinade_def (p : ℕ) (x : ℝ) :
    roundDownBinade p x =
      if x = 0 then 0 else (Int.floor (x / binadeUlp p x) : ℝ) * binadeUlp p x :=
  rdBinade_def p x

/-- Definitional expansion of `FloatingPoint.roundUpBinade`. -/
theorem roundUpBinade_def (p : ℕ) (x : ℝ) :
    roundUpBinade p x =
      if x = 0 then 0 else (Int.ceil (x / binadeUlp p x) : ℝ) * binadeUlp p x :=
  ruBinade_def p x

/-- Definitional expansion of `FloatingPoint.directedRound`. -/
theorem directedRound_def (p : ℕ) (up : Bool) (x : ℝ) :
    directedRound p up x = if up then roundUpBinade p x else roundDownBinade p x := by rfl

/-- Downward directed rounding fixes `0`. -/
@[simp, grind =] theorem roundDownBinade_zero (p : ℕ) : roundDownBinade p 0 = 0 :=
  rdBinade_zero p

/-- Upward directed rounding fixes `0`. -/
@[simp, grind =] theorem roundUpBinade_zero (p : ℕ) : roundUpBinade p 0 = 0 :=
  ruBinade_zero p

/-- Evaluation of `roundDownBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem roundDownBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    roundDownBinade p x = (Int.floor (x / binadeUlp p x) : ℝ) * binadeUlp p x :=
  rdBinade_of_ne_zero p hx

/-- Evaluation of `roundUpBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem roundUpBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    roundUpBinade p x = (Int.ceil (x / binadeUlp p x) : ℝ) * binadeUlp p x :=
  ruBinade_of_ne_zero p hx

/-- `directedRound p true` coincides with `roundUpBinade p`. -/
@[simp, grind =] theorem directedRound_true (p : ℕ) (x : ℝ) :
    directedRound p true x = roundUpBinade p x := by simp [directedRound_def]

/-- `directedRound p false` coincides with `roundDownBinade p`. -/
@[simp, grind =] theorem directedRound_false (p : ℕ) (x : ℝ) :
    directedRound p false x = roundDownBinade p x := by simp [directedRound_def]

/-- Directed rounding in either direction fixes `0`. -/
@[simp, grind =] theorem directedRound_zero (p : ℕ) (up : Bool) :
    directedRound p up 0 = 0 := by cases up <;> simp

end Definitions

/-! ### Negation duality and power-of-two scaling -/

section SymmetryScaling

/-- Negation duality for upward directed rounding: `roundUpBinade p (-x) = -roundDownBinade p x`. -/
@[simp, grind =] theorem roundUpBinade_neg (p : ℕ) (x : ℝ) :
    roundUpBinade p (-x) = -roundDownBinade p x :=
  ruBinade_neg p x

/-- Negation duality for downward directed rounding:
`roundDownBinade p (-x) = -roundUpBinade p x`. -/
@[simp, grind =] theorem roundDownBinade_neg (p : ℕ) (x : ℝ) :
    roundDownBinade p (-x) = -roundUpBinade p x :=
  rdBinade_neg p x

/-- Negation duality for parameterized directed rounding: negating the input flips the rounding
direction and negates the output. -/
@[simp, grind =] theorem directedRound_neg (p : ℕ) (up : Bool) (x : ℝ) :
    directedRound p up (-x) = -directedRound p (!up) x := by
  cases up <;> simp

/-- Scaling equivariance of `roundDownBinade` under powers of two. -/
theorem roundDownBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    roundDownBinade p (x * (2 : ℝ) ^ k) = roundDownBinade p x * (2 : ℝ) ^ k :=
  rdBinade_mul_zpow_two p x k

/-- Scaling equivariance of `roundUpBinade` under powers of two. -/
theorem roundUpBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    roundUpBinade p (x * (2 : ℝ) ^ k) = roundUpBinade p x * (2 : ℝ) ^ k :=
  ruBinade_mul_zpow_two p x k

/-- Scaling equivariance of `directedRound` under powers of two. -/
theorem directedRound_mul_zpow_two (p : ℕ) (up : Bool) (x : ℝ) (k : ℤ) :
    directedRound p up (x * (2 : ℝ) ^ k) = directedRound p up x * (2 : ℝ) ^ k := by
  cases up
  · simp [roundDownBinade_mul_zpow_two]
  · simp [roundUpBinade_mul_zpow_two]

end SymmetryScaling

/-! ### Bracketing, binade bounds, and monotonicity -/

section BracketingMonotonicity

/-- Lower bracket inequality: `roundDownBinade p x ≤ x` for all `p` and `x`. -/
theorem roundDownBinade_le (p : ℕ) (x : ℝ) : roundDownBinade p x ≤ x :=
  rdBinade_le_self p x

/-- Upper bracket inequality: `x ≤ roundUpBinade p x` for all `p` and `x`. -/
theorem le_roundUpBinade (p : ℕ) (x : ℝ) : x ≤ roundUpBinade p x :=
  le_ruBinade_self p x

/-- Directed rounding bracket ordering: `roundDownBinade p x ≤ roundUpBinade p x`. -/
theorem roundDownBinade_le_roundUpBinade (p : ℕ) (x : ℝ) :
    roundDownBinade p x ≤ roundUpBinade p x :=
  rdBinade_le_ruBinade p x

/-- For `1 ≤ p` and `0 < x`, `roundDownBinade p x` lies in
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1))`. -/
theorem roundDownBinade_mem_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ roundDownBinade p x ∧
      roundDownBinade p x < (2 : ℝ) ^ (binadeExponent x + 1) :=
  rdBinade_mem_binade hp hx

/-- For `1 ≤ p` and `0 < x`, `roundUpBinade p x` stays in the closed binade
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1)]`. -/
theorem roundUpBinade_mem_closed_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ roundUpBinade p x ∧
      roundUpBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) :=
  ruBinade_mem_closed_binade hp hx

/-- `roundDownBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem roundDownBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (roundDownBinade p) :=
  rdBinade_mono hp

/-- `roundUpBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem roundUpBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (roundUpBinade p) :=
  ruBinade_mono hp

/-- `directedRound p up` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem directedRound_mono {p : ℕ} (hp : 1 ≤ p) (up : Bool) : Monotone (directedRound p up) := by
  intro x y hxy
  cases up
  · exact roundDownBinade_mono hp hxy
  · exact roundUpBinade_mono hp hxy

end BracketingMonotonicity

/-! ### Binary grid membership and fixed points -/

section GridMembership

/-- `roundDownBinade p x` lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_roundDownBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (roundDownBinade p x) :=
  isBinaryFloat_rdBinade hp x

/-- `roundUpBinade p x` lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_roundUpBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (roundUpBinade p x) :=
  isBinaryFloat_ruBinade hp x

/-- `directedRound p up x` lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_directedRound {p : ℕ} (hp : 1 ≤ p) (up : Bool) (x : ℝ) :
    IsBinaryFloat p (directedRound p up x) := by
  cases up
  · exact isBinaryFloat_roundDownBinade hp x
  · exact isBinaryFloat_roundUpBinade hp x

/-- Every exact binary precision-`p` float is a fixed point of `roundDownBinade p` when `1 ≤ p`. -/
theorem roundDownBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : roundDownBinade p x = x :=
  rdBinade_eq_self_of_isBinaryFloat hp hx

/-- Every exact binary precision-`p` float is a fixed point of `roundUpBinade p` when `1 ≤ p`. -/
theorem roundUpBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : roundUpBinade p x = x :=
  ruBinade_eq_self_of_isBinaryFloat hp hx

/-- Every exact binary precision-`p` float is a fixed point of `directedRound p up` when
`1 ≤ p`. -/
theorem directedRound_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (up : Bool) {x : ℝ}
    (hx : IsBinaryFloat p x) : directedRound p up x = x := by
  cases up
  · exact roundDownBinade_eq_self_of_isBinaryFloat hp hx
  · exact roundUpBinade_eq_self_of_isBinaryFloat hp hx

/-- Fixed-point characterization for `roundDownBinade`: for `1 ≤ p`,
`roundDownBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem roundDownBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    roundDownBinade p x = x ↔ IsBinaryFloat p x :=
  rdBinade_eq_self_iff hp

/-- Fixed-point characterization for `roundUpBinade`: for `1 ≤ p`,
`roundUpBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem roundUpBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    roundUpBinade p x = x ↔ IsBinaryFloat p x :=
  ruBinade_eq_self_iff hp

/-- Fixed-point characterization for `directedRound`: for `1 ≤ p`,
`directedRound p up x = x ↔ IsBinaryFloat p x`. -/
theorem directedRound_eq_self_iff {p : ℕ} (hp : 1 ≤ p) (up : Bool) {x : ℝ} :
    directedRound p up x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_directedRound hp up x, directedRound_eq_self_of_isBinaryFloat hp up⟩

/-- `roundDownBinade p` is idempotent for `1 ≤ p`. -/
theorem roundDownBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    roundDownBinade p (roundDownBinade p x) = roundDownBinade p x :=
  rdBinade_idem hp x

/-- `roundUpBinade p` is idempotent for `1 ≤ p`. -/
theorem roundUpBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    roundUpBinade p (roundUpBinade p x) = roundUpBinade p x :=
  ruBinade_idem hp x

/-- `roundDownBinade p (2 ^ k) = 2 ^ k` whenever `1 ≤ p`. -/
theorem roundDownBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    roundDownBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundDownBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- `roundUpBinade p (2 ^ k) = 2 ^ k` whenever `1 ≤ p`. -/
theorem roundUpBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    roundUpBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundUpBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- Collapse of the directed-rounding bracket characterizes `IsBinaryFloat p x` for `1 ≤ p`. -/
theorem roundUpBinade_eq_roundDownBinade_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    roundUpBinade p x = roundDownBinade p x ↔ IsBinaryFloat p x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hdn : roundDownBinade p x = x :=
      le_antisymm (roundDownBinade_le p x) (h ▸ le_roundUpBinade p x)
    exact (roundDownBinade_eq_self_iff hp).mp hdn
  · rw [roundUpBinade_eq_self_of_isBinaryFloat hp hx,
      roundDownBinade_eq_self_of_isBinaryFloat hp hx]

end GridMembership

/-! ### Bracket width and relative error bounds -/

section WidthErrorBounds

/-- The directed-rounding bracket width is always at most `binadeUlp p x`. -/
theorem roundUpBinade_sub_roundDownBinade_le_ulp (p : ℕ) (x : ℝ) :
    roundUpBinade p x - roundDownBinade p x ≤ binadeUlp p x :=
  ruBinade_sub_rdBinade_le_binadeUlp p x

/-- For `1 ≤ p` and `x` outside `IsBinaryFloat p`, `roundUpBinade p x` equals
`roundDownBinade p x + binadeUlp p x`. -/
theorem roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : ¬ IsBinaryFloat p x) :
    roundUpBinade p x = roundDownBinade p x + binadeUlp p x :=
  ruBinade_eq_rdBinade_add_binadeUlp_of_not_isBinaryFloat hp hx

/-- Exact bracket width on non-grid inputs: for `1 ≤ p` and `¬ IsBinaryFloat p x`,
`roundUpBinade p x - roundDownBinade p x = binadeUlp p x`. -/
theorem roundUpBinade_sub_roundDownBinade_eq_ulp_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : ¬ IsBinaryFloat p x) :
    roundUpBinade p x - roundDownBinade p x = binadeUlp p x := by
  rw [roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat hp hx]
  ring

/-- One-ULP absolute rounding error bound for `roundDownBinade`. -/
theorem abs_roundDownBinade_sub_le_ulp (p : ℕ) (x : ℝ) :
    |roundDownBinade p x - x| ≤ binadeUlp p x := by
  rw [roundDownBinade_eq_rdBinade, abs_sub_comm]
  exact abs_sub_rdBinade_le_binadeUlp p x

/-- One-ULP absolute rounding error bound for `roundUpBinade`. -/
theorem abs_roundUpBinade_sub_le_ulp (p : ℕ) (x : ℝ) :
    |roundUpBinade p x - x| ≤ binadeUlp p x :=
  abs_ruBinade_sub_le_binadeUlp p x

/-- One-ULP absolute rounding error bound for `directedRound`. -/
theorem abs_directedRound_sub_le_ulp (p : ℕ) (up : Bool) (x : ℝ) :
    |directedRound p up x - x| ≤ binadeUlp p x := by
  cases up
  · exact abs_roundDownBinade_sub_le_ulp p x
  · exact abs_roundUpBinade_sub_le_ulp p x

/-- Relative ULP bound in terms of machine epsilon: `binadeUlp p x ≤ machineEps p * |x|`. -/
theorem binadeUlp_le_machineEps_mul_abs (p : ℕ) (x : ℝ) :
    binadeUlp p x ≤ machineEps p * |x| := by
  have hhalf := half_binadeUlp_le_unitRoundoff_mul_abs p x
  rw [machineEps_eq_two_mul_unitRoundoff]
  linarith

private lemma isFloatRound_of_abs_sub_le_ulp {p : ℕ} {x y : ℝ}
    (h0 : x = 0 → y = 0) (herr : |y - x| ≤ binadeUlp p x) :
    IsFloatRound (machineEps p) x y := by
  by_cases hx : x = 0
  · rw [hx, h0 hx]; exact isFloatRound_self (machineEps_pos p).le 0
  · rw [isFloatRound_iff]
    refine ⟨(y - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact le_trans herr (binadeUlp_le_machineEps_mul_abs p x)

/-- Bridge to `FloatingPoint.IsFloatRound`: `roundDownBinade p x` rounds `x` with relative error
at most `machineEps p = 2 ^ (1 - p)`. -/
theorem isFloatRound_roundDownBinade (p : ℕ) (x : ℝ) :
    IsFloatRound (machineEps p) x (roundDownBinade p x) :=
  isFloatRound_of_abs_sub_le_ulp (fun hx ↦ by simp [hx]) (abs_roundDownBinade_sub_le_ulp p x)

/-- Bridge to `FloatingPoint.IsFloatRound`: `roundUpBinade p x` rounds `x` with relative error
at most `machineEps p = 2 ^ (1 - p)`. -/
theorem isFloatRound_roundUpBinade (p : ℕ) (x : ℝ) :
    IsFloatRound (machineEps p) x (roundUpBinade p x) :=
  isFloatRound_of_abs_sub_le_ulp (fun hx ↦ by simp [hx]) (abs_roundUpBinade_sub_le_ulp p x)

/-- Bridge to `FloatingPoint.IsFloatRound`: `directedRound p up x` rounds `x` with relative error
at most `machineEps p = 2 ^ (1 - p)`. -/
theorem isFloatRound_directedRound (p : ℕ) (up : Bool) (x : ℝ) :
    IsFloatRound (machineEps p) x (directedRound p up x) := by
  cases up
  · exact isFloatRound_roundDownBinade p x
  · exact isFloatRound_roundUpBinade p x

end WidthErrorBounds

/-! ### IEEE-754 binary64 binade-boundary witnesses -/

section Binary64BoundaryWitnesses

private lemma binadeUlp_binary64_near_two :
    binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) = (2 : ℝ) ^ (-52 : ℤ) := by
  have hxpos : 0 < 2 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hexp : binadeExponent (2 - (2 : ℝ) ^ (-53 : ℤ)) = 0 := by
    rw [binadeExponent_eq_iff hxpos.ne', abs_of_pos hxpos]
    norm_num
  rw [binadeUlp_of_ne_zero 53 hxpos.ne', hexp]
  norm_num

/-- Top-of-binade boundary witness: `roundUpBinade 53 (2 - 2 ^ (-53)) = 2`, hitting the next
binade power of two while remaining in `IsBinaryFloat 53`. -/
theorem roundUpBinade_binary64_near_two :
    roundUpBinade 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) = 2 := by
  have hxpos : 0 < 2 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hdiv : (2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) =
      ((2 ^ 53 : ℤ) : ℝ) - 1 / 2 := by
    rw [binadeUlp_binary64_near_two]; norm_num
  have hcl : Int.ceil
      ((2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ))) = (2 ^ 53 : ℤ) := by
    rw [hdiv, Int.ceil_eq_iff]
    norm_num
  rw [roundUpBinade_of_ne_zero 53 hxpos.ne', hcl, binadeUlp_binary64_near_two]
  norm_num

/-- Matching downward rounding at `2 - 2 ^ (-53)` evaluates to `2 - 2 ^ (-52)`. -/
theorem roundDownBinade_binary64_near_two :
    roundDownBinade 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) = 2 - (2 : ℝ) ^ (-52 : ℤ) := by
  have hxpos : 0 < 2 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hdiv : (2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ)) =
      ((2 ^ 53 - 1 : ℤ) : ℝ) + 1 / 2 := by
    rw [binadeUlp_binary64_near_two]; norm_num
  have hfl : Int.floor
      ((2 - (2 : ℝ) ^ (-53 : ℤ)) / binadeUlp 53 (2 - (2 : ℝ) ^ (-53 : ℤ))) =
      (2 ^ 53 - 1 : ℤ) := by
    rw [hdiv, Int.floor_eq_iff]
    norm_num
  rw [roundDownBinade_of_ne_zero 53 hxpos.ne', hfl, binadeUlp_binary64_near_two]
  norm_num

/-- Negative top-of-binade boundary witness: `roundDownBinade 53 (-(2 - 2 ^ (-53))) = -2`,
hitting `-2 ^ (e + 1)` when `Int.floor` reaches `-2 ^ p` near `-2`. -/
theorem roundDownBinade_binary64_near_neg_two :
    roundDownBinade 53 (-(2 - (2 : ℝ) ^ (-53 : ℤ))) = -2 := by
  rw [roundDownBinade_neg, roundUpBinade_binary64_near_two]

end Binary64BoundaryWitnesses

end FloatingPoint
