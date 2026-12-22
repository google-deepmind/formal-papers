module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.ExactInteger
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Directed Rounding, Neighbor Operators, and Relative-Error Bounds

This module extends `PaperLib.NumericalAnalysis.FloatingPoint.Binade` and
`PaperLib.NumericalAnalysis.FloatingPoint.ExactInteger` with directed rounding toward $-\infty$
(`rdBinade`) and $+\infty$ (`ruBinade`), IEEE-754 successor and predecessor operators
(`nextUpBinade`, `nextDownBinade`), nearest-grid optimality of `rnBinade`, signed and unsigned
relative error (`signedRelError`, `unsignedRelError`), rounded division and square root (`rnDiv`,
`rnSqrt`), and both exact and multiplicative unit-roundoff error bounds (following Muller et al.,
*Handbook of Floating-Point Arithmetic*, Chapters 2 and 6; IEEE Std 754-2019, Section 5.3.1; and
Higham, *Accuracy and Stability of Numerical Algorithms*, Chapters 1–2):

1. **Directed rounding (`rdBinade`, `ruBinade`)**: definitions toward $-\infty$ and $+\infty$ on
   the radix-2 precision-$p$ binade grid, negation duality, bracket inequalities, ordering
   `rdBinade ≤ rnBinade ≤ ruBinade`, grid membership, idempotence, global monotonicity on `ℝ`,
   and extremal characterizations (`isGreatest_rdBinade`, `isGreatest_nonneg_rdBinade`,
   `isLeast_ruBinade`).
2. **IEEE-754 neighbors (`nextUpBinade`, `nextDownBinade`) and nearest optimality**: definitions
   with `nextDown(x) = -nextUp(-x)`, scaling equivariance, grid closure, extremal characterizations
   (`isLeast_nextUpBinade_pos`, `isGreatest_nextDownBinade_pos`), nearest-point optimality
   (`rnBinade_nearest`), and directed-rounding brackets around `rnBinade` and `rdBinade`.
3. **Relative error, rounded arithmetic (`rnDiv`, `rnSqrt`), and multiplicative unit-roundoff
   bounds**: `signedRelError`, `unsignedRelError`, unit-roundoff relative error bounds for
   `rnBinade`, `rdBinade`, `nextUpBinade`, and `nextDownBinade`, unconditional multiplicative
   enclosures `(1 - 3 u) x ≤ nextDown(RN(x))` and `nextUp(RN(x)) ≤ (1 + u)(1 + 2 u) x`, and
   non-vacuity/sharpness witnesses.

## Main declarations

- `FloatingPoint.rdBinade`, `FloatingPoint.rdBinade_le_self`,
  `FloatingPoint.self_lt_rdBinade_add_binadeUlp`, `FloatingPoint.isBinaryFloat_rdBinade`,
  `FloatingPoint.rdBinade_mono`, `FloatingPoint.isGreatest_rdBinade`,
  `FloatingPoint.isGreatest_nonneg_rdBinade`.
- `FloatingPoint.ruBinade`, `FloatingPoint.ruBinade_neg`, `FloatingPoint.rdBinade_neg`,
  `FloatingPoint.le_ruBinade_self`, `FloatingPoint.isBinaryFloat_ruBinade`,
  `FloatingPoint.ruBinade_mono`, `FloatingPoint.isLeast_ruBinade`,
  `FloatingPoint.rdBinade_le_rnBinade`, `FloatingPoint.rnBinade_le_ruBinade`,
  `FloatingPoint.ruBinade_sub_rdBinade_le_binadeUlp`,
  `FloatingPoint.ruBinade_eq_rdBinade_add_binadeUlp_of_not_isBinaryFloat`.
- `FloatingPoint.nextUpBinade`, `FloatingPoint.nextDownBinade`,
  `FloatingPoint.isBinaryFloat_nextUpBinade_pos`, `FloatingPoint.isBinaryFloat_nextDownBinade_pos`,
  `FloatingPoint.isLeast_nextUpBinade_pos`, `FloatingPoint.isGreatest_nextDownBinade_pos`,
  `FloatingPoint.rnBinade_nearest`, `FloatingPoint.nextDownBinade_rnBinade_le`,
  `FloatingPoint.le_nextUpBinade_rnBinade`, `FloatingPoint.lt_nextUpBinade_rdBinade`.
- `FloatingPoint.signedRelError`, `FloatingPoint.unsignedRelError`, `FloatingPoint.rnDiv`,
  `FloatingPoint.rnSqrt`, `FloatingPoint.unsignedRelError_rnBinade_le`,
  `FloatingPoint.unsignedRelError_rdBinade_le`, `FloatingPoint.unsignedRelError_nextUp_rdBinade_le`,
  `FloatingPoint.unsignedRelError_nextUpBinade_le`,
  `FloatingPoint.unsignedRelError_nextDownBinade_le`,
  `FloatingPoint.self_mul_one_sub_three_unitRoundoff_le_nextDownBinade_rnBinade`,
  `FloatingPoint.nextUpBinade_rnBinade_le_self_mul`.

## References

* Fabio Romano, *A square root algorithm faster than Newton's method for multiprecision numbers,
  using floating-point arithmetic*, arXiv:2406.07751 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Round toward `-∞` (`rdBinade`) -/

section RoundDown

private lemma two_pow_pred_mul_zpow_dr {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

private lemma two_pow_mul_zpow_dr (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

private lemma binadeExponent_mono_pos_dr {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    binadeExponent x ≤ binadeExponent y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [binadeExponent_def, binadeExponent_def, abs_of_pos hx, abs_of_pos hy]
  exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) hx hxy)

/-- Round toward `−∞` (`RD(x)`) onto the radix-2 precision-`p` floating-point grid: `0` at
`x = 0`, and `⌊x / binadeUlp p x⌋ * binadeUlp p x` for `x ≠ 0`. -/
noncomputable def rdBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x

/-- Definitional expansion of `FloatingPoint.rdBinade`. -/
theorem rdBinade_def (p : ℕ) (x : ℝ) :
    rdBinade p x = if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x := by rfl

@[simp, grind =] theorem rdBinade_zero (p : ℕ) : rdBinade p 0 = 0 := by
  simp [rdBinade_def]

/-- Evaluation of `rdBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem rdBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rdBinade p x = (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x := by
  simp [rdBinade_def, hx]

/-- Scaling equivariance under powers of two: `rdBinade p (x * 2 ^ k) = rdBinade p x * 2 ^ k`. -/
theorem rdBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rdBinade p (x * (2 : ℝ) ^ k) = rdBinade p x * (2 : ℝ) ^ k := by
  by_cases hx : x = 0
  · simp [hx]
  · have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [rdBinade_of_ne_zero p (mul_ne_zero hx hkpos.ne'), rdBinade_of_ne_zero p hx,
      binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne', mul_assoc]

/-- `rdBinade p x ≤ x` for every real number `x`. -/
theorem rdBinade_le_self (p : ℕ) (x : ℝ) : rdBinade p x ≤ x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    rw [rdBinade_of_ne_zero p hx, ← le_div_iff₀ hu]
    exact Int.floor_le (x / binadeUlp p x)

/-- For `x ≠ 0`, `x < rdBinade p x + binadeUlp p x`. -/
theorem self_lt_rdBinade_add_binadeUlp (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x < rdBinade p x + binadeUlp p x := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
  rw [rdBinade_of_ne_zero p hx,
    show (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x + binadeUlp p x =
      ((⌊x / binadeUlp p x⌋ : ℝ) + 1) * binadeUlp p x by ring,
    ← div_lt_iff₀ hu]
  exact Int.lt_floor_add_one (x / binadeUlp p x)

/-- Distance bound `|x - rdBinade p x| ≤ binadeUlp p x` for all `p` and `x`. -/
theorem abs_sub_rdBinade_le_binadeUlp (p : ℕ) (x : ℝ) :
    |x - rdBinade p x| ≤ binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_of_nonneg (sub_nonneg.mpr (rdBinade_le_self p x))]
    linarith [self_lt_rdBinade_add_binadeUlp p hx]

private lemma rdBinade_pos_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 ^ (p - 1) : ℤ) ≤ ⌊x / binadeUlp p x⌋ ∧ ⌊x / binadeUlp p x⌋ < (2 ^ p : ℤ) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  have hlo_t : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ x / binadeUlp p x := by
    rw [le_div_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']
    push_cast
    rw [two_pow_pred_mul_zpow_dr hp]
    simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
  have hhi_t : x / binadeUlp p x < ((2 ^ p : ℤ) : ℝ) := by
    rw [div_lt_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']
    push_cast
    rw [two_pow_mul_zpow_dr]
    simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'
  refine ⟨Int.le_floor.mpr hlo_t, ?_⟩
  have hfl : (⌊x / binadeUlp p x⌋ : ℝ) < ((2 ^ p : ℤ) : ℝ) :=
    lt_of_le_of_lt (Int.floor_le _) hhi_t
  exact_mod_cast hfl

private lemma rdBinade_neg_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x < 0) :
    -((2 ^ p : ℤ)) ≤ ⌊x / binadeUlp p x⌋ ∧ ⌊x / binadeUlp p x⌋ ≤ -(2 ^ (p - 1) : ℤ) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne
  have hlo_abs : (2 : ℝ) ^ binadeExponent x ≤ -x := by
    simpa [abs_of_neg hx] using zpow_binadeExponent_le_abs hx.ne
  have hhi_abs : -x < (2 : ℝ) ^ (binadeExponent x + 1) := by
    simpa [abs_of_neg hx] using abs_lt_zpow_binadeExponent_add_one hx.ne
  have hlo_t : ((-((2 ^ p : ℤ)) : ℤ) : ℝ) ≤ x / binadeUlp p x := by
    rw [le_div_iff₀ hu, binadeUlp_of_ne_zero p hx.ne]
    push_cast
    rw [neg_mul, two_pow_mul_zpow_dr]
    linarith
  have hhi_t : x / binadeUlp p x ≤ ((-((2 ^ (p - 1) : ℤ)) : ℤ) : ℝ) := by
    rw [div_le_iff₀ hu, binadeUlp_of_ne_zero p hx.ne]
    push_cast
    rw [neg_mul, two_pow_pred_mul_zpow_dr hp]
    linarith
  refine ⟨Int.le_floor.mpr hlo_t, ?_⟩
  have hfl : (⌊x / binadeUlp p x⌋ : ℝ) ≤ ((-((2 ^ (p - 1) : ℤ)) : ℤ) : ℝ) :=
    le_trans (Int.floor_le _) hhi_t
  exact_mod_cast hfl

/-- For `1 ≤ p` and `0 < x`, `rdBinade p x` lies in
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1))`. -/
theorem rdBinade_mem_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ rdBinade p x ∧
      rdBinade p x < (2 : ℝ) ^ (binadeExponent x + 1) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  obtain ⟨hlo, _⟩ := rdBinade_pos_bounds hp hx
  refine ⟨?_, lt_of_le_of_lt (rdBinade_le_self p x)
    (by simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne')⟩
  rw [rdBinade_of_ne_zero p hx.ne']
  calc (2 : ℝ) ^ binadeExponent x
      = ((2 ^ (p - 1) : ℤ) : ℝ) * binadeUlp p x := by
        rw [binadeUlp_of_ne_zero p hx.ne']
        push_cast
        exact (two_pow_pred_mul_zpow_dr hp (binadeExponent x)).symm
    _ ≤ (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu.le

/-- For `1 ≤ p` and `0 < x`, `rdBinade p x` is strictly positive. -/
theorem rdBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) : 0 < rdBinade p x :=
  lt_of_lt_of_le (by positivity) (rdBinade_mem_binade hp hx).1

/-- For `1 ≤ p` and `0 ≤ x`, `rdBinade p x` is nonnegative. -/
theorem rdBinade_nonneg {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rdBinade p x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (rdBinade_pos hp hpos).le

/-- For `1 ≤ p` and `0 < x`, `rdBinade p x` preserves `binadeExponent`. -/
theorem binadeExponent_rdBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    binadeExponent (rdBinade p x) = binadeExponent x := by
  have hpos := rdBinade_pos hp hx
  rw [binadeExponent_eq_iff hpos.ne', abs_of_pos hpos]
  exact rdBinade_mem_binade hp hx

/-- For `1 ≤ p` and `0 < x`, `rdBinade p x` preserves `binadeUlp`. -/
theorem binadeUlp_rdBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    binadeUlp p (rdBinade p x) = binadeUlp p x := by
  have hpos := rdBinade_pos hp hx
  rw [binadeUlp_of_ne_zero p hpos.ne', binadeUlp_of_ne_zero p hx.ne',
    binadeExponent_rdBinade hp hx]

/-- For `1 ≤ p`, `rdBinade p x` always lies in the radix-2 precision-`p` grid `IsBinaryFloat p`. -/
theorem isBinaryFloat_rdBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (rdBinade p x) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · obtain ⟨hlo, hhi⟩ := rdBinade_neg_bounds hp hneg
    set m : ℤ := ⌊x / binadeUlp p x⌋
    rcases hlo.eq_or_lt with heq | hgt
    · have hm_eq : m = -((2 ^ p : ℤ)) := heq.symm
      have hval : rdBinade p x = -((2 : ℝ) ^ (binadeExponent x + 1)) := by
        rw [rdBinade_of_ne_zero p hneg.ne]
        change (m : ℝ) * binadeUlp p x = _
        rw [hm_eq, binadeUlp_of_ne_zero p hneg.ne]
        push_cast
        rw [neg_mul, two_pow_mul_zpow_dr]
      rw [hval]
      exact (isBinaryFloat_zpow_two hp (binadeExponent x + 1)).neg
    · have hm_np : m ≤ 0 := le_trans hhi (neg_nonpos.mpr (by positivity))
      have hlo_nat : 2 ^ (p - 1) ≤ m.natAbs := by
        have h1 : (2 ^ (p - 1) : ℤ) ≤ -m := by omega
        have h2 : (-m : ℤ) = (m.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, abs_of_nonpos hm_np]
        exact_mod_cast h2 ▸ h1
      have hhi_nat : m.natAbs < 2 ^ p := by
        have h1 : -m < (2 ^ p : ℤ) := by omega
        have h2 : (-m : ℤ) = (m.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, abs_of_nonpos hm_np]
        exact_mod_cast h2 ▸ h1
      rw [isBinaryFloat_iff]
      refine Or.inr ⟨binadeExponent x, m, hlo_nat, hhi_nat, ?_⟩
      rw [rdBinade_of_ne_zero p hneg.ne]
      change (m : ℝ) * binadeUlp p x = _
      rw [binadeUlp_of_ne_zero p hneg.ne]
  · simp
  · obtain ⟨hlo, hhi⟩ := rdBinade_pos_bounds hp hpos
    set m : ℤ := ⌊x / binadeUlp p x⌋
    have hm_nn : 0 ≤ m := le_trans (by positivity) hlo
    have hlo_nat : 2 ^ (p - 1) ≤ m.natAbs := by
      exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (2 ^ (p - 1) : ℤ) ≤ m.natAbs)
    have hhi_nat : m.natAbs < 2 ^ p := by
      exact_mod_cast (by rwa [Int.natAbs_of_nonneg hm_nn] : (m.natAbs : ℤ) < 2 ^ p)
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨binadeExponent x, m, hlo_nat, hhi_nat, ?_⟩
    rw [rdBinade_of_ne_zero p hpos.ne']
    change (m : ℝ) * binadeUlp p x = _
    rw [binadeUlp_of_ne_zero p hpos.ne']

/-- Every exact binary precision-`p` float is a fixed point of `rdBinade p` when `1 ≤ p`. -/
theorem rdBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : rdBinade p x = x := by
  have hrn : rnBinade p x = x := rnBinade_eq_self_of_isBinaryFloat hp hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [rnBinade_of_ne_zero p hx0] at hrn
    have hu : 0 < binadeUlp p x := binadeUlp_pos p hx0
    have hdiv : x / binadeUlp p x = (roundEven (x / binadeUlp p x) : ℝ) :=
      (div_eq_iff hu.ne').mpr hrn.symm
    rw [rdBinade_of_ne_zero p hx0, hdiv, Int.floor_intCast, hrn]

/-- Fixed-point characterization for `1 ≤ p`: `rdBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem rdBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    rdBinade p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_rdBinade hp x, rdBinade_eq_self_of_isBinaryFloat hp⟩

/-- `rdBinade p` is idempotent whenever `1 ≤ p`. -/
theorem rdBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rdBinade p (rdBinade p x) = rdBinade p x :=
  rdBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rdBinade hp x)

private lemma rdBinade_mono_pos {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    rdBinade p x ≤ rdBinade p y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hexp_le : binadeExponent x ≤ binadeExponent y := binadeExponent_mono_pos_dr hx hxy
  rcases hexp_le.eq_or_lt with heq | hlt
  · have hu_eq : binadeUlp p x = binadeUlp p y := by
      rw [binadeUlp_of_ne_zero p hx.ne', binadeUlp_of_ne_zero p hy.ne', heq]
    have hu : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    rw [rdBinade_of_ne_zero p hx.ne', rdBinade_of_ne_zero p hy.ne', hu_eq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right hxy hu.le)) hu.le
  · calc rdBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) :=
          (rdBinade_mem_binade hp hx).2.le
      _ ≤ (2 : ℝ) ^ binadeExponent y :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ ≤ rdBinade p y := (rdBinade_mem_binade hp hy).1

private lemma rdBinade_mono_neg {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hy : y < 0) (hxy : x ≤ y) :
    rdBinade p x ≤ rdBinade p y := by
  have hx : x < 0 := lt_of_le_of_lt hxy hy
  have hneg_le : -y ≤ -x := neg_le_neg hxy
  have hexp_le : binadeExponent y ≤ binadeExponent x := by
    simpa [binadeExponent_neg] using binadeExponent_mono_pos_dr (neg_pos.mpr hy) hneg_le
  rcases hexp_le.eq_or_lt with heq | hlt
  · have hu_eq : binadeUlp p x = binadeUlp p y := by
      rw [binadeUlp_of_ne_zero p hx.ne, binadeUlp_of_ne_zero p hy.ne, heq]
    have hu : 0 < binadeUlp p y := binadeUlp_pos p hy.ne
    rw [rdBinade_of_ne_zero p hx.ne, rdBinade_of_ne_zero p hy.ne, hu_eq]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right hxy hu.le)) hu.le
  · have hx_le : x ≤ -((2 : ℝ) ^ binadeExponent x) := by
      have := zpow_binadeExponent_le_abs hx.ne
      rw [abs_of_neg hx] at this
      linarith
    have hpow_le : -((2 : ℝ) ^ binadeExponent x) ≤ -((2 : ℝ) ^ (binadeExponent y + 1)) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : binadeExponent y + 1 ≤ binadeExponent x)
      linarith
    have hy_ge : -((2 : ℝ) ^ (binadeExponent y + 1)) ≤ rdBinade p y := by
      obtain ⟨hlo, _⟩ := rdBinade_neg_bounds hp hy
      have hu : 0 < binadeUlp p y := binadeUlp_pos p hy.ne
      rw [rdBinade_of_ne_zero p hy.ne]
      calc -((2 : ℝ) ^ (binadeExponent y + 1))
          = ((-((2 ^ p : ℤ)) : ℤ) : ℝ) * binadeUlp p y := by
            rw [binadeUlp_of_ne_zero p hy.ne]
            push_cast
            rw [neg_mul, two_pow_mul_zpow_dr]
        _ ≤ (⌊y / binadeUlp p y⌋ : ℝ) * binadeUlp p y :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu.le
    exact le_trans (rdBinade_le_self p x) (le_trans hx_le (le_trans hpow_le hy_ge))

/-- `rdBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rdBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rdBinade p) := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · exact rdBinade_mono_neg hp hyneg hxy
    · rw [rdBinade_zero]
      exact le_trans (rdBinade_le_self p x) hxneg.le
    · exact le_trans (le_trans (rdBinade_le_self p x) hxneg.le) (rdBinade_nonneg hp hypos.le)
  · rw [rdBinade_zero]
    exact rdBinade_nonneg hp hxy
  · exact rdBinade_mono_pos hp hxpos hxy

/-- Extremal characterization of `rdBinade`: for `1 ≤ p` and `x : ℝ`, `rdBinade p x` is the
largest precision-`p` binary floating-point number less than or equal to `x`. -/
theorem isGreatest_rdBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsGreatest {y : ℝ | IsBinaryFloat p y ∧ y ≤ x} (rdBinade p x) := by
  refine ⟨⟨isBinaryFloat_rdBinade hp x, rdBinade_le_self p x⟩, ?_⟩
  rintro y ⟨hyflt, hyx⟩
  calc y = rdBinade p y := (rdBinade_eq_self_of_isBinaryFloat hp hyflt).symm
    _ ≤ rdBinade p x := rdBinade_mono hp hyx

/-- Nonnegative extremal characterization of `rdBinade`: for `1 ≤ p` and `0 ≤ x`, `rdBinade p x`
is the largest nonnegative precision-`p` binary floating-point number less than or equal to `x`. -/
theorem isGreatest_nonneg_rdBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    IsGreatest {y : ℝ | 0 ≤ y ∧ IsBinaryFloat p y ∧ y ≤ x} (rdBinade p x) := by
  refine ⟨⟨rdBinade_nonneg hp hx, isBinaryFloat_rdBinade hp x, rdBinade_le_self p x⟩, ?_⟩
  rintro y ⟨_, hyflt, hyx⟩
  exact (isGreatest_rdBinade hp x).2 ⟨hyflt, hyx⟩

end RoundDown

/-! ### Round toward `+∞` (`ruBinade`) and unified bracket lemmas -/

section RoundUp

/-- Round toward `+∞` (`RU(x)`) onto the radix-2 precision-`p` floating-point grid: `0` at
`x = 0`, and `⌈x / binadeUlp p x⌉ * binadeUlp p x` for `x ≠ 0`. -/
noncomputable def ruBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x

/-- Definitional expansion of `FloatingPoint.ruBinade`. -/
theorem ruBinade_def (p : ℕ) (x : ℝ) :
    ruBinade p x = if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x := by rfl

@[simp, grind =] theorem ruBinade_zero (p : ℕ) : ruBinade p 0 = 0 := by
  simp [ruBinade_def]

/-- Evaluation of `ruBinade` on nonzero inputs in terms of `binadeUlp`. -/
theorem ruBinade_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ruBinade p x = (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x := by
  simp [ruBinade_def, hx]

/-- Negation duality: rounding `-x` toward `+∞` negates rounding `x` toward `-∞`. -/
@[simp, grind =] theorem ruBinade_neg (p : ℕ) (x : ℝ) :
    ruBinade p (-x) = -rdBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ruBinade_of_ne_zero p (neg_ne_zero.mpr hx), rdBinade_of_ne_zero p hx,
      binadeUlp_neg, neg_div, Int.ceil_neg]
    push_cast; ring

/-- Negation duality: rounding `-x` toward `-∞` negates rounding `x` toward `+∞`. -/
@[simp, grind =] theorem rdBinade_neg (p : ℕ) (x : ℝ) :
    rdBinade p (-x) = -ruBinade p x := by
  have h := ruBinade_neg p (-x); rw [neg_neg] at h; linarith

/-- Scaling equivariance under powers of two: `ruBinade p (x * 2 ^ k) = ruBinade p x * 2 ^ k`. -/
theorem ruBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    ruBinade p (x * (2 : ℝ) ^ k) = ruBinade p x * (2 : ℝ) ^ k := by
  have h := rdBinade_mul_zpow_two p (-x) k
  rw [neg_mul, rdBinade_neg, rdBinade_neg] at h; linarith

/-- `x ≤ ruBinade p x` for every real number `x`. -/
theorem le_ruBinade_self (p : ℕ) (x : ℝ) : x ≤ ruBinade p x := by
  have h := rdBinade_le_self p (-x); rw [rdBinade_neg] at h; linarith

/-- Directed rounding bracket ordering: `rdBinade p x ≤ ruBinade p x`. -/
theorem rdBinade_le_ruBinade (p : ℕ) (x : ℝ) : rdBinade p x ≤ ruBinade p x :=
  le_trans (rdBinade_le_self p x) (le_ruBinade_self p x)

/-- For `x ≠ 0`, `ruBinade p x - x < binadeUlp p x`. -/
theorem ruBinade_sub_self_lt_binadeUlp (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ruBinade p x - x < binadeUlp p x := by
  have h := self_lt_rdBinade_add_binadeUlp p (neg_ne_zero.mpr hx)
  rw [rdBinade_neg, binadeUlp_neg] at h; linarith

/-- Distance bound `|ruBinade p x - x| ≤ binadeUlp p x` for all `p` and `x`. -/
theorem abs_ruBinade_sub_le_binadeUlp (p : ℕ) (x : ℝ) :
    |ruBinade p x - x| ≤ binadeUlp p x := by
  have h := abs_sub_rdBinade_le_binadeUlp p (-x)
  rw [rdBinade_neg, binadeUlp_neg,
    show -x - -ruBinade p x = ruBinade p x - x by ring] at h
  exact h

/-- For `1 ≤ p` and `0 < x`, `ruBinade p x` stays in the closed binade
`[2 ^ binadeExponent x, 2 ^ (binadeExponent x + 1)]`. -/
theorem ruBinade_mem_closed_binade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ binadeExponent x ≤ ruBinade p x ∧
      ruBinade p x ≤ (2 : ℝ) ^ (binadeExponent x + 1) := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  refine ⟨le_trans (rdBinade_mem_binade hp hx).1 (rdBinade_le_ruBinade p x), ?_⟩
  have hlt : x / binadeUlp p x < ((2 ^ p : ℤ) : ℝ) := by
    rw [div_lt_iff₀ hu, binadeUlp_of_ne_zero p hx.ne']
    push_cast; rw [two_pow_mul_zpow_dr]
    simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'
  have hceil : ⌈x / binadeUlp p x⌉ ≤ (2 ^ p : ℤ) := Int.ceil_le.mpr hlt.le
  rw [ruBinade_of_ne_zero p hx.ne']
  calc (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x
      ≤ ((2 ^ p : ℤ) : ℝ) * binadeUlp p x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) hu.le
    _ = (2 : ℝ) ^ (binadeExponent x + 1) := by
        rw [binadeUlp_of_ne_zero p hx.ne']; push_cast; exact two_pow_mul_zpow_dr p _

/-- For `1 ≤ p`, `ruBinade p x` always lies in `IsBinaryFloat p`. -/
theorem isBinaryFloat_ruBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (ruBinade p x) := by
  have h := (isBinaryFloat_rdBinade hp (-x)).neg
  rwa [rdBinade_neg, neg_neg] at h

/-- Every exact binary precision-`p` float is a fixed point of `ruBinade p` when `1 ≤ p`. -/
theorem ruBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : ruBinade p x = x := by
  have h := rdBinade_eq_self_of_isBinaryFloat hp hx.neg
  rw [rdBinade_neg] at h; linarith

/-- Fixed-point characterization for `ruBinade`: for `1 ≤ p`,
`ruBinade p x = x ↔ IsBinaryFloat p x`. -/
theorem ruBinade_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} :
    ruBinade p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_ruBinade hp x, ruBinade_eq_self_of_isBinaryFloat hp⟩

/-- `ruBinade p` is idempotent whenever `1 ≤ p`. -/
theorem ruBinade_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : ruBinade p (ruBinade p x) = ruBinade p x :=
  ruBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_ruBinade hp x)

/-- `ruBinade p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem ruBinade_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (ruBinade p) := by
  intro x y hxy
  have h := rdBinade_mono hp (neg_le_neg hxy)
  rw [rdBinade_neg, rdBinade_neg] at h; linarith

/-- Extremal characterization of `ruBinade`: for `1 ≤ p` and `x : ℝ`, `ruBinade p x` is the
least precision-`p` binary floating-point number greater than or equal to `x`. -/
theorem isLeast_ruBinade {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsLeast {y : ℝ | IsBinaryFloat p y ∧ x ≤ y} (ruBinade p x) := by
  refine ⟨⟨isBinaryFloat_ruBinade hp x, le_ruBinade_self p x⟩, ?_⟩
  rintro y ⟨hyflt, hxy⟩
  calc ruBinade p x ≤ ruBinade p y := ruBinade_mono hp hxy
    _ = y := ruBinade_eq_self_of_isBinaryFloat hp hyflt

private lemma floor_le_roundEven_and_le_ceil_dr (t : ℝ) :
    ⌊t⌋ ≤ roundEven t ∧ roundEven t ≤ ⌈t⌉ := by
  rw [roundEven_def]
  have hfc : ⌊t⌋ ≤ ⌈t⌉ := Int.floor_le_ceil t
  have hlt_or_eq : ⌊t⌋ = ⌈t⌉ ∨ ⌊t⌋ + 1 ≤ ⌈t⌉ := by omega
  rcases hlt_or_eq with heq | hstep
  · have ht : t = ⌊t⌋ := by
      have := Int.floor_le t; have := Int.le_ceil t; rw [← heq] at this; linarith
    have hfr : Int.fract t = 0 := by rw [ht]; exact Int.fract_intCast ⌊t⌋
    rw [hfr]; norm_num; omega
  · split_ifs <;> omega

/-- `rdBinade p x ≤ rnBinade p x` for all `p` and `x`. -/
theorem rdBinade_le_rnBinade (p : ℕ) (x : ℝ) : rdBinade p x ≤ rnBinade p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rdBinade_of_ne_zero p hx, rnBinade_of_ne_zero p hx]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (floor_le_roundEven_and_le_ceil_dr (x / binadeUlp p x)).1)
      (binadeUlp_pos p hx).le

/-- `rnBinade p x ≤ ruBinade p x` for all `p` and `x`. -/
theorem rnBinade_le_ruBinade (p : ℕ) (x : ℝ) : rnBinade p x ≤ ruBinade p x := by
  have h := rdBinade_le_rnBinade p (-x)
  rw [rdBinade_neg, rnBinade_neg] at h; linarith

/-- The directed-rounding bracket width is always at most `binadeUlp p x`. -/
theorem ruBinade_sub_rdBinade_le_binadeUlp (p : ℕ) (x : ℝ) :
    ruBinade p x - rdBinade p x ≤ binadeUlp p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hu : 0 < binadeUlp p x := binadeUlp_pos p hx
    have hceil : ⌈x / binadeUlp p x⌉ ≤ ⌊x / binadeUlp p x⌋ + 1 :=
      Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
    have hdiff : (⌈x / binadeUlp p x⌉ : ℝ) - (⌊x / binadeUlp p x⌋ : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : ⌈x / binadeUlp p x⌉ - ⌊x / binadeUlp p x⌋ ≤ 1)
    rw [ruBinade_of_ne_zero p hx, rdBinade_of_ne_zero p hx, ← sub_mul]
    calc ((⌈x / binadeUlp p x⌉ : ℝ) - (⌊x / binadeUlp p x⌋ : ℝ)) * binadeUlp p x
        ≤ 1 * binadeUlp p x := mul_le_mul_of_nonneg_right hdiff hu.le
      _ = binadeUlp p x := one_mul _

/-- For `1 ≤ p` and `x` outside `IsBinaryFloat p`, `ruBinade p x = rdBinade p x + binadeUlp p x`. -/
theorem ruBinade_eq_rdBinade_add_binadeUlp_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : ¬ IsBinaryFloat p x) :
    ruBinade p x = rdBinade p x + binadeUlp p x := by
  have hne : x ≠ 0 := by rintro rfl; exact hx (isBinaryFloat_zero p)
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hne
  have hlt : rdBinade p x < x :=
    lt_of_le_of_ne (rdBinade_le_self p x) (mt (rdBinade_eq_self_iff hp).mp hx)
  have hfl_lt : (⌊x / binadeUlp p x⌋ : ℝ) < x / binadeUlp p x := by
    rw [rdBinade_of_ne_zero p hne] at hlt; exact (lt_div_iff₀ hu).mpr hlt
  have hceil_ge : ⌊x / binadeUlp p x⌋ + 1 ≤ ⌈x / binadeUlp p x⌉ := by
    have hlt_ceil : ⌊x / binadeUlp p x⌋ < ⌈x / binadeUlp p x⌉ :=
      by exact_mod_cast lt_of_lt_of_le hfl_lt (Int.le_ceil _)
    omega
  have hceil_le : ⌈x / binadeUlp p x⌉ ≤ ⌊x / binadeUlp p x⌋ + 1 :=
    Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
  have hceil_eq : ⌈x / binadeUlp p x⌉ = ⌊x / binadeUlp p x⌋ + 1 := le_antisymm hceil_le hceil_ge
  rw [ruBinade_of_ne_zero p hne, rdBinade_of_ne_zero p hne, hceil_eq]
  push_cast; ring

end RoundUp

/-! ### IEEE-754 neighbors (`nextUpBinade`, `nextDownBinade`) and nearest optimality -/

section NeighborsAndOptimality

/-- Successor operator `nextUp` on the radix-2 precision-`p` floating-point grid:
on positive numbers `x > 0`, shifts up by `binadeUlp p x`; on negative numbers `x < 0`, shifts up
by `binadeUlp p x / 2` at negative power-of-two binade boundaries `-2 ^ e` and by `binadeUlp p x`
otherwise. -/
noncomputable def nextUpBinade (p : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    x + binadeUlp p x
  else if x < 0 then
    if x = -((2 : ℝ) ^ binadeExponent x) then
      x + binadeUlp p x / 2
    else
      x + binadeUlp p x
  else
    0

/-- Definitional expansion of `FloatingPoint.nextUpBinade`. -/
theorem nextUpBinade_def (p : ℕ) (x : ℝ) :
    nextUpBinade p x =
      if 0 < x then x + binadeUlp p x
      else if x < 0 then
        if x = -((2 : ℝ) ^ binadeExponent x) then x + binadeUlp p x / 2
        else x + binadeUlp p x
      else 0 := by rfl

@[simp, grind =] theorem nextUpBinade_zero (p : ℕ) : nextUpBinade p 0 = 0 := by
  simp [nextUpBinade_def]

/-- Evaluation of `nextUpBinade` on positive numbers: `nextUpBinade p x = x + binadeUlp p x`. -/
theorem nextUpBinade_of_pos (p : ℕ) {x : ℝ} (hx : 0 < x) :
    nextUpBinade p x = x + binadeUlp p x := by
  rw [nextUpBinade_def, ite_eq_left hx]

/-- Predecessor operator `nextDown(x) := -nextUp(-x)`. -/
noncomputable def nextDownBinade (p : ℕ) (x : ℝ) : ℝ :=
  -nextUpBinade p (-x)

/-- Definitional expansion of `FloatingPoint.nextDownBinade`. -/
theorem nextDownBinade_def (p : ℕ) (x : ℝ) :
    nextDownBinade p x = -nextUpBinade p (-x) := by rfl

@[simp, grind =] theorem nextDownBinade_zero (p : ℕ) : nextDownBinade p 0 = 0 := by
  simp [nextDownBinade_def]

/-- Symmetry `nextUpBinade p (-x) = -nextDownBinade p x`. -/
theorem nextUpBinade_neg (p : ℕ) (x : ℝ) :
    nextUpBinade p (-x) = -nextDownBinade p x := by
  rw [nextDownBinade_def, neg_neg]

/-- Evaluation of `nextDownBinade` on positive numbers: at a power-of-two boundary
`x = 2 ^ binadeExponent x`, `nextDownBinade p x = x - binadeUlp p x / 2`, and inside the open
binade `(2 ^ e, 2 ^ (e + 1))`, `nextDownBinade p x = x - binadeUlp p x`. -/
theorem nextDownBinade_of_pos (p : ℕ) {x : ℝ} (hx : 0 < x) :
    nextDownBinade p x =
      if x = (2 : ℝ) ^ binadeExponent x then x - binadeUlp p x / 2
      else x - binadeUlp p x := by
  have hneg : -x < 0 := neg_lt_zero.mpr hx
  have hnots : ¬ (0 < -x) := not_lt_of_ge hneg.le
  rw [nextDownBinade_def, nextUpBinade_def, ite_eq_right hnots, ite_eq_left hneg,
    binadeExponent_neg, binadeUlp_neg]
  have heq : (-x = -((2 : ℝ) ^ binadeExponent x)) ↔ (x = (2 : ℝ) ^ binadeExponent x) :=
    neg_inj
  split_ifs with h1 h2 h2
  · ring
  · exact False.elim (h2 (heq.mp h1))
  · exact False.elim (h1 (heq.mpr h2))
  · ring

/-- For `x > 0`, `x < nextUpBinade p x`. -/
theorem self_lt_nextUpBinade (p : ℕ) {x : ℝ} (hx : 0 < x) : x < nextUpBinade p x := by
  rw [nextUpBinade_of_pos p hx]
  linarith [binadeUlp_pos p hx.ne']

/-- For `0 ≤ x`, `x ≤ nextUpBinade p x`. -/
theorem le_nextUpBinade (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ≤ nextUpBinade p x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (self_lt_nextUpBinade p hpos).le

/-- For `x > 0`, `nextUpBinade p x - x = binadeUlp p x`. -/
theorem nextUpBinade_sub_self (p : ℕ) {x : ℝ} (hx : 0 < x) :
    nextUpBinade p x - x = binadeUlp p x := by
  rw [nextUpBinade_of_pos p hx]; ring

/-- For `x > 0`, `nextDownBinade p x < x`. -/
theorem nextDownBinade_lt_self (p : ℕ) {x : ℝ} (hx : 0 < x) : nextDownBinade p x < x := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  rw [nextDownBinade_of_pos p hx]
  split_ifs <;> linarith

/-- For `0 ≤ x`, `nextDownBinade p x ≤ x`. -/
theorem nextDownBinade_le_self (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : nextDownBinade p x ≤ x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (nextDownBinade_lt_self p hpos).le

/-- Lower step size bound for `nextDownBinade` on positive numbers. -/
theorem half_binadeUlp_le_self_sub_nextDownBinade (p : ℕ) {x : ℝ} (hx : 0 < x) :
    binadeUlp p x / 2 ≤ x - nextDownBinade p x := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  rw [nextDownBinade_of_pos p hx]
  split_ifs <;> linarith

/-- Upper step size bound for `nextDownBinade` on positive numbers. -/
theorem self_sub_nextDownBinade_le_binadeUlp (p : ℕ) {x : ℝ} (hx : 0 < x) :
    x - nextDownBinade p x ≤ binadeUlp p x := by
  have hu : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  rw [nextDownBinade_of_pos p hx]
  split_ifs <;> linarith

/-- For `1 ≤ p` and `0 < x`, `0 < nextDownBinade p x`. -/
theorem nextDownBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    0 < nextDownBinade p x := by
  have hlo : (2 : ℝ) ^ binadeExponent x ≤ x := by
    simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
  have hu : binadeUlp p x ≤ (2 : ℝ) ^ binadeExponent x := by
    rw [binadeUlp_eq_zpow_mul_machineEps p hx.ne']
    exact mul_le_of_le_one_right (by positivity) (machineEps_le_one hp)
  have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  rw [nextDownBinade_of_pos p hx]
  split_ifs with heq
  · linarith
  · have hlt : (2 : ℝ) ^ binadeExponent x < x := lt_of_le_of_ne hlo (Ne.symm heq)
    linarith

/-- For `1 ≤ p` and `0 ≤ x`, `0 ≤ nextDownBinade p x`. -/
theorem nextDownBinade_nonneg {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ nextDownBinade p x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (nextDownBinade_pos hp hpos).le

/-- Scaling by a power of two commutes with `nextUpBinade` on positive inputs. -/
theorem nextUpBinade_mul_zpow_two (p : ℕ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    nextUpBinade p (x * (2 : ℝ) ^ k) = nextUpBinade p x * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [nextUpBinade_of_pos p (mul_pos hx hkpos), nextUpBinade_of_pos p hx,
    binadeUlp_mul_zpow_two]
  ring

/-- Scaling by a power of two commutes with `nextDownBinade` on positive inputs. -/
theorem nextDownBinade_mul_zpow_two (p : ℕ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    nextDownBinade p (x * (2 : ℝ) ^ k) = nextDownBinade p x * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hprod : 0 < x * (2 : ℝ) ^ k := mul_pos hx hkpos
  rw [nextDownBinade_of_pos p hprod, nextDownBinade_of_pos p hx,
    binadeExponent_mul_zpow_two hx.ne' k, binadeUlp_mul_zpow_two, zpow_add₀ h2ne]
  have heq : (x * (2 : ℝ) ^ k = (2 : ℝ) ^ binadeExponent x * (2 : ℝ) ^ k) ↔
      (x = (2 : ℝ) ^ binadeExponent x) :=
    mul_right_cancel_iff_of_pos hkpos
  split_ifs with h1 h2 h2
  · ring
  · exact False.elim (h2 (heq.mp h1))
  · exact False.elim (h1 (heq.mpr h2))
  · ring

private lemma isBinaryFloat_pos_div_ulp_mem {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x)
    (hflt : IsBinaryFloat p x) :
    ∃ m : ℤ, (2 ^ (p - 1) : ℤ) ≤ m ∧ m < (2 ^ p : ℤ) ∧ x = (m : ℝ) * binadeUlp p x := by
  have hfix := rnBinade_eq_self_of_isBinaryFloat hp hflt
  rw [rnBinade_of_ne_zero p hx.ne'] at hfix
  set m : ℤ := roundEven (x / binadeUlp p x)
  have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  have hm_ge : (2 ^ (p - 1) : ℤ) ≤ m := by
    have hle_r : ((2 ^ (p - 1) : ℤ) : ℝ) * binadeUlp p x ≤ (m : ℝ) * binadeUlp p x := by
      rw [hfix, binadeUlp_of_ne_zero p hx.ne']
      push_cast
      rw [two_pow_pred_mul_zpow_dr hp]
      simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
    exact_mod_cast le_of_mul_le_mul_right hle_r hu_pos
  have hm_lt : m < (2 ^ p : ℤ) := by
    have hlt_r : (m : ℝ) * binadeUlp p x < ((2 ^ p : ℤ) : ℝ) * binadeUlp p x := by
      rw [hfix, binadeUlp_of_ne_zero p hx.ne']
      push_cast
      rw [two_pow_mul_zpow_dr]
      simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'
    exact_mod_cast lt_of_mul_lt_mul_right hlt_r hu_pos.le
  exact ⟨m, hm_ge, hm_lt, hfix.symm⟩

private lemma le_zpow_sub_half_ulp_of_lt_binade {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hyflt : IsBinaryFloat p y)
    (hlt : binadeExponent y < binadeExponent x) :
    y ≤ (2 : ℝ) ^ binadeExponent x - binadeUlp p x / 2 := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hexp_le : binadeExponent y + 1 ≤ binadeExponent x := by omega
  rcases hexp_le.eq_or_lt with h_eq | h_lt
  · obtain ⟨k, _, hk_lt, hyeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hy hyflt
    have hu_y_pos : 0 < binadeUlp p y := binadeUlp_pos p hy.ne'
    have hk_le : (k : ℝ) ≤ ((2 ^ p - 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ (2 ^ p : ℤ) - 1)
    have hy_le_sub : y ≤ (2 : ℝ) ^ (binadeExponent y + 1) - binadeUlp p y := by
      calc y = (k : ℝ) * binadeUlp p y := hyeq
        _ ≤ ((2 ^ p - 1 : ℤ) : ℝ) * binadeUlp p y :=
            mul_le_mul_of_nonneg_right hk_le hu_y_pos.le
        _ = ((2 ^ p : ℤ) : ℝ) * binadeUlp p y - binadeUlp p y := by push_cast; ring
        _ = (2 : ℝ) ^ (binadeExponent y + 1) - binadeUlp p y := by
            rw [binadeUlp_of_ne_zero p hy.ne']; push_cast; rw [two_pow_mul_zpow_dr]
    have huy_eq : binadeUlp p y = binadeUlp p x / 2 := by
      rw [binadeUlp_of_ne_zero p hy.ne', binadeUlp_of_ne_zero p hx.ne', h_eq,
        show binadeExponent x + 1 - (p : ℤ) = (binadeExponent x - (p : ℤ)) + 1 by ring,
        zpow_add₀ h2ne, zpow_one]
      ring
    linarith [show (2 : ℝ) ^ (binadeExponent y + 1) = (2 : ℝ) ^ binadeExponent x by rw [h_eq]]
  · have hy_lt : y < (2 : ℝ) ^ (binadeExponent y + 1) := by
      simpa [abs_of_pos hy] using abs_lt_zpow_binadeExponent_add_one hy.ne'
    have hpow_le : (2 : ℝ) ^ (binadeExponent y + 1) ≤ (2 : ℝ) ^ (binadeExponent x - 1) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hhalf_le : binadeUlp p x / 2 ≤ (2 : ℝ) ^ (binadeExponent x - 1) := by
      have hhalf : (2 : ℝ) ^ binadeExponent x / 2 = (2 : ℝ) ^ (binadeExponent x - 1) := by
        conv_lhs =>
          rw [show binadeExponent x = (binadeExponent x - 1) + 1 by ring, zpow_add₀ h2ne, zpow_one]
        ring
      rw [← hhalf, binadeUlp_eq_zpow_mul_machineEps p hx.ne']
      have hm1 : machineEps p ≤ 1 := machineEps_le_one hp
      have hpos : (0 : ℝ) < (2 : ℝ) ^ binadeExponent x := by positivity
      nlinarith
    have hsplit : (2 : ℝ) ^ (binadeExponent x - 1) + (2 : ℝ) ^ (binadeExponent x - 1) =
        (2 : ℝ) ^ binadeExponent x := by
      conv_rhs =>
        rw [show binadeExponent x = (binadeExponent x - 1) + 1 by ring, zpow_add₀ h2ne, zpow_one]
      ring
    linarith

/-- For `1 ≤ p` and `0 < x` with `IsBinaryFloat p x`, `nextUpBinade p x` is again a precision-`p`
binary floating-point number. -/
theorem isBinaryFloat_nextUpBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : 0 < x) (hflt : IsBinaryFloat p x) :
    IsBinaryFloat p (nextUpBinade p x) := by
  obtain ⟨m, hm_ge, hm_lt, hxeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hx hflt
  rw [nextUpBinade_of_pos p hx]
  have hval : x + binadeUlp p x = ((m + 1 : ℤ) : ℝ) * binadeUlp p x := by
    push_cast
    nth_rw 1 [hxeq]
    ring
  rcases Int.lt_or_eq_of_le (by omega : m + 1 ≤ (2 ^ p : ℤ)) with hlt | heq
  · have hm1_nn : 0 ≤ m + 1 := by
      have : (1 : ℤ) ≤ 2 ^ (p - 1) := by exact_mod_cast Nat.one_le_pow (p - 1) 2 (by norm_num)
      omega
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨binadeExponent x, m + 1, ?_, ?_, ?_⟩
    · have : ((m + 1).natAbs : ℤ) = m + 1 := Int.natAbs_of_nonneg hm1_nn
      exact_mod_cast (show (2 ^ (p - 1) : ℤ) ≤ (m + 1).natAbs by omega)
    · have : ((m + 1).natAbs : ℤ) = m + 1 := Int.natAbs_of_nonneg hm1_nn
      exact_mod_cast (show ((m + 1).natAbs : ℤ) < 2 ^ p by omega)
    · rw [hval, binadeUlp_of_ne_zero p hx.ne']
  · rw [hval, heq, binadeUlp_of_ne_zero p hx.ne']
    push_cast
    rw [two_pow_mul_zpow_dr]
    exact isBinaryFloat_zpow_two hp (binadeExponent x + 1)

/-- For `1 ≤ p` and `0 < x` with `IsBinaryFloat p x`, `nextDownBinade p x` is again a
precision-`p` binary floating-point number. -/
theorem isBinaryFloat_nextDownBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : 0 < x) (hflt : IsBinaryFloat p x) :
    IsBinaryFloat p (nextDownBinade p x) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [nextDownBinade_of_pos p hx]
  split_ifs with heq
  · have h1le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
    have hpow2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨binadeExponent x - 1, ((2 ^ p - 1 : ℕ) : ℤ), ?_, ?_, ?_⟩
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [binadeUlp_of_ne_zero p hx.ne',
        show binadeExponent x - 1 + 1 - (p : ℤ) = binadeExponent x - (p : ℤ) by ring,
        show (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) / 2 =
          (2 : ℝ) ^ (binadeExponent x - (p : ℤ)) by
          rw [show binadeExponent x + 1 - (p : ℤ) = (binadeExponent x - (p : ℤ)) + 1 by ring,
            zpow_add₀ h2ne, zpow_one]; ring]
      conv_lhs => rw [heq]
      push_cast [h1le]
      rw [binadeExponent_zpow_two, sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ h2ne]
      congr 2; ring
  · obtain ⟨m, hm_ge, hm_lt, hxeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hx hflt
    have hm_gt : (2 ^ (p - 1) : ℤ) < m := by
      by_contra hle
      have hmeq : m = (2 ^ (p - 1) : ℤ) := by omega
      have hpow : x = (2 : ℝ) ^ binadeExponent x := by
        conv_lhs => rw [hxeq, hmeq, binadeUlp_of_ne_zero p hx.ne']
        push_cast; exact two_pow_pred_mul_zpow_dr hp _
      exact heq hpow
    have hm1_nn : 0 ≤ m - 1 := by
      have : (1 : ℤ) ≤ 2 ^ (p - 1) := by exact_mod_cast Nat.one_le_pow (p - 1) 2 (by norm_num)
      omega
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨binadeExponent x, m - 1, ?_, ?_, ?_⟩
    · have : ((m - 1).natAbs : ℤ) = m - 1 := Int.natAbs_of_nonneg hm1_nn
      exact_mod_cast (show (2 ^ (p - 1) : ℤ) ≤ (m - 1).natAbs by omega)
    · have : ((m - 1).natAbs : ℤ) = m - 1 := Int.natAbs_of_nonneg hm1_nn
      exact_mod_cast (show ((m - 1).natAbs : ℤ) < 2 ^ p by omega)
    · rw [← binadeUlp_of_ne_zero p hx.ne']
      push_cast
      rw [sub_mul, one_mul, ← hxeq]

/-- Extremal characterization of `nextUpBinade`: for `1 ≤ p`, `0 < x`, and `IsBinaryFloat p x`,
`nextUpBinade p x` is the least precision-`p` binary float strictly greater than `x`. -/
theorem isLeast_nextUpBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x)
    (hflt : IsBinaryFloat p x) :
    IsLeast {y : ℝ | IsBinaryFloat p y ∧ x < y} (nextUpBinade p x) := by
  refine ⟨⟨isBinaryFloat_nextUpBinade_pos hp hx hflt, self_lt_nextUpBinade p hx⟩, ?_⟩
  rintro y ⟨hyflt, hxy⟩
  have hypos : 0 < y := lt_trans hx hxy
  have hexp_le : binadeExponent x ≤ binadeExponent y := binadeExponent_mono_pos_dr hx hxy.le
  obtain ⟨m, _, hm_lt, hxeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hx hflt
  rw [nextUpBinade_of_pos p hx]
  rcases hexp_le.eq_or_lt with heq | hlt
  · obtain ⟨k, _, _, hyeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hypos hyflt
    have hu_eq : binadeUlp p y = binadeUlp p x := by
      rw [binadeUlp_of_ne_zero p hypos.ne', binadeUlp_of_ne_zero p hx.ne', heq]
    have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
    have hm_k_r : (m : ℝ) < (k : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hu_pos.le
      rw [← hxeq, ← hu_eq, ← hyeq]
      exact hxy
    have hm_k : m + 1 ≤ k := by
      have : m < k := by exact_mod_cast hm_k_r
      omega
    calc x + binadeUlp p x = ((m + 1 : ℤ) : ℝ) * binadeUlp p x := by
          push_cast; nth_rw 1 [hxeq]; ring
      _ ≤ (k : ℝ) * binadeUlp p x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_k) hu_pos.le
      _ = y := by rw [← hu_eq, ← hyeq]
  · have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
    have hpow_hi : (2 : ℝ) ^ (binadeExponent x + 1) ≤ y := by
      have h1 : (2 : ℝ) ^ (binadeExponent x + 1) ≤ (2 : ℝ) ^ binadeExponent y :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have h2 : (2 : ℝ) ^ binadeExponent y ≤ y := by
        simpa [abs_of_pos hypos] using zpow_binadeExponent_le_abs hypos.ne'
      exact le_trans h1 h2
    have hm1_le : ((m + 1 : ℤ) : ℝ) ≤ ((2 ^ p : ℤ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 ≤ (2 ^ p : ℤ))
    calc x + binadeUlp p x = ((m + 1 : ℤ) : ℝ) * binadeUlp p x := by
          push_cast; nth_rw 1 [hxeq]; ring
      _ ≤ ((2 ^ p : ℤ) : ℝ) * binadeUlp p x := mul_le_mul_of_nonneg_right hm1_le hu_pos.le
      _ = (2 : ℝ) ^ (binadeExponent x + 1) := by
          rw [binadeUlp_of_ne_zero p hx.ne']; push_cast; exact two_pow_mul_zpow_dr p _
      _ ≤ y := hpow_hi

/-- Extremal characterization of `nextDownBinade`: for `1 ≤ p`, `0 < x`, and `IsBinaryFloat p x`,
`nextDownBinade p x` is the greatest precision-`p` binary float strictly less than `x`. -/
theorem isGreatest_nextDownBinade_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x)
    (hflt : IsBinaryFloat p x) :
    IsGreatest {y : ℝ | IsBinaryFloat p y ∧ y < x} (nextDownBinade p x) := by
  refine ⟨⟨isBinaryFloat_nextDownBinade_pos hp hx hflt, nextDownBinade_lt_self p hx⟩, ?_⟩
  rintro y ⟨hyflt, hyx⟩
  rcases le_or_gt y 0 with hy0 | hypos
  · exact le_trans hy0 (nextDownBinade_pos hp hx).le
  · have hexp_le : binadeExponent y ≤ binadeExponent x := binadeExponent_mono_pos_dr hypos hyx.le
    rcases hexp_le.eq_or_lt with heq | hlt
    · obtain ⟨m, _, _, hxeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hx hflt
      obtain ⟨k, _, _, hyeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hypos hyflt
      have hu_eq : binadeUlp p y = binadeUlp p x := by
        rw [binadeUlp_of_ne_zero p hypos.ne', binadeUlp_of_ne_zero p hx.ne', heq]
      have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
      have hk_m_r : (k : ℝ) < (m : ℝ) := by
        refine lt_of_mul_lt_mul_right ?_ hu_pos.le
        rw [← hxeq, ← hu_eq, ← hyeq]
        exact hyx
      have hk_m : k ≤ m - 1 := by
        have : k < m := by exact_mod_cast hk_m_r
        omega
      have hne_pow : x ≠ (2 : ℝ) ^ binadeExponent x := by
        intro hpow
        have hy_lt : y < (2 : ℝ) ^ binadeExponent y := by rwa [heq, ← hpow]
        have hy_ge : (2 : ℝ) ^ binadeExponent y ≤ y := by
          simpa [abs_of_pos hypos] using zpow_binadeExponent_le_abs hypos.ne'
        linarith
      rw [nextDownBinade_of_pos p hx, ite_eq_right hne_pow]
      calc y = (k : ℝ) * binadeUlp p x := by rw [← hu_eq, ← hyeq]
        _ ≤ ((m - 1 : ℤ) : ℝ) * binadeUlp p x :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_m) hu_pos.le
        _ = x - binadeUlp p x := by push_cast; nth_rw 2 [hxeq]; ring
    · have hy_bnd := le_zpow_sub_half_ulp_of_lt_binade hp hx hypos hyflt hlt
      rw [nextDownBinade_of_pos p hx]
      split_ifs with heq_x
      · linarith
      · obtain ⟨m, hm_ge, _, hxeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hx hflt
        have hu_x_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
        have hm_gt : (2 ^ (p - 1) : ℤ) < m := by
          by_contra hle
          have hmeq : m = (2 ^ (p - 1) : ℤ) := by omega
          have hpow : x = (2 : ℝ) ^ binadeExponent x := by
            conv_lhs => rw [hxeq, hmeq, binadeUlp_of_ne_zero p hx.ne']
            push_cast; exact two_pow_pred_mul_zpow_dr hp _
          exact heq_x hpow
        have hm1_ge : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ ((m - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (2 ^ (p - 1) : ℤ) ≤ m - 1)
        have hpow_le_nd : (2 : ℝ) ^ binadeExponent x ≤ x - binadeUlp p x := by
          calc (2 : ℝ) ^ binadeExponent x
              = ((2 ^ (p - 1) : ℤ) : ℝ) * binadeUlp p x := by
                rw [binadeUlp_of_ne_zero p hx.ne']; push_cast
                exact (two_pow_pred_mul_zpow_dr hp _).symm
            _ ≤ ((m - 1 : ℤ) : ℝ) * binadeUlp p x :=
                mul_le_mul_of_nonneg_right hm1_ge hu_x_pos.le
            _ = x - binadeUlp p x := by push_cast; nth_rw 2 [hxeq]; ring
        linarith [binadeUlp_pos p hx.ne']

private lemma rnBinade_nearest_pos {p : ℕ} (hp : 1 ≤ p) {x y : ℝ} (hx : 0 < x)
    (hy : IsBinaryFloat p y) :
    |x - rnBinade p x| ≤ |x - y| := by
  have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx.ne'
  have hhalf : |x - rnBinade p x| ≤ binadeUlp p x / 2 := by
    rw [abs_sub_comm]; exact abs_rnBinade_sub_le_half_ulp p x
  rcases le_or_gt y 0 with hy0 | hypos
  · have hlo : (2 : ℝ) ^ binadeExponent x ≤ x := by
      simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
    have hu_le : binadeUlp p x / 2 ≤ (2 : ℝ) ^ binadeExponent x := by
      rw [binadeUlp_eq_zpow_mul_machineEps p hx.ne', machineEps_eq_two_mul_unitRoundoff,
        show (2 : ℝ) ^ binadeExponent x * (2 * unitRoundoff p) / 2 =
          (2 : ℝ) ^ binadeExponent x * unitRoundoff p by ring]
      exact mul_le_of_le_one_right (by positivity)
        (le_trans (unitRoundoff_le_half hp) (by norm_num))
    have hxy_abs : binadeUlp p x / 2 ≤ |x - y| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact le_trans hhalf hxy_abs
  · rcases lt_trichotomy (binadeExponent y) (binadeExponent x) with hlt | heq | hgt
    · have hy_bnd := le_zpow_sub_half_ulp_of_lt_binade hp hx hypos hy hlt
      have hx_lo : (2 : ℝ) ^ binadeExponent x ≤ x := by
        simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
      have hxy_abs : binadeUlp p x / 2 ≤ |x - y| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact le_trans hhalf hxy_abs
    · obtain ⟨k, _, _, hyeq⟩ := isBinaryFloat_pos_div_ulp_mem hp hypos hy
      have hu_eq : binadeUlp p y = binadeUlp p x := by
        rw [binadeUlp_of_ne_zero p hypos.ne', binadeUlp_of_ne_zero p hx.ne', heq]
      rw [rnBinade_of_ne_zero p hx.ne', hyeq, hu_eq]
      have hmul : ∀ z : ℤ, |x - (z : ℝ) * binadeUlp p x| =
          |x / binadeUlp p x - (z : ℝ)| * binadeUlp p x := fun z ↦ by
        rw [show x - (z : ℝ) * binadeUlp p x = (x / binadeUlp p x - (z : ℝ)) * binadeUlp p x by
          field_simp [hu_pos.ne'], abs_mul, abs_of_pos hu_pos]
      rw [hmul, hmul]
      exact mul_le_mul_of_nonneg_right (roundEven_nearest (x / binadeUlp p x) k) hu_pos.le
    · have hpow_hi : (2 : ℝ) ^ (binadeExponent x + 1) ≤ y := by
        have h1 : (2 : ℝ) ^ (binadeExponent x + 1) ≤ (2 : ℝ) ^ binadeExponent y :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have h2 : (2 : ℝ) ^ binadeExponent y ≤ y := by
          simpa [abs_of_pos hypos] using zpow_binadeExponent_le_abs hypos.ne'
        exact le_trans h1 h2
      have hx_lt : x < (2 : ℝ) ^ (binadeExponent x + 1) := by
        simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'
      rcases le_or_gt ((2 : ℝ) ^ (binadeExponent x + 1) - x) (binadeUlp p x / 2) with hclose | hfar
      · have hgt_mid : ((2 ^ p : ℤ) : ℝ) - 1 / 2 ≤ x / binadeUlp p x := by
          rw [le_div_iff₀ hu_pos, sub_mul, binadeUlp_of_ne_zero p hx.ne']
          push_cast
          rw [two_pow_mul_zpow_dr, ← binadeUlp_of_ne_zero p hx.ne']
          linarith
        have hround : roundEven (x / binadeUlp p x) = (2 ^ p : ℤ) := by
          rcases hgt_mid.eq_or_lt with heq | hgt
          · have hdist : |x / binadeUlp p x - ((2 ^ p : ℤ) : ℝ)| ≤ 1 / 2 := by
              rw [abs_le]
              have hlt_top : x / binadeUlp p x < ((2 ^ p : ℤ) : ℝ) := by
                rw [div_lt_iff₀ hu_pos, binadeUlp_of_ne_zero p hx.ne']
                push_cast; rwa [two_pow_mul_zpow_dr]
              constructor <;> linarith
            have heven : Even ((2 ^ p : ℤ)) := by
              rw [show p = (p - 1) + 1 by omega, pow_succ']
              exact ⟨(2 ^ (p - 1) : ℤ), by ring⟩
            exact roundEven_eq_of_even_of_abs_sub_le_half heven hdist
          · have hlt_top : x / binadeUlp p x < ((2 ^ p : ℤ) : ℝ) := by
              rw [div_lt_iff₀ hu_pos, binadeUlp_of_ne_zero p hx.ne']
              push_cast; rwa [two_pow_mul_zpow_dr]
            have hdist : |x / binadeUlp p x - ((2 ^ p : ℤ) : ℝ)| < 1 / 2 := by
              rw [abs_lt]; constructor <;> linarith
            exact roundEven_eq_of_abs_sub_lt_half hdist
        have hrn_eq : rnBinade p x = (2 : ℝ) ^ (binadeExponent x + 1) := by
          rw [rnBinade_of_ne_zero p hx.ne', hround, binadeUlp_of_ne_zero p hx.ne']
          push_cast; exact two_pow_mul_zpow_dr p _
        rw [hrn_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · have hxy_abs : binadeUlp p x / 2 ≤ |x - y| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        exact le_trans hhalf hxy_abs

/-- Nearest-point optimality of `rnBinade`: for `1 ≤ p` and any precision-`p` binary float `y`,
`|x - rnBinade p x| ≤ |x - y|`. -/
theorem rnBinade_nearest {p : ℕ} (hp : 1 ≤ p) (x : ℝ) {y : ℝ} (hy : IsBinaryFloat p y) :
    |x - rnBinade p x| ≤ |x - y| := by
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have h := rnBinade_nearest_pos hp (neg_pos.mpr hxneg) hy.neg
    rw [rnBinade_neg, show -x - -rnBinade p x = -(x - rnBinade p x) by ring,
      show -x - -y = -(x - y) by ring, abs_neg, abs_neg] at h
    exact h
  · simp
  · exact rnBinade_nearest_pos hp hxpos hy

/-- Directed-rounding lower bracket for round-to-nearest: for `1 ≤ p` and `0 ≤ x`,
`nextDownBinade p (rnBinade p x) ≤ x`. -/
theorem nextDownBinade_rnBinade_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    nextDownBinade p (rnBinade p x) ≤ x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨hlo, _⟩ := rnBinade_mem_closed_binade hp hpos
    have hpos2k : (0 : ℝ) < (2 : ℝ) ^ binadeExponent x := by positivity
    have hrpos : 0 < rnBinade p x := lt_of_lt_of_le hpos2k hlo
    have hexp_le : binadeExponent x ≤ binadeExponent (rnBinade p x) := by
      have hmono := binadeExponent_mono_pos_dr hpos2k hlo
      rwa [binadeExponent_zpow_two] at hmono
    have hu_le : binadeUlp p x ≤ binadeUlp p (rnBinade p x) := by
      rw [binadeUlp_of_ne_zero p hpos.ne', binadeUlp_of_ne_zero p hrpos.ne']
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have herr : rnBinade p x - x ≤ binadeUlp p x / 2 :=
      le_trans (le_abs_self _) (abs_rnBinade_sub_le_half_ulp p x)
    have hstep := half_binadeUlp_le_self_sub_nextDownBinade p hrpos
    linarith

/-- Directed-rounding upper bracket for round-to-nearest: for `1 ≤ p` and `0 ≤ x`,
`x ≤ nextUpBinade p (rnBinade p x)`. -/
theorem le_nextUpBinade_rnBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ nextUpBinade p (rnBinade p x) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨hlo, _⟩ := rnBinade_mem_closed_binade hp hpos
    have hpos2k : (0 : ℝ) < (2 : ℝ) ^ binadeExponent x := by positivity
    have hrpos : 0 < rnBinade p x := lt_of_lt_of_le hpos2k hlo
    have hexp_le : binadeExponent x ≤ binadeExponent (rnBinade p x) := by
      have hmono := binadeExponent_mono_pos_dr hpos2k hlo
      rwa [binadeExponent_zpow_two] at hmono
    have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hpos.ne'
    have hu_le : binadeUlp p x ≤ binadeUlp p (rnBinade p x) := by
      rw [binadeUlp_of_ne_zero p hpos.ne', binadeUlp_of_ne_zero p hrpos.ne']
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have herr : x - rnBinade p x ≤ binadeUlp p x / 2 := by
      rw [← neg_sub (rnBinade p x) x]
      exact le_trans (neg_le_abs _) (abs_rnBinade_sub_le_half_ulp p x)
    rw [nextUpBinade_of_pos p hrpos]
    linarith

/-- Strict directed-rounding upper bracket for round-down: for `1 ≤ p` and `0 < x`,
`x < nextUpBinade p (rdBinade p x)`. -/
theorem lt_nextUpBinade_rdBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    x < nextUpBinade p (rdBinade p x) := by
  have hrpos := rdBinade_pos hp hx
  rw [nextUpBinade_of_pos p hrpos, binadeUlp_rdBinade hp hx]
  exact self_lt_rdBinade_add_binadeUlp p hx.ne'

/-- Directed-rounding upper bracket for round-down: for `1 ≤ p` and `0 ≤ x`,
`x ≤ nextUpBinade p (rdBinade p x)`. -/
theorem le_nextUpBinade_rdBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ nextUpBinade p (rdBinade p x) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (lt_nextUpBinade_rdBinade hp hpos).le

end NeighborsAndOptimality

/-! ### Relative error, rounded division and square root, and multiplicative enclosures -/

section RelativeErrorAndArithmetic

/-- Signed relative error `ε_x = (xTilde - x) / x` of an approximation `xTilde` to `x`. -/
noncomputable def signedRelError (x xTilde : ℝ) : ℝ :=
  (xTilde - x) / x

/-- Definitional expansion of `FloatingPoint.signedRelError`. -/
theorem signedRelError_def (x xTilde : ℝ) :
    signedRelError x xTilde = (xTilde - x) / x := by rfl

/-- Unsigned relative error `|ε_x| = |(xTilde - x) / x| = |x - xTilde| / |x|`. -/
noncomputable def unsignedRelError (x xTilde : ℝ) : ℝ :=
  |signedRelError x xTilde|

/-- Definitional expansion of `FloatingPoint.unsignedRelError`. -/
theorem unsignedRelError_def (x xTilde : ℝ) :
    unsignedRelError x xTilde = |signedRelError x xTilde| := by rfl

/-- Symmetric form `unsignedRelError x xTilde = |x - xTilde| / |x|`. -/
theorem unsignedRelError_eq_abs_sub_div_abs (x xTilde : ℝ) :
    unsignedRelError x xTilde = |x - xTilde| / |x| := by
  rw [unsignedRelError_def, signedRelError_def, abs_div, abs_sub_comm]

/-- Reconstruction identity `xTilde = x * (1 + signedRelError x xTilde)` for `x ≠ 0`. -/
theorem approx_eq_mul_one_add_signedRelError {x : ℝ} (hx : x ≠ 0) (xTilde : ℝ) :
    xTilde = x * (1 + signedRelError x xTilde) := by
  rw [signedRelError_def]
  field_simp [hx]
  ring

@[simp, grind =] theorem signedRelError_mul_one_add {x : ℝ} (hx : x ≠ 0) (ε : ℝ) :
    signedRelError x (x * (1 + ε)) = ε := by
  rw [signedRelError_def]
  field_simp [hx]
  ring

@[simp, grind =] theorem unsignedRelError_mul_one_add {x : ℝ} (hx : x ≠ 0) (ε : ℝ) :
    unsignedRelError x (x * (1 + ε)) = |ε| := by
  rw [unsignedRelError_def, signedRelError_mul_one_add hx]

/-- IEEE-754 radix-2 precision-`p` rounded division `rnBinade p (x / y)`. -/
noncomputable def rnDiv (p : ℕ) (x y : ℝ) : ℝ :=
  rnBinade p (x / y)

/-- Definitional expansion of `FloatingPoint.rnDiv`. -/
theorem rnDiv_def (p : ℕ) (x y : ℝ) : rnDiv p x y = rnBinade p (x / y) := by rfl

/-- IEEE-754 radix-2 precision-`p` rounded square root `rnBinade p (√x)`. -/
noncomputable def rnSqrt (p : ℕ) (x : ℝ) : ℝ :=
  rnBinade p (Real.sqrt x)

/-- Definitional expansion of `FloatingPoint.rnSqrt`. -/
theorem rnSqrt_def (p : ℕ) (x : ℝ) : rnSqrt p x = rnBinade p (Real.sqrt x) := by rfl

@[simp, grind =] theorem rnDiv_zero_left (p : ℕ) (y : ℝ) : rnDiv p 0 y = 0 := by
  simp [rnDiv_def]

@[simp, grind =] theorem rnDiv_zero_right (p : ℕ) (x : ℝ) : rnDiv p x 0 = 0 := by
  simp [rnDiv_def]

@[simp, grind =] theorem rnSqrt_zero (p : ℕ) : rnSqrt p 0 = 0 := by
  simp [rnSqrt_def]

/-- `rnDiv p` always lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnDiv {p : ℕ} (hp : 1 ≤ p) (x y : ℝ) :
    IsBinaryFloat p (rnDiv p x y) :=
  isBinaryFloat_rnBinade hp (x / y)

/-- `rnSqrt p` always lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnSqrt {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (rnSqrt p x) :=
  isBinaryFloat_rnBinade hp (Real.sqrt x)

/-- Full binade ULP bound: `binadeUlp p x ≤ 2 * unitRoundoff p * |x|` for all `p` and `x`. -/
theorem binadeUlp_le_two_mul_unitRoundoff_mul_abs (p : ℕ) (x : ℝ) :
    binadeUlp p x ≤ 2 * unitRoundoff p * |x| := by
  linarith [half_binadeUlp_le_unitRoundoff_mul_abs p x]

/-- Relative error bound for round-to-nearest `RN`:
`|x - rnBinade p x| / |x| ≤ unitRoundoff p`. -/
theorem unsignedRelError_rnBinade_le (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    unsignedRelError x (rnBinade p x) ≤ unitRoundoff p := by
  rw [unsignedRelError_eq_abs_sub_div_abs, abs_sub_comm, div_le_iff₀ (abs_pos.mpr hx)]
  exact le_trans (abs_rnBinade_sub_le_half_ulp p x) (half_binadeUlp_le_unitRoundoff_mul_abs p x)

/-- Relative error bound for round-down `RD`:
`|x - rdBinade p x| / |x| ≤ 2 * unitRoundoff p`. -/
theorem unsignedRelError_rdBinade_le (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    unsignedRelError x (rdBinade p x) ≤ 2 * unitRoundoff p := by
  rw [unsignedRelError_eq_abs_sub_div_abs, div_le_iff₀ (abs_pos.mpr hx)]
  exact le_trans (abs_sub_rdBinade_le_binadeUlp p x)
    (binadeUlp_le_two_mul_unitRoundoff_mul_abs p x)

/-- Relative error bound for `nextUp(RD(x))`: for `1 ≤ p` and `0 < x`,
`|x - nextUpBinade p (rdBinade p x)| / |x| ≤ 2 * unitRoundoff p`. -/
theorem unsignedRelError_nextUp_rdBinade_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    unsignedRelError x (nextUpBinade p (rdBinade p x)) ≤ 2 * unitRoundoff p := by
  have hrpos := rdBinade_pos hp hx
  have hlt := lt_nextUpBinade_rdBinade hp hx
  have hle := rdBinade_le_self p x
  rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hx, div_le_iff₀ hx,
    abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), nextUpBinade_of_pos p hrpos,
    binadeUlp_rdBinade hp hx]
  have hdiff : rdBinade p x + binadeUlp p x - x ≤ binadeUlp p x := by linarith
  exact le_trans hdiff
    (by simpa [abs_of_pos hx] using binadeUlp_le_two_mul_unitRoundoff_mul_abs p x)

/-- Relative error bound when replacing `xTilde = x * (1 + εx) > 0` in the same or lower binade
by `nextUpBinade p xTilde`. -/
theorem unsignedRelError_nextUpBinade_le (p : ℕ) {x xTilde εx : ℝ}
    (hx : 0 < x) (hxT : 0 < xTilde) (happrox : xTilde = x * (1 + εx))
    (hexp : binadeExponent xTilde ≤ binadeExponent x) :
    unsignedRelError x (nextUpBinade p xTilde) ≤ |εx| + 2 * unitRoundoff p := by
  have hu_le : binadeUlp p xTilde ≤ binadeUlp p x := by
    rw [binadeUlp_of_ne_zero p hxT.ne', binadeUlp_of_ne_zero p hx.ne']
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hu_x : binadeUlp p x ≤ 2 * unitRoundoff p * x := by
    simpa [abs_of_pos hx] using binadeUlp_le_two_mul_unitRoundoff_mul_abs p x
  have hsub : x - xTilde = (-εx) * x := by rw [happrox]; ring
  rw [unsignedRelError_eq_abs_sub_div_abs, nextUpBinade_of_pos p hxT,
    abs_of_pos hx, div_le_iff₀ hx]
  calc |x - (xTilde + binadeUlp p xTilde)|
      = |(x - xTilde) - binadeUlp p xTilde| := by ring_nf
    _ ≤ |x - xTilde| + |binadeUlp p xTilde| := abs_sub _ _
    _ = |εx| * x + binadeUlp p xTilde := by
        rw [hsub, abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (binadeUlp_pos p hxT.ne')]
    _ ≤ |εx| * x + 2 * unitRoundoff p * x := by linarith
    _ = (|εx| + 2 * unitRoundoff p) * x := by ring

/-- Relative error bound when replacing `xTilde = x * (1 + εx) > 0` in the same or lower binade
by `nextDownBinade p xTilde`. -/
theorem unsignedRelError_nextDownBinade_le (p : ℕ) {x xTilde εx : ℝ}
    (hx : 0 < x) (hxT : 0 < xTilde) (happrox : xTilde = x * (1 + εx))
    (hexp : binadeExponent xTilde ≤ binadeExponent x) :
    unsignedRelError x (nextDownBinade p xTilde) ≤ |εx| + 2 * unitRoundoff p := by
  have hu_le : binadeUlp p xTilde ≤ binadeUlp p x := by
    rw [binadeUlp_of_ne_zero p hxT.ne', binadeUlp_of_ne_zero p hx.ne']
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hu_x : binadeUlp p x ≤ 2 * unitRoundoff p * x := by
    simpa [abs_of_pos hx] using binadeUlp_le_two_mul_unitRoundoff_mul_abs p x
  have hstep2 := self_sub_nextDownBinade_le_binadeUlp p hxT
  have hpos_step : 0 ≤ xTilde - nextDownBinade p xTilde := by
    linarith [nextDownBinade_lt_self p hxT]
  have hsub : x - xTilde = (-εx) * x := by rw [happrox]; ring
  rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hx, div_le_iff₀ hx]
  calc |x - nextDownBinade p xTilde|
      = |(x - xTilde) + (xTilde - nextDownBinade p xTilde)| := by ring_nf
    _ ≤ |x - xTilde| + |xTilde - nextDownBinade p xTilde| := abs_add_le _ _
    _ = |εx| * x + (xTilde - nextDownBinade p xTilde) := by
        rw [hsub, abs_mul, abs_neg, abs_of_pos hx, abs_of_nonneg hpos_step]
    _ ≤ |εx| * x + 2 * unitRoundoff p * x := by linarith
    _ = (|εx| + 2 * unitRoundoff p) * x := by ring

/-- Unconditional multiplicative lower bound for `rnBinade` on `[0, ∞)`:
`x * (1 - unitRoundoff p) ≤ rnBinade p x`. -/
theorem self_mul_one_sub_unitRoundoff_le_rnBinade (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - unitRoundoff p) ≤ rnBinade p x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have h := unsignedRelError_rnBinade_le p hpos.ne'
    rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hpos, div_le_iff₀ hpos, abs_le] at h
    linarith [h.2]

/-- Unconditional multiplicative upper bound for `rnBinade` on `[0, ∞)`:
`rnBinade p x ≤ x * (1 + unitRoundoff p)`. -/
theorem rnBinade_le_self_mul_one_add_unitRoundoff (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rnBinade p x ≤ x * (1 + unitRoundoff p) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have h := unsignedRelError_rnBinade_le p hpos.ne'
    rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hpos, div_le_iff₀ hpos, abs_le] at h
    linarith [h.1]

/-- Unconditional multiplicative lower bound for `rdBinade` on `[0, ∞)`:
`x * (1 - 2 * unitRoundoff p) ≤ rdBinade p x`. -/
theorem self_mul_one_sub_two_unitRoundoff_le_rdBinade (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - 2 * unitRoundoff p) ≤ rdBinade p x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have h := unsignedRelError_rdBinade_le p hpos.ne'
    rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hpos, div_le_iff₀ hpos, abs_le] at h
    linarith [h.2]

/-- Unconditional multiplicative lower bound for `nextDownBinade` on `[0, ∞)`:
`x * (1 - 2 * unitRoundoff p) ≤ nextDownBinade p x`. -/
theorem self_mul_one_sub_two_unitRoundoff_le_nextDownBinade (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - 2 * unitRoundoff p) ≤ nextDownBinade p x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have hstep := self_sub_nextDownBinade_le_binadeUlp p hpos
    have hu := binadeUlp_le_two_mul_unitRoundoff_mul_abs p x
    rw [abs_of_pos hpos] at hu
    linarith

/-- Unconditional multiplicative upper bound for `nextUpBinade` on `[0, ∞)`:
`nextUpBinade p x ≤ x * (1 + 2 * unitRoundoff p)`. -/
theorem nextUpBinade_le_self_mul_one_add_two_unitRoundoff (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    nextUpBinade p x ≤ x * (1 + 2 * unitRoundoff p) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have hstep := nextUpBinade_sub_self p hpos
    have hu := binadeUlp_le_two_mul_unitRoundoff_mul_abs p x
    rw [abs_of_pos hpos] at hu
    linarith

/-- Unconditional multiplicative upper bound for `nextUpBinade p (rdBinade p x)` on `[0, ∞)`
for `1 ≤ p`. -/
theorem nextUpBinade_rdBinade_le_self_mul_one_add_two_unitRoundoff {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : 0 ≤ x) :
    nextUpBinade p (rdBinade p x) ≤ x * (1 + 2 * unitRoundoff p) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have h := unsignedRelError_nextUp_rdBinade_le hp hpos
    rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hpos, div_le_iff₀ hpos, abs_le] at h
    linarith [h.1]

/-- Unconditional multiplicative lower bound for `nextDownBinade p (rnBinade p x)` on `[0, ∞)`
for `1 ≤ p`: `x * (1 - 3 * unitRoundoff p) ≤ nextDownBinade p (rnBinade p x)`. -/
theorem self_mul_one_sub_three_unitRoundoff_le_nextDownBinade_rnBinade {p : ℕ} (hp : 1 ≤ p)
    {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - 3 * unitRoundoff p) ≤ nextDownBinade p (rnBinade p x) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have hrn_pos : 0 < rnBinade p x :=
      lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hpos).1
    have h1 : rnBinade p x * (1 - 2 * unitRoundoff p) ≤ nextDownBinade p (rnBinade p x) :=
      self_mul_one_sub_two_unitRoundoff_le_nextDownBinade p hrn_pos.le
    have h2 : x * (1 - unitRoundoff p) ≤ rnBinade p x :=
      self_mul_one_sub_unitRoundoff_le_rnBinade p hpos.le
    have hcoef : 0 ≤ 1 - 2 * unitRoundoff p := by
      linarith [unitRoundoff_le_half hp]
    have hmul : x * (1 - unitRoundoff p) * (1 - 2 * unitRoundoff p) ≤
        rnBinade p x * (1 - 2 * unitRoundoff p) :=
      mul_le_mul_of_nonneg_right h2 hcoef
    have hquad : x * (1 - 3 * unitRoundoff p) ≤
        x * (1 - unitRoundoff p) * (1 - 2 * unitRoundoff p) := by
      have hid : x * (1 - unitRoundoff p) * (1 - 2 * unitRoundoff p) -
          x * (1 - 3 * unitRoundoff p) = 2 * x * (unitRoundoff p) ^ 2 := by ring
      have hnn : 0 ≤ 2 * x * (unitRoundoff p) ^ 2 := by positivity
      linarith
    exact le_trans hquad (le_trans hmul h1)

/-- Unconditional multiplicative upper bound for `nextUpBinade p (rnBinade p x)` on `[0, ∞)`
for `1 ≤ p`:
`nextUpBinade p (rnBinade p x) ≤ x * (1 + unitRoundoff p) * (1 + 2 * unitRoundoff p)`. -/
theorem nextUpBinade_rnBinade_le_self_mul {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    nextUpBinade p (rnBinade p x) ≤ x * (1 + unitRoundoff p) * (1 + 2 * unitRoundoff p) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have hrn_pos : 0 < rnBinade p x :=
      lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hpos).1
    have h1 : nextUpBinade p (rnBinade p x) ≤ rnBinade p x * (1 + 2 * unitRoundoff p) :=
      nextUpBinade_le_self_mul_one_add_two_unitRoundoff p hrn_pos.le
    have h2 : rnBinade p x ≤ x * (1 + unitRoundoff p) :=
      rnBinade_le_self_mul_one_add_unitRoundoff p hpos.le
    have hcoef : 0 ≤ 1 + 2 * unitRoundoff p := by positivity [unitRoundoff_pos p]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hcoef)

/-! ### Non-vacuity and separation witnesses -/

/-- Separation witness: for `2 ≤ p`, `rdBinade p` strictly separates from `rnBinade p` at
`x = 1 + 3 / 4 * machineEps p` (since `rdBinade` returns `1` while `rnBinade` returns
`1 + machineEps p`). -/
theorem exists_rdBinade_lt_rnBinade {p : ℕ} (hp : 2 ≤ p) :
    ∃ x : ℝ, 0 < x ∧ rdBinade p x < rnBinade p x := by
  have hp1 : 1 ≤ p := by omega
  have heps_pos : 0 < machineEps p := machineEps_pos p
  have heps_le : machineEps p ≤ 1 / 2 := by
    rw [machineEps_eq_two_mul_unitRoundoff]
    have hu : unitRoundoff p ≤ 1 / 4 := by
      rw [unitRoundoff_def]
      calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 / 4 := by norm_num
    linarith
  refine ⟨1 + (3 / 4 : ℝ) * machineEps p, by linarith, ?_⟩
  have hrd : rdBinade p (1 + (3 / 4 : ℝ) * machineEps p) = 1 := by
    refine le_antisymm ?_ ?_
    · have hlt : 1 + (3 / 4 : ℝ) * machineEps p < 1 + machineEps p := by linarith
      have hmem := isGreatest_rdBinade hp1 (1 + (3 / 4 : ℝ) * machineEps p)
      have hbf := hmem.1.1
      have hle := hmem.1.2
      have hpos_rd : 0 < rdBinade p (1 + (3 / 4 : ℝ) * machineEps p) :=
        rdBinade_pos hp1 (by linarith)
      by_contra hgt
      push Not at hgt
      have hmin := (isLeast_nextUpBinade_pos hp1 one_pos (isBinaryFloat_one hp1)).2
        ⟨hbf, hgt⟩
      have hnu : nextUpBinade p 1 = 1 + machineEps p := by
        rw [nextUpBinade_of_pos p one_pos, binadeUlp_one]
      linarith
    · exact (isGreatest_rdBinade hp1 (1 + (3 / 4 : ℝ) * machineEps p)).2
        ⟨isBinaryFloat_one hp1, by linarith⟩
  have hrn : 1 + machineEps p ≤ rnBinade p (1 + (3 / 4 : ℝ) * machineEps p) := by
    refine one_add_machineEps_le_rnBinade_one_add_of_gt hp1 ?_
    rw [machineEps_eq_two_mul_unitRoundoff]
    linarith [unitRoundoff_pos p]
  linarith

/-- Non-vacuity witness for `nextUpBinade` and `nextDownBinade`: at `x = 1`,
`nextDownBinade p 1 < 1` and `1 < nextUpBinade p 1` with both neighbors in `IsBinaryFloat p`
for `1 ≤ p`. -/
theorem exists_nextUpBinade_gt_self {p : ℕ} (hp : 1 ≤ p) :
    IsBinaryFloat p (nextDownBinade p 1) ∧
      IsBinaryFloat p (nextUpBinade p 1) ∧
      nextDownBinade p 1 < 1 ∧ 1 < nextUpBinade p 1 :=
  ⟨isBinaryFloat_nextDownBinade_pos hp one_pos (isBinaryFloat_one hp),
    isBinaryFloat_nextUpBinade_pos hp one_pos (isBinaryFloat_one hp),
    nextDownBinade_lt_self p one_pos, self_lt_nextUpBinade p one_pos⟩

end RelativeErrorAndArithmetic

end FloatingPoint
