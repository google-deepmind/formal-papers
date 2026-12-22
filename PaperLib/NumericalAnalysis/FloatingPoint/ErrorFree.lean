module

public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorFreeTransform
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval

import Mathlib.Tactic.Positivity

/-!
# Sterbenz's Theorem, Directed Rounding, and Error-Free Multiplication

This module builds on `PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding`,
`PaperLib.NumericalAnalysis.FloatingPoint.ExactSub`, and
`PaperLib.NumericalAnalysis.FloatingPoint.ErrorFreeTransform` to provide algebraic closure
properties of the radix-2 precision-`p` binary floating-point grid `FloatingPoint.IsBinaryFloat`,
Sterbenz's exact subtraction theorem with 1-ULP boundary sharpness, IEEE-754 directed rounding
modes (`rnDown`, `rnUp`, `rnZero`) with outward-rounded real intervals (`outwardInterval`), and
fused multiply-add (`fma`) error-free transformations for floating-point multiplication
(`twoProdFMA`).

## Main declarations

- `FloatingPoint.isBinaryFloat_mul_zpow_two_iff`, `FloatingPoint.IsBinaryFloat.zpow_two_mul`,
  `FloatingPoint.IsBinaryFloat.abs`, `FloatingPoint.IsBinaryFloat.exists_significand_of_ne_zero`,
  `FloatingPoint.IsBinaryFloat.mono`, `FloatingPoint.IsBinaryFloat.mul_exact`,
  `FloatingPoint.rnBinade_mul_eq_mul_of_add_le`.
- `FloatingPoint.IsBinaryFloat.sub_of_sterbenz`, `FloatingPoint.rnBinade_sub_eq_sub_of_sterbenz`,
  `FloatingPoint.IsBinaryFloat.sub_of_abs_sub_le`,
  `FloatingPoint.rnBinade_sub_eq_sub_of_abs_sub_le`,
  `FloatingPoint.exists_not_isBinaryFloat_sub_outside_sterbenz`.
- `FloatingPoint.rnDown`, `FloatingPoint.rnDown_eq_rdBinade`, `FloatingPoint.rnUp`,
  `FloatingPoint.rnUp_eq_ruBinade`, `FloatingPoint.rnZero`, `FloatingPoint.isBinaryFloat_rnDown`,
  `FloatingPoint.isBinaryFloat_rnUp`, `FloatingPoint.isBinaryFloat_rnZero`,
  `FloatingPoint.isGreatest_rnDown`, `FloatingPoint.isLeast_rnUp`, `FloatingPoint.rnDown_mono`,
  `FloatingPoint.rnUp_mono`, `FloatingPoint.rnZero_mono`,
  `FloatingPoint.abs_rnDown_sub_le_binadeUlp`, `FloatingPoint.abs_rnUp_sub_le_binadeUlp`,
  `FloatingPoint.abs_rnZero_sub_le_binadeUlp`, `FloatingPoint.isFloatRound_rnDown`,
  `FloatingPoint.isFloatRound_rnUp`, `FloatingPoint.isFloatRound_rnZero`,
  `FloatingPoint.outwardInterval`, `FloatingPoint.mem_outwardInterval_of_mem`,
  `FloatingPoint.outwardInterval_tight`.
- `FloatingPoint.fma`, `FloatingPoint.fma_eq_rnFma`, `FloatingPoint.twoProdFMA`,
  `FloatingPoint.twoProdFMA_eq_twoProd`, `FloatingPoint.isBinaryFloat_mul_sub_rnBinade_mul`,
  `FloatingPoint.fma_neg_rnBinade_mul`, `FloatingPoint.rnBinade_mul_add_fma_neg_rnBinade_mul`,
  `FloatingPoint.abs_fma_neg_rnBinade_mul_le_half_ulp`,
  `FloatingPoint.abs_fma_neg_rnBinade_mul_le`, `FloatingPoint.twoProdFMA_fst_add_snd`.

## References

* Vincent Lafage, *Revisiting "What Every Computer Scientist Should Know About Floating-point
  Arithmetic"*, arXiv:2012.02492 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Grid scaling, dyadic multiples, precision monotonicity, and exact products -/

section GridClosure

private lemma mul_zpow_two_mem_grid {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) := by
  rw [isBinaryFloat_iff] at hx ⊢
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl (zero_mul _)
  · refine Or.inr ⟨e + k, m, hlo, hhi, ?_⟩
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring

/-- `IsBinaryFloat p` is closed under left multiplication by any integer power of two `2 ^ k`. -/
theorem IsBinaryFloat.zpow_two_mul {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) (k : ℤ) :
    IsBinaryFloat p ((2 : ℝ) ^ k * x) := by rw [mul_comm]; exact mul_zpow_two_mem_grid hx k

/-- Scaling invariance of `IsBinaryFloat p` under powers of two. -/
theorem isBinaryFloat_mul_zpow_two_iff (p : ℕ) (x : ℝ) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) ↔ IsBinaryFloat p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_zpow_two_mem_grid h k⟩
  have hk := mul_zpow_two_mem_grid h (-k)
  rwa [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one] at hk

/-- `IsBinaryFloat p` is closed under absolute value. -/
theorem IsBinaryFloat.abs {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) : IsBinaryFloat p |x| := by
  rcases le_or_gt 0 x with h | h; · rwa [abs_of_nonneg h]
  rw [abs_of_neg h]; exact hx.neg

/-- Membership in `IsBinaryFloat p` depends only on `|x|`. -/
@[simp, grind =] theorem isBinaryFloat_abs_iff (p : ℕ) (x : ℝ) :
    IsBinaryFloat p |x| ↔ IsBinaryFloat p x := by
  refine ⟨fun h ↦ ?_, IsBinaryFloat.abs⟩
  rcases le_or_gt 0 x with h0 | h0; · rwa [abs_of_nonneg h0] at h
  rw [abs_of_neg h0] at h; simpa using h.neg

/-- Canonical binade significand representation of a nonzero precision-`p` binary float (`1 ≤ p`):
`x = m * 2 ^ (binadeExponent x + 1 - p)` with `2 ^ (p - 1) ≤ m.natAbs < 2 ^ p`. -/
theorem IsBinaryFloat.exists_significand_of_ne_zero {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    ∃ m : ℤ, 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
      x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) :=
  exists_int_mul_zpow_of_isBinaryFloat hp hx hne

/-- Widening significand precision preserves binary floating-point representability:
if `p ≤ q` and `IsBinaryFloat p x`, then `IsBinaryFloat q x`. -/
theorem IsBinaryFloat.mono {p q : ℕ} (hpq : p ≤ q) {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat q x := by
  rw [isBinaryFloat_iff] at hx ⊢
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl rfl
  · have hp : 1 ≤ p := by
      by_contra hp0
      rw [show p = 0 by omega] at hlo hhi
      omega
    refine Or.inr ⟨e, m * (2 ^ (q - p) : ℤ), ?_, ?_, ?_⟩
    · rw [Int.natAbs_mul, show (2 ^ (q - p) : ℤ).natAbs = 2 ^ (q - p) by simp]
      conv_lhs => rw [show q - 1 = (p - 1) + (q - p) by omega, pow_add]
      exact Nat.mul_le_mul_right _ hlo
    · rw [Int.natAbs_mul, show (2 ^ (q - p) : ℤ).natAbs = 2 ^ (q - p) by simp]
      conv_rhs => rw [show q = p + (q - p) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (q - p))
    · push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega

/-- Exact mixed-precision multiplication: the product of a precision-`p` float and a precision-`q`
float (`1 ≤ p`, `1 ≤ q`) is an exact precision-`r` float whenever `p + q ≤ r`. -/
theorem IsBinaryFloat.mul_exact {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpr : p + q ≤ r)
    {x y : ℝ} (hx : IsBinaryFloat p x) (hy : IsBinaryFloat q y) :
    IsBinaryFloat r (x * y) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · obtain ⟨mx, _, hhix, hxeq⟩ := hx.exists_significand_of_ne_zero hp hx0
      obtain ⟨my, _, hhiy, hyeq⟩ := hy.exists_significand_of_ne_zero hq hy0
      have hprod : x * y = ((mx * my : ℤ) : ℝ) *
          (2 : ℝ) ^ (binadeExponent x + binadeExponent y + 2 - (p : ℤ) - (q : ℤ)) := by
        conv_lhs => rw [hxeq, hyeq]
        push_cast
        rw [show (mx : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) *
            ((my : ℝ) * (2 : ℝ) ^ (binadeExponent y + 1 - (q : ℤ))) =
            (mx : ℝ) * (my : ℝ) * ((2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) *
              (2 : ℝ) ^ (binadeExponent y + 1 - (q : ℤ))) by ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring
      rw [hprod]
      refine isBinaryFloat_int_mul_zpow_of_natAbs_le (by omega) ?_
      calc (mx * my).natAbs = mx.natAbs * my.natAbs := Int.natAbs_mul mx my
        _ ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul hhix.le hhiy.le
        _ = 2 ^ (p + q) := (pow_add 2 p q).symm
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hpr

/-- Mixed-precision product incurs zero rounding error at precision `r` when `p + q ≤ r`. -/
theorem rnBinade_mul_eq_mul_of_add_le {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpr : p + q ≤ r)
    {x y : ℝ} (hx : IsBinaryFloat p x) (hy : IsBinaryFloat q y) :
    rnBinade r (x * y) = x * y :=
  rnBinade_eq_self_of_isBinaryFloat (by omega) (hx.mul_exact hp hq hpr hy)

end GridClosure

/-! ### Sterbenz's exact subtraction theorem and boundary sharpness -/

section Sterbenz

/-- **Sterbenz's theorem**: if `x` and `y` are precision-`p` binary floats (`1 ≤ p`) satisfying
`y / 2 ≤ x ≤ 2 * y`, then `x - y` is an exact precision-`p` binary float. -/
theorem IsBinaryFloat.sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    IsBinaryFloat p (x - y) :=
  isBinaryFloat_sub_of_sterbenz hp hx hy (by linarith) hlo hhi

/-- Benign cancellation under round-to-nearest-even: whenever `1 ≤ p`, `IsBinaryFloat p x`,
`IsBinaryFloat p y`, and `y / 2 ≤ x ≤ 2 * y`, `rnBinade p (x - y) = x - y`. -/
theorem rnBinade_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnBinade p (x - y) = x - y :=
  rnBinade_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Two-sided signed Sterbenz theorem: if `x` and `y` are precision-`p` floats (`1 ≤ p`) with
`|x - y| ≤ |x|` and `|x - y| ≤ |y|`, then `x - y` is an exact precision-`p` float. -/
theorem IsBinaryFloat.sub_of_abs_sub_le {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y)
    (hxle : |x - y| ≤ |x|) (hyle : |x - y| ≤ |y|) :
    IsBinaryFloat p (x - y) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_le] at hyle
    rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_le] at hxle
    exact hx.sub_of_sterbenz hp hy (by linarith) (by linarith)
  · rw [abs_of_neg hy0, abs_le] at hyle
    rw [abs_of_nonpos (by linarith : x ≤ 0), abs_le] at hxle
    simpa [sub_eq_add_neg, add_comm] using
      (hx.neg.sub_of_sterbenz hp hy.neg (by linarith) (by linarith)).neg

/-- Two-sided signed Sterbenz exactness under `rnBinade`: if `1 ≤ p`, `IsBinaryFloat p x`,
`IsBinaryFloat p y`, `|x - y| ≤ |x|`, and `|x - y| ≤ |y|`, then `rnBinade p (x - y) = x - y`. -/
theorem rnBinade_sub_eq_sub_of_abs_sub_le {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y)
    (hxle : |x - y| ≤ |x|) (hyle : |x - y| ≤ |y|) :
    rnBinade p (x - y) = x - y :=
  rnBinade_eq_self_of_isBinaryFloat hp (hx.sub_of_abs_sub_le hp hy hxle hyle)

/-- The floating-point predecessor `1 - unitRoundoff p` of `1` belongs to `IsBinaryFloat p`
for every `1 ≤ p`. -/
theorem isBinaryFloat_one_sub_unitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    IsBinaryFloat p (1 - unitRoundoff p) := by
  have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have h2p : 2 * 2 ^ (p - 1) = 2 ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  rw [isBinaryFloat_iff]
  refine Or.inr ⟨-1, ((2 ^ p - 1 : ℕ) : ℤ), by rw [Int.natAbs_natCast]; omega,
    by rw [Int.natAbs_natCast]; omega, ?_⟩
  rw [unitRoundoff_def, show (-1 : ℤ) + 1 - (p : ℤ) = -(p : ℤ) by ring, Int.cast_natCast,
    Nat.cast_sub (by omega : 1 ≤ 2 ^ p)]; push_cast
  rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero]

/-- `1 + unitRoundoff p` does not belong to `IsBinaryFloat p` for any `1 ≤ p`. -/
theorem not_isBinaryFloat_one_add_unitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsBinaryFloat p (1 + unitRoundoff p) := fun h ↦ by
  have hle := (isLeast_isBinaryFloat_one_add hp).2 ⟨unitRoundoff_pos p, h⟩
  linarith [machineEps_eq_two_mul_unitRoundoff p, unitRoundoff_pos p]

/-- Sharpness of Sterbenz's theorem up to 1 ULP: for every `1 ≤ p`, there exist precision-`p`
binary floats `x = 2` and `y = 1 - unitRoundoff p` such that `y / 2 ≤ x` and
`x = 2 * y + machineEps p` (exceeding `2 * y` by a single ULP), while `x - y` is not a
precision-`p` binary float. -/
theorem exists_not_isBinaryFloat_sub_outside_sterbenz {p : ℕ} (hp : 1 ≤ p) :
    ∃ x y : ℝ, IsBinaryFloat p x ∧ IsBinaryFloat p y ∧ y / 2 ≤ x ∧
      x = 2 * y + machineEps p ∧ ¬ IsBinaryFloat p (x - y) :=
  ⟨2, 1 - unitRoundoff p, by simpa using isBinaryFloat_zpow_two hp 1,
    isBinaryFloat_one_sub_unitRoundoff hp, by linarith [unitRoundoff_pos p],
    by rw [machineEps_eq_two_mul_unitRoundoff]; ring,
    by rw [show (2 : ℝ) - (1 - unitRoundoff p) = 1 + unitRoundoff p by ring]
       exact not_isBinaryFloat_one_add_unitRoundoff hp⟩

end Sterbenz

/-! ### IEEE-754 directed rounding modes and outward interval enclosures -/

section DirectedRounding

/-- IEEE-754 directed rounding toward `-∞` (`roundTowardNegative`) onto the radix-2 precision-`p`
floating-point grid, defined via canonical `DirectedRounding.rdBinade`. -/
@[expose] noncomputable def rnDown (p : ℕ) (x : ℝ) : ℝ := rdBinade p x

theorem rnDown_def (p : ℕ) (x : ℝ) :
    rnDown p x = if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x :=
  rdBinade_def p x

/-- Definitional identification of `rnDown` with canonical `DirectedRounding.rdBinade`. -/
theorem rnDown_eq_rdBinade (p : ℕ) (x : ℝ) : rnDown p x = rdBinade p x := by rfl

@[simp, grind =] theorem rnDown_zero (p : ℕ) : rnDown p 0 = 0 := rdBinade_zero p

/-- Evaluation of `rnDown` on nonzero inputs. -/
theorem rnDown_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnDown p x = (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x := rdBinade_of_ne_zero p hx

/-- IEEE-754 directed rounding toward `+∞` (`roundTowardPositive`) onto the radix-2 precision-`p`
floating-point grid, defined via canonical `DirectedRounding.ruBinade`. -/
@[expose] noncomputable def rnUp (p : ℕ) (x : ℝ) : ℝ := ruBinade p x

theorem rnUp_def (p : ℕ) (x : ℝ) :
    rnUp p x = if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x :=
  ruBinade_def p x

/-- Definitional identification of `rnUp` with canonical `DirectedRounding.ruBinade`. -/
theorem rnUp_eq_ruBinade (p : ℕ) (x : ℝ) : rnUp p x = ruBinade p x := by rfl

@[simp, grind =] theorem rnUp_zero (p : ℕ) : rnUp p 0 = 0 := ruBinade_zero p

/-- Evaluation of `rnUp` on nonzero inputs. -/
theorem rnUp_of_ne_zero (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnUp p x = (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x := ruBinade_of_ne_zero p hx

/-- IEEE-754 directed rounding toward `0` (`roundTowardZero` / truncation) onto the radix-2
precision-`p` floating-point grid. -/
@[expose] noncomputable def rnZero (p : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then rnDown p x else rnUp p x

theorem rnZero_def (p : ℕ) (x : ℝ) :
    rnZero p x = if 0 ≤ x then rnDown p x else rnUp p x := by rfl

@[simp, grind =] theorem rnZero_zero (p : ℕ) : rnZero p 0 = 0 := by simp [rnZero_def]

/-- For `0 ≤ x`, `rnZero p x` agrees with `rnDown p x`. -/
theorem rnZero_of_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : rnZero p x = rnDown p x := by
  simp [rnZero_def, hx]

/-- For `x ≤ 0`, `rnZero p x` agrees with `rnUp p x`. -/
theorem rnZero_of_nonpos (p : ℕ) {x : ℝ} (hx : x ≤ 0) : rnZero p x = rnUp p x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · simp [rnZero_def, not_le.mpr hlt]

/-- Sign duality: rounding `-x` toward `+∞` negates rounding `x` toward `-∞`. -/
@[simp, grind =] theorem rnUp_neg (p : ℕ) (x : ℝ) : rnUp p (-x) = -rnDown p x :=
  ruBinade_neg p x

/-- Sign duality: rounding `-x` toward `-∞` negates rounding `x` toward `+∞`. -/
@[simp, grind =] theorem rnDown_neg (p : ℕ) (x : ℝ) : rnDown p (-x) = -rnUp p x :=
  rdBinade_neg p x

/-- Oddness of truncation: `rnZero p (-x) = -rnZero p x`. -/
@[simp, grind =] theorem rnZero_neg (p : ℕ) (x : ℝ) : rnZero p (-x) = -rnZero p x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [rnZero_of_nonneg p (by linarith : 0 ≤ -x), rnZero_of_nonpos p hneg.le, rnDown_neg]
  · simp
  · rw [rnZero_of_nonpos p (by linarith : -x ≤ 0), rnZero_of_nonneg p hpos.le, rnUp_neg]

/-- Power-of-two scaling equivariance of `rnDown`. -/
theorem rnDown_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnDown p (x * (2 : ℝ) ^ k) = rnDown p x * (2 : ℝ) ^ k :=
  rdBinade_mul_zpow_two p x k

/-- Power-of-two scaling equivariance of `rnUp`. -/
theorem rnUp_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnUp p (x * (2 : ℝ) ^ k) = rnUp p x * (2 : ℝ) ^ k :=
  ruBinade_mul_zpow_two p x k

/-- Power-of-two scaling equivariance of `rnZero`. -/
theorem rnZero_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnZero p (x * (2 : ℝ) ^ k) = rnZero p x * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [rnZero_of_nonneg p (mul_nonneg hx hkpos.le), rnZero_of_nonneg p hx, rnDown_mul_zpow_two]
  · rw [rnZero_of_nonpos p (mul_nonpos_of_nonpos_of_nonneg hx.le hkpos.le),
      rnZero_of_nonpos p hx.le, rnUp_mul_zpow_two]

/-- Lower enclosure bound: `rnDown p x ≤ x` for all `p` and `x`. -/
theorem rnDown_le (p : ℕ) (x : ℝ) : rnDown p x ≤ x := rdBinade_le_self p x

/-- Upper enclosure bound: `x ≤ rnUp p x` for all `p` and `x`. -/
theorem le_rnUp (p : ℕ) (x : ℝ) : x ≤ rnUp p x := le_ruBinade_self p x

/-- `rnDown p x ≤ rnBinade p x` for all `p` and `x`. -/
theorem rnDown_le_rnBinade (p : ℕ) (x : ℝ) : rnDown p x ≤ rnBinade p x :=
  rdBinade_le_rnBinade p x

/-- `rnBinade p x ≤ rnUp p x` for all `p` and `x`. -/
theorem rnBinade_le_rnUp (p : ℕ) (x : ℝ) : rnBinade p x ≤ rnUp p x :=
  rnBinade_le_ruBinade p x

/-- `rnDown p x ≤ rnZero p x` for all `p` and `x`. -/
theorem rnDown_le_rnZero (p : ℕ) (x : ℝ) : rnDown p x ≤ rnZero p x := by
  rw [rnZero_def]; split_ifs; · exact le_rfl
  exact le_trans (rnDown_le p x) (le_rnUp p x)

/-- `rnZero p x ≤ rnUp p x` for all `p` and `x`. -/
theorem rnZero_le_rnUp (p : ℕ) (x : ℝ) : rnZero p x ≤ rnUp p x := by
  rw [rnZero_def]; split_ifs; · exact le_trans (rnDown_le p x) (le_rnUp p x)
  exact le_rfl

/-- Strict 1-ULP error bound for `rnDown` at nonzero `x`: `x - rnDown p x < binadeUlp p x`. -/
theorem sub_rnDown_lt_binadeUlp (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x - rnDown p x < binadeUlp p x := by
  simpa [rnDown_eq_rdBinade] using (by linarith [self_lt_rdBinade_add_binadeUlp p hx] :
    x - rdBinade p x < binadeUlp p x)

/-- Strict 1-ULP error bound for `rnUp` at nonzero `x`: `rnUp p x - x < binadeUlp p x`. -/
theorem rnUp_sub_lt_binadeUlp (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rnUp p x - x < binadeUlp p x :=
  ruBinade_sub_self_lt_binadeUlp p hx

/-- Faithful 1-ULP absolute error bound for `rnDown`: `|rnDown p x - x| ≤ binadeUlp p x`. -/
theorem abs_rnDown_sub_le_binadeUlp (p : ℕ) (x : ℝ) : |rnDown p x - x| ≤ binadeUlp p x := by
  rw [rnDown_eq_rdBinade, abs_sub_comm]
  exact abs_sub_rdBinade_le_binadeUlp p x

/-- Faithful 1-ULP absolute error bound for `rnUp`: `|rnUp p x - x| ≤ binadeUlp p x`. -/
theorem abs_rnUp_sub_le_binadeUlp (p : ℕ) (x : ℝ) : |rnUp p x - x| ≤ binadeUlp p x :=
  abs_ruBinade_sub_le_binadeUlp p x

/-- Faithful 1-ULP absolute error bound for `rnZero`: `|rnZero p x - x| ≤ binadeUlp p x`. -/
theorem abs_rnZero_sub_le_binadeUlp (p : ℕ) (x : ℝ) : |rnZero p x - x| ≤ binadeUlp p x := by
  rw [rnZero_def]; split_ifs; · exact abs_rnDown_sub_le_binadeUlp p x
  exact abs_rnUp_sub_le_binadeUlp p x

private lemma isFloatRound_of_abs_sub_le_binadeUlp {p : ℕ} {x r : ℝ} (h0 : x = 0 → r = 0)
    (herr : |r - x| ≤ binadeUlp p x) : IsFloatRound (machineEps p) x r := by
  by_cases hx : x = 0
  · rw [hx, h0 hx]; exact isFloatRound_self (machineEps_pos p).le 0
  · rw [isFloatRound_iff]
    refine ⟨(r - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx), machineEps_eq_two_mul_unitRoundoff]
    linarith [herr, half_binadeUlp_le_unitRoundoff_mul_abs p x]

/-- Relative error bridge: `rnDown p x` satisfies `IsFloatRound (machineEps p) x (rnDown p x)`. -/
theorem isFloatRound_rnDown (p : ℕ) (x : ℝ) : IsFloatRound (machineEps p) x (rnDown p x) :=
  isFloatRound_of_abs_sub_le_binadeUlp (fun h ↦ by simp [h]) (abs_rnDown_sub_le_binadeUlp p x)

/-- Relative error bridge: `rnUp p x` satisfies `IsFloatRound (machineEps p) x (rnUp p x)`. -/
theorem isFloatRound_rnUp (p : ℕ) (x : ℝ) : IsFloatRound (machineEps p) x (rnUp p x) :=
  isFloatRound_of_abs_sub_le_binadeUlp (fun h ↦ by simp [h]) (abs_rnUp_sub_le_binadeUlp p x)

/-- Relative error bridge: `rnZero p x` satisfies `IsFloatRound (machineEps p) x (rnZero p x)`. -/
theorem isFloatRound_rnZero (p : ℕ) (x : ℝ) : IsFloatRound (machineEps p) x (rnZero p x) :=
  isFloatRound_of_abs_sub_le_binadeUlp (fun h ↦ by simp [h]) (abs_rnZero_sub_le_binadeUlp p x)

/-- `rnDown p x` always lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnDown {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnDown p x) :=
  isBinaryFloat_rdBinade hp x

/-- `rnUp p x` always lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnUp {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnUp p x) :=
  isBinaryFloat_ruBinade hp x

/-- `rnZero p x` always lies in `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnZero {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : IsBinaryFloat p (rnZero p x) := by
  rw [rnZero_def]; split_ifs; · exact isBinaryFloat_rnDown hp x
  exact isBinaryFloat_rnUp hp x

/-- Extremal characterization of `rnDown`: for `1 ≤ p`, `rnDown p x` is the greatest precision-`p`
binary float less than or equal to `x`. -/
theorem isGreatest_rnDown {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsGreatest {f : ℝ | IsBinaryFloat p f ∧ f ≤ x} (rnDown p x) :=
  isGreatest_rdBinade hp x

/-- Extremal characterization of `rnUp`: for `1 ≤ p`, `rnUp p x` is the least precision-`p`
binary float greater than or equal to `x`. -/
theorem isLeast_rnUp {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsLeast {f : ℝ | IsBinaryFloat p f ∧ x ≤ f} (rnUp p x) :=
  isLeast_ruBinade hp x

/-- Galois-connection inequality for `rnDown` (`1 ≤ p`): for `IsBinaryFloat p f`,
`f ≤ rnDown p x ↔ f ≤ x`. -/
theorem le_rnDown_iff {p : ℕ} (hp : 1 ≤ p) {f x : ℝ} (hf : IsBinaryFloat p f) :
    f ≤ rnDown p x ↔ f ≤ x :=
  ⟨fun h ↦ le_trans h (rnDown_le p x), fun h ↦ (isGreatest_rnDown hp x).2 ⟨hf, h⟩⟩

/-- Galois-connection inequality for `rnUp` (`1 ≤ p`): for `IsBinaryFloat p f`,
`rnUp p x ≤ f ↔ x ≤ f`. -/
theorem rnUp_le_iff {p : ℕ} (hp : 1 ≤ p) {x f : ℝ} (hf : IsBinaryFloat p f) :
    rnUp p x ≤ f ↔ x ≤ f :=
  ⟨fun h ↦ le_trans (le_rnUp p x) h, fun h ↦ (isLeast_rnUp hp x).2 ⟨hf, h⟩⟩

/-- Every precision-`p` binary float is a fixed point of `rnDown p` (`1 ≤ p`). -/
theorem rnDown_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    rnDown p x = x :=
  rdBinade_eq_self_of_isBinaryFloat hp hx

/-- Fixed-point characterization for `rnDown p` (`1 ≤ p`). -/
theorem rnDown_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} : rnDown p x = x ↔ IsBinaryFloat p x :=
  rdBinade_eq_self_iff hp

/-- `rnDown p` is idempotent whenever `1 ≤ p`. -/
theorem rnDown_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnDown p (rnDown p x) = rnDown p x :=
  rdBinade_idem hp x

/-- Every precision-`p` binary float is a fixed point of `rnUp p` (`1 ≤ p`). -/
theorem rnUp_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    rnUp p x = x :=
  ruBinade_eq_self_of_isBinaryFloat hp hx

/-- Fixed-point characterization for `rnUp p` (`1 ≤ p`). -/
theorem rnUp_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} : rnUp p x = x ↔ IsBinaryFloat p x :=
  ruBinade_eq_self_iff hp

/-- `rnUp p` is idempotent whenever `1 ≤ p`. -/
theorem rnUp_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnUp p (rnUp p x) = rnUp p x :=
  ruBinade_idem hp x

/-- Every precision-`p` binary float is a fixed point of `rnZero p` (`1 ≤ p`). -/
theorem rnZero_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    rnZero p x = x := by
  rw [rnZero_def]; split_ifs; · exact rnDown_eq_self_of_isBinaryFloat hp hx
  exact rnUp_eq_self_of_isBinaryFloat hp hx

/-- Fixed-point characterization for `rnZero p` (`1 ≤ p`). -/
theorem rnZero_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {x : ℝ} : rnZero p x = x ↔ IsBinaryFloat p x :=
  ⟨fun h ↦ h ▸ isBinaryFloat_rnZero hp x, rnZero_eq_self_of_isBinaryFloat hp⟩

/-- `rnZero p` is idempotent whenever `1 ≤ p`. -/
theorem rnZero_idem {p : ℕ} (hp : 1 ≤ p) (x : ℝ) : rnZero p (rnZero p x) = rnZero p x :=
  rnZero_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnZero hp x)

/-- `rnDown p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnDown_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnDown p) := rdBinade_mono hp

/-- `rnUp p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnUp_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnUp p) := ruBinade_mono hp

/-- `rnZero p` is monotone on `ℝ` whenever `1 ≤ p`. -/
theorem rnZero_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (rnZero p) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [rnZero_of_nonneg p hx0, rnZero_of_nonneg p (le_trans hx0 hxy)]
    exact rnDown_mono hp hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · rw [rnZero_of_nonpos p hx0.le, rnZero_of_nonpos p hy0]
      exact rnUp_mono hp hxy
    · rw [rnZero_of_nonpos p hx0.le, rnZero_of_nonneg p hy0.le]
      calc rnUp p x ≤ rnUp p 0 := rnUp_mono hp hx0.le
        _ = rnDown p 0 := by simp
        _ ≤ rnDown p y := rnDown_mono hp hy0.le

/-- Sterbenz exactness under `rnDown`: for `1 ≤ p`, `IsBinaryFloat p x`, `IsBinaryFloat p y`, and
`y / 2 ≤ x ≤ 2 * y`, `rnDown p (x - y) = x - y`. -/
theorem rnDown_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnDown p (x - y) = x - y :=
  rnDown_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Sterbenz exactness under `rnUp`: for `1 ≤ p`, `IsBinaryFloat p x`, `IsBinaryFloat p y`, and
`y / 2 ≤ x ≤ 2 * y`, `rnUp p (x - y) = x - y`. -/
theorem rnUp_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnUp p (x - y) = x - y :=
  rnUp_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Sterbenz exactness under `rnZero`: for `1 ≤ p`, `IsBinaryFloat p x`, `IsBinaryFloat p y`, and
`y / 2 ≤ x ≤ 2 * y`, `rnZero p (x - y) = x - y`. -/
theorem rnZero_sub_eq_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    rnZero p (x - y) = x - y :=
  rnZero_eq_self_of_isBinaryFloat hp (hx.sub_of_sterbenz hp hy hlo hhi)

/-- Ordering invariant for outward-rounded endpoints: `lo ≤ hi` implies
`rnDown p lo ≤ rnUp p hi`. -/
theorem rnDown_le_rnUp_of_le (p : ℕ) {lo hi : ℝ} (h : lo ≤ hi) : rnDown p lo ≤ rnUp p hi :=
  le_trans (rnDown_le p lo) (le_trans h (le_rnUp p hi))

/-- Outward-rounded endpoint soundness: for `lo ≤ hi`, `[rnDown p lo, rnUp p hi]` encloses
`Set.Icc lo hi`. -/
theorem mem_mk_rnDown_rnUp_of_mem_Icc (p : ℕ) {lo hi x : ℝ} (h : lo ≤ hi)
    (hx : x ∈ Set.Icc lo hi) :
    (NumericalAnalysis.RealInterval.mk (rnDown p lo) (rnUp p hi)
      (rnDown_le_rnUp_of_le p h)).mem x :=
  ⟨le_trans (rnDown_le p lo) hx.1, le_trans hx.2 (le_rnUp p hi)⟩

/-- Outward-rounded precision-`p` floating-point interval `[rnDown p I.lo, rnUp p I.hi]` enclosing
a real closed interval `I`. -/
@[expose] noncomputable def outwardInterval (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    NumericalAnalysis.RealInterval :=
  ⟨rnDown p I.lo, rnUp p I.hi, rnDown_le_rnUp_of_le p I.le⟩

theorem outwardInterval_def (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    outwardInterval p I = ⟨rnDown p I.lo, rnUp p I.hi, rnDown_le_rnUp_of_le p I.le⟩ := by rfl

@[simp, grind =] theorem outwardInterval_lo (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    (outwardInterval p I).lo = rnDown p I.lo := by rfl

@[simp, grind =] theorem outwardInterval_hi (p : ℕ) (I : NumericalAnalysis.RealInterval) :
    (outwardInterval p I).hi = rnUp p I.hi := by rfl

/-- Soundness of outward interval rounding: `outwardInterval p I` encloses every `x` in `I`. -/
theorem mem_outwardInterval_of_mem (p : ℕ) {I : NumericalAnalysis.RealInterval} {x : ℝ}
    (hx : I.mem x) : (outwardInterval p I).mem x :=
  ⟨le_trans (rnDown_le p I.lo) hx.1, le_trans hx.2 (le_rnUp p I.hi)⟩

/-- The lower endpoint of `outwardInterval p I` lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_outwardInterval_lo {p : ℕ} (hp : 1 ≤ p)
    (I : NumericalAnalysis.RealInterval) : IsBinaryFloat p (outwardInterval p I).lo :=
  isBinaryFloat_rnDown hp I.lo

/-- The upper endpoint of `outwardInterval p I` lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_outwardInterval_hi {p : ℕ} (hp : 1 ≤ p)
    (I : NumericalAnalysis.RealInterval) : IsBinaryFloat p (outwardInterval p I).hi :=
  isBinaryFloat_rnUp hp I.hi

/-- Tightness of `outwardInterval`: for `1 ≤ p`, any interval `J` with precision-`p` float
endpoints enclosing `I` satisfies `J.lo ≤ (outwardInterval p I).lo` and
`(outwardInterval p I).hi ≤ J.hi`. -/
theorem outwardInterval_tight {p : ℕ} (hp : 1 ≤ p) {I J : NumericalAnalysis.RealInterval}
    (hlo : IsBinaryFloat p J.lo) (hhi : IsBinaryFloat p J.hi)
    (hsub : ∀ x : ℝ, I.mem x → J.mem x) :
    J.lo ≤ (outwardInterval p I).lo ∧ (outwardInterval p I).hi ≤ J.hi :=
  ⟨(le_rnDown_iff hp hlo).mpr (hsub I.lo I.mem_lo).1,
    (rnUp_le_iff hp hhi).mpr (hsub I.hi I.mem_hi).2⟩

end DirectedRounding

/-! ### Fused multiply-add (`fma`) and error-free multiplication (`twoProdFMA`) -/

section FMA

/-- IEEE-754 fused multiply-add (`FMA`) at radix-2 precision `p`, defined via canonical
`ErrorFreeTransform.rnFma`. -/
@[expose] noncomputable def fma (p : ℕ) (a b c : ℝ) : ℝ := rnFma p a b c

theorem fma_def (p : ℕ) (a b c : ℝ) : fma p a b c = rnBinade p (a * b + c) := by rfl

/-- Definitional identification of `fma` with canonical `ErrorFreeTransform.rnFma`. -/
theorem fma_eq_rnFma (p : ℕ) (a b c : ℝ) : fma p a b c = rnFma p a b c := by rfl

@[simp, grind =] theorem fma_zero_left (p : ℕ) (b c : ℝ) : fma p 0 b c = rnBinade p c :=
  rnFma_zero_left p b c

@[simp, grind =] theorem fma_zero_right (p : ℕ) (a c : ℝ) : fma p a 0 c = rnBinade p c :=
  rnFma_zero_right p a c

@[simp, grind =] theorem fma_add_zero (p : ℕ) (a b : ℝ) : fma p a b 0 = rnBinade p (a * b) :=
  rnFma_add_zero p a b

/-- Multiplicative commutativity in the first two arguments of `fma`. -/
theorem fma_comm (p : ℕ) (a b c : ℝ) : fma p a b c = fma p b a c :=
  rnFma_comm p a b c

@[simp, grind =] theorem fma_neg_left_neg (p : ℕ) (a b c : ℝ) :
    fma p (-a) b (-c) = -fma p a b c :=
  rnFma_neg p a b c

/-- `fma p a b c` always belongs to `IsBinaryFloat p` whenever `1 ≤ p`. -/
theorem isBinaryFloat_fma {p : ℕ} (hp : 1 ≤ p) (a b c : ℝ) : IsBinaryFloat p (fma p a b c) :=
  isBinaryFloat_rnFma hp a b c

/-- `fma p a b c` rounds `a * b + c` with single-rounding relative error `unitRoundoff p`. -/
theorem isFloatRound_fma (p : ℕ) (a b c : ℝ) :
    IsFloatRound (unitRoundoff p) (a * b + c) (fma p a b c) :=
  isFloatRound_rnFma p a b c

/-- FMA-based multiplication error-free transformation returning `(s, e)` with
`s = rnBinade p (a * b)` and `e = fma p a b (-s)`, defined via canonical
`ErrorFreeTransform.twoProd`. -/
@[expose] noncomputable def twoProdFMA (p : ℕ) (a b : ℝ) : ℝ × ℝ := twoProd p a b

theorem twoProdFMA_def (p : ℕ) (a b : ℝ) :
    twoProdFMA p a b = (rnBinade p (a * b), fma p a b (-rnBinade p (a * b))) := by rfl

/-- Definitional identification of `twoProdFMA` with canonical `ErrorFreeTransform.twoProd`. -/
theorem twoProdFMA_eq_twoProd (p : ℕ) (a b : ℝ) :
    twoProdFMA p a b = twoProd p a b := by rfl

@[simp, grind =] theorem twoProdFMA_fst (p : ℕ) (a b : ℝ) :
    (twoProdFMA p a b).1 = rnBinade p (a * b) := by rfl

@[simp, grind =] theorem twoProdFMA_snd (p : ℕ) (a b : ℝ) :
    (twoProdFMA p a b).2 = fma p a b (-rnBinade p (a * b)) := by rfl

/-- Exactness of the product rounding residual: for `1 ≤ p` and precision-`p` binary floats `a, b`,
the exact rounding residual `a * b - rnBinade p (a * b)` is itself an exact precision-`p` binary
float. -/
theorem isBinaryFloat_mul_sub_rnBinade_mul {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (a * b - rnBinade p (a * b)) := by
  simpa [twoProdErr_def] using isBinaryFloat_twoProdErr_of_one_le hp ha hb

/-- Exact error recovery via FMA: for `1 ≤ p` and `IsBinaryFloat p a`, `IsBinaryFloat p b`,
`fma p a b (-rnBinade p (a * b)) = a * b - rnBinade p (a * b)`. -/
theorem fma_neg_rnBinade_mul {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    fma p a b (-rnBinade p (a * b)) = a * b - rnBinade p (a * b) := by
  simpa [fma_eq_rnFma, twoProdErr_def] using rnFma_twoProdErr hp ha hb

/-- Error-free multiplication decomposition: for `1 ≤ p` and `IsBinaryFloat p a`,
`IsBinaryFloat p b`, `rnBinade p (a * b) + fma p a b (-rnBinade p (a * b)) = a * b`. -/
theorem rnBinade_mul_add_fma_neg_rnBinade_mul {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    rnBinade p (a * b) + fma p a b (-rnBinade p (a * b)) = a * b := by
  simpa [fma_eq_rnFma, twoProd_fst, twoProd_snd] using twoProd_fst_add_snd hp ha hb

/-- Half-ULP magnitude bound on the FMA product error term (`1 ≤ p`). -/
theorem abs_fma_neg_rnBinade_mul_le_half_ulp {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |fma p a b (-rnBinade p (a * b))| ≤ binadeUlp p (a * b) / 2 := by
  simpa [fma_eq_rnFma, twoProd_snd] using abs_twoProd_snd_le_half_ulp hp ha hb

/-- Unit-roundoff relative magnitude bound on the FMA product error term (`1 ≤ p`). -/
theorem abs_fma_neg_rnBinade_mul_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |fma p a b (-rnBinade p (a * b))| ≤ unitRoundoff p * |a * b| := by
  simpa [fma_eq_rnFma, twoProd_snd] using abs_twoProd_snd_le hp ha hb

/-- The leading component `(twoProdFMA p a b).1` belongs to `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_twoProdFMA_fst {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    IsBinaryFloat p (twoProdFMA p a b).1 := isBinaryFloat_rnBinade hp (a * b)

/-- The error component `(twoProdFMA p a b).2` belongs to `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_twoProdFMA_snd {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    IsBinaryFloat p (twoProdFMA p a b).2 := isBinaryFloat_fma hp a b (-rnBinade p (a * b))

/-- Exact sum identity `(twoProdFMA p a b).1 + (twoProdFMA p a b).2 = a * b` for precision-`p`
binary floats `a, b` (`1 ≤ p`). -/
theorem twoProdFMA_fst_add_snd {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (twoProdFMA p a b).1 + (twoProdFMA p a b).2 = a * b := by
  simpa [twoProdFMA_eq_twoProd] using twoProd_fst_add_snd hp ha hb

/-- Half-ULP bound on `(twoProdFMA p a b).2` for precision-`p` floats `a, b` (`1 ≤ p`). -/
theorem abs_twoProdFMA_snd_le_half_ulp {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |(twoProdFMA p a b).2| ≤ binadeUlp p (a * b) / 2 := by
  simpa [twoProdFMA_eq_twoProd] using abs_twoProd_snd_le_half_ulp hp ha hb

/-- Relative error bound on `(twoProdFMA p a b).2` for precision-`p` floats `a, b` (`1 ≤ p`). -/
theorem abs_twoProdFMA_snd_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |(twoProdFMA p a b).2| ≤ unitRoundoff p * |a * b| := by
  simpa [twoProdFMA_eq_twoProd] using abs_twoProd_snd_le hp ha hb

end FMA

end FloatingPoint
