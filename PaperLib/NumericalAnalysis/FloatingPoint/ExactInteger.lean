module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Integer Arithmetic and Shared-Exponent Integerization in Binary Floating-Point

This module develops exact integer representation and integer arithmetic inside the radix-2
precision-$p$ IEEE-754 floating-point grid (`FloatingPoint.IsBinaryFloat` and
`FloatingPoint.rnBinade`), together with error bounds for shared-exponent integerization
(`FloatingPoint.intQuantize`):

1. **Exact integer representation**: every integer `z : ℤ` with `z.natAbs ≤ 2 ^ p` (equivalently
   `|(z : ℝ)| ≤ (2 : ℝ) ^ p`) lies in `IsBinaryFloat p` and is fixed by `rnBinade p` whenever
   `1 ≤ p`, while `((2 ^ p + 1 : ℤ) : ℝ)` is never in `IsBinaryFloat p`.
2. **Exact IEEE-754 binary arithmetic on bounded integer sums and dot products**: rounded operations
   `rnAdd`, `rnMul`, left-to-right accumulation `rnSum`, and rounded inner products `rnDot` evaluate
   without rounding error whenever intermediate prefix sums or sums of absolute products stay within
   `2 ^ p`, with uniform-bound and IEEE-754 binary64 ($p = 53$) half-modulus specializations.
3. **Shared-exponent integerization and quantization error bounds**: `intQuantize t e x` rounds
   `x * 2 ^ (t - e)` to the nearest integer (ties to even), yielding sharp bounded integer
   quantizations (`natAbs_intQuantize_le`, `abs_sum_mul_intQuantize_le`), explicit quantization
   error bounds for dot products (`abs_intQuantize_dot_sub_le`,
   `abs_intQuantize_dot_sub_scaled_le`), and combined IEEE-754 rescaling bounds
   (`abs_rnBinade_intQuantize_dot_sub_le`, `abs_rnBinade_rnDot_intQuantize_sub_le`).

## Main declarations

- `FloatingPoint.isBinaryFloat_intCast_of_natAbs_le_two_pow`,
  `FloatingPoint.isBinaryFloat_intCast_of_abs_le_two_pow`,
  `FloatingPoint.isBinaryFloat_natCast_of_le_two_pow`,
  `FloatingPoint.not_isBinaryFloat_two_pow_add_one`,
  `FloatingPoint.rnBinade_intCast_of_natAbs_le_two_pow`,
  `FloatingPoint.rnBinade_intCast_of_abs_le_two_pow`,
  `FloatingPoint.rnBinade_natCast_of_le_two_pow`.
- `FloatingPoint.rnAdd`, `FloatingPoint.rnAdd_def`, `FloatingPoint.rnMul`,
  `FloatingPoint.rnMul_def`, `FloatingPoint.rnSum`, `FloatingPoint.rnSum_zero`,
  `FloatingPoint.rnSum_succ`, `FloatingPoint.rnSum_eq_foldl`, `FloatingPoint.rnDot`,
  `FloatingPoint.rnDot_def`, `FloatingPoint.rnDot_zero`, `FloatingPoint.rnDot_succ`,
  `FloatingPoint.rnDot_eq_foldl`.
- `FloatingPoint.rnAdd_intCast_eq`, `FloatingPoint.rnMul_intCast_eq`,
  `FloatingPoint.rnAdd_two_pow_one_ne`, `FloatingPoint.rnAdd_two_pow_one_eq_two_pow`,
  `FloatingPoint.rnSum_intCast_eq_of_prefix_le`,
  `FloatingPoint.rnSum_intCast_eq_of_sum_natAbs_le`,
  `FloatingPoint.rnDot_intCast_eq_of_sum_natAbs_le`,
  `FloatingPoint.rnDot_intCast_eq_of_uniform_bound`,
  `FloatingPoint.rnDot_intCast_eq_of_half_bound`,
  `FloatingPoint.rnDot_binary64_eq_of_half_bound`,
  `FloatingPoint.rnDot_binary64_eq_of_abs_le_half`.
- `FloatingPoint.intQuantize`, `FloatingPoint.intQuantize_def`,
  `FloatingPoint.natAbs_intQuantize_le`, `FloatingPoint.abs_intQuantize_le`,
  `FloatingPoint.abs_intQuantize_sub_mul_le`, `FloatingPoint.abs_intQuantize_mul_zpow_sub_le`,
  `FloatingPoint.natAbs_sum_mul_intQuantize_le`, `FloatingPoint.abs_sum_mul_intQuantize_le`,
  `FloatingPoint.abs_intQuantize_dot_sub_le`, `FloatingPoint.abs_intQuantize_dot_sub_scaled_le`,
  `FloatingPoint.abs_rnBinade_intQuantize_dot_sub_le_half_ulp`,
  `FloatingPoint.abs_rnBinade_intQuantize_dot_sub_le`, `FloatingPoint.rnDot_intQuantize_eq`,
  `FloatingPoint.abs_rnBinade_rnDot_intQuantize_sub_le`, `FloatingPoint.intQuantize_zpow_two_eq`.

## References

* Tomonori Kouya, *Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication
  on Intel AMX-INT8 and Arm SVE2-i8mm*, arXiv:2609.27831 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace FloatingPoint

/-! ### Exact integer representation in precision-`p` binary floating-point -/

section ExactInteger

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Every integer `z` with `z.natAbs ≤ 2 ^ p` lies on the radix-2 precision-`p` floating-point
grid when `1 ≤ p`. -/
theorem isBinaryFloat_intCast_of_natAbs_le_two_pow {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : z.natAbs ≤ 2 ^ p) : IsBinaryFloat p (z : ℝ) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rcases hz.eq_or_lt with heq | hlt
    · rcases Int.natAbs_eq z with hpos | hneg
      · have hz_eq : (z : ℝ) = (2 : ℝ) ^ (p : ℤ) := by
          rw [hpos, heq, zpow_natCast]; push_cast; rfl
        rw [hz_eq]; exact isBinaryFloat_zpow_two hp (p : ℤ)
      · have hz_eq : (z : ℝ) = -((2 : ℝ) ^ (p : ℤ)) := by
          rw [hneg, heq, zpow_natCast]; push_cast; rfl
        rw [hz_eq]; exact (isBinaryFloat_zpow_two hp (p : ℤ)).neg
    · have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz0
      have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := abs_intCast_eq_natAbs z
      have h1_le : (1 : ℝ) ≤ |(z : ℝ)| := by
        rw [hz_abs]
        exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hz0)
      have hlt_2p : |(z : ℝ)| < (2 : ℝ) ^ (p : ℤ) := by
        rw [hz_abs, zpow_natCast]
        exact_mod_cast hlt
      set e : ℤ := binadeExponent (z : ℝ)
      have he_lo : (2 : ℝ) ^ e ≤ |(z : ℝ)| := zpow_binadeExponent_le_abs hz_ne
      have he_hi : |(z : ℝ)| < (2 : ℝ) ^ (e + 1) := abs_lt_zpow_binadeExponent_add_one hz_ne
      have h2gt : (1 : ℝ) < 2 := by norm_num
      have he_nonneg : 0 ≤ e := by
        have hlt_pow : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (e + 1) := by
          rw [zpow_zero]; exact lt_of_le_of_lt h1_le he_hi
        have hlt_exp : (0 : ℤ) < e + 1 := (zpow_lt_zpow_iff_right₀ h2gt).mp hlt_pow
        omega
      have he_le : e ≤ (p : ℤ) - 1 := by
        have hlt_pow : (2 : ℝ) ^ e < (2 : ℝ) ^ (p : ℤ) := lt_of_le_of_lt he_lo hlt_2p
        have hlt_exp : e < (p : ℤ) := (zpow_lt_zpow_iff_right₀ h2gt).mp hlt_pow
        omega
      set k : ℕ := Int.toNat ((p : ℤ) - 1 - e)
      have hk_eq : (k : ℤ) = (p : ℤ) - 1 - e := Int.toNat_of_nonneg (by omega)
      have hkpos : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      set m : ℤ := z * (2 ^ k : ℤ)
      have hm_abs : (m.natAbs : ℝ) = |(z : ℝ)| * (2 : ℝ) ^ (k : ℤ) := by
        rw [← abs_intCast_eq_natAbs, Int.cast_mul, abs_mul, abs_of_pos (by positivity :
          (0 : ℝ) < ((2 ^ k : ℤ) : ℝ))]
        push_cast; rw [zpow_natCast]
      have hm_lo : 2 ^ (p - 1) ≤ m.natAbs := by
        have hmul : (2 : ℝ) ^ (p - 1) ≤ (m.natAbs : ℝ) := by
          have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [← zpow_natCast, hp1, show (p : ℤ) - 1 = e + (k : ℤ) by omega, zpow_add₀ h2ne, hm_abs]
          exact mul_le_mul_of_nonneg_right he_lo hkpos.le
        exact_mod_cast hmul
      have hm_hi : m.natAbs < 2 ^ p := by
        have hmul : (m.natAbs : ℝ) < (2 : ℝ) ^ p := by
          rw [← zpow_natCast, show (p : ℤ) = (e + 1) + (k : ℤ) by omega, zpow_add₀ h2ne, hm_abs]
          exact mul_lt_mul_of_pos_right he_hi hkpos
        exact_mod_cast hmul
      have hval : (z : ℝ) = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
        have hexp : e + 1 - (p : ℤ) = -(k : ℤ) := by omega
        rw [hexp]
        change (z : ℝ) = ((z * (2 ^ k : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
        push_cast
        rw [← zpow_natCast, mul_assoc, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, mul_one]
      exact (isBinaryFloat_iff p (z : ℝ)).mpr (Or.inr ⟨e, m, hm_lo, hm_hi, hval⟩)

/-- Every integer `z` with `|(z : ℝ)| ≤ (2 : ℝ) ^ p` lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_intCast_of_abs_le_two_pow {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : |(z : ℝ)| ≤ (2 : ℝ) ^ p) : IsBinaryFloat p (z : ℝ) := by
  have hz' : z.natAbs ≤ 2 ^ p := by
    rw [abs_intCast_eq_natAbs] at hz
    exact_mod_cast hz
  exact isBinaryFloat_intCast_of_natAbs_le_two_pow hp hz'

/-- Every natural number `n ≤ 2 ^ p` lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_natCast_of_le_two_pow {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : n ≤ 2 ^ p) :
    IsBinaryFloat p (n : ℝ) := by
  simpa using isBinaryFloat_intCast_of_natAbs_le_two_pow hp (z := (n : ℤ)) (by simpa using hn)

/-- Sharpness witness: `2 ^ p + 1` is never representable in `IsBinaryFloat p` for `1 ≤ p`. -/
theorem not_isBinaryFloat_two_pow_add_one {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsBinaryFloat p ((2 ^ p + 1 : ℤ) : ℝ) := by
  intro h
  rcases (isBinaryFloat_iff p _).mp h with h0 | ⟨e, m, hlo, hhi, heq⟩
  · have hpos : (0 : ℝ) < ((2 ^ p + 1 : ℤ) : ℝ) := by positivity
    linarith
  · have hpos : (0 : ℝ) < ((2 ^ p + 1 : ℤ) : ℝ) := by positivity
    have h2gt : (1 : ℝ) < 2 := by norm_num
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have habs_val : ((2 ^ p + 1 : ℤ) : ℝ) = (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
      rw [← abs_of_pos hpos, heq, abs_mul, abs_of_pos hu_pos, abs_intCast_eq_natAbs]
    have he_ge : (p : ℤ) ≤ e := by
      have hlt1 : (2 : ℝ) ^ (p : ℤ) < ((2 ^ p + 1 : ℤ) : ℝ) := by
        rw [zpow_natCast]; push_cast; linarith
      have hlt2 : (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) <
          (2 : ℝ) ^ (p : ℤ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
        refine mul_lt_mul_of_pos_right ?_ hu_pos
        rw [zpow_natCast]; exact_mod_cast hhi
      have hpow : (2 : ℝ) ^ (p : ℤ) < (2 : ℝ) ^ (e + 1) := by
        calc (2 : ℝ) ^ (p : ℤ) < ((2 ^ p + 1 : ℤ) : ℝ) := hlt1
          _ = (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := habs_val
          _ < (2 : ℝ) ^ (p : ℤ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := hlt2
          _ = (2 : ℝ) ^ (e + 1) := by rw [← zpow_add₀ h2ne]; congr 1; ring
      have hlt_exp : (p : ℤ) < e + 1 := (zpow_lt_zpow_iff_right₀ h2gt).mp hpow
      omega
    have he_le : e ≤ (p : ℤ) := by
      have hp_pow : 2 ≤ 2 ^ p :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hp)
      have hlt1 : ((2 ^ p + 1 : ℤ) : ℝ) < (2 : ℝ) ^ ((p : ℤ) + 1) := by
        rw [zpow_add₀ h2ne, zpow_one, zpow_natCast]
        have hp_pow_real : (2 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hp_pow
        rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
        linarith
      have hle2 : (2 : ℝ) ^ e ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        calc (2 : ℝ) ^ e = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
              rw [← zpow_natCast, hp1, ← zpow_add₀ h2ne]; congr 1; ring
          _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le
      have hpow : (2 : ℝ) ^ e < (2 : ℝ) ^ ((p : ℤ) + 1) := lt_of_le_of_lt hle2 (habs_val ▸ hlt1)
      have hlt_exp : e < (p : ℤ) + 1 := (zpow_lt_zpow_iff_right₀ h2gt).mp hpow
      omega
    have he_eq : e = (p : ℤ) := le_antisymm he_le he_ge
    rw [he_eq, show (p : ℤ) + 1 - (p : ℤ) = 1 by ring, zpow_one] at heq
    have hint : (2 ^ p + 1 : ℤ) = 2 * m := by
      exact_mod_cast (by
        rw [Int.cast_mul, Int.cast_ofNat]; linarith [heq] :
        ((2 ^ p + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ))
    have hpow_even : (2 ^ p : ℤ) = 2 * (2 ^ (p - 1) : ℤ) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp_eq, pow_succ']
    omega

/-- Every integer `z` with `z.natAbs ≤ 2 ^ p` is fixed by `rnBinade p` when `1 ≤ p`. -/
theorem rnBinade_intCast_of_natAbs_le_two_pow {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : z.natAbs ≤ 2 ^ p) : rnBinade p (z : ℝ) = z :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_intCast_of_natAbs_le_two_pow hp hz)

/-- Every integer `z` with `|(z : ℝ)| ≤ (2 : ℝ) ^ p` is fixed by `rnBinade p` when `1 ≤ p`. -/
theorem rnBinade_intCast_of_abs_le_two_pow {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : |(z : ℝ)| ≤ (2 : ℝ) ^ p) : rnBinade p (z : ℝ) = z :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_intCast_of_abs_le_two_pow hp hz)

/-- Every natural number `n ≤ 2 ^ p` is fixed by `rnBinade p` when `1 ≤ p`. -/
theorem rnBinade_natCast_of_le_two_pow {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : n ≤ 2 ^ p) :
    rnBinade p (n : ℝ) = n :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_natCast_of_le_two_pow hp hn)

end ExactInteger

/-! ### Exact IEEE-754 binary arithmetic on bounded integer sums and dot products -/

section ExactArithmetic

/-- IEEE-754 radix-2 precision-`p` rounded addition `rnBinade p (x + y)`. -/
noncomputable def rnAdd (p : ℕ) (x y : ℝ) : ℝ := rnBinade p (x + y)

/-- Definitional expansion of `FloatingPoint.rnAdd`. -/
theorem rnAdd_def (p : ℕ) (x y : ℝ) : rnAdd p x y = rnBinade p (x + y) := by rfl

/-- Commutativity of `FloatingPoint.rnAdd`. -/
theorem rnAdd_comm (p : ℕ) (x y : ℝ) : rnAdd p x y = rnAdd p y x := by
  rw [rnAdd_def, rnAdd_def, add_comm]

@[simp, grind =] theorem rnAdd_zero_left (p : ℕ) (y : ℝ) : rnAdd p 0 y = rnBinade p y := by
  rw [rnAdd_def, zero_add]

@[simp, grind =] theorem rnAdd_zero_right (p : ℕ) (x : ℝ) : rnAdd p x 0 = rnBinade p x := by
  rw [rnAdd_def, add_zero]

@[simp, grind =] theorem rnAdd_neg (p : ℕ) (x y : ℝ) :
    rnAdd p (-x) (-y) = -rnAdd p x y := by
  rw [rnAdd_def, rnAdd_def, ← neg_add, rnBinade_neg]

@[simp, grind =] theorem rnAdd_self_neg (p : ℕ) (x : ℝ) : rnAdd p x (-x) = 0 := by
  rw [rnAdd_def, add_neg_cancel, rnBinade_zero]

@[simp, grind =] theorem rnAdd_neg_self (p : ℕ) (x : ℝ) : rnAdd p (-x) x = 0 := by
  rw [rnAdd_def, neg_add_cancel, rnBinade_zero]

/-- Output of `rnAdd p` always lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnAdd {p : ℕ} (hp : 1 ≤ p) (x y : ℝ) : IsBinaryFloat p (rnAdd p x y) :=
  isBinaryFloat_rnBinade hp (x + y)

/-- IEEE-754 radix-2 precision-`p` rounded multiplication `rnBinade p (x * y)`. -/
noncomputable def rnMul (p : ℕ) (x y : ℝ) : ℝ := rnBinade p (x * y)

/-- Definitional expansion of `FloatingPoint.rnMul`. -/
theorem rnMul_def (p : ℕ) (x y : ℝ) : rnMul p x y = rnBinade p (x * y) := by rfl

/-- Commutativity of `FloatingPoint.rnMul`. -/
theorem rnMul_comm (p : ℕ) (x y : ℝ) : rnMul p x y = rnMul p y x := by
  rw [rnMul_def, rnMul_def, mul_comm]

@[simp, grind =] theorem rnMul_zero (p : ℕ) (x : ℝ) : rnMul p x 0 = 0 := by
  rw [rnMul_def, mul_zero, rnBinade_zero]

@[simp, grind =] theorem zero_rnMul (p : ℕ) (y : ℝ) : rnMul p 0 y = 0 := by
  rw [rnMul_def, zero_mul, rnBinade_zero]

@[simp, grind =] theorem rnMul_one (p : ℕ) (x : ℝ) : rnMul p x 1 = rnBinade p x := by
  rw [rnMul_def, mul_one]

@[simp, grind =] theorem one_rnMul (p : ℕ) (y : ℝ) : rnMul p 1 y = rnBinade p y := by
  rw [rnMul_def, one_mul]

@[simp, grind =] theorem rnMul_neg (p : ℕ) (x y : ℝ) : rnMul p x (-y) = -rnMul p x y := by
  rw [rnMul_def, rnMul_def, mul_neg, rnBinade_neg]

@[simp, grind =] theorem neg_rnMul (p : ℕ) (x y : ℝ) : rnMul p (-x) y = -rnMul p x y := by
  rw [rnMul_def, rnMul_def, neg_mul, rnBinade_neg]

/-- Output of `rnMul p` always lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnMul {p : ℕ} (hp : 1 ≤ p) (x y : ℝ) : IsBinaryFloat p (rnMul p x y) :=
  isBinaryFloat_rnBinade hp (x * y)

/-- Left-to-right IEEE-754 precision-`p` summation starting from `0` and accumulating with
`rnAdd p`. -/
noncomputable def rnSum (p : ℕ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, x => rnAdd p (rnSum p (Fin.init x)) (x (Fin.last _))

@[simp, grind =] theorem rnSum_zero (p : ℕ) (x : Fin 0 → ℝ) : rnSum p x = 0 := by rfl

@[simp, grind =] theorem rnSum_succ (p : ℕ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    rnSum p x = rnAdd p (rnSum p (Fin.init x)) (x (Fin.last n)) := by rfl

/-- Evaluation of `rnSum` on a 1-element vector. -/
theorem rnSum_one (p : ℕ) (x : Fin 1 → ℝ) : rnSum p x = rnBinade p (x 0) := by
  rw [rnSum_succ, rnSum_zero, rnAdd_zero_left]; rfl

/-- `rnSum` agrees with `Fin.foldl` accumulation from `0` using `rnAdd p`. -/
theorem rnSum_eq_foldl (p : ℕ) : ∀ {n : ℕ} (x : Fin n → ℝ),
    rnSum p x = Fin.foldl n (fun acc i ↦ rnAdd p acc (x i)) 0
  | 0, _ => by simp
  | n + 1, x => by
    rw [rnSum_succ, Fin.foldl_succ_last, rnSum_eq_foldl p (Fin.init x)]
    rfl

/-- `rnSum` is odd under negation of the summand tuple. -/
@[simp, grind =] theorem rnSum_neg (p : ℕ) : ∀ {n : ℕ} (x : Fin n → ℝ),
    rnSum p (-x) = -rnSum p x
  | 0, _ => by simp
  | n + 1, x => by
    rw [rnSum_succ, rnSum_succ]
    have hinit : Fin.init (-x) = -(Fin.init x) := by ext i; rfl
    rw [hinit, rnSum_neg p (Fin.init x)]
    change rnAdd p (-rnSum p (Fin.init x)) (-x (Fin.last n)) =
      -rnAdd p (rnSum p (Fin.init x)) (x (Fin.last n))
    exact rnAdd_neg p _ _

/-- Output of `rnSum p` always lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnSum {p : ℕ} (hp : 1 ≤ p) : ∀ {n : ℕ} (x : Fin n → ℝ),
    IsBinaryFloat p (rnSum p x)
  | 0, _ => isBinaryFloat_zero p
  | _ + 1, _ => isBinaryFloat_rnAdd hp _ _

/-- Left-to-right IEEE-754 precision-`p` inner product accumulating `rnMul p (x i) (y i)` with
`rnAdd p` starting from `0`. -/
noncomputable def rnDot (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  rnSum p (fun i ↦ rnMul p (x i) (y i))

/-- Definitional expansion of `FloatingPoint.rnDot`. -/
theorem rnDot_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    rnDot p x y = rnSum p (fun i ↦ rnMul p (x i) (y i)) := by rfl

@[simp, grind =] theorem rnDot_zero (p : ℕ) (x y : Fin 0 → ℝ) : rnDot p x y = 0 := by
  rw [rnDot_def, rnSum_zero]

/-- Recursive left-to-right step of `FloatingPoint.rnDot`. -/
@[simp, grind =] theorem rnDot_succ (p : ℕ) {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    rnDot p x y =
      rnAdd p (rnDot p (Fin.init x) (Fin.init y)) (rnMul p (x (Fin.last n)) (y (Fin.last n))) := by
  rw [rnDot_def, rnSum_succ, rnDot_def]
  rfl

/-- Evaluation of `rnDot` on 1-element vectors when `1 ≤ p`. -/
theorem rnDot_one {p : ℕ} (hp : 1 ≤ p) (x y : Fin 1 → ℝ) :
    rnDot p x y = rnMul p (x 0) (y 0) := by
  rw [rnDot_def, rnSum_one]
  exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnMul hp _ _)

/-- `rnDot` agrees with `Fin.foldl` accumulation from `0` using `rnAdd p` and `rnMul p`. -/
theorem rnDot_eq_foldl (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    rnDot p x y = Fin.foldl n (fun acc i ↦ rnAdd p acc (rnMul p (x i) (y i))) 0 :=
  rnSum_eq_foldl p _

@[simp, grind =] theorem rnDot_neg_left (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    rnDot p (-x) y = -rnDot p x y := by
  rw [rnDot_def, rnDot_def]
  have hfun : (fun i ↦ rnMul p ((-x) i) (y i)) = -(fun i ↦ rnMul p (x i) (y i)) := by
    ext i; simp only [Pi.neg_apply, neg_rnMul]
  rw [hfun]
  exact rnSum_neg p _

@[simp, grind =] theorem rnDot_neg_right (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    rnDot p x (-y) = -rnDot p x y := by
  rw [rnDot_def, rnDot_def]
  have hfun : (fun i ↦ rnMul p (x i) ((-y) i)) = -(fun i ↦ rnMul p (x i) (y i)) := by
    ext i; simp only [Pi.neg_apply, rnMul_neg]
  rw [hfun]
  exact rnSum_neg p _

/-- Output of `rnDot p` always lies in `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnDot {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → ℝ) :
    IsBinaryFloat p (rnDot p x y) :=
  isBinaryFloat_rnSum hp _

/-- Exact IEEE-754 integer addition whenever `|(a + b).natAbs| ≤ 2 ^ p`. -/
theorem rnAdd_intCast_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℤ} (hab : (a + b).natAbs ≤ 2 ^ p) :
    rnAdd p (a : ℝ) (b : ℝ) = (a + b : ℤ) := by
  rw [rnAdd_def, ← Int.cast_add]
  exact rnBinade_intCast_of_natAbs_le_two_pow hp hab

/-- Exact IEEE-754 integer multiplication whenever `|(a * b).natAbs| ≤ 2 ^ p`. -/
theorem rnMul_intCast_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℤ} (hab : (a * b).natAbs ≤ 2 ^ p) :
    rnMul p (a : ℝ) (b : ℝ) = (a * b : ℤ) := by
  rw [rnMul_def, ← Int.cast_mul]
  exact rnBinade_intCast_of_natAbs_le_two_pow hp hab

/-- Sharpness witness for bounded integer addition: `rnAdd p (2 ^ p) 1 ≠ 2 ^ p + 1` for `1 ≤ p`. -/
theorem rnAdd_two_pow_one_ne {p : ℕ} (hp : 1 ≤ p) :
    rnAdd p ((2 ^ p : ℤ) : ℝ) (1 : ℤ) ≠ ((2 ^ p + 1 : ℤ) : ℝ) := by
  intro h
  have hbf : IsBinaryFloat p ((2 ^ p + 1 : ℤ) : ℝ) := h ▸ isBinaryFloat_rnAdd hp _ _
  exact not_isBinaryFloat_two_pow_add_one hp hbf

/-- Exact absorption witness at the integer threshold `2 ^ p` for `2 ≤ p`:
`rnAdd p (2 ^ p) 1 = 2 ^ p`. -/
theorem rnAdd_two_pow_one_eq_two_pow {p : ℕ} (hp : 2 ≤ p) :
    rnAdd p ((2 ^ p : ℤ) : ℝ) (1 : ℤ) = (2 ^ p : ℤ) := by
  rw [rnAdd_def]
  push_cast
  rw [← zpow_natCast]
  exact rnBinade_zpow_two_add_eq_self_of_le hp (p : ℤ) zero_le_one (by
    rw [unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero])

/-- Exact left-to-right IEEE-754 summation of integer tuples whenever every prefix sum has
`natAbs ≤ 2 ^ p`. -/
theorem rnSum_intCast_eq_of_prefix_le {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (s : Fin n → ℤ)
    (hpref : ∀ k : ℕ, k ≤ n →
      (∑ j ∈ Finset.univ.filter (·.val < k), s j).natAbs ≤ 2 ^ p) :
    rnSum p (fun i ↦ (s i : ℝ)) = ∑ i : Fin n, (s i : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hpref_init : ∀ k : ℕ, k ≤ m →
        (∑ j ∈ Finset.univ.filter (·.val < k), Fin.init s j).natAbs ≤ 2 ^ p := by
      intro k hk
      have hmap : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k) =
          (Finset.univ.filter (fun j : Fin m ↦ j.val < k)).image Fin.castSucc := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          exact ⟨⟨j.val, lt_of_lt_of_le hj hk⟩, hj, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          simpa [Fin.val_castSucc] using hi
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), Fin.init s j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k), s j := by
        rw [hmap, Finset.sum_image]
        · exact Finset.sum_congr rfl fun i _ ↦ rfl
        · intro a _ b _ hab; exact Fin.castSucc_injective m hab
      rw [hsum_eq]
      exact hpref k (Nat.le_succ_of_le hk)
    have hinit_eq : rnSum p (fun i ↦ (Fin.init s i : ℝ)) = ∑ i : Fin m, (Fin.init s i : ℝ) :=
      ih (Fin.init s) hpref_init
    have hfull : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < m + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
    have htotal : (∑ j : Fin m, s j.castSucc + s (Fin.last m)).natAbs ≤ 2 ^ p := by
      rw [← Fin.sum_univ_castSucc, ← hfull]
      exact hpref (m + 1) le_rfl
    rw [rnSum_succ, show Fin.init (fun i ↦ (s i : ℝ)) = fun i ↦ (Fin.init s i : ℝ) by ext i; rfl,
      hinit_eq]
    have hsum_cast : ∑ i : Fin m, (Fin.init s i : ℝ) = ((∑ i : Fin m, s i.castSucc : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hsum_cast, rnAdd_intCast_eq hp htotal, Fin.sum_univ_castSucc]
    push_cast; rfl

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ t, f i).natAbs ≤ ∑ i ∈ t, (f i).natAbs := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Exact left-to-right IEEE-754 summation of integer tuples whenever
`∑ i, (s i).natAbs ≤ 2 ^ p`. -/
theorem rnSum_intCast_eq_of_sum_natAbs_le {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (s : Fin n → ℤ)
    (hs : ∑ i : Fin n, (s i).natAbs ≤ 2 ^ p) :
    rnSum p (fun i ↦ (s i : ℝ)) = ∑ i : Fin n, (s i : ℝ) := by
  refine rnSum_intCast_eq_of_prefix_le hp s fun k _ ↦ ?_
  calc (∑ j ∈ Finset.univ.filter (·.val < k), s j).natAbs
      ≤ ∑ j ∈ Finset.univ.filter (·.val < k), (s j).natAbs := natAbs_sum_le_sum_natAbs _ s
    _ ≤ ∑ j : Fin n, (s j).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 2 ^ p := hs

/-- Exact left-to-right IEEE-754 integer inner product whenever
`∑ i, (a i).natAbs * (b i).natAbs ≤ 2 ^ p`. -/
theorem rnDot_intCast_eq_of_sum_natAbs_le {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (a b : Fin n → ℤ)
    (hab : ∑ i : Fin n, (a i).natAbs * (b i).natAbs ≤ 2 ^ p) :
    rnDot p (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) = ∑ i : Fin n, ((a i * b i : ℤ) : ℝ) := by
  have hmul : ∀ i : Fin n, rnMul p (a i : ℝ) (b i : ℝ) = ((a i * b i : ℤ) : ℝ) := by
    intro i
    refine rnMul_intCast_eq hp ?_
    rw [Int.natAbs_mul]
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ (a j).natAbs * (b j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      hab
  rw [rnDot_def, show (fun i ↦ rnMul p (a i : ℝ) (b i : ℝ)) = fun i ↦ ((a i * b i : ℤ) : ℝ) by
    funext i; exact hmul i]
  refine rnSum_intCast_eq_of_sum_natAbs_le hp (fun i ↦ a i * b i) ?_
  simpa only [Int.natAbs_mul] using hab

/-- Exact left-to-right IEEE-754 integer inner product under uniform entry bounds
`(a i).natAbs ≤ B`, `(b i).natAbs ≤ B`, and `n * B ^ 2 ≤ 2 ^ p` (including `n = 0`). -/
theorem rnDot_intCast_eq_of_uniform_bound {p : ℕ} (hp : 1 ≤ p) {n B : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i : Fin n, (a i).natAbs ≤ B) (hb : ∀ i : Fin n, (b i).natAbs ≤ B)
    (hB : n * B ^ 2 ≤ 2 ^ p) :
    rnDot p (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) = ∑ i : Fin n, ((a i * b i : ℤ) : ℝ) := by
  refine rnDot_intCast_eq_of_sum_natAbs_le hp a b ?_
  calc ∑ i : Fin n, (a i).natAbs * (b i).natAbs
      ≤ ∑ _i : Fin n, B * B := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (ha i) (hb i)
    _ = n * B ^ 2 := by simp [sq]
    _ ≤ 2 ^ p := hB

/-- Exact left-to-right IEEE-754 integer inner product under half-modulus bounds
`2 * (a i).natAbs ≤ m`, `2 * (b i).natAbs ≤ m`, and `n * m ^ 2 ≤ 2 ^ (p + 2)`. -/
theorem rnDot_intCast_eq_of_half_bound {p : ℕ} (hp : 1 ≤ p) {n m : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i : Fin n, 2 * (a i).natAbs ≤ m) (hb : ∀ i : Fin n, 2 * (b i).natAbs ≤ m)
    (hm : n * m ^ 2 ≤ 2 ^ (p + 2)) :
    rnDot p (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) = ∑ i : Fin n, ((a i * b i : ℤ) : ℝ) := by
  refine rnDot_intCast_eq_of_sum_natAbs_le hp a b ?_
  have h4 : 4 * ∑ i : Fin n, (a i).natAbs * (b i).natAbs ≤ 4 * 2 ^ p := by
    calc 4 * ∑ i : Fin n, (a i).natAbs * (b i).natAbs
        = ∑ i : Fin n, (2 * (a i).natAbs) * (2 * (b i).natAbs) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ _i : Fin n, m * m := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (ha i) (hb i)
      _ = n * m ^ 2 := by simp [sq]
      _ ≤ 2 ^ (p + 2) := hm
      _ = 4 * 2 ^ p := by rw [pow_add]; ring
  omega

/-- IEEE-754 binary64 (`p = 53`) exact integer inner product under half-modulus bounds
`2 * (a i).natAbs ≤ m`, `2 * (b i).natAbs ≤ m`, and `n * m ^ 2 ≤ 2 ^ 55`. -/
theorem rnDot_binary64_eq_of_half_bound {n m : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i : Fin n, 2 * (a i).natAbs ≤ m) (hb : ∀ i : Fin n, 2 * (b i).natAbs ≤ m)
    (hm : n * m ^ 2 ≤ 2 ^ 55) :
    rnDot 53 (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) = ∑ i : Fin n, ((a i * b i : ℤ) : ℝ) :=
  rnDot_intCast_eq_of_half_bound (by omega : 1 ≤ 53) a b ha hb hm

/-- IEEE-754 binary64 (`p = 53`) exact integer inner product under real half-modulus bounds
`|(a i : ℝ)| ≤ (m : ℝ) / 2`, `|(b i : ℝ)| ≤ (m : ℝ) / 2`, and `n * m ^ 2 ≤ 2 ^ 55`. -/
theorem rnDot_binary64_eq_of_abs_le_half {n m : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i : Fin n, |(a i : ℝ)| ≤ (m : ℝ) / 2)
    (hb : ∀ i : Fin n, |(b i : ℝ)| ≤ (m : ℝ) / 2)
    (hm : n * m ^ 2 ≤ 2 ^ 55) :
    rnDot 53 (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) = ∑ i : Fin n, ((a i * b i : ℤ) : ℝ) := by
  refine rnDot_binary64_eq_of_half_bound a b (fun i ↦ ?_) (fun i ↦ ?_) hm
  · have h : (2 * (a i).natAbs : ℝ) ≤ m := by
      rw [← abs_intCast_eq_natAbs]; linarith [ha i]
    exact_mod_cast h
  · have h : (2 * (b i).natAbs : ℝ) ≤ m := by
      rw [← abs_intCast_eq_natAbs]; linarith [hb i]
    exact_mod_cast h

end ExactArithmetic

/-! ### Shared-exponent integerization and quantization error bounds -/

section Quantization

/-- Shared-exponent integerization `roundEven (x * 2 ^ (t - e))` to `t`-bit signed integers. -/
noncomputable def intQuantize (t : ℕ) (e : ℤ) (x : ℝ) : ℤ :=
  roundEven (x * (2 : ℝ) ^ ((t : ℤ) - e))

/-- Definitional expansion of `FloatingPoint.intQuantize`. -/
theorem intQuantize_def (t : ℕ) (e : ℤ) (x : ℝ) :
    intQuantize t e x = roundEven (x * (2 : ℝ) ^ ((t : ℤ) - e)) := by rfl

@[simp, grind =] theorem intQuantize_zero (t : ℕ) (e : ℤ) : intQuantize t e 0 = 0 := by
  simp [intQuantize_def]

@[simp, grind =] theorem intQuantize_neg (t : ℕ) (e : ℤ) (x : ℝ) :
    intQuantize t e (-x) = -intQuantize t e x := by
  simp [intQuantize_def]

/-- `intQuantize t e` is monotone on `ℝ`. -/
theorem intQuantize_mono (t : ℕ) (e : ℤ) : Monotone (intQuantize t e) := fun _ _ hxy ↦ by
  rw [intQuantize_def, intQuantize_def]
  exact roundEven_mono (mul_le_mul_of_nonneg_right hxy (by positivity))

/-- Magnitude bound on `intQuantize`: if `|x| ≤ 2 ^ e`, then `|(intQuantize t e x : ℝ)| ≤ 2 ^ t`. -/
theorem abs_intQuantize_le {t : ℕ} {e : ℤ} {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ e) :
    |(intQuantize t e x : ℝ)| ≤ (2 : ℝ) ^ t := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hscaled : |x * (2 : ℝ) ^ ((t : ℤ) - e)| ≤ ((2 ^ t : ℤ) : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((t : ℤ) - e))]
    calc |x| * (2 : ℝ) ^ ((t : ℤ) - e)
        ≤ (2 : ℝ) ^ e * (2 : ℝ) ^ ((t : ℤ) - e) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (2 : ℝ) ^ (t : ℤ) := by rw [← zpow_add₀ h2ne]; congr 1; ring
      _ = ((2 ^ t : ℤ) : ℝ) := by rw [zpow_natCast]; push_cast; rfl
  rw [abs_le] at hscaled ⊢
  have hlo : -(2 ^ t : ℤ) ≤ intQuantize t e x := by
    rw [intQuantize_def]
    have hneg_cast : -((2 ^ t : ℤ) : ℝ) = (((-(2 ^ t : ℤ) : ℤ) : ℝ)) := by push_cast; rfl
    rw [hneg_cast] at hscaled
    simpa only [roundEven_intCast] using roundEven_mono hscaled.1
  have hhi : intQuantize t e x ≤ (2 ^ t : ℤ) := by
    rw [intQuantize_def]
    simpa only [roundEven_intCast] using roundEven_mono hscaled.2
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

/-- Integer `natAbs` bound on `intQuantize`: if `|x| ≤ 2 ^ e`, then
`(intQuantize t e x).natAbs ≤ 2 ^ t`. -/
theorem natAbs_intQuantize_le {t : ℕ} {e : ℤ} {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ e) :
    (intQuantize t e x).natAbs ≤ 2 ^ t := by
  have h : ((intQuantize t e x).natAbs : ℝ) ≤ (2 : ℝ) ^ t := by
    rw [← abs_intCast_eq_natAbs]; exact abs_intQuantize_le hx
  exact_mod_cast h

/-- Scaled quantization error bound: `|(intQuantize t e x : ℝ) - x * 2 ^ (t - e)| ≤ 1 / 2`. -/
theorem abs_intQuantize_sub_mul_le (t : ℕ) (e : ℤ) (x : ℝ) :
    |(intQuantize t e x : ℝ) - x * (2 : ℝ) ^ ((t : ℤ) - e)| ≤ 1 / 2 := by
  rw [intQuantize_def]; exact abs_roundEven_sub_le_half _

/-- Unscaled quantization error bound:
`|(intQuantize t e x : ℝ) * 2 ^ (e - t) - x| ≤ 2 ^ (e - t - 1)`. -/
theorem abs_intQuantize_mul_zpow_sub_le (t : ℕ) (e : ℤ) (x : ℝ) :
    |(intQuantize t e x : ℝ) * (2 : ℝ) ^ (e - (t : ℤ)) - x| ≤ (2 : ℝ) ^ (e - (t : ℤ) - 1) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (e - (t : ℤ)) := by positivity
  have hid : (intQuantize t e x : ℝ) * (2 : ℝ) ^ (e - (t : ℤ)) - x =
      ((intQuantize t e x : ℝ) - x * (2 : ℝ) ^ ((t : ℤ) - e)) * (2 : ℝ) ^ (e - (t : ℤ)) := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ h2ne, show ((t : ℤ) - e) + (e - (t : ℤ)) = 0 by ring,
      zpow_zero, mul_one]
  rw [hid, abs_mul, abs_of_pos hpos]
  calc |(intQuantize t e x : ℝ) - x * (2 : ℝ) ^ ((t : ℤ) - e)| * (2 : ℝ) ^ (e - (t : ℤ))
      ≤ (1 / 2) * (2 : ℝ) ^ (e - (t : ℤ)) :=
        mul_le_mul_of_nonneg_right (abs_intQuantize_sub_mul_le t e x) hpos.le
    _ = (2 : ℝ) ^ (e - (t : ℤ) - 1) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ h2ne]
        congr 1; ring

/-- `natAbs` bound on the quantized integer dot product:
`|(∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k)).natAbs| ≤ K * 2 ^ (2 * t)`. -/
theorem natAbs_sum_mul_intQuantize_le {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) :
    (∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k)).natAbs ≤ K * 2 ^ (2 * t) := by
  calc (∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k)).natAbs
      ≤ ∑ k : Fin K, (intQuantize t e (a k) * intQuantize t f (b k)).natAbs :=
        natAbs_sum_le_sum_natAbs _ _
    _ = ∑ k : Fin K, (intQuantize t e (a k)).natAbs * (intQuantize t f (b k)).natAbs := by
        refine Finset.sum_congr rfl fun k _ ↦ Int.natAbs_mul _ _
    _ ≤ ∑ _k : Fin K, 2 ^ t * 2 ^ t :=
        Finset.sum_le_sum fun k _ ↦
          Nat.mul_le_mul (natAbs_intQuantize_le (ha k)) (natAbs_intQuantize_le (hb k))
    _ = K * 2 ^ (2 * t) := by
        simp [← pow_add, two_mul]

/-- Absolute value bound on the quantized integer dot product:
`|(∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k) : ℤ)| ≤ (K : ℤ) * 2 ^ (2 * t)`. -/
theorem abs_sum_mul_intQuantize_le {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) :
    |(∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k) : ℤ)| ≤
      (K : ℤ) * 2 ^ (2 * t) := by
  have h := natAbs_sum_mul_intQuantize_le (t := t) ha hb
  have hcast : ((∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k)).natAbs : ℤ) ≤
      ((K * 2 ^ (2 * t) : ℕ) : ℤ) := by exact_mod_cast h
  rw [← Int.abs_eq_natAbs] at hcast
  push_cast at hcast
  exact hcast

/-- Exact quantization error bound for a shared-exponent integerized inner product:
`|(∑ k, q_a(k) * q_b(k)) * 2^(e + f - 2t) - ∑ k, a k * b k| ≤
K * 2^(e + f) * (2^(-t) + 2^(-(2t + 2)))`. -/
theorem abs_intQuantize_dot_sub_le {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) :
    |(∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
        (2 : ℝ) ^ (e + f - 2 * (t : ℤ)) - ∑ k : Fin K, a k * b k| ≤
      (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  let aHat : Fin K → ℝ := fun k ↦ (intQuantize t e (a k) : ℝ) * (2 : ℝ) ^ (e - (t : ℤ))
  let bHat : Fin K → ℝ := fun k ↦ (intQuantize t f (b k) : ℝ) * (2 : ℝ) ^ (f - (t : ℤ))
  have hsplit : (∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
        (2 : ℝ) ^ (e + f - 2 * (t : ℤ)) - ∑ k : Fin K, a k * b k =
      ∑ k : Fin K, (aHat k * bHat k - a k * b k) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : (2 : ℝ) ^ (e + f - 2 * (t : ℤ)) =
        (2 : ℝ) ^ (e - (t : ℤ)) * (2 : ℝ) ^ (f - (t : ℤ)) := by
      rw [← zpow_add₀ h2ne]; congr 1; ring
    simp only [aHat, bHat]
    rw [hexp]; ring
  have hterm : ∀ k : Fin K, |aHat k * bHat k - a k * b k| ≤
      (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
    intro k
    have hda : |aHat k - a k| ≤ (2 : ℝ) ^ (e - (t : ℤ) - 1) :=
      abs_intQuantize_mul_zpow_sub_le t e (a k)
    have hdb : |bHat k - b k| ≤ (2 : ℝ) ^ (f - (t : ℤ) - 1) :=
      abs_intQuantize_mul_zpow_sub_le t f (b k)
    have hid : aHat k * bHat k - a k * b k =
        a k * (bHat k - b k) + b k * (aHat k - a k) + (aHat k - a k) * (bHat k - b k) := by ring
    have h1 : |a k| * |bHat k - b k| ≤ (2 : ℝ) ^ e * (2 : ℝ) ^ (f - (t : ℤ) - 1) :=
      mul_le_mul (ha k) hdb (abs_nonneg _) (by positivity)
    have h2 : |b k| * |aHat k - a k| ≤ (2 : ℝ) ^ f * (2 : ℝ) ^ (e - (t : ℤ) - 1) :=
      mul_le_mul (hb k) hda (abs_nonneg _) (by positivity)
    have h3 : |aHat k - a k| * |bHat k - b k| ≤
        (2 : ℝ) ^ (e - (t : ℤ) - 1) * (2 : ℝ) ^ (f - (t : ℤ) - 1) :=
      mul_le_mul hda hdb (abs_nonneg _) (by positivity)
    have hp1 : (2 : ℝ) ^ e * (2 : ℝ) ^ (f - (t : ℤ) - 1) =
        (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(t : ℤ) - 1) := by
      rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne]; congr 1; ring
    have hp2 : (2 : ℝ) ^ f * (2 : ℝ) ^ (e - (t : ℤ) - 1) =
        (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(t : ℤ) - 1) := by
      rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne]; congr 1; ring
    have hp3 : (2 : ℝ) ^ (e - (t : ℤ) - 1) * (2 : ℝ) ^ (f - (t : ℤ) - 1) =
        (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(2 * t + 2 : ℤ)) := by
      rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne]; congr 1; ring
    have hhalf : (2 : ℝ) ^ (-(t : ℤ) - 1) + (2 : ℝ) ^ (-(t : ℤ) - 1) = (2 : ℝ) ^ (-(t : ℤ)) := by
      rw [← two_mul]
      calc (2 : ℝ) * (2 : ℝ) ^ (-(t : ℤ) - 1)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(t : ℤ) - 1) := by rw [zpow_one]
        _ = (2 : ℝ) ^ (-(t : ℤ)) := by rw [← zpow_add₀ h2ne]; congr 1; ring
    calc |aHat k * bHat k - a k * b k|
        = |a k * (bHat k - b k) + b k * (aHat k - a k) + (aHat k - a k) * (bHat k - b k)| := by
          rw [hid]
      _ ≤ |a k * (bHat k - b k) + b k * (aHat k - a k)| + |(aHat k - a k) * (bHat k - b k)| :=
          abs_add_le _ _
      _ ≤ |a k * (bHat k - b k)| + |b k * (aHat k - a k)| + |(aHat k - a k) * (bHat k - b k)| := by
          linarith [abs_add_le (a k * (bHat k - b k)) (b k * (aHat k - a k))]
      _ = |a k| * |bHat k - b k| + |b k| * |aHat k - a k| + |aHat k - a k| * |bHat k - b k| := by
          simp only [abs_mul]
      _ ≤ (2 : ℝ) ^ e * (2 : ℝ) ^ (f - (t : ℤ) - 1) + (2 : ℝ) ^ f * (2 : ℝ) ^ (e - (t : ℤ) - 1) +
            (2 : ℝ) ^ (e - (t : ℤ) - 1) * (2 : ℝ) ^ (f - (t : ℤ) - 1) := by linarith
      _ = (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
          rw [hp1, hp2, hp3, add_assoc]
          have hsum2 : (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(t : ℤ) - 1) +
              ((2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(t : ℤ) - 1) +
                (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) =
              (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ) - 1) + (2 : ℝ) ^ (-(t : ℤ) - 1) +
                (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by ring
          rw [hsum2, hhalf]
  rw [hsplit]
  calc |∑ k : Fin K, (aHat k * bHat k - a k * b k)|
      ≤ ∑ k : Fin K, |aHat k * bHat k - a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Scaled-integer quantization error bound:
`|(∑ k, q_a(k) * q_b(k)) - (∑ k, a k * b k) * 2^(2t - (e + f))| ≤ K * (2^t + 1 / 4)`. -/
theorem abs_intQuantize_dot_sub_scaled_le {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) :
    |(∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) -
        (∑ k : Fin K, a k * b k) * (2 : ℝ) ^ (2 * (t : ℤ) - (e + f))| ≤
      (K : ℝ) * ((2 : ℝ) ^ t + 1 / 4) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) := by positivity
  have hzero : (e + f - 2 * (t : ℤ)) + (2 * (t : ℤ) - (e + f)) = 0 := by ring
  have hid : (∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) -
        (∑ k : Fin K, a k * b k) * (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) =
      ((∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ)) - ∑ k : Fin K, a k * b k) *
        (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ h2ne, hzero, zpow_zero, mul_one]
  have hrhs : (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) *
        (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) =
      (K : ℝ) * ((2 : ℝ) ^ t + 1 / 4) := by
    have hpow1 : (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) =
        (2 : ℝ) ^ t := by
      rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne, ← zpow_natCast]; congr 1; ring
    have hpow2 : (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(2 * t + 2 : ℤ)) *
        (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) = 1 / 4 := by
      rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne,
        show (e + f) + -(2 * t + 2 : ℤ) + (2 * (t : ℤ) - (e + f)) = (-2 : ℤ) by ring]
      norm_num
    calc (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) *
          (2 : ℝ) ^ (2 * (t : ℤ) - (e + f))
        = (K : ℝ) * ((2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(t : ℤ)) * (2 : ℝ) ^ (2 * (t : ℤ) - (e + f)) +
            (2 : ℝ) ^ (e + f) * (2 : ℝ) ^ (-(2 * t + 2 : ℤ)) *
              (2 : ℝ) ^ (2 * (t : ℤ) - (e + f))) := by ring
      _ = (K : ℝ) * ((2 : ℝ) ^ t + 1 / 4) := by rw [hpow1, hpow2]
  rw [hid, abs_mul, abs_of_pos hpos, ← hrhs]
  exact mul_le_mul_of_nonneg_right (abs_intQuantize_dot_sub_le ha hb) hpos.le

/-- Combined IEEE-754 rescaling and quantization error bound in explicit half-ULP form. -/
theorem abs_rnBinade_intQuantize_dot_sub_le_half_ulp (p : ℕ) {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) :
    |rnBinade p ((∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) -
        ∑ k : Fin K, a k * b k| ≤
      binadeUlp p ((∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) / 2 +
        (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  let cScaled : ℝ :=
    (∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
      (2 : ℝ) ^ (e + f - 2 * (t : ℤ))
  calc |rnBinade p cScaled - ∑ k : Fin K, a k * b k|
      = |(rnBinade p cScaled - cScaled) + (cScaled - ∑ k : Fin K, a k * b k)| := by ring_nf
    _ ≤ |rnBinade p cScaled - cScaled| + |cScaled - ∑ k : Fin K, a k * b k| := abs_add_le _ _
    _ ≤ binadeUlp p cScaled / 2 +
          (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) :=
        add_le_add (abs_rnBinade_sub_le_half_ulp p cScaled) (abs_intQuantize_dot_sub_le ha hb)

/-- Closed-form IEEE-754 rescaling and quantization error bound:
`|rnBinade p (cHat * 2^(e + f - 2t)) - ∑ k, a k * b k| ≤
K * 2^(e + f) * (u_p + 2^(-t) + 2^(-(2t + 2)))`. -/
theorem abs_rnBinade_intQuantize_dot_sub_le (p : ℕ) {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) :
    |rnBinade p ((∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) -
        ∑ k : Fin K, a k * b k| ≤
      (K : ℝ) * (2 : ℝ) ^ (e + f) *
        (unitRoundoff p + (2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  let cHat : ℝ := ∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ)
  have hcHat_abs : |cHat| ≤ (K : ℝ) * (2 : ℝ) ^ (2 * t) := by
    have hz : ((∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k) : ℤ) : ℝ) = cHat := by
      simp only [cHat]; push_cast; rfl
    rw [← hz, ← Int.cast_abs]
    exact_mod_cast abs_sum_mul_intQuantize_le ha hb
  have hulp : binadeUlp p (cHat * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) / 2 ≤
      (K : ℝ) * (2 : ℝ) ^ (e + f) * unitRoundoff p := by
    calc binadeUlp p (cHat * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) / 2
        ≤ unitRoundoff p * |cHat * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))| :=
          half_binadeUlp_le_unitRoundoff_mul_abs p _
      _ = unitRoundoff p * (|cHat| * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (e + f - 2 * (t : ℤ)))]
      _ ≤ unitRoundoff p * ((K : ℝ) * (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcHat_abs (by positivity))
            (unitRoundoff_pos p).le
      _ = (K : ℝ) * (2 : ℝ) ^ (e + f) * unitRoundoff p := by
          have hpow : (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (e + f - 2 * (t : ℤ)) = (2 : ℝ) ^ (e + f) := by
            rw [← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; push_cast; ring
          rw [mul_assoc (K : ℝ), hpow]; ring
  calc |rnBinade p (cHat * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) - ∑ k : Fin K, a k * b k|
      ≤ binadeUlp p (cHat * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) / 2 +
          (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) :=
        abs_rnBinade_intQuantize_dot_sub_le_half_ulp p ha hb
    _ ≤ (K : ℝ) * (2 : ℝ) ^ (e + f) * unitRoundoff p +
          (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) :=
        add_le_add_left hulp _
    _ = (K : ℝ) * (2 : ℝ) ^ (e + f) *
          (unitRoundoff p + (2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by ring

/-- Exact IEEE-754 inner-product evaluation on shared-exponent integerized vectors when
`K * 2 ^ (2 * t) ≤ 2 ^ p`. -/
theorem rnDot_intQuantize_eq {p : ℕ} (hp : 1 ≤ p) {K t : ℕ} {e f : ℤ} {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f)
    (hK : K * 2 ^ (2 * t) ≤ 2 ^ p) :
    rnDot p (fun k ↦ (intQuantize t e (a k) : ℝ)) (fun k ↦ (intQuantize t f (b k) : ℝ)) =
      ∑ k : Fin K, (intQuantize t e (a k) : ℝ) * (intQuantize t f (b k) : ℝ) := by
  have heq := rnDot_intCast_eq_of_uniform_bound hp (B := 2 ^ t)
    (fun k ↦ intQuantize t e (a k)) (fun k ↦ intQuantize t f (b k))
    (fun k ↦ natAbs_intQuantize_le (ha k)) (fun k ↦ natAbs_intQuantize_le (hb k))
    (by simpa [← pow_mul, mul_comm 2 t] using hK)
  push_cast at heq
  exact heq

/-- In the exact accumulation regime `K * 2 ^ (2 * t) ≤ 2 ^ p`, rescaling the IEEE-754 inner
product `rnDot p` of `intQuantize` vectors incurs zero accumulation or rescaling rounding error
and satisfies the pure quantization bound. -/
theorem abs_rnBinade_rnDot_intQuantize_sub_le {p : ℕ} (hp : 1 ≤ p) {K t : ℕ} {e f : ℤ}
    {a b : Fin K → ℝ} (ha : ∀ k : Fin K, |a k| ≤ (2 : ℝ) ^ e)
    (hb : ∀ k : Fin K, |b k| ≤ (2 : ℝ) ^ f) (hK : K * 2 ^ (2 * t) ≤ 2 ^ p) :
    |rnBinade p (rnDot p (fun k ↦ (intQuantize t e (a k) : ℝ))
            (fun k ↦ (intQuantize t f (b k) : ℝ)) * (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) -
        ∑ k : Fin K, a k * b k| ≤
      (K : ℝ) * (2 : ℝ) ^ (e + f) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  have hsum_eq : rnDot p (fun k ↦ (intQuantize t e (a k) : ℝ))
      (fun k ↦ (intQuantize t f (b k) : ℝ)) =
      ((∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k) : ℤ) : ℝ) := by
    rw [rnDot_intQuantize_eq hp ha hb hK]; push_cast; rfl
  have hnat : (∑ k : Fin K, intQuantize t e (a k) * intQuantize t f (b k)).natAbs ≤ 2 ^ p :=
    le_trans (natAbs_sum_mul_intQuantize_le ha hb) hK
  rw [hsum_eq, rnBinade_mul_zpow_two, rnBinade_intCast_of_natAbs_le_two_pow hp hnat]
  push_cast
  exact abs_intQuantize_dot_sub_le ha hb

/-- Sharpness witness for `natAbs_intQuantize_le`: at `x = 2 ^ e`, `intQuantize t e x = 2 ^ t`. -/
theorem intQuantize_zpow_two_eq (t : ℕ) (e : ℤ) :
    intQuantize t e ((2 : ℝ) ^ e) = 2 ^ t := by
  rw [intQuantize_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show e + ((t : ℤ) - e) = (t : ℤ) by ring, zpow_natCast]
  simpa using roundEven_natCast (2 ^ t)

end Quantization

end FloatingPoint
