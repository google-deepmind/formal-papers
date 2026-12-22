module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.ExactSub
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Free Transformations, Fused Multiply-Add, and Exact FMA Residuals

This module is the canonical `PaperLib` home for radix-2 precision-$p$ IEEE-754
round-to-nearest ties-to-even ($\mathrm{RN}$) fused multiply-add, Sterbenz subtraction bridges,
error-free transformations (`fastTwoSumErr`, `twoProd`), and Markstein FMA residual theorems on
`FloatingPoint.rnBinade` and `FloatingPoint.IsBinaryFloat`:

1. **Fused multiply-add rounding (`flFma`, `rnFma`)**: both the relative-error perturbation model
   `flFma a b c δ = (a * b + c) * (1 + δ)` and the exact-rounded IEEE-754 operator
   `rnFma p a b c = rnBinade p (a * b + c)` with symmetry, zero-operand, grid-membership,
   half-ULP, `IsFloatRound`, and fixed-point APIs.
2. **Dyadic significand representations and shared grid helpers** (`isBinaryFloat_int_mul_zpow_two`,
   `IsBinaryFloat.mul_zpow_two`, `IsBinaryFloat.div_two`,
   `isBinaryFloat_int_mul_zpow_of_natAbs_le`, `exists_int_mul_zpow_of_isBinaryFloat`,
   `isBinaryFloat_exists_int_mul_zpow_le`, `isBinaryFloat_of_int_mul_zpow_of_abs_le`,
   `zpow_binadeExponent_le_abs_rnBinade`, `binadeExponent_le_binadeExponent_rnBinade`,
   `rnBinade_add_eq_self_of_exp_le`).
3. **Sterbenz's exact subtraction lemma** (`sterbenz_sub_isBinaryFloat`,
   `sterbenz_sub_isBinaryFloat_of_bounds`): forwarded to `ExactSub.isBinaryFloat_sub_of_sterbenz`.
4. **Dekker's Fast2Sum error-free transformation** (`fastTwoSumErr`,
   `isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le`,
   `isBinaryFloat_fastTwoSumErr_of_binadeExponent_le`,
   `rnBinade_fastTwoSum_eval_of_binadeExponent_le`, `isBinaryFloat_rnBinade_add_sub`,
   `isBinaryFloat_fastTwoSumErr`, `rnBinade_fastTwoSumErr`, `rnBinade_fastTwoSum_eval`,
   `isBinaryFloat_add_sub_rnBinade_add`): sharp `1 ≤ p` exactness under
   `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`, plus `|b| ≤ |a|` corollaries.
5. **FMA TwoProd error-free transformation** (`twoProdErr`, `twoProd`,
   `isBinaryFloat_twoProdErr_of_one_le`, `rnFma_twoProdErr`, `twoProd_fst_add_snd`,
   `abs_twoProd_snd_le_half_ulp`, `abs_twoProd_snd_le`, `isBinaryFloat_twoProdErr`,
   `rnBinade_fma_twoProdErr`): sharp `1 ≤ p` exactness of `a * b - rnBinade p (a * b)` and its
   exact FMA recovery `rnFma p a b (-rnBinade p (a * b))`.
6. **Markstein's exact FMA division and square-root residual lemmas**
   (`isBinaryFloat_one_sub_mul_rnBinade_inv`, `rnBinade_fma_neg_mul_inv_one`,
   `isBinaryFloat_half_sub_half_mul_rnBinade_inv`, `rnBinade_fma_neg_half_mul_inv_half`,
   `isBinaryFloat_rnBinade_sqrt_sq_sub`, `rnBinade_fma_sqrt_sq_sub`).

## Main declarations

- `FloatingPoint.flFma`, `FloatingPoint.flFma_def`, `FloatingPoint.flFma_zero_pert`,
  `FloatingPoint.isFloatRound_flFma`, `FloatingPoint.isFloatRound_rnBinade_fma`.
- `FloatingPoint.rnFma`, `FloatingPoint.rnFma_def`, `FloatingPoint.rnFma_comm`,
  `FloatingPoint.rnFma_neg`, `FloatingPoint.rnFma_neg_right`, `FloatingPoint.rnFma_zero_left`,
  `FloatingPoint.rnFma_zero_right`, `FloatingPoint.rnFma_add_zero`,
  `FloatingPoint.isBinaryFloat_rnFma`, `FloatingPoint.abs_rnFma_sub_le_half_ulp`,
  `FloatingPoint.isFloatRound_rnFma`, `FloatingPoint.rnFma_eq_self_of_isBinaryFloat`,
  `FloatingPoint.rnFma_eq_self_iff`.
- `FloatingPoint.isBinaryFloat_int_mul_zpow_two`, `FloatingPoint.IsBinaryFloat.mul_zpow_two`,
  `FloatingPoint.IsBinaryFloat.div_two`.
- `FloatingPoint.sterbenz_sub_isBinaryFloat`, `FloatingPoint.sterbenz_sub_isBinaryFloat_of_bounds`.
- `FloatingPoint.fastTwoSumErr`, `FloatingPoint.fastTwoSumErr_def`,
  `FloatingPoint.rnBinade_add_add_fastTwoSumErr`,
  `FloatingPoint.isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le`,
  `FloatingPoint.isBinaryFloat_fastTwoSumErr_of_binadeExponent_le`,
  `FloatingPoint.rnBinade_fastTwoSumErr_of_binadeExponent_le`,
  `FloatingPoint.rnBinade_fastTwoSum_eval_of_binadeExponent_le`,
  `FloatingPoint.isBinaryFloat_rnBinade_add_sub`,
  `FloatingPoint.rnBinade_rnBinade_add_sub`, `FloatingPoint.isBinaryFloat_fastTwoSumErr`,
  `FloatingPoint.rnBinade_fastTwoSumErr`, `FloatingPoint.rnBinade_fastTwoSum_eval`,
  `FloatingPoint.isBinaryFloat_add_sub_rnBinade_add`.
- `FloatingPoint.twoProdErr`, `FloatingPoint.twoProdErr_def`,
  `FloatingPoint.rnBinade_mul_add_twoProdErr`, `FloatingPoint.isBinaryFloat_twoProdErr_of_one_le`,
  `FloatingPoint.rnFma_twoProdErr`, `FloatingPoint.twoProd`, `FloatingPoint.twoProd_def`,
  `FloatingPoint.twoProd_fst`, `FloatingPoint.twoProd_snd`,
  `FloatingPoint.twoProd_snd_eq_twoProdErr`, `FloatingPoint.twoProd_fst_add_snd`,
  `FloatingPoint.abs_twoProd_snd_le_half_ulp`, `FloatingPoint.abs_twoProd_snd_le`,
  `FloatingPoint.isBinaryFloat_twoProdErr`, `FloatingPoint.rnBinade_fma_twoProdErr`.
- `FloatingPoint.isBinaryFloat_one_sub_mul_rnBinade_inv`,
  `FloatingPoint.rnBinade_fma_neg_mul_inv_one`,
  `FloatingPoint.isBinaryFloat_half_sub_half_mul_rnBinade_inv`,
  `FloatingPoint.rnBinade_fma_neg_half_mul_inv_half`,
  `FloatingPoint.isBinaryFloat_rnBinade_sqrt_sq_sub`,
  `FloatingPoint.rnBinade_fma_sqrt_sq_sub`.

## References

- P. H. Sterbenz, *Floating-Point Computation*, Prentice-Hall, 1974 (Sterbenz's subtraction lemma).
- T. J. Dekker, "A floating-point technique for extending the available precision",
  *Numerische Mathematik* 18 (1971), 224–242 (Fast2Sum and TwoProd).
- P. W. Markstein, "Computation of elementary functions on the IBM RISC System/6000 processor",
  *IBM Journal of Research and Development* 34 (1990), 111–119; and *IA-64 and Elementary
  Functions*, Prentice-Hall, 2000.
- S. Boldo and J.-M. Muller, "Exact and approximated error of the FMA",
  *IEEE Transactions on Computers* 60(2) (2011), 157–164.
- J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Chapter 4, Theorems 4.9–4.10 and Corollaries 4.11–4.12.
* Carlos F. Borges, *Fast Compensated Algorithms for the Reciprocal Square Root, the Reciprocal
  Hypotenuse, and Givens Rotations*, arXiv:2103.08694 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Fused multiply-add rounding (`flFma` and `rnFma`) -/

section FusedMultiplyAdd

/-- Floating-point fused multiply-add `fl(a * b + c) = (a * b + c) * (1 + δ)`. -/
@[expose] def flFma (a b c δ : ℝ) : ℝ := (a * b + c) * (1 + δ)

/-- Definitional expansion of `FloatingPoint.flFma`. -/
theorem flFma_def (a b c δ : ℝ) : flFma a b c δ = (a * b + c) * (1 + δ) := by rfl

/-- With zero rounding error, `flFma a b c 0` equals the exact expression `a * b + c`. -/
@[simp, grind =] theorem flFma_zero_pert (a b c : ℝ) : flFma a b c 0 = a * b + c := by
  simp [flFma_def]

/-- `flFma a b c δ` satisfies `IsFloatRound u (a * b + c)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flFma {u a b c δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (a * b + c) (flFma a b c δ) :=
  (isFloatRound_iff _ _ _).mpr ⟨δ, hδ, by rfl⟩

/-- IEEE-754 round-to-nearest-even FMA `rnBinade p (a * b + c)` rounds `a * b + c` with
unit roundoff `unitRoundoff p = 2 ^ (-p)`. -/
theorem isFloatRound_rnBinade_fma (p : ℕ) (a b c : ℝ) :
    IsFloatRound (unitRoundoff p) (a * b + c) (rnBinade p (a * b + c)) :=
  isFloatRound_rnBinade p (a * b + c)

/-- IEEE-754 round-to-nearest-even fused multiply-add `rn_p(a * b + c)` in radix-2
precision `p`, computing `a * b + c` with a single rounding. -/
@[expose] noncomputable def rnFma (p : ℕ) (a b c : ℝ) : ℝ :=
  rnBinade p (a * b + c)

/-- Definitional expansion of `FloatingPoint.rnFma`. -/
theorem rnFma_def (p : ℕ) (a b c : ℝ) :
    rnFma p a b c = rnBinade p (a * b + c) := by rfl

/-- Commutativity of the multiplied operands in `rnFma`. -/
theorem rnFma_comm (p : ℕ) (a b c : ℝ) :
    rnFma p a b c = rnFma p b a c := by
  rw [rnFma_def, rnFma_def, mul_comm]

@[simp, grind =] theorem rnFma_neg (p : ℕ) (a b c : ℝ) :
    rnFma p (-a) b (-c) = -rnFma p a b c := by
  rw [rnFma_def, rnFma_def, show -a * b + -c = -(a * b + c) by ring, rnBinade_neg]

@[simp, grind =] theorem rnFma_neg_right (p : ℕ) (a b c : ℝ) :
    rnFma p a (-b) (-c) = -rnFma p a b c := by
  rw [rnFma_def, rnFma_def, show a * -b + -c = -(a * b + c) by ring, rnBinade_neg]

@[simp, grind =] theorem rnFma_zero_left (p : ℕ) (b c : ℝ) :
    rnFma p 0 b c = rnBinade p c := by
  rw [rnFma_def, zero_mul, zero_add]

@[simp, grind =] theorem rnFma_zero_right (p : ℕ) (a c : ℝ) :
    rnFma p a 0 c = rnBinade p c := by
  rw [rnFma_def, mul_zero, zero_add]

@[simp, grind =] theorem rnFma_add_zero (p : ℕ) (a b : ℝ) :
    rnFma p a b 0 = rnBinade p (a * b) := by
  rw [rnFma_def, add_zero]

/-- `rnFma p a b c` always belongs to `IsBinaryFloat p` when `1 ≤ p`. -/
theorem isBinaryFloat_rnFma {p : ℕ} (hp : 1 ≤ p) (a b c : ℝ) :
    IsBinaryFloat p (rnFma p a b c) :=
  isBinaryFloat_rnBinade hp (a * b + c)

/-- Half-ULP rounding error bound for `rnFma`:
`|rnFma p a b c - (a * b + c)| ≤ binadeUlp p (a * b + c) / 2`. -/
theorem abs_rnFma_sub_le_half_ulp (p : ℕ) (a b c : ℝ) :
    |rnFma p a b c - (a * b + c)| ≤ binadeUlp p (a * b + c) / 2 :=
  abs_rnBinade_sub_le_half_ulp p (a * b + c)

/-- Bridge to `FloatingPoint.IsFloatRound`: `rnFma p a b c` rounds `a * b + c` with relative
error at most `unitRoundoff p = 2 ^ (-p)`. -/
theorem isFloatRound_rnFma (p : ℕ) (a b c : ℝ) :
    IsFloatRound (unitRoundoff p) (a * b + c) (rnFma p a b c) :=
  isFloatRound_rnBinade p (a * b + c)

/-- When `1 ≤ p` and `a * b + c` already lies in `IsBinaryFloat p`, `rnFma p a b c` evaluates
`a * b + c` with zero rounding error. -/
theorem rnFma_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {a b c : ℝ}
    (h : IsBinaryFloat p (a * b + c)) : rnFma p a b c = a * b + c :=
  rnBinade_eq_self_of_isBinaryFloat hp h

/-- Fixed-point characterization for `rnFma` when `1 ≤ p`. -/
theorem rnFma_eq_self_iff {p : ℕ} (hp : 1 ≤ p) {a b c : ℝ} :
    rnFma p a b c = a * b + c ↔ IsBinaryFloat p (a * b + c) :=
  rnBinade_eq_self_iff hp

end FusedMultiplyAdd

/-! ### Bounded-significand dyadic representations and shared grid helpers -/

section DyadicRepresentation

/-- Any dyadic rational `M * 2 ^ k` with `|M| < 2 ^ p` lies in the radix-2 precision-`p`
floating-point grid (`1 ≤ p`). -/
theorem isBinaryFloat_int_mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {M : ℤ} (hM : M.natAbs < 2 ^ p)
    (k : ℤ) : IsBinaryFloat p ((M : ℝ) * (2 : ℝ) ^ k) :=
  isBinaryFloat_int_mul_zpow hp k hM

/-- Boundary-inclusive dyadic grid membership: `k * 2 ^ r` belongs to `IsBinaryFloat p`
whenever `1 ≤ p` and `k.natAbs ≤ 2 ^ p`. -/
theorem isBinaryFloat_int_mul_zpow_of_natAbs_le {p : ℕ} (hp : 1 ≤ p) {k r : ℤ}
    (hk : k.natAbs ≤ 2 ^ p) : IsBinaryFloat p ((k : ℝ) * (2 : ℝ) ^ r) := by
  rcases hk.eq_or_lt with hEq | hLt
  · have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hk_eq : k = (2 ^ p : ℤ) ∨ k = -(2 ^ p : ℤ) := by
      rcases Int.natAbs_eq k with h1 | h1
      · left; rw [h1, hEq]; rfl
      · right; rw [h1, hEq]; rfl
    rcases hk_eq with rfl | rfl
    · have hval : ((2 ^ p : ℤ) : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + (p : ℤ)) := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ h2ne, add_comm]
      rw [hval]
      exact isBinaryFloat_zpow_two hp (r + (p : ℤ))
    · have hval : ((-(2 ^ p : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ r = -((2 : ℝ) ^ (r + (p : ℤ))) := by
        rw [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, neg_mul, ← zpow_natCast,
          ← zpow_add₀ h2ne, add_comm]
      rw [hval]
      exact (isBinaryFloat_zpow_two hp (r + (p : ℤ))).neg
  · exact isBinaryFloat_int_mul_zpow hp r hLt

/-- Scaling a radix-2 precision-`p` binary float by `2 ^ k` yields a precision-`p` binary float
(`1 ≤ p`). -/
theorem IsBinaryFloat.mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (k : ℤ) : IsBinaryFloat p (x * (2 : ℝ) ^ k) := by
  rcases (isBinaryFloat_iff p x).mp hx with rfl | ⟨e, m, _, hhi, rfl⟩
  · simp
  · rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact isBinaryFloat_int_mul_zpow_two hp hhi (e + 1 - (p : ℤ) + k)

/-- Halving a radix-2 precision-`p` binary float yields a precision-`p` binary float (`1 ≤ p`). -/
theorem IsBinaryFloat.div_two {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat p (x / 2) := by
  rw [div_eq_mul_inv, ← zpow_neg_one]
  exact hx.mul_zpow_two hp (-1)

/-- Canonical binade significand representation of a nonzero precision-`p` binary float (`1 ≤ p`):
`x = m * 2 ^ (binadeExponent x + 1 - p)` with `2 ^ (p - 1) ≤ m.natAbs < 2 ^ p`. -/
theorem exists_int_mul_zpow_of_isBinaryFloat {p : ℕ} {x : ℝ} (hp : 1 ≤ p)
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    ∃ m : ℤ, 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
      x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact False.elim (hne rfl)
  · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hne, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · have h1 : (2 : ℝ) ^ (p - 1) ≤ (m.natAbs : ℝ) := by exact_mod_cast hlo
        calc (2 : ℝ) ^ e
            = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
              rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
          _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right h1 hu_pos.le
      · have h2 : (m.natAbs : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hhi
        calc (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
            < (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right h2 hu_pos
          _ = (2 : ℝ) ^ (e + 1) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
    exact ⟨m, hlo, hhi, by rw [hexp]⟩

/-- Expressing a precision-`p` binary float `x` as an integer multiple of
`2 ^ (k + 1 - p)` whenever `x = 0` or `k ≤ binadeExponent x`. -/
theorem isBinaryFloat_exists_int_mul_zpow_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) {k : ℤ} (hk : x ≠ 0 → k ≤ binadeExponent x) :
    ∃ M : ℤ, x = (M : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  · have hke : k ≤ binadeExponent x := hk hx0
    obtain ⟨m, _, _, hm_eq⟩ := exists_int_mul_zpow_of_isBinaryFloat hp hx hx0
    set s : ℕ := (binadeExponent x - k).toNat
    have hs : (s : ℤ) = binadeExponent x - k := Int.toNat_of_nonneg (sub_nonneg.mpr hke)
    refine ⟨m * (2 : ℤ) ^ s, ?_⟩
    conv_lhs => rw [hm_eq]
    push_cast
    rw [mul_assoc, ← zpow_natCast, hs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring

/-- Upper magnitude bound `|x| ≤ 2 ^ (e + 1) - 2 ^ (e + 1 - p)` for a nonzero precision-`p`
binary float in binade `e = binadeExponent x`. -/
theorem abs_le_sub_ulp_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    |x| ≤ (2 : ℝ) ^ (binadeExponent x + 1) -
      (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  obtain ⟨m, _, hm_hi, hm_eq⟩ := exists_int_mul_zpow_of_isBinaryFloat hp hx hne
  have hm_le : |(m : ℝ)| ≤ (2 : ℝ) ^ p - 1 := by
    have hm_nat : m.natAbs ≤ 2 ^ p - 1 := Nat.le_pred_of_lt hm_hi
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow _ 2 (by norm_num)
    have hcast : (m.natAbs : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast hm_nat
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact hcast
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by positivity
  conv_lhs => rw [hm_eq, abs_mul, abs_of_pos hu_pos]
  calc |(m : ℝ)| * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ))
      ≤ ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) :=
        mul_le_mul_of_nonneg_right hm_le hu_pos.le
    _ = (2 : ℝ) ^ (binadeExponent x + 1) -
          (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
        rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring

/-- Any dyadic integer multiple `y = k * 2 ^ (e + 1 - p)` with `|y| ≤ 2 ^ (e + 1)` belongs to
`IsBinaryFloat p` (`1 ≤ p`). -/
theorem isBinaryFloat_of_int_mul_zpow_of_abs_le {p : ℕ} (hp : 1 ≤ p) {y : ℝ} {e k : ℤ}
    (hy : y = (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)))
    (habs : |y| ≤ (2 : ℝ) ^ (e + 1)) : IsBinaryFloat p y := by
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
  have hle_real : (k.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≤
      (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
    have h1 : |y| = (k.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
      rw [hy, abs_mul, abs_of_pos hu_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h2 : (2 : ℝ) ^ (e + 1) = (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    linarith
  have hk_real : (k.natAbs : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
    simpa [Nat.cast_pow] using le_of_mul_le_mul_right hle_real hu_pos
  have hk_nat : k.natAbs ≤ 2 ^ p := by exact_mod_cast hk_real
  rw [hy]
  exact isBinaryFloat_int_mul_zpow_of_natAbs_le hp hk_nat

/-- Strict-bound variant: `y = M * 2 ^ (k + 1 - p)` with `|y| < 2 ^ (k + 1)` belongs to
`IsBinaryFloat p` (`1 ≤ p`). -/
theorem isBinaryFloat_of_int_mul_zpow_of_abs_lt {p : ℕ} (hp : 1 ≤ p) {x : ℝ} {k : ℤ}
    {M : ℤ} (hM : x = (M : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ))) (habs : |x| < (2 : ℝ) ^ (k + 1)) :
    IsBinaryFloat p x :=
  isBinaryFloat_of_int_mul_zpow_of_abs_le hp hM habs.le

/-- Doubling identity `2 ^ e + 2 ^ e = 2 ^ (e + 1)` in `ℝ`. -/
theorem two_mul_zpow_two (e : ℤ) : (2 : ℝ) ^ e + (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 1) := by
  rw [← two_mul, mul_comm]
  conv_lhs => arg 2; rw [← zpow_one (2 : ℝ)]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Exactness of `rnBinade p x` when `x` is already an integer multiple of `binadeUlp p x`. -/
theorem rnBinade_eq_self_of_eq_int_mul_ulp {p : ℕ} {x : ℝ} (hne : x ≠ 0) (k : ℤ)
    (hk : x = (k : ℝ) * binadeUlp p x) : rnBinade p x = x := by
  have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hne
  have hdiv : x / binadeUlp p x = (k : ℝ) := by
    conv_lhs => arg 1; rw [hk]
    exact mul_div_cancel_right₀ _ hu_pos.ne'
  rw [rnBinade_of_ne_zero p hne, hdiv, roundEven_intCast, ← hk]

/-- Significand representation of `rnBinade p x` on the grid `2 ^ (binadeExponent x + 1 - p)`. -/
theorem exists_int_mul_ulp_rnBinade (p : ℕ) {x : ℝ} (hne : x ≠ 0) :
    ∃ k : ℤ, rnBinade p x = (k : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  refine ⟨roundEven (x / binadeUlp p x), ?_⟩
  rw [rnBinade_of_ne_zero p hne, binadeUlp_of_ne_zero p hne]

/-- Coarse-grid representation of `rnBinade p x` on `2 ^ (e + 1 - p)` for `e ≤ binadeExponent x`. -/
theorem exists_int_mul_ulp_rnBinade_of_le (p : ℕ) {x : ℝ} (hne : x ≠ 0) {e : ℤ}
    (he : e ≤ binadeExponent x) :
    ∃ k : ℤ, rnBinade p x = (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  obtain ⟨m, hm_eq⟩ := exists_int_mul_ulp_rnBinade p hne
  set d : ℕ := (binadeExponent x - e).toNat
  have hd : (d : ℤ) = binadeExponent x - e := Int.toNat_of_nonneg (by omega)
  refine ⟨m * (2 ^ d : ℤ), ?_⟩
  rw [hm_eq]
  push_cast
  rw [mul_assoc, ← zpow_natCast, hd, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; ring

/-- `2 ^ binadeExponent x ≤ |rnBinade p x|` for `1 ≤ p` and `x ≠ 0`. -/
theorem zpow_binadeExponent_le_abs_rnBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ≠ 0) : (2 : ℝ) ^ binadeExponent x ≤ |rnBinade p x| := by
  have h2pow : IsBinaryFloat p ((2 : ℝ) ^ binadeExponent x) :=
    isBinaryFloat_zpow_two hp (binadeExponent x)
  have hfix : rnBinade p ((2 : ℝ) ^ binadeExponent x) = (2 : ℝ) ^ binadeExponent x :=
    rnBinade_eq_self_of_isBinaryFloat hp h2pow
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hle : (2 : ℝ) ^ binadeExponent x ≤ -x := by
      simpa [abs_of_neg hneg] using zpow_binadeExponent_le_abs hx
    have hm := rnBinade_mono hp hle
    rw [rnBinade_neg, hfix] at hm
    have hnn : 0 ≤ -rnBinade p x := le_trans (by positivity) hm
    rwa [← abs_neg, abs_of_nonneg hnn]
  · exact False.elim (hx rfl)
  · have hle : (2 : ℝ) ^ binadeExponent x ≤ x := by
      simpa [abs_of_pos hpos] using zpow_binadeExponent_le_abs hx
    have hm := rnBinade_mono hp hle
    rw [hfix] at hm
    have hnn : 0 ≤ rnBinade p x := le_trans (by positivity) hm
    rwa [abs_of_nonneg hnn]

/-- Rounding does not decrease the binade exponent:
`binadeExponent x ≤ binadeExponent (rnBinade p x)` for `1 ≤ p` and `x ≠ 0`. -/
theorem binadeExponent_le_binadeExponent_rnBinade {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ≠ 0) : binadeExponent x ≤ binadeExponent (rnBinade p x) := by
  have hle_abs := zpow_binadeExponent_le_abs_rnBinade hp hx
  have hrn_ne : rnBinade p x ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hle_abs
    linarith [show (0 : ℝ) < (2 : ℝ) ^ binadeExponent x by positivity]
  have hlt_pow : (2 : ℝ) ^ binadeExponent x < (2 : ℝ) ^ (binadeExponent (rnBinade p x) + 1) :=
    lt_of_le_of_lt hle_abs (abs_lt_zpow_binadeExponent_add_one hrn_ne)
  have hexp_lt : binadeExponent x < binadeExponent (rnBinade p x) + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
  omega

/-- Binade exponent of a sum with `binadeExponent b ≤ binadeExponent a` is at most
`binadeExponent a + 1`. -/
theorem binadeExponent_add_le_add_one {a b : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab0 : a + b ≠ 0) (hba : binadeExponent b ≤ binadeExponent a) :
    binadeExponent (a + b) ≤ binadeExponent a + 1 := by
  set ea := binadeExponent a
  have hpow_le : (2 : ℝ) ^ (binadeExponent b + 1) ≤ (2 : ℝ) ^ (ea + 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hab_lt : |a + b| < (2 : ℝ) ^ (ea + 2) := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ < (2 : ℝ) ^ (ea + 1) + (2 : ℝ) ^ (binadeExponent b + 1) :=
          add_lt_add (abs_lt_zpow_binadeExponent_add_one ha0)
            (abs_lt_zpow_binadeExponent_add_one hb0)
      _ ≤ (2 : ℝ) ^ (ea + 1) + (2 : ℝ) ^ (ea + 1) := by linarith
      _ = (2 : ℝ) ^ (ea + 2) := by rw [two_mul_zpow_two, add_assoc]; norm_num
  have hpow_lt : (2 : ℝ) ^ binadeExponent (a + b) < (2 : ℝ) ^ (ea + 2) :=
    lt_of_le_of_lt (zpow_binadeExponent_le_abs hab0) hab_lt
  have : binadeExponent (a + b) < ea + 2 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
  omega

/-- Half-ULP error bound written as an explicit power of two `2 ^ (binadeExponent x - p)`. -/
theorem abs_rnBinade_sub_le_two_pow (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |rnBinade p x - x| ≤ (2 : ℝ) ^ (binadeExponent x - (p : ℤ)) := by
  have hhalf := abs_rnBinade_sub_le_half_ulp p x
  rw [binadeUlp_of_ne_zero p hx] at hhalf
  have heq : (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) / 2 =
      (2 : ℝ) ^ (binadeExponent x - (p : ℤ)) := by
    rw [show binadeExponent x + 1 - (p : ℤ) = (binadeExponent x - (p : ℤ)) + 1 by ring,
      ← two_mul_zpow_two]; ring
  rwa [heq] at hhalf

/-- Exactness of `rnBinade p (a + b)` when cancellation drops `binadeExponent (a + b)` to at most
`binadeExponent b ≤ binadeExponent a` (`1 ≤ p`). -/
theorem rnBinade_add_eq_self_of_exp_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hba : binadeExponent b ≤ binadeExponent a) (hab0 : a + b ≠ 0)
    (hsb : binadeExponent (a + b) ≤ binadeExponent b) :
    rnBinade p (a + b) = a + b := by
  obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ le_trans hsb hba)
  obtain ⟨kb, hkb⟩ := isBinaryFloat_exists_int_mul_zpow_le hp hb (fun _ ↦ hsb)
  refine rnBinade_eq_self_of_eq_int_mul_ulp hab0 (ka + kb) ?_
  rw [binadeUlp_of_ne_zero p hab0, Int.cast_add, add_mul, ← hka, ← hkb]

end DyadicRepresentation

/-! ### Sterbenz's exact subtraction lemma -/

section Sterbenz

/-- **Sterbenz's lemma**: if `a` and `b` are radix-2 precision-`p` binary floats (`1 ≤ p`) with
`0 ≤ b` and `b / 2 ≤ a ≤ 2 * b`, then `a - b` is an exact precision-`p` binary float. -/
theorem sterbenz_sub_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hb0 : 0 ≤ b)
    (hlo : b / 2 ≤ a) (hhi : a ≤ 2 * b) : IsBinaryFloat p (a - b) :=
  isBinaryFloat_sub_of_sterbenz hp ha hb hb0 hlo hhi

/-- **Sterbenz's lemma** without the redundant `0 ≤ b` hypothesis (which follows from
`b / 2 ≤ a ≤ 2 * b`): if `a` and `b` are radix-2 precision-`p` binary floats (`1 ≤ p`) with
`b / 2 ≤ a ≤ 2 * b`, then `a - b` is an exact precision-`p` binary float. -/
theorem sterbenz_sub_isBinaryFloat_of_bounds {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hlo : b / 2 ≤ a) (hhi : a ≤ 2 * b) : IsBinaryFloat p (a - b) :=
  isBinaryFloat_sub_of_sterbenz hp ha hb (by linarith) hlo hhi

end Sterbenz

/-! ### Dekker's Fast2Sum error-free transformation -/

section Fast2Sum

/-- Dekker's Fast2Sum rounding-error term `b - (rnBinade p (a + b) - a)`. -/
@[expose] noncomputable def fastTwoSumErr (p : ℕ) (a b : ℝ) : ℝ :=
  b - (rnBinade p (a + b) - a)

/-- Definitional expansion of `FloatingPoint.fastTwoSumErr`. -/
theorem fastTwoSumErr_def (p : ℕ) (a b : ℝ) :
    fastTwoSumErr p a b = b - (rnBinade p (a + b) - a) := by rfl

/-- Error-free recovery identity for Fast2Sum:
`rnBinade p (a + b) + fastTwoSumErr p a b = a + b`. -/
theorem rnBinade_add_add_fastTwoSumErr (p : ℕ) (a b : ℝ) :
    rnBinade p (a + b) + fastTwoSumErr p a b = a + b := by
  rw [fastTwoSumErr_def]; ring

private lemma binadeExponent_ord_of_abs_le {a b : ℝ} (hba : |b| ≤ |a|) :
    a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a := by
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · by_cases hb0 : b = 0
    · exact Or.inr (Or.inl hb0)
    · refine Or.inr (Or.inr ?_)
      rw [binadeExponent_def, binadeExponent_def]
      exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) (abs_pos.mpr hb0) hba)

private lemma isBinaryFloat_rnBinade_add_sub_left_core {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hba : binadeExponent b ≤ binadeExponent a) (hab0 : a + b ≠ 0)
    (hbs : binadeExponent b < binadeExponent (a + b)) :
    IsBinaryFloat p (rnBinade p (a + b) - a) := by
  set s := rnBinade p (a + b)
  set ea := binadeExponent a
  set eb := binadeExponent b
  set es := binadeExponent (a + b)
  have hes_le : es ≤ ea + 1 := binadeExponent_add_le_add_one ha0 hb0 hab0 hba
  have herr : |s - (a + b)| ≤ (2 : ℝ) ^ (es - (p : ℤ)) :=
    abs_rnBinade_sub_le_two_pow p hab0
  rcases lt_or_ge es ea with hlt | hge
  · obtain ⟨ks, hks⟩ := exists_int_mul_ulp_rnBinade p hab0
    obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ hlt.le)
    have hdiff_eq : s - a = ((ks - ka : ℤ) : ℝ) * (2 : ℝ) ^ (es + 1 - (p : ℤ)) := by
      rw [Int.cast_sub, sub_mul, ← hks, ← hka]
    have habs : |s - a| ≤ (2 : ℝ) ^ (es + 1) := by
      have hb_lt : |b| < (2 : ℝ) ^ (eb + 1) := abs_lt_zpow_binadeExponent_add_one hb0
      have heb_le : (2 : ℝ) ^ (eb + 1) ≤ (2 : ℝ) ^ es :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have herr_le : (2 : ℝ) ^ (es - (p : ℤ)) ≤ (2 : ℝ) ^ (es - 1) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have htri : |s - a| ≤ |s - (a + b)| + |b| := by
        rw [show s - a = (s - (a + b)) + b by ring]
        exact abs_add_le _ _
      have hhalf2 : (2 : ℝ) ^ (es - 1) + (2 : ℝ) ^ es ≤ (2 : ℝ) ^ (es + 1) := by
        have h1 : (2 : ℝ) ^ (es - 1) + (2 : ℝ) ^ (es - 1) = (2 : ℝ) ^ es := by
          rw [two_mul_zpow_two, sub_add_cancel]
        have h2 : (2 : ℝ) ^ es + (2 : ℝ) ^ es = (2 : ℝ) ^ (es + 1) := two_mul_zpow_two es
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (es - 1) := by positivity
        linarith
      linarith
    exact isBinaryFloat_of_int_mul_zpow_of_abs_le hp hdiff_eq habs
  · obtain ⟨ks, hks⟩ := exists_int_mul_ulp_rnBinade_of_le p hab0 hge
    obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ le_rfl)
    have hdiff_eq : s - a = ((ks - ka : ℤ) : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
      rw [Int.cast_sub, sub_mul, ← hks, ← hka]
    have habs : |s - a| ≤ (2 : ℝ) ^ (ea + 1) := by
      have hb_sub : |b| ≤ (2 : ℝ) ^ (eb + 1) - (2 : ℝ) ^ (eb + 1 - (p : ℤ)) :=
        abs_le_sub_ulp_of_isBinaryFloat hp hb hb0
      have hb_le : |b| ≤ (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
        have hfact : (2 : ℝ) ^ (eb + 1) - (2 : ℝ) ^ (eb + 1 - (p : ℤ)) =
            ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by
          rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2; ring
        have hfact_a : (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) =
            ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
          rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2; ring
        have hcoeff : 0 ≤ (2 : ℝ) ^ p - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
          linarith
        have hpow : (2 : ℝ) ^ (eb + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith [mul_le_mul_of_nonneg_left hpow hcoeff]
      have herr_a : |s - (a + b)| ≤ (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
        le_trans herr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      have htri : |s - a| ≤ |s - (a + b)| + |b| := by
        rw [show s - a = (s - (a + b)) + b by ring]
        exact abs_add_le _ _
      linarith
    exact isBinaryFloat_of_int_mul_zpow_of_abs_le hp hdiff_eq habs

private lemma abs_add_sub_rnBinade_le_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hba : binadeExponent b ≤ binadeExponent a) (hab0 : a + b ≠ 0) :
    |a + b - rnBinade p (a + b)| ≤ |b| := by
  set ea := binadeExponent a
  set es := binadeExponent (a + b)
  rcases le_or_gt es ea with hle | hgt
  · obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ hle)
    have hu_pos : 0 < binadeUlp p (a + b) := binadeUlp_pos p hab0
    have hnear := roundEven_nearest ((a + b) / binadeUlp p (a + b)) ka
    have hmul := mul_le_mul_of_nonneg_right hnear hu_pos.le
    have hlhs_eq : ((a + b) / binadeUlp p (a + b) -
        (roundEven ((a + b) / binadeUlp p (a + b)) : ℝ)) * binadeUlp p (a + b) =
        a + b - rnBinade p (a + b) := by
      rw [sub_mul, div_mul_cancel₀ _ hu_pos.ne', ← rnBinade_of_ne_zero p hab0]
    have hrhs_eq : ((a + b) / binadeUlp p (a + b) - (ka : ℝ)) * binadeUlp p (a + b) = b := by
      rw [sub_mul, div_mul_cancel₀ _ hu_pos.ne', binadeUlp_of_ne_zero p hab0, ← hka]; ring
    have hlhs : |(a + b) / binadeUlp p (a + b) -
        (roundEven ((a + b) / binadeUlp p (a + b)) : ℝ)| * binadeUlp p (a + b) =
        |a + b - rnBinade p (a + b)| := by
      calc |(a + b) / binadeUlp p (a + b) -
            (roundEven ((a + b) / binadeUlp p (a + b)) : ℝ)| * binadeUlp p (a + b)
          = |((a + b) / binadeUlp p (a + b) -
              (roundEven ((a + b) / binadeUlp p (a + b)) : ℝ)) * binadeUlp p (a + b)| := by
            rw [abs_mul, abs_of_pos hu_pos]
        _ = |a + b - rnBinade p (a + b)| := by rw [hlhs_eq]
    have hrhs : |(a + b) / binadeUlp p (a + b) - (ka : ℝ)| * binadeUlp p (a + b) = |b| := by
      calc |(a + b) / binadeUlp p (a + b) - (ka : ℝ)| * binadeUlp p (a + b)
          = |((a + b) / binadeUlp p (a + b) - (ka : ℝ)) * binadeUlp p (a + b)| := by
            rw [abs_mul, abs_of_pos hu_pos]
        _ = |b| := by rw [hrhs_eq]
    linarith
  · have hes_le : es ≤ ea + 1 := binadeExponent_add_le_add_one ha0 hb0 hab0 hba
    have hes_eq : es = ea + 1 := by omega
    have ha_le : |a| ≤ (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
      abs_le_sub_ulp_of_isBinaryFloat hp ha ha0
    have hab_ge : (2 : ℝ) ^ (ea + 1) ≤ |a + b| := by
      rw [← hes_eq]; exact zpow_binadeExponent_le_abs hab0
    have hb_ge : (2 : ℝ) ^ (ea + 1 - (p : ℤ)) ≤ |b| := by
      have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
      linarith
    have herr := abs_rnBinade_sub_le_two_pow p hab0
    change |rnBinade p (a + b) - (a + b)| ≤ (2 : ℝ) ^ (es - (p : ℤ)) at herr
    rw [hes_eq] at herr
    rw [abs_sub_comm]
    linarith

/-- Exactness of Dekker's Fast2Sum intermediate subtraction under binade-exponent ordering
(`1 ≤ p`): if `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`, then
`rnBinade p (a + b) - a` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    IsBinaryFloat p (rnBinade p (a + b) - a) := by
  rcases hord with rfl | rfl | hba
  · simpa [rnBinade_eq_self_of_isBinaryFloat hp hb] using hb
  · simp [rnBinade_eq_self_of_isBinaryFloat hp ha]
  · by_cases ha0 : a = 0
    · subst ha0; simpa [rnBinade_eq_self_of_isBinaryFloat hp hb] using hb
    · by_cases hb0 : b = 0
      · subst hb0; simp [rnBinade_eq_self_of_isBinaryFloat hp ha]
      · by_cases hab0 : a + b = 0
        · rw [hab0, rnBinade_zero, zero_sub]; exact ha.neg
        · rcases le_or_gt (binadeExponent (a + b)) (binadeExponent b) with hsb | hbs
          · rw [rnBinade_add_eq_self_of_exp_le hp ha hb hba hab0 hsb, add_sub_cancel_left]
            exact hb
          · exact isBinaryFloat_rnBinade_add_sub_left_core hp ha hb ha0 hb0 hba hab0 hbs

/-- **Dekker's Fast2Sum exactness theorem (binade-exponent ordering, `1 ≤ p`)**: for `1 ≤ p`,
`a, b ∈ IsBinaryFloat p`, and `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`, the residual
`fastTwoSumErr p a b = b - (rnBinade p (a + b) - a)` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_fastTwoSumErr_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    IsBinaryFloat p (fastTwoSumErr p a b) := by
  rw [fastTwoSumErr_def,
    show b - (rnBinade p (a + b) - a) = a + b - rnBinade p (a + b) by ring]
  rcases hord with rfl | rfl | hba
  · rw [zero_add, rnBinade_eq_self_of_isBinaryFloat hp hb, sub_self]
    exact isBinaryFloat_zero p
  · rw [add_zero, rnBinade_eq_self_of_isBinaryFloat hp ha, sub_self]
    exact isBinaryFloat_zero p
  · by_cases ha0 : a = 0
    · subst ha0; rw [zero_add, rnBinade_eq_self_of_isBinaryFloat hp hb, sub_self]
      exact isBinaryFloat_zero p
    · by_cases hb0 : b = 0
      · subst hb0; rw [add_zero, rnBinade_eq_self_of_isBinaryFloat hp ha, sub_self]
        exact isBinaryFloat_zero p
      · by_cases hab0 : a + b = 0
        · rw [hab0, rnBinade_zero, sub_zero]; exact isBinaryFloat_zero p
        · rcases le_or_gt (binadeExponent (a + b)) (binadeExponent b) with hsb | hbs
          · rw [rnBinade_add_eq_self_of_exp_le hp ha hb hba hab0 hsb, sub_self]
            exact isBinaryFloat_zero p
          · obtain ⟨ka, hka⟩ := isBinaryFloat_exists_int_mul_zpow_le hp ha (fun _ ↦ hba)
            obtain ⟨kb, hkb⟩ := isBinaryFloat_exists_int_mul_zpow_le hp hb (fun _ ↦ le_rfl)
            obtain ⟨ks, hks⟩ := exists_int_mul_ulp_rnBinade_of_le p hab0 hbs.le
            have hrem_eq : a + b - rnBinade p (a + b) =
                ((ka + kb - ks : ℤ) : ℝ) * (2 : ℝ) ^ (binadeExponent b + 1 - (p : ℤ)) := by
              rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← hka, ← hkb, ← hks]
            have habs : |a + b - rnBinade p (a + b)| ≤ (2 : ℝ) ^ (binadeExponent b + 1) :=
              le_trans (abs_add_sub_rnBinade_le_of_binadeExponent_le hp ha ha0 hb0 hba hab0)
                (abs_lt_zpow_binadeExponent_add_one hb0).le
            exact isBinaryFloat_of_int_mul_zpow_of_abs_le hp hrem_eq habs

/-- Under `1 ≤ p` and `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`, rounding
`b - (rnBinade p (a + b) - a)` returns `fastTwoSumErr p a b` without error. -/
theorem rnBinade_fastTwoSumErr_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    rnBinade p (b - (rnBinade p (a + b) - a)) = fastTwoSumErr p a b :=
  rnBinade_eq_self_of_isBinaryFloat hp
    (isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp ha hb hord)

/-- **Dekker's 3-FLOP Fast2Sum evaluation theorem (`1 ≤ p`, binade-exponent ordering)**: under
`1 ≤ p`, `a, b ∈ IsBinaryFloat p`, and `a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a`,
`rnBinade p (b - rnBinade p (rnBinade p (a + b) - a)) = fastTwoSumErr p a b`. -/
theorem rnBinade_fastTwoSum_eval_of_binadeExponent_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    rnBinade p (b - rnBinade p (rnBinade p (a + b) - a)) = fastTwoSumErr p a b := by
  rw [rnBinade_eq_self_of_isBinaryFloat hp
    (isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le hp ha hb hord)]
  exact rnBinade_fastTwoSumErr_of_binadeExponent_le hp ha hb hord

/-- Symmetric representability of the addition rounding error for `1 ≤ p`: for arbitrary
precision-`p` binary floats `a, b`, `(a + b) - rnBinade p (a + b)` lies in `IsBinaryFloat p`. -/
theorem isBinaryFloat_add_sub_rnBinade_add_of_one_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p ((a + b) - rnBinade p (a + b)) := by
  rcases le_total (binadeExponent b) (binadeExponent a) with hba | hab
  · have h := isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp ha hb (Or.inr (Or.inr hba))
    rwa [fastTwoSumErr_def, show b - (rnBinade p (a + b) - a) = (a + b) - rnBinade p (a + b) by
      ring] at h
  · have h := isBinaryFloat_fastTwoSumErr_of_binadeExponent_le hp hb ha (Or.inr (Or.inr hab))
    rwa [fastTwoSumErr_def, add_comm b a,
      show a - (rnBinade p (a + b) - b) = (a + b) - rnBinade p (a + b) by ring] at h

/-- Exactness of Dekker's Fast2Sum intermediate subtraction: for radix-2 precision `1 ≤ p` and
precision-`p` binary floats `a, b` with `|b| ≤ |a|`, `rnBinade p (a + b) - a` is an exact
precision-`p` binary float. -/
theorem isBinaryFloat_rnBinade_add_sub {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    IsBinaryFloat p (rnBinade p (a + b) - a) :=
  isBinaryFloat_rnBinade_add_sub_of_binadeExponent_le hp ha hb (binadeExponent_ord_of_abs_le hba)

/-- Under `1 ≤ p` and `|b| ≤ |a|`, rounding the intermediate Fast2Sum subtraction
`rnBinade p (a + b) - a` returns `rnBinade p (a + b) - a` without rounding error. -/
theorem rnBinade_rnBinade_add_sub {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    rnBinade p (rnBinade p (a + b) - a) = rnBinade p (a + b) - a :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnBinade_add_sub hp ha hb hba)

/-- **Dekker's Fast2Sum theorem**: for radix-2 precision `2 ≤ p` and precision-`p` binary floats
`a, b` with `|b| ≤ |a|`, the rounding error `fastTwoSumErr p a b = b - (rnBinade p (a + b) - a)`
is an exact precision-`p` binary float. -/
theorem isBinaryFloat_fastTwoSumErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    IsBinaryFloat p (fastTwoSumErr p a b) :=
  isBinaryFloat_fastTwoSumErr_of_binadeExponent_le (by omega) ha hb
    (binadeExponent_ord_of_abs_le hba)

/-- Under the Fast2Sum hypotheses (`2 ≤ p`, `|b| ≤ |a|`), rounding the Fast2Sum expression
`b - (rnBinade p (a + b) - a)` returns `fastTwoSumErr p a b` without further rounding error. -/
theorem rnBinade_fastTwoSumErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    rnBinade p (b - (rnBinade p (a + b) - a)) = fastTwoSumErr p a b :=
  rnBinade_fastTwoSumErr_of_binadeExponent_le (by omega) ha hb (binadeExponent_ord_of_abs_le hba)

/-- **Dekker's 3-FLOP Fast2Sum evaluation theorem**: for radix-2 precision `2 ≤ p` and
precision-`p` binary floats `a, b` with `|b| ≤ |a|`, the three rounded floating-point operations
`s = rnBinade p (a + b)`, `z = rnBinade p (s - a)`, `t = rnBinade p (b - z)` recover the exact
rounding error `fastTwoSumErr p a b = (a + b) - rnBinade p (a + b)`. -/
theorem rnBinade_fastTwoSum_eval {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hba : |b| ≤ |a|) :
    rnBinade p (b - rnBinade p (rnBinade p (a + b) - a)) = fastTwoSumErr p a b :=
  rnBinade_fastTwoSum_eval_of_binadeExponent_le (by omega) ha hb (binadeExponent_ord_of_abs_le hba)

/-- Symmetric representability of the addition rounding error: for radix-2 precision `2 ≤ p` and
arbitrary precision-`p` binary floats `a, b` (without magnitude ordering),
`(a + b) - rnBinade p (a + b)` is an exact precision-`p` binary float. -/
theorem isBinaryFloat_add_sub_rnBinade_add {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p ((a + b) - rnBinade p (a + b)) :=
  isBinaryFloat_add_sub_rnBinade_add_of_one_le (by omega) ha hb

end Fast2Sum

/-! ### FMA TwoProd error-free transformation -/

section TwoProd

/-- FMA TwoProd rounding-error term `a * b - rnBinade p (a * b)`. -/
@[expose] noncomputable def twoProdErr (p : ℕ) (a b : ℝ) : ℝ :=
  a * b - rnBinade p (a * b)

/-- Definitional expansion of `FloatingPoint.twoProdErr`. -/
theorem twoProdErr_def (p : ℕ) (a b : ℝ) :
    twoProdErr p a b = a * b - rnBinade p (a * b) := by rfl

/-- Error-free recovery identity for TwoProd: `rnBinade p (a * b) + twoProdErr p a b = a * b`. -/
theorem rnBinade_mul_add_twoProdErr (p : ℕ) (a b : ℝ) :
    rnBinade p (a * b) + twoProdErr p a b = a * b := by
  rw [twoProdErr_def]; ring

/-- **Boldo–Muller / Dekker FMA TwoProd theorem (`1 ≤ p`)**: for radix-2 precision `1 ≤ p` and
precision-`p` binary floats `a, b`, `twoProdErr p a b = a * b - rnBinade p (a * b)` is an exact
precision-`p` binary float. -/
theorem isBinaryFloat_twoProdErr_of_one_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (twoProdErr p a b) := by
  rw [twoProdErr_def]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · obtain ⟨ma, hloa, hhia, haeq⟩ := exists_int_mul_zpow_of_isBinaryFloat hp ha ha0
      obtain ⟨mb, hlob, hhib, hbeq⟩ := exists_int_mul_zpow_of_isBinaryFloat hp hb hb0
      set ea : ℤ := binadeExponent a
      set eb : ℤ := binadeExponent b
      set d : ℤ := ea + eb + 2 - 2 * (p : ℤ)
      have hprod_eq : a * b = ((ma * mb : ℤ) : ℝ) * (2 : ℝ) ^ d := by
        conv_lhs => rw [haeq, hbeq]
        push_cast
        rw [show (ma : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) *
            ((mb : ℝ) * (2 : ℝ) ^ (eb + 1 - (p : ℤ))) =
            (ma : ℝ) * (mb : ℝ) * ((2 : ℝ) ^ (ea + 1 - (p : ℤ)) *
              (2 : ℝ) ^ (eb + 1 - (p : ℤ))) by ring, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; omega
      rcases hp.eq_or_lt with rfl | hp2
      · have hab_fl : IsBinaryFloat 1 (a * b) := by
          rw [hprod_eq]
          refine isBinaryFloat_int_mul_zpow_of_natAbs_le le_rfl ?_
          rw [Int.natAbs_mul, show ma.natAbs = 1 by omega, show mb.natAbs = 1 by omega]; norm_num
        rw [rnBinade_eq_self_of_isBinaryFloat le_rfl hab_fl, sub_self]
        exact isBinaryFloat_zero 1
      · have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hab_lo : (2 : ℝ) ^ (ea + eb) ≤ |a * b| := by
          rw [abs_mul, zpow_add₀ h2ne]
          exact mul_le_mul (zpow_binadeExponent_le_abs ha0) (zpow_binadeExponent_le_abs hb0)
            (by positivity) (by positivity)
        have hab_hi : |a * b| < (2 : ℝ) ^ (ea + eb + 2) := by
          rw [abs_mul, show ea + eb + 2 = (ea + 1) + (eb + 1) by ring, zpow_add₀ h2ne]
          exact mul_lt_mul'' (abs_lt_zpow_binadeExponent_add_one ha0)
            (abs_lt_zpow_binadeExponent_add_one hb0) (abs_nonneg a) (abs_nonneg b)
        have hexp_lo : ea + eb ≤ binadeExponent (a * b) := by
          by_contra hlt; have h1 := abs_lt_zpow_binadeExponent_add_one hab0
          have h2 : (2 : ℝ) ^ (binadeExponent (a * b) + 1) ≤ (2 : ℝ) ^ (ea + eb) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          linarith
        have hexp_hi : binadeExponent (a * b) ≤ ea + eb + 1 := by
          by_contra hgt; have h1 := zpow_binadeExponent_le_abs hab0
          have h2 : (2 : ℝ) ^ (ea + eb + 2) ≤ (2 : ℝ) ^ binadeExponent (a * b) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          linarith
        obtain ⟨s, hs1, hsp, hs_eq⟩ : ∃ s : ℕ, 1 ≤ s ∧ s ≤ p ∧
            binadeExponent (a * b) + 1 - (p : ℤ) = d + (s : ℤ) := by
          rcases (by omega : binadeExponent (a * b) = ea + eb ∨
              binadeExponent (a * b) = ea + eb + 1) with h0 | h1
          · exact ⟨p - 1, by omega, by omega, by omega⟩
          · exact ⟨p, by omega, le_rfl, by omega⟩
        have hd_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hulp_eq : binadeUlp p (a * b) = ((2 ^ s : ℤ) : ℝ) * (2 : ℝ) ^ d := by
          rw [binadeUlp_of_ne_zero p hab0, hs_eq, add_comm d, zpow_add₀ h2ne, zpow_natCast]
          push_cast; rfl
        set q : ℤ := roundEven ((a * b) / binadeUlp p (a * b))
        set K : ℤ := ma * mb - q * (2 ^ s : ℤ)
        have hres_eq : a * b - rnBinade p (a * b) = (K : ℝ) * (2 : ℝ) ^ d := by
          rw [rnBinade_of_ne_zero p hab0]
          change a * b - (q : ℝ) * binadeUlp p (a * b) = (K : ℝ) * (2 : ℝ) ^ d
          rw [hulp_eq, hprod_eq]; push_cast [K]; ring
        have hhalf_ulp : binadeUlp p (a * b) / 2 = ((2 ^ (s - 1) : ℕ) : ℝ) * (2 : ℝ) ^ d := by
          rw [hulp_eq]; push_cast
          have hpow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          rw [hpow]; ring
        have hK_le : |(K : ℝ)| ≤ ((2 ^ (s - 1) : ℕ) : ℝ) := by
          have herr := abs_rnBinade_sub_le_half_ulp p (a * b)
          rw [abs_sub_comm, hres_eq, abs_mul, abs_of_pos hd_pos, hhalf_ulp] at herr
          exact le_of_mul_le_mul_right herr hd_pos
        have hK_nat : K.natAbs ≤ 2 ^ p := by
          have h1 : (K.natAbs : ℝ) ≤ ((2 ^ (s - 1) : ℕ) : ℝ) := by
            rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          exact le_trans (by exact_mod_cast h1) (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [hres_eq]
        exact isBinaryFloat_int_mul_zpow_of_natAbs_le hp hK_nat

/-- Under `1 ≤ p`, `rnFma p a b (-rnBinade p (a * b))` computes `twoProdErr p a b` without
further rounding error. -/
theorem rnFma_twoProdErr {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    rnFma p a b (-rnBinade p (a * b)) = twoProdErr p a b := by
  rw [rnFma_def, ← sub_eq_add_neg, ← twoProdErr_def]
  exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_twoProdErr_of_one_le hp ha hb)

/-- Canonical FMA-based TwoProd error-free multiplication returning `(s, e)` with
`s = rnBinade p (a * b)` and `e = rnFma p a b (-s)`. -/
@[expose] noncomputable def twoProd (p : ℕ) (a b : ℝ) : ℝ × ℝ :=
  (rnBinade p (a * b), rnFma p a b (-rnBinade p (a * b)))

theorem twoProd_def (p : ℕ) (a b : ℝ) :
    twoProd p a b = (rnBinade p (a * b), rnFma p a b (-rnBinade p (a * b))) := by rfl

@[simp, grind =] theorem twoProd_fst (p : ℕ) (a b : ℝ) :
    (twoProd p a b).1 = rnBinade p (a * b) := by rfl

@[simp, grind =] theorem twoProd_snd (p : ℕ) (a b : ℝ) :
    (twoProd p a b).2 = rnFma p a b (-rnBinade p (a * b)) := by rfl

/-- On precision-`p` floats (`1 ≤ p`), `(twoProd p a b).2 = twoProdErr p a b`. -/
theorem twoProd_snd_eq_twoProdErr {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (twoProd p a b).2 = twoProdErr p a b :=
  rnFma_twoProdErr hp ha hb

/-- Exact sum identity `(twoProd p a b).1 + (twoProd p a b).2 = a * b` for precision-`p`
binary floats `a, b` (`1 ≤ p`). -/
theorem twoProd_fst_add_snd {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (twoProd p a b).1 + (twoProd p a b).2 = a * b := by
  rw [twoProd_fst, twoProd_snd_eq_twoProdErr hp ha hb, rnBinade_mul_add_twoProdErr]

/-- Half-ULP magnitude bound on `(twoProd p a b).2` for `1 ≤ p` and `a, b ∈ IsBinaryFloat p`. -/
theorem abs_twoProd_snd_le_half_ulp {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |(twoProd p a b).2| ≤ binadeUlp p (a * b) / 2 := by
  rw [twoProd_snd_eq_twoProdErr hp ha hb, twoProdErr_def, abs_sub_comm]
  exact abs_rnBinade_sub_le_half_ulp p (a * b)

/-- Unit-roundoff relative magnitude bound on `(twoProd p a b).2` for `1 ≤ p` and
`a, b ∈ IsBinaryFloat p`. -/
theorem abs_twoProd_snd_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    |(twoProd p a b).2| ≤ unitRoundoff p * |a * b| :=
  le_trans (abs_twoProd_snd_le_half_ulp hp ha hb)
    (half_binadeUlp_le_unitRoundoff_mul_abs p (a * b))

/-- **FMA TwoProd theorem**: for radix-2 precision `2 ≤ p` and precision-`p` binary floats `a, b`,
the product rounding error `twoProdErr p a b = a * b - rnBinade p (a * b)` is an exact
precision-`p` binary float. -/
theorem isBinaryFloat_twoProdErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    IsBinaryFloat p (twoProdErr p a b) :=
  isBinaryFloat_twoProdErr_of_one_le (by omega) ha hb

/-- Under `2 ≤ p`, rounding the FMA expression `a * b + (-rnBinade p (a * b))` computes
`twoProdErr p a b` without further rounding error. -/
theorem rnBinade_fma_twoProdErr {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    rnBinade p (a * b + (-rnBinade p (a * b))) = twoProdErr p a b :=
  rnFma_twoProdErr (by omega) ha hb

end TwoProd

/-! ### Markstein's exact FMA division and square-root residuals -/

section MarksteinResiduals

private lemma isBinaryFloat_one_sub_mul_rnBinade_inv_pos {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx_pos : 0 < x) :
    IsBinaryFloat p (1 - x * rnBinade p x⁻¹) := by
  have hp1 : 1 ≤ p := by omega
  set e : ℤ := binadeExponent x
  have he_lo : (2 : ℝ) ^ e ≤ x := by
    dsimp [e]; simpa [abs_of_pos hx_pos] using zpow_binadeExponent_le_abs hx_pos.ne'
  have he_hi : x < (2 : ℝ) ^ (e + 1) := by
    dsimp [e]; simpa [abs_of_pos hx_pos] using abs_lt_zpow_binadeExponent_add_one hx_pos.ne'
  rcases he_lo.eq_or_lt with hpow | hstrict
  · rw [← hpow, ← zpow_neg, rnBinade_zpow_two hp1 (-e), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, sub_self]
    exact isBinaryFloat_zero p
  · have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hxinv_lo : (2 : ℝ) ^ (-e - 1) ≤ x⁻¹ := by
      rw [show -e - 1 = -(e + 1) by ring, zpow_neg]
      exact inv_anti₀ hx_pos he_hi.le
    have hxinv_hi : x⁻¹ < (2 : ℝ) ^ (-e) := by
      rw [zpow_neg]
      exact inv_strictAnti₀ (by positivity) hstrict
    have hexp_inv : binadeExponent x⁻¹ = -e - 1 := by
      rw [binadeExponent_eq_iff hxinv_pos.ne', abs_of_pos hxinv_pos]
      exact ⟨hxinv_lo, by simpa [sub_add_cancel] using hxinv_hi⟩
    obtain ⟨mx, hmx⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 hx (fun _ ↦ le_rfl)
    set my : ℤ := roundEven (x⁻¹ / binadeUlp p x⁻¹)
    have hy_grid : rnBinade p x⁻¹ = (my : ℝ) * (2 : ℝ) ^ (-e - (p : ℤ)) := by
      dsimp [my]
      rw [rnBinade_of_ne_zero p hxinv_pos.ne', binadeUlp_of_ne_zero p hxinv_pos.ne', hexp_inv]
      congr 2; ring
    have h1_grid : (1 : ℝ) = ((2 ^ (2 * p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) := by
      have hp' : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
      push_cast
      rw [← zpow_natCast, hp', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 * (p : ℤ) - 1) + (1 - 2 * (p : ℤ)) = 0 by ring, zpow_zero]
    have hres_grid : 1 - x * rnBinade p x⁻¹ =
        (((2 ^ (2 * p - 1) : ℤ) - mx * my : ℤ) : ℝ) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) := by
      rw [h1_grid, hy_grid, hmx]
      push_cast
      calc ((2 : ℝ) ^ (2 * p - 1)) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) -
            (mx : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) * ((my : ℝ) * (2 : ℝ) ^ (-e - (p : ℤ)))
          = ((2 : ℝ) ^ (2 * p - 1)) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) -
              (mx : ℝ) * (my : ℝ) *
                ((2 : ℝ) ^ (e + 1 - (p : ℤ)) * (2 : ℝ) ^ (-e - (p : ℤ))) := by ring
        _ = ((2 : ℝ) ^ (2 * p - 1) - (mx : ℝ) * (my : ℝ)) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show e + 1 - (p : ℤ) + (-e - (p : ℤ)) = 1 - 2 * (p : ℤ) by ring]; ring
    have hres_lt : |1 - x * rnBinade p x⁻¹| < (2 : ℝ) ^ (1 - (p : ℤ)) := by
      have hdiff : 1 - x * rnBinade p x⁻¹ = x * (x⁻¹ - rnBinade p x⁻¹) := by
        rw [mul_sub, mul_inv_cancel₀ hx_pos.ne']
      have herr_inv : |x⁻¹ - rnBinade p x⁻¹| ≤ (2 : ℝ) ^ (-e - (p : ℤ) - 1) := by
        rw [abs_sub_comm]
        refine le_trans (abs_rnBinade_sub_le_half_ulp p x⁻¹) ?_
        rw [binadeUlp_of_ne_zero p hxinv_pos.ne', hexp_inv,
          show -e - 1 + 1 - (p : ℤ) = (-e - (p : ℤ) - 1) + 1 by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num)]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-e - (p : ℤ) - 1) := by positivity
      rw [hdiff, abs_mul, abs_of_pos hx_pos]
      calc x * |x⁻¹ - rnBinade p x⁻¹|
          < (2 : ℝ) ^ (e + 1) * (2 : ℝ) ^ (-e - (p : ℤ) - 1) :=
            mul_lt_mul_of_lt_of_le_of_nonneg_of_pos he_hi herr_inv hx_pos.le hpos2
        _ = (2 : ℝ) ^ (-(p : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        _ < (2 : ℝ) ^ (1 - (p : ℤ)) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1
      (M := (2 ^ (2 * p - 1) : ℤ) - mx * my) (k := -(p : ℤ)) ?_ ?_
    · convert hres_grid using 2; ring
    · convert hres_lt using 2; ring

/-- **Markstein's division residual lemma**: for radix-2 precision `2 ≤ p` and a nonzero
precision-`p` binary float `x`, `1 - x * rnBinade p x⁻¹` is an exact precision-`p` binary
float. -/
theorem isBinaryFloat_one_sub_mul_rnBinade_inv {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    IsBinaryFloat p (1 - x * rnBinade p x⁻¹) := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hpos := isBinaryFloat_one_sub_mul_rnBinade_inv_pos hp hx.neg (neg_pos.mpr hx_neg)
    rwa [inv_neg, rnBinade_neg, neg_mul_neg] at hpos
  · exact absurd rfl hx0
  · exact isBinaryFloat_one_sub_mul_rnBinade_inv_pos hp hx hx_pos

/-- Under `2 ≤ p` and `x ≠ 0`, rounding the FMA expression `-x * rnBinade p x⁻¹ + 1` computes
`1 - x * rnBinade p x⁻¹` without further rounding error. -/
theorem rnBinade_fma_neg_mul_inv_one {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    rnBinade p (-x * rnBinade p x⁻¹ + 1) = 1 - x * rnBinade p x⁻¹ := by
  have heq : -x * rnBinade p x⁻¹ + 1 = 1 - x * rnBinade p x⁻¹ := by ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega)
    (isBinaryFloat_one_sub_mul_rnBinade_inv hp hx hx0)

/-- Scaled Markstein division residual: for `2 ≤ p` and a nonzero precision-`p` binary float `x`,
`1 / 2 - (1 / 2) * x * rnBinade p x⁻¹` is an exact precision-`p` binary float. -/
theorem isBinaryFloat_half_sub_half_mul_rnBinade_inv {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    IsBinaryFloat p (1 / 2 - (1 / 2) * x * rnBinade p x⁻¹) := by
  have heq : 1 / 2 - (1 / 2) * x * rnBinade p x⁻¹ = (1 - x * rnBinade p x⁻¹) / 2 := by ring
  rw [heq]
  exact (isBinaryFloat_one_sub_mul_rnBinade_inv hp hx hx0).div_two (by omega)

/-- Under `2 ≤ p` and `x ≠ 0`, rounding the FMA expression `(-(1 / 2) * x) * rnBinade p x⁻¹ + 1 / 2`
computes `1 / 2 - (1 / 2) * x * rnBinade p x⁻¹` without further rounding error. -/
theorem rnBinade_fma_neg_half_mul_inv_half {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    rnBinade p ((-(1 / 2) * x) * rnBinade p x⁻¹ + 1 / 2) =
      1 / 2 - (1 / 2) * x * rnBinade p x⁻¹ := by
  have heq : (-(1 / 2) * x) * rnBinade p x⁻¹ + 1 / 2 =
      1 / 2 - (1 / 2) * x * rnBinade p x⁻¹ := by ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega)
    (isBinaryFloat_half_sub_half_mul_rnBinade_inv hp hx hx0)

/-- **Markstein's square-root residual lemma**: for radix-2 precision `2 ≤ p` and a nonnegative
precision-`p` binary float `r`, `(rnBinade p (Real.sqrt r)) ^ 2 - r` is an exact precision-`p`
binary float. -/
theorem isBinaryFloat_rnBinade_sqrt_sq_sub {p : ℕ} (hp : 2 ≤ p) {r : ℝ}
    (hr : IsBinaryFloat p r) (hr0 : 0 ≤ r) :
    IsBinaryFloat p ((rnBinade p (Real.sqrt r)) ^ 2 - r) := by
  have hp1 : 1 ≤ p := by omega
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp
  · set e : ℤ := binadeExponent r
    have he_lo : (2 : ℝ) ^ e ≤ r := by
      dsimp [e]; simpa [abs_of_pos hr_pos] using zpow_binadeExponent_le_abs hr_pos.ne'
    have he_hi : r < (2 : ℝ) ^ (e + 1) := by
      dsimp [e]; simpa [abs_of_pos hr_pos] using abs_lt_zpow_binadeExponent_add_one hr_pos.ne'
    set q : ℤ := e / 2
    have hq_bounds : 2 * q ≤ e ∧ e ≤ 2 * q + 1 := ⟨Int.mul_ediv_self_le (by norm_num), by omega⟩
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hsqrt_lo : (2 : ℝ) ^ q ≤ Real.sqrt r := by
      have h2q : (2 : ℝ) ^ (2 * q) ≤ r :=
        le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq_bounds.1) he_lo
      rw [show (2 : ℝ) ^ q = Real.sqrt ((2 : ℝ) ^ (2 * q)) by
        rw [show 2 * q = q * 2 by ring, zpow_mul, zpow_two, Real.sqrt_mul_self (by positivity)]]
      exact Real.sqrt_le_sqrt h2q
    have hsqrt_hi : Real.sqrt r < (2 : ℝ) ^ (q + 1) := by
      have h2q2 : r < (2 : ℝ) ^ (2 * (q + 1)) :=
        lt_of_lt_of_le he_hi (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      rw [show (2 : ℝ) ^ (q + 1) = Real.sqrt ((2 : ℝ) ^ (2 * (q + 1))) by
        rw [show 2 * (q + 1) = (q + 1) * 2 by ring, zpow_mul, zpow_two,
          Real.sqrt_mul_self (by positivity)]]
      exact Real.sqrt_lt_sqrt hr_pos.le h2q2
    have hexp_sqrt : binadeExponent (Real.sqrt r) = q := by
      rw [binadeExponent_eq_iff hsqrt_pos.ne', abs_of_pos hsqrt_pos]
      exact ⟨hsqrt_lo, hsqrt_hi⟩
    set s : ℝ := rnBinade p (Real.sqrt r)
    set ms : ℤ := roundEven (Real.sqrt r / binadeUlp p (Real.sqrt r))
    have hs_grid : s = (ms : ℝ) * (2 : ℝ) ^ (q + 1 - (p : ℤ)) := by
      dsimp [s, ms]
      rw [rnBinade_of_ne_zero p hsqrt_pos.ne', binadeUlp_of_ne_zero p hsqrt_pos.ne', hexp_sqrt]
    obtain ⟨mr, hmr⟩ := isBinaryFloat_exists_int_mul_zpow_le hp1 hr (fun _ ↦ hq_bounds.1)
    set k : ℤ := 2 * q + 2 - 2 * (p : ℤ)
    have hs2_grid : s ^ 2 = ((ms ^ 2 : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      rw [hs_grid]; push_cast
      calc ((ms : ℝ) * (2 : ℝ) ^ (q + 1 - (p : ℤ))) ^ 2
          = (ms : ℝ) ^ 2 * ((2 : ℝ) ^ (q + 1 - (p : ℤ)) * (2 : ℝ) ^ (q + 1 - (p : ℤ))) := by ring
        _ = (ms : ℝ) ^ 2 * (2 : ℝ) ^ k := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; dsimp [k]; ring
    have hr_grid : r = ((mr * (2 ^ (p - 1) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      have hp' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [hmr]; push_cast
      rw [mul_assoc, ← zpow_natCast, hp', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; dsimp [k]; ring
    have hres_grid : s ^ 2 - r = ((ms ^ 2 - mr * (2 ^ (p - 1) : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      rw [hs2_grid, hr_grid]; push_cast; ring
    have hs_bounds := rnBinade_mem_closed_binade hp1 hsqrt_pos
    rw [hexp_sqrt] at hs_bounds
    have hs_le_hi : s ≤ (2 : ℝ) ^ (q + 1) := hs_bounds.2
    have hsum_pos : 0 < s + Real.sqrt r := by
      have hs_nn : 0 ≤ s := le_trans (by positivity) hs_bounds.1
      linarith
    have hsum_lt : s + Real.sqrt r < (2 : ℝ) ^ (q + 2) := by
      have h2 : (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (q + 1) + (2 : ℝ) ^ (q + 1) := by
        rw [show q + 2 = (q + 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      linarith
    have hdiff_le : |s - Real.sqrt r| ≤ (2 : ℝ) ^ (q - (p : ℤ)) := by
      refine le_trans (abs_rnBinade_sub_le_half_ulp p (Real.sqrt r)) ?_
      rw [binadeUlp_of_ne_zero p hsqrt_pos.ne', hexp_sqrt,
        show q + 1 - (p : ℤ) = (q - (p : ℤ)) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num)]
    have hres_lt : |s ^ 2 - r| < (2 : ℝ) ^ (k + (p : ℤ)) := by
      have hfac : s ^ 2 - r = (s - Real.sqrt r) * (s + Real.sqrt r) := by
        have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
        linarith [show (s - Real.sqrt r) * (s + Real.sqrt r) = s ^ 2 - Real.sqrt r ^ 2 by ring]
      rw [hfac, abs_mul, abs_of_pos hsum_pos]
      calc |s - Real.sqrt r| * (s + Real.sqrt r)
          ≤ (2 : ℝ) ^ (q - (p : ℤ)) * (s + Real.sqrt r) :=
            mul_le_mul_of_nonneg_right hdiff_le hsum_pos.le
        _ < (2 : ℝ) ^ (q - (p : ℤ)) * (2 : ℝ) ^ (q + 2) :=
            mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = (2 : ℝ) ^ (k + (p : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; dsimp [k]; ring
    refine isBinaryFloat_of_int_mul_zpow_of_abs_lt hp1
      (M := ms ^ 2 - mr * (2 ^ (p - 1) : ℤ)) (k := k + (p : ℤ) - 1) ?_ ?_
    · convert hres_grid using 2; dsimp [k]; ring
    · convert hres_lt using 2; dsimp [k]; ring

/-- Under `2 ≤ p` and `0 ≤ r`, rounding the FMA expression
`rnBinade p (Real.sqrt r) * rnBinade p (Real.sqrt r) + (-r)` computes
`(rnBinade p (Real.sqrt r)) ^ 2 - r` without further rounding error. -/
theorem rnBinade_fma_sqrt_sq_sub {p : ℕ} (hp : 2 ≤ p) {r : ℝ}
    (hr : IsBinaryFloat p r) (hr0 : 0 ≤ r) :
    rnBinade p (rnBinade p (Real.sqrt r) * rnBinade p (Real.sqrt r) + (-r)) =
      (rnBinade p (Real.sqrt r)) ^ 2 - r := by
  have heq : rnBinade p (Real.sqrt r) * rnBinade p (Real.sqrt r) + (-r) =
      (rnBinade p (Real.sqrt r)) ^ 2 - r := by ring
  rw [heq]
  exact rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_rnBinade_sqrt_sq_sub hp hr hr0)

end MarksteinResiduals

end FloatingPoint
