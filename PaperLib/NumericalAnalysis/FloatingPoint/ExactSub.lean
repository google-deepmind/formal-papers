module

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Floating-Point Subtraction and Radix Grid Closure

This module develops exact subtraction and grid-closure theorems for radix-$\beta$ ($\beta \ge 2$)
and binary ($\beta = 2$) precision-$p$ floating-point arithmetic, bridging directly to
`FloatingPoint.IsBinaryFloat`, `FloatingPoint.binadeExponent`, `FloatingPoint.binadeUlp`, and
`FloatingPoint.rnBinade` from `PaperLib.NumericalAnalysis.FloatingPoint.Binade`:

1. **General radix-$\beta$ binade exponent, ULP spacing, and floating-point grid**
   (`radixBinadeExponent`, `radixBinadeUlp`, `IsRadixFloat`): floor-logarithm binade enclosure
   $\beta^e \le |x| < \beta^{e + 1}$, ULP spacing $\beta^{e + 1 - p}$, normalized significand grid,
   and exact specialization bridges at $\beta = 2$.
2. **Exact integer-multiple grid closure** (`isRadixFloat_int_mul_zpow`,
   `isBinaryFloat_int_mul_zpow`, `isBinaryFloat_of_pred`): any $M \cdot \beta^k$ with
   $|M| < \beta^p$ lies in the precision-$p$ grid, and $\mathbb{F}_{p - 1} \subseteq \mathbb{F}_p$.
3. **Sterbenz's lemma** (`isRadixFloat_sub_of_sterbenz`, `isBinaryFloat_sub_of_sterbenz`,
   `isBinaryFloat_sub_of_sterbenz'`, `rnBinade_sub_eq_of_sterbenz`): for any radix $\beta \ge 2$
   and precision $p \ge 1$, if $y / 2 \le x \le 2 y$ with $y \ge 0$, then $x - y$ is representable
   without rounding error, accompanied by non-vacuity and upper-bound sharpness witnesses.
4. **Exact integer-shift subtraction** (`isRadixFloat_sub_nat_of_ulp_le_one`,
   `isBinaryFloat_sub_nat_of_ulp_le_one`, `rnBinade_sub_nat_eq_of_ulp_le_one`,
   `isBinaryFloat_sub_one_of_mem_Icc`): subtracting a natural number $k \le x$ from a precision-$p$
   float $x$ with $\mathrm{ulp}(x) \le 1$ is exact in every radix $\beta \ge 2$, together with
   specialization to $x - 1$ on $[1, 4]$ and hypothesis-sharpness counterexamples.
5. **Significance-masking (last-bit zeroing) exactness** (`isBinaryFloat_one_add_abs_of_pred`,
   `isBinaryFloat_one_sub_abs_of_pred`, `rnBinade_one_add_abs_eq_of_pred`,
   `rnBinade_one_sub_abs_eq_of_pred`, `exists_isBinaryFloat_one_add_not_isBinaryFloat`): if
   $c \in \mathbb{F}_{p - 1}$ satisfies $1 / 2 \le |c| \le 2$, then both $1 + |c|$ and $1 - |c|$
   lie in $\mathbb{F}_p$, whereas full-precision $c \in \mathbb{F}_p$ can fail for $1 + |c|$.

## Main declarations

- `FloatingPoint.radixBinadeExponent`, `FloatingPoint.radixBinadeExponent_eq_iff`,
  `FloatingPoint.zpow_radixBinadeExponent_le_abs`,
  `FloatingPoint.abs_lt_zpow_radixBinadeExponent_add_one`,
  `FloatingPoint.radixBinadeUlp`, `FloatingPoint.IsRadixFloat`,
  `FloatingPoint.radixBinadeExponent_two_eq`, `FloatingPoint.radixBinadeUlp_two_eq`,
  `FloatingPoint.isRadixFloat_two_iff_isBinaryFloat`.
- `FloatingPoint.isRadixFloat_int_mul_zpow`, `FloatingPoint.isBinaryFloat_int_mul_zpow`,
  `FloatingPoint.isRadixFloat_of_pred`, `FloatingPoint.isBinaryFloat_of_pred`.
- `FloatingPoint.isRadixFloat_sub_of_sterbenz`, `FloatingPoint.isBinaryFloat_sub_of_sterbenz`,
  `FloatingPoint.isBinaryFloat_sub_of_sterbenz'`, `FloatingPoint.rnBinade_sub_eq_of_sterbenz`,
  `FloatingPoint.rnBinade_sub_eq_of_sterbenz'`,
  `FloatingPoint.exists_isBinaryFloat_sterbenz_nontrivial`,
  `FloatingPoint.exists_not_isBinaryFloat_sub_of_gt_two_mul`.
- `FloatingPoint.isRadixFloat_sub_nat_of_ulp_le_one`,
  `FloatingPoint.isBinaryFloat_sub_nat_of_ulp_le_one`,
  `FloatingPoint.rnBinade_sub_nat_eq_of_ulp_le_one`,
  `FloatingPoint.isBinaryFloat_sub_one_of_mem_Icc`,
  `FloatingPoint.rnBinade_sub_one_eq_of_mem_Icc`,
  `FloatingPoint.exists_not_isBinaryFloat_sub_nat_of_one_lt_ulp`,
  `FloatingPoint.exists_not_isBinaryFloat_sub_nat_of_lt`.
- `FloatingPoint.isBinaryFloat_one_add_abs_of_pred`,
  `FloatingPoint.isBinaryFloat_one_sub_abs_of_pred`,
  `FloatingPoint.rnBinade_one_add_abs_eq_of_pred`,
  `FloatingPoint.rnBinade_one_sub_abs_eq_of_pred`,
  `FloatingPoint.exists_isBinaryFloat_one_add_not_isBinaryFloat`.

## References

* Carlos F. Borges, *A Square-Root Free Algorithm for Computing Real Givens Rotations*,
  arXiv:2508.19431 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### General radix-`β` binade exponent, ULP spacing, and floating-point grid -/

section RadixGrid

private lemma beta_pow_pred_mul_zpow {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) (e : ℤ) :
    (β : ℝ) ^ (p - 1) * (β : ℝ) ^ (e + 1 - (p : ℤ)) = (β : ℝ) ^ e := by
  have hβ0 : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ hβ0]; congr 1; ring

private lemma beta_pow_mul_zpow {β : ℕ} (hβ : 2 ≤ β) (p : ℕ) (e : ℤ) :
    (β : ℝ) ^ p * (β : ℝ) ^ (e + 1 - (p : ℤ)) = (β : ℝ) ^ (e + 1) := by
  have hβ0 : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
  rw [← zpow_natCast, ← zpow_add₀ hβ0]; congr 1; ring

/-- Radix-`β` binade exponent `⌊log_β |x|⌋` of a real number `x` (returning `0` at `x = 0`). -/
noncomputable def radixBinadeExponent (β : ℕ) (x : ℝ) : ℤ :=
  Int.floor (Real.logb (β : ℝ) |x|)

theorem radixBinadeExponent_def (β : ℕ) (x : ℝ) :
    radixBinadeExponent β x = Int.floor (Real.logb (β : ℝ) |x|) := by rfl

@[simp, grind =] theorem radixBinadeExponent_zero (β : ℕ) : radixBinadeExponent β 0 = 0 := by
  simp [radixBinadeExponent_def]

@[simp, grind =] theorem radixBinadeExponent_one (β : ℕ) : radixBinadeExponent β 1 = 0 := by
  simp [radixBinadeExponent_def]

@[simp, grind =] theorem radixBinadeExponent_neg (β : ℕ) (x : ℝ) :
    radixBinadeExponent β (-x) = radixBinadeExponent β x := by
  simp [radixBinadeExponent_def]

@[simp, grind =] theorem radixBinadeExponent_abs (β : ℕ) (x : ℝ) :
    radixBinadeExponent β |x| = radixBinadeExponent β x := by
  simp [radixBinadeExponent_def]

/-- Exact characterization of the radix-`β` binade exponent (`2 ≤ β`): for `x ≠ 0`,
`radixBinadeExponent β x = e` if and only if `β ^ e ≤ |x| < β ^ (e + 1)`. -/
theorem radixBinadeExponent_eq_iff {β : ℕ} (hβ : 2 ≤ β) {x : ℝ} (hx : x ≠ 0) {e : ℤ} :
    radixBinadeExponent β x = e ↔ (β : ℝ) ^ e ≤ |x| ∧ |x| < (β : ℝ) ^ (e + 1) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hβ1 : (1 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 1 < β)
  rw [radixBinadeExponent_def, Int.floor_eq_iff, Real.le_logb_iff_rpow_le hβ1 hxpos,
    Real.logb_lt_iff_lt_rpow hβ1 hxpos, Real.rpow_intCast,
    show ((e : ℝ) + 1) = ((e + 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]

/-- Lower radix-`β` binade bound: `β ^ radixBinadeExponent β x ≤ |x|` for `2 ≤ β` and `x ≠ 0`. -/
theorem zpow_radixBinadeExponent_le_abs {β : ℕ} (hβ : 2 ≤ β) {x : ℝ} (hx : x ≠ 0) :
    (β : ℝ) ^ radixBinadeExponent β x ≤ |x| :=
  ((radixBinadeExponent_eq_iff hβ hx).mp rfl).1

/-- Upper radix-`β` binade bound: `|x| < β ^ (radixBinadeExponent β x + 1)` for `2 ≤ β` and
`x ≠ 0`. -/
theorem abs_lt_zpow_radixBinadeExponent_add_one {β : ℕ} (hβ : 2 ≤ β) {x : ℝ} (hx : x ≠ 0) :
    |x| < (β : ℝ) ^ (radixBinadeExponent β x + 1) :=
  ((radixBinadeExponent_eq_iff hβ hx).mp rfl).2

@[simp, grind =] theorem radixBinadeExponent_zpow {β : ℕ} (hβ : 2 ≤ β) (k : ℤ) :
    radixBinadeExponent β ((β : ℝ) ^ k) = k := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 0 < β)
  have hβ1 : (1 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 1 < β)
  have hpos : (0 : ℝ) < (β : ℝ) ^ k := zpow_pos hβpos k
  rw [radixBinadeExponent_eq_iff hβ hpos.ne', abs_of_pos hpos]
  exact ⟨le_rfl, zpow_lt_zpow_right₀ hβ1 (by omega)⟩

/-- Radix-`β` binade ULP (unit in the last place) spacing for precision `p` at `x`: `0` at `x = 0`,
and `β ^ (radixBinadeExponent β x + 1 - p)` for `x ≠ 0`. -/
noncomputable def radixBinadeUlp (β p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (β : ℝ) ^ (radixBinadeExponent β x + 1 - (p : ℤ))

theorem radixBinadeUlp_def (β p : ℕ) (x : ℝ) :
    radixBinadeUlp β p x =
      if x = 0 then 0 else (β : ℝ) ^ (radixBinadeExponent β x + 1 - (p : ℤ)) := by rfl

@[simp, grind =] theorem radixBinadeUlp_zero (β p : ℕ) : radixBinadeUlp β p 0 = 0 := by
  simp [radixBinadeUlp_def]

/-- Evaluation of `radixBinadeUlp` on nonzero inputs. -/
theorem radixBinadeUlp_of_ne_zero (β p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    radixBinadeUlp β p x = (β : ℝ) ^ (radixBinadeExponent β x + 1 - (p : ℤ)) := by
  simp [radixBinadeUlp_def, hx]

@[simp, grind =] theorem radixBinadeUlp_neg (β p : ℕ) (x : ℝ) :
    radixBinadeUlp β p (-x) = radixBinadeUlp β p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radixBinadeUlp_of_ne_zero β p (neg_ne_zero.mpr hx), radixBinadeUlp_of_ne_zero β p hx,
      radixBinadeExponent_neg]

@[simp, grind =] theorem radixBinadeUlp_abs (β p : ℕ) (x : ℝ) :
    radixBinadeUlp β p |x| = radixBinadeUlp β p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radixBinadeUlp_of_ne_zero β p (abs_ne_zero.mpr hx), radixBinadeUlp_of_ne_zero β p hx,
      radixBinadeExponent_abs]

/-- `radixBinadeUlp β p x` is strictly positive whenever `2 ≤ β` and `x ≠ 0`. -/
theorem radixBinadeUlp_pos {β : ℕ} (hβ : 2 ≤ β) (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    0 < radixBinadeUlp β p x := by
  have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 0 < β)
  rw [radixBinadeUlp_of_ne_zero β p hx]
  exact zpow_pos hβpos _

/-- A real number `x` belongs to the radix-`β` precision-`p` floating-point grid if `x = 0` or
`x = m * β ^ (e + 1 - p)` for integers `e, m` with `β ^ (p - 1) ≤ |m| < β ^ p`. -/
def IsRadixFloat (β p : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (e m : ℤ), β ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < β ^ p ∧
    x = (m : ℝ) * (β : ℝ) ^ (e + 1 - (p : ℤ))

theorem isRadixFloat_def (β p : ℕ) (x : ℝ) :
    IsRadixFloat β p x =
      (x = 0 ∨ ∃ (e m : ℤ), β ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < β ^ p ∧
        x = (m : ℝ) * (β : ℝ) ^ (e + 1 - (p : ℤ))) := by rfl

theorem isRadixFloat_iff (β p : ℕ) (x : ℝ) :
    IsRadixFloat β p x ↔
      x = 0 ∨ ∃ (e m : ℤ), β ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < β ^ p ∧
        x = (m : ℝ) * (β : ℝ) ^ (e + 1 - (p : ℤ)) := by rfl

/-- Zero is a radix-`β` float for every radix `β` and precision `p`. -/
@[simp] theorem isRadixFloat_zero (β p : ℕ) : IsRadixFloat β p 0 := Or.inl rfl

/-- `IsRadixFloat` is closed under negation. -/
theorem IsRadixFloat.neg {β p : ℕ} {x : ℝ} (hx : IsRadixFloat β p x) : IsRadixFloat β p (-x) := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨e, -m, by simpa using hlo, by simpa using hhi, by push_cast; ring⟩

@[simp, grind =] theorem isRadixFloat_neg_iff (β p : ℕ) (x : ℝ) :
    IsRadixFloat β p (-x) ↔ IsRadixFloat β p x :=
  ⟨fun h ↦ by simpa using h.neg, IsRadixFloat.neg⟩

/-- `IsRadixFloat` is preserved under taking absolute values. -/
theorem IsRadixFloat.abs {β p : ℕ} {x : ℝ} (hx : IsRadixFloat β p x) : IsRadixFloat β p |x| := by
  rcases le_or_gt 0 x with h0 | hneg
  · rwa [abs_of_nonneg h0]
  · rw [abs_of_neg hneg]; exact hx.neg

@[simp, grind =] theorem isRadixFloat_abs_iff (β p : ℕ) (x : ℝ) :
    IsRadixFloat β p |x| ↔ IsRadixFloat β p x := by
  rcases le_or_gt 0 x with h0 | hneg
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg hneg, isRadixFloat_neg_iff]

/-- At radix `β = 2`, `radixBinadeExponent 2` agrees with `binadeExponent`. -/
@[simp, grind =] theorem radixBinadeExponent_two_eq (x : ℝ) :
    radixBinadeExponent 2 x = binadeExponent x := by
  rw [radixBinadeExponent_def, binadeExponent_def]; norm_num

/-- At radix `β = 2`, `radixBinadeUlp 2` agrees with `binadeUlp`. -/
@[simp, grind =] theorem radixBinadeUlp_two_eq (p : ℕ) (x : ℝ) :
    radixBinadeUlp 2 p x = binadeUlp p x := by
  rw [radixBinadeUlp_def, binadeUlp_def, radixBinadeExponent_two_eq]; norm_num

/-- At radix `β = 2`, `IsRadixFloat 2 p x` is equivalent to `IsBinaryFloat p x`. -/
@[simp, grind =] theorem isRadixFloat_two_iff_isBinaryFloat (p : ℕ) (x : ℝ) :
    IsRadixFloat 2 p x ↔ IsBinaryFloat p x := by
  rw [isRadixFloat_iff, isBinaryFloat_iff]; norm_num

private lemma isRadixFloat_pos_rep {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {x : ℝ}
    (hx : IsRadixFloat β p x) (hxpos : 0 < x) :
    ∃ m : ℤ, (β ^ (p - 1) : ℤ) ≤ m ∧ m < (β ^ p : ℤ) ∧
      x = (m : ℝ) * (β : ℝ) ^ (radixBinadeExponent β x + 1 - (p : ℤ)) := by
  rcases hx with rfl | ⟨e, m, hlo, hhi, hxeq⟩
  · exact absurd rfl hxpos.ne'
  · have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 0 < β)
    have hupos : (0 : ℝ) < (β : ℝ) ^ (e + 1 - (p : ℤ)) := zpow_pos hβpos _
    have hmpos_real : (0 : ℝ) < (m : ℝ) := by
      by_contra hle; push Not at hle
      have hle0 : (m : ℝ) * (β : ℝ) ^ (e + 1 - (p : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hupos.le
      linarith
    have hmpos : 0 < m := by exact_mod_cast hmpos_real
    have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hmpos.le
    have hexp : radixBinadeExponent β x = e := by
      rw [radixBinadeExponent_eq_iff hβ hxpos.ne', abs_of_pos hxpos, hxeq]
      refine ⟨?_, ?_⟩
      · rw [← beta_pow_pred_mul_zpow hβ hp e]
        have hlo_int : ((β ^ (p - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by
          have h1 : (β ^ (p - 1) : ℤ) ≤ m := by rw [← hm_abs]; exact_mod_cast hlo
          exact_mod_cast h1
        simpa using mul_le_mul_of_nonneg_right hlo_int hupos.le
      · rw [← beta_pow_mul_zpow hβ p e]
        have hhi_int : (m : ℝ) < ((β ^ p : ℕ) : ℝ) := by
          have h1 : m < (β ^ p : ℤ) := by rw [← hm_abs]; exact_mod_cast hhi
          exact_mod_cast h1
        simpa using mul_lt_mul_of_pos_right hhi_int hupos
    refine ⟨m, ?_, ?_, by rw [hexp]; exact hxeq⟩
    · rw [← hm_abs]; exact_mod_cast hlo
    · rw [← hm_abs]; exact_mod_cast hhi

end RadixGrid

/-! ### Exact integer-multiple grid closure -/

section GridClosure

private lemma isRadixFloat_int_mul_zpow_aux {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) :
    ∀ (n : ℕ) {M : ℤ} (k : ℤ), M ≠ 0 → M.natAbs < β ^ p → β ^ p - M.natAbs ≤ n →
      IsRadixFloat β p ((M : ℝ) * (β : ℝ) ^ k)
  | 0, _, _, _, hM, hle => by omega
  | n + 1, M, k, hM0, hM, hle => by
      by_cases hlo : β ^ (p - 1) ≤ M.natAbs
      · exact Or.inr ⟨k + (p : ℤ) - 1, M, hlo, hM, by congr 2; ring⟩
      · have hlt : M.natAbs < β ^ (p - 1) := by omega
        let M' : ℤ := M * (β : ℤ)
        have hM'_ne : M' ≠ 0 := mul_ne_zero hM0 (by omega)
        have hM'_abs : M'.natAbs = M.natAbs * β := by
          dsimp [M']; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hpow : β ^ (p - 1) * β = β ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
        have hM'_lt : M'.natAbs < β ^ p := by
          rw [hM'_abs, ← hpow]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
        have hM_pos : 0 < M.natAbs := Int.natAbs_pos.mpr hM0
        have hgrow : M.natAbs < M'.natAbs := by
          rw [hM'_abs]; exact lt_mul_of_one_lt_right hM_pos (by omega)
        have hβ0 : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
        have hval : (M' : ℝ) * (β : ℝ) ^ (k - 1) = (M : ℝ) * (β : ℝ) ^ k := by
          dsimp [M']; push_cast
          rw [mul_assoc, ← zpow_one_add₀ hβ0, show 1 + (k - 1) = k by ring]
        rw [← hval]
        exact isRadixFloat_int_mul_zpow_aux hβ hp n (k - 1) hM'_ne hM'_lt (by omega)

/-- Any integer multiple `M * β ^ k` with `|M| < β ^ p` belongs to the radix-`β` precision-`p`
floating-point grid (`2 ≤ β`, `1 ≤ p`). -/
theorem isRadixFloat_int_mul_zpow {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {M : ℤ} (k : ℤ)
    (hM : M.natAbs < β ^ p) : IsRadixFloat β p ((M : ℝ) * (β : ℝ) ^ k) := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  · exact isRadixFloat_int_mul_zpow_aux hβ hp (β ^ p - M.natAbs) k hM0 hM le_rfl

/-- Binary specialization of integer-multiple grid closure: for `1 ≤ p` and `|M| < 2 ^ p`,
`M * 2 ^ k` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_int_mul_zpow {p : ℕ} (hp : 1 ≤ p) {M : ℤ} (k : ℤ)
    (hM : M.natAbs < 2 ^ p) : IsBinaryFloat p ((M : ℝ) * (2 : ℝ) ^ k) := by
  rw [← isRadixFloat_two_iff_isBinaryFloat]
  exact isRadixFloat_int_mul_zpow le_rfl hp k (by simpa using hM)

/-- Monotonicity of radix-`β` floating-point grids in precision: for `2 ≤ β` and `2 ≤ p`, every
precision-`(p - 1)` float is also a precision-`p` float. -/
theorem isRadixFloat_of_pred {β p : ℕ} (hβ : 2 ≤ β) (hp : 2 ≤ p) {x : ℝ}
    (hx : IsRadixFloat β (p - 1) x) : IsRadixFloat β p x := by
  rcases hx with rfl | ⟨e, m, _, hhi, rfl⟩
  · exact isRadixFloat_zero β p
  · have hpow : β ^ (p - 1) ≤ β ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    exact isRadixFloat_int_mul_zpow hβ (by omega) (e + 1 - ((p - 1 : ℕ) : ℤ))
      (lt_of_lt_of_le hhi hpow)

/-- Monotonicity of binary floating-point grids in precision: for `2 ≤ p`, every precision-`(p - 1)`
binary float is also a precision-`p` binary float. -/
theorem isBinaryFloat_of_pred {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : IsBinaryFloat (p - 1) x) :
    IsBinaryFloat p x := by
  rw [← isRadixFloat_two_iff_isBinaryFloat] at hx ⊢
  exact isRadixFloat_of_pred le_rfl hp hx

private lemma isBinaryFloat_mul_zpow_two_iff (p : ℕ) (x : ℝ) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) ↔ IsBinaryFloat p x := by
  have hmp : ∀ {z : ℝ} (j : ℤ), IsBinaryFloat p z → IsBinaryFloat p (z * (2 : ℝ) ^ j) := by
    rintro z j hz
    rw [isBinaryFloat_iff] at hz ⊢
    rcases hz with rfl | ⟨e, m, hlo, hhi, rfl⟩
    · simp
    · refine Or.inr ⟨e + j, m, hlo, hhi, ?_⟩
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; ring
  refine ⟨fun h ↦ ?_, hmp k⟩
  have hback := hmp (-k) h
  rwa [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
    at hback

private lemma not_isBinaryFloat_of_odd_of_gt {p : ℕ} {n : ℤ}
    (hodd : ¬ (2 : ℤ) ∣ n) (hgt : (2 ^ p : ℤ) < n) : ¬ IsBinaryFloat p (n : ℝ) := by
  intro hn
  rw [isBinaryFloat_iff] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_trans (by positivity : (0 : ℤ) < 2 ^ p) hgt
  rcases hn with h0 | ⟨e, m, _, hhi, heq⟩
  · linarith
  · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hm_pos : 0 < m := by
      have hm_real : (0 : ℝ) < (m : ℝ) := by
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonpos_of_nonneg hle hu_pos.le]
      exact_mod_cast hm_real
    have hm_lt_n : (m : ℝ) < (n : ℝ) := by
      have h1 : (m.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hhi
      exact_mod_cast lt_trans (by rwa [Int.natAbs_of_nonneg hm_pos.le] at h1) hgt
    have hexp_pos : 0 < e + 1 - (p : ℤ) := by
      by_contra hnp; push Not at hnp
      have hle1 := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) hnp
      linarith [mul_le_mul_of_nonneg_left hle1 (show (0 : ℝ) ≤ (m : ℝ) by positivity)]
    set d : ℕ := (e + 1 - (p : ℤ) - 1).toNat
    have hd_eq : e + 1 - (p : ℤ) = ((d + 1 : ℕ) : ℤ) := by omega
    rw [hd_eq, zpow_natCast, pow_succ'] at heq
    have hint : n = 2 * (m * 2 ^ d) := by
      exact_mod_cast (show (n : ℝ) = ((2 * (m * 2 ^ d) : ℤ) : ℝ) by push_cast; linarith)
    exact hodd ⟨m * 2 ^ d, hint⟩

end GridClosure

/-! ### Sterbenz's lemma and sharpness witnesses -/

section Sterbenz

private lemma isRadixFloat_sub_of_sterbenz_ge {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsRadixFloat β p x) (hy : IsRadixFloat β p y) (hypos : 0 < y)
    (hyx : y ≤ x) (hhi : x ≤ 2 * y) : IsRadixFloat β p (x - y) := by
  have hxpos : 0 < x := lt_of_lt_of_le hypos hyx
  have hβ1 : (1 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 1 < β)
  have hβpos : (0 : ℝ) < (β : ℝ) := by linarith
  obtain ⟨mx, hmx_lo, hmx_hi, hx_eq⟩ := isRadixFloat_pos_rep hβ hp hx hxpos
  obtain ⟨my, hmy_lo, hmy_hi, hy_eq⟩ := isRadixFloat_pos_rep hβ hp hy hypos
  set ex : ℤ := radixBinadeExponent β x
  set ey : ℤ := radixBinadeExponent β y
  have hey_le_ex : ey ≤ ex := by
    have hlt : (β : ℝ) ^ ey < (β : ℝ) ^ (ex + 1) := calc
      (β : ℝ) ^ ey ≤ |y| := zpow_radixBinadeExponent_le_abs hβ hypos.ne'
      _ = y := abs_of_pos hypos
      _ ≤ x := hyx
      _ = |x| := (abs_of_pos hxpos).symm
      _ < (β : ℝ) ^ (ex + 1) := abs_lt_zpow_radixBinadeExponent_add_one hβ hxpos.ne'
    have hlt_exp : ey < ex + 1 := (zpow_lt_zpow_iff_right₀ hβ1).mp hlt
    omega
  have hex_le_ey1 : ex ≤ ey + 1 := by
    have hy_lt : y < (β : ℝ) ^ (ey + 1) := by
      simpa [abs_of_pos hypos] using abs_lt_zpow_radixBinadeExponent_add_one hβ hypos.ne'
    have h2leβ : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    have hlt : (β : ℝ) ^ ex < (β : ℝ) ^ (ey + 2) := calc
      (β : ℝ) ^ ex ≤ |x| := zpow_radixBinadeExponent_le_abs hβ hxpos.ne'
      _ = x := abs_of_pos hxpos
      _ ≤ 2 * y := hhi
      _ < 2 * (β : ℝ) ^ (ey + 1) := by linarith
      _ ≤ (β : ℝ) * (β : ℝ) ^ (ey + 1) :=
          mul_le_mul_of_nonneg_right h2leβ (zpow_pos hβpos _).le
      _ = (β : ℝ) ^ (ey + 2) := by
          rw [← zpow_one_add₀ hβpos.ne']; congr 1; ring
    have hlt_exp : ex < ey + 2 := (zpow_lt_zpow_iff_right₀ hβ1).mp hlt
    omega
  have huy_pos : (0 : ℝ) < (β : ℝ) ^ (ey + 1 - (p : ℤ)) := zpow_pos hβpos _
  rcases hey_le_ex.eq_or_lt with heq | hlt_e
  · have hex_ey : ex = ey := heq.symm
    have hsub : x - y = ((mx - my : ℤ) : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) := by
      rw [hx_eq, hy_eq, hex_ey]; push_cast; ring
    have hm_ge : my ≤ mx := by
      have hmul : (my : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) ≤
          (mx : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) := by
        rw [← hy_eq, ← hex_ey, ← hx_eq]; exact hyx
      exact_mod_cast le_of_mul_le_mul_right hmul huy_pos
    have hmy_pos : 0 < my := lt_of_lt_of_le (by positivity) hmy_lo
    have hnat : (mx - my).natAbs < β ^ p := by
      have h1 : ((mx - my).natAbs : ℤ) < (β ^ p : ℤ) := by
        rw [Int.natAbs_of_nonneg (by omega)]; omega
      exact_mod_cast h1
    rw [hsub]
    exact isRadixFloat_int_mul_zpow hβ hp (ey + 1 - (p : ℤ)) hnat
  · have hex_ey1 : ex = ey + 1 := by omega
    have hx_scaled : x = ((mx * (β : ℤ) : ℤ) : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) := by
      rw [hx_eq, hex_ey1, show ey + 1 + 1 - (p : ℤ) = 1 + (ey + 1 - (p : ℤ)) by ring,
        zpow_one_add₀ hβpos.ne']
      push_cast; ring
    have hsub : x - y = ((mx * (β : ℤ) - my : ℤ) : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) := by
      rw [hx_scaled, hy_eq]; push_cast; ring
    have hlo_m : my ≤ mx * (β : ℤ) := by
      have hmul : (my : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) ≤
          ((mx * (β : ℤ) : ℤ) : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) := by
        rw [← hy_eq, ← hx_scaled]; exact hyx
      exact_mod_cast le_of_mul_le_mul_right hmul huy_pos
    have hhi_m : mx * (β : ℤ) ≤ 2 * my := by
      have hmul : ((mx * (β : ℤ) : ℤ) : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) ≤
          ((2 * my : ℤ) : ℝ) * (β : ℝ) ^ (ey + 1 - (p : ℤ)) := by
        rw [← hx_scaled]; push_cast; linarith [hy_eq]
      exact_mod_cast le_of_mul_le_mul_right hmul huy_pos
    have hnat : (mx * (β : ℤ) - my).natAbs < β ^ p := by
      have h1 : ((mx * (β : ℤ) - my).natAbs : ℤ) < (β ^ p : ℤ) := by
        rw [Int.natAbs_of_nonneg (by omega)]; omega
      exact_mod_cast h1
    rw [hsub]
    exact isRadixFloat_int_mul_zpow hβ hp (ey + 1 - (p : ℤ)) hnat

/-- **Sterbenz's lemma** for arbitrary radix `2 ≤ β` and precision `1 ≤ p`: if `x` and `y` belong
to `IsRadixFloat β p` with `0 ≤ y` and `y / 2 ≤ x ≤ 2 * y`, then `x - y` belongs to
`IsRadixFloat β p` (is representable with zero rounding error). -/
theorem isRadixFloat_sub_of_sterbenz {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsRadixFloat β p x) (hy : IsRadixFloat β p y) (hy0 : 0 ≤ y)
    (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) : IsRadixFloat β p (x - y) := by
  rcases hy0.eq_or_lt with rfl | hypos
  · have hx0 : x = 0 := by linarith
    subst hx0; simp
  · rcases le_or_gt y x with hyx | hxy
    · exact isRadixFloat_sub_of_sterbenz_ge hβ hp hx hy hypos hyx hhi
    · have hxpos : 0 < x := by linarith
      have hrev : IsRadixFloat β p (y - x) :=
        isRadixFloat_sub_of_sterbenz_ge hβ hp hy hx hxpos hxy.le (by linarith)
      simpa using hrev.neg

/-- **Sterbenz's lemma** for binary precision-`p` floating-point arithmetic (`1 ≤ p`): if
`IsBinaryFloat p x`, `IsBinaryFloat p y`, `0 ≤ y`, and `y / 2 ≤ x ≤ 2 * y`, then
`IsBinaryFloat p (x - y)`. -/
theorem isBinaryFloat_sub_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hy0 : 0 ≤ y)
    (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) : IsBinaryFloat p (x - y) := by
  rw [← isRadixFloat_two_iff_isBinaryFloat] at hx hy ⊢
  exact isRadixFloat_sub_of_sterbenz le_rfl hp hx hy hy0 hlo hhi

/-- Symmetric binary **Sterbenz's lemma** (`1 ≤ p`): if `IsBinaryFloat p x`, `IsBinaryFloat p y`,
`0 ≤ x`, and `x / 2 ≤ y ≤ 2 * x`, then `IsBinaryFloat p (x - y)`. -/
theorem isBinaryFloat_sub_of_sterbenz' {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hx0 : 0 ≤ x)
    (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) : IsBinaryFloat p (x - y) :=
  isBinaryFloat_sub_of_sterbenz hp hx hy (by linarith) (by linarith) (by linarith)

/-- Under IEEE-754 round-to-nearest-even `rnBinade p` (`1 ≤ p`), subtraction `x - y` is exact
whenever `IsBinaryFloat p x`, `IsBinaryFloat p y`, `0 ≤ y`, and `y / 2 ≤ x ≤ 2 * y`. -/
theorem rnBinade_sub_eq_of_sterbenz {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hy0 : 0 ≤ y)
    (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) : rnBinade p (x - y) = x - y :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_sub_of_sterbenz hp hx hy hy0 hlo hhi)

/-- Symmetric `rnBinade p` **Sterbenz's lemma** (`1 ≤ p`): subtraction `x - y` is exact whenever
`IsBinaryFloat p x`, `IsBinaryFloat p y`, `0 ≤ x`, and `x / 2 ≤ y ≤ 2 * x`. -/
theorem rnBinade_sub_eq_of_sterbenz' {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y) (hx0 : 0 ≤ x)
    (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) : rnBinade p (x - y) = x - y :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_sub_of_sterbenz' hp hx hy hx0 hlo hhi)

/-- Non-vacuity witness for Sterbenz's lemma: for every precision `2 ≤ p`, there exist nonzero
distinct binary floats `x ≠ y` satisfying Sterbenz's hypotheses whose difference `x - y` drops into
a strictly lower binade while remaining exact in `IsBinaryFloat p`. -/
theorem exists_isBinaryFloat_sterbenz_nontrivial {p : ℕ} (hp : 2 ≤ p) :
    ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ IsBinaryFloat p x ∧ IsBinaryFloat p y ∧
      0 ≤ y ∧ y / 2 ≤ x ∧ x ≤ 2 * y ∧ IsBinaryFloat p (x - y) := by
  have hx : IsBinaryFloat p (3 / 2) := by
    have hpow : 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num : 0 < 2) hp
    rw [show (3 / 2 : ℝ) = ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (-1) (by omega)
  have hy : IsBinaryFloat p 1 := isBinaryFloat_one (by omega)
  exact ⟨3 / 2, 1, by norm_num, by norm_num, by norm_num, hx, hy, by norm_num, by norm_num,
    by norm_num, isBinaryFloat_sub_of_sterbenz (by omega) hx hy (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- Sharpness of the upper bound `x ≤ 2 * y` in Sterbenz's lemma: at precision `p = 3`,
`x = 7 / 2` and `y = 5 / 4` belong to `IsBinaryFloat 3` with `0 < y` and `2 * y < x`, yet
`x - y = 9 / 4` does not belong to `IsBinaryFloat 3`. -/
theorem exists_not_isBinaryFloat_sub_of_gt_two_mul :
    ∃ x y : ℝ, IsBinaryFloat 3 x ∧ IsBinaryFloat 3 y ∧ 0 < y ∧ 2 * y < x ∧
      ¬ IsBinaryFloat 3 (x - y) := by
  have hx : IsBinaryFloat 3 (7 / 2) := by
    rw [show (7 / 2 : ℝ) = ((7 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (-1) (by decide)
  have hy : IsBinaryFloat 3 (5 / 4) := by
    rw [show (5 / 4 : ℝ) = ((5 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (-2) (by decide)
  have hnot9 : ¬ IsBinaryFloat 3 ((9 : ℤ) : ℝ) :=
    not_isBinaryFloat_of_odd_of_gt (by omega) (by omega)
  have hnot : ¬ IsBinaryFloat 3 (7 / 2 - 5 / 4) := by
    rw [show (7 : ℝ) / 2 - 5 / 4 = ((9 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      isBinaryFloat_mul_zpow_two_iff]
    exact hnot9
  exact ⟨7 / 2, 5 / 4, hx, hy, by norm_num, by norm_num, hnot⟩

end Sterbenz

/-! ### Exact integer-shift subtraction and `[1, 4]` specialization -/

section ShiftSub

/-- **Exact integer-shift subtraction** (Borges, Lemma 1; radix-independent): for `2 ≤ β` and
`1 ≤ p`, if `IsRadixFloat β p x`, `k : ℕ` satisfies `(k : ℝ) ≤ x`, and `radixBinadeUlp β p x ≤ 1`,
then `x - (k : ℝ)` belongs to `IsRadixFloat β p`. -/
theorem isRadixFloat_sub_nat_of_ulp_le_one {β p : ℕ} (hβ : 2 ≤ β) (hp : 1 ≤ p) {x : ℝ}
    (hx : IsRadixFloat β p x) {k : ℕ} (hk : (k : ℝ) ≤ x) (hulp : radixBinadeUlp β p x ≤ 1) :
    IsRadixFloat β p (x - (k : ℝ)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hk0 : (k : ℝ) = 0 := le_antisymm hk (Nat.cast_nonneg k)
    rw [hk0, sub_zero]
    exact isRadixFloat_zero β p
  · have hxpos : 0 < x := lt_of_le_of_ne (le_trans (Nat.cast_nonneg k) hk) (Ne.symm hx0)
    have hβ1 : (1 : ℝ) < (β : ℝ) := by exact_mod_cast (by omega : 1 < β)
    have hβ0 : (β : ℝ) ≠ 0 := by linarith
    obtain ⟨m, hm_lo, hm_hi, hx_eq⟩ := isRadixFloat_pos_rep hβ hp hx hxpos
    set e : ℤ := radixBinadeExponent β x
    have he_nonpos : e + 1 - (p : ℤ) ≤ 0 := by
      rw [radixBinadeUlp_of_ne_zero β p hx0] at hulp
      exact (zpow_le_one_iff_right₀ hβ1).mp hulp
    set s : ℕ := (-(e + 1 - (p : ℤ))).toNat
    have hs_eq : e + 1 - (p : ℤ) = -(s : ℤ) := by omega
    have hu_pos : (0 : ℝ) < (β : ℝ) ^ (-(s : ℤ)) :=
      zpow_pos (by exact_mod_cast (by omega : 0 < β)) _
    set K : ℤ := ((k * β ^ s : ℕ) : ℤ)
    have hK_nn : 0 ≤ K := Nat.cast_nonneg _
    have hk_eq : (k : ℝ) = (K : ℝ) * (β : ℝ) ^ (-(s : ℤ)) := by
      dsimp [K]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hβ0, add_neg_cancel, zpow_zero, mul_one]
    have hx_s : x = (m : ℝ) * (β : ℝ) ^ (-(s : ℤ)) := by rw [← hs_eq]; exact hx_eq
    have hle_m : K ≤ m := by
      have hmul : (K : ℝ) * (β : ℝ) ^ (-(s : ℤ)) ≤ (m : ℝ) * (β : ℝ) ^ (-(s : ℤ)) := by
        rw [← hk_eq, ← hx_s]; exact hk
      exact_mod_cast le_of_mul_le_mul_right hmul hu_pos
    have hM_abs : (m - K).natAbs < β ^ p := by
      have h1 : ((m - K).natAbs : ℤ) < (β ^ p : ℤ) := by
        rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hle_m)]; linarith
      exact_mod_cast h1
    rw [show x - (k : ℝ) = ((m - K : ℤ) : ℝ) * (β : ℝ) ^ (-(s : ℤ)) by
      rw [hx_s, hk_eq]; push_cast; ring]
    exact isRadixFloat_int_mul_zpow hβ hp (-(s : ℤ)) hM_abs

/-- Binary specialization of integer-shift subtraction (Borges, Lemma 1): if `1 ≤ p`,
`IsBinaryFloat p x`, `(k : ℝ) ≤ x` for `k : ℕ`, and `binadeUlp p x ≤ 1`, then
`IsBinaryFloat p (x - (k : ℝ))`. -/
theorem isBinaryFloat_sub_nat_of_ulp_le_one {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) {k : ℕ} (hk : (k : ℝ) ≤ x) (hulp : binadeUlp p x ≤ 1) :
    IsBinaryFloat p (x - (k : ℝ)) := by
  rw [← isRadixFloat_two_iff_isBinaryFloat] at hx ⊢
  rw [← radixBinadeUlp_two_eq] at hulp
  exact isRadixFloat_sub_nat_of_ulp_le_one le_rfl hp hx hk hulp

/-- Under IEEE-754 round-to-nearest-even `rnBinade p` (`1 ≤ p`), subtracting a natural number
`k ≤ x` from a binary float `x` with `binadeUlp p x ≤ 1` is exact. -/
theorem rnBinade_sub_nat_eq_of_ulp_le_one {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) {k : ℕ} (hk : (k : ℝ) ≤ x) (hulp : binadeUlp p x ≤ 1) :
    rnBinade p (x - (k : ℝ)) = x - (k : ℝ) :=
  rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_sub_nat_of_ulp_le_one hp hx hk hulp)

/-- Exactness of `x - 1` on `[1, 4]`: for `2 ≤ p`, if `IsBinaryFloat p x` and `1 ≤ x ≤ 4`, then
`IsBinaryFloat p (x - 1)`. -/
theorem isBinaryFloat_sub_one_of_mem_Icc {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hlo : 1 ≤ x) (hhi : x ≤ 4) : IsBinaryFloat p (x - 1) := by
  rcases hhi.eq_or_lt with rfl | hlt4
  · have hpow : 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num : 0 < 2) hp
    rw [show ((4 : ℝ) - 1) = ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) 0 (by omega)
  · have hxpos : 0 < x := by linarith
    have hexp_le : binadeExponent x ≤ 1 := by
      have hlt_pow : (2 : ℝ) ^ binadeExponent x < (2 : ℝ) ^ (2 : ℤ) := calc
        (2 : ℝ) ^ binadeExponent x ≤ |x| := zpow_binadeExponent_le_abs hxpos.ne'
        _ = x := abs_of_pos hxpos
        _ < 4 := hlt4
        _ = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      have hlt2 : binadeExponent x < 2 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
      omega
    have hulp : binadeUlp p x ≤ 1 := by
      rw [binadeUlp_of_ne_zero p hxpos.ne']
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    simpa using isBinaryFloat_sub_nat_of_ulp_le_one (by omega) hx (k := 1) (by norm_num; exact hlo)
      hulp

/-- Under `rnBinade p` (`2 ≤ p`), `x - 1` is computed without rounding error for every binary float
`x ∈ [1, 4]`. -/
theorem rnBinade_sub_one_eq_of_mem_Icc {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hlo : 1 ≤ x) (hhi : x ≤ 4) : rnBinade p (x - 1) = x - 1 :=
  rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_sub_one_of_mem_Icc hp hx hlo hhi)

/-- Sharpness of `binadeUlp p x ≤ 1` in integer-shift subtraction: at precision `p = 3`,
`x = 12` and `k = 1` satisfy `IsBinaryFloat 3 x` and `(k : ℝ) ≤ x` with `1 < binadeUlp 3 x`, yet
`x - (k : ℝ) = 11` does not belong to `IsBinaryFloat 3`. -/
theorem exists_not_isBinaryFloat_sub_nat_of_one_lt_ulp :
    ∃ (x : ℝ) (k : ℕ), IsBinaryFloat 3 x ∧ (k : ℝ) ≤ x ∧ 1 < binadeUlp 3 x ∧
      ¬ IsBinaryFloat 3 (x - (k : ℝ)) := by
  have hx : IsBinaryFloat 3 12 := by
    rw [show (12 : ℝ) = ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (2 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) 2 (by decide)
  have hexp12 : binadeExponent 12 = 3 := by
    rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  have hulp12 : 1 < binadeUlp 3 12 := by
    rw [binadeUlp_of_ne_zero 3 (by norm_num), hexp12]; norm_num
  have hnot11 : ¬ IsBinaryFloat 3 (12 - ((1 : ℕ) : ℝ)) := by
    rw [show (12 : ℝ) - ((1 : ℕ) : ℝ) = ((11 : ℤ) : ℝ) by norm_num]
    exact not_isBinaryFloat_of_odd_of_gt (by omega) (by omega)
  exact ⟨12, 1, hx, by norm_num, hulp12, hnot11⟩

/-- Sharpness of `(k : ℝ) ≤ x` in integer-shift subtraction: at precision `p = 3`, `x = 5 / 16`
and `k = 1` satisfy `IsBinaryFloat 3 x` and `binadeUlp 3 x ≤ 1` with `x < (k : ℝ)`, yet
`x - (k : ℝ) = -11 / 16` does not belong to `IsBinaryFloat 3`. -/
theorem exists_not_isBinaryFloat_sub_nat_of_lt :
    ∃ (x : ℝ) (k : ℕ), IsBinaryFloat 3 x ∧ binadeUlp 3 x ≤ 1 ∧ x < (k : ℝ) ∧
      ¬ IsBinaryFloat 3 (x - (k : ℝ)) := by
  have hx : IsBinaryFloat 3 (5 / 16) := by
    rw [show (5 / 16 : ℝ) = ((5 : ℤ) : ℝ) * (2 : ℝ) ^ (-4 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (-4) (by decide)
  have hexp : binadeExponent (5 / 16) = -2 := by
    rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  have hulp : binadeUlp 3 (5 / 16) ≤ 1 := by
    rw [binadeUlp_of_ne_zero 3 (by norm_num), hexp]; norm_num
  have hnot : ¬ IsBinaryFloat 3 (5 / 16 - ((1 : ℕ) : ℝ)) := by
    rw [show (5 : ℝ) / 16 - ((1 : ℕ) : ℝ) = -(((11 : ℤ) : ℝ) * (2 : ℝ) ^ (-4 : ℤ)) by norm_num,
      isBinaryFloat_neg_iff, isBinaryFloat_mul_zpow_two_iff]
    exact not_isBinaryFloat_of_odd_of_gt (by omega) (by omega)
  exact ⟨5 / 16, 1, hx, hulp, by norm_num, hnot⟩

end ShiftSub

/-! ### Significance-masking (last-bit zeroing) exactness -/

section SignificanceMasking

/-- **Significance-masking addition lemma**: for `2 ≤ p`, if `c` belongs to the reduced-precision
grid `IsBinaryFloat (p - 1)` (i.e. its trailing bit in precision `p` is zero) and
`1 / 2 ≤ |c| ≤ 2`, then `1 + |c|` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_one_add_abs_of_pred {p : ℕ} (hp : 2 ≤ p) {c : ℝ}
    (hc : IsBinaryFloat (p - 1) c) (hlo : 1 / 2 ≤ |c|) (hhi : |c| ≤ 2) :
    IsBinaryFloat p (1 + |c|) := by
  rcases hhi.eq_or_lt with heq2 | hlt2
  · rw [heq2, show ((1 : ℝ) + 2) = ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) by norm_num]
    have hpow : 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num : 0 < 2) hp
    exact isBinaryFloat_int_mul_zpow (by omega) 0 (by omega)
  · have hc_abs_pos : 0 < |c| := by linarith
    have hc_rad : IsRadixFloat 2 (p - 1) |c| :=
      ((isRadixFloat_two_iff_isBinaryFloat (p - 1) c).mpr hc).abs
    obtain ⟨m, hm_lo, hm_hi, hc_eq⟩ :=
      isRadixFloat_pos_rep le_rfl (by omega : 1 ≤ p - 1) hc_rad hc_abs_pos
    have hm_hi' : m < (2 : ℤ) ^ (p - 1) := by simpa using hm_hi
    rw [radixBinadeExponent_two_eq, binadeExponent_abs] at hc_eq
    set e : ℤ := binadeExponent c
    have he_ge : -1 ≤ e := by
      have hlt_pow : (2 : ℝ) ^ (-1 : ℤ) < (2 : ℝ) ^ (e + 1) := calc
        (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        _ ≤ |c| := hlo
        _ < (2 : ℝ) ^ (e + 1) := abs_lt_zpow_binadeExponent_add_one (abs_pos.mp hc_abs_pos)
      have hlt_e := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
      omega
    have he_le : e ≤ 0 := by
      have hlt_pow : (2 : ℝ) ^ e < (2 : ℝ) ^ (1 : ℤ) := calc
        (2 : ℝ) ^ e ≤ |c| := zpow_binadeExponent_le_abs (abs_pos.mp hc_abs_pos)
        _ < 2 := hlt2
        _ = (2 : ℝ) ^ (1 : ℤ) := by norm_num
      have hlt_e := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
      omega
    have hpow_split : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
      exact_mod_cast (show 2 ^ p = 2 * 2 ^ (p - 1) by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ'])
    have hm_nn : 0 ≤ m := le_trans (by positivity) hm_lo
    rcases (show e = -1 ∨ e = 0 by omega) with he_neg1 | he_zero
    · have hexp_simp : e + 1 - ((p - 1 : ℕ) : ℤ) = 1 - (p : ℤ) := by omega
      have h1_eq : (1 : ℝ) = ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) := by
        push_cast
        simpa using (beta_pow_pred_mul_zpow (β := 2) le_rfl (by omega : 1 ≤ p) 0).symm
      rw [show 1 + |c| = ((2 ^ (p - 1) + m : ℤ) : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) by
        rw [h1_eq, hc_eq, hexp_simp]; push_cast [Nat.cast_ofNat]; ring]
      refine isBinaryFloat_int_mul_zpow (by omega) (1 - (p : ℤ)) ?_
      exact_mod_cast (show (((2 : ℤ) ^ (p - 1) + m).natAbs : ℤ) < (2 : ℤ) ^ p by
        rw [Int.natAbs_of_nonneg (by positivity)]; linarith)
    · have hexp_simp : e + 1 - ((p - 1 : ℕ) : ℤ) = 2 - (p : ℤ) := by omega
      have h1_eq : (1 : ℝ) = ((2 ^ (p - 2) : ℤ) : ℝ) * (2 : ℝ) ^ (2 - (p : ℤ)) := by
        have hpred := beta_pow_pred_mul_zpow (β := 2) le_rfl (p := p - 1) (by omega) 0
        rw [show p - 1 - 1 = p - 2 by omega, show (0 : ℤ) + 1 - ((p - 1 : ℕ) : ℤ) = 2 - (p : ℤ) by
          omega] at hpred
        push_cast; exact (by simpa using hpred.symm)
      have hp2_le : (2 : ℤ) ^ (p - 2) ≤ (2 : ℤ) ^ (p - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : p - 2 ≤ p - 1)
      rw [show 1 + |c| = ((2 ^ (p - 2) + m : ℤ) : ℝ) * (2 : ℝ) ^ (2 - (p : ℤ)) by
        rw [h1_eq, hc_eq, hexp_simp]; push_cast [Nat.cast_ofNat]; ring]
      refine isBinaryFloat_int_mul_zpow (by omega) (2 - (p : ℤ)) ?_
      exact_mod_cast (show (((2 : ℤ) ^ (p - 2) + m).natAbs : ℤ) < (2 : ℤ) ^ p by
        rw [Int.natAbs_of_nonneg (by positivity)]; linarith)

/-- **Significance-masking subtraction lemma**: for `2 ≤ p`, if `IsBinaryFloat (p - 1) c` and
`1 / 2 ≤ |c| ≤ 2`, then `1 - |c|` belongs to `IsBinaryFloat p`. -/
theorem isBinaryFloat_one_sub_abs_of_pred {p : ℕ} (hp : 2 ≤ p) {c : ℝ}
    (hc : IsBinaryFloat (p - 1) c) (hlo : 1 / 2 ≤ |c|) (hhi : |c| ≤ 2) :
    IsBinaryFloat p (1 - |c|) := by
  have hc_abs : IsBinaryFloat p |c| := by
    rw [← isRadixFloat_two_iff_isBinaryFloat]
    exact ((isRadixFloat_two_iff_isBinaryFloat p c).mpr (isBinaryFloat_of_pred hp hc)).abs
  exact isBinaryFloat_sub_of_sterbenz' (by omega) (isBinaryFloat_one (by omega)) hc_abs
    (by norm_num) (by linarith) (by linarith)

/-- Under IEEE-754 round-to-nearest-even `rnBinade p` (`2 ≤ p`), `1 + |c|` is exact whenever
`IsBinaryFloat (p - 1) c` and `1 / 2 ≤ |c| ≤ 2`. -/
theorem rnBinade_one_add_abs_eq_of_pred {p : ℕ} (hp : 2 ≤ p) {c : ℝ}
    (hc : IsBinaryFloat (p - 1) c) (hlo : 1 / 2 ≤ |c|) (hhi : |c| ≤ 2) :
    rnBinade p (1 + |c|) = 1 + |c| :=
  rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_one_add_abs_of_pred hp hc hlo hhi)

/-- Under IEEE-754 round-to-nearest-even `rnBinade p` (`2 ≤ p`), `1 - |c|` is exact whenever
`IsBinaryFloat (p - 1) c` and `1 / 2 ≤ |c| ≤ 2`. -/
theorem rnBinade_one_sub_abs_eq_of_pred {p : ℕ} (hp : 2 ≤ p) {c : ℝ}
    (hc : IsBinaryFloat (p - 1) c) (hlo : 1 / 2 ≤ |c|) (hhi : |c| ≤ 2) :
    rnBinade p (1 - |c|) = 1 - |c| :=
  rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_one_sub_abs_of_pred hp hc hlo hhi)

/-- Sharpness of the reduced-precision hypothesis `IsBinaryFloat (p - 1) c` in
`isBinaryFloat_one_add_abs_of_pred`: at precision `p = 3`, `c = 5 / 4` belongs to full-precision
`IsBinaryFloat 3` with `1 / 2 ≤ |c| ≤ 2`, yet `1 + |c| = 9 / 4` does not belong to
`IsBinaryFloat 3`. -/
theorem exists_isBinaryFloat_one_add_not_isBinaryFloat :
    ∃ c : ℝ, IsBinaryFloat 3 c ∧ 1 / 2 ≤ |c| ∧ |c| ≤ 2 ∧
      ¬ IsBinaryFloat 3 (1 + |c|) := by
  have hc : IsBinaryFloat 3 (5 / 4) := by
    rw [show (5 / 4 : ℝ) = ((5 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (-2) (by decide)
  have hnot : ¬ IsBinaryFloat 3 (1 + |(5 / 4 : ℝ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      show (1 : ℝ) + 5 / 4 = ((9 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      isBinaryFloat_mul_zpow_two_iff]
    exact not_isBinaryFloat_of_odd_of_gt (by omega) (by omega)
  exact ⟨5 / 4, hc, by norm_num, by norm_num, hnot⟩

end SignificanceMasking

end FloatingPoint
