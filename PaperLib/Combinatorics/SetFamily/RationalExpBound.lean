module

public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Cross-Multiplied Rational Exponential and Logarithm Certificates

This module provides computable unnormalized integer-denominator rational arithmetic
(`SetFamily.Qp`) and certified `{2, 3, 5}`-smooth logarithm/exponential interval bounds for
machine-checked real inequalities via kernel `decide`:

1. **Cross-multiplied `Qp := ℤ × ℕ` arithmetic (`SetFamily.qAdd`, `SetFamily.qSub`,
   `SetFamily.qNeg`, `SetFamily.qMul`, `SetFamily.qDiv`, `SetFamily.qLe`, `SetFamily.qLt`,
   `SetFamily.qPow`, `SetFamily.qZPow`, `SetFamily.qSmooth`)**: exact rational operations avoiding
   `Int.gcd` overhead in kernel reduction, paired with real interpretation `SetFamily.qToReal` and
   soundness lemmas.
2. **Smooth logarithm, exponential, and Taylor certificates (`SetFamily.qSmoothLogLo`,
   `SetFamily.qSmoothLogHi`, `SetFamily.qExpLb10`, `SetFamily.qExpUb6`, `SetFamily.qExpRatUb`,
   `SetFamily.qPoly3g`)**: 6-digit certified bounds for `Real.log 2`, `Real.log 3`, `Real.log 5`,
   `Real.log 11`, and Kullback–Leibler constants at `7 / 8` and `9 / 10`, plus tangent-line and
   Horner Taylor bounds for `Real.log` and `Real.exp`.
3. **Smooth interval partition checker (`SetFamily.coversInterval`)**: recursive covering predicate
   certifying that a list of `{2, 3, 5}`-smooth intervals covers `[lo, hi]`.

## Main declarations

- `SetFamily.Qp`, `SetFamily.SmoothInterval`, `SetFamily.qToReal`, `SetFamily.qAdd`,
  `SetFamily.qSub`, `SetFamily.qNeg`, `SetFamily.qMul`, `SetFamily.qDiv`, `SetFamily.qLe`,
  `SetFamily.qLt`, `SetFamily.qPow`, `SetFamily.qZPow`, `SetFamily.qSmooth`,
  `SetFamily.qSmoothLogLo`, `SetFamily.qSmoothLogHi`, `SetFamily.qExpStep`, `SetFamily.qExpLb10`,
  `SetFamily.qExpUb6`, `SetFamily.qExpRatUb`, `SetFamily.qPoly3g`, `SetFamily.coversInterval`.
- `SetFamily.log_eleven_bounds`, `SetFamily.c1_kl_lower`, `SetFamily.c1_kl_lower'`,
  `SetFamily.c2_kl_lower`, `SetFamily.log_le_log_add_div_sub_one`, `SetFamily.exp_neg_le_inv_sum`,
  `SetFamily.coversInterval_sound`, `SetFamily.qExpRatUb_sound`, `SetFamily.qPoly3g_toReal`.

## References

* Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou, *Piercing Independent Sets in Graphs without
  Large Induced Matching*, arXiv:2403.19737 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace SetFamily

open Finset

/-! ### 1. Analytic Constants and Elementary Log/Exp Bounds -/

section AnalyticConstants

/-- Certified 6-digit lower and upper bounds for `Real.log 11`. -/
theorem log_eleven_bounds :
    (2397894 / 10 ^ 6 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (2397897 / 10 ^ 6 : ℝ) := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := (1 / 11 : ℝ))
    (by norm_num : |(1 / 11 : ℝ)| < 1) 5
  have h10 : Real.log (1 - (1 / 11 : ℝ)) = Real.log 2 + Real.log 5 - Real.log 11 := by
    rw [show (1 - (1 / 11 : ℝ)) = (10 : ℝ) / 11 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_ten_eq]
  rw [h10] at hz
  norm_num [sum_range_succ] at hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  constructor <;> linarith

/-- Kullback–Leibler divergence lower bound at `θ = 7 / 8`. -/
theorem c1_kl_lower :
    (8159 / 10 ^ 6 : ℝ) ≤ (7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8 := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ))
    (by norm_num : |(1 / 8 : ℝ)| < 1) 6
  rw [show (1 - (1 / 8 : ℝ)) = (7 / 8 : ℝ) by norm_num] at hz
  norm_num [sum_range_succ] at hz
  linarith [(abs_le.mp hz).1]

/-- Scaled KL lower bound at `θ = 7 / 8` in `1 / 20000` units. -/
theorem c1_kl_lower' :
    (163 / 20000 : ℝ) ≤ (7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8 :=
  (by norm_num : (163 / 20000 : ℝ) ≤ 8159 / 10 ^ 6).trans c1_kl_lower

/-- Kullback–Leibler divergence lower bound at `θ = 9 / 10`. -/
theorem c2_kl_lower :
    (5175 / 10 ^ 6 : ℝ) ≤ (9 / 10 : ℝ) * Real.log (9 / 10) + 1 - 9 / 10 := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := (1 / 10 : ℝ))
    (by norm_num : |(1 / 10 : ℝ)| < 1) 6
  rw [show (1 - (1 / 10 : ℝ)) = (9 / 10 : ℝ) by norm_num] at hz
  norm_num [sum_range_succ] at hz
  linarith [(abs_le.mp hz).1]

/-- Tangent-line upper bound for `Real.log x` at any positive point `u`. -/
theorem log_le_log_add_div_sub_one {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    Real.log x ≤ Real.log u + x / u - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hu)
  rw [Real.log_div hx.ne' hu.ne'] at h
  linarith

/-- Reciprocal Taylor upper bound for `Real.exp (-x)` at `x ≥ 0`. -/
theorem exp_neg_le_inv_sum {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-x) ≤ (∑ i ∈ range (n + 1), x ^ i / (i ! : ℝ))⁻¹ := by
  have hsum : 1 ≤ ∑ i ∈ range (n + 1), x ^ i / (i ! : ℝ) := by
    rw [sum_range_succ', Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
    have hnn : 0 ≤ ∑ j ∈ range n, x ^ (j + 1) / ((j + 1)! : ℝ) :=
      sum_nonneg fun j _ ↦ by positivity
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (Real.sum_le_exp_of_nonneg hx (n + 1))

end AnalyticConstants

/-! ### 2. Unnormalized `Qp` Arithmetic and Soundness -/

section QpArithmetic

/-- Unnormalized rational pair `(num, den) : ℤ × ℕ` for fast kernel `decide` evaluation. -/
abbrev Qp := ℤ × ℕ

/-- Tuple encoding `[2^a₁ 3^b₁ 5^c₁, 2^a₂ 3^b₂ 5^c₂]` and tangent point `2^a₃ 3^b₃ 5^c₃`. -/
abbrev SmoothInterval := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- Real interpretation `(x.1 : ℝ) / (x.2 : ℝ)` of a `Qp` pair. -/
noncomputable def qToReal (x : Qp) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

/-- Evaluates `qToReal` on an explicit pair `(a, b)`. -/
@[simp]
theorem qToReal_mk (a : ℤ) (b : ℕ) : qToReal (a, b) = (a : ℝ) / (b : ℝ) := rfl

/-- Cross-multiplied addition on `Qp`. -/
def qAdd (x y : Qp) : Qp := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

/-- Cross-multiplied subtraction on `Qp`. -/
def qSub (x y : Qp) : Qp := (x.1 * y.2 - y.1 * x.2, x.2 * y.2)

/-- Sign negation on `Qp`. -/
def qNeg (x : Qp) : Qp := (-x.1, x.2)

/-- Product of `Qp` pairs. -/
def qMul (x y : Qp) : Qp := (x.1 * y.1, x.2 * y.2)

/-- Division on `Qp` preserving nonnegative denominators. -/
def qDiv (x y : Qp) : Qp :=
  if 0 ≤ y.1 then (x.1 * y.2, x.2 * y.1.toNat) else (-x.1 * y.2, x.2 * (-y.1).toNat)

/-- Cross-multiplied `≤` test on `Qp` (for positive denominators). -/
def qLe (x y : Qp) : Bool := decide (x.1 * y.2 ≤ y.1 * x.2)

/-- Cross-multiplied `<` test on `Qp` (for positive denominators). -/
def qLt (x y : Qp) : Bool := decide (x.1 * y.2 < y.1 * x.2)

/-- Natural-number power on `Qp`. -/
def qPow (x : Qp) (n : ℕ) : Qp := (x.1 ^ n, x.2 ^ n)

/-- Integer power `(b : ℚ) ^ p` on `Qp`. -/
def qZPow (b : ℕ) (p : ℤ) : Qp :=
  if 0 ≤ p then (Int.ofNat (b ^ p.toNat), 1) else (1, b ^ (-p).toNat)

/-- Exact `{2, 3, 5}`-smooth value `2^p₂ * 3^p₃ * 5^p₅` in `Qp`. -/
def qSmooth (p2 p3 p5 : ℤ) : Qp := qMul (qMul (qZPow 2 p2) (qZPow 3 p3)) (qZPow 5 p5)

/-- Certified 6-digit lower bound for `Real.log (2^p₂ * 3^p₃ * 5^p₅)` in `Qp`. -/
def qSmoothLogLo (p2 p3 p5 : ℤ) : Qp :=
  ((if 0 ≤ p2 then p2 * 693147 else p2 * 693148) +
   (if 0 ≤ p3 then p3 * 1098612 else p3 * 1098613) +
   (if 0 ≤ p5 then p5 * 1609437 else p5 * 1609438), 1000000)

/-- Certified 6-digit upper bound for `Real.log (2^p₂ * 3^p₃ * 5^p₅)` in `Qp`. -/
def qSmoothLogHi (p2 p3 p5 : ℤ) : Qp :=
  ((if 0 ≤ p2 then p2 * 693148 else p2 * 693147) +
   (if 0 ≤ p3 then p3 * 1098613 else p3 * 1098612) +
   (if 0 ≤ p5 then p5 * 1609438 else p5 * 1609437), 1000000)

/-- Single Horner step `1 + u * acc / d` in `Qp`. -/
def qExpStep (u : Qp) (d : ℕ) (acc : Qp) : Qp :=
  qAdd (1, 1) (qDiv (qMul u acc) (Int.ofNat d, 1))

/-- Degree-9 Horner Taylor partial sum lower bound for `Real.exp u` (`u ≥ 0`). -/
def qExpLb10 (u : Qp) : Qp :=
  qExpStep u 1 (qExpStep u 2 (qExpStep u 3 (qExpStep u 4 (qExpStep u 5
    (qExpStep u 6 (qExpStep u 7 (qExpStep u 8 (qExpStep u 9 (1, 1)))))))))

/-- Degree-6 Taylor upper bound for `Real.exp u` valid on `[0, 1]`. -/
def qExpUb6 (u : Qp) : Qp :=
  qAdd (qExpStep u 1 (qExpStep u 2 (qExpStep u 3 (qExpStep u 4 (qExpStep u 5 (1, 1))))))
    (qMul (qPow u 6) (7, 4320))

/-- Certified rational upper bound for `Real.exp (qToReal q)` valid for `q ≤ 1`. -/
def qExpRatUb (q : Qp) : Qp :=
  if qLe q (0, 1) then qDiv (1, 1) (qExpLb10 (qNeg q)) else qExpUb6 q

/-- Cubic polynomial `1 + x / 2 + x^2 / 3 + x^3 / 4` in `Qp`. -/
def qPoly3g (x : Qp) : Qp :=
  qAdd (qAdd (1, 1) (qDiv x (2, 1))) (qAdd (qDiv (qPow x 2) (3, 1)) (qDiv (qPow x 3) (4, 1)))

/-- Second coordinate of `qNeg x`. -/
@[simp]
theorem qNeg_snd (x : Qp) : (qNeg x).2 = x.2 := rfl

/-- Second coordinate of `qAdd x y`. -/
@[simp]
theorem qAdd_snd (x y : Qp) : (qAdd x y).2 = x.2 * y.2 := rfl

/-- Second coordinate of `qMul x y`. -/
@[simp]
theorem qMul_snd (x y : Qp) : (qMul x y).2 = x.2 * y.2 := rfl

/-- Positivity of the numerator of `qMul x y` when both factors have positive numerator. -/
theorem qMul_fst_pos {x y : Qp} (hx : 0 < x.1) (hy : 0 < y.1) : 0 < (qMul x y).1 :=
  Int.mul_pos hx hy

/-- Positivity of the numerator of `x` from `0 < x.2` and `0 < qToReal x`. -/
theorem qInt_pos {x : Qp} (hx2 : 0 < x.2) (hx : 0 < qToReal x) : 0 < x.1 := by
  dsimp [qToReal] at hx
  exact Int.cast_pos.mp ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hx2)).mp hx)

/-- Soundness of `qAdd`. -/
theorem qAdd_toReal (x y : Qp) (hx : 0 < x.2) (hy : 0 < y.2) :
    qToReal (qAdd x y) = qToReal x + qToReal y ∧ 0 < (qAdd x y).2 := by
  refine ⟨?_, Nat.mul_pos hx hy⟩
  dsimp [qAdd, qToReal]; push_cast; field_simp

/-- Soundness of `qSub`. -/
theorem qSub_toReal (x y : Qp) (hx : 0 < x.2) (hy : 0 < y.2) :
    qToReal (qSub x y) = qToReal x - qToReal y ∧ 0 < (qSub x y).2 := by
  refine ⟨?_, Nat.mul_pos hx hy⟩
  dsimp [qSub, qToReal]; push_cast; field_simp

/-- Soundness of `qNeg`. -/
theorem qNeg_toReal (x : Qp) :
    qToReal (qNeg x) = -qToReal x ∧ (qNeg x).2 = x.2 :=
  ⟨by dsimp [qNeg, qToReal]; push_cast; ring, rfl⟩

/-- Soundness of `qMul`. -/
theorem qMul_toReal (x y : Qp) (hx : 0 < x.2) (hy : 0 < y.2) :
    qToReal (qMul x y) = qToReal x * qToReal y ∧ 0 < (qMul x y).2 := by
  refine ⟨?_, Nat.mul_pos hx hy⟩
  dsimp [qMul, qToReal]; push_cast; ring

/-- Soundness of `qDiv`. -/
theorem qDiv_toReal (x y : Qp) (hx : 0 < x.2) (hy : 0 < y.2) (hy1 : y.1 ≠ 0) :
    qToReal (qDiv x y) = qToReal x / qToReal y ∧ 0 < (qDiv x y).2 := by
  dsimp [qDiv, qToReal]
  split_ifs with h
  · have hpos : 0 < y.1.toNat := by omega
    refine ⟨?_, Nat.mul_pos hx hpos⟩
    have hcast : (y.1.toNat : ℝ) = (y.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    push_cast; rw [hcast]; field_simp
  · have hpos : 0 < (-y.1).toNat := by omega
    refine ⟨?_, Nat.mul_pos hx hpos⟩
    have hcast : ((-y.1).toNat : ℝ) = -(y.1 : ℝ) := by
      have : ((-y.1).toNat : ℤ) = -y.1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    push_cast; rw [hcast]; field_simp

/-- Soundness of `qPow`. -/
theorem qPow_toReal (x : Qp) (n : ℕ) (hx : 0 < x.2) :
    qToReal (qPow x n) = qToReal x ^ n ∧ 0 < (qPow x n).2 := by
  refine ⟨?_, pow_pos hx n⟩
  dsimp [qPow, qToReal]; push_cast; rw [div_pow]

/-- Soundness of `qLe`. -/
theorem qLe_sound {x y : Qp} (hx : 0 < x.2) (hy : 0 < y.2) (h : qLe x y = true) :
    qToReal x ≤ qToReal y := by
  dsimp [qLe] at h; rw [decide_eq_true_eq] at h
  dsimp [qToReal]; rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast h

/-- Soundness of `qLt`. -/
theorem qLt_sound {x y : Qp} (hx : 0 < x.2) (hy : 0 < y.2) (h : qLt x y = true) :
    qToReal x < qToReal y := by
  dsimp [qLt] at h; rw [decide_eq_true_eq] at h
  dsimp [qToReal]; rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast h

/-- Soundness of `qZPow`. -/
theorem qZPow_toReal (b : ℕ) (hb : 0 < b) (p : ℤ) :
    qToReal (qZPow b p) = (b : ℝ) ^ p ∧ 0 < (qZPow b p).2 ∧ 0 < (qZPow b p).1 := by
  dsimp [qZPow]
  split_ifs with hp
  · refine ⟨?_, Nat.one_pos, ?_⟩
    · dsimp [qToReal]; push_cast
      rw [div_one, ← zpow_natCast, Int.toNat_of_nonneg hp]
    · dsimp only; exact_mod_cast pow_pos hb p.toNat
  · refine ⟨?_, pow_pos hb _, by dsimp only; exact Int.zero_lt_one⟩
    dsimp [qToReal]; push_cast
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega

/-- Evaluation and positivity of `qSmooth`. -/
theorem qSmooth_pos (p2 p3 p5 : ℤ) :
    qToReal (qSmooth p2 p3 p5) = (2 : ℝ) ^ p2 * (3 : ℝ) ^ p3 * (5 : ℝ) ^ p5 ∧
      0 < (qSmooth p2 p3 p5).2 ∧ 0 < (qSmooth p2 p3 p5).1 := by
  obtain ⟨h2r, h2d, h2n⟩ := qZPow_toReal 2 (by decide) p2
  obtain ⟨h3r, h3d, h3n⟩ := qZPow_toReal 3 (by decide) p3
  obtain ⟨h5r, h5d, h5n⟩ := qZPow_toReal 5 (by decide) p5
  obtain ⟨h1r, h1d⟩ := qMul_toReal _ _ h2d h3d
  obtain ⟨hfr, hfd⟩ := qMul_toReal _ _ h1d h5d
  refine ⟨?_, hfd, ?_⟩
  · rw [qSmooth, hfr, h1r, h2r, h3r, h5r]; push_cast; rfl
  · dsimp [qSmooth, qMul]; exact Int.mul_pos (Int.mul_pos h2n h3n) h5n

/-- Positivity of `qToReal (qSmooth p2 p3 p5)`. -/
theorem qSmooth_real_pos (p2 p3 p5 : ℤ) : 0 < qToReal (qSmooth p2 p3 p5) := by
  rw [(qSmooth_pos p2 p3 p5).1]; positivity

private lemma smooth_log_bounds_aux (p2 p3 p5 : ℤ) :
    (qToReal (qSmoothLogLo p2 p3 p5) ≤ Real.log (qToReal (qSmooth p2 p3 p5)) ∧
      0 < (qSmoothLogLo p2 p3 p5).2) ∧
    (Real.log (qToReal (qSmooth p2 p3 p5)) ≤ qToReal (qSmoothLogHi p2 p3 p5) ∧
      0 < (qSmoothLogHi p2 p3 p5).2) := by
  rw [(qSmooth_pos p2 p3 p5).1, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have hlo : ∀ (p lo hi : ℤ) (v : ℝ),
      (lo : ℝ) / 1000000 ≤ Real.log v → Real.log v ≤ (hi : ℝ) / 1000000 →
      (if 0 ≤ p then (p : ℝ) * lo else (p : ℝ) * hi) / 1000000 ≤ (p : ℝ) * Real.log v := by
    intro p lo hi v ha hb
    split_ifs with hp
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ha (by exact_mod_cast hp)
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hb (by exact_mod_cast (not_le.mp hp).le)
  have hhi : ∀ (p lo hi : ℤ) (v : ℝ),
      (lo : ℝ) / 1000000 ≤ Real.log v → Real.log v ≤ (hi : ℝ) / 1000000 →
      (p : ℝ) * Real.log v ≤ (if 0 ≤ p then (p : ℝ) * hi else (p : ℝ) * lo) / 1000000 := by
    intro p lo hi v ha hb
    split_ifs with hp
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb (by exact_mod_cast hp)
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left ha (by exact_mod_cast (not_le.mp hp).le)
  have h2a : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2b : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
  have h3a : (1098612 : ℝ) / 1000000 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h3b : Real.log 3 ≤ (1098613 : ℝ) / 1000000 := by linarith [Real.log_three_lt_d9]
  have h5a : (1609437 : ℝ) / 1000000 ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have h5b : Real.log 5 ≤ (1609438 : ℝ) / 1000000 := by linarith [Real.log_five_lt_d9]
  refine ⟨⟨?_, by dsimp [qSmoothLogLo]; positivity⟩, ⟨?_, by dsimp [qSmoothLogHi]; positivity⟩⟩
  · dsimp [qSmoothLogLo, qToReal]; push_cast
    linarith [hlo p2 693147 693148 2 h2a h2b, hlo p3 1098612 1098613 3 h3a h3b,
      hlo p5 1609437 1609438 5 h5a h5b]
  · dsimp [qSmoothLogHi, qToReal]; push_cast
    linarith [hhi p2 693147 693148 2 h2a h2b, hhi p3 1098612 1098613 3 h3a h3b,
      hhi p5 1609437 1609438 5 h5a h5b]

/-- Lower bound soundness for `qSmoothLogLo`. -/
theorem qSmoothLogLo_le (p2 p3 p5 : ℤ) :
    0 < (qSmoothLogLo p2 p3 p5).2 ∧
      qToReal (qSmoothLogLo p2 p3 p5) ≤ Real.log (qToReal (qSmooth p2 p3 p5)) :=
  ⟨(smooth_log_bounds_aux p2 p3 p5).1.2, (smooth_log_bounds_aux p2 p3 p5).1.1⟩

/-- Upper bound soundness for `qSmoothLogHi`. -/
theorem le_qSmoothLogHi (p2 p3 p5 : ℤ) :
    0 < (qSmoothLogHi p2 p3 p5).2 ∧
      Real.log (qToReal (qSmooth p2 p3 p5)) ≤ qToReal (qSmoothLogHi p2 p3 p5) :=
  ⟨(smooth_log_bounds_aux p2 p3 p5).2.2, (smooth_log_bounds_aux p2 p3 p5).2.1⟩

private lemma qExpStep_toReal (u : Qp) {d : ℕ} (hd : 0 < d) (acc : Qp)
    (hu : 0 < u.2) (hacc : 0 < acc.2) :
    0 < (qExpStep u d acc).2 ∧
      qToReal (qExpStep u d acc) = 1 + qToReal u * qToReal acc / (d : ℝ) := by
  obtain ⟨hm, hmd⟩ := qMul_toReal u acc hu hacc
  obtain ⟨hdiv, hdd⟩ := qDiv_toReal (qMul u acc) (Int.ofNat d, 1) hmd Nat.one_pos
    (by dsimp only; rw [Int.ofNat_eq_natCast]; exact_mod_cast hd.ne')
  obtain ⟨ha, had⟩ := qAdd_toReal (1, 1) _ Nat.one_pos hdd
  refine ⟨had, ?_⟩
  rw [qExpStep, ha, hdiv, hm]
  dsimp [qToReal]; push_cast; simp

private lemma qExpLb10_sound {u : Qp} (hu_pos : 0 < u.2) (hu0 : 0 ≤ qToReal u) :
    0 < (qExpLb10 u).2 ∧ 0 < (qExpLb10 u).1 ∧
      qToReal (qExpLb10 u) ≤ Real.exp (qToReal u) := by
  obtain ⟨d9, r9⟩ := qExpStep_toReal u (d := 9) (by decide) (1, 1) hu_pos Nat.one_pos
  obtain ⟨d8, r8⟩ := qExpStep_toReal u (d := 8) (by decide) _ hu_pos d9
  obtain ⟨d7, r7⟩ := qExpStep_toReal u (d := 7) (by decide) _ hu_pos d8
  obtain ⟨d6, r6⟩ := qExpStep_toReal u (d := 6) (by decide) _ hu_pos d7
  obtain ⟨d5, r5⟩ := qExpStep_toReal u (d := 5) (by decide) _ hu_pos d6
  obtain ⟨d4, r4⟩ := qExpStep_toReal u (d := 4) (by decide) _ hu_pos d5
  obtain ⟨d3, r3⟩ := qExpStep_toReal u (d := 3) (by decide) _ hu_pos d4
  obtain ⟨d2, r2⟩ := qExpStep_toReal u (d := 2) (by decide) _ hu_pos d3
  obtain ⟨d1, r1⟩ := qExpStep_toReal u (d := 1) (by decide) _ hu_pos d2
  have horner : qToReal (qExpLb10 u) = ∑ j ∈ range 10, qToReal u ^ j / (j ! : ℝ) := by
    dsimp [qExpLb10]; rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]
    have h11 : qToReal (1, 1) = 1 := by simp [qToReal]
    rw [h11]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    norm_num [Nat.factorial]; ring
  have hle : 1 ≤ qToReal (qExpLb10 u) := by
    rw [horner, sum_range_succ', Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
    have hs : 0 ≤ ∑ j ∈ range 9, qToReal u ^ (j + 1) / ((j + 1)! : ℝ) :=
      sum_nonneg fun j _ ↦ by positivity
    linarith
  have h2 : (0 : ℝ) < ((qExpLb10 u).2 : ℝ) := Nat.cast_pos.mpr d1
  have hq : (0 : ℝ) < ((qExpLb10 u).1 : ℝ) / ((qExpLb10 u).2 : ℝ) := by
    dsimp [qToReal] at hle; linarith
  have h1r : (0 : ℝ) < ((qExpLb10 u).1 : ℝ) := by
    have := mul_pos hq h2; rwa [div_mul_cancel₀ _ h2.ne'] at this
  refine ⟨d1, Int.cast_pos.mp h1r, ?_⟩
  rw [horner]
  exact Real.sum_le_exp_of_nonneg hu0 10

/-- Soundness of `qExpRatUb`: for `u ≤ qToReal q ≤ 1`, `Real.exp u ≤ qToReal (qExpRatUb q)`. -/
theorem qExpRatUb_sound {u : ℝ} {q : Qp} (hq_pos : 0 < q.2) (huq : u ≤ qToReal q)
    (hq1 : qToReal q ≤ 1) :
    0 < (qExpRatUb q).2 ∧ Real.exp u ≤ qToReal (qExpRatUb q) := by
  have hexp : Real.exp u ≤ Real.exp (qToReal q) := Real.exp_le_exp.mpr huq
  dsimp [qExpRatUb]
  split_ifs with hq
  · have hqle0 : qToReal q ≤ 0 := by simpa [qToReal] using qLe_sound hq_pos Nat.one_pos hq
    obtain ⟨hnr, hnd⟩ := qNeg_toReal q
    obtain ⟨hbd, hbn, hble⟩ := qExpLb10_sound (u := qNeg q) (hnd ▸ hq_pos) (by linarith)
    obtain ⟨hdr, hdd⟩ := qDiv_toReal (1, 1) (qExpLb10 (qNeg q)) Nat.one_pos hbd hbn.ne'
    refine ⟨hdd, hexp.trans ?_⟩
    rw [hdr, show qToReal (1, 1) = 1 by simp [qToReal],
      show qToReal q = -qToReal (qNeg q) by linarith, Real.exp_neg, one_div]
    have hpos : 0 < qToReal (qExpLb10 (qNeg q)) := by
      dsimp [qToReal]; exact div_pos (by exact_mod_cast hbn) (by exact_mod_cast hbd)
    exact inv_anti₀ hpos hble
  · have hq0 : 0 ≤ qToReal q := by
      dsimp [qLe] at hq; rw [decide_eq_true_eq] at hq
      dsimp [qToReal]; rw [le_div_iff₀ (by exact_mod_cast hq_pos), zero_mul]
      exact_mod_cast (by linarith : (0 : ℤ) ≤ q.1)
    obtain ⟨d5, r5⟩ := qExpStep_toReal q (d := 5) (by decide) (1, 1) hq_pos Nat.one_pos
    obtain ⟨d4, r4⟩ := qExpStep_toReal q (d := 4) (by decide) _ hq_pos d5
    obtain ⟨d3, r3⟩ := qExpStep_toReal q (d := 3) (by decide) _ hq_pos d4
    obtain ⟨d2, r2⟩ := qExpStep_toReal q (d := 2) (by decide) _ hq_pos d3
    obtain ⟨d1, r1⟩ := qExpStep_toReal q (d := 1) (by decide) _ hq_pos d2
    obtain ⟨hp6, hp6d⟩ := qPow_toReal q 6 hq_pos
    obtain ⟨hm6, hm6d⟩ := qMul_toReal (qPow q 6) (7, 4320) hp6d (by decide)
    obtain ⟨had, hadd⟩ := qAdd_toReal _ _ d1 hm6d
    refine ⟨hadd, hexp.trans ?_⟩
    have heq6 : qToReal (qExpUb6 q) =
        (∑ j ∈ range 6, qToReal q ^ j / (j ! : ℝ)) + qToReal q ^ 6 * 7 / 4320 := by
      dsimp [qExpUb6]; rw [had, r1, r2, r3, r4, r5, hm6, hp6]
      have h11 : qToReal (1, 1) = 1 := by simp [qToReal]
      have h7 : qToReal (7, 4320) = 7 / 4320 := by norm_num [qToReal]
      rw [h11, h7]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      norm_num [Nat.factorial]; ring
    rw [heq6]
    have hbd := Real.exp_bound' hq0 hq1 (n := 6) (by decide)
    norm_num at hbd ⊢
    exact hbd

/-- Soundness of `qPoly3g`. -/
theorem qPoly3g_toReal (x : Qp) (hx : 0 < x.2) :
    0 < (qPoly3g x).2 ∧
      qToReal (qPoly3g x) = 1 + qToReal x / 2 + qToReal x ^ 2 / 3 + qToReal x ^ 3 / 4 := by
  obtain ⟨hp2, hp2d⟩ := qPow_toReal x 2 hx
  obtain ⟨hp3, hp3d⟩ := qPow_toReal x 3 hx
  obtain ⟨hd1, hd1d⟩ := qDiv_toReal x (2, 1) hx Nat.one_pos (by decide)
  obtain ⟨hd2, hd2d⟩ := qDiv_toReal (qPow x 2) (3, 1) hp2d Nat.one_pos (by decide)
  obtain ⟨hd3, hd3d⟩ := qDiv_toReal (qPow x 3) (4, 1) hp3d Nat.one_pos (by decide)
  obtain ⟨ha1, ha1d⟩ := qAdd_toReal (1, 1) _ Nat.one_pos hd1d
  obtain ⟨ha2, ha2d⟩ := qAdd_toReal _ _ hd2d hd3d
  obtain ⟨ha3, ha3d⟩ := qAdd_toReal _ _ ha1d ha2d
  refine ⟨ha3d, ?_⟩
  rw [qPoly3g, ha3, ha1, ha2, hd1, hd2, hd3, hp2, hp3]
  dsimp [qToReal]; push_cast; ring

/-- Certified covering check for a chain of `{2, 3, 5}`-smooth intervals covering `[lo, hi]`. -/
def coversInterval (lo : Qp) (xs : List SmoothInterval) (hi : Qp) : Bool :=
  match xs with
  | [] => false
  | [(a1, b1, c1, a2, b2, c2, _, _, _)] =>
    qLe (qSmooth a1 b1 c1) lo && qLe hi (qSmooth a2 b2 c2)
  | (a1, b1, c1, a2, b2, c2, _, _, _) :: y :: rest =>
    qLe (qSmooth a1 b1 c1) lo && coversInterval (qSmooth a2 b2 c2) (y :: rest) hi

/-- Any `T ∈ [qToReal lo, qToReal hi]` lies inside an interval of a certified cover. -/
theorem coversInterval_sound {lo hi : Qp} {xs : List SmoothInterval} {T : ℝ}
    (hlo : 0 < lo.2) (hhi : 0 < hi.2) (hcov : coversInterval lo xs hi = true)
    (hTlo : qToReal lo ≤ T) (hThi : T ≤ qToReal hi) :
    ∃ iv ∈ xs, qToReal (qSmooth iv.1 iv.2.1 iv.2.2.1) ≤ T ∧
      T ≤ qToReal (qSmooth iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1) := by
  induction xs generalizing lo with
  | nil => simp [coversInterval] at hcov
  | cons x xs ih =>
    rcases x with ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩
    cases xs with
    | nil =>
      simp only [coversInterval, Bool.and_eq_true] at hcov
      have h1 := qLe_sound (qSmooth_pos a1 b1 c1).2.1 hlo hcov.1
      have h2 := qLe_sound hhi (qSmooth_pos a2 b2 c2).2.1 hcov.2
      exact ⟨_, List.mem_singleton.mpr rfl, h1.trans hTlo, hThi.trans h2⟩
    | cons y rest =>
      simp only [coversInterval, Bool.and_eq_true] at hcov
      by_cases hT : T ≤ qToReal (qSmooth a2 b2 c2)
      · have h1 := qLe_sound (qSmooth_pos a1 b1 c1).2.1 hlo hcov.1
        exact ⟨_, List.mem_cons_self, h1.trans hTlo, hT⟩
      · obtain ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩ :=
          ih (qSmooth_pos a2 b2 c2).2.1 hcov.2 (le_of_not_ge hT)
        exact ⟨iv, List.mem_cons_of_mem _ hiv_mem, hiv_lo, hiv_hi⟩

end QpArithmetic

end SetFamily
