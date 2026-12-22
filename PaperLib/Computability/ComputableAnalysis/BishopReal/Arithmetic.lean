module

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Basic

import Mathlib.Tactic.Ring

/-!
# Constructive Ordered-Ring Operations on Bishop Reals

This module equips constructive Bishop real numbers `BishopReal` with constructive additive
negation, shifted addition, subtraction, absolute value, and multiplication, proving congruence
modulo `≈` and all ordered commutative ring laws under standard Lean axioms (without
`Classical.choice`).

Because addition and multiplication amplify approximation errors, dyadic regularity
(`|x_m - x_n| ≤ 2^{-m}` for `m ≤ n`) is preserved via computable index shifts (`shiftScale`,
`n + 1` for addition, and `mulShift x y` for multiplication).

## Main declarations

- `BishopReal.shiftScale`, `BishopReal.shiftScale_equiv`: monotone index shifts and equivalence
  invariance.
- `BishopReal.neg`, `BishopReal.add`, `BishopReal.sub`, `BishopReal.abs`: constructive negation,
  shifted addition, subtraction, and absolute value with congruence, ordered-group laws,
  `abs_le_iff`, `abs_lt_iff`, and `abs_pos_iff_apart_zero`.
- `BishopReal.mulBound`, `BishopReal.mulShift`, `BishopReal.mul`: constructive multiplication via
  explicit dyadic shift `mulShift x y`, together with commutative ring laws modulo `≈` and order
  compatibility (`mul_nonneg`, `mul_pos`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`,
  `abs_mul_equiv`).
- `BishopReal.equiv_of_eventually_abs_sub_le_nat_mul_halfPow`,
  `BishopReal.abs_seq_mul_sub_mul_le`: quantitative dyadic convergence bounds for products.

## References

* Douglas S. Bridges, *Monotone convergence theorems equivalent to Markov's principle*,
  arXiv:2606.08863 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.BishopReal

namespace PaperLib.BishopReal

/-! ### Private rational arithmetic helpers -/

private theorem rat_natCast_nonneg (C : Nat) : (0 : BishopRat) ≤ (C : BishopRat) :=
  (BishopRat.zero_le_iff (C : BishopRat)).mpr (Int.natCast_nonneg C)

private theorem rat_le_of_forall_ge_le_add_nat_mul_halfPow {a b : BishopRat} (C N : Nat)
    (h : ∀ k, N ≤ k → a ≤ b + (C : BishopRat) * BishopRat.halfPow k) : a ≤ b := by
  rw [BishopRat.le_iff_not_lt]
  intro hba
  obtain ⟨k₀, hk₀⟩ := BishopRat.exists_nat_mul_halfPow_lt C (a - b) (BishopRat.sub_pos.mpr hba)
  let k := max N k₀
  have hk_le := BishopRat.mul_le_mul_of_nonneg_left
    (BishopRat.halfPow_mono (Nat.le_max_right N k₀)) (rat_natCast_nonneg C)
  have hlt : b + (C : BishopRat) * BishopRat.halfPow k < a := by
    rw [BishopRat.add_comm]
    exact (BishopRat.lt_sub_iff_add_lt _ _ _).mp (BishopRat.lt_of_le_of_lt hk_le hk₀)
  exact BishopRat.lt_irrefl a (BishopRat.lt_of_le_of_lt (h k (Nat.le_max_left N k₀)) hlt)

private theorem rat_abs_sub_three_le (a b c d : BishopRat) :
    (a - d).abs ≤ ((a - b).abs + (b - c).abs) + (c - d).abs :=
  BishopRat.le_trans (BishopRat.abs_sub_le a c d)
    (BishopRat.add_le_add_right (BishopRat.abs_sub_le a b c) (c - d).abs)

private theorem rat_abs_sub_five_le (a b c d e f : BishopRat) :
    (a - f).abs ≤
      ((((a - b).abs + (b - c).abs) + (c - d).abs) + (d - e).abs) + (e - f).abs :=
  BishopRat.le_trans (BishopRat.abs_sub_le a e f)
    (BishopRat.add_le_add_right (BishopRat.le_trans (BishopRat.abs_sub_le a d e)
      (BishopRat.add_le_add_right (rat_abs_sub_three_le a b c d) (d - e).abs)) (e - f).abs)

private theorem rat_halfPow_le_twoMulHalfPow (n : Nat) :
    BishopRat.halfPow n ≤ BishopRat.twoMulHalfPow n := by
  rw [BishopRat.le_iff, BishopRat.num_halfPow, BishopRat.num_twoMulHalfPow,
    BishopRat.den_halfPow, BishopRat.den_twoMulHalfPow]
  have h := Int.natCast_nonneg (2 ^ n); omega

private theorem rat_neg_le_zero {a : BishopRat} (ha : 0 ≤ a) : -a ≤ 0 := by
  simpa only [BishopRat.neg_zero] using BishopRat.neg_le_neg ha

private theorem rat_rearrange_ev_add (m : Nat) (hk : BishopRat) :
    (BishopRat.halfPow m + hk) + BishopRat.halfPow m ≈ᵣ BishopRat.twoMulHalfPow m + hk := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow,
    BishopRat.num_halfPow, BishopRat.den_halfPow]; ring

/-- Eventual `C · 2^{-r}` difference bound implies `x ≈ y` on `BishopReal`. -/
theorem equiv_of_eventually_abs_sub_le_nat_mul_halfPow {x y : BishopReal}
    (C N : Nat)
    (h : ∀ r ≥ N, (x.seq r - y.seq r).abs ≤ (C : BishopRat) * BishopRat.halfPow r) :
    x ≈ y := by
  intro n
  refine rat_le_of_forall_ge_le_add_nat_mul_halfPow C (max n N) fun r hr ↦ ?_
  have hnr := Nat.le_trans (Nat.le_max_left n N) hr
  have hsum := BishopRat.add_le_add
    (BishopRat.add_le_add (x.regular hnr) (h r (Nat.le_trans (Nat.le_max_right n N) hr)))
    (regular_of_ge (x := y) hnr)
  exact BishopRat.le_equiv_congr_right
    (rat_rearrange_ev_add n ((C : BishopRat) * BishopRat.halfPow r))
    (BishopRat.le_trans (rat_abs_sub_three_le (x.seq n) (x.seq r) (y.seq r) (y.seq n)) hsum)

private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega

private theorem rat_neg_sub_neg_equiv (a b : BishopRat) : -a - (-b) ≈ᵣ b - a := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_neg, BishopRat.den_neg]; ring

private theorem rat_sub_neg_sub_equiv (a b c d : BishopRat) :
    (a + b) - (c + d) ≈ᵣ (a - c) + (b - d) := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_add, BishopRat.den_add]; ring

private theorem rat_add_assoc_diff_equiv (x₁ x₂ y₂ z₁ z₂ : BishopRat) :
    ((x₂ + y₂) + z₁) - (x₁ + (y₂ + z₂)) ≈ᵣ (x₂ - x₁) + (z₁ - z₂) := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_add, BishopRat.den_add]; ring

private theorem rat_mul_diff_equiv (a b a₀ b₀ : BishopRat) :
    a * b - a₀ * b₀ ≈ᵣ a * (b - b₀) + (a - a₀) * b₀ := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_add, BishopRat.den_add]; ring

private theorem rat_nat_add_mul_halfPow (a b : Nat) (q : BishopRat) :
    (a : BishopRat) * q + q * (b : BishopRat) ≈ᵣ ((a + b : Nat) : BishopRat) * q := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_natCast, BishopRat.den_natCast,
    Int.natCast_add]; ring

private theorem rat_add_nat_mul (a b : Nat) (q : BishopRat) :
    (a : BishopRat) * q + (b : BishopRat) * q ≈ᵣ ((a + b : Nat) : BishopRat) * q := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_natCast, BishopRat.den_natCast,
    Int.natCast_add]; ring

private theorem rat_add_nat_mul3 (a b c : Nat) (q : BishopRat) :
    ((a : BishopRat) * q + (b : BishopRat) * q) + (c : BishopRat) * q ≈ᵣ
      ((a + b + c : Nat) : BishopRat) * q :=
  BishopRat.equiv_trans (BishopRat.add_equiv_congr_left (rat_add_nat_mul a b q))
    (rat_add_nat_mul (a + b) c q)

private theorem rat_add_nat_mul5 (a b c d e : Nat) (q : BishopRat) :
    ((((a : BishopRat) * q + (b : BishopRat) * q) + (c : BishopRat) * q) +
        (d : BishopRat) * q) + (e : BishopRat) * q ≈ᵣ
      ((a + b + c + d + e : Nat) : BishopRat) * q :=
  BishopRat.equiv_trans (BishopRat.add_equiv_congr_left (BishopRat.add_equiv_congr_left
    (rat_add_nat_mul3 a b c q))) (rat_add_nat_mul3 (a + b + c) d e q)

private theorem rat_nat_mul_right (a b : Nat) (q : BishopRat) :
    ((a : BishopRat) * q) * (b : BishopRat) ≈ᵣ ((a * b : Nat) : BishopRat) * q := by
  simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
    BishopRat.num_natCast, BishopRat.den_natCast, Int.natCast_mul]; ring

private theorem rat_nat_mul_left (a b : Nat) (q : BishopRat) :
    (a : BishopRat) * ((b : BishopRat) * q) ≈ᵣ ((a * b : Nat) : BishopRat) * q := by
  simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
    BishopRat.num_natCast, BishopRat.den_natCast, Int.natCast_mul]; ring

private theorem rat_twoMulHalfPow_mul_nat (a n : Nat) :
    BishopRat.twoMulHalfPow n * (a : BishopRat) ≈ᵣ
      ((2 * a : Nat) : BishopRat) * BishopRat.halfPow n := by
  simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
    BishopRat.num_natCast, BishopRat.den_natCast, BishopRat.num_twoMulHalfPow,
    BishopRat.den_twoMulHalfPow, BishopRat.num_halfPow, BishopRat.den_halfPow,
    Int.natCast_mul]; ring

private theorem rat_nat_mul_twoMulHalfPow (a n : Nat) :
    (a : BishopRat) * BishopRat.twoMulHalfPow n ≈ᵣ
      ((2 * a : Nat) : BishopRat) * BishopRat.halfPow n :=
  BishopRat.equiv_trans (BishopRat.mul_comm_equiv _ _) (rat_twoMulHalfPow_mul_nat a n)

private theorem rat_two_pow_mul_halfPow (k : Nat) :
    ((2 ^ k : Nat) : BishopRat) * BishopRat.halfPow k ≈ᵣ 1 := by
  simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
    BishopRat.num_natCast, BishopRat.den_natCast, BishopRat.num_halfPow,
    BishopRat.den_halfPow, BishopRat.num_one, BishopRat.den_one]; ring

private theorem rat_twoMulHalfPow_eq_four_mul_succ (n : Nat) :
    BishopRat.twoMulHalfPow n ≈ᵣ (4 : BishopRat) * BishopRat.halfPow (n + 1) := by
  have h4 : (4 : BishopRat).num = 4 := rfl
  have hd4 : (4 : BishopRat).den = 1 := rfl
  simp only [BishopRat.equiv_iff, BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow,
    BishopRat.num_mul, BishopRat.den_mul, h4, hd4, BishopRat.num_halfPow,
    BishopRat.den_halfPow, Nat.pow_succ, Int.natCast_mul]; ring

private theorem rat_six_sub_two_eq_four_succ (n : Nat) :
    (6 : BishopRat) * BishopRat.halfPow (n + 1) - BishopRat.twoMulHalfPow (n + 1) ≈ᵣ
      (4 : BishopRat) * BishopRat.halfPow (n + 1) := by
  have h4 : (4 : BishopRat).num = 4 := rfl
  have hd4 : (4 : BishopRat).den = 1 := rfl
  have h6 : (6 : BishopRat).num = 6 := rfl
  have hd6 : (6 : BishopRat).den = 1 := rfl
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_mul, BishopRat.den_mul, h4, hd4, h6, hd6, BishopRat.num_halfPow,
    BishopRat.den_halfPow, BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow]; ring

private theorem rat_twoMulHalfPow_succ_add (n : Nat) :
    BishopRat.twoMulHalfPow (n + 1) + BishopRat.twoMulHalfPow (n + 1) ≈ᵣ
      BishopRat.twoMulHalfPow n :=
  BishopRat.equiv_trans (BishopRat.add_equiv_congr (BishopRat.twoMulHalfPow_succ n)
    (BishopRat.twoMulHalfPow_succ n))
    (BishopRat.equiv_symm (BishopRat.twoMulHalfPow_eq_halfPow_add n))

/-! ### General equivalence helpers and monotone index shifts -/

/-- Structural equality on `BishopReal` implies constructive equivalence `x ≈ y`. -/
theorem equiv_of_eq {x y : BishopReal} (h : x = y) : x ≈ y := h ▸ equiv_refl x

/-- Shift the sequence of `x : BishopReal` forward by `k : Nat`, giving `(x.shiftScale k).seq n =
x.seq (n + k)`. -/
@[expose] def shiftScale (x : BishopReal) (k : Nat) : BishopReal where
  seq := fun n ↦ x.seq (n + k)
  regular := fun m _ hmn ↦
    BishopRat.le_trans (x.regular (Nat.add_le_add_right hmn k))
      (BishopRat.halfPow_mono (Nat.le_add_right m k))

/-- Evaluating `x.shiftScale k` at `n` returns `x.seq (n + k)`. -/
@[simp, grind =] theorem seq_shiftScale (x : BishopReal) (k n : Nat) :
    (x.shiftScale k).seq n = x.seq (n + k) := rfl

/-- Shifting by `0` is the identity on `BishopReal`. -/
@[simp] theorem shiftScale_zero (x : BishopReal) : x.shiftScale 0 = x := BishopReal.ext rfl

/-- Composition of index shifts: `(x.shiftScale j).shiftScale k = x.shiftScale (j + k)`. -/
theorem shiftScale_add (x : BishopReal) (j k : Nat) :
    (x.shiftScale j).shiftScale k = x.shiftScale (j + k) :=
  BishopReal.ext (funext fun _ ↦ congrArg x.seq (by omega))

/-- Every shifted sequence `x.shiftScale k` is constructively equivalent to `x`. -/
theorem shiftScale_equiv (x : BishopReal) (k : Nat) : x.shiftScale k ≈ x := fun n ↦
  BishopRat.le_trans (regular_of_ge (x := x) (Nat.le_add_right n k))
    (rat_halfPow_le_twoMulHalfPow n)

/-! ### Additive negation, addition, subtraction, and absolute value -/

/-- Constructive additive negation `-x` on `BishopReal`, defined termwise by `-(x.seq n)`. -/
@[expose] def neg (x : BishopReal) : BishopReal where
  seq := fun n ↦ -(x.seq n)
  regular := fun m n hmn ↦ by
    have habs : (-(x.seq m) - -(x.seq n)).abs ≈ᵣ (x.seq m - x.seq n).abs := by
      rw [← BishopRat.abs_neg (x.seq m - x.seq n)]
      exact BishopRat.abs_equiv_congr (by
        simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
          BishopRat.num_neg, BishopRat.den_neg]; ring)
    exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm habs) (x.regular hmn)

/-- `Neg` instance on `BishopReal`. -/
instance : Neg BishopReal := ⟨neg⟩

/-- Evaluating `-x` at index `n` returns `-(x.seq n)`. -/
@[simp, grind =] theorem seq_neg (x : BishopReal) (n : Nat) : (-x).seq n = -(x.seq n) := rfl

/-- Congruence of negation under `≈`: `x ≈ y → -x ≈ -y`. -/
theorem neg_equiv_congr {x y : BishopReal} (h : x ≈ y) : -x ≈ -y := fun n ↦ by
  have habs : (-(x.seq n) - -(y.seq n)).abs ≈ᵣ (x.seq n - y.seq n).abs := by
    rw [← BishopRat.abs_neg (x.seq n - y.seq n)]
    exact BishopRat.abs_equiv_congr (by
      simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_neg, BishopRat.den_neg]; ring)
  exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm habs) (h n)

/-- Structural double negation `-(-x) = x` on `BishopReal`. -/
@[simp] theorem neg_neg (x : BishopReal) : -(-x) = x :=
  BishopReal.ext (funext fun n ↦ BishopRat.neg_neg (x.seq n))

/-- Structural negation of zero `-(0 : BishopReal) = 0`. -/
@[simp] theorem neg_zero : -(0 : BishopReal) = 0 :=
  BishopReal.ext (funext fun _ ↦ BishopRat.neg_zero)

/-- Negation of zero is equivalent to zero: `-(0 : BishopReal) ≈ 0`. -/
theorem neg_zero_equiv : -(0 : BishopReal) ≈ 0 := equiv_of_eq neg_zero

/-- Negation reverses strict inequality: `x < y → -y < -x`. -/
theorem neg_lt_neg {x y : BishopReal} (h : x < y) : -y < -x := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, BishopRat.lt_equiv_congr_right
    (BishopRat.equiv_symm (rat_neg_sub_neg_equiv (x.seq n) (y.seq n))) hn⟩

/-- Negation reverses strict inequality as an equivalence: `-y < -x ↔ x < y`. -/
theorem neg_lt_neg_iff (x y : BishopReal) : -y < -x ↔ x < y :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_lt_neg h, neg_lt_neg⟩

/-- Negation reverses weak inequality: `x ≤ y → -y ≤ -x`. -/
theorem neg_le_neg {x y : BishopReal} (h : x ≤ y) : -y ≤ -x := fun hxy ↦
  h ((neg_lt_neg_iff y x).mp hxy)

/-- Negation reverses weak inequality as an equivalence: `-y ≤ -x ↔ x ≤ y`. -/
theorem neg_le_neg_iff (x y : BishopReal) : -y ≤ -x ↔ x ≤ y :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_le_neg h, neg_le_neg⟩

/-- `0 < -x ↔ x < 0` on `BishopReal`. -/
theorem neg_pos_iff {x : BishopReal} : 0 < -x ↔ x < 0 := by
  simpa only [neg_zero] using neg_lt_neg_iff x 0

/-- `0 ≤ -x ↔ x ≤ 0` on `BishopReal`. -/
theorem neg_nonneg_iff {x : BishopReal} : 0 ≤ -x ↔ x ≤ 0 := by
  simpa only [neg_zero] using neg_le_neg_iff x 0

/-- Rational embedding commutes structurally with negation: `ofRat (-q) = -ofRat q`. -/
theorem ofRat_neg (q : BishopRat) : ofRat (-q) = -ofRat q := rfl

/-- Constructive addition on `BishopReal` using index shifts by `1`:
`(x + y).seq n = x.seq (n + 1) + y.seq (n + 1)`. -/
@[expose] def add (x y : BishopReal) : BishopReal where
  seq := fun n ↦ x.seq (n + 1) + y.seq (n + 1)
  regular := fun m n hmn ↦ by
    have hmn1 := Nat.add_le_add_right hmn 1
    have heq := BishopRat.abs_equiv_congr
      (rat_sub_neg_sub_equiv (x.seq (m + 1)) (y.seq (m + 1)) (x.seq (n + 1)) (y.seq (n + 1)))
    exact BishopRat.le_equiv_congr_right (BishopRat.halfPow_succ_add_halfPow_succ m)
      (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq)
        (BishopRat.abs_add_le _ _)) (BishopRat.add_le_add (x.regular hmn1) (y.regular hmn1)))

/-- `Add` instance on `BishopReal`. -/
instance : Add BishopReal := ⟨add⟩

/-- Evaluating `x + y` at index `n` returns `x.seq (n + 1) + y.seq (n + 1)`. -/
@[simp, grind =] theorem seq_add (x y : BishopReal) (n : Nat) :
    (x + y).seq n = x.seq (n + 1) + y.seq (n + 1) := rfl

/-- Bilateral congruence of addition under `≈`. -/
theorem add_equiv_congr {x x' y y' : BishopReal} (hx : x ≈ x') (hy : y ≈ y') :
    x + y ≈ x' + y' := fun n ↦ by
  have heq := BishopRat.abs_equiv_congr
    (rat_sub_neg_sub_equiv (x.seq (n + 1)) (y.seq (n + 1)) (x'.seq (n + 1)) (y'.seq (n + 1)))
  exact BishopRat.le_equiv_congr_right (rat_twoMulHalfPow_succ_add n)
    (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq)
      (BishopRat.abs_add_le _ _)) (BishopRat.add_le_add (hx (n + 1)) (hy (n + 1))))

/-- Left congruence of addition under `≈`. -/
theorem add_equiv_congr_left {x x' y : BishopReal} (hx : x ≈ x') : x + y ≈ x' + y :=
  add_equiv_congr hx (equiv_refl y)

/-- Right congruence of addition under `≈`. -/
theorem add_equiv_congr_right {x y y' : BishopReal} (hy : y ≈ y') : x + y ≈ x + y' :=
  add_equiv_congr (equiv_refl x) hy

/-- Structural commutativity of addition on `BishopReal`. -/
theorem add_comm (x y : BishopReal) : x + y = y + x :=
  BishopReal.ext (funext fun n ↦ BishopRat.add_comm (x.seq (n + 1)) (y.seq (n + 1)))

/-- Commutativity of addition modulo `≈`. -/
theorem add_comm_equiv (x y : BishopReal) : x + y ≈ y + x := equiv_of_eq (add_comm x y)

/-- Associativity of addition modulo `≈`. -/
theorem add_assoc_equiv (x y z : BishopReal) : (x + y) + z ≈ x + (y + z) := fun n ↦ by
  have heq := BishopRat.abs_equiv_congr (rat_add_assoc_diff_equiv
    (x.seq (n + 1)) (x.seq (n + 2)) (y.seq (n + 2)) (z.seq (n + 1)) (z.seq (n + 2)))
  have hle : (((x + y) + z).seq n - (x + (y + z)).seq n).abs ≤ BishopRat.halfPow n :=
    BishopRat.le_equiv_congr_right (BishopRat.halfPow_succ_add_halfPow_succ n)
      (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq)
        (BishopRat.abs_add_le _ _)) (BishopRat.add_le_add
          (regular_of_ge (x := x) (Nat.le_succ (n + 1))) (z.regular (Nat.le_succ (n + 1)))))
  exact BishopRat.le_trans hle (rat_halfPow_le_twoMulHalfPow n)

/-- Left additive identity modulo `≈`: `0 + x ≈ x`. -/
theorem zero_add_equiv (x : BishopReal) : 0 + x ≈ x := fun n ↦ by
  have heq : (0 + x).seq n - x.seq n ≈ᵣ x.seq (n + 1) - x.seq n := by
    change ((0 : BishopRat) + x.seq (n + 1)) - x.seq n ≈ᵣ x.seq (n + 1) - x.seq n
    exact BishopRat.sub_equiv_congr_left (BishopRat.zero_add_equiv (x.seq (n + 1)))
  exact BishopRat.le_trans (BishopRat.le_equiv_congr_left
    (BishopRat.equiv_symm (BishopRat.abs_equiv_congr heq))
    (regular_of_ge (x := x) (Nat.le_succ n))) (rat_halfPow_le_twoMulHalfPow n)

/-- Right additive identity modulo `≈`: `x + 0 ≈ x`. -/
theorem add_zero_equiv (x : BishopReal) : x + 0 ≈ x :=
  equiv_trans (add_comm_equiv x 0) (zero_add_equiv x)

/-- Right additive inverse modulo `≈`: `x + (-x) ≈ 0`. -/
theorem add_neg_cancel_equiv (x : BishopReal) : x + (-x) ≈ 0 := fun n ↦ by
  have hsub : (x + (-x)).seq n - (0 : BishopReal).seq n ≈ᵣ 0 := by
    change (x.seq (n + 1) + -(x.seq (n + 1))) - 0 ≈ᵣ 0
    rw [BishopRat.sub_zero]
    exact BishopRat.add_neg_cancel_equiv (x.seq (n + 1))
  exact BishopRat.le_equiv_congr_left
    (BishopRat.equiv_symm ((BishopRat.abs_eq_zero_iff _).mpr hsub))
    (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Left additive inverse modulo `≈`: `-x + x ≈ 0`. -/
theorem neg_add_cancel_equiv (x : BishopReal) : -x + x ≈ 0 :=
  equiv_trans (add_comm_equiv (-x) x) (add_neg_cancel_equiv x)

/-- Negation distributes structurally over addition: `-(x + y) = -x + -y`. -/
theorem neg_add (x y : BishopReal) : -(x + y) = -x + -y :=
  BishopReal.ext (funext fun n ↦ BishopRat.neg_add (x.seq (n + 1)) (y.seq (n + 1)))

/-- Rational embedding preserves addition structurally: `ofRat (p + q) = ofRat p + ofRat q`. -/
theorem ofRat_add (p q : BishopRat) : ofRat (p + q) = ofRat p + ofRat q := rfl

/-- Rational embedding preserves addition modulo `≈`. -/
theorem ofRat_add_equiv (p q : BishopRat) : ofRat (p + q) ≈ ofRat p + ofRat q :=
  equiv_of_eq (ofRat_add p q)

/-- Constructive subtraction `x - y := x + (-y)` on `BishopReal`. -/
@[expose] def sub (x y : BishopReal) : BishopReal := add x (neg y)

/-- `Sub` instance on `BishopReal`. -/
instance : Sub BishopReal := ⟨sub⟩

/-- Subtraction equals addition of the negation definitionally. -/
theorem sub_eq_add_neg (x y : BishopReal) : x - y = x + (-y) := rfl

/-- Evaluating `x - y` at index `n` returns `x.seq (n + 1) - y.seq (n + 1)`. -/
@[simp, grind =] theorem seq_sub (x y : BishopReal) (n : Nat) :
    (x - y).seq n = x.seq (n + 1) - y.seq (n + 1) := rfl

/-- Bilateral congruence of subtraction under `≈`. -/
theorem sub_equiv_congr {x x' y y' : BishopReal} (hx : x ≈ x') (hy : y ≈ y') :
    x - y ≈ x' - y' := add_equiv_congr hx (neg_equiv_congr hy)

/-- Left congruence of subtraction under `≈`. -/
theorem sub_equiv_congr_left {x x' y : BishopReal} (hx : x ≈ x') : x - y ≈ x' - y :=
  sub_equiv_congr hx (equiv_refl y)

/-- Right congruence of subtraction under `≈`. -/
theorem sub_equiv_congr_right {x y y' : BishopReal} (hy : y ≈ y') : x - y ≈ x - y' :=
  sub_equiv_congr (equiv_refl x) hy

/-- Self-subtraction modulo `≈`: `x - x ≈ 0`. -/
theorem sub_self_equiv (x : BishopReal) : x - x ≈ 0 := add_neg_cancel_equiv x

/-- Right subtraction by zero modulo `≈`: `x - 0 ≈ x`. -/
theorem sub_zero_equiv (x : BishopReal) : x - 0 ≈ x := by
  rw [sub_eq_add_neg, neg_zero]; exact add_zero_equiv x

/-- Left subtraction from zero modulo `≈`: `0 - x ≈ -x`. -/
theorem zero_sub_equiv (x : BishopReal) : 0 - x ≈ -x := zero_add_equiv (-x)

/-- Negation swaps subtraction arguments structurally: `-(x - y) = y - x`. -/
theorem neg_sub (x y : BishopReal) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]

/-- Rational embedding preserves subtraction structurally: `ofRat (p - q) = ofRat p - ofRat q`. -/
theorem ofRat_sub (p q : BishopRat) : ofRat (p - q) = ofRat p - ofRat q := rfl

/-- Rational embedding preserves subtraction modulo `≈`. -/
theorem ofRat_sub_equiv (p q : BishopRat) : ofRat (p - q) ≈ ofRat p - ofRat q :=
  equiv_of_eq (ofRat_sub p q)

/-- Constructive absolute value `x.abs` on `BishopReal`, defined termwise by `(x.seq n).abs`. -/
@[expose] def abs (x : BishopReal) : BishopReal where
  seq := fun n ↦ (x.seq n).abs
  regular := fun _ _ hmn ↦
    BishopRat.le_trans (BishopRat.abs_sub_abs_le_abs_sub _ _) (x.regular hmn)

/-- Evaluating `x.abs` at index `n` returns `(x.seq n).abs`. -/
@[simp, grind =] theorem seq_abs (x : BishopReal) (n : Nat) : x.abs.seq n = (x.seq n).abs := rfl

/-- Absolute value is nonnegative: `0 ≤ x.abs`. -/
theorem abs_nonneg (x : BishopReal) : (0 : BishopReal) ≤ x.abs := by
  rw [le_iff_forall_sub_le]
  intro n
  change 0 - (x.seq n).abs ≤ BishopRat.twoMulHalfPow n
  rw [BishopRat.zero_sub]
  exact BishopRat.le_trans (rat_neg_le_zero (BishopRat.abs_nonneg (x.seq n)))
    (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Congruence of absolute value under `≈`. -/
theorem abs_equiv_congr {x y : BishopReal} (h : x ≈ y) : x.abs ≈ y.abs := fun n ↦
  BishopRat.le_trans (BishopRat.abs_sub_abs_le_abs_sub (x.seq n) (y.seq n)) (h n)

/-- Absolute value is structurally invariant under negation: `(-x).abs = x.abs`. -/
@[simp] theorem abs_neg (x : BishopReal) : (-x).abs = x.abs :=
  BishopReal.ext (funext fun n ↦ BishopRat.abs_neg (x.seq n))

/-- Absolute value of zero is zero structurally. -/
@[simp] theorem abs_zero : (0 : BishopReal).abs = 0 := rfl

/-- Absolute value of zero is equivalent to zero. -/
theorem abs_zero_equiv : (0 : BishopReal).abs ≈ 0 := equiv_of_eq abs_zero

/-- Absolute value of one is one structurally. -/
@[simp] theorem abs_one : (1 : BishopReal).abs = 1 := rfl

/-- Rational embedding commutes structurally with absolute value. -/
theorem ofRat_abs (q : BishopRat) : ofRat q.abs = (ofRat q).abs := rfl

/-- Every Bishop real satisfies `x ≤ x.abs`. -/
theorem le_abs_self (x : BishopReal) : x ≤ x.abs := by
  rw [le_iff_forall_sub_le]
  intro n
  have hle : x.seq n - (x.seq n).abs ≤ 0 :=
    (BishopRat.sub_le_iff_le_add _ _ _).mpr (BishopRat.le_equiv_congr_right
      (BishopRat.equiv_symm (BishopRat.zero_add_equiv (x.seq n).abs))
      (BishopRat.le_abs_self (x.seq n)))
  exact BishopRat.le_trans hle (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Every negated Bishop real satisfies `-x ≤ x.abs`. -/
theorem neg_le_abs_self (x : BishopReal) : -x ≤ x.abs := by
  rw [← abs_neg x]; exact le_abs_self (-x)

/-- Constructive characterization of positive absolute value: `0 < x.abs ↔ Apart x 0`. -/
theorem abs_pos_iff_apart_zero (x : BishopReal) : (0 : BishopReal) < x.abs ↔ Apart x 0 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [seq_abs, seq_zero, BishopRat.sub_zero] at hn
    rcases BishopRat.le_total 0 (x.seq n) with hpos | hneg
    · rw [BishopRat.abs_of_nonneg hpos] at hn
      exact Or.inr ⟨n, by simpa only [seq_zero, BishopRat.sub_zero] using hn⟩
    · rw [BishopRat.abs_of_nonpos hneg] at hn
      exact Or.inl ⟨n, by simpa only [seq_zero, BishopRat.zero_sub] using hn⟩
  · rintro (hx | hx)
    · exact lt_of_lt_of_le (neg_pos_iff.mpr hx) (neg_le_abs_self x)
    · exact lt_of_lt_of_le hx (le_abs_self x)

/-- For nonnegative `x`, `x.abs ≈ x`. -/
theorem abs_of_nonneg {x : BishopReal} (hx : 0 ≤ x) : x.abs ≈ x := by
  refine le_antisymm_equiv ?_ (le_abs_self x)
  intro hlt
  obtain ⟨N, hN⟩ := exists_eventually_gt_nat_mul_halfPow_of_lt hlt 4
  have h4 := hN N (Nat.le_refl N)
  rcases BishopRat.le_total 0 (x.seq N) with hpos | hneg
  · have hz : (x.seq N).abs - x.seq N ≈ᵣ 0 := by
      rw [BishopRat.abs_of_nonneg hpos]; exact BishopRat.sub_self_equiv (x.seq N)
    exact BishopRat.lt_irrefl 0 (BishopRat.lt_trans
      (BishopRat.mul_pos ((BishopRat.zero_lt_iff _).mpr (by decide)) (BishopRat.halfPow_pos N))
      (BishopRat.lt_equiv_congr_right hz h4))
  · apply hx
    refine ⟨N, ?_⟩
    change BishopRat.twoMulHalfPow N < 0 - x.seq N
    rw [BishopRat.zero_sub]
    rw [seq_abs, BishopRat.abs_of_nonpos hneg] at h4
    have hr1 : (4 : BishopRat) * BishopRat.halfPow N ≈ᵣ
        BishopRat.twoMulHalfPow N + BishopRat.twoMulHalfPow N := by
      have h4n : (4 : BishopRat).num = 4 := rfl
      have hd4 : (4 : BishopRat).den = 1 := rfl
      simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul, h4n, hd4,
        BishopRat.num_halfPow, BishopRat.den_halfPow, BishopRat.num_add, BishopRat.den_add,
        BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow]; ring
    have h4' := (BishopRat.lt_equiv_congr hr1 (BishopRat.equiv_refl (-x.seq N - x.seq N))).mp h4
    rw [← BishopRat.not_le]
    intro hle
    exact BishopRat.lt_irrefl _ (BishopRat.lt_of_lt_of_le h4' (BishopRat.add_le_add hle hle))

/-- For nonpositive `x`, `x.abs ≈ -x`. -/
theorem abs_of_nonpos {x : BishopReal} (hx : x ≤ 0) : x.abs ≈ -x := by
  rw [← abs_neg x]; exact abs_of_nonneg (neg_nonneg_iff.mpr hx)

/-- Triangle inequality for absolute value on `BishopReal`: `(x + y).abs ≤ x.abs + y.abs`. -/
theorem abs_add_le (x y : BishopReal) : (x + y).abs ≤ x.abs + y.abs := by
  rw [le_iff_forall_sub_le]
  intro n
  have hle : ((x + y).abs.seq n) - (x.abs + y.abs).seq n ≤ 0 := by
    refine (BishopRat.sub_le_iff_le_add _ _ _).mpr ?_
    refine BishopRat.le_equiv_congr_right
      (BishopRat.equiv_symm (BishopRat.zero_add_equiv ((x.abs + y.abs).seq n))) ?_
    change (x.seq (n + 1) + y.seq (n + 1)).abs ≤ (x.seq (n + 1)).abs + (y.seq (n + 1)).abs
    exact BishopRat.abs_add_le (x.seq (n + 1)) (y.seq (n + 1))
  exact BishopRat.le_trans hle (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Symmetry of distance `(x - y).abs = (y - x).abs` structurally. -/
theorem abs_sub_comm (x y : BishopReal) : (x - y).abs = (y - x).abs := by
  rw [← neg_sub x y, abs_neg]

/-- Triangle inequality for differences: `(x - z).abs ≤ (x - y).abs + (y - z).abs`. -/
theorem abs_sub_le (x y z : BishopReal) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have heq : x - z ≈ (x - y) + (y - z) :=
    calc x - z = x + (-z) := rfl
      _ ≈ (x + 0) + (-z) := add_equiv_congr_left (equiv_symm (add_zero_equiv x))
      _ ≈ (x + (-y + y)) + (-z) :=
          add_equiv_congr_left (add_equiv_congr_right (equiv_symm (neg_add_cancel_equiv y)))
      _ ≈ ((x + (-y)) + y) + (-z) := add_equiv_congr_left (equiv_symm (add_assoc_equiv x (-y) y))
      _ ≈ (x - y) + (y - z) := add_assoc_equiv (x - y) y (-z)
  exact (le_equiv_congr (abs_equiv_congr heq) (equiv_refl _)).mpr (abs_add_le (x - y) (y - z))

/-- Characterization of `x.abs ≤ y` as `-y ≤ x ∧ x ≤ y`. -/
theorem abs_le_iff (x y : BishopReal) : x.abs ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    have hxneg : -x.abs ≤ x := by simpa only [neg_neg] using neg_le_neg (neg_le_abs_self x)
    exact ⟨le_trans (neg_le_neg h) hxneg, le_trans (le_abs_self x) h⟩
  · rintro ⟨h1, h2⟩ ⟨k, hk⟩
    rcases BishopRat.le_total 0 (x.seq k) with hpos | hneg
    · rw [seq_abs, BishopRat.abs_of_nonneg hpos] at hk; exact h2 ⟨k, hk⟩
    · rw [seq_abs, BishopRat.abs_of_nonpos hneg] at hk
      have heq : -x.seq k - y.seq k ≈ᵣ -y.seq k - x.seq k := by
        simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
          BishopRat.num_neg, BishopRat.den_neg]; ring
      exact h1 ⟨k, BishopRat.lt_equiv_congr_right heq hk⟩

/-- Characterization of `x.abs < y` as `-y < x ∧ x < y`. -/
theorem abs_lt_iff (x y : BishopReal) : x.abs < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    have hxneg : -x.abs ≤ x := by simpa only [neg_neg] using neg_le_neg (neg_le_abs_self x)
    exact ⟨lt_of_lt_of_le (neg_lt_neg h) hxneg, lt_of_le_of_lt (le_abs_self x) h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n₁, d₁, hd₁, hgap₁⟩ := lt_iff_exists_pos_gap.mp h1
    obtain ⟨n₂, d₂, hd₂, hgap₂⟩ := lt_iff_exists_pos_gap.mp h2
    let d := min d₁ d₂
    have hd_pos : 0 < d := by
      change 0 < if d₁ ≤ d₂ then d₁ else d₂
      split_ifs <;> assumption
    obtain ⟨k₀, hk₀⟩ := BishopRat.exists_twoMulHalfPow_lt d hd_pos
    let k := max k₀ (max n₁ n₂)
    have hk_two : BishopRat.twoMulHalfPow k < d :=
      BishopRat.lt_of_le_of_lt (BishopRat.twoMulHalfPow_mono (Nat.le_max_left _ _)) hk₀
    have hk₁ := BishopRat.le_trans (BishopRat.min_le_left d₁ d₂)
      (hgap₁ k (Nat.le_trans (Nat.le_max_left n₁ n₂) (Nat.le_max_right k₀ _)))
    have hk₂ := BishopRat.le_trans (BishopRat.min_le_right d₁ d₂)
      (hgap₂ k (Nat.le_trans (Nat.le_max_right n₁ n₂) (Nat.le_max_right k₀ _)))
    refine ⟨k, ?_⟩
    rcases BishopRat.le_total 0 (x.seq k) with hpos | hneg
    · rw [seq_abs, BishopRat.abs_of_nonneg hpos]; exact BishopRat.lt_of_lt_of_le hk_two hk₂
    · rw [seq_abs, BishopRat.abs_of_nonpos hneg]
      have heq : x.seq k - (-y).seq k ≈ᵣ y.seq k - (-x.seq k) := by
        simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
          BishopRat.num_neg, BishopRat.den_neg, seq_neg]; ring
      exact BishopRat.lt_of_lt_of_le hk_two (BishopRat.le_equiv_congr_right heq hk₁)

/-! ### Constructive multiplication -/

/-- Explicit natural upper bound `(x.seq 0).natCeilAbs + 1` exceeding `(x.seq n).abs` for all
`n : Nat`. -/
@[expose] def mulBound (x : BishopReal) : Nat := (x.seq 0).natCeilAbs + 1

/-- `mulBound` is strictly positive. -/
theorem mulBound_pos (x : BishopReal) : 0 < mulBound x := Nat.succ_pos _

/-- Every term `(x.seq n).abs` is bounded above by `(mulBound x : BishopRat)`. -/
theorem abs_seq_le_mulBound (x : BishopReal) (n : Nat) :
    (x.seq n).abs ≤ (mulBound x : BishopRat) := by
  have h4 : ((x.seq 0).natCeilAbs : BishopRat) + 1 = (mulBound x : BishopRat) := by
    change ((x.seq 0).natCeilAbs : BishopRat) + ((1 : Nat) : BishopRat) =
      (((x.seq 0).natCeilAbs + 1 : Nat) : BishopRat)
    exact (BishopRat.natCast_add (x.seq 0).natCeilAbs 1).symm
  rw [← h4]
  exact BishopRat.le_trans (abs_seq_le x n) (BishopRat.add_le_add_right
    (BishopRat.le_of_lt (BishopRat.abs_lt_natCeilAbs (x.seq 0))) 1)

/-- Symmetric index shift `mulBound x + mulBound y` ensuring `mulBound x + mulBound y ≤ 2^k`. -/
@[expose] def mulShift (x y : BishopReal) : Nat := mulBound x + mulBound y

/-- Power-of-two domination `mulBound x + mulBound y ≤ 2 ^ mulShift x y`. -/
theorem mulBound_add_le_two_pow_mulShift (x y : BishopReal) :
    mulBound x + mulBound y ≤ 2 ^ mulShift x y :=
  Nat.le_of_lt (nat_lt_two_pow (mulShift x y))

/-- Constructive multiplication on `BishopReal` via the symmetric shift `k = mulShift x y`:
`(x * y).seq n = x.seq (n + k) * y.seq (n + k)`. -/
@[expose] def mul (x y : BishopReal) : BishopReal where
  seq := fun n ↦ x.seq (n + mulShift x y) * y.seq (n + mulShift x y)
  regular := fun m n hmn ↦ by
    let k := mulShift x y
    let a := x.seq (m + k); let b := y.seq (m + k)
    let a' := x.seq (n + k); let b' := y.seq (n + k)
    have hmnk := Nat.add_le_add_right hmn k
    have heq := BishopRat.abs_equiv_congr (rat_mul_diff_equiv a b a' b')
    have h1 : (a * (b - b')).abs ≤ (mulBound x : BishopRat) * BishopRat.halfPow (m + k) := by
      rw [BishopRat.abs_mul]
      exact BishopRat.mul_le_mul (abs_seq_le_mulBound x (m + k)) (y.regular hmnk)
        (BishopRat.abs_nonneg _) (BishopRat.le_trans (BishopRat.abs_nonneg _)
          (abs_seq_le_mulBound x (m + k)))
    have h2 : ((a - a') * b').abs ≤ BishopRat.halfPow (m + k) * (mulBound y : BishopRat) := by
      rw [BishopRat.abs_mul]
      exact BishopRat.mul_le_mul (x.regular hmnk) (abs_seq_le_mulBound y (n + k))
        (BishopRat.abs_nonneg _) (BishopRat.halfPow_nonneg _)
    have hsum := BishopRat.le_equiv_congr_right
      (rat_nat_add_mul_halfPow (mulBound x) (mulBound y) (BishopRat.halfPow (m + k)))
      (BishopRat.le_trans (BishopRat.abs_add_le _ _) (BishopRat.add_le_add h1 h2))
    have hpow := BishopRat.mul_le_mul_of_nonneg_right
      ((BishopRat.natCast_le_iff _ _).mpr (mulBound_add_le_two_pow_mulShift x y))
      (BishopRat.halfPow_nonneg (m + k))
    have hcancel : ((2 ^ k : Nat) : BishopRat) * BishopRat.halfPow (m + k) ≈ᵣ
        BishopRat.halfPow m :=
      calc ((2 ^ k : Nat) : BishopRat) * BishopRat.halfPow (m + k)
          ≈ᵣ ((2 ^ k : Nat) : BishopRat) * (BishopRat.halfPow m * BishopRat.halfPow k) :=
            BishopRat.mul_equiv_congr_right (BishopRat.halfPow_add m k)
        _ ≈ᵣ BishopRat.halfPow m * (((2 ^ k : Nat) : BishopRat) * BishopRat.halfPow k) := by
            simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul]; ring
        _ ≈ᵣ BishopRat.halfPow m * 1 := BishopRat.mul_equiv_congr_right (rat_two_pow_mul_halfPow k)
        _ ≈ᵣ BishopRat.halfPow m := BishopRat.mul_one_equiv _
    exact BishopRat.le_equiv_congr_right hcancel
      (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq) hsum) hpow)

/-- `Mul` instance on `BishopReal`. -/
instance : Mul BishopReal := ⟨mul⟩

/-- Evaluating `x * y` at index `n` returns
`x.seq (n + mulShift x y) * y.seq (n + mulShift x y)`. -/
@[simp, grind =] theorem seq_mul (x y : BishopReal) (n : Nat) :
    (x * y).seq n = x.seq (n + mulShift x y) * y.seq (n + mulShift x y) := rfl

/-- Quantitative error bound comparing `(x * y).seq n` with the unshifted product
`x.seq n * y.seq n`. -/
theorem abs_seq_mul_sub_mul_le (x y : BishopReal) (n : Nat) :
    ((x * y).seq n - x.seq n * y.seq n).abs ≤
      ((mulBound x + mulBound y : Nat) : BishopRat) * BishopRat.halfPow n := by
  let k := mulShift x y
  let a := x.seq (n + k); let b := y.seq (n + k)
  let a₀ := x.seq n; let b₀ := y.seq n
  have heq := BishopRat.abs_equiv_congr (rat_mul_diff_equiv a b a₀ b₀)
  have h1 : (a * (b - b₀)).abs ≤ (mulBound x : BishopRat) * BishopRat.halfPow n := by
    rw [BishopRat.abs_mul]
    exact BishopRat.mul_le_mul (abs_seq_le_mulBound x (n + k))
      (regular_of_ge (x := y) (Nat.le_add_right n k)) (BishopRat.abs_nonneg _)
      (BishopRat.le_trans (BishopRat.abs_nonneg _) (abs_seq_le_mulBound x (n + k)))
  have h2 : ((a - a₀) * b₀).abs ≤ BishopRat.halfPow n * (mulBound y : BishopRat) := by
    rw [BishopRat.abs_mul]
    exact BishopRat.mul_le_mul (regular_of_ge (x := x) (Nat.le_add_right n k))
      (abs_seq_le_mulBound y n) (BishopRat.abs_nonneg _) (BishopRat.halfPow_nonneg _)
  exact BishopRat.le_equiv_congr_right
    (rat_nat_add_mul_halfPow (mulBound x) (mulBound y) (BishopRat.halfPow n))
    (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq)
      (BishopRat.abs_add_le _ _)) (BishopRat.add_le_add h1 h2))

/-- Bilateral congruence of multiplication under `≈`. -/
theorem mul_equiv_congr {x x' y y' : BishopReal} (hx : x ≈ x') (hy : y ≈ y') :
    x * y ≈ x' * y' := by
  let a := mulBound x + mulBound y
  let b := 2 * mulBound x + 2 * mulBound y'
  let c := mulBound x' + mulBound y'
  refine equiv_of_eventually_abs_sub_le_nat_mul_halfPow (a + b + c) 0 fun r _ ↦ ?_
  have h1 := abs_seq_mul_sub_mul_le x y r
  have h2 : (x.seq r * y.seq r - x'.seq r * y'.seq r).abs ≤
      (b : BishopRat) * BishopRat.halfPow r := by
    have heq := BishopRat.abs_equiv_congr
      (rat_mul_diff_equiv (x.seq r) (y.seq r) (x'.seq r) (y'.seq r))
    have h2a : (x.seq r * (y.seq r - y'.seq r)).abs ≤
        ((2 * mulBound x : Nat) : BishopRat) * BishopRat.halfPow r := by
      rw [BishopRat.abs_mul]
      exact BishopRat.le_equiv_congr_right (rat_nat_mul_twoMulHalfPow (mulBound x) r)
        (BishopRat.mul_le_mul (abs_seq_le_mulBound x r) (hy r) (BishopRat.abs_nonneg _)
          (BishopRat.le_trans (BishopRat.abs_nonneg _) (abs_seq_le_mulBound x r)))
    have h2b : ((x.seq r - x'.seq r) * y'.seq r).abs ≤
        ((2 * mulBound y' : Nat) : BishopRat) * BishopRat.halfPow r := by
      rw [BishopRat.abs_mul]
      exact BishopRat.le_equiv_congr_right (rat_twoMulHalfPow_mul_nat (mulBound y') r)
        (BishopRat.mul_le_mul (hx r) (abs_seq_le_mulBound y' r) (BishopRat.abs_nonneg _)
          (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos r)))
    exact BishopRat.le_equiv_congr_right (rat_add_nat_mul _ _ (BishopRat.halfPow r))
      (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq)
        (BishopRat.abs_add_le _ _)) (BishopRat.add_le_add h2a h2b))
  have h3 : (x'.seq r * y'.seq r - (x' * y').seq r).abs ≤
      (c : BishopRat) * BishopRat.halfPow r := by
    rw [BishopRat.abs_sub_comm]; exact abs_seq_mul_sub_mul_le x' y' r
  have htri := rat_abs_sub_three_le ((x * y).seq r) (x.seq r * y.seq r)
    (x'.seq r * y'.seq r) ((x' * y').seq r)
  exact BishopRat.le_equiv_congr_right (rat_add_nat_mul3 a b c (BishopRat.halfPow r))
    (BishopRat.le_trans htri (BishopRat.add_le_add (BishopRat.add_le_add h1 h2) h3))

/-- Left congruence of multiplication under `≈`. -/
theorem mul_equiv_congr_left {x x' y : BishopReal} (hx : x ≈ x') : x * y ≈ x' * y :=
  mul_equiv_congr hx (equiv_refl y)

/-- Right congruence of multiplication under `≈`. -/
theorem mul_equiv_congr_right {x y y' : BishopReal} (hy : y ≈ y') : x * y ≈ x * y' :=
  mul_equiv_congr (equiv_refl x) hy

/-- Structural commutativity of multiplication on `BishopReal`. -/
theorem mul_comm (x y : BishopReal) : x * y = y * x := by
  refine BishopReal.ext (funext fun n ↦ ?_)
  have hshift : mulShift x y = mulShift y x := Nat.add_comm (mulBound x) (mulBound y)
  change x.seq (n + mulShift x y) * y.seq (n + mulShift x y) =
    y.seq (n + mulShift y x) * x.seq (n + mulShift y x)
  rw [hshift]; exact BishopRat.mul_comm _ _

/-- Commutativity of multiplication modulo `≈`. -/
theorem mul_comm_equiv (x y : BishopReal) : x * y ≈ y * x := equiv_of_eq (mul_comm x y)

/-- Associativity of multiplication modulo `≈`. -/
theorem mul_assoc_equiv (x y z : BishopReal) : (x * y) * z ≈ x * (y * z) := by
  let a := mulBound (x * y) + mulBound z
  let b := (mulBound x + mulBound y) * mulBound z
  let c := mulBound x * (mulBound y + mulBound z)
  let d := mulBound x + mulBound (y * z)
  refine equiv_of_eventually_abs_sub_le_nat_mul_halfPow (a + 0 + b + c + d) 0 fun r _ ↦ ?_
  have h1 := abs_seq_mul_sub_mul_le (x * y) z r
  have h2 : ((x * y).seq r * z.seq r - (x.seq r * y.seq r) * z.seq r).abs ≤
      (b : BishopRat) * BishopRat.halfPow r := by
    have heq : (x * y).seq r * z.seq r - (x.seq r * y.seq r) * z.seq r ≈ᵣ
        ((x * y).seq r - x.seq r * y.seq r) * z.seq r := by
      simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_mul, BishopRat.den_mul]; ring
    have habs := BishopRat.le_equiv_congr_left
      (BishopRat.equiv_symm (BishopRat.abs_equiv_congr heq)) (BishopRat.le_refl _)
    rw [BishopRat.abs_mul] at habs
    have hnn := BishopRat.mul_nonneg (rat_natCast_nonneg (mulBound x + mulBound y))
      (BishopRat.halfPow_nonneg r)
    exact BishopRat.le_equiv_congr_right (rat_nat_mul_right _ _ (BishopRat.halfPow r))
      (BishopRat.le_trans habs (BishopRat.mul_le_mul (abs_seq_mul_sub_mul_le x y r)
        (abs_seq_le_mulBound z r) (BishopRat.abs_nonneg _) hnn))
  have h3 : (((x.seq r * y.seq r) * z.seq r) - x.seq r * (y.seq r * z.seq r)).abs ≤
      ((0 : Nat) : BishopRat) * BishopRat.halfPow r := by
    have hz := (BishopRat.abs_eq_zero_iff _).mpr (BishopRat.equiv_trans
      (BishopRat.sub_equiv_congr_left (BishopRat.mul_assoc_equiv (x.seq r) (y.seq r) (z.seq r)))
      (BishopRat.sub_self_equiv _))
    exact BishopRat.le_of_equiv
      (BishopRat.equiv_trans hz (BishopRat.equiv_symm (BishopRat.zero_mul_equiv _)))
  have h4 : (x.seq r * (y.seq r * z.seq r) - x.seq r * (y * z).seq r).abs ≤
      (c : BishopRat) * BishopRat.halfPow r := by
    have heq : x.seq r * (y.seq r * z.seq r) - x.seq r * (y * z).seq r ≈ᵣ
        x.seq r * (y.seq r * z.seq r - (y * z).seq r) := by
      simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_mul, BishopRat.den_mul]; ring
    have habs := BishopRat.le_equiv_congr_left
      (BishopRat.equiv_symm (BishopRat.abs_equiv_congr heq)) (BishopRat.le_refl _)
    rw [BishopRat.abs_mul, BishopRat.abs_sub_comm (y.seq r * z.seq r) ((y * z).seq r)] at habs
    exact BishopRat.le_equiv_congr_right (rat_nat_mul_left _ _ (BishopRat.halfPow r))
      (BishopRat.le_trans habs (BishopRat.mul_le_mul (abs_seq_le_mulBound x r)
        (abs_seq_mul_sub_mul_le y z r) (BishopRat.abs_nonneg _)
        (rat_natCast_nonneg (mulBound x))))
  have h5 : (x.seq r * (y * z).seq r - (x * (y * z)).seq r).abs ≤
      (d : BishopRat) * BishopRat.halfPow r := by
    rw [BishopRat.abs_sub_comm]; exact abs_seq_mul_sub_mul_le x (y * z) r
  have hsum := BishopRat.add_le_add
    (BishopRat.add_le_add (BishopRat.add_le_add (BishopRat.add_le_add h1 h3) h2) h4) h5
  have htri : (((x * y) * z).seq r - (x * (y * z)).seq r).abs ≤
      ((((((x * y) * z).seq r - (x * y).seq r * z.seq r).abs +
        (((x.seq r * y.seq r) * z.seq r) - x.seq r * (y.seq r * z.seq r)).abs) +
        ((x * y).seq r * z.seq r - (x.seq r * y.seq r) * z.seq r).abs) +
        (x.seq r * (y.seq r * z.seq r) - x.seq r * (y * z).seq r).abs) +
        (x.seq r * (y * z).seq r - (x * (y * z)).seq r).abs := by
    have h0 := rat_abs_sub_five_le (((x * y) * z).seq r) ((x * y).seq r * z.seq r)
      ((x.seq r * y.seq r) * z.seq r) (x.seq r * (y.seq r * z.seq r))
      (x.seq r * (y * z).seq r) ((x * (y * z)).seq r)
    exact BishopRat.le_equiv_congr_right (by
      simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add]; ring) h0
  exact BishopRat.le_equiv_congr_right (rat_add_nat_mul5 a 0 b c d (BishopRat.halfPow r))
    (BishopRat.le_trans htri hsum)

/-- Left multiplicative identity modulo `≈`: `1 * x ≈ x`. -/
theorem one_mul_equiv (x : BishopReal) : 1 * x ≈ x := by
  have hshift : 1 * x ≈ x.shiftScale (mulShift 1 x) := fun n ↦ by
    have hsub : (1 * x).seq n - (x.shiftScale (mulShift 1 x)).seq n ≈ᵣ 0 := by
      change (1 : BishopRat) * x.seq (n + mulShift 1 x) - x.seq (n + mulShift 1 x) ≈ᵣ 0
      exact BishopRat.equiv_trans (BishopRat.sub_equiv_congr_left (BishopRat.one_mul_equiv _))
        (BishopRat.sub_self_equiv _)
    exact BishopRat.le_equiv_congr_left
      (BishopRat.equiv_symm ((BishopRat.abs_eq_zero_iff _).mpr hsub))
      (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))
  exact equiv_trans hshift (shiftScale_equiv x (mulShift 1 x))

/-- Right multiplicative identity modulo `≈`: `x * 1 ≈ x`. -/
theorem mul_one_equiv (x : BishopReal) : x * 1 ≈ x :=
  equiv_trans (mul_comm_equiv x 1) (one_mul_equiv x)

/-- Left multiplication by zero modulo `≈`: `0 * x ≈ 0`. -/
theorem zero_mul_equiv (x : BishopReal) : 0 * x ≈ 0 := fun n ↦ by
  have hsub : (0 * x).seq n - (0 : BishopReal).seq n ≈ᵣ 0 := by
    change (0 : BishopRat) * x.seq (n + mulShift 0 x) - 0 ≈ᵣ 0
    rw [BishopRat.sub_zero]; exact BishopRat.zero_mul_equiv _
  exact BishopRat.le_equiv_congr_left
    (BishopRat.equiv_symm ((BishopRat.abs_eq_zero_iff _).mpr hsub))
    (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Right multiplication by zero modulo `≈`: `x * 0 ≈ 0`. -/
theorem mul_zero_equiv (x : BishopReal) : x * 0 ≈ 0 :=
  equiv_trans (mul_comm_equiv x 0) (zero_mul_equiv x)

/-- Negation pulls out structurally on the left of a product: `(-x) * y = -(x * y)`. -/
theorem neg_mul (x y : BishopReal) : (-x) * y = -(x * y) := by
  refine BishopReal.ext (funext fun n ↦ ?_)
  have hb : mulBound (-x) = mulBound x := by simp [mulBound]
  have hs : mulShift (-x) y = mulShift x y := by simp [mulShift, hb]
  change (-(x.seq (n + mulShift (-x) y))) * y.seq (n + mulShift (-x) y) =
    -(x.seq (n + mulShift x y) * y.seq (n + mulShift x y))
  rw [hs]; exact BishopRat.neg_mul _ _

/-- Negation pulls out structurally on the right of a product: `x * (-y) = -(x * y)`. -/
theorem mul_neg (x y : BishopReal) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

/-- Left distributivity of multiplication over addition modulo `≈`. -/
theorem mul_add_equiv (x y z : BishopReal) : x * (y + z) ≈ x * y + x * z := by
  let a := mulBound x + mulBound (y + z)
  let b := mulBound y + mulBound z
  let c := (mulBound x + mulBound y) + (mulBound x + mulBound z)
  refine equiv_of_eventually_abs_sub_le_nat_mul_halfPow (a + b + c) 0 fun r _ ↦ ?_
  have h1 := abs_seq_mul_sub_mul_le x (y + z) r
  have h2 : (x.seq r * (y + z).seq r -
      (x.seq (r + 1) * y.seq (r + 1) + x.seq (r + 1) * z.seq (r + 1))).abs ≤
      (b : BishopRat) * BishopRat.halfPow r := by
    have heq : x.seq r * (y + z).seq r -
        (x.seq (r + 1) * y.seq (r + 1) + x.seq (r + 1) * z.seq (r + 1)) ≈ᵣ
        (x.seq r - x.seq (r + 1)) * y.seq (r + 1) +
        (x.seq r - x.seq (r + 1)) * z.seq (r + 1) := by
      change x.seq r * (y.seq (r + 1) + z.seq (r + 1)) -
          (x.seq (r + 1) * y.seq (r + 1) + x.seq (r + 1) * z.seq (r + 1)) ≈ᵣ _
      simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_add, BishopRat.den_add]; ring
    have habs := BishopRat.le_equiv_congr_left
      (BishopRat.equiv_symm (BishopRat.abs_equiv_congr heq)) (BishopRat.le_refl _)
    have h2a : ((x.seq r - x.seq (r + 1)) * y.seq (r + 1)).abs ≤
        (mulBound y : BishopRat) * BishopRat.halfPow r := by
      rw [BishopRat.abs_mul]
      exact BishopRat.le_equiv_congr_right (BishopRat.mul_comm_equiv _ _)
        (BishopRat.mul_le_mul (x.regular (Nat.le_succ r))
          (abs_seq_le_mulBound y (r + 1)) (BishopRat.abs_nonneg _) (BishopRat.halfPow_nonneg _))
    have h2b : ((x.seq r - x.seq (r + 1)) * z.seq (r + 1)).abs ≤
        (mulBound z : BishopRat) * BishopRat.halfPow r := by
      rw [BishopRat.abs_mul]
      exact BishopRat.le_equiv_congr_right (BishopRat.mul_comm_equiv _ _)
        (BishopRat.mul_le_mul (x.regular (Nat.le_succ r))
          (abs_seq_le_mulBound z (r + 1)) (BishopRat.abs_nonneg _) (BishopRat.halfPow_nonneg _))
    exact BishopRat.le_equiv_congr_right (rat_add_nat_mul _ _ (BishopRat.halfPow r))
      (BishopRat.le_trans habs (BishopRat.le_trans (BishopRat.abs_add_le _ _)
        (BishopRat.add_le_add h2a h2b)))
  have h3 : ((x.seq (r + 1) * y.seq (r + 1) + x.seq (r + 1) * z.seq (r + 1)) -
      (x * y + x * z).seq r).abs ≤ (c : BishopRat) * BishopRat.halfPow r := by
    have heq := BishopRat.abs_equiv_congr (rat_sub_neg_sub_equiv
      (x.seq (r + 1) * y.seq (r + 1)) (x.seq (r + 1) * z.seq (r + 1))
      ((x * y).seq (r + 1)) ((x * z).seq (r + 1)))
    have h3a : (x.seq (r + 1) * y.seq (r + 1) - (x * y).seq (r + 1)).abs ≤
        ((mulBound x + mulBound y : Nat) : BishopRat) * BishopRat.halfPow r := by
      rw [BishopRat.abs_sub_comm]
      exact BishopRat.le_trans (abs_seq_mul_sub_mul_le x y (r + 1))
        (BishopRat.mul_le_mul_of_nonneg_left (BishopRat.halfPow_mono (Nat.le_succ r))
          (rat_natCast_nonneg (mulBound x + mulBound y)))
    have h3b : (x.seq (r + 1) * z.seq (r + 1) - (x * z).seq (r + 1)).abs ≤
        ((mulBound x + mulBound z : Nat) : BishopRat) * BishopRat.halfPow r := by
      rw [BishopRat.abs_sub_comm]
      exact BishopRat.le_trans (abs_seq_mul_sub_mul_le x z (r + 1))
        (BishopRat.mul_le_mul_of_nonneg_left (BishopRat.halfPow_mono (Nat.le_succ r))
          (rat_natCast_nonneg (mulBound x + mulBound z)))
    change ((x.seq (r + 1) * y.seq (r + 1) + x.seq (r + 1) * z.seq (r + 1)) -
      ((x * y).seq (r + 1) + (x * z).seq (r + 1))).abs ≤ _
    exact BishopRat.le_equiv_congr_right (rat_add_nat_mul _ _ (BishopRat.halfPow r))
      (BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq)
        (BishopRat.abs_add_le _ _)) (BishopRat.add_le_add h3a h3b))
  exact BishopRat.le_equiv_congr_right (rat_add_nat_mul3 a b c (BishopRat.halfPow r))
    (BishopRat.le_trans (rat_abs_sub_three_le ((x * (y + z)).seq r) (x.seq r * (y + z).seq r)
      (x.seq (r + 1) * y.seq (r + 1) + x.seq (r + 1) * z.seq (r + 1)) ((x * y + x * z).seq r))
      (BishopRat.add_le_add (BishopRat.add_le_add h1 h2) h3))

/-- Right distributivity of multiplication over addition modulo `≈`. -/
theorem add_mul_equiv (x y z : BishopReal) : (x + y) * z ≈ x * z + y * z :=
  calc (x + y) * z = z * (x + y) := mul_comm (x + y) z
    _ ≈ z * x + z * y := mul_add_equiv z x y
    _ = x * z + y * z := by rw [mul_comm z x, mul_comm z y]

/-- Left distributivity of multiplication over subtraction modulo `≈`. -/
theorem mul_sub_equiv (x y z : BishopReal) : x * (y - z) ≈ x * y - x * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]; exact mul_add_equiv x y (-z)

/-- Right distributivity of multiplication over subtraction modulo `≈`. -/
theorem sub_mul_equiv (x y z : BishopReal) : (x - y) * z ≈ x * z - y * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_mul]; exact add_mul_equiv x (-y) z

/-- Rational embedding preserves multiplication structurally:
`ofRat (p * q) = ofRat p * ofRat q`. -/
theorem ofRat_mul (p q : BishopRat) : ofRat (p * q) = ofRat p * ofRat q := rfl

/-- Rational embedding preserves multiplication modulo `≈`. -/
theorem ofRat_mul_equiv (p q : BishopRat) : ofRat (p * q) ≈ ofRat p * ofRat q :=
  equiv_of_eq (ofRat_mul p q)

/-! ### Order-arithmetic compatibility laws -/

/-- Addition preserves `≤` on both sides. -/
theorem add_le_add {a b c d : BishopReal} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rw [le_iff_forall_sub_le] at hab hcd ⊢
  intro n
  change (a.seq (n + 1) + c.seq (n + 1)) - (b.seq (n + 1) + d.seq (n + 1)) ≤
    BishopRat.twoMulHalfPow n
  exact BishopRat.le_equiv_congr_right (rat_twoMulHalfPow_succ_add n)
    (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm (rat_sub_neg_sub_equiv
      (a.seq (n + 1)) (c.seq (n + 1)) (b.seq (n + 1)) (d.seq (n + 1))))
      (BishopRat.add_le_add (hab (n + 1)) (hcd (n + 1))))

/-- Addition preserves `≤` on the left. -/
theorem add_le_add_left {b c : BishopReal} (h : b ≤ c) (a : BishopReal) : a + b ≤ a + c :=
  add_le_add (le_refl a) h

/-- Addition preserves `≤` on the right. -/
theorem add_le_add_right {a b : BishopReal} (h : a ≤ b) (c : BishopReal) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

/-- Mixed strict-weak monotonicity of addition: `a < b → c ≤ d → a + c < b + d`. -/
theorem add_lt_add_of_lt_of_le {a b c d : BishopReal} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d := by
  obtain ⟨N, hN⟩ := exists_eventually_gt_nat_mul_halfPow_of_lt hab 6
  have hcd_le : -BishopRat.twoMulHalfPow (N + 1) ≤ d.seq (N + 1) - c.seq (N + 1) := by
    have h := BishopRat.neg_le_neg ((le_iff_forall_sub_le.mp hcd) (N + 1))
    rwa [BishopRat.neg_sub] at h
  have hleft : (6 : BishopRat) * BishopRat.halfPow (N + 1) + -BishopRat.twoMulHalfPow (N + 1) ≈ᵣ
      BishopRat.twoMulHalfPow N := by
    rw [← BishopRat.sub_eq_add_neg]
    exact BishopRat.equiv_trans (rat_six_sub_two_eq_four_succ N)
      (BishopRat.equiv_symm (rat_twoMulHalfPow_eq_four_mul_succ N))
  have hright : (b.seq (N + 1) - a.seq (N + 1)) + (d.seq (N + 1) - c.seq (N + 1)) ≈ᵣ
      (b + d).seq N - (a + c).seq N :=
    BishopRat.equiv_symm (rat_sub_neg_sub_equiv (b.seq (N + 1)) (d.seq (N + 1))
      (a.seq (N + 1)) (c.seq (N + 1)))
  exact ⟨N, (BishopRat.lt_equiv_congr hleft hright).mp
    (BishopRat.add_lt_add_of_lt_of_le (hN (N + 1) (Nat.le_succ N)) hcd_le)⟩

/-- Mixed weak-strict monotonicity of addition: `a ≤ b → c < d → a + c < b + d`. -/
theorem add_lt_add_of_le_of_lt {a b c d : BishopReal} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d := by rw [add_comm a c, add_comm b d]; exact add_lt_add_of_lt_of_le hcd hab

/-- Addition preserves `<` on both sides. -/
theorem add_lt_add {a b c d : BishopReal} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  add_lt_add_of_lt_of_le hab (le_of_lt hcd)

/-- Addition preserves `<` on the left. -/
theorem add_lt_add_left {b c : BishopReal} (h : b < c) (a : BishopReal) : a + b < a + c :=
  add_lt_add_of_le_of_lt (le_refl a) h

/-- Addition preserves `<` on the right. -/
theorem add_lt_add_right {a b : BishopReal} (h : a < b) (c : BishopReal) : a + c < b + c :=
  add_lt_add_of_lt_of_le h (le_refl c)

/-- Cancellation of right addition in `≤`: `a + c ≤ b + c ↔ a ≤ b`. -/
theorem add_le_add_iff_right (a b c : BishopReal) : a + c ≤ b + c ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_right h c⟩
  have ha := equiv_trans (add_assoc_equiv a c (-c))
    (equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv c)) (add_zero_equiv a))
  have hb := equiv_trans (add_assoc_equiv b c (-c))
    (equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv c)) (add_zero_equiv b))
  exact (le_equiv_congr ha hb).mp (add_le_add_right h (-c))

/-- Cancellation of left addition in `≤`: `c + a ≤ c + b ↔ a ≤ b`. -/
theorem add_le_add_iff_left (a b c : BishopReal) : c + a ≤ c + b ↔ a ≤ b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_iff_right a b c

/-- Cancellation of right addition in `<`: `a + c < b + c ↔ a < b`. -/
theorem add_lt_add_iff_right (a b c : BishopReal) : a + c < b + c ↔ a < b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_lt_add_right h c⟩
  have ha := equiv_trans (add_assoc_equiv a c (-c))
    (equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv c)) (add_zero_equiv a))
  have hb := equiv_trans (add_assoc_equiv b c (-c))
    (equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv c)) (add_zero_equiv b))
  exact (lt_equiv_congr ha hb).mp (add_lt_add_right h (-c))

/-- Cancellation of left addition in `<`: `c + a < c + b ↔ a < b`. -/
theorem add_lt_add_iff_left (a b c : BishopReal) : c + a < c + b ↔ a < b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_iff_right a b c

/-- Monotonicity of subtraction in `≤`: `a ≤ b → d ≤ c → a - c ≤ b - d`. -/
theorem sub_le_sub {a b c d : BishopReal} (hab : a ≤ b) (hcd : d ≤ c) : a - c ≤ b - d :=
  add_le_add hab (neg_le_neg hcd)

/-- Strict monotonicity of subtraction in `<`: `a < b → d < c → a - c < b - d`. -/
theorem sub_lt_sub {a b c d : BishopReal} (hab : a < b) (hcd : d < c) : a - c < b - d :=
  add_lt_add hab (neg_lt_neg hcd)

/-- Characterization `0 < y - x ↔ x < y` on `BishopReal`. -/
theorem sub_pos_iff_lt {x y : BishopReal} : 0 < y - x ↔ x < y := by
  have hy := equiv_trans (add_assoc_equiv y (-x) x)
    (equiv_trans (add_equiv_congr_right (neg_add_cancel_equiv x)) (add_zero_equiv y))
  rw [← add_lt_add_iff_right 0 (y - x) x]; exact lt_equiv_congr (zero_add_equiv x) hy

/-- Characterization `0 ≤ y - x ↔ x ≤ y` on `BishopReal`. -/
theorem sub_nonneg_iff_le {x y : BishopReal} : 0 ≤ y - x ↔ x ≤ y := by
  have hy := equiv_trans (add_assoc_equiv y (-x) x)
    (equiv_trans (add_equiv_congr_right (neg_add_cancel_equiv x)) (add_zero_equiv y))
  rw [← add_le_add_iff_right 0 (y - x) x]; exact le_equiv_congr (zero_add_equiv x) hy

/-- Constructive characterization of positive distance: `0 < (x - y).abs ↔ Apart x y`. -/
theorem abs_sub_pos_iff_apart (x y : BishopReal) :
    (0 : BishopReal) < (x - y).abs ↔ Apart x y := by
  rw [abs_pos_iff_apart_zero, apart_iff, apart_iff]
  constructor
  · rintro (hneg | hpos)
    · exact Or.inl (sub_pos_iff_lt.mp (by simpa only [neg_sub] using neg_pos_iff.mpr hneg))
    · exact Or.inr (sub_pos_iff_lt.mp hpos)
  · rintro (hxy | hyx)
    · exact Or.inl (neg_pos_iff.mp (by rw [neg_sub]; exact sub_pos_iff_lt.mpr hxy))
    · exact Or.inr (sub_pos_iff_lt.mpr hyx)

/-- Product of nonnegative Bishop reals is nonnegative: `0 ≤ x → 0 ≤ y → 0 ≤ x * y`. -/
theorem mul_nonneg {x y : BishopReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [le_iff_forall_sub_le] at hx hy ⊢
  intro n
  change 0 - (x * y).seq n ≤ BishopRat.twoMulHalfPow n
  rw [BishopRat.zero_sub]
  let a := mulBound x + mulBound y
  let b := 2 * (mulBound x + mulBound y)
  refine rat_le_of_forall_ge_le_add_nat_mul_halfPow (a + b) n fun k hk ↦ ?_
  have hreg : -(x * y).seq n - -(x * y).seq k ≤ BishopRat.twoMulHalfPow n := by
    have heq := rat_neg_sub_neg_equiv ((x * y).seq n) ((x * y).seq k)
    have hreg' := BishopRat.le_trans (BishopRat.le_abs_self _) (regular_of_ge (x := x * y) hk)
    exact BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq) hreg')
      (rat_halfPow_le_twoMulHalfPow n)
  have hmul_err : -(x * y).seq k - -(x.seq k * y.seq k) ≤
      (a : BishopRat) * BishopRat.halfPow k := by
    have heq := rat_neg_sub_neg_equiv ((x * y).seq k) (x.seq k * y.seq k)
    have hle' : x.seq k * y.seq k - (x * y).seq k ≤ (a : BishopRat) * BishopRat.halfPow k := by
      refine BishopRat.le_trans (BishopRat.le_abs_self _) ?_
      rw [BishopRat.abs_sub_comm]; exact abs_seq_mul_sub_mul_le x y k
    exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm heq) hle'
  have hneg_prod : -(x.seq k * y.seq k) ≤ (b : BishopRat) * BishopRat.halfPow k := by
    have hyabs : -y.seq k ≤ BishopRat.twoMulHalfPow k := by
      simpa only [seq_zero, BishopRat.zero_sub] using hy k
    have hxabs : -x.seq k ≤ BishopRat.twoMulHalfPow k := by
      simpa only [seq_zero, BishopRat.zero_sub] using hx k
    rcases BishopRat.le_total 0 (x.seq k) with hxp | hxn <;>
      rcases BishopRat.le_total 0 (y.seq k) with hyp | hyn
    · exact BishopRat.le_trans (rat_neg_le_zero (BishopRat.mul_nonneg hxp hyp))
        (BishopRat.mul_nonneg (rat_natCast_nonneg b) (BishopRat.halfPow_nonneg k))
    · have hmul := BishopRat.mul_le_mul (BishopRat.le_trans (BishopRat.le_abs_self _)
        (abs_seq_le_mulBound x k)) hyabs (BishopRat.neg_nonneg.mpr hyn)
        (rat_natCast_nonneg (mulBound x))
      have hbound := BishopRat.le_equiv_congr_left
        (BishopRat.equiv_symm (rat_nat_mul_twoMulHalfPow (mulBound x) k))
        (BishopRat.mul_le_mul_of_nonneg_right
          ((BishopRat.natCast_le_iff (2 * mulBound x) b).mpr (by omega))
          (BishopRat.halfPow_nonneg k))
      rw [← BishopRat.mul_neg]; exact BishopRat.le_trans hmul hbound
    · have hmul := BishopRat.mul_le_mul hxabs (BishopRat.le_trans (BishopRat.le_abs_self _)
        (abs_seq_le_mulBound y k)) hyp (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos k))
      have hbound := BishopRat.le_equiv_congr_left
        (BishopRat.equiv_symm (rat_twoMulHalfPow_mul_nat (mulBound y) k))
        (BishopRat.mul_le_mul_of_nonneg_right
          ((BishopRat.natCast_le_iff (2 * mulBound y) b).mpr (by omega))
          (BishopRat.halfPow_nonneg k))
      rw [← BishopRat.neg_mul]; exact BishopRat.le_trans hmul hbound
    · have h0 := BishopRat.mul_nonneg (BishopRat.neg_nonneg.mpr hxn) (BishopRat.neg_nonneg.mpr hyn)
      rw [BishopRat.neg_mul_neg] at h0
      exact BishopRat.le_trans (rat_neg_le_zero h0)
        (BishopRat.mul_nonneg (rat_natCast_nonneg b) (BishopRat.halfPow_nonneg k))
  have hsplit : (-(x * y).seq n - -(x * y).seq k) +
      ((-(x * y).seq k - -(x.seq k * y.seq k)) + -(x.seq k * y.seq k)) ≈ᵣ -(x * y).seq n := by
    simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
      BishopRat.num_sub, BishopRat.den_sub, BishopRat.num_neg, BishopRat.den_neg]; ring
  exact (BishopRat.le_equiv_congr hsplit
    (BishopRat.add_equiv_congr_right (rat_add_nat_mul a b (BishopRat.halfPow k)))).mp
    (BishopRat.add_le_add hreg (BishopRat.add_le_add hmul_err hneg_prod))

/-- Product of positive Bishop reals is positive: `0 < x → 0 < y → 0 < x * y`. -/
theorem mul_pos {x y : BishopReal} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨n₁, d₁, hd₁, hgap₁⟩ := lt_iff_exists_pos_gap.mp hx
  obtain ⟨n₂, d₂, hd₂, hgap₂⟩ := lt_iff_exists_pos_gap.mp hy
  refine lt_iff_exists_pos_gap.mpr ⟨max n₁ n₂, d₁ * d₂, BishopRat.mul_pos hd₁ hd₂, fun m hm ↦ ?_⟩
  let s := mulShift x y
  have hm1 := Nat.le_trans (Nat.le_max_left n₁ n₂) (Nat.le_trans hm (Nat.le_add_right m s))
  have hm2 := Nat.le_trans (Nat.le_max_right n₁ n₂) (Nat.le_trans hm (Nat.le_add_right m s))
  have hx_m : d₁ ≤ x.seq (m + s) := by
    simpa only [seq_zero, BishopRat.sub_zero] using hgap₁ (m + s) hm1
  have hy_m : d₂ ≤ y.seq (m + s) := by
    simpa only [seq_zero, BishopRat.sub_zero] using hgap₂ (m + s) hm2
  simpa only [seq_mul, seq_zero, BishopRat.sub_zero] using BishopRat.mul_le_mul hx_m hy_m
    (BishopRat.le_of_lt hd₂) (BishopRat.le_of_lt (BishopRat.lt_of_lt_of_le hd₁ hx_m))

/-- Left multiplication by a nonnegative Bishop real preserves `≤`. -/
theorem mul_le_mul_of_nonneg_left {a b c : BishopReal} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b :=
  sub_nonneg_iff_le.mp ((le_equiv_congr (equiv_refl 0) (mul_sub_equiv c b a)).mp
    (mul_nonneg hc (sub_nonneg_iff_le.mpr hab)))

/-- Right multiplication by a nonnegative Bishop real preserves `≤`. -/
theorem mul_le_mul_of_nonneg_right {a b c : BishopReal} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

/-- Bilateral monotonicity of multiplication for nonnegative Bishop reals. -/
theorem mul_le_mul {a b c d : BishopReal} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c)
    (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

/-- Left multiplication by a positive Bishop real preserves `<`. -/
theorem mul_lt_mul_of_pos_left {a b c : BishopReal} (hab : a < b) (hc : 0 < c) :
    c * a < c * b :=
  sub_pos_iff_lt.mp ((lt_equiv_congr (equiv_refl 0) (mul_sub_equiv c b a)).mp
    (mul_pos hc (sub_pos_iff_lt.mpr hab)))

/-- Right multiplication by a positive Bishop real preserves `<`. -/
theorem mul_lt_mul_of_pos_right {a b c : BishopReal} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

/-- Multiplicativity of absolute value modulo `≈`: `(x * y).abs ≈ x.abs * y.abs`. -/
theorem abs_mul_equiv (x y : BishopReal) : (x * y).abs ≈ x.abs * y.abs := by
  let a := mulBound x + mulBound y
  let b := mulBound x.abs + mulBound y.abs
  refine equiv_of_eventually_abs_sub_le_nat_mul_halfPow (a + b) 0 fun r _ ↦ ?_
  have h1 : ((x * y).abs.seq r - (x.abs.seq r * y.abs.seq r)).abs ≤
      (a : BishopRat) * BishopRat.halfPow r := by
    rw [seq_abs, seq_abs, seq_abs, ← BishopRat.abs_mul]
    exact BishopRat.le_trans (BishopRat.abs_sub_abs_le_abs_sub ((x * y).seq r) (x.seq r * y.seq r))
      (abs_seq_mul_sub_mul_le x y r)
  have h2 : (x.abs.seq r * y.abs.seq r - (x.abs * y.abs).seq r).abs ≤
      (b : BishopRat) * BishopRat.halfPow r := by
    rw [BishopRat.abs_sub_comm]; exact abs_seq_mul_sub_mul_le x.abs y.abs r
  exact BishopRat.le_equiv_congr_right (rat_add_nat_mul a b (BishopRat.halfPow r))
    (BishopRat.le_trans (BishopRat.abs_sub_le ((x * y).abs.seq r) (x.abs.seq r * y.abs.seq r)
      ((x.abs * y.abs).seq r)) (BishopRat.add_le_add h1 h2))

end PaperLib.BishopReal

end
