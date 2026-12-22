module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Network.Rounding

/-!
# Near-Equality in Ordered Floor Rings, Peeling Arithmetic, and Rational Matrix Rounding

This module formalizes the asymmetric near-equality relation `a ≈ b` (`⌊b⌋ ≤ a ≤ ⌈b⌉`) on linearly
ordered floor rings (`FloorRing.ApproxEq`), its algebraic, order, scaling, and field-cast
properties, the single-element linear and quadratic peeling lemmas governing inductive vertex
detachments, and the simultaneous entry, row-sum, column-sum, and total-sum integer-rounding
theorem for finite rational matrices via circulation rounding on a four-layer directed network.

## Main declarations

* Near-equality & basic API: `FloorRing.ApproxEq`, `FloorRing.approxEq_def`,
  `FloorRing.approxEq_iff`, `FloorRing.approxEq_self`, `FloorRing.intCast_approxEq_iff`,
  `FloorRing.approxEq_intCast_iff`, `FloorRing.approxEq_intCast_self`,
  `FloorRing.intCast_approxEq_intCast_iff`, `FloorRing.ApproxEq.trans`,
  `FloorRing.le_of_intCast_le_of_approxEq`, `FloorRing.le_of_approxEq_of_le_intCast`.
* Non-symmetry, field casts & positive-integer scaling:
  `FloorRing.approxEq_one_one_half_rat_and_not_symm`,
  `FloorRing.approxEq_one_one_half_real_and_not_symm`,
  `FloorRing.approxEq_ratCast_iff`, `FloorRing.ApproxEq.div_natCast`,
  `FloorRing.intCast_approxEq_div_iff`.
* Single-element peeling arithmetic:
  `FloorRing.approxEq_peel_step`, `FloorRing.approxEq_pair_peel_cross`,
  `FloorRing.approxEq_pair_peel_rem`, `FloorRing.eq_of_approxEq_pair_peel_one`.
* Rational matrix integer rounding & `Fin 2 × Fin 3` benchmark:
  `Matrix.exists_int_approxEq_row_col_sum`, `Matrix.exists_nat_le_approxEq_row_col_sum`,
  `Matrix.exists_fin_two_three_rounding_benchmark`.

## References

* Amin Bahmanian, Anna Johnsen-Yu, *The Andersen-Hoffman Theorem for Equitable Rectangles*,
  arXiv:2606.28634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FloorRing

/-! ### 1. Near-equality in ordered floor rings -/

section BasicFloorRing

variable {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]

/-- Near-equality `a ≈ b` in a linearly ordered floor ring `R`: `a` lies in the closed interval
`[⌊b⌋, ⌈b⌉]` bounded by the floor and ceiling of `b`. -/
def ApproxEq (a b : R) : Prop :=
  (⌊b⌋ : R) ≤ a ∧ a ≤ (⌈b⌉ : R)

lemma approxEq_def (a b : R) : ApproxEq a b ↔ (⌊b⌋ : R) ≤ a ∧ a ≤ (⌈b⌉ : R) :=
  Iff.rfl

@[grind =]
lemma approxEq_iff (a b : R) : ApproxEq a b ↔ (⌊b⌋ : R) ≤ a ∧ a ≤ (⌈b⌉ : R) :=
  Iff.rfl

/-- Lower floor bound from `ApproxEq a b`. -/
theorem ApproxEq.floor_le {a b : R} (h : ApproxEq a b) : (⌊b⌋ : R) ≤ a :=
  h.1

/-- Upper ceiling bound from `ApproxEq a b`. -/
theorem ApproxEq.le_ceil {a b : R} (h : ApproxEq a b) : a ≤ (⌈b⌉ : R) :=
  h.2

/-- Near-equality is reflexive on every element of `R`. -/
@[simp]
theorem approxEq_self (a : R) : ApproxEq a a :=
  ⟨Int.floor_le a, Int.le_ceil a⟩

/-- Dot-notation reflexivity for `FloorRing.ApproxEq`. -/
protected theorem ApproxEq.rfl {a : R} : ApproxEq a a :=
  approxEq_self a

/-- Every integer cast is nearly equal to itself. -/
theorem approxEq_intCast_self (n : ℤ) : ApproxEq (n : R) (n : R) :=
  approxEq_self (n : R)

/-- Near-equality is transitive: if `a ≈ b` and `b ≈ c`, then `a ≈ c`. -/
theorem ApproxEq.trans {a b c : R} (hab : ApproxEq a b) (hbc : ApproxEq b c) :
    ApproxEq a c := by
  refine ⟨?_, ?_⟩
  · have hfl : ⌊c⌋ ≤ ⌊b⌋ := Int.le_floor.mpr hbc.1
    exact ((FloorRing.intCast_le_iff (α := R)).mpr hfl).trans hab.1
  · have hcl : ⌈b⌉ ≤ ⌈c⌉ := Int.ceil_le.mpr hbc.2
    exact hab.2.trans ((FloorRing.intCast_le_iff (α := R)).mpr hcl)

/-- An integer cast `(m : R)` is nearly equal to `b` iff `⌊b⌋ ≤ m ≤ ⌈b⌉` in `ℤ`. -/
@[simp, grind =]
theorem intCast_approxEq_iff (m : ℤ) (b : R) :
    ApproxEq (m : R) b ↔ ⌊b⌋ ≤ m ∧ m ≤ ⌈b⌉ := by
  rw [approxEq_def, FloorRing.intCast_le_iff, FloorRing.intCast_le_iff]

/-- Integer lower-bound transfer: if `(l : R) ≤ b` (`l : ℤ`) and `(x : R)` is nearly equal to `b`,
then `l ≤ x`. -/
theorem le_of_intCast_le_of_approxEq {x l : ℤ} {b : R}
    (hl : (l : R) ≤ b) (hx : ApproxEq (x : R) b) : l ≤ x :=
  (Int.le_floor.mpr hl).trans ((intCast_approxEq_iff x b).mp hx).1

/-- Integer upper-bound transfer: if `(x : R)` is nearly equal to `b` and `b ≤ (u : R)` (`u : ℤ`),
then `x ≤ u`. -/
theorem le_of_approxEq_of_le_intCast {x u : ℤ} {b : R}
    (hx : ApproxEq (x : R) b) (hu : b ≤ (u : R)) : x ≤ u :=
  ((intCast_approxEq_iff x b).mp hx).2.trans (Int.ceil_le.mpr hu)

/-- An element `a : R` is nearly equal to an integer cast `(n : R)` iff `a = n`. -/
@[simp high, grind =]
theorem approxEq_intCast_iff (a : R) (n : ℤ) :
    ApproxEq a (n : R) ↔ a = (n : R) := by
  rw [approxEq_def, Int.floor_intCast, Int.ceil_intCast, le_antisymm_iff, and_comm]

/-- Two integer casts in `R` are nearly equal iff the integers are equal. -/
@[grind =]
theorem intCast_approxEq_intCast_iff (m n : ℤ) :
    ApproxEq (m : R) (n : R) ↔ m = n := by
  simp

end BasicFloorRing

/-! ### 2. Field casts, positive-integer scaling, and non-symmetry witnesses -/

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Casting from `ℚ` to any linearly ordered floor field `K` (such as `ℝ`) preserves and reflects
`FloorRing.ApproxEq`. -/
@[simp, norm_cast]
theorem approxEq_ratCast_iff (a b : ℚ) :
    ApproxEq (a : K) (b : K) ↔ ApproxEq a b := by
  rw [approxEq_def, approxEq_def, Rat.floor_cast, Rat.ceil_cast]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

/-- Dividing by a positive natural number `n > 0` preserves `FloorRing.ApproxEq` in any linearly
ordered floor field. -/
theorem ApproxEq.div_natCast {a b : K} {n : ℕ} (hn : 0 < n) (h : ApproxEq a b) :
    ApproxEq (a / (n : K)) (b / (n : K)) := by
  have hnK : (0 : K) < (n : K) := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_⟩
  · set q : ℤ := ⌊b / (n : K)⌋
    have hqb : ((q * (n : ℤ) : ℤ) : K) ≤ b := by
      rw [Int.cast_mul, Int.cast_natCast]
      exact (le_div_iff₀ hnK).mp (Int.floor_le (b / (n : K)))
    have hqa : ((q * (n : ℤ) : ℤ) : K) ≤ a :=
      ((FloorRing.intCast_le_iff (α := K)).mpr (Int.le_floor.mpr hqb)).trans h.1
    rw [Int.cast_mul, Int.cast_natCast] at hqa
    exact (le_div_iff₀ hnK).mpr hqa
  · set u : ℤ := ⌈b / (n : K)⌉
    have hbu : b ≤ ((u * (n : ℤ) : ℤ) : K) := by
      rw [Int.cast_mul, Int.cast_natCast]
      exact (div_le_iff₀ hnK).mp (Int.le_ceil (b / (n : K)))
    have hau : a ≤ ((u * (n : ℤ) : ℤ) : K) :=
      h.2.trans ((FloorRing.intCast_le_iff (α := K)).mpr (Int.ceil_le.mpr hbu))
    rw [Int.cast_mul, Int.cast_natCast] at hau
    exact (div_le_iff₀ hnK).mpr hau

/-- Non-symmetry witness over `ℚ`: `1 ≈ 1 / 2`, whereas `1 / 2` is not nearly equal to `1`. -/
theorem approxEq_one_one_half_rat_and_not_symm :
    ApproxEq (1 : ℚ) (1 / 2) ∧ ¬ ApproxEq (1 / 2 : ℚ) 1 := by
  constructor
  · rw [approxEq_def]
    have hf : ⌊(1 / 2 : ℚ)⌋ = 0 := by norm_num
    have hc : ⌈(1 / 2 : ℚ)⌉ = 1 := by norm_num
    rw [hf, hc]
    norm_num
  · rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) by norm_num, approxEq_intCast_iff]
    norm_num

/-- Non-symmetry witness over `ℝ`: `1 ≈ 1 / 2`, whereas `1 / 2` is not nearly equal to `1`. -/
theorem approxEq_one_one_half_real_and_not_symm :
    ApproxEq (1 : ℝ) (1 / 2) ∧ ¬ ApproxEq (1 / 2 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simpa using (approxEq_ratCast_iff (K := ℝ) 1 (1 / 2)).mpr
      approxEq_one_one_half_rat_and_not_symm.1
  · simpa using mt (approxEq_ratCast_iff (K := ℝ) (1 / 2) 1).mp
      approxEq_one_one_half_rat_and_not_symm.2

end OrderedField

/-! ### 3. Single-element linear and quadratic peeling lemmas -/

/-- Exact integer inequality characterization of `(x : ℚ) ≈ (A : ℚ) / m` for `0 < m`:
`x ≈ A / m` holds if and only if `(x - 1) * m < A < (x + 1) * m`. -/
theorem intCast_approxEq_div_iff {x A m : ℤ} (hm : 0 < m) :
    ApproxEq (x : ℚ) ((A : ℚ) / (m : ℚ)) ↔ (x - 1) * m < A ∧ A < (x + 1) * m := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Int.cast_pos.mpr hm
  have hfl : ⌊(A : ℚ) / (m : ℚ)⌋ ≤ x ↔ A < (x + 1) * m := by
    rw [← not_lt, Int.lt_iff_add_one_le, Int.le_floor, not_le, div_lt_iff₀ hmQ,
      ← Int.cast_mul, Int.cast_lt]
  have hcl : x ≤ ⌈(A : ℚ) / (m : ℚ)⌉ ↔ (x - 1) * m < A := by
    rw [← not_lt, show (⌈(A : ℚ) / (m : ℚ)⌉ < x ↔ ⌈(A : ℚ) / (m : ℚ)⌉ ≤ x - 1) by omega,
      Int.ceil_le, not_le, lt_div_iff₀ hmQ, ← Int.cast_mul, Int.cast_lt]
  rw [intCast_approxEq_iff, hfl, hcl, and_comm]

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * ((Nat.choose n 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast
    ring

/-- **Linear single-element peeling.** If `p > 0`, `d₀ ≈ D / (p + 1)`, and `x ≈ (D - d₀) / p`
(`D, d₀, x : ℤ`), then `x ≈ D / (p + 1)`. -/
theorem approxEq_peel_step {p : ℕ} (hp : 0 < p) {D d₀ x : ℤ}
    (hd₀ : FloorRing.ApproxEq (d₀ : ℚ) ((D : ℚ) / (p + 1 : ℕ)))
    (hx : FloorRing.ApproxEq (x : ℚ) (((D - d₀ : ℤ) : ℚ) / (p : ℕ))) :
    FloorRing.ApproxEq (x : ℚ) ((D : ℚ) / (p + 1 : ℕ)) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hp1Z : (0 : ℤ) < ((p + 1 : ℕ) : ℤ) := by omega
  rw [← Int.cast_natCast (p + 1), intCast_approxEq_div_iff hp1Z] at hd₀ ⊢
  rw [← Int.cast_natCast p, intCast_approxEq_div_iff hpZ] at hx
  push_cast at hd₀ hx ⊢
  rcases hd₀ with ⟨hd₀_lo, hd₀_hi⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have h1 : (d₀ - 1) * ((p : ℤ) + 1) + 1 ≤ D := by linarith
  have h2 : D ≤ (d₀ + 1) * ((p : ℤ) + 1) - 1 := by linarith
  have h3 : (x - 1) * (p : ℤ) + 1 ≤ D - d₀ := by linarith
  have h4 : D - d₀ ≤ (x + 1) * (p : ℤ) - 1 := by linarith
  constructor <;> nlinarith

/-- **Quadratic pair-peeling (cross-edges).** If `p > 0`, `0 ≤ M`, `e ≈ 2M / (p + 1)`, and
`x ≈ e / p` (`M, e, x : ℤ`), then `x ≈ M / (p + 1).choose 2`. -/
theorem approxEq_pair_peel_cross {p : ℕ} (hp : 0 < p) {M e x : ℤ} (hM : 0 ≤ M)
    (he : FloorRing.ApproxEq (e : ℚ) ((2 * M : ℚ) / (p + 1 : ℕ)))
    (hx : FloorRing.ApproxEq (x : ℚ) ((e : ℚ) / (p : ℕ))) :
    FloorRing.ApproxEq (x : ℚ) ((M : ℚ) / (Nat.choose (p + 1) 2 : ℕ)) := by
  lift M to ℕ using hM
  set N : ℤ := ((Nat.choose (p + 1) 2 : ℕ) : ℤ)
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hp1Z : (0 : ℤ) < ((p + 1 : ℕ) : ℤ) := by omega
  have hchoose_two : 2 * N = ((p : ℤ) + 1) * (p : ℤ) := by
    simpa [N] using two_mul_choose_two_int (p + 1)
  have hchoose_pos : (0 : ℤ) < N := by nlinarith
  have he' : FloorRing.ApproxEq (e : ℚ) (((2 * (M : ℤ) : ℤ) : ℚ) / (((p + 1 : ℕ) : ℤ) : ℚ)) := by
    simpa using he
  rw [intCast_approxEq_div_iff hp1Z] at he'
  rw [← Int.cast_natCast p, intCast_approxEq_div_iff hpZ] at hx
  rw [← Int.cast_natCast (Nat.choose (p + 1) 2), intCast_approxEq_div_iff hchoose_pos]
  push_cast at he' hx ⊢
  rcases he' with ⟨he_lo, he_hi⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have h1 : (x - 1) * (p : ℤ) ≤ e - 1 := by linarith
  have h2 : e + 1 ≤ (x + 1) * (p : ℤ) := by linarith
  have hp1_nonneg : (0 : ℤ) ≤ (p : ℤ) + 1 := by linarith
  constructor
  · have hm1 : ((x - 1) * (p : ℤ)) * ((p : ℤ) + 1) ≤ (e - 1) * ((p : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right h1 hp1_nonneg
    have hid1 : ((x - 1) * (p : ℤ)) * ((p : ℤ) + 1) = 2 * ((x - 1) * N) := by
      calc
        ((x - 1) * (p : ℤ)) * ((p : ℤ) + 1) = (x - 1) * (((p : ℤ) + 1) * (p : ℤ)) := by ring
        _ = (x - 1) * (2 * N) := by rw [← hchoose_two]
        _ = 2 * ((x - 1) * N) := by ring
    linarith
  · have hm2 : (e + 1) * ((p : ℤ) + 1) ≤ ((x + 1) * (p : ℤ)) * ((p : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right h2 hp1_nonneg
    have hid2 : ((x + 1) * (p : ℤ)) * ((p : ℤ) + 1) = 2 * ((x + 1) * N) := by
      calc
        ((x + 1) * (p : ℤ)) * ((p : ℤ) + 1) = (x + 1) * (((p : ℤ) + 1) * (p : ℤ)) := by ring
        _ = (x + 1) * (2 * N) := by rw [← hchoose_two]
        _ = 2 * ((x + 1) * N) := by ring
    linarith

/-- **Quadratic pair-peeling (residual pairs).** If `2 ≤ p`, `0 ≤ M`, `e ≈ 2M / (p + 1)`, and
`x ≈ (M - e) / p.choose 2` (`M, e, x : ℤ`), then `x ≈ M / (p + 1).choose 2`. -/
theorem approxEq_pair_peel_rem {p : ℕ} (hp : 2 ≤ p) {M e x : ℤ} (hM : 0 ≤ M)
    (he : FloorRing.ApproxEq (e : ℚ) ((2 * M : ℚ) / (p + 1 : ℕ)))
    (hx : FloorRing.ApproxEq (x : ℚ) (((M - e : ℤ) : ℚ) / (Nat.choose p 2 : ℕ))) :
    FloorRing.ApproxEq (x : ℚ) ((M : ℚ) / (Nat.choose (p + 1) 2 : ℕ)) := by
  lift M to ℕ using hM
  set N : ℤ := ((Nat.choose (p + 1) 2 : ℕ) : ℤ)
  set K : ℤ := ((Nat.choose p 2 : ℕ) : ℤ)
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hp1Z : (0 : ℤ) < ((p + 1 : ℕ) : ℤ) := by omega
  have hchoose_p1 : 2 * N = ((p : ℤ) + 1) * (p : ℤ) := by
    simpa [N] using two_mul_choose_two_int (p + 1)
  have hchoose_p : 2 * K = (p : ℤ) * ((p : ℤ) - 1) :=
    two_mul_choose_two_int p
  have hchoose_p1_pos : (0 : ℤ) < N := by nlinarith
  have hchoose_p_pos : (0 : ℤ) < K := by nlinarith
  have hKN : K * (2 * ((p : ℤ) + 1)) = 2 * N * ((p : ℤ) - 1) := by
    calc
      K * (2 * ((p : ℤ) + 1)) = (2 * K) * ((p : ℤ) + 1) := by ring
      _ = (((p : ℤ) + 1) * (p : ℤ)) * ((p : ℤ) - 1) := by rw [hchoose_p]; ring
      _ = 2 * N * ((p : ℤ) - 1) := by rw [← hchoose_p1]
  have he' : FloorRing.ApproxEq (e : ℚ) (((2 * (M : ℤ) : ℤ) : ℚ) / (((p + 1 : ℕ) : ℤ) : ℚ)) := by
    simpa using he
  rw [intCast_approxEq_div_iff hp1Z] at he'
  rw [← Int.cast_natCast (Nat.choose p 2), intCast_approxEq_div_iff hchoose_p_pos] at hx
  rw [← Int.cast_natCast (Nat.choose (p + 1) 2), intCast_approxEq_div_iff hchoose_p1_pos]
  push_cast at he' hx ⊢
  rcases he' with ⟨he_lo, he_hi⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have h1 : (e - 1) * ((p : ℤ) + 1) + 1 ≤ 2 * (M : ℤ) := by linarith
  have h2 : 2 * (M : ℤ) ≤ (e + 1) * ((p : ℤ) + 1) - 1 := by linarith
  have h3 : (x - 1) * K + 1 ≤ (M : ℤ) - e := by linarith
  have h4 : (M : ℤ) - e ≤ (x + 1) * K - 1 := by linarith
  have hp1_nonneg : (0 : ℤ) ≤ 2 * ((p : ℤ) + 1) := by linarith
  constructor
  · have hm3 : ((x - 1) * K + 1) * (2 * ((p : ℤ) + 1)) ≤
        ((M : ℤ) - e) * (2 * ((p : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_right h3 hp1_nonneg
    have hid3 : ((x - 1) * K + 1) * (2 * ((p : ℤ) + 1)) =
        (x - 1) * (2 * N * ((p : ℤ) - 1)) + 2 * ((p : ℤ) + 1) := by
      calc
        ((x - 1) * K + 1) * (2 * ((p : ℤ) + 1))
          = (x - 1) * (K * (2 * ((p : ℤ) + 1))) + 2 * ((p : ℤ) + 1) := by ring
        _ = (x - 1) * (2 * N * ((p : ℤ) - 1)) + 2 * ((p : ℤ) + 1) := by rw [hKN]
    rw [hid3] at hm3
    nlinarith
  · have hm4 : ((M : ℤ) - e) * (2 * ((p : ℤ) + 1)) ≤
        ((x + 1) * K - 1) * (2 * ((p : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_right h4 hp1_nonneg
    have hid4 : ((x + 1) * K - 1) * (2 * ((p : ℤ) + 1)) =
        (x + 1) * (2 * N * ((p : ℤ) - 1)) - 2 * ((p : ℤ) + 1) := by
      calc
        ((x + 1) * K - 1) * (2 * ((p : ℤ) + 1))
          = (x + 1) * (K * (2 * ((p : ℤ) + 1))) - 2 * ((p : ℤ) + 1) := by ring
        _ = (x + 1) * (2 * N * ((p : ℤ) - 1)) - 2 * ((p : ℤ) + 1) := by rw [hKN]
    rw [hid4] at hm4
    nlinarith

/-- **Base-case pair-peeling (`p = 1`).** If `e ≈ 2M / (1 + 1)` (`M, e : ℤ`), then `e = M`. -/
theorem eq_of_approxEq_pair_peel_one {M e : ℤ}
    (he : FloorRing.ApproxEq (e : ℚ) ((2 * M : ℚ) / (1 + 1 : ℕ))) :
    e = M := by
  have hdiv : ((2 * M : ℚ) / (1 + 1 : ℕ)) = (M : ℚ) := by
    push_cast
    ring
  rw [hdiv, intCast_approxEq_intCast_iff] at he
  exact he

end FloorRing

/-! ### 4. Rational matrix integer rounding via circulation rounding -/

namespace Matrix

open Finset

section CirculationRounding

private inductive RoundingVertex (ι : Type*) (κ : Type*)
  | source
  | row (i : ι)
  | col (j : κ)
  | sink

private def roundingVertexEquiv (ι κ : Type*) :
    RoundingVertex ι κ ≃ Unit ⊕ ι ⊕ κ ⊕ Unit where
  toFun
    | .source => .inl ()
    | .row i => .inr (.inl i)
    | .col j => .inr (.inr (.inl j))
    | .sink => .inr (.inr (.inr ()))
  invFun
    | .inl () => .source
    | .inr (.inl i) => .row i
    | .inr (.inr (.inl j)) => .col j
    | .inr (.inr (.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | j | ⟨⟩ <;> rfl

private instance instFintypeRoundingVertex {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Fintype (RoundingVertex ι κ) :=
  Fintype.ofEquiv (Unit ⊕ ι ⊕ κ ⊕ Unit) (roundingVertexEquiv ι κ).symm

private lemma sum_roundingVertex {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (f : RoundingVertex ι κ → M) :
    ∑ v : RoundingVertex ι κ, f v =
      f .source + (∑ i : ι, f (.row i)) + (∑ j : κ, f (.col j)) + f .sink := by
  rw [← (roundingVertexEquiv ι κ).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private def RoundingArrow (ι κ : Type*) : RoundingVertex ι κ → RoundingVertex ι κ → Type
  | .source, .row _ | .row _, .col _ | .col _, .sink | .sink, .source => PUnit
  | _, _ => PEmpty

private instance instFintypeRoundingArrow (ι κ : Type*) :
    ∀ u v : RoundingVertex ι κ, Fintype (RoundingArrow ι κ u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink | .sink, .source =>
    inferInstanceAs (Fintype PUnit)
  | .source, .source | .source, .col _ | .source, .sink
  | .row _, .source | .row _, .row _ | .row _, .sink
  | .col _, .source | .col _, .row _ | .col _, .col _
  | .sink, .row _ | .sink, .col _ | .sink, .sink =>
    inferInstanceAs (Fintype PEmpty)

section ArrowSums

variable {ι κ M : Type*} [AddCommMonoid M]

@[simp]
private lemma sum_roundingArrow_src_row (i : ι)
    (g : RoundingArrow ι κ .source (.row i) → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_roundingArrow_row_col (i : ι) (j : κ)
    (g : RoundingArrow ι κ (.row i) (.col j) → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_roundingArrow_col_sink (j : κ)
    (g : RoundingArrow ι κ (.col j) .sink → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_roundingArrow_sink_src
    (g : RoundingArrow ι κ .sink .source → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_roundingArrow_src_src (g : RoundingArrow ι κ .source .source → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_src_col (j : κ) (g : RoundingArrow ι κ .source (.col j) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_src_sink (g : RoundingArrow ι κ .source .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_row_src (i : ι) (g : RoundingArrow ι κ (.row i) .source → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_row_row (i i' : ι)
    (g : RoundingArrow ι κ (.row i) (.row i') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_row_sink (i : ι) (g : RoundingArrow ι κ (.row i) .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_col_src (j : κ) (g : RoundingArrow ι κ (.col j) .source → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_col_row (j : κ) (i : ι)
    (g : RoundingArrow ι κ (.col j) (.row i) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_col_col (j j' : κ)
    (g : RoundingArrow ι κ (.col j) (.col j') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_sink_row (i : ι) (g : RoundingArrow ι κ .sink (.row i) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_sink_col (j : κ) (g : RoundingArrow ι κ .sink (.col j) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_roundingArrow_sink_sink (g : RoundingArrow ι κ .sink .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

end ArrowSums

private lemma excessAt_rounding_source {ι κ K : Type*} [Fintype ι] [Fintype κ] [AddCommGroup K]
    (f : TauCeti.Assignment (RoundingArrow ι κ) K) :
    TauCeti.excessAt f .source =
      f (x := .sink) (y := .source) PUnit.unit -
        ∑ i : ι, f (x := .source) (y := .row i) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_roundingVertex]

private lemma excessAt_rounding_row {ι κ K : Type*} [Fintype ι] [Fintype κ] [AddCommGroup K]
    (f : TauCeti.Assignment (RoundingArrow ι κ) K) (i : ι) :
    TauCeti.excessAt f (.row i) =
      f (x := .source) (y := .row i) PUnit.unit -
        ∑ j : κ, f (x := .row i) (y := .col j) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_roundingVertex]

private lemma excessAt_rounding_col {ι κ K : Type*} [Fintype ι] [Fintype κ] [AddCommGroup K]
    (f : TauCeti.Assignment (RoundingArrow ι κ) K) (j : κ) :
    TauCeti.excessAt f (.col j) =
      (∑ i : ι, f (x := .row i) (y := .col j) PUnit.unit) -
        f (x := .col j) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_roundingVertex]

private lemma excessAt_rounding_sink {ι κ K : Type*} [Fintype ι] [Fintype κ] [AddCommGroup K]
    (f : TauCeti.Assignment (RoundingArrow ι κ) K) :
    TauCeti.excessAt f .sink =
      (∑ j : κ, f (x := .col j) (y := .sink) PUnit.unit) -
        f (x := .sink) (y := .source) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_roundingVertex]

/-- **Simultaneous entry, row-sum, column-sum, and total-sum rational matrix rounding.**
Every finite rational matrix `A : Matrix ι κ ℚ` admits an integer matrix `B : Matrix ι κ ℤ` whose
entries, row sums, column sums, and total sum are simultaneously nearly equal to those of `A`. -/
theorem exists_int_approxEq_row_col_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) :
    ∃ B : Matrix ι κ ℤ,
      (∀ i j, FloorRing.ApproxEq (B i j : ℚ) (A i j)) ∧
      (∀ i, FloorRing.ApproxEq (∑ j, (B i j : ℚ)) (∑ j, A i j)) ∧
      (∀ j, FloorRing.ApproxEq (∑ i, (B i j : ℚ)) (∑ i, A i j)) ∧
      FloorRing.ApproxEq (∑ i, ∑ j, (B i j : ℚ)) (∑ i, ∑ j, A i j) := by
  let f : TauCeti.Assignment (RoundingArrow ι κ) ℚ := fun ⦃u v⦄ e ↦
    match u, v, e with
    | .source, .row i, _ => ∑ j : κ, A i j
    | .row i, .col j, _ => A i j
    | .col j, .sink, _ => ∑ i : ι, A i j
    | .sink, .source, _ => ∑ i : ι, ∑ j : κ, A i j
  have hf : TauCeti.IsCirculation f := by
    rw [TauCeti.isCirculation_iff]
    intro v
    cases v with
    | source =>
      rw [excessAt_rounding_source]
      exact sub_self _
    | row i =>
      rw [excessAt_rounding_row]
      exact sub_self _
    | col j =>
      rw [excessAt_rounding_col]
      exact sub_self _
    | sink =>
      rw [excessAt_rounding_sink]
      dsimp only [f]
      rw [sum_comm, sub_self]
  obtain ⟨g, hcirc, hround⟩ := TauCeti.exists_integerRounding_isCirculation f hf
  rw [TauCeti.isCirculation_iff] at hcirc
  let B : Matrix ι κ ℤ := Matrix.of fun i j ↦ g (x := .row i) (y := .col j) PUnit.unit
  have hrow (i : ι) : ∑ j : κ, B i j = g (x := .source) (y := .row i) PUnit.unit := by
    have h := hcirc (.row i)
    rw [excessAt_rounding_row] at h
    exact (sub_eq_zero.mp h).symm
  have hcol (j : κ) : ∑ i : ι, B i j = g (x := .col j) (y := .sink) PUnit.unit := by
    have h := hcirc (.col j)
    rw [excessAt_rounding_col] at h
    exact sub_eq_zero.mp h
  have htot : ∑ i : ι, ∑ j : κ, B i j = g (x := .sink) (y := .source) PUnit.unit := by
    have h := hcirc .source
    rw [excessAt_rounding_source] at h
    calc
      ∑ i : ι, ∑ j : κ, B i j
        = ∑ i : ι, g (x := .source) (y := .row i) PUnit.unit :=
          sum_congr rfl fun i _ ↦ hrow i
      _ = g (x := .sink) (y := .source) PUnit.unit := (sub_eq_zero.mp h).symm
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [FloorRing.intCast_approxEq_iff]
    exact hround (x := .row i) (y := .col j) PUnit.unit
  · intro i
    rw [← Int.cast_sum, hrow i, FloorRing.intCast_approxEq_iff]
    exact hround (x := .source) (y := .row i) PUnit.unit
  · intro j
    rw [← Int.cast_sum, hcol j, FloorRing.intCast_approxEq_iff]
    exact hround (x := .col j) (y := .sink) PUnit.unit
  · simp_rw [← Int.cast_sum]
    rw [htot, FloorRing.intCast_approxEq_iff]
    exact hround (x := .sink) (y := .source) PUnit.unit

/-- **Bounded nonnegative rational matrix rounding.**
If `0 ≤ A i j ≤ U i j` (`U : Matrix ι κ ℕ`) for all `i, j`, there exists a natural-number matrix
`B : Matrix ι κ ℕ` with `B i j ≤ U i j` whose entries, row sums, column sums, and total sum are
simultaneously nearly equal to those of `A`. -/
theorem exists_nat_le_approxEq_row_col_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (U : Matrix ι κ ℕ)
    (h0 : ∀ i j, 0 ≤ A i j) (hU : ∀ i j, A i j ≤ U i j) :
    ∃ B : Matrix ι κ ℕ,
      (∀ i j, B i j ≤ U i j) ∧
      (∀ i j, FloorRing.ApproxEq (B i j : ℚ) (A i j)) ∧
      (∀ i, FloorRing.ApproxEq (∑ j, ((B i j : ℕ) : ℚ)) (∑ j, A i j)) ∧
      (∀ j, FloorRing.ApproxEq (∑ i, ((B i j : ℕ) : ℚ)) (∑ i, A i j)) ∧
      FloorRing.ApproxEq (∑ i, ∑ j, ((B i j : ℕ) : ℚ)) (∑ i, ∑ j, A i j) := by
  obtain ⟨BZ, hentry, hrow, hcol, htot⟩ := exists_int_approxEq_row_col_sum A
  have hBZ_nonneg (i : ι) (j : κ) : 0 ≤ BZ i j :=
    FloorRing.le_of_intCast_le_of_approxEq (by simpa using h0 i j) (hentry i j)
  have hBZ_le (i : ι) (j : κ) : BZ i j ≤ (U i j : ℤ) :=
    FloorRing.le_of_approxEq_of_le_intCast (hentry i j) (by simpa using hU i j)
  let B : Matrix ι κ ℕ := Matrix.of fun i j ↦ (BZ i j).toNat
  have hcastQ (i : ι) (j : κ) : ((B i j : ℕ) : ℚ) = (BZ i j : ℚ) := by
    have hZ : ((B i j : ℕ) : ℤ) = BZ i j := Int.toNat_of_nonneg (hBZ_nonneg i j)
    exact_mod_cast hZ
  refine ⟨B, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · exact (Int.toNat_le).mpr (hBZ_le i j)
  · rw [hcastQ i j]
    exact hentry i j
  · simp_rw [hcastQ]
    exact hrow i
  · simp_rw [hcastQ]
    exact hcol j
  · simp_rw [hcastQ]
    exact htot

end CirculationRounding

/-! ### 5. Concrete non-vacuity benchmark on `Fin 2 × Fin 3` -/

private def benchmarkRoundingMatrix : Matrix (Fin 2) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 3
    | 1, 2 => 2 / 3

/-- Concrete `Fin 2 × Fin 3` non-vacuity benchmark: there exists a nonnegative `[0, 1]`-bounded
`2 × 3` rational matrix `A` admitting a `{0, 1}` integer rounding with total sum `3`, column-`0`
sum `1`, and row sums in `{1, 2}`, whereas naïve entrywise floor rounding yields total sum `0` and
violates total-sum near-equality. -/
theorem exists_fin_two_three_rounding_benchmark :
    ∃ A : Matrix (Fin 2) (Fin 3) ℚ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) ∧
      (∃ B : Matrix (Fin 2) (Fin 3) ℕ,
        (∀ i j, B i j ≤ 1) ∧
        (∀ i, 1 ≤ ∑ j, B i j ∧ ∑ j, B i j ≤ 2) ∧
        ∑ i, B i 0 = 1 ∧
        ∑ i, ∑ j, B i j = 3) ∧
      ¬ FloorRing.ApproxEq
          (∑ i : Fin 2, ∑ j : Fin 3, (⌊A i j⌋ : ℚ))
          (∑ i : Fin 2, ∑ j : Fin 3, A i j) := by
  let U : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of fun _ _ ↦ 1
  have h0 (i : Fin 2) (j : Fin 3) : 0 ≤ benchmarkRoundingMatrix i j := by
    fin_cases i <;> fin_cases j <;> norm_num [benchmarkRoundingMatrix]
  have hU (i : Fin 2) (j : Fin 3) : benchmarkRoundingMatrix i j ≤ U i j := by
    fin_cases i <;> fin_cases j <;> norm_num [benchmarkRoundingMatrix, U]
  obtain ⟨B, hBU, _, hrow, hcol, htot⟩ :=
    exists_nat_le_approxEq_row_col_sum benchmarkRoundingMatrix U h0 hU
  have hsumA : ∑ i : Fin 2, ∑ j : Fin 3, benchmarkRoundingMatrix i j = ((3 : ℤ) : ℚ) := by
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, benchmarkRoundingMatrix]
  refine ⟨benchmarkRoundingMatrix, fun i j ↦ ⟨h0 i j, by simpa [U] using hU i j⟩,
    ⟨B, hBU, fun i ↦ ?_, ?_, ?_⟩, ?_⟩
  · have hi := hrow i
    have hrowA : ∑ j : Fin 3, benchmarkRoundingMatrix i j = 3 / 2 := by
      fin_cases i <;> norm_num [Fin.sum_univ_three, benchmarkRoundingMatrix]
    rw [hrowA, ← Nat.cast_sum, ← Int.cast_natCast, FloorRing.intCast_approxEq_iff] at hi
    have hfl : ⌊(3 / 2 : ℚ)⌋ = 1 := by norm_num
    have hcl : ⌈(3 / 2 : ℚ)⌉ = 2 := by norm_num
    rw [hfl, hcl] at hi
    omega
  · have hc0 := hcol 0
    have hcol0 : ∑ i : Fin 2, benchmarkRoundingMatrix i 0 = ((1 : ℤ) : ℚ) := by
      norm_num [Fin.sum_univ_two, benchmarkRoundingMatrix]
    rw [hcol0, ← Nat.cast_sum, ← Int.cast_natCast, FloorRing.intCast_approxEq_intCast_iff] at hc0
    omega
  · simp_rw [← Nat.cast_sum] at htot
    rw [hsumA, ← Int.cast_natCast, FloorRing.intCast_approxEq_intCast_iff] at htot
    omega
  · have hfloor_sum : ∑ i : Fin 2, ∑ j : Fin 3, (⌊benchmarkRoundingMatrix i j⌋ : ℚ) = 0 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [benchmarkRoundingMatrix]
    rw [hfloor_sum, hsumA, FloorRing.approxEq_intCast_iff]
    norm_num

end Matrix
