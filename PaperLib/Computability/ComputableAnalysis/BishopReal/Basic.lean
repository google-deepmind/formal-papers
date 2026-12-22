module

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Rat

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Constructive Bishop Real Numbers: Order, Equivalence, and Splitting

This module defines constructive Bishop real numbers `BishopReal` as regular dyadic Cauchy
sequences of constructive rational fractions `BishopReal.BishopRat` satisfying
`|(x.seq m - x.seq n)| ≤ 2^{-m}` for all `m ≤ n`, under standard Lean axioms (without
`Classical.choice`).

We construct the canonical rational, natural, and integer embeddings (`ofRat`, `0`, `1`,
`NatCast`, `IntCast`), the equality/equivalence relation `x ≈ y` (`|x_n - y_n| ≤ 2 · 2^{-n}`)
with its cross-index (`2^{-m} + 2^{-n}`) and eventual (`2^{-k}`) characterizations, the
affirmative strict order `x < y` (`∃ n, 2 · 2^{-n} < y_n - x_n`), the weak order `x ≤ y`
(`¬ (y < x)`), and the constructive apartness relation `Apart x y` (`x < y ∨ y < x`). We establish
persistence of positive rational gaps, equivalence invariance, order laws, tightness of apartness,
cotransitivity, rational density, Archimedean bounds, and constructive `Bool`-valued comparison
splitting in `Type` (`cotransSplit`) via bounded decidable search.

## Main declarations

- `BishopReal`, `BishopReal.ofRat`, `BishopReal.ofRat_zero`, `BishopReal.ofRat_one`,
  `BishopReal.ofRat_natCast`, `BishopReal.ofRat_intCast`: regular dyadic Cauchy sequences and
  constant-sequence embeddings.
- `BishopReal.Equiv`, `BishopReal.instSetoidBishopReal`, `BishopReal.equiv_def`,
  `BishopReal.equiv_iff`, `BishopReal.equiv_refl`, `BishopReal.equiv_symm`,
  `BishopReal.equiv_trans`, `BishopReal.equiv_iff_forall_le_add`,
  `BishopReal.equiv_iff_eventually`: equality modulo dyadic approximation and cross-index /
  eventual characterizations.
- `BishopReal.lt`, `BishopReal.lt_def`, `BishopReal.lt_iff`,
  `BishopReal.lt_iff_exists_pos_gap`, `BishopReal.le`, `BishopReal.le_def`,
  `BishopReal.le_iff`, `BishopReal.not_lt_iff_le`, `BishopReal.Apart`,
  `BishopReal.apart_def`, `BishopReal.apart_iff`: strict order, weak order, and apartness.
- `BishopReal.lt_irrefl`, `BishopReal.lt_asymm`, `BishopReal.lt_trans`,
  `BishopReal.lt_of_lt_of_le`, `BishopReal.lt_of_le_of_lt`, `BishopReal.le_refl`,
  `BishopReal.le_trans`, `BishopReal.le_of_lt`, `BishopReal.le_iff_forall_sub_le`,
  `BishopReal.le_antisymm_equiv`, `BishopReal.equiv_iff_le_and_le`,
  `BishopReal.lt_equiv_congr`, `BishopReal.le_equiv_congr`, `BishopReal.apart_equiv_congr`,
  `BishopReal.cotrans`, `BishopReal.apart_cotrans`, `BishopReal.not_apart_iff_equiv`,
  `BishopReal.equiv_of_not_apart`: constructive order, invariance, tightness, and cotransitivity.
- `BishopReal.ofRat_equiv_ofRat_iff`, `BishopReal.ofRat_lt_ofRat_iff`,
  `BishopReal.ofRat_le_ofRat_iff`, `BishopReal.zero_lt_one`,
  `BishopReal.exists_ofRat_between`, `BishopReal.exists_natCast_gt`,
  `BishopReal.cotransSplit`: compatibility of rational embeddings, density, Archimedean upper
  bounds, and `Type`-valued constructive comparison splitting.

## References

* Douglas S. Bridges, *Monotone convergence theorems equivalent to Markov's principle*,
  arXiv:2606.08863 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.BishopReal

namespace PaperLib

/-- A constructive Bishop real number, represented by a sequence `seq : Nat → BishopRat` of
constructive rational fractions satisfying the dyadic regularity bound
`(seq m - seq n).abs ≤ BishopRat.halfPow m` whenever `m ≤ n`. -/
@[ext]
structure BishopReal where
  /-- The underlying sequence of constructive rational approximations. -/
  seq : Nat → BishopReal.BishopRat
  /-- Dyadic regularity: `|x_m - x_n| ≤ 2^{-m}` for all `m ≤ n`. -/
  regular : ∀ ⦃m n : Nat⦄, m ≤ n → (seq m - seq n).abs ≤ BishopReal.BishopRat.halfPow m

namespace BishopReal

/-! ### Private rational arithmetic helpers -/

private theorem rat_le_of_forall_ge_le_add_nat_mul_halfPow {a b : BishopRat} (C N : Nat)
    (h : ∀ k, N ≤ k → a ≤ b + (C : BishopRat) * BishopRat.halfPow k) : a ≤ b := by
  rw [BishopRat.le_iff_not_lt]
  intro hba
  have hpos : 0 < a - b := BishopRat.sub_pos.mpr hba
  obtain ⟨k₀, hk₀⟩ := BishopRat.exists_nat_mul_halfPow_lt C (a - b) hpos
  let k := max N k₀
  have hk_le : (C : BishopRat) * BishopRat.halfPow k ≤
      (C : BishopRat) * BishopRat.halfPow k₀ :=
    BishopRat.mul_le_mul_of_nonneg_left (BishopRat.halfPow_mono (Nat.le_max_right N k₀))
      ((BishopRat.zero_le_iff _).mpr (Int.natCast_nonneg C))
  have hlt : b + (C : BishopRat) * BishopRat.halfPow k < a := by
    rw [BishopRat.add_comm]
    exact (BishopRat.lt_sub_iff_add_lt _ _ _).mp (BishopRat.lt_of_le_of_lt hk_le hk₀)
  exact BishopRat.lt_irrefl a (BishopRat.lt_of_le_of_lt (h k (Nat.le_max_left N k₀)) hlt)

private theorem rat_abs_sub_three_le (a b c d : BishopRat) :
    (a - d).abs ≤ ((a - b).abs + (b - c).abs) + (c - d).abs :=
  BishopRat.le_trans (BishopRat.abs_sub_le a c d)
    (BishopRat.add_le_add_right (BishopRat.abs_sub_le a b c) (c - d).abs)

private theorem rat_num_four : (4 : BishopRat).num = 4 := rfl

private theorem rat_den_four : (4 : BishopRat).den = 1 := rfl

private theorem rat_num_six : (6 : BishopRat).num = 6 := rfl

private theorem rat_den_six : (6 : BishopRat).den = 1 := rfl

private theorem rat_rearrange_cross (hm : BishopRat) (k : Nat) (hn : BishopRat) :
    (hm + BishopRat.twoMulHalfPow k) + hn ≈ᵣ
      (hm + hn) + (2 : BishopRat) * BishopRat.halfPow k := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_two, BishopRat.den_two,
    BishopRat.num_halfPow, BishopRat.den_halfPow]
  ring

private theorem rat_rearrange_trans (hm hk hn : BishopRat) :
    (hm + hk) + (hk + hn) ≈ᵣ (hm + hn) + (2 : BishopRat) * hk := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_two, BishopRat.den_two]
  ring

private theorem rat_rearrange_ev (m : Nat) (hk : BishopRat) :
    (BishopRat.halfPow m + hk) + BishopRat.halfPow m ≈ᵣ
      BishopRat.twoMulHalfPow m + (1 : BishopRat) * hk := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_one, BishopRat.den_one,
    BishopRat.num_halfPow, BishopRat.den_halfPow]
  ring

private theorem rat_diff_shift_equiv (yn xn ym xm : BishopRat) :
    yn - xn ≈ᵣ (ym - xm) + ((yn - ym) + (xm - xn)) := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_add, BishopRat.den_add]
  ring

private theorem rat_diff_trans_equiv (ym xm zm : BishopRat) :
    (ym - xm) + (zm - ym) ≈ᵣ zm - xm := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_add, BishopRat.den_add]
  ring

private theorem rat_four_halfPow_equiv (m : Nat) :
    (4 : BishopRat) * BishopRat.halfPow m ≈ᵣ
      BishopRat.twoMulHalfPow m + BishopRat.twoMulHalfPow m := by
  simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
    rat_num_four, rat_den_four, BishopRat.num_halfPow, BishopRat.den_halfPow,
    BishopRat.num_add, BishopRat.den_add, BishopRat.num_twoMulHalfPow,
    BishopRat.den_twoMulHalfPow]
  ring

private theorem rat_midpoint_sub_left_equiv (a b : BishopRat) :
    BishopRat.midpoint a b - a ≈ᵣ (b - a) * BishopRat.halfPow 1 := by
  change (a + b) * BishopRat.halfPow 1 - a ≈ᵣ (b - a) * BishopRat.halfPow 1
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_halfPow, BishopRat.den_halfPow]
  ring

private theorem rat_sub_midpoint_right_equiv (a b : BishopRat) :
    b - BishopRat.midpoint a b ≈ᵣ (b - a) * BishopRat.halfPow 1 := by
  change b - (a + b) * BishopRat.halfPow 1 ≈ᵣ (b - a) * BishopRat.halfPow 1
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_halfPow, BishopRat.den_halfPow]
  ring

private theorem rat_twoMulHalfPow_lt_six_half (m : Nat) :
    BishopRat.twoMulHalfPow m <
      ((6 : BishopRat) * BishopRat.halfPow m) * BishopRat.halfPow 1 := by
  simp only [BishopRat.lt_iff, BishopRat.num_twoMulHalfPow, BishopRat.den_twoMulHalfPow,
    BishopRat.num_mul, BishopRat.den_mul, rat_num_six, rat_den_six,
    BishopRat.num_halfPow, BishopRat.den_halfPow]
  have hpow : (1 : Int) ≤ ((2 ^ m : Nat) : Int) := Int.ofNat_le.mpr Nat.one_le_two_pow
  have h1 : (2 ^ 1 : Nat) = 2 := rfl
  rw [h1]
  omega

private theorem rat_midpoint_gaps_of_six_mul_halfPow_lt {a b : BishopRat} {m : Nat}
    (h : (6 : BishopRat) * BishopRat.halfPow m < b - a) :
    BishopRat.twoMulHalfPow m < BishopRat.midpoint a b - a ∧
      BishopRat.twoMulHalfPow m < b - BishopRat.midpoint a b := by
  have hmul : ((6 : BishopRat) * BishopRat.halfPow m) * BishopRat.halfPow 1 <
      (b - a) * BishopRat.halfPow 1 :=
    BishopRat.mul_lt_mul_of_pos_right h (BishopRat.halfPow_pos 1)
  have hbase : BishopRat.twoMulHalfPow m < (b - a) * BishopRat.halfPow 1 :=
    BishopRat.lt_trans (rat_twoMulHalfPow_lt_six_half m) hmul
  exact ⟨BishopRat.lt_equiv_congr_right (BishopRat.equiv_symm (rat_midpoint_sub_left_equiv a b))
      hbase,
    BishopRat.lt_equiv_congr_right (BishopRat.equiv_symm (rat_sub_midpoint_right_equiv a b))
      hbase⟩

/-! ### Symmetric regularity and uniform sequence bounds -/

/-- Reversed-index regularity bound `(x.seq m - x.seq n).abs ≤ BishopRat.halfPow n` when `n ≤ m`. -/
theorem regular_of_ge {x : BishopReal} {m n : Nat} (h : n ≤ m) :
    (x.seq m - x.seq n).abs ≤ BishopRat.halfPow n := by
  rw [BishopRat.abs_sub_comm]
  exact x.regular h

/-- Symmetric regularity bound `(x.seq m - x.seq n).abs ≤ BishopRat.halfPow (min m n)`. -/
theorem regular_min (x : BishopReal) (m n : Nat) :
    (x.seq m - x.seq n).abs ≤ BishopRat.halfPow (min m n) := by
  rcases Nat.le_total m n with h | h
  · rw [Nat.min_eq_left h]
    exact x.regular h
  · rw [Nat.min_eq_right h]
    exact regular_of_ge h

/-- Every term of a regular sequence stays within `1` of its initial term `x.seq 0`. -/
theorem seq_sub_zero_abs_le_one (x : BishopReal) (n : Nat) :
    (x.seq n - x.seq 0).abs ≤ 1 := by
  simpa only [BishopRat.halfPow_zero] using regular_of_ge (x := x) (Nat.zero_le n)

/-- Uniform bound `(x.seq n).abs ≤ (x.seq 0).abs + 1` for all `n : Nat`. -/
theorem abs_seq_le (x : BishopReal) (n : Nat) :
    (x.seq n).abs ≤ (x.seq 0).abs + 1 := by
  have heq : x.seq n ≈ᵣ x.seq 0 + (x.seq n - x.seq 0) := by
    simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
      BishopRat.num_sub, BishopRat.den_sub]
    ring
  have htri : (x.seq n).abs ≤ (x.seq 0).abs + (x.seq n - x.seq 0).abs :=
    BishopRat.le_equiv_congr_left (BishopRat.abs_equiv_congr (BishopRat.equiv_symm heq))
      (BishopRat.abs_add_le (x.seq 0) (x.seq n - x.seq 0))
  exact BishopRat.le_trans htri
    (BishopRat.add_le_add_left (seq_sub_zero_abs_le_one x n) (x.seq 0).abs)

/-! ### Constant rational embedding and standard algebraic casts -/

/-- Canonical embedding of a constructive rational `q : BishopRat` as a constant sequence. -/
@[expose] def ofRat (q : BishopRat) : BishopReal where
  seq := fun _ ↦ q
  regular := by
    intro m _ _
    have hz : (q - q).abs ≈ᵣ 0 :=
      (BishopRat.abs_eq_zero_iff (q - q)).mpr (BishopRat.sub_self_equiv q)
    exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm hz) (BishopRat.halfPow_nonneg m)

/-- Evaluating `ofRat q` at any index `n` returns `q`. -/
@[simp, grind =] theorem seq_ofRat (q : BishopRat) (n : Nat) : (ofRat q).seq n = q := rfl

/-- Additive zero `0 : BishopReal` as the constant sequence `ofRat 0`. -/
instance : Zero BishopReal := ⟨ofRat 0⟩

/-- Multiplicative identity `1 : BishopReal` as the constant sequence `ofRat 1`. -/
instance : One BishopReal := ⟨ofRat 1⟩

/-- Default `Inhabited` witness `0 : BishopReal`. -/
instance : Inhabited BishopReal := ⟨0⟩

/-- Canonical natural-number coercion `Nat → BishopReal`. -/
instance : NatCast BishopReal := ⟨fun n ↦ ofRat (n : BishopRat)⟩

/-- Canonical integer coercion `Int → BishopReal`. -/
instance : IntCast BishopReal := ⟨fun z ↦ ofRat (z : BishopRat)⟩

/-- Evaluating `0 : BishopReal` at index `n` yields `0 : BishopRat`. -/
@[simp, grind =] theorem seq_zero (n : Nat) : (0 : BishopReal).seq n = 0 := rfl

/-- Evaluating `1 : BishopReal` at index `n` yields `1 : BishopRat`. -/
@[simp, grind =] theorem seq_one (n : Nat) : (1 : BishopReal).seq n = 1 := rfl

/-- Evaluating `(k : BishopReal)` at index `n` yields `(k : BishopRat)`. -/
@[simp, grind =] theorem seq_natCast (k n : Nat) : (k : BishopReal).seq n = (k : BishopRat) := rfl

/-- Evaluating `(z : BishopReal)` at index `n` yields `(z : BishopRat)`. -/
@[simp, grind =] theorem seq_intCast (z : Int) (n : Nat) :
    (z : BishopReal).seq n = (z : BishopRat) := rfl

/-- Embedding `0 : BishopRat` yields `0 : BishopReal`. -/
@[simp, grind =] theorem ofRat_zero : ofRat 0 = (0 : BishopReal) := rfl

/-- Embedding `1 : BishopRat` yields `1 : BishopReal`. -/
@[simp, grind =] theorem ofRat_one : ofRat 1 = (1 : BishopReal) := rfl

/-- Embedding `(n : BishopRat)` agrees with `(n : BishopReal)`. -/
@[simp, grind =] theorem ofRat_natCast (n : Nat) : ofRat (n : BishopRat) = (n : BishopReal) := rfl

/-- Embedding `(z : BishopRat)` agrees with `(z : BishopReal)`. -/
@[simp, grind =] theorem ofRat_intCast (z : Int) : ofRat (z : BishopRat) = (z : BishopReal) := rfl

/-! ### Constructive equality (`Equiv`) and cross-index / eventual characterizations -/

/-- Constructive equality on `BishopReal`: `Equiv x y` holds iff
`(x.seq n - y.seq n).abs ≤ BishopRat.twoMulHalfPow n` for every `n : Nat`. -/
@[expose] def Equiv (x y : BishopReal) : Prop :=
  ∀ n : Nat, (x.seq n - y.seq n).abs ≤ BishopRat.twoMulHalfPow n

/-- Reflexivity of `BishopReal.Equiv`. -/
@[refl] theorem equiv_refl (x : BishopReal) : Equiv x x := by
  intro n
  have hz : (x.seq n - x.seq n).abs ≈ᵣ 0 :=
    (BishopRat.abs_eq_zero_iff _).mpr (BishopRat.sub_self_equiv (x.seq n))
  exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm hz)
    (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Symmetry of `BishopReal.Equiv`. -/
@[symm] theorem equiv_symm {x y : BishopReal} (h : Equiv x y) : Equiv y x := by
  intro n
  rw [BishopRat.abs_sub_comm]
  exact h n

private theorem equiv_iff_forall_le_add_aux {x y : BishopReal} :
    Equiv x y ↔ ∀ m n : Nat,
      (x.seq m - y.seq n).abs ≤ BishopRat.halfPow m + BishopRat.halfPow n := by
  constructor
  · intro h m n
    refine rat_le_of_forall_ge_le_add_nat_mul_halfPow 2 (max m n) fun k hk ↦ ?_
    have hmk : m ≤ k := Nat.le_trans (Nat.le_max_left m n) hk
    have hnk : n ≤ k := Nat.le_trans (Nat.le_max_right m n) hk
    have htri := rat_abs_sub_three_le (x.seq m) (x.seq k) (y.seq k) (y.seq n)
    have hsum : ((x.seq m - x.seq k).abs + (x.seq k - y.seq k).abs) +
        (y.seq k - y.seq n).abs ≤
        (BishopRat.halfPow m + BishopRat.twoMulHalfPow k) + BishopRat.halfPow n :=
      BishopRat.add_le_add (BishopRat.add_le_add (x.regular hmk) (h k)) (regular_of_ge hnk)
    exact BishopRat.le_equiv_congr_right
      (rat_rearrange_cross (BishopRat.halfPow m) k (BishopRat.halfPow n))
      (BishopRat.le_trans htri hsum)
  · intro h n
    exact BishopRat.le_equiv_congr_right
      (BishopRat.equiv_symm (BishopRat.twoMulHalfPow_eq_halfPow_add n)) (h n n)

/-- Transitivity of `BishopReal.Equiv`. -/
theorem equiv_trans {x y z : BishopReal} (hxy : Equiv x y) (hyz : Equiv y z) : Equiv x z := by
  rw [equiv_iff_forall_le_add_aux] at hxy hyz ⊢
  intro m n
  refine rat_le_of_forall_ge_le_add_nat_mul_halfPow 2 0 fun k _ ↦ ?_
  have htri := BishopRat.abs_sub_le (x.seq m) (y.seq k) (z.seq n)
  have hsum := BishopRat.add_le_add (hxy m k) (hyz k n)
  exact BishopRat.le_equiv_congr_right
    (rat_rearrange_trans (BishopRat.halfPow m) (BishopRat.halfPow k) (BishopRat.halfPow n))
    (BishopRat.le_trans htri hsum)

/-- `Setoid` instance on `BishopReal` equipping `x ≈ y` with `BishopReal.Equiv`. -/
instance instSetoidBishopReal : Setoid BishopReal where
  r := Equiv
  iseqv := ⟨equiv_refl, @equiv_symm, @equiv_trans⟩

/-- `Trans` instance enabling `calc` chains on `BishopReal.Equiv`. -/
instance : Trans Equiv Equiv Equiv := ⟨@equiv_trans⟩

/-- Definitional expansion of `x ≈ y` on `BishopReal`. -/
theorem equiv_def (x y : BishopReal) :
    (x ≈ y) = (∀ n : Nat, (x.seq n - y.seq n).abs ≤ BishopRat.twoMulHalfPow n) := rfl

/-- Logical characterization of `x ≈ y` on `BishopReal`. -/
theorem equiv_iff (x y : BishopReal) :
    x ≈ y ↔ ∀ n : Nat, (x.seq n - y.seq n).abs ≤ BishopRat.twoMulHalfPow n := Iff.rfl

/-- Symmetric cross-index characterization of equivalence: `x ≈ y` holds iff
`|x_m - y_n| ≤ 2^{-m} + 2^{-n}` for all `m, n : Nat`. -/
theorem equiv_iff_forall_le_add {x y : BishopReal} :
    x ≈ y ↔ ∀ m n : Nat,
      (x.seq m - y.seq n).abs ≤ BishopRat.halfPow m + BishopRat.halfPow n :=
  equiv_iff_forall_le_add_aux

/-- Eventual dyadic Cauchy characterization of equivalence: `x ≈ y` holds iff for every precision
`k : Nat` there exists `N : Nat` such that `|x_n - y_n| ≤ 2^{-k}` for all `n ≥ N`. -/
theorem equiv_iff_eventually {x y : BishopReal} :
    x ≈ y ↔ ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, (x.seq n - y.seq n).abs ≤ BishopRat.halfPow k := by
  constructor
  · intro h k
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have h1 : (x.seq n - y.seq n).abs ≤ BishopRat.twoMulHalfPow (k + 1) :=
      BishopRat.le_trans (h n) (BishopRat.twoMulHalfPow_mono hn)
    exact BishopRat.le_equiv_congr_right (BishopRat.twoMulHalfPow_succ k) h1
  · intro hev m
    refine rat_le_of_forall_ge_le_add_nat_mul_halfPow 1 0 fun k _ ↦ ?_
    obtain ⟨N, hN⟩ := hev k
    let n := max m N
    have hmn : m ≤ n := Nat.le_max_left m N
    have hNn : N ≤ n := Nat.le_max_right m N
    have htri := rat_abs_sub_three_le (x.seq m) (x.seq n) (y.seq n) (y.seq m)
    have hsum : ((x.seq m - x.seq n).abs + (x.seq n - y.seq n).abs) +
        (y.seq n - y.seq m).abs ≤
        (BishopRat.halfPow m + BishopRat.halfPow k) + BishopRat.halfPow m :=
      BishopRat.add_le_add (BishopRat.add_le_add (x.regular hmn) (hN n hNn)) (regular_of_ge hmn)
    exact BishopRat.le_equiv_congr_right (rat_rearrange_ev m (BishopRat.halfPow k))
      (BishopRat.le_trans htri hsum)

/-! ### Strict order, weak order, and apartness -/

/-- Affirmative strict inequality `x < y` on `BishopReal`, witnessed by an index `n : Nat` with
`2 · 2^{-n} < y_n - x_n`. -/
@[expose] def lt (x y : BishopReal) : Prop :=
  ∃ n : Nat, BishopRat.twoMulHalfPow n < y.seq n - x.seq n

/-- `LT` instance on `BishopReal`. -/
instance : LT BishopReal := ⟨lt⟩

/-- Definitional expansion of `x < y` on `BishopReal`. -/
theorem lt_def (x y : BishopReal) :
    (x < y) = (∃ n : Nat, BishopRat.twoMulHalfPow n < y.seq n - x.seq n) := rfl

/-- Logical characterization of `x < y` on `BishopReal`. -/
theorem lt_iff (x y : BishopReal) :
    x < y ↔ ∃ n : Nat, BishopRat.twoMulHalfPow n < y.seq n - x.seq n := Iff.rfl

/-- Quantitative persistence bound: for all `n ≤ m`,
`(y.seq n - x.seq n) - 2 · 2^{-n} ≤ y.seq m - x.seq m`. -/
theorem sub_twoMulHalfPow_le_of_ge {x y : BishopReal} {n m : Nat} (hnm : n ≤ m) :
    (y.seq n - x.seq n) - BishopRat.twoMulHalfPow n ≤ y.seq m - x.seq m := by
  rw [BishopRat.sub_le_iff_le_add]
  have hy : y.seq n - y.seq m ≤ BishopRat.halfPow n :=
    BishopRat.le_trans (BishopRat.le_abs_self _) (y.regular hnm)
  have hx : x.seq m - x.seq n ≤ BishopRat.halfPow n :=
    BishopRat.le_trans (BishopRat.le_abs_self _) (regular_of_ge hnm)
  have herr : (y.seq n - y.seq m) + (x.seq m - x.seq n) ≤ BishopRat.twoMulHalfPow n :=
    BishopRat.le_equiv_congr_right
      (BishopRat.equiv_symm (BishopRat.twoMulHalfPow_eq_halfPow_add n))
      (BishopRat.add_le_add hy hx)
  exact BishopRat.le_equiv_congr_left
    (BishopRat.equiv_symm (rat_diff_shift_equiv (y.seq n) (x.seq n) (y.seq m) (x.seq m)))
    (BishopRat.add_le_add_left herr (y.seq m - x.seq m))

/-- Strict order holds iff there exist `n : Nat` and a strictly positive rational gap `d > 0`
persisting at all indices `m ≥ n` (`d ≤ y_m - x_m`). -/
theorem lt_iff_exists_pos_gap {x y : BishopReal} :
    x < y ↔ ∃ (n : Nat) (d : BishopRat), 0 < d ∧ ∀ m ≥ n, d ≤ y.seq m - x.seq m := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (y.seq n - x.seq n) - BishopRat.twoMulHalfPow n, BishopRat.sub_pos.mpr hn,
      fun m hm ↦ sub_twoMulHalfPow_le_of_ge hm⟩
  · rintro ⟨n, d, hd_pos, hd_le⟩
    obtain ⟨k, hk⟩ := BishopRat.exists_twoMulHalfPow_lt d hd_pos
    let m := max n k
    have hm1 : BishopRat.twoMulHalfPow m ≤ BishopRat.twoMulHalfPow k :=
      BishopRat.twoMulHalfPow_mono (Nat.le_max_right n k)
    have hm2 : d ≤ y.seq m - x.seq m := hd_le m (Nat.le_max_left n k)
    exact ⟨m, BishopRat.lt_of_lt_of_le (BishopRat.lt_of_le_of_lt hm1 hk) hm2⟩

/-- If `x < y`, then for any natural multiplier `C : Nat` there exists `N : Nat` such that
`C · 2^{-m} < y_m - x_m` for every `m ≥ N`. -/
theorem exists_eventually_gt_nat_mul_halfPow_of_lt {x y : BishopReal} (h : x < y) (C : Nat) :
    ∃ N : Nat, ∀ m ≥ N, (C : BishopRat) * BishopRat.halfPow m < y.seq m - x.seq m := by
  obtain ⟨n, d, hd_pos, hd_le⟩ := lt_iff_exists_pos_gap.mp h
  obtain ⟨k, hk⟩ := BishopRat.exists_nat_mul_halfPow_lt C d hd_pos
  refine ⟨max n k, fun m hm ↦ ?_⟩
  have hkm : k ≤ m := Nat.le_trans (Nat.le_max_right n k) hm
  have hnm : n ≤ m := Nat.le_trans (Nat.le_max_left n k) hm
  have hle : (C : BishopRat) * BishopRat.halfPow m ≤ (C : BishopRat) * BishopRat.halfPow k :=
    BishopRat.mul_le_mul_of_nonneg_left (BishopRat.halfPow_mono hkm)
      ((BishopRat.zero_le_iff _).mpr (Int.natCast_nonneg C))
  exact BishopRat.lt_of_lt_of_le (BishopRat.lt_of_le_of_lt hle hk) (hd_le m hnm)

/-- Constructive weak inequality `x ≤ y` defined as `¬ (y < x)`. -/
@[expose] def le (x y : BishopReal) : Prop := ¬ (y < x)

/-- `LE` instance on `BishopReal`. -/
instance : LE BishopReal := ⟨le⟩

/-- Definitional expansion of `x ≤ y` on `BishopReal`. -/
theorem le_def (x y : BishopReal) : (x ≤ y) = ¬ (y < x) := rfl

/-- Logical characterization of `x ≤ y` as `¬ (y < x)`. -/
theorem le_iff (x y : BishopReal) : x ≤ y ↔ ¬ (y < x) := Iff.rfl

/-- Negated strict inequality `¬ (x < y)` is equivalent to `y ≤ x`. -/
theorem not_lt_iff_le {x y : BishopReal} : ¬ (x < y) ↔ y ≤ x := Iff.rfl

/-- Affirmative constructive apartness relation `Apart x y` defined as `x < y ∨ y < x`. -/
@[expose] def Apart (x y : BishopReal) : Prop := x < y ∨ y < x

/-- Definitional expansion of `BishopReal.Apart`. -/
theorem apart_def (x y : BishopReal) : Apart x y = (x < y ∨ y < x) := rfl

/-- Logical characterization of `BishopReal.Apart`. -/
theorem apart_iff (x y : BishopReal) : Apart x y ↔ x < y ∨ y < x := Iff.rfl

/-! ### Order laws, cotransitivity, tightness, and equivalence congruence -/

/-- Strict inequality `<` on `BishopReal` is irreflexive. -/
theorem lt_irrefl (x : BishopReal) : ¬ (x < x) := by
  rintro ⟨n, hn⟩
  have hn0 : BishopRat.twoMulHalfPow n < 0 :=
    BishopRat.lt_equiv_congr_right (BishopRat.sub_self_equiv (x.seq n)) hn
  exact BishopRat.lt_irrefl 0 (BishopRat.lt_trans (BishopRat.twoMulHalfPow_pos n) hn0)

/-- Strict inequality `<` on `BishopReal` is transitive. -/
theorem lt_trans {x y z : BishopReal} (hxy : x < y) (hyz : y < z) : x < z := by
  obtain ⟨N₁, h₁⟩ := exists_eventually_gt_nat_mul_halfPow_of_lt hxy 1
  obtain ⟨N₂, h₂⟩ := exists_eventually_gt_nat_mul_halfPow_of_lt hyz 1
  let m := max N₁ N₂
  have hm1 : BishopRat.halfPow m < y.seq m - x.seq m := by
    simpa only [BishopRat.natCast_eq_ofNat, BishopRat.ofNat_one, BishopRat.one_mul] using
      h₁ m (Nat.le_max_left N₁ N₂)
  have hm2 : BishopRat.halfPow m < z.seq m - y.seq m := by
    simpa only [BishopRat.natCast_eq_ofNat, BishopRat.ofNat_one, BishopRat.one_mul] using
      h₂ m (Nat.le_max_right N₁ N₂)
  have hsum : BishopRat.twoMulHalfPow m < (y.seq m - x.seq m) + (z.seq m - y.seq m) :=
    BishopRat.lt_equiv_congr_left
      (BishopRat.equiv_symm (BishopRat.twoMulHalfPow_eq_halfPow_add m))
      (BishopRat.add_lt_add hm1 hm2)
  exact ⟨m, BishopRat.lt_equiv_congr_right (rat_diff_trans_equiv (y.seq m) (x.seq m) (z.seq m))
    hsum⟩

/-- Strict inequality `<` on `BishopReal` is asymmetric. -/
theorem lt_asymm {x y : BishopReal} (hxy : x < y) : ¬ (y < x) :=
  fun hyx ↦ lt_irrefl x (lt_trans hxy hyx)

/-- Constructive cotransitivity of `<`: if `x < z`, then for every `y : BishopReal`,
either `x < y` or `y < z`. -/
theorem cotrans {x z : BishopReal} (y : BishopReal) (hxz : x < z) : x < y ∨ y < z := by
  obtain ⟨m, hm⟩ := exists_eventually_gt_nat_mul_halfPow_of_lt hxz 4
  have hgap : (4 : BishopRat) * BishopRat.halfPow m < z.seq m - x.seq m := hm m (Nat.le_refl m)
  if hxy : BishopRat.twoMulHalfPow m < y.seq m - x.seq m then
    exact Or.inl ⟨m, hxy⟩
  else
    have hle : y.seq m - x.seq m ≤ BishopRat.twoMulHalfPow m := BishopRat.not_lt.mp hxy
    have h4 : BishopRat.twoMulHalfPow m + BishopRat.twoMulHalfPow m <
        (y.seq m - x.seq m) + (z.seq m - y.seq m) :=
      BishopRat.lt_equiv_congr (rat_four_halfPow_equiv m)
        (BishopRat.equiv_symm (rat_diff_trans_equiv (y.seq m) (x.seq m) (z.seq m))) |>.mp hgap
    have hyz : BishopRat.twoMulHalfPow m < z.seq m - y.seq m := by
      if hyz' : BishopRat.twoMulHalfPow m < z.seq m - y.seq m then
        exact hyz'
      else
        have hle2 : z.seq m - y.seq m ≤ BishopRat.twoMulHalfPow m := BishopRat.not_lt.mp hyz'
        exact absurd (BishopRat.lt_of_lt_of_le h4 (BishopRat.add_le_add hle hle2))
          (BishopRat.lt_irrefl _)
    exact Or.inr ⟨m, hyz⟩

/-- Reflexivity of `≤` on `BishopReal`. -/
@[refl] theorem le_refl (x : BishopReal) : x ≤ x := lt_irrefl x

/-- Strict inequality implies weak inequality on `BishopReal`. -/
theorem le_of_lt {x y : BishopReal} (h : x < y) : x ≤ y := lt_asymm h

/-- Mixed strict-weak transitivity `x < y → y ≤ z → x < z`. -/
theorem lt_of_lt_of_le {x y z : BishopReal} (hxy : x < y) (hyz : y ≤ z) : x < z :=
  (cotrans z hxy).resolve_right hyz

/-- Mixed weak-strict transitivity `x ≤ y → y < z → x < z`. -/
theorem lt_of_le_of_lt {x y z : BishopReal} (hxy : x ≤ y) (hyz : y < z) : x < z :=
  (cotrans x hyz).resolve_left hxy

/-- Transitivity of `≤` on `BishopReal`. -/
theorem le_trans {x y z : BishopReal} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  fun hzx ↦ hyz (lt_of_lt_of_le hzx hxy)

/-- `Trans` instance for `<` on `BishopReal`. -/
instance : Trans (· < · : BishopReal → BishopReal → Prop)
    (· < · : BishopReal → BishopReal → Prop) (· < · : BishopReal → BishopReal → Prop) :=
  ⟨@lt_trans⟩

/-- `Trans` instance for `≤` on `BishopReal`. -/
instance : Trans (· ≤ · : BishopReal → BishopReal → Prop)
    (· ≤ · : BishopReal → BishopReal → Prop) (· ≤ · : BishopReal → BishopReal → Prop) :=
  ⟨@le_trans⟩

/-- `Trans` instance for `<` followed by `≤` on `BishopReal`. -/
instance : Trans (· < · : BishopReal → BishopReal → Prop)
    (· ≤ · : BishopReal → BishopReal → Prop) (· < · : BishopReal → BishopReal → Prop) :=
  ⟨@lt_of_lt_of_le⟩

/-- `Trans` instance for `≤` followed by `<` on `BishopReal`. -/
instance : Trans (· ≤ · : BishopReal → BishopReal → Prop)
    (· < · : BishopReal → BishopReal → Prop) (· < · : BishopReal → BishopReal → Prop) :=
  ⟨@lt_of_le_of_lt⟩

/-- Indexwise characterization of weak inequality: `x ≤ y` iff
`x_n - y_n ≤ 2 · 2^{-n}` for every `n : Nat`. -/
theorem le_iff_forall_sub_le {x y : BishopReal} :
    x ≤ y ↔ ∀ n : Nat, x.seq n - y.seq n ≤ BishopRat.twoMulHalfPow n := by
  constructor
  · intro h n
    exact BishopRat.not_lt.mp fun hn ↦ h ⟨n, hn⟩
  · intro h ⟨n, hn⟩
    exact BishopRat.not_lt.mpr (h n) hn

/-- Equivalence holds iff both weak inequalities hold (`x ≈ y ↔ x ≤ y ∧ y ≤ x`). -/
theorem equiv_iff_le_and_le {x y : BishopReal} : x ≈ y ↔ x ≤ y ∧ y ≤ x := by
  rw [equiv_iff, le_iff_forall_sub_le, le_iff_forall_sub_le]
  constructor
  · intro h
    refine ⟨fun n ↦ (BishopRat.abs_le_iff _ _).mp (h n) |>.2, fun n ↦ ?_⟩
    have hneg := (BishopRat.abs_le_iff _ _).mp (h n) |>.1
    have hneg' := BishopRat.neg_le_neg hneg
    rwa [BishopRat.neg_sub, BishopRat.neg_neg] at hneg'
  · rintro ⟨hxy, hyx⟩ n
    rw [BishopRat.abs_le_iff]
    refine ⟨?_, hxy n⟩
    have hneg := BishopRat.neg_le_neg (hyx n)
    rwa [BishopRat.neg_sub] at hneg

/-- Antisymmetry of `≤` modulo `≈`: if `x ≤ y` and `y ≤ x`, then `x ≈ y`. -/
theorem le_antisymm_equiv {x y : BishopReal} (hxy : x ≤ y) (hyx : y ≤ x) : x ≈ y :=
  equiv_iff_le_and_le.mpr ⟨hxy, hyx⟩

/-- Equivalence implies weak inequality (`x ≈ y → x ≤ y`). -/
theorem le_of_equiv {x y : BishopReal} (h : x ≈ y) : x ≤ y := (equiv_iff_le_and_le.mp h).1

/-- Symmetry of constructive apartness `Apart`. -/
@[symm] theorem apart_symm {x y : BishopReal} (h : Apart x y) : Apart y x := h.symm

/-- Irreflexivity of constructive apartness `Apart`. -/
theorem apart_irrefl (x : BishopReal) : ¬ Apart x x := fun h ↦ h.elim (lt_irrefl x) (lt_irrefl x)

/-- Tightness of apartness: `¬ Apart x y` holds iff `x ≈ y`. -/
theorem not_apart_iff_equiv {x y : BishopReal} : ¬ Apart x y ↔ x ≈ y := by
  rw [apart_iff, not_or, not_lt_iff_le, not_lt_iff_le, and_comm, equiv_iff_le_and_le]

/-- Negated apartness implies equivalence (`¬ Apart x y → x ≈ y`). -/
theorem equiv_of_not_apart {x y : BishopReal} (h : ¬ Apart x y) : x ≈ y :=
  not_apart_iff_equiv.mp h

/-- Apartness implies non-equivalence (`Apart x y → ¬ (x ≈ y)`). -/
theorem not_equiv_of_apart {x y : BishopReal} (h : Apart x y) : ¬ (x ≈ y) :=
  fun heq ↦ not_apart_iff_equiv.mpr heq h

/-- Constructive cotransitivity of `Apart`: if `Apart x z`, then for every `y : BishopReal`,
either `Apart x y` or `Apart y z`. -/
theorem apart_cotrans {x z : BishopReal} (y : BishopReal) (h : Apart x z) :
    Apart x y ∨ Apart y z := by
  rcases h with hxz | hzx
  · exact (cotrans y hxz).imp Or.inl Or.inl
  · exact ((cotrans y hzx).symm).imp Or.inr Or.inr

/-- Bilateral congruence of `<` under `≈`. -/
theorem lt_equiv_congr {x x' y y' : BishopReal} (hx : x ≈ x') (hy : y ≈ y') :
    x < y ↔ x' < y' :=
  ⟨fun h ↦ lt_of_lt_of_le (lt_of_le_of_lt (equiv_iff_le_and_le.mp hx).2 h)
      (equiv_iff_le_and_le.mp hy).1,
   fun h ↦ lt_of_lt_of_le (lt_of_le_of_lt (equiv_iff_le_and_le.mp hx).1 h)
      (equiv_iff_le_and_le.mp hy).2⟩

/-- Bilateral congruence of `≤` under `≈`. -/
theorem le_equiv_congr {x x' y y' : BishopReal} (hx : x ≈ x') (hy : y ≈ y') :
    x ≤ y ↔ x' ≤ y' := not_congr (lt_equiv_congr hy hx)

/-- Bilateral congruence of `Apart` under `≈`. -/
theorem apart_equiv_congr {x x' y y' : BishopReal} (hx : x ≈ x') (hy : y ≈ y') :
    Apart x y ↔ Apart x' y' := or_congr (lt_equiv_congr hx hy) (lt_equiv_congr hy hx)

/-! ### Rational embedding compatibility, density, and Archimedean bounds -/

/-- `ofRat p ≈ ofRat q` holds in `BishopReal` iff `p ≈ᵣ q` holds in `BishopRat`. -/
@[simp, grind =] theorem ofRat_equiv_ofRat_iff (p q : BishopRat) :
    ofRat p ≈ ofRat q ↔ p ≈ᵣ q := by
  constructor
  · intro h
    have habs_le : (p - q).abs ≤ 0 := by
      refine rat_le_of_forall_ge_le_add_nat_mul_halfPow 2 0 fun k _ ↦ ?_
      have hk := h k
      have heq : BishopRat.twoMulHalfPow k ≈ᵣ 0 + (2 : BishopRat) * BishopRat.halfPow k :=
        BishopRat.equiv_trans (BishopRat.twoMulHalfPow_eq k)
          (BishopRat.equiv_symm (BishopRat.zero_add_equiv _))
      exact BishopRat.le_equiv_congr_right heq hk
    have habs_zero : (p - q).abs ≈ᵣ 0 :=
      BishopRat.le_antisymm habs_le (BishopRat.abs_nonneg (p - q))
    have hsub_zero : p - q ≈ᵣ 0 := (BishopRat.abs_eq_zero_iff (p - q)).mp habs_zero
    have hnum : (p - q).num = 0 := (BishopRat.equiv_zero_iff (p - q)).mp hsub_zero
    rw [BishopRat.num_sub] at hnum
    rw [BishopRat.equiv_iff]
    omega
  · intro hpq n
    have hsub : p - q ≈ᵣ 0 :=
      BishopRat.equiv_trans (BishopRat.sub_equiv_congr_left hpq) (BishopRat.sub_self_equiv q)
    have habs : (p - q).abs ≈ᵣ 0 := (BishopRat.abs_eq_zero_iff (p - q)).mpr hsub
    exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm habs)
      (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- `ofRat p < ofRat q` holds in `BishopReal` iff `p < q` holds in `BishopRat`. -/
@[simp, grind =] theorem ofRat_lt_ofRat_iff (p q : BishopRat) :
    ofRat p < ofRat q ↔ p < q := by
  constructor
  · rintro ⟨n, hn⟩
    exact BishopRat.sub_pos.mp (BishopRat.lt_trans (BishopRat.twoMulHalfPow_pos n) hn)
  · intro hpq
    obtain ⟨n, hn⟩ := BishopRat.exists_twoMulHalfPow_lt (q - p) (BishopRat.sub_pos.mpr hpq)
    exact ⟨n, hn⟩

/-- `ofRat p ≤ ofRat q` holds in `BishopReal` iff `p ≤ q` holds in `BishopRat`. -/
@[simp, grind =] theorem ofRat_le_ofRat_iff (p q : BishopRat) :
    ofRat p ≤ ofRat q ↔ p ≤ q := by
  rw [le_iff, not_congr (ofRat_lt_ofRat_iff q p), ← BishopRat.le_iff_not_lt]

/-- Strict inequality `0 < 1` in `BishopReal`. -/
theorem zero_lt_one : (0 : BishopReal) < 1 := by
  rw [← ofRat_zero, ← ofRat_one, ofRat_lt_ofRat_iff]
  exact (BishopRat.zero_lt_iff 1).mpr (by decide)

/-- Constructive rational density: for any `x, y : BishopReal` with `x < y`, there exists
`q : BishopRat` satisfying `x < ofRat q` and `ofRat q < y`. -/
theorem exists_ofRat_between {x y : BishopReal} (h : x < y) :
    ∃ q : BishopRat, x < ofRat q ∧ ofRat q < y := by
  obtain ⟨k, hk⟩ := exists_eventually_gt_nat_mul_halfPow_of_lt h 6
  have h6 : (6 : BishopRat) * BishopRat.halfPow k < y.seq k - x.seq k := hk k (Nat.le_refl k)
  obtain ⟨hleft, hright⟩ := rat_midpoint_gaps_of_six_mul_halfPow_lt h6
  exact ⟨BishopRat.midpoint (x.seq k) (y.seq k), ⟨k, hleft⟩, ⟨k, hright⟩⟩

/-- Constructive Archimedean dyadic lower bound: if `0 < x`, there exists `n : Nat` with
`ofRat (BishopRat.halfPow n) < x`. -/
theorem exists_halfPow_lt_of_pos {x : BishopReal} (hx : (0 : BishopReal) < x) :
    ∃ n : Nat, ofRat (BishopRat.halfPow n) < x := by
  obtain ⟨q, h0q, hqx⟩ := exists_ofRat_between hx
  have hq_pos : (0 : BishopRat) < q := (ofRat_lt_ofRat_iff 0 q).mp h0q
  obtain ⟨n, hn⟩ := BishopRat.exists_halfPow_lt q hq_pos
  exact ⟨n, lt_trans ((ofRat_lt_ofRat_iff _ _).mpr hn) hqx⟩

/-- Constructive Archimedean natural upper bound: for every `x : BishopReal`, there exists
`N : Nat` such that `x < (N : BishopReal)`. -/
theorem exists_natCast_gt (x : BishopReal) : ∃ N : Nat, x < (N : BishopReal) := by
  let N : Nat := (x.seq 0).natCeilAbs + 2
  refine ⟨N, 0, ?_⟩
  change BishopRat.twoMulHalfPow 0 < (N : BishopRat) - x.seq 0
  rw [BishopRat.lt_sub_iff_add_lt]
  have hceil : x.seq 0 < ((x.seq 0).natCeilAbs : BishopRat) := BishopRat.lt_natCeilAbs (x.seq 0)
  have htwo : BishopRat.twoMulHalfPow 0 = (2 : BishopRat) := rfl
  rw [htwo, show (N : BishopRat) = ((x.seq 0).natCeilAbs : BishopRat) + (2 : BishopRat) from
    BishopRat.natCast_add (x.seq 0).natCeilAbs 2, BishopRat.add_comm ((x.seq 0).natCeilAbs : _)]
  exact BishopRat.add_lt_add_left hceil 2

/-- Constructive Archimedean integer lower bound: for every `x : BishopReal`, there exists
`M : Int` such that `(M : BishopReal) < x`. -/
theorem exists_intCast_lt (x : BishopReal) : ∃ M : Int, (M : BishopReal) < x := by
  let K : Nat := (x.seq 0).natCeilAbs + 2
  refine ⟨-(K : Int), 0, ?_⟩
  change BishopRat.twoMulHalfPow 0 < x.seq 0 - (-(K : Int) : BishopRat)
  rw [BishopRat.lt_sub_iff_add_lt]
  have hlow : -((x.seq 0).natCeilAbs : BishopRat) < x.seq 0 :=
    BishopRat.neg_natCeilAbs_lt (x.seq 0)
  have htwo : BishopRat.twoMulHalfPow 0 = (2 : BishopRat) := rfl
  rw [htwo]
  have heq : (2 : BishopRat) + (-(K : Int) : BishopRat) ≈ᵣ
      -((x.seq 0).natCeilAbs : BishopRat) := by
    simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add, BishopRat.num_two,
      BishopRat.den_two, BishopRat.num_intCast, BishopRat.den_intCast, BishopRat.num_neg,
      BishopRat.den_neg, BishopRat.num_natCast, BishopRat.den_natCast, K, Int.natCast_add]
    ring
  exact BishopRat.lt_equiv_congr_left (BishopRat.equiv_symm heq) hlow

/-! ### Constructive comparison splitting in `Type` and approximate trichotomy -/

/-- Constructive `Type`-valued comparison splitting: given `x y z : BishopReal` and `h : y < z`,
computes a boolean `b : Bool` via bounded decidable search (`Nat.find`) such that `b = true`
certifies `x < z` and `b = false` certifies `y < x`, without non-constructive choice. -/
def cotransSplit (x y z : BishopReal) (h : y < z) :
    { b : Bool // (b = true → x < z) ∧ (b = false → y < x) } :=
  let p : Nat → Prop := fun n ↦ BishopRat.twoMulHalfPow n < z.seq n - y.seq n
  let instP : DecidablePred p := fun n ↦ BishopRat.decidableLT _ _
  let n₀ : Nat := @Nat.find p instP h
  have hn₀ : BishopRat.twoMulHalfPow n₀ < z.seq n₀ - y.seq n₀ := @Nat.find_spec p instP h
  let d : BishopRat := (z.seq n₀ - y.seq n₀) - BishopRat.twoMulHalfPow n₀
  have hd_pos : 0 < d := BishopRat.sub_pos.mpr hn₀
  let q : Nat → Prop := fun k ↦ (6 : BishopRat) * BishopRat.halfPow k < d
  let instQ : DecidablePred q := fun k ↦ BishopRat.decidableLT _ _
  have hq_ex : ∃ k : Nat, q k := BishopRat.exists_nat_mul_halfPow_lt 6 d hd_pos
  let k₀ : Nat := @Nat.find q instQ hq_ex
  have hk₀ : (6 : BishopRat) * BishopRat.halfPow k₀ < d := @Nat.find_spec q instQ hq_ex
  let m : Nat := max n₀ k₀
  let mid : BishopRat := BishopRat.midpoint (y.seq m) (z.seq m)
  ⟨@decide (x.seq m < mid) (BishopRat.decidableLT _ _), by
    have h6_le : (6 : BishopRat) * BishopRat.halfPow m ≤
        (6 : BishopRat) * BishopRat.halfPow k₀ :=
      BishopRat.mul_le_mul_of_nonneg_left (BishopRat.halfPow_mono (Nat.le_max_right n₀ k₀))
        ((BishopRat.zero_le_iff _).mpr (Int.natCast_nonneg 6))
    have hd_m : d ≤ z.seq m - y.seq m := sub_twoMulHalfPow_le_of_ge (Nat.le_max_left n₀ k₀)
    have h6_m : (6 : BishopRat) * BishopRat.halfPow m < z.seq m - y.seq m :=
      BishopRat.lt_of_lt_of_le (BishopRat.lt_of_le_of_lt h6_le hk₀) hd_m
    obtain ⟨hleft, hright⟩ := rat_midpoint_gaps_of_six_mul_halfPow_lt h6_m
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · have hxm : x.seq m < mid := @of_decide_eq_true (x.seq m < mid) (BishopRat.decidableLT _ _) hb
      exact ⟨m, BishopRat.lt_trans hright
        (BishopRat.add_lt_add_of_le_of_lt (BishopRat.le_refl (z.seq m)) (BishopRat.neg_lt_neg hxm))⟩
    · have hmx : mid ≤ x.seq m :=
        BishopRat.not_lt.mp (@of_decide_eq_false (x.seq m < mid) (BishopRat.decidableLT _ _) hb)
      exact ⟨m, BishopRat.lt_of_lt_of_le hleft
        (BishopRat.sub_le_sub hmx (BishopRat.le_refl (y.seq m)))⟩⟩

/-- If `(cotransSplit x y z h).val = true`, then `x < z`. -/
theorem cotransSplit_eq_true {x y z : BishopReal} {h : y < z}
    (hb : (cotransSplit x y z h).val = true) : x < z := (cotransSplit x y z h).property.1 hb

/-- If `(cotransSplit x y z h).val = false`, then `y < x`. -/
theorem cotransSplit_eq_false {x y z : BishopReal} {h : y < z}
    (hb : (cotransSplit x y z h).val = false) : y < x := (cotransSplit x y z h).property.2 hb

/-- Finite-precision constructive trichotomy: for any `x, y : BishopReal` and precision `k : Nat`,
either `x < y`, or `y < x`, or `|x_m - y_m| ≤ 4 · 2^{-k}` for all `m ≥ k`. -/
theorem lt_or_lt_or_abs_sub_le (x y : BishopReal) (k : Nat) :
    x < y ∨ y < x ∨
      (∀ m ≥ k, (x.seq m - y.seq m).abs ≤ (4 : BishopRat) * BishopRat.halfPow k) := by
  let m₁ : Nat := k + 2
  if hxy : BishopRat.twoMulHalfPow m₁ < y.seq m₁ - x.seq m₁ then
    exact Or.inl ⟨m₁, hxy⟩
  else if hyx : BishopRat.twoMulHalfPow m₁ < x.seq m₁ - y.seq m₁ then
    exact Or.inr (Or.inl ⟨m₁, hyx⟩)
  else
    refine Or.inr (Or.inr fun m hm ↦ ?_)
    have hle1 : y.seq m₁ - x.seq m₁ ≤ BishopRat.twoMulHalfPow m₁ := BishopRat.not_lt.mp hxy
    have hle2 : x.seq m₁ - y.seq m₁ ≤ BishopRat.twoMulHalfPow m₁ := BishopRat.not_lt.mp hyx
    have habs_m1 : (x.seq m₁ - y.seq m₁).abs ≤ BishopRat.halfPow k := by
      have habs_two : (x.seq m₁ - y.seq m₁).abs ≤ BishopRat.twoMulHalfPow m₁ := by
        rw [BishopRat.abs_le_iff]
        refine ⟨?_, hle2⟩
        have hn := BishopRat.neg_le_neg hle1
        rwa [BishopRat.neg_sub] at hn
      have hsucc : BishopRat.twoMulHalfPow m₁ ≤ BishopRat.halfPow (k + 1) :=
        BishopRat.le_of_equiv (BishopRat.twoMulHalfPow_succ (k + 1))
      exact BishopRat.le_trans (BishopRat.le_trans habs_two hsucc)
        (BishopRat.halfPow_mono (Nat.le_succ k))
    have hmin : k ≤ min m m₁ :=
      Nat.le_min.mpr ⟨hm, Nat.le_add_right k 2⟩
    have hx_reg : (x.seq m - x.seq m₁).abs ≤ BishopRat.halfPow k :=
      BishopRat.le_trans (regular_min x m m₁) (BishopRat.halfPow_mono hmin)
    have hy_reg : (y.seq m₁ - y.seq m).abs ≤ BishopRat.halfPow k := by
      rw [BishopRat.abs_sub_comm]
      exact BishopRat.le_trans (regular_min y m m₁) (BishopRat.halfPow_mono hmin)
    have htri := rat_abs_sub_three_le (x.seq m) (x.seq m₁) (y.seq m₁) (y.seq m)
    have hsum : ((x.seq m - x.seq m₁).abs + (x.seq m₁ - y.seq m₁).abs) +
        (y.seq m₁ - y.seq m).abs ≤
        (BishopRat.halfPow k + BishopRat.halfPow k) + BishopRat.halfPow k :=
      BishopRat.add_le_add (BishopRat.add_le_add hx_reg habs_m1) hy_reg
    have h34 : (BishopRat.halfPow k + BishopRat.halfPow k) + BishopRat.halfPow k ≤
        (4 : BishopRat) * BishopRat.halfPow k := by
      have h12 : BishopRat.halfPow k + BishopRat.halfPow k ≤ BishopRat.twoMulHalfPow k :=
        BishopRat.le_of_equiv (BishopRat.equiv_symm (BishopRat.twoMulHalfPow_eq_halfPow_add k))
      have h01 : BishopRat.halfPow k ≤ BishopRat.halfPow k + BishopRat.halfPow k := by
        simpa only [BishopRat.add_zero] using
          BishopRat.add_le_add_left (BishopRat.halfPow_nonneg k) (BishopRat.halfPow k)
      have h1 : BishopRat.halfPow k ≤ BishopRat.twoMulHalfPow k :=
        BishopRat.le_trans h01 h12
      exact BishopRat.le_equiv_congr_right (BishopRat.equiv_symm (rat_four_halfPow_equiv k))
        (BishopRat.add_le_add h12 h1)
    exact BishopRat.le_trans (BishopRat.le_trans htri hsum) h34

end BishopReal

end PaperLib

end
