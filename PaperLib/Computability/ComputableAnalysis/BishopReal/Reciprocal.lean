module

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Arithmetic

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Constructive Reciprocals, Powers, and Binary Series on Bishop Reals

This module equips `BishopReal` with constructive reciprocals for strictly positive (`invOfPos`)
and zero-apart (`invOfApart`) Bishop reals, natural-number powers (`pow`), and infinite dyadic
binary series (`binarySeries`) in `[0, 1]`, under standard Lean axioms (without
`Classical.choice`).

For reciprocals, bounded decidable search (`Nat.find`) extracts a lower-bound index `k` certifying
`2 · 2^{-k} < x_k` (or `2 · 2^{-k} < |x_k|`), shifting sequence evaluation to `n + 2 * k` so
dyadic regularity is preserved without eliminating `Prop` disjunctions into `Type`.

## Main declarations

- `BishopReal.invOfPos`, `BishopReal.invOfApart`: constructive reciprocals for positive and
  zero-apart Bishop reals, with `invOfPos_pos`, `invOfPos_mul_equiv`, `mul_invOfPos_equiv`,
  `invOfApart_mul_equiv`, `mul_invOfApart_equiv`, `invOfApart_apart_zero`, congruence under `≈`,
  and compatibility with `ofRat`.
- `BishopReal.pow`: natural-number powers on `BishopReal` with `pow_add`, `pow_mul`, `mul_pow`,
  `pow_equiv_congr`, `pow_nonneg`, `pow_pos`, `pow_le_one`, `pow_le_pow_left`, `pow_lt_pow_left`,
  `pow_anti_right`, and `ofRat_pow_equiv`.
- `BishopReal.binaryPartialSum`, `BishopReal.binarySeries`: infinite dyadic binary series
  `∑ b_n 2^{-(n+1)}` in `[0, 1]`, with `binarySeries_shift`, `binarySeries_eq_zero_of_forall_false`,
  `binarySeries_eq_one_of_forall_true`, `halfPow_succ_le_binarySeries_of_true`,
  `binarySeries_pos_of_exists_true`, `exists_true_of_binarySeries_pos`,
  `abs_binarySeries_sub_partialSum_le`, and `abs_binarySeries_sub_le_of_eq_lt`.

## References

* Douglas S. Bridges, *Monotone convergence theorems equivalent to Markov's principle*,
  arXiv:2606.08863 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.BishopReal

namespace PaperLib.BishopReal

/-! ### Private rational helpers -/

private theorem rat_natCast_nonneg (C : Nat) : (0 : BishopRat) ≤ (C : BishopRat) :=
  (BishopRat.zero_le_iff (C : BishopRat)).mpr (Int.natCast_nonneg C)

private theorem rat_halfPow_le_twoMulHalfPow (n : Nat) :
    BishopRat.halfPow n ≤ BishopRat.twoMulHalfPow n := by
  rw [BishopRat.le_iff, BishopRat.num_halfPow, BishopRat.num_twoMulHalfPow,
    BishopRat.den_halfPow, BishopRat.den_twoMulHalfPow]
  have h := Int.natCast_nonneg (2 ^ n); omega

private theorem rat_neg_le_zero {a : BishopRat} (ha : 0 ≤ a) : -a ≤ 0 := by
  simpa only [BishopRat.neg_zero] using BishopRat.neg_le_neg ha

private theorem rat_add_nat_mul (a b : Nat) (q : BishopRat) :
    (a : BishopRat) * q + (b : BishopRat) * q ≈ᵣ ((a + b : Nat) : BishopRat) * q := by
  simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_natCast, BishopRat.den_natCast,
    Int.natCast_add]; ring

private theorem rat_two_pow_mul_halfPow (k : Nat) :
    ((2 ^ k : Nat) : BishopRat) * BishopRat.halfPow k ≈ᵣ 1 := by
  simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
    BishopRat.num_natCast, BishopRat.den_natCast, BishopRat.num_halfPow,
    BishopRat.den_halfPow, BishopRat.num_one, BishopRat.den_one]; ring

private theorem rat_invOfPos_halfPow_equiv (k : Nat) :
    BishopRat.invOfPos (BishopRat.halfPow k) (BishopRat.halfPow_pos k) ≈ᵣ
      ((2 ^ k : Nat) : BishopRat) := by
  simp only [BishopRat.equiv_iff, BishopRat.num_invOfPos, BishopRat.den_invOfPos,
    BishopRat.num_halfPow, BishopRat.den_halfPow, BishopRat.num_natCast,
    BishopRat.den_natCast]

private theorem rat_invOfPos_sub_equiv {a b : BishopRat} (ha : 0 < a) (hb : 0 < b) :
    BishopRat.invOfPos a ha - BishopRat.invOfPos b hb ≈ᵣ
      (b - a) * (BishopRat.invOfPos a ha * BishopRat.invOfPos b hb) := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_invOfPos, BishopRat.den_invOfPos]; ring

private theorem rat_invOfPos_mul_sub_one_equiv {a : BishopRat} (ha : 0 < a) (y : BishopRat) :
    BishopRat.invOfPos a ha * y - 1 ≈ᵣ BishopRat.invOfPos a ha * (y - a) := by
  simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
    BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_invOfPos, BishopRat.den_invOfPos,
    BishopRat.num_one, BishopRat.den_one]; ring

private theorem rat_halfPow_sub_halfPow_succ (n : Nat) :
    BishopRat.halfPow n - BishopRat.halfPow (n + 1) ≈ᵣ BishopRat.halfPow (n + 1) := by
  have hs : (BishopRat.halfPow (n + 1) + BishopRat.halfPow (n + 1)) -
      BishopRat.halfPow (n + 1) ≈ᵣ BishopRat.halfPow (n + 1) := by
    simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
      BishopRat.num_sub, BishopRat.den_sub]; ring
  exact BishopRat.equiv_trans (BishopRat.sub_equiv_congr_left
    (BishopRat.equiv_symm (BishopRat.halfPow_succ_add_halfPow_succ n))) hs

/-! ### Constructive positive and apartness reciprocals -/

private def posWitness (x : BishopReal) (hx : 0 < x) : Nat :=
  @Nat.find (fun n ↦ BishopRat.twoMulHalfPow n < x.seq n - 0)
    (fun _ ↦ BishopRat.decidableLT _ _) hx

private theorem posWitness_spec (x : BishopReal) (hx : 0 < x) :
    BishopRat.twoMulHalfPow (posWitness x hx) < x.seq (posWitness x hx) - 0 :=
  @Nat.find_spec (fun n ↦ BishopRat.twoMulHalfPow n < x.seq n - 0)
    (fun _ ↦ BishopRat.decidableLT _ _) hx

private theorem halfPow_posWitness_lt_seq {x : BishopReal} (hx : 0 < x) {m : Nat}
    (hm : posWitness x hx ≤ m) : BishopRat.halfPow (posWitness x hx) < x.seq m := by
  let k := posWitness x hx
  have hk : BishopRat.twoMulHalfPow k < x.seq k := by
    simpa only [BishopRat.sub_zero] using posWitness_spec x hx
  have hk2 := BishopRat.lt_equiv_congr_left (BishopRat.twoMulHalfPow_eq_halfPow_add k) hk
  have hreg := BishopRat.le_trans (BishopRat.le_abs_self _) (x.regular hm)
  have hxk := (BishopRat.sub_le_iff_le_add (x.seq k) (x.seq m) (BishopRat.halfPow k)).mp hreg
  have hlt := BishopRat.lt_of_lt_of_le hk2 hxk
  rw [BishopRat.add_comm (BishopRat.halfPow k) (x.seq m)] at hlt
  exact (BishopRat.add_lt_add_iff_right _ _ _).mp hlt

private theorem posWitness_seq_pos {x : BishopReal} (hx : 0 < x) {m : Nat}
    (hm : posWitness x hx ≤ m) : 0 < x.seq m :=
  BishopRat.lt_trans (BishopRat.halfPow_pos (posWitness x hx)) (halfPow_posWitness_lt_seq hx hm)

/-- Constructive reciprocal of a strictly positive Bishop real `0 < x`, computed via bounded
decidable search (`Nat.find`) on `2 · 2^{-k} < x_k - 0` and shifted by `2 * k`. -/
def invOfPos (x : BishopReal) (hx : 0 < x) : BishopReal where
  seq := fun n ↦
    BishopRat.invOfPos (x.seq (n + 2 * posWitness x hx)) (posWitness_seq_pos hx (by omega))
  regular := fun m n hmn ↦ by
    let k := posWitness x hx
    let a := x.seq (m + 2 * k); let b := x.seq (n + 2 * k)
    have ha := posWitness_seq_pos hx (by omega : k ≤ m + 2 * k)
    have hb := posWitness_seq_pos hx (by omega : k ≤ n + 2 * k)
    have heq := BishopRat.abs_equiv_congr (rat_invOfPos_sub_equiv ha hb)
    have hinv_a := BishopRat.le_equiv_congr_right (rat_invOfPos_halfPow_equiv k)
      (BishopRat.invOfPos_le_invOfPos (BishopRat.halfPow_pos k) ha
        (BishopRat.le_of_lt (halfPow_posWitness_lt_seq hx (by omega))))
    have hinv_b := BishopRat.le_equiv_congr_right (rat_invOfPos_halfPow_equiv k)
      (BishopRat.invOfPos_le_invOfPos (BishopRat.halfPow_pos k) hb
        (BishopRat.le_of_lt (halfPow_posWitness_lt_seq hx (by omega))))
    have hprod_inv : (BishopRat.invOfPos a ha * BishopRat.invOfPos b hb).abs ≤
        ((2 ^ (2 * k) : Nat) : BishopRat) := by
      have h0a := BishopRat.le_of_lt (BishopRat.invOfPos_pos a ha)
      have h0b := BishopRat.le_of_lt (BishopRat.invOfPos_pos b hb)
      rw [BishopRat.abs_of_nonneg (BishopRat.mul_nonneg h0a h0b)]
      have hpow : ((2 ^ k : Nat) : BishopRat) * ((2 ^ k : Nat) : BishopRat) ≈ᵣ
          ((2 ^ (2 * k) : Nat) : BishopRat) := by
        simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul,
          BishopRat.num_natCast, BishopRat.den_natCast, Nat.two_mul, Nat.pow_add,
          Int.natCast_mul]; ring
      exact BishopRat.le_equiv_congr_right hpow (BishopRat.mul_le_mul hinv_a hinv_b h0b
        (rat_natCast_nonneg (2 ^ k)))
    have hba : (b - a).abs ≤ BishopRat.halfPow (m + 2 * k) := by
      rw [BishopRat.abs_sub_comm]; exact x.regular (Nat.add_le_add_right hmn (2 * k))
    have hcancel : BishopRat.halfPow (m + 2 * k) * ((2 ^ (2 * k) : Nat) : BishopRat) ≈ᵣ
        BishopRat.halfPow m :=
      calc BishopRat.halfPow (m + 2 * k) * ((2 ^ (2 * k) : Nat) : BishopRat)
          ≈ᵣ (BishopRat.halfPow m * BishopRat.halfPow (2 * k)) *
              ((2 ^ (2 * k) : Nat) : BishopRat) :=
            BishopRat.mul_equiv_congr_left (BishopRat.halfPow_add m (2 * k))
        _ ≈ᵣ BishopRat.halfPow m *
              (((2 ^ (2 * k) : Nat) : BishopRat) * BishopRat.halfPow (2 * k)) := by
            simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul]; ring
        _ ≈ᵣ BishopRat.halfPow m * 1 :=
            BishopRat.mul_equiv_congr_right (rat_two_pow_mul_halfPow (2 * k))
        _ ≈ᵣ BishopRat.halfPow m := BishopRat.mul_one_equiv _
    have habs_eq : ((b - a) * (BishopRat.invOfPos a ha * BishopRat.invOfPos b hb)).abs =
        (b - a).abs * (BishopRat.invOfPos a ha * BishopRat.invOfPos b hb).abs :=
      BishopRat.abs_mul _ _
    exact BishopRat.le_equiv_congr_right hcancel (BishopRat.le_equiv_congr_left
      (BishopRat.equiv_symm (BishopRat.equiv_trans heq (BishopRat.equiv_of_eq habs_eq)))
      (BishopRat.mul_le_mul hba hprod_inv (BishopRat.abs_nonneg _) (BishopRat.halfPow_nonneg _)))

/-- The constructive positive reciprocal `invOfPos x hx` is strictly positive. -/
theorem invOfPos_pos (x : BishopReal) (hx : 0 < x) : 0 < invOfPos x hx := by
  let B : BishopRat := (mulBound x : BishopRat)
  have hBpos : 0 < B := (BishopRat.natCast_lt_iff 0 (mulBound x)).mpr (mulBound_pos x)
  obtain ⟨n, hn⟩ := BishopRat.exists_twoMulHalfPow_lt (BishopRat.invOfPos B hBpos)
    (BishopRat.invOfPos_pos B hBpos)
  refine ⟨n, BishopRat.lt_of_lt_of_le hn ?_⟩
  let k := posWitness x hx
  have hle_B := BishopRat.le_trans (BishopRat.le_abs_self _) (abs_seq_le_mulBound x (n + 2 * k))
  have hinv_le := BishopRat.invOfPos_le_invOfPos (posWitness_seq_pos hx (by omega)) hBpos hle_B
  change BishopRat.invOfPos B hBpos ≤ (invOfPos x hx).seq n - 0
  rwa [BishopRat.sub_zero]

/-- Left reciprocal law for `invOfPos`: `invOfPos x hx * x ≈ 1`. -/
theorem invOfPos_mul_equiv (x : BishopReal) (hx : 0 < x) : invOfPos x hx * x ≈ 1 := by
  let k := posWitness x hx
  let a := mulBound (invOfPos x hx) + mulBound x
  let b := 2 ^ k
  refine equiv_of_eventually_abs_sub_le_nat_mul_halfPow (a + b) 0 fun r _ ↦ ?_
  have h1 := abs_seq_mul_sub_mul_le (invOfPos x hx) x r
  have h2 : ((invOfPos x hx).seq r * x.seq r - 1).abs ≤ (b : BishopRat) * BishopRat.halfPow r := by
    let xr := x.seq (r + 2 * k)
    have ha := posWitness_seq_pos hx (by omega : k ≤ r + 2 * k)
    have heq := BishopRat.abs_equiv_congr (rat_invOfPos_mul_sub_one_equiv ha (x.seq r))
    have hinv_le : (BishopRat.invOfPos xr ha).abs ≤ (b : BishopRat) := by
      rw [BishopRat.abs_of_nonneg (BishopRat.le_of_lt (BishopRat.invOfPos_pos xr ha))]
      exact BishopRat.le_equiv_congr_right (rat_invOfPos_halfPow_equiv k)
        (BishopRat.invOfPos_le_invOfPos (BishopRat.halfPow_pos k) ha
          (BishopRat.le_of_lt (halfPow_posWitness_lt_seq hx (by omega))))
    have hmul := BishopRat.mul_le_mul hinv_le (x.regular (Nat.le_add_right r (2 * k)))
      (BishopRat.abs_nonneg _) (rat_natCast_nonneg b)
    have habs_eq : (BishopRat.invOfPos xr ha * (x.seq r - xr)).abs =
        (BishopRat.invOfPos xr ha).abs * (x.seq r - xr).abs := BishopRat.abs_mul _ _
    exact BishopRat.le_equiv_congr_left
      (BishopRat.equiv_symm (BishopRat.equiv_trans heq (BishopRat.equiv_of_eq habs_eq))) hmul
  exact BishopRat.le_equiv_congr_right (rat_add_nat_mul a b (BishopRat.halfPow r))
    (BishopRat.le_trans (BishopRat.abs_sub_le ((invOfPos x hx * x).seq r)
      ((invOfPos x hx).seq r * x.seq r) 1) (BishopRat.add_le_add h1 h2))

/-- Right reciprocal law for `invOfPos`: `x * invOfPos x hx ≈ 1`. -/
theorem mul_invOfPos_equiv (x : BishopReal) (hx : 0 < x) : x * invOfPos x hx ≈ 1 :=
  equiv_trans (mul_comm_equiv x (invOfPos x hx)) (invOfPos_mul_equiv x hx)

private theorem eq_of_mul_equiv_one {x u v : BishopReal}
    (hu : u * x ≈ 1) (hv : x * v ≈ 1) : u ≈ v :=
  calc u ≈ u * 1 := equiv_symm (mul_one_equiv u)
    _ ≈ u * (x * v) := mul_equiv_congr_right (equiv_symm hv)
    _ ≈ (u * x) * v := equiv_symm (mul_assoc_equiv u x v)
    _ ≈ 1 * v := mul_equiv_congr_left hu
    _ ≈ v := one_mul_equiv v

/-- Congruence of `invOfPos` under `≈` (and independence of witness). -/
theorem invOfPos_equiv_congr {x y : BishopReal} (hx : 0 < x) (hy : 0 < y) (h : x ≈ y) :
    invOfPos x hx ≈ invOfPos y hy :=
  eq_of_mul_equiv_one (invOfPos_mul_equiv x hx)
    (equiv_trans (mul_equiv_congr_left h) (mul_invOfPos_equiv y hy))

private theorem apart_zero_exists_abs_gt {x : BishopReal} (hx : Apart x 0) :
    ∃ n : Nat, BishopRat.twoMulHalfPow n < (x.seq n).abs := by
  rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
  · refine ⟨n, BishopRat.lt_of_lt_of_le hn ?_⟩
    rw [seq_zero, BishopRat.zero_sub]; exact BishopRat.neg_le_abs_self (x.seq n)
  · refine ⟨n, BishopRat.lt_of_lt_of_le hn ?_⟩
    rw [seq_zero, BishopRat.sub_zero]; exact BishopRat.le_abs_self (x.seq n)

private def apartWitness (x : BishopReal) (hx : Apart x 0) : Nat :=
  @Nat.find (fun n ↦ BishopRat.twoMulHalfPow n < (x.seq n).abs)
    (fun _ ↦ BishopRat.decidableLT _ _) (apart_zero_exists_abs_gt hx)

private theorem apartWitness_spec (x : BishopReal) (hx : Apart x 0) :
    BishopRat.twoMulHalfPow (apartWitness x hx) < (x.seq (apartWitness x hx)).abs :=
  @Nat.find_spec (fun n ↦ BishopRat.twoMulHalfPow n < (x.seq n).abs)
    (fun _ ↦ BishopRat.decidableLT _ _) (apart_zero_exists_abs_gt hx)

/-- Constructive reciprocal of any zero-apart Bishop real `Apart x 0`, extracting a `Type`-level
sign decision via bounded decidable search (`Nat.find`) on `2 · 2^{-n} < |x_n|`. -/
def invOfApart (x : BishopReal) (hx : Apart x 0) : BishopReal :=
  let k := apartWitness x hx
  if hpos : 0 < x.seq k then
    invOfPos x ⟨k, by
      change BishopRat.twoMulHalfPow k < x.seq k - 0
      rw [BishopRat.sub_zero, ← BishopRat.abs_of_nonneg (BishopRat.le_of_lt hpos)]
      exact apartWitness_spec x hx⟩
  else
    -(invOfPos (-x) ⟨k, by
      change BishopRat.twoMulHalfPow k < (-x.seq k) - 0
      rw [BishopRat.sub_zero, ← BishopRat.abs_of_nonpos (BishopRat.not_lt.mp hpos)]
      exact apartWitness_spec x hx⟩)

/-- Left reciprocal law for `invOfApart`: `invOfApart x hx * x ≈ 1`. -/
theorem invOfApart_mul_equiv (x : BishopReal) (hx : Apart x 0) : invOfApart x hx * x ≈ 1 := by
  dsimp only [invOfApart]
  split_ifs with hpos
  · exact invOfPos_mul_equiv x _
  · rw [neg_mul, ← mul_neg]; exact invOfPos_mul_equiv (-x) _

/-- Right reciprocal law for `invOfApart`: `x * invOfApart x hx ≈ 1`. -/
theorem mul_invOfApart_equiv (x : BishopReal) (hx : Apart x 0) : x * invOfApart x hx ≈ 1 :=
  equiv_trans (mul_comm_equiv x (invOfApart x hx)) (invOfApart_mul_equiv x hx)

/-- The reciprocal `invOfApart x hx` is itself apart from `0`. -/
theorem invOfApart_apart_zero (x : BishopReal) (hx : Apart x 0) : Apart (invOfApart x hx) 0 := by
  dsimp only [invOfApart]
  split_ifs with hpos
  · exact Or.inr (invOfPos_pos x _)
  · exact Or.inl (neg_pos_iff.mp (by simpa only [neg_neg] using invOfPos_pos (-x) _))

/-- Congruence of `invOfApart` under `≈`. -/
theorem invOfApart_equiv_congr {x y : BishopReal} (hx : Apart x 0) (hy : Apart y 0)
    (h : x ≈ y) : invOfApart x hx ≈ invOfApart y hy :=
  eq_of_mul_equiv_one (invOfApart_mul_equiv x hx)
    (equiv_trans (mul_equiv_congr_left h) (mul_invOfApart_equiv y hy))

/-- Rational embedding commutes with positive reciprocal modulo `≈`. -/
theorem ofRat_invOfPos_equiv (q : BishopRat) (hq : 0 < q) :
    ofRat (BishopRat.invOfPos q hq) ≈ invOfPos (ofRat q) ((ofRat_lt_ofRat_iff 0 q).mpr hq) :=
  eq_of_mul_equiv_one
    (equiv_trans (equiv_symm (ofRat_mul_equiv _ q))
      ((ofRat_equiv_ofRat_iff _ 1).mpr (BishopRat.invOfPos_mul_equiv q hq)))
    (mul_invOfPos_equiv (ofRat q) ((ofRat_lt_ofRat_iff 0 q).mpr hq))

/-- Rational embedding commutes with totalized nonzero reciprocal modulo `≈`. -/
theorem ofRat_inv_equiv (q : BishopRat) (hq : Apart (ofRat q) 0) :
    ofRat q⁻¹ ≈ invOfApart (ofRat q) hq := by
  have hnq : ¬ q ≈ᵣ 0 := fun hqz ↦ not_equiv_of_apart hq ((ofRat_equiv_ofRat_iff q 0).mpr hqz)
  exact eq_of_mul_equiv_one
    (equiv_trans (equiv_symm (ofRat_mul_equiv q⁻¹ q))
      ((ofRat_equiv_ofRat_iff _ 1).mpr (BishopRat.inv_mul_equiv hnq)))
    (mul_invOfApart_equiv (ofRat q) hq)

/-! ### Natural-number powers -/

/-- Natural-number power `x ^ n` on `BishopReal`, defined recursively by `x ^ 0 = 1` and
`x ^ (n + 1) = x ^ n * x`. -/
@[expose] def pow (x : BishopReal) : Nat → BishopReal
  | 0 => 1
  | n + 1 => pow x n * x

/-- `HPow BishopReal Nat BishopReal` instance. -/
instance : HPow BishopReal Nat BishopReal := ⟨pow⟩

/-- Zero exponent `x ^ 0 = 1` structurally. -/
@[simp] theorem pow_zero (x : BishopReal) : x ^ 0 = 1 := rfl

/-- Successor exponent `x ^ (n + 1) = x ^ n * x` structurally. -/
theorem pow_succ (x : BishopReal) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

/-- Exponent one `x ^ 1 ≈ x`. -/
theorem pow_one_equiv (x : BishopReal) : x ^ 1 ≈ x := one_mul_equiv x

/-- Exponent addition law modulo `≈`: `x ^ (m + n) ≈ x ^ m * x ^ n`. -/
theorem pow_add (x : BishopReal) (m n : Nat) : x ^ (m + n) ≈ x ^ m * x ^ n := by
  induction n with
  | zero => exact equiv_symm (mul_one_equiv (x ^ m))
  | succ k ih =>
    calc x ^ (m + (k + 1)) = x ^ (m + k) * x := rfl
      _ ≈ (x ^ m * x ^ k) * x := mul_equiv_congr_left ih
      _ ≈ x ^ m * (x ^ k * x) := mul_assoc_equiv (x ^ m) (x ^ k) x

/-- Exponent multiplication law modulo `≈`: `x ^ (m * n) ≈ (x ^ m) ^ n`. -/
theorem pow_mul (x : BishopReal) (m n : Nat) : x ^ (m * n) ≈ (x ^ m) ^ n := by
  induction n with
  | zero => exact equiv_refl 1
  | succ k ih =>
    rw [Nat.mul_succ]; exact equiv_trans (pow_add x (m * k) m) (mul_equiv_congr_left ih)

/-- Power of a product modulo `≈`: `(x * y) ^ n ≈ x ^ n * y ^ n`. -/
theorem mul_pow (x y : BishopReal) (n : Nat) : (x * y) ^ n ≈ x ^ n * y ^ n := by
  induction n with
  | zero => exact equiv_symm (mul_one_equiv 1)
  | succ k ih =>
    calc (x * y) ^ (k + 1) = (x * y) ^ k * (x * y) := rfl
      _ ≈ (x ^ k * y ^ k) * (x * y) := mul_equiv_congr_left ih
      _ ≈ ((x ^ k * y ^ k) * x) * y := equiv_symm (mul_assoc_equiv _ x y)
      _ ≈ (x ^ k * (y ^ k * x)) * y := mul_equiv_congr_left (mul_assoc_equiv (x ^ k) (y ^ k) x)
      _ = (x ^ k * (x * y ^ k)) * y := by rw [mul_comm (y ^ k) x]
      _ ≈ ((x ^ k * x) * y ^ k) * y :=
          mul_equiv_congr_left (equiv_symm (mul_assoc_equiv (x ^ k) x (y ^ k)))
      _ ≈ (x ^ k * x) * (y ^ k * y) := mul_assoc_equiv _ (y ^ k) y

/-- Congruence of natural powers under `≈`. -/
theorem pow_equiv_congr {a b : BishopReal} (hab : a ≈ b) (n : Nat) : a ^ n ≈ b ^ n := by
  induction n with
  | zero => exact equiv_refl 1
  | succ k ih => exact mul_equiv_congr ih hab

/-- Powers of a nonnegative Bishop real are nonnegative. -/
theorem pow_nonneg {x : BishopReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with | zero => exact le_of_lt zero_lt_one | succ _ ih => exact mul_nonneg ih hx

/-- Powers of a positive Bishop real are positive. -/
theorem pow_pos {x : BishopReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with | zero => exact zero_lt_one | succ _ ih => exact mul_pos ih hx

/-- Powers of `x` with `0 ≤ x ≤ 1` stay at most `1`. -/
theorem pow_le_one {x : BishopReal} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) : x ^ n ≤ 1 := by
  induction n with
  | zero => exact le_refl 1
  | succ _ ih =>
    exact le_trans (mul_le_mul_of_nonneg_right ih h0)
      ((le_equiv_congr (one_mul_equiv x) (equiv_refl 1)).mpr h1)

/-- Monotonicity of powers in the base: `0 ≤ a → a ≤ b → a ^ n ≤ b ^ n`. -/
theorem pow_le_pow_left {a b : BishopReal} (h0 : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  have hb : 0 ≤ b := le_trans h0 hab
  induction n with
  | zero => exact le_refl 1
  | succ k ih => exact mul_le_mul ih hab h0 (pow_nonneg hb k)

/-- Strict monotonicity of positive-exponent powers in the base:
`0 ≤ a → a < b → n ≠ 0 → a ^ n < b ^ n`. -/
theorem pow_lt_pow_left {a b : BishopReal} (h0 : 0 ≤ a) (hab : a < b) {n : Nat}
    (hn : n ≠ 0) : a ^ n < b ^ n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (pow_le_pow_left h0 (le_of_lt hab) k) h0)
      (mul_lt_mul_of_pos_left hab (pow_pos (lt_of_le_of_lt h0 hab) k))

/-- Antitonicity of powers in the exponent for `0 ≤ x ≤ 1`: `m ≤ n → x ^ n ≤ x ^ m`. -/
theorem pow_anti_right {x : BishopReal} (h0 : 0 ≤ x) (h1 : x ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    x ^ n ≤ x ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact (le_equiv_congr (equiv_symm (pow_add x m k)) (mul_one_equiv (x ^ m))).mp
    (mul_le_mul_of_nonneg_left (pow_le_one h0 h1 k) (pow_nonneg h0 m))

/-- Absolute value commutes with natural powers modulo `≈`. -/
theorem abs_pow_equiv (x : BishopReal) (n : Nat) : (x ^ n).abs ≈ x.abs ^ n := by
  induction n with
  | zero => exact equiv_refl 1
  | succ k ih =>
    exact equiv_trans (abs_mul_equiv (x ^ k) x) (mul_equiv_congr_left ih)

/-- Rational embedding commutes with natural powers modulo `≈`. -/
theorem ofRat_pow_equiv (q : BishopRat) (n : Nat) : ofRat (q ^ n) ≈ (ofRat q) ^ n := by
  induction n with
  | zero => exact equiv_refl 1
  | succ k ih =>
    calc ofRat (q ^ (k + 1)) = ofRat (q ^ k * q) := rfl
      _ = ofRat (q ^ k) * ofRat q := ofRat_mul (q ^ k) q
      _ ≈ (ofRat q) ^ k * ofRat q := mul_equiv_congr_left ih

/-! ### Constructive binary series -/

/-- The `n`-th dyadic partial sum `∑ j < n, (if b j then 2^{-(j+1)} else 0)` in `BishopRat`. -/
@[expose] def binaryPartialSum (b : Nat → Bool) : Nat → BishopRat
  | 0 => 0
  | n + 1 => binaryPartialSum b n + if b n then BishopRat.halfPow (n + 1) else 0

/-- Every dyadic partial sum is nonnegative. -/
theorem binaryPartialSum_nonneg (b : Nat → Bool) (n : Nat) : 0 ≤ binaryPartialSum b n := by
  induction n with
  | zero => exact BishopRat.le_refl 0
  | succ k ih =>
    have hterm : 0 ≤ if b k then BishopRat.halfPow (k + 1) else 0 := by
      cases b k <;> [exact BishopRat.le_refl 0; exact BishopRat.halfPow_nonneg (k + 1)]
    exact BishopRat.le_equiv_congr_left (BishopRat.zero_add_equiv 0)
      (BishopRat.add_le_add ih hterm)

/-- Partial sums of a binary series are monotone in the index. -/
theorem binaryPartialSum_mono (b : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    binaryPartialSum b m ≤ binaryPartialSum b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction k with
  | zero => exact BishopRat.le_refl _
  | succ j ih =>
    have hterm : 0 ≤ if b (m + j) then BishopRat.halfPow (m + j + 1) else 0 := by
      cases b (m + j) <;> [exact BishopRat.le_refl 0; exact BishopRat.halfPow_nonneg _]
    rw [← Nat.add_assoc]
    exact BishopRat.le_trans ih (BishopRat.le_equiv_congr_left (BishopRat.add_zero_equiv _)
      (BishopRat.add_le_add_left hterm _))

/-- Sharp geometric tail bound on partial-sum increments:
`binaryPartialSum b n - binaryPartialSum b m ≤ 2^{-m} - 2^{-n}` for `m ≤ n`. -/
theorem binaryPartialSum_sub_le (b : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    binaryPartialSum b n - binaryPartialSum b m ≤
      BishopRat.halfPow m - BishopRat.halfPow n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction k with
  | zero =>
    exact (BishopRat.le_equiv_congr (BishopRat.equiv_symm (BishopRat.sub_self_equiv _))
      (BishopRat.equiv_symm (BishopRat.sub_self_equiv _))).mp (BishopRat.le_refl 0)
  | succ j ih =>
    rw [← Nat.add_assoc]
    let term := if b (m + j) then BishopRat.halfPow (m + j + 1) else 0
    have hterm : term ≤ BishopRat.halfPow (m + j + 1) := by
      dsimp only [term]
      cases b (m + j) <;> [exact BishopRat.halfPow_nonneg _; exact BishopRat.le_refl _]
    have hleft : (binaryPartialSum b (m + j) - binaryPartialSum b m) + term ≈ᵣ
        (binaryPartialSum b (m + j) + term) - binaryPartialSum b m := by
      simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
        BishopRat.num_sub, BishopRat.den_sub]; ring
    have hright : (BishopRat.halfPow m - BishopRat.halfPow (m + j)) +
        BishopRat.halfPow (m + j + 1) ≈ᵣ
        BishopRat.halfPow m - BishopRat.halfPow (m + j + 1) := by
      have heq1 : (BishopRat.halfPow m - BishopRat.halfPow (m + j)) +
          BishopRat.halfPow (m + j + 1) ≈ᵣ
          BishopRat.halfPow m - (BishopRat.halfPow (m + j) - BishopRat.halfPow (m + j + 1)) := by
        simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
          BishopRat.num_sub, BishopRat.den_sub]; ring
      exact BishopRat.equiv_trans heq1
        (BishopRat.sub_equiv_congr_right (rat_halfPow_sub_halfPow_succ (m + j)))
    exact (BishopRat.le_equiv_congr hleft hright).mp (BishopRat.add_le_add ih hterm)

/-- Infinite binary series `∑ b_n 2^{-(n+1)}` constructed as a regular dyadic Cauchy sequence in
`BishopReal`. -/
@[expose] def binarySeries (b : Nat → Bool) : BishopReal where
  seq := binaryPartialSum b
  regular := fun m n hmn ↦ by
    rw [BishopRat.abs_sub_comm,
      BishopRat.abs_of_nonneg (BishopRat.sub_nonneg.mpr (binaryPartialSum_mono b hmn))]
    have hle2 : BishopRat.halfPow m - BishopRat.halfPow n ≤ BishopRat.halfPow m := by
      rw [BishopRat.sub_le_iff_le_add]
      exact BishopRat.le_equiv_congr_left (BishopRat.add_zero_equiv (BishopRat.halfPow m))
        (BishopRat.add_le_add_left (BishopRat.halfPow_nonneg n) (BishopRat.halfPow m))
    exact BishopRat.le_trans (binaryPartialSum_sub_le b hmn) hle2

/-- Evaluating `binarySeries b` at index `n` returns `binaryPartialSum b n`. -/
@[simp, grind =] theorem seq_binarySeries (b : Nat → Bool) (n : Nat) :
    (binarySeries b).seq n = binaryPartialSum b n := rfl

/-- Every infinite binary series is nonnegative: `0 ≤ binarySeries b`. -/
theorem binarySeries_nonneg (b : Nat → Bool) : (0 : BishopReal) ≤ binarySeries b := by
  rw [le_iff_forall_sub_le]
  intro n
  have h0 : (0 : BishopReal).seq n - (binarySeries b).seq n ≤ 0 := by
    rw [seq_zero, BishopRat.zero_sub]; exact rat_neg_le_zero (binaryPartialSum_nonneg b n)
  exact BishopRat.le_trans h0 (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- Every infinite binary series is at most `1`: `binarySeries b ≤ 1`. -/
theorem binarySeries_le_one (b : Nat → Bool) : binarySeries b ≤ 1 := by
  rw [le_iff_forall_sub_le]
  intro n
  have hsub := binaryPartialSum_sub_le b (Nat.zero_le n)
  rw [show binaryPartialSum b 0 = 0 from rfl, BishopRat.sub_zero, BishopRat.halfPow_zero] at hsub
  have heq : 1 - BishopRat.halfPow n - 1 ≈ᵣ -BishopRat.halfPow n := by
    simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
      BishopRat.num_neg, BishopRat.den_neg, BishopRat.num_one, BishopRat.den_one]; ring
  have hle : binaryPartialSum b n - 1 ≤ -BishopRat.halfPow n :=
    BishopRat.le_equiv_congr_right heq (BishopRat.sub_le_sub hsub (BishopRat.le_refl 1))
  exact BishopRat.le_trans (BishopRat.le_trans hle (rat_neg_le_zero (BishopRat.halfPow_nonneg n)))
    (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

private theorem binaryPartialSum_shift_equiv (b : Nat → Bool) (n : Nat) :
    binaryPartialSum b (n + 1) ≈ᵣ
      (if b 0 then BishopRat.halfPow 1 else 0) +
        BishopRat.halfPow 1 * binaryPartialSum (fun j ↦ b (j + 1)) n := by
  induction n with
  | zero =>
    let t := if b 0 then BishopRat.halfPow 1 else 0
    change 0 + t ≈ᵣ t + BishopRat.halfPow 1 * 0
    exact BishopRat.equiv_trans (BishopRat.zero_add_equiv t) (BishopRat.equiv_symm
      (BishopRat.equiv_trans (BishopRat.add_equiv_congr_right (BishopRat.mul_zero_equiv _))
        (BishopRat.add_zero_equiv t)))
  | succ k ih =>
    have hterm : (if b (k + 1) then BishopRat.halfPow (k + 2) else 0) ≈ᵣ
        BishopRat.halfPow 1 * (if b (k + 1) then BishopRat.halfPow (k + 1) else 0) := by
      cases b (k + 1)
      · exact BishopRat.equiv_symm (BishopRat.mul_zero_equiv _)
      · rw [show k + 2 = 1 + (k + 1) by omega]; exact BishopRat.halfPow_add 1 (k + 1)
    have hdist := BishopRat.mul_add_equiv (BishopRat.halfPow 1)
      (binaryPartialSum (fun j ↦ b (j + 1)) k)
      (if b (k + 1) then BishopRat.halfPow (k + 1) else 0)
    calc binaryPartialSum b (k + 2)
        = binaryPartialSum b (k + 1) +
            (if b (k + 1) then BishopRat.halfPow (k + 2) else 0) := rfl
      _ ≈ᵣ ((if b 0 then BishopRat.halfPow 1 else 0) +
              BishopRat.halfPow 1 * binaryPartialSum (fun j ↦ b (j + 1)) k) +
            BishopRat.halfPow 1 *
              (if b (k + 1) then BishopRat.halfPow (k + 1) else 0) :=
          BishopRat.add_equiv_congr ih hterm
      _ ≈ᵣ (if b 0 then BishopRat.halfPow 1 else 0) +
            (BishopRat.halfPow 1 * binaryPartialSum (fun j ↦ b (j + 1)) k +
              BishopRat.halfPow 1 *
                (if b (k + 1) then BishopRat.halfPow (k + 1) else 0)) :=
          BishopRat.add_assoc_equiv _ _ _
      _ ≈ᵣ (if b 0 then BishopRat.halfPow 1 else 0) +
            BishopRat.halfPow 1 * binaryPartialSum (fun j ↦ b (j + 1)) (k + 1) :=
          BishopRat.add_equiv_congr_right (BishopRat.equiv_symm hdist)

/-- Self-similarity shift identity for binary series modulo `≈`. -/
theorem binarySeries_shift (b : Nat → Bool) :
    binarySeries b ≈ (if b 0 then ofRat (BishopRat.halfPow 1) else 0) +
      ofRat (BishopRat.halfPow 1) * binarySeries (fun n ↦ b (n + 1)) := by
  let head : BishopReal := if b 0 then ofRat (BishopRat.halfPow 1) else 0
  let tail : BishopReal := binarySeries (fun n ↦ b (n + 1))
  let hrat : BishopRat := if b 0 then BishopRat.halfPow 1 else 0
  have hhead_seq : ∀ m, head.seq m = hrat := fun m ↦ by cases h : b 0 <;> simp [head, hrat, h]
  let c := mulBound (ofRat (BishopRat.halfPow 1)) + mulBound tail
  refine equiv_of_eventually_abs_sub_le_nat_mul_halfPow (1 + c) 0 fun r _ ↦ ?_
  have hstep1 : ((binarySeries b).seq r - binaryPartialSum b (r + 2)).abs ≤
      ((1 : Nat) : BishopRat) * BishopRat.halfPow r :=
    BishopRat.le_equiv_congr_right (BishopRat.equiv_symm (BishopRat.one_mul_equiv _))
      ((binarySeries b).regular (by omega : r ≤ r + 2))
  have hstep2 : (binaryPartialSum b (r + 2) -
      (head + ofRat (BishopRat.halfPow 1) * tail).seq r).abs ≤
      (c : BishopRat) * BishopRat.halfPow r := by
    rw [seq_add, hhead_seq (r + 1)]
    have heq' : (hrat + BishopRat.halfPow 1 * tail.seq (r + 1)) -
        (hrat + (ofRat (BishopRat.halfPow 1) * tail).seq (r + 1)) ≈ᵣ
        BishopRat.halfPow 1 * tail.seq (r + 1) -
          (ofRat (BishopRat.halfPow 1) * tail).seq (r + 1) := by
      simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_add, BishopRat.den_add]; ring
    have hdiff := BishopRat.equiv_trans (BishopRat.sub_equiv_congr_left
      (binaryPartialSum_shift_equiv b (r + 1))) heq'
    have habs : (binaryPartialSum b (r + 2) -
        (hrat + (ofRat (BishopRat.halfPow 1) * tail).seq (r + 1))).abs ≈ᵣ
        ((ofRat (BishopRat.halfPow 1) * tail).seq (r + 1) -
          BishopRat.halfPow 1 * tail.seq (r + 1)).abs := by
      rw [BishopRat.abs_sub_comm ((ofRat (BishopRat.halfPow 1) * tail).seq (r + 1))]
      exact BishopRat.abs_equiv_congr hdiff
    exact BishopRat.le_trans (BishopRat.le_equiv_congr_left (BishopRat.equiv_symm habs)
      (abs_seq_mul_sub_mul_le (ofRat (BishopRat.halfPow 1)) tail (r + 1)))
      (BishopRat.mul_le_mul_of_nonneg_left (BishopRat.halfPow_mono (Nat.le_succ r))
        (rat_natCast_nonneg c))
  exact BishopRat.le_equiv_congr_right (rat_add_nat_mul 1 c (BishopRat.halfPow r))
    (BishopRat.le_trans (BishopRat.abs_sub_le ((binarySeries b).seq r) (binaryPartialSum b (r + 2))
      ((head + ofRat (BishopRat.halfPow 1) * tail).seq r)) (BishopRat.add_le_add hstep1 hstep2))

/-- An all-false binary series is equivalent to `0`. -/
theorem binarySeries_eq_zero_of_forall_false (b : Nat → Bool) (h : ∀ n, b n = false) :
    binarySeries b ≈ 0 := by
  have hps : ∀ n, binaryPartialSum b n ≈ᵣ 0 := fun n ↦ by
    induction n with
    | zero => exact BishopRat.equiv_refl 0
    | succ k ih =>
      change binaryPartialSum b k + (if b k then BishopRat.halfPow (k + 1) else 0) ≈ᵣ 0
      rw [h k]; exact BishopRat.equiv_trans (BishopRat.add_zero_equiv _) ih
  intro n
  have habs := (BishopRat.abs_eq_zero_iff _).mpr
    (BishopRat.equiv_trans (BishopRat.sub_equiv_congr_left (hps n)) (BishopRat.sub_self_equiv 0))
  exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm habs)
    (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

/-- An all-true binary series is equivalent to `1`. -/
theorem binarySeries_eq_one_of_forall_true (b : Nat → Bool) (h : ∀ n, b n = true) :
    binarySeries b ≈ 1 := by
  have hps : ∀ n, binaryPartialSum b n ≈ᵣ 1 - BishopRat.halfPow n := fun n ↦ by
    induction n with
    | zero => exact BishopRat.equiv_symm (BishopRat.sub_self_equiv 1)
    | succ k ih =>
      change binaryPartialSum b k + (if b k then BishopRat.halfPow (k + 1) else 0) ≈ᵣ
        1 - BishopRat.halfPow (k + 1)
      rw [h k]
      have heq1 : (1 - BishopRat.halfPow k) + BishopRat.halfPow (k + 1) ≈ᵣ
          1 - (BishopRat.halfPow k - BishopRat.halfPow (k + 1)) := by
        simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
          BishopRat.num_sub, BishopRat.den_sub]; ring
      exact BishopRat.equiv_trans (BishopRat.add_equiv_congr_left ih)
        (BishopRat.equiv_trans heq1 (BishopRat.sub_equiv_congr_right
          (rat_halfPow_sub_halfPow_succ k)))
  intro n
  have heq : binaryPartialSum b n - 1 ≈ᵣ -BishopRat.halfPow n := by
    have h1 : (1 - BishopRat.halfPow n) - 1 ≈ᵣ -BishopRat.halfPow n := by
      simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_neg, BishopRat.den_neg, BishopRat.num_one, BishopRat.den_one]; ring
    exact BishopRat.equiv_trans (BishopRat.sub_equiv_congr_left (hps n)) h1
  rw [seq_binarySeries, seq_one]
  have habs := BishopRat.abs_equiv_congr heq
  rw [BishopRat.abs_neg, BishopRat.abs_of_nonneg (BishopRat.halfPow_nonneg n)] at habs
  exact BishopRat.le_equiv_congr_left (BishopRat.equiv_symm habs)
    (rat_halfPow_le_twoMulHalfPow n)

/-- If `b k = true`, then `2^{-(k+1)} ≤ binarySeries b`. -/
theorem halfPow_succ_le_binarySeries_of_true (b : Nat → Bool) {k : Nat} (hk : b k = true) :
    ofRat (BishopRat.halfPow (k + 1)) ≤ binarySeries b := by
  have hk_le : BishopRat.halfPow (k + 1) ≤ binaryPartialSum b (k + 1) := by
    change BishopRat.halfPow (k + 1) ≤
      binaryPartialSum b k + if b k then BishopRat.halfPow (k + 1) else 0
    rw [hk]; exact BishopRat.le_equiv_congr_left (BishopRat.zero_add_equiv _)
      (BishopRat.add_le_add_right (binaryPartialSum_nonneg b k) _)
  rw [le_iff_forall_sub_le]
  intro n
  change BishopRat.halfPow (k + 1) - binaryPartialSum b n ≤ BishopRat.twoMulHalfPow n
  rcases Nat.le_total (k + 1) n with hkn | hnk
  · have hle : BishopRat.halfPow (k + 1) ≤ binaryPartialSum b n :=
      BishopRat.le_trans hk_le (binaryPartialSum_mono b hkn)
    have hneg : -(binaryPartialSum b n - BishopRat.halfPow (k + 1)) ≤ 0 :=
      rat_neg_le_zero (BishopRat.sub_nonneg.mpr hle)
    rw [BishopRat.neg_sub] at hneg
    exact BishopRat.le_trans hneg (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))
  · exact BishopRat.le_trans (BishopRat.sub_le_sub hk_le (BishopRat.le_refl _))
      (BishopRat.le_trans (BishopRat.le_trans (BishopRat.le_abs_self _)
        (regular_of_ge (x := binarySeries b) hnk)) (rat_halfPow_le_twoMulHalfPow n))

/-- Existence of a `true` bit constructively implies `0 < binarySeries b`. -/
theorem binarySeries_pos_of_exists_true (b : Nat → Bool) (h : ∃ k, b k = true) :
    (0 : BishopReal) < binarySeries b := by
  obtain ⟨k, hk⟩ := h
  exact lt_of_lt_of_le ((ofRat_lt_ofRat_iff 0 _).mpr (BishopRat.halfPow_pos (k + 1)))
    (halfPow_succ_le_binarySeries_of_true b hk)

/-- Conversely, `0 < binarySeries b` constructively implies `∃ k, b k = true`. -/
theorem exists_true_of_binarySeries_pos (b : Nat → Bool) (h : (0 : BishopReal) < binarySeries b) :
    ∃ k, b k = true := by
  obtain ⟨n, hn⟩ := h
  rw [seq_binarySeries, seq_zero, BishopRat.sub_zero] at hn
  have hpos : (0 : BishopRat) < binaryPartialSum b n :=
    BishopRat.lt_trans (BishopRat.twoMulHalfPow_pos n) hn
  clear hn
  induction n with
  | zero => exact absurd hpos (BishopRat.lt_irrefl 0)
  | succ m ih =>
    cases hm : b m
    · have hps : binaryPartialSum b (m + 1) ≈ᵣ binaryPartialSum b m := by
        change binaryPartialSum b m + (if b m then BishopRat.halfPow (m + 1) else 0) ≈ᵣ _
        rw [hm]; exact BishopRat.add_zero_equiv _
      exact ih (BishopRat.lt_equiv_congr_right hps hpos)
    · exact ⟨m, hm⟩

/-- Prefix remainder bound: `|(binarySeries b - ofRat (binaryPartialSum b N))| ≤ 2^{-N}`. -/
theorem abs_binarySeries_sub_partialSum_le (b : Nat → Bool) (N : Nat) :
    (binarySeries b - ofRat (binaryPartialSum b N)).abs ≤ ofRat (BishopRat.halfPow N) := by
  rw [le_iff_forall_sub_le]
  intro n
  change (binaryPartialSum b (n + 1) - binaryPartialSum b N).abs - BishopRat.halfPow N ≤
    BishopRat.twoMulHalfPow n
  rcases Nat.le_total N (n + 1) with hNn | hnN
  · rw [BishopRat.abs_of_nonneg (BishopRat.sub_nonneg.mpr (binaryPartialSum_mono b hNn))]
    have hle := BishopRat.le_trans (binaryPartialSum_sub_le b hNn)
      ((BishopRat.sub_le_iff_le_add _ _ _).mpr (BishopRat.le_equiv_congr_left
        (BishopRat.add_zero_equiv _) (BishopRat.add_le_add_left (BishopRat.halfPow_nonneg _) _)))
    exact BishopRat.le_trans ((BishopRat.sub_le_iff_le_add _ _ _).mpr
      (BishopRat.le_equiv_congr_left (BishopRat.zero_add_equiv _)
        (BishopRat.add_le_add_left hle 0))) (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))
  · have hle := BishopRat.le_trans ((binarySeries b).regular hnN)
      (BishopRat.le_trans (BishopRat.halfPow_mono (Nat.le_succ n))
        (rat_halfPow_le_twoMulHalfPow n))
    exact (BishopRat.sub_le_iff_le_add _ _ _).mpr (BishopRat.le_trans hle
      (BishopRat.le_equiv_congr_left (BishopRat.zero_add_equiv _)
        (BishopRat.le_equiv_congr_right (BishopRat.add_comm_equiv _ _)
          (BishopRat.add_le_add_right (BishopRat.halfPow_nonneg N) _))))

private theorem binaryPartialSum_eq_of_eq_lt {b₁ b₂ : Nat → Bool} {N : Nat}
    (h : ∀ j < N, b₁ j = b₂ j) {m : Nat} (hm : m ≤ N) :
    binaryPartialSum b₁ m = binaryPartialSum b₂ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [binaryPartialSum, binaryPartialSum, ih (Nat.le_of_succ_le hm), h k hm]

/-- Prefix agreement up to `N` bounds the difference of binary series by `2^{-N}`. -/
theorem abs_binarySeries_sub_le_of_eq_lt (b₁ b₂ : Nat → Bool) (N : Nat)
    (h : ∀ j < N, b₁ j = b₂ j) :
    (binarySeries b₁ - binarySeries b₂).abs ≤ ofRat (BishopRat.halfPow N) := by
  rw [le_iff_forall_sub_le]
  intro n
  change (binaryPartialSum b₁ (n + 1) - binaryPartialSum b₂ (n + 1)).abs -
    BishopRat.halfPow N ≤ BishopRat.twoMulHalfPow n
  rcases Nat.le_total N (n + 1) with hNn | hnN
  · have heqN := binaryPartialSum_eq_of_eq_lt h (Nat.le_refl N)
    have h1 := BishopRat.sub_nonneg.mpr (binaryPartialSum_mono b₁ hNn)
    have h2 := BishopRat.sub_nonneg.mpr (binaryPartialSum_mono b₂ hNn)
    have hb1 := BishopRat.le_trans (binaryPartialSum_sub_le b₁ hNn)
      ((BishopRat.sub_le_iff_le_add _ _ _).mpr (BishopRat.le_equiv_congr_left
        (BishopRat.add_zero_equiv _) (BishopRat.add_le_add_left (BishopRat.halfPow_nonneg _) _)))
    have hb2 := BishopRat.le_trans (binaryPartialSum_sub_le b₂ hNn)
      ((BishopRat.sub_le_iff_le_add _ _ _).mpr (BishopRat.le_equiv_congr_left
        (BishopRat.add_zero_equiv _) (BishopRat.add_le_add_left (BishopRat.halfPow_nonneg _) _)))
    have hdiff : binaryPartialSum b₁ (n + 1) - binaryPartialSum b₂ (n + 1) ≈ᵣ
        (binaryPartialSum b₁ (n + 1) - binaryPartialSum b₁ N) -
          (binaryPartialSum b₂ (n + 1) - binaryPartialSum b₂ N) := by
      rw [heqN]; simp only [BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub]; ring
    have habs_le : (binaryPartialSum b₁ (n + 1) - binaryPartialSum b₂ (n + 1)).abs ≤
        BishopRat.halfPow N := by
      rw [BishopRat.abs_le_iff]
      exact ⟨BishopRat.le_equiv_congr_right (BishopRat.equiv_symm hdiff)
        (BishopRat.le_equiv_congr_left (BishopRat.equiv_of_eq (BishopRat.zero_sub _))
          (BishopRat.sub_le_sub h1 hb2)),
        BishopRat.le_equiv_congr_left (BishopRat.equiv_symm hdiff)
        (BishopRat.le_equiv_congr_right (BishopRat.equiv_of_eq (BishopRat.sub_zero _))
          (BishopRat.sub_le_sub hb1 h2))⟩
    exact BishopRat.le_trans ((BishopRat.sub_le_iff_le_add _ _ _).mpr
      (BishopRat.le_equiv_congr_left (BishopRat.zero_add_equiv _)
        (BishopRat.add_le_add_left habs_le 0))) (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))
  · rw [binaryPartialSum_eq_of_eq_lt h hnN]
    have hz : (binaryPartialSum b₂ (n + 1) - binaryPartialSum b₂ (n + 1)).abs ≈ᵣ 0 :=
      (BishopRat.abs_eq_zero_iff _).mpr (BishopRat.sub_self_equiv _)
    have hsub0 : (0 : BishopRat) - BishopRat.halfPow N ≈ᵣ
        (binaryPartialSum b₂ (n + 1) - binaryPartialSum b₂ (n + 1)).abs - BishopRat.halfPow N :=
      BishopRat.sub_equiv_congr_left (BishopRat.equiv_symm hz)
    have h0 := BishopRat.le_equiv_congr_left hsub0
      (by rw [BishopRat.zero_sub]; exact rat_neg_le_zero (BishopRat.halfPow_nonneg N))
    exact BishopRat.le_trans h0 (BishopRat.le_of_lt (BishopRat.twoMulHalfPow_pos n))

end PaperLib.BishopReal

end
