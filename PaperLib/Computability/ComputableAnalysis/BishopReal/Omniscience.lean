module

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Reciprocal
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Nat

import Mathlib.Tactic.Ring

/-!
# Constructive Sequence Convergence, Omniscience Principles, and the Anti-Specker Property

This module develops constructive sequence convergence, eventual separation, and the classical vs.
intuitionistic calibration principles of Bishop-style constructive analysis (`BISH`) on
`BishopReal`, under standard Lean axioms (without `Classical.choice`):

- **Convergence and boundedness away**: `ConvergesTo`, `IsConvergent`, `IsDecreasing`,
  `EventuallyBoundedAway`, `UniformlyEventuallyBoundedAwayIcc`, and `IsSpeckerSeq`, together with
  equivalence congruence, uniqueness of limits modulo `≈`, geometric-sequence convergence
  (`convergesTo_pow_zero`), and the constructive telescoping converse (`lt_one_of_pow_lt_one`).
- **Constructive principles**: the Limited Principle of Omniscience
  (`LimitedPrincipleOfOmniscience`, `LPO`), Markov's Principle (`MarkovPrinciple`, `MP`), and the
  Anti-Specker Property (`AntiSpeckerProperty`, `AS_[0,1]`), together with binary-sequence
  reformulations, constructive equivalences (`markovPrinciple_iff_apart_zero_of_not_equiv`,
  `markovPrinciple_iff_lt_of_not_le`), and positive-interval rescaling of `AntiSpeckerProperty`.

## Main declarations

- `BishopReal.IsDecreasing`, `BishopReal.ConvergesTo`, `BishopReal.IsConvergent`: decreasing
  sequences, metric convergence on `BishopReal`, uniqueness of limits modulo `≈`, geometric-power
  convergence `convergesTo_pow_zero`, and `lt_one_of_pow_lt_one`.
- `BishopReal.EventuallyBoundedAway`, `BishopReal.UniformlyEventuallyBoundedAwayIcc`,
  `BishopReal.IsSpeckerSeq`: pointwise and uniform eventual separation and Specker sequences on
  `[0, 1]`.
- `BishopReal.LimitedPrincipleOfOmniscience`, `BishopReal.MarkovPrinciple`,
  `BishopReal.AntiSpeckerProperty`: canonical `Prop` formulations of `LPO`, `MP`, and `AS_[0,1]`,
  with `LimitedPrincipleOfOmniscience.markovPrinciple`,
  `BishopReal.markovPrinciple_iff_apart_zero_of_not_equiv`,
  `BishopReal.markovPrinciple_iff_lt_of_not_le`, and
  `BishopReal.AntiSpeckerProperty.uniformlyEventuallyBoundedAwayIcc_zero_of_pos`.

## References

* Douglas S. Bridges, *Monotone convergence theorems equivalent to Markov's principle*,
  arXiv:2606.08863 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.BishopReal

namespace PaperLib.BishopReal

/-! ### Dyadic halving helpers on `BishopReal` -/

/-- The constructive dyadic half `1 / 2` in `BishopReal`. -/
def half : BishopReal := ofRat (BishopRat.halfPow 1)

/-- Definitional expansion of `BishopReal.half`. -/
theorem half_def : half = ofRat (BishopRat.halfPow 1) := by rfl

/-- `0 < half` in `BishopReal`. -/
theorem half_pos : (0 : BishopReal) < half :=
  (ofRat_lt_ofRat_iff 0 (BishopRat.halfPow 1)).mpr (BishopRat.halfPow_pos 1)

/-- `0 ≤ half` in `BishopReal`. -/
theorem half_nonneg : (0 : BishopReal) ≤ half := le_of_lt half_pos

/-- `half < 1` in `BishopReal`. -/
theorem half_lt_one : half < 1 := by
  rw [half_def, ← ofRat_one, ofRat_lt_ofRat_iff]
  rw [BishopRat.lt_iff, BishopRat.num_halfPow, BishopRat.den_halfPow,
    BishopRat.num_one, BishopRat.den_one]
  decide

/-- `half + half ≈ 1` in `BishopReal`. -/
theorem half_add_half_equiv : half + half ≈ 1 := by
  have hrat : BishopRat.halfPow 1 + BishopRat.halfPow 1 ≈ᵣ 1 :=
    BishopRat.equiv_trans (BishopRat.halfPow_succ_add_halfPow_succ 0)
      (BishopRat.equiv_of_eq BishopRat.halfPow_zero)
  exact equiv_trans (equiv_symm (ofRat_add_equiv _ _)) ((ofRat_equiv_ofRat_iff _ 1).mpr hrat)

/-- Halving a positive Bishop real yields a positive Bishop real. -/
theorem mul_half_pos {x : BishopReal} (hx : 0 < x) : 0 < x * half := mul_pos hx half_pos

/-- Sum of two halves of `x` is equivalent to `x`: `x * half + x * half ≈ x`. -/
theorem mul_half_add_mul_half_equiv (x : BishopReal) : x * half + x * half ≈ x :=
  calc x * half + x * half ≈ x * (half + half) := equiv_symm (mul_add_equiv x half half)
    _ ≈ x * 1 := mul_equiv_congr_right half_add_half_equiv
    _ ≈ x := mul_one_equiv x

/-- Halving a positive Bishop real strictly decreases it: `x * half < x`. -/
theorem mul_half_lt {x : BishopReal} (hx : 0 < x) : x * half < x :=
  (lt_equiv_congr (equiv_refl (x * half)) (mul_one_equiv x)).mp
    (mul_lt_mul_of_pos_left half_lt_one hx)

/-! ### Constructive sequence monotonicity and convergence -/

/-- A sequence `x : Nat → BishopReal` is decreasing (antitone) if `m ≤ n` implies `x n ≤ x m`. -/
def IsDecreasing (x : Nat → BishopReal) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → x n ≤ x m

/-- Definitional expansion of `BishopReal.IsDecreasing`. -/
theorem isDecreasing_def (x : Nat → BishopReal) :
    IsDecreasing x = (∀ ⦃m n : Nat⦄, m ≤ n → x n ≤ x m) := by rfl

/-- Logical characterization of `BishopReal.IsDecreasing`. -/
@[grind =] theorem isDecreasing_iff {x : Nat → BishopReal} :
    IsDecreasing x ↔ ∀ ⦃m n : Nat⦄, m ≤ n → x n ≤ x m := Iff.rfl

/-- Shifting a decreasing sequence preserves `IsDecreasing`. -/
theorem IsDecreasing.shift {x : Nat → BishopReal} (hx : IsDecreasing x) (k : Nat) :
    IsDecreasing (fun n ↦ x (n + k)) :=
  fun _ _ hmn ↦ hx (Nat.add_le_add_right hmn k)

/-- Restricting a decreasing sequence along a monotone index map preserves `IsDecreasing`. -/
theorem IsDecreasing.comp_mono {x : Nat → BishopReal} (hx : IsDecreasing x) {idx : Nat → Nat}
    (hidx : ∀ ⦃i j : Nat⦄, i ≤ j → idx i ≤ idx j) : IsDecreasing (fun k ↦ x (idx k)) :=
  fun _ _ hij ↦ hx (hidx hij)

/-- Powers `n ↦ r ^ (n + 1)` form a decreasing sequence when `0 ≤ r ≤ 1`. -/
theorem isDecreasing_pow_succ {r : BishopReal} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsDecreasing (fun n ↦ r ^ (n + 1)) :=
  fun _ _ hmn ↦ pow_anti_right hr0 hr1 (Nat.add_le_add_right hmn 1)

/-- Constructive metric convergence `x_n → L` in `BishopReal`: for every `ε > 0`, there exists `N`
such that `(x n - L).abs < ε` for all `n ≥ N`. -/
def ConvergesTo (x : Nat → BishopReal) (L : BishopReal) : Prop :=
  ∀ ε : BishopReal, 0 < ε → ∃ N : Nat, ∀ n ≥ N, (x n - L).abs < ε

/-- Definitional expansion of `BishopReal.ConvergesTo`. -/
theorem convergesTo_def (x : Nat → BishopReal) (L : BishopReal) :
    ConvergesTo x L = (∀ ε : BishopReal, 0 < ε → ∃ N : Nat, ∀ n ≥ N, (x n - L).abs < ε) := by rfl

/-- Logical characterization of `BishopReal.ConvergesTo`. -/
@[grind =] theorem convergesTo_iff {x : Nat → BishopReal} {L : BishopReal} :
    ConvergesTo x L ↔ ∀ ε : BishopReal, 0 < ε → ∃ N : Nat, ∀ n ≥ N, (x n - L).abs < ε := Iff.rfl

/-- A sequence `x : Nat → BishopReal` is convergent if it converges to some limit in
`BishopReal`. -/
def IsConvergent (x : Nat → BishopReal) : Prop :=
  ∃ L : BishopReal, ConvergesTo x L

/-- Definitional expansion of `BishopReal.IsConvergent`. -/
theorem isConvergent_def (x : Nat → BishopReal) :
    IsConvergent x = (∃ L : BishopReal, ConvergesTo x L) := by rfl

/-- Logical characterization of `BishopReal.IsConvergent`. -/
@[grind =] theorem isConvergent_iff {x : Nat → BishopReal} :
    IsConvergent x ↔ ∃ L : BishopReal, ConvergesTo x L := Iff.rfl

/-- `ConvergesTo x L` witnesses `IsConvergent x`. -/
theorem ConvergesTo.isConvergent {x : Nat → BishopReal} {L : BishopReal} (h : ConvergesTo x L) :
    IsConvergent x := ⟨L, h⟩

/-- Congruence of `ConvergesTo` under pointwise sequence equivalence and limit equivalence. -/
theorem convergesTo_equiv_congr {x y : Nat → BishopReal} {L M : BishopReal}
    (hxy : ∀ n, x n ≈ y n) (hLM : L ≈ M) : ConvergesTo x L ↔ ConvergesTo y M := by
  rw [convergesTo_iff, convergesTo_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦
      (lt_equiv_congr (abs_equiv_congr (sub_equiv_congr (hxy n) hLM)) (equiv_refl ε)).mp (hN n hn)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦
      (lt_equiv_congr (abs_equiv_congr (sub_equiv_congr (equiv_symm (hxy n)) (equiv_symm hLM)))
        (equiv_refl ε)).mp (hN n hn)⟩

/-- Every constant sequence converges to its constant value. -/
theorem convergesTo_const (L : BishopReal) : ConvergesTo (fun _ ↦ L) L := fun ε hε ↦
  ⟨0, fun _ _ ↦ (lt_equiv_congr (equiv_symm (equiv_trans (abs_equiv_congr (sub_self_equiv L))
    abs_zero_equiv)) (equiv_refl ε)).mp hε⟩

/-- Shifting a sequence preserves convergence to `L` in both directions. -/
theorem convergesTo_shift_iff (x : Nat → BishopReal) (L : BishopReal) (k : Nat) :
    ConvergesTo (fun n ↦ x (n + k)) L ↔ ConvergesTo x L := by
  rw [convergesTo_iff, convergesTo_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N + k, fun n hn ↦ ?_⟩
    have heq : n - k + k = n := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left k N) hn)
    rw [← heq]
    exact hN (n - k) (by omega)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ hN (n + k) (Nat.le_trans hn (Nat.le_add_right n k))⟩

private theorem strictMono_id_le {idx : Nat → Nat} (hmono : StrictMono idx) (k : Nat) :
    k ≤ idx k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hmono (Nat.lt_succ_self j)))

/-- Any strictly increasing subsequence of a convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq {x : Nat → BishopReal} {L : BishopReal} (hx : ConvergesTo x L)
    {idx : Nat → Nat} (hmono : StrictMono idx) : ConvergesTo (fun k ↦ x (idx k)) L := by
  rw [convergesTo_iff] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun k hk ↦ hN (idx k) (Nat.le_trans hk (strictMono_id_le hmono k))⟩

/-- Constructive uniqueness of limits modulo `≈`: if `x → L` and `x → M`, then `L ≈ M`. -/
theorem equiv_of_convergesTo {x : Nat → BishopReal} {L M : BishopReal}
    (hL : ConvergesTo x L) (hM : ConvergesTo x M) : L ≈ M := by
  refine equiv_of_not_apart fun hap ↦ ?_
  have hpos : 0 < (L - M).abs := (abs_sub_pos_iff_apart L M).mpr hap
  let δ := (L - M).abs * half
  have hδ : 0 < δ := mul_half_pos hpos
  obtain ⟨N₁, hN₁⟩ := convergesTo_iff.mp hL δ hδ
  obtain ⟨N₂, hN₂⟩ := convergesTo_iff.mp hM δ hδ
  let n := max N₁ N₂
  have h1 : (L - x n).abs < δ := by
    rw [abs_sub_comm]; exact hN₁ n (Nat.le_max_left N₁ N₂)
  have h2 : (x n - M).abs < δ := hN₂ n (Nat.le_max_right N₁ N₂)
  have hsum : (L - M).abs < (L - M).abs :=
    lt_of_le_of_lt (abs_sub_le L (x n) M)
      ((lt_equiv_congr (equiv_refl _) (mul_half_add_mul_half_equiv (L - M).abs)).mp
        (add_lt_add h1 h2))
  exact lt_irrefl _ hsum

/-! ### Constructive geometric convergence and telescoping power bounds -/

private theorem rat_bernoulli (r : BishopRat) (hr : 0 ≤ r) (n : Nat) :
    1 + (n : BishopRat) * r ≤ (1 + r) ^ n := by
  induction n with
  | zero =>
    have h0 : 1 + ((0 : Nat) : BishopRat) * r ≈ᵣ 1 :=
      BishopRat.equiv_trans (BishopRat.add_equiv_congr_right (BishopRat.zero_mul_equiv r))
        (BishopRat.add_zero_equiv 1)
    exact BishopRat.le_of_equiv h0
  | succ k ih =>
    have h1r : 0 ≤ 1 + r :=
      BishopRat.le_equiv_congr_left (BishopRat.add_zero_equiv 0)
        (BishopRat.add_le_add (BishopRat.le_of_lt ((BishopRat.zero_lt_iff 1).mpr (by decide))) hr)
    have hmul : (1 + (k : BishopRat) * r) * (1 + r) ≤ (1 + r) ^ (k + 1) :=
      BishopRat.mul_le_mul_of_nonneg_right ih h1r
    have hkr2 : 0 ≤ ((k : BishopRat) * r) * r :=
      BishopRat.mul_nonneg
        (BishopRat.mul_nonneg ((BishopRat.zero_le_iff (k : BishopRat)).mpr (Int.natCast_nonneg k))
          hr) hr
    have hexp : (1 + ((k + 1 : Nat) : BishopRat) * r) + ((k : BishopRat) * r) * r ≈ᵣ
        (1 + (k : BishopRat) * r) * (1 + r) := by
      simp only [BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
        BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_natCast, BishopRat.den_natCast,
        BishopRat.num_one, BishopRat.den_one, Int.natCast_add]; ring
    have hstep : 1 + ((k + 1 : Nat) : BishopRat) * r ≤ (1 + (k : BishopRat) * r) * (1 + r) :=
      BishopRat.le_equiv_congr_right hexp
        (BishopRat.le_equiv_congr_left (BishopRat.add_zero_equiv _)
          (BishopRat.add_le_add_left hkr2 _))
    exact BishopRat.le_trans hstep hmul

private theorem rat_pow_lt_of_lt_one {q ε : BishopRat} (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) : ∃ N : Nat, q ^ N < ε := by
  let invQ := BishopRat.invOfPos q hq0
  have h1q : 1 < invQ := by
    have hmul : q * invQ ≈ᵣ 1 := BishopRat.mul_invOfPos_equiv q hq0
    have hlt : q * invQ < 1 * invQ :=
      BishopRat.mul_lt_mul_of_pos_right hq1 (BishopRat.invOfPos_pos q hq0)
    exact (BishopRat.lt_equiv_congr hmul (BishopRat.one_mul_equiv invQ)).mp hlt
  let r := invQ - 1
  have hr_pos : 0 < r := BishopRat.sub_pos.mpr h1q
  let target := BishopRat.invOfPos ε hε * BishopRat.invOfPos r hr_pos
  let N := target.natCeilAbs
  refine ⟨N, ?_⟩
  have hlt_N : target < (N : BishopRat) := BishopRat.lt_natCeilAbs target
  have hmul_r : BishopRat.invOfPos ε hε < (N : BishopRat) * r := by
    have h1 := BishopRat.mul_lt_mul_of_pos_right hlt_N hr_pos
    have hcancel : target * r ≈ᵣ BishopRat.invOfPos ε hε :=
      calc (BishopRat.invOfPos ε hε * BishopRat.invOfPos r hr_pos) * r
          ≈ᵣ BishopRat.invOfPos ε hε * (BishopRat.invOfPos r hr_pos * r) :=
            BishopRat.mul_assoc_equiv _ _ _
        _ ≈ᵣ BishopRat.invOfPos ε hε * 1 :=
            BishopRat.mul_equiv_congr_right (BishopRat.invOfPos_mul_equiv r hr_pos)
        _ ≈ᵣ BishopRat.invOfPos ε hε := BishopRat.mul_one_equiv _
    exact BishopRat.lt_equiv_congr_left hcancel h1
  have h1_add : 1 + r ≈ᵣ invQ := by
    simp only [r, BishopRat.equiv_iff, BishopRat.num_add, BishopRat.den_add,
      BishopRat.num_sub, BishopRat.den_sub, BishopRat.num_one, BishopRat.den_one]; ring
  have hbern := rat_bernoulli r (BishopRat.le_of_lt hr_pos) N
  have hpow_eq : (1 + r) ^ N ≈ᵣ invQ ^ N := by
    induction N with
    | zero => exact BishopRat.equiv_refl 1
    | succ k ih => exact BishopRat.mul_equiv_congr ih h1_add
  have hgt_inv : BishopRat.invOfPos ε hε < invQ ^ N := by
    have h01 : (0 : BishopRat) < 1 := (BishopRat.zero_lt_iff 1).mpr (by decide)
    have hlt1 : BishopRat.invOfPos ε hε < 1 + (N : BishopRat) * r :=
      BishopRat.lt_equiv_congr_left (BishopRat.zero_add_equiv _)
        (BishopRat.add_lt_add h01 hmul_r)
    exact BishopRat.lt_equiv_congr_right hpow_eq (BishopRat.lt_of_lt_of_le hlt1 hbern)
  have hqN_pos : 0 < q ^ N := BishopRat.pow_pos hq0 N
  have hprod_pos : 0 < q ^ N * ε := BishopRat.mul_pos hqN_pos hε
  have hmul_both := BishopRat.mul_lt_mul_of_pos_right hgt_inv hprod_pos
  have hleft : BishopRat.invOfPos ε hε * (q ^ N * ε) ≈ᵣ q ^ N :=
    calc BishopRat.invOfPos ε hε * (q ^ N * ε)
        ≈ᵣ (q ^ N * ε) * BishopRat.invOfPos ε hε := BishopRat.mul_comm_equiv _ _
      _ ≈ᵣ q ^ N * (ε * BishopRat.invOfPos ε hε) := BishopRat.mul_assoc_equiv _ _ _
      _ ≈ᵣ q ^ N * 1 :=
          BishopRat.mul_equiv_congr_right
            (BishopRat.equiv_trans (BishopRat.mul_comm_equiv _ _)
              (BishopRat.invOfPos_mul_equiv ε hε))
      _ ≈ᵣ q ^ N := BishopRat.mul_one_equiv (q ^ N)
  have hright : invQ ^ N * (q ^ N * ε) ≈ᵣ ε := by
    have hcancel_N : invQ ^ N * q ^ N ≈ᵣ 1 := by
      induction N with
      | zero => exact BishopRat.mul_one_equiv 1
      | succ k ih =>
        calc (invQ ^ k * invQ) * (q ^ k * q)
            ≈ᵣ (invQ ^ k * q ^ k) * (invQ * q) := by
              simp only [BishopRat.equiv_iff, BishopRat.num_mul, BishopRat.den_mul]; ring
          _ ≈ᵣ 1 * 1 := BishopRat.mul_equiv_congr ih (BishopRat.invOfPos_mul_equiv q hq0)
          _ ≈ᵣ 1 := BishopRat.mul_one_equiv 1
    exact BishopRat.equiv_trans (BishopRat.equiv_symm (BishopRat.mul_assoc_equiv _ _ _))
      (BishopRat.equiv_trans (BishopRat.mul_equiv_congr_left hcancel_N)
        (BishopRat.one_mul_equiv ε))
  exact (BishopRat.lt_equiv_congr hleft hright).mp hmul_both

/-- Constructive geometric convergence: if `0 ≤ x` and `x < 1`, then `n ↦ x ^ n` converges to
`0`. -/
theorem convergesTo_pow_zero {x : BishopReal} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ConvergesTo (fun n ↦ x ^ n) 0 := by
  rw [convergesTo_iff]
  intro ε hε
  obtain ⟨q, hxq, hq1⟩ := exists_ofRat_between hx1
  obtain ⟨r, h0r, hrε⟩ := exists_ofRat_between hε
  have hq_pos : (0 : BishopRat) < q := (ofRat_lt_ofRat_iff 0 q).mp (lt_of_le_of_lt hx0 hxq)
  have hq_lt1 : q < 1 := (ofRat_lt_ofRat_iff q 1).mp hq1
  have hr_pos : (0 : BishopRat) < r := (ofRat_lt_ofRat_iff 0 r).mp h0r
  obtain ⟨N, hN⟩ := rat_pow_lt_of_lt_one hq_pos hq_lt1 hr_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow_le : x ^ n ≤ ofRat (q ^ N) := by
    have h1 : x ^ n ≤ (ofRat q) ^ n := pow_le_pow_left hx0 (le_of_lt hxq) n
    have h2 : (ofRat q) ^ n ≤ (ofRat q) ^ N :=
      pow_anti_right (le_of_lt (lt_of_le_of_lt hx0 hxq)) (le_of_lt hq1) hn
    exact le_trans (le_trans h1 h2) (le_of_equiv (equiv_symm (ofRat_pow_equiv q N)))
  have habs_eq : (x ^ n - 0).abs ≈ x ^ n :=
    equiv_trans (abs_equiv_congr (sub_zero_equiv (x ^ n))) (abs_of_nonneg (pow_nonneg hx0 n))
  have hlt : x ^ n < ε :=
    lt_of_le_of_lt hpow_le (lt_trans ((ofRat_lt_ofRat_iff _ _).mpr hN) hrε)
  exact (lt_equiv_congr (equiv_symm habs_eq) (equiv_refl ε)).mp hlt

/-- Shifted geometric convergence: if `0 ≤ x` and `x < 1`, then `n ↦ x ^ (n + 1)` converges to
`0`. -/
theorem convergesTo_pow_succ_zero {x : BishopReal} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ConvergesTo (fun n ↦ x ^ (n + 1)) 0 :=
  (convergesTo_shift_iff (fun n ↦ x ^ n) 0 1).mpr (convergesTo_pow_zero hx0 hx1)

/-- Constructive telescoping inequality `1 - x ^ k ≤ k * (1 - x)` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le_natCast_mul_one_sub {x : BishopReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (k : Nat) : 1 - x ^ k ≤ (k : BishopReal) * (1 - x) := by
  induction k with
  | zero =>
    exact (le_equiv_congr (equiv_symm (sub_self_equiv 1))
      (equiv_symm (zero_mul_equiv (1 - x)))).mp (le_refl 0)
  | succ m ih =>
    have hdecomp : 1 - x ^ (m + 1) ≈ (1 - x ^ m) + x ^ m * (1 - x) := by
      calc 1 - x ^ m * x
          ≈ (1 + (-(x ^ m) + x ^ m)) - x ^ m * x :=
            sub_equiv_congr_left
              (equiv_trans (equiv_symm (add_zero_equiv 1))
                (add_equiv_congr_right (equiv_symm (neg_add_cancel_equiv (x ^ m)))))
        _ ≈ ((1 - x ^ m) + x ^ m) + -(x ^ m * x) :=
            add_equiv_congr_left (equiv_symm (add_assoc_equiv 1 (-(x ^ m)) (x ^ m)))
        _ ≈ (1 - x ^ m) + (x ^ m + x ^ m * (-x)) := by
            rw [← mul_neg]; exact add_assoc_equiv (1 - x ^ m) (x ^ m) (x ^ m * (-x))
        _ ≈ (1 - x ^ m) + (x ^ m * 1 + x ^ m * (-x)) :=
            add_equiv_congr_right
              (add_equiv_congr_left (equiv_symm (mul_one_equiv (x ^ m))))
        _ ≈ (1 - x ^ m) + x ^ m * (1 - x) :=
            add_equiv_congr_right (equiv_symm (mul_add_equiv (x ^ m) 1 (-x)))
    have hterm : x ^ m * (1 - x) ≤ 1 * (1 - x) :=
      mul_le_mul_of_nonneg_right (pow_le_one hx0 hx1 m) (sub_nonneg_iff_le.mpr hx1)
    have hrhs :
        (m : BishopReal) * (1 - x) + 1 * (1 - x) ≈ ((m + 1 : Nat) : BishopReal) * (1 - x) :=
      calc (m : BishopReal) * (1 - x) + 1 * (1 - x)
          ≈ ((m : BishopReal) + 1) * (1 - x) := equiv_symm (add_mul_equiv _ 1 (1 - x))
        _ ≈ ((m + 1 : Nat) : BishopReal) * (1 - x) := by
            refine mul_equiv_congr_left ?_
            have hcast : ((m + 1 : Nat) : BishopReal) = (m : BishopReal) + 1 := by
              rw [← ofRat_natCast (m + 1), BishopRat.natCast_add m 1, ofRat_add, ofRat_natCast]
              rfl
            rw [hcast]; exact equiv_refl _
    exact (le_equiv_congr (equiv_symm hdecomp) hrhs).mp (add_le_add ih hterm)

/-- Constructive converse to geometric bounds: if `0 ≤ x ≤ 1` and `x ^ (m + 1) < 1`, then
`x < 1`. -/
theorem lt_one_of_pow_lt_one {x : BishopReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m : Nat}
    (hm : x ^ (m + 1) < 1) : x < 1 := by
  have hpos : 0 < 1 - x ^ (m + 1) := sub_pos_iff_lt.mpr hm
  have htele := one_sub_pow_le_natCast_mul_one_sub hx0 hx1 (m + 1)
  have hmul_pos : 0 < ((m + 1 : Nat) : BishopReal) * (1 - x) := lt_of_lt_of_le hpos htele
  have hm_pos : (0 : BishopReal) < ((m + 1 : Nat) : BishopReal) :=
    (ofRat_lt_ofRat_iff 0 _).mpr ((BishopRat.natCast_lt_iff 0 (m + 1)).mpr (Nat.succ_pos m))
  let invM := invOfPos ((m + 1 : Nat) : BishopReal) hm_pos
  have hinv_pos : 0 < invM := invOfPos_pos _ hm_pos
  have hlt := mul_lt_mul_of_pos_left hmul_pos hinv_pos
  have hleft : invM * 0 ≈ 0 := mul_zero_equiv invM
  have hright : invM * (((m + 1 : Nat) : BishopReal) * (1 - x)) ≈ 1 - x :=
    calc invM * (((m + 1 : Nat) : BishopReal) * (1 - x))
        ≈ (invM * ((m + 1 : Nat) : BishopReal)) * (1 - x) := equiv_symm (mul_assoc_equiv _ _ _)
      _ ≈ 1 * (1 - x) := mul_equiv_congr_left (invOfPos_mul_equiv _ hm_pos)
      _ ≈ 1 - x := one_mul_equiv (1 - x)
  exact sub_pos_iff_lt.mp ((lt_equiv_congr hleft hright).mp hlt)

/-! ### Eventual boundedness away and Specker sequences -/

/-- A sequence `x : Nat → BishopReal` is eventually bounded away from `y : BishopReal` if there
exist `ε > 0` and `N : Nat` such that `ε < (x n - y).abs` for all `n ≥ N`. -/
def EventuallyBoundedAway (x : Nat → BishopReal) (y : BishopReal) : Prop :=
  ∃ ε : BishopReal, 0 < ε ∧ ∃ N : Nat, ∀ n ≥ N, ε < (x n - y).abs

/-- Definitional expansion of `BishopReal.EventuallyBoundedAway`. -/
theorem eventuallyBoundedAway_def (x : Nat → BishopReal) (y : BishopReal) :
    EventuallyBoundedAway x y =
      (∃ ε : BishopReal, 0 < ε ∧ ∃ N : Nat, ∀ n ≥ N, ε < (x n - y).abs) := by rfl

/-- Logical characterization of `BishopReal.EventuallyBoundedAway`. -/
@[grind =] theorem eventuallyBoundedAway_iff {x : Nat → BishopReal} {y : BishopReal} :
    EventuallyBoundedAway x y ↔
      ∃ ε : BishopReal, 0 < ε ∧ ∃ N : Nat, ∀ n ≥ N, ε < (x n - y).abs := Iff.rfl

/-- Any strictly increasing subsequence of a sequence eventually bounded away from `y` remains
eventually bounded away from `y`. -/
theorem EventuallyBoundedAway.subseq {x : Nat → BishopReal} {y : BishopReal}
    (hx : EventuallyBoundedAway x y) {idx : Nat → Nat} (hmono : StrictMono idx) :
    EventuallyBoundedAway (fun k ↦ x (idx k)) y := by
  obtain ⟨ε, hε, N, hN⟩ := eventuallyBoundedAway_iff.mp hx
  exact eventuallyBoundedAway_iff.mpr ⟨ε, hε, N, fun k hk ↦ hN (idx k)
    (Nat.le_trans hk (strictMono_id_le hmono k))⟩

/-- A sequence eventually bounded away from `y` cannot converge to `y`. -/
theorem not_convergesTo_of_eventuallyBoundedAway {x : Nat → BishopReal} {y : BishopReal}
    (h : EventuallyBoundedAway x y) : ¬ ConvergesTo x y := by
  obtain ⟨ε, hε, N₁, hN₁⟩ := eventuallyBoundedAway_iff.mp h
  intro hconv
  obtain ⟨N₂, hN₂⟩ := convergesTo_iff.mp hconv ε hε
  let n := max N₁ N₂
  exact lt_irrefl ε (lt_trans (hN₁ n (Nat.le_max_left N₁ N₂)) (hN₂ n (Nat.le_max_right N₁ N₂)))

/-- Uniform eventual separation of a sequence `x` from a closed interval `[a, b]` in
`BishopReal`. -/
def UniformlyEventuallyBoundedAwayIcc (x : Nat → BishopReal) (a b : BishopReal) : Prop :=
  ∃ ε : BishopReal, 0 < ε ∧
    ∃ N : Nat, ∀ n ≥ N, ∀ y : BishopReal, a ≤ y → y ≤ b → ε < (x n - y).abs

/-- Definitional expansion of `BishopReal.UniformlyEventuallyBoundedAwayIcc`. -/
theorem uniformlyEventuallyBoundedAwayIcc_def (x : Nat → BishopReal) (a b : BishopReal) :
    UniformlyEventuallyBoundedAwayIcc x a b =
      (∃ ε : BishopReal, 0 < ε ∧
        ∃ N : Nat, ∀ n ≥ N, ∀ y : BishopReal, a ≤ y → y ≤ b → ε < (x n - y).abs) := by rfl

/-- Logical characterization of `BishopReal.UniformlyEventuallyBoundedAwayIcc`. -/
@[grind =] theorem uniformlyEventuallyBoundedAwayIcc_iff {x : Nat → BishopReal}
    {a b : BishopReal} :
    UniformlyEventuallyBoundedAwayIcc x a b ↔
      ∃ ε : BishopReal, 0 < ε ∧
        ∃ N : Nat, ∀ n ≥ N, ∀ y : BishopReal, a ≤ y → y ≤ b → ε < (x n - y).abs := Iff.rfl

/-- A Specker sequence in `[0, 1]` is a sequence `s : Nat → BishopReal` taking values in `[0, 1]`
that is eventually bounded away from each point of `[0, 1]`. -/
def IsSpeckerSeq (s : Nat → BishopReal) : Prop :=
  (∀ n : Nat, 0 ≤ s n ∧ s n ≤ 1) ∧ ∀ y : BishopReal, 0 ≤ y → y ≤ 1 → EventuallyBoundedAway s y

/-- Definitional expansion of `BishopReal.IsSpeckerSeq`. -/
theorem isSpeckerSeq_def (s : Nat → BishopReal) :
    IsSpeckerSeq s =
      ((∀ n : Nat, 0 ≤ s n ∧ s n ≤ 1) ∧
        ∀ y : BishopReal, 0 ≤ y → y ≤ 1 → EventuallyBoundedAway s y) := by rfl

/-- Logical characterization of `BishopReal.IsSpeckerSeq`. -/
@[grind =] theorem isSpeckerSeq_iff {s : Nat → BishopReal} :
    IsSpeckerSeq s ↔
      (∀ n : Nat, 0 ≤ s n ∧ s n ≤ 1) ∧
        ∀ y : BishopReal, 0 ≤ y → y ≤ 1 → EventuallyBoundedAway s y := Iff.rfl

/-! ### Constructive omniscience principles (`LPO`, `MP`) and the Anti-Specker property -/

/-- The Limited Principle of Omniscience (`LPO`): for every binary sequence `a : Nat → Bool`,
either `a n = false` for all `n` or there exists `n` with `a n = true`. -/
def LimitedPrincipleOfOmniscience : Prop :=
  ∀ a : Nat → Bool, (∀ n : Nat, a n = false) ∨ (∃ n : Nat, a n = true)

/-- Definitional expansion of `BishopReal.LimitedPrincipleOfOmniscience`. -/
theorem limitedPrincipleOfOmniscience_def :
    LimitedPrincipleOfOmniscience =
      (∀ a : Nat → Bool, (∀ n : Nat, a n = false) ∨ (∃ n : Nat, a n = true)) := by rfl

/-- Logical characterization of `BishopReal.LimitedPrincipleOfOmniscience`. -/
@[grind =] theorem limitedPrincipleOfOmniscience_iff :
    LimitedPrincipleOfOmniscience ↔
      ∀ a : Nat → Bool, (∀ n : Nat, a n = false) ∨ (∃ n : Nat, a n = true) := Iff.rfl

/-- Equivalence of `LimitedPrincipleOfOmniscience` with `{0, 1}`-valued natural sequences. -/
theorem limitedPrincipleOfOmniscience_iff_nat_binary :
    LimitedPrincipleOfOmniscience ↔
      ∀ a : Nat → Nat, (∀ n : Nat, a n = 0 ∨ a n = 1) →
        (∀ n : Nat, a n = 0) ∨ (∃ n : Nat, a n = 1) := by
  rw [limitedPrincipleOfOmniscience_iff]
  constructor
  · intro hLPO a ha
    rcases hLPO (fun n ↦ decide (a n = 1)) with h0 | ⟨n, hn⟩
    · refine Or.inl fun n ↦ ?_
      have hn1 : a n ≠ 1 := of_decide_eq_false (h0 n)
      exact (ha n).resolve_right hn1
    · exact Or.inr ⟨n, of_decide_eq_true hn⟩
  · intro hNat b
    rcases hNat (fun n ↦ if b n then 1 else 0)
        (fun n ↦ by cases b n <;> [exact Or.inl rfl; exact Or.inr rfl]) with h0 | ⟨n, hn⟩
    · refine Or.inl fun n ↦ ?_
      have h := h0 n
      cases hb : b n <;> simp [hb] at h ⊢
    · refine Or.inr ⟨n, ?_⟩
      cases hb : b n <;> simp [hb] at hn ⊢

/-- Markov's Principle (`MP`): for every binary sequence `a : Nat → Bool`, if it is impossible
that `a n = false` for all `n`, then there exists `n` with `a n = true`. -/
def MarkovPrinciple : Prop :=
  ∀ a : Nat → Bool, ¬ (∀ n : Nat, a n = false) → ∃ n : Nat, a n = true

/-- Definitional expansion of `BishopReal.MarkovPrinciple`. -/
theorem markovPrinciple_def :
    MarkovPrinciple = (∀ a : Nat → Bool, ¬ (∀ n : Nat, a n = false) → ∃ n : Nat, a n = true) := by
  rfl

/-- Logical characterization of `BishopReal.MarkovPrinciple`. -/
@[grind =] theorem markovPrinciple_iff :
    MarkovPrinciple ↔ ∀ a : Nat → Bool, ¬ (∀ n : Nat, a n = false) → ∃ n : Nat, a n = true :=
  Iff.rfl

/-- Equivalence of `MarkovPrinciple` with `{0, 1}`-valued natural sequences. -/
theorem markovPrinciple_iff_nat_binary :
    MarkovPrinciple ↔
      ∀ a : Nat → Nat, (∀ n : Nat, a n = 0 ∨ a n = 1) →
        ¬ (∀ n : Nat, a n = 0) → ∃ n : Nat, a n = 1 := by
  rw [markovPrinciple_iff]
  constructor
  · intro hMP a ha hnot0
    have hnotf : ¬ (∀ n : Nat, decide (a n = 1) = false) := fun hf ↦
      hnot0 fun n ↦ (ha n).resolve_right (of_decide_eq_false (hf n))
    obtain ⟨n, hn⟩ := hMP (fun n ↦ decide (a n = 1)) hnotf
    exact ⟨n, of_decide_eq_true hn⟩
  · intro hNat b hnotf
    have hnot0 : ¬ (∀ n : Nat, (if b n then 1 else 0) = 0) := fun h0 ↦
      hnotf fun n ↦ by have h := h0 n; cases hb : b n <;> simp [hb] at h ⊢
    obtain ⟨n, hn⟩ := hNat (fun n ↦ if b n then 1 else 0)
      (fun n ↦ by cases b n <;> [exact Or.inl rfl; exact Or.inr rfl]) hnot0
    exact ⟨n, by cases hb : b n <;> simp [hb] at hn ⊢⟩

/-- Constructively, `LimitedPrincipleOfOmniscience` implies `MarkovPrinciple`. -/
theorem LimitedPrincipleOfOmniscience.markovPrinciple (h : LimitedPrincipleOfOmniscience) :
    MarkovPrinciple :=
  fun a hnot ↦ (limitedPrincipleOfOmniscience_iff.mp h a).resolve_left hnot

/-- Constructive equivalence of `MarkovPrinciple` with apartness from negated zero-equality:
`MP ↔ ∀ x : BishopReal, ¬ (x ≈ 0) → Apart x 0`. -/
theorem markovPrinciple_iff_apart_zero_of_not_equiv :
    MarkovPrinciple ↔ ∀ x : BishopReal, ¬ (x ≈ 0) → Apart x 0 := by
  rw [markovPrinciple_iff]
  constructor
  · intro hMP x hx
    let a : Nat → Bool := fun n ↦
      @decide (BishopRat.twoMulHalfPow n < (x.seq n).abs) (BishopRat.decidableLT _ _)
    have hnotf : ¬ (∀ n : Nat, a n = false) := fun hf ↦ hx fun n ↦ by
      have hle : (x.seq n).abs ≤ BishopRat.twoMulHalfPow n :=
        BishopRat.not_lt.mp (@of_decide_eq_false _ (BishopRat.decidableLT _ _) (hf n))
      simpa only [seq_zero, BishopRat.sub_zero] using hle
    obtain ⟨n, hn⟩ := hMP a hnotf
    have hgt : BishopRat.twoMulHalfPow n < (x.seq n).abs :=
      @of_decide_eq_true _ (BishopRat.decidableLT _ _) hn
    have habs_pos : (0 : BishopReal) < x.abs :=
      ⟨n, by simpa only [seq_abs, seq_zero, BishopRat.sub_zero] using hgt⟩
    exact (abs_pos_iff_apart_zero x).mp habs_pos
  · intro hApart a hnotf
    let x := binarySeries a
    have hnx0 : ¬ (x ≈ 0) := fun hx0 ↦ hnotf fun k ↦ by
      cases hk : a k
      · rfl
      · have hle : ofRat (BishopRat.halfPow (k + 1)) ≤ 0 :=
          (le_equiv_congr (equiv_refl _) hx0).mp (halfPow_succ_le_binarySeries_of_true a hk)
        exact absurd ((ofRat_lt_ofRat_iff 0 _).mpr (BishopRat.halfPow_pos (k + 1))) hle
    rcases hApart x hnx0 with hlt0 | hpos
    · exact absurd hlt0 (binarySeries_nonneg a)
    · exact exists_true_of_binarySeries_pos a hpos

/-- Constructive equivalence of `MarkovPrinciple` with double-negation elimination for `<`:
`MP ↔ ∀ x y : BishopReal, ¬ (x ≤ y) → y < x`. -/
theorem markovPrinciple_iff_lt_of_not_le :
    MarkovPrinciple ↔ ∀ x y : BishopReal, ¬ (x ≤ y) → y < x := by
  rw [markovPrinciple_iff_apart_zero_of_not_equiv]
  constructor
  · intro hApart x y hnot_le
    have hne : ¬ (x - y ≈ 0) := fun heq ↦ hnot_le fun hyx ↦
      lt_irrefl 0 ((lt_equiv_congr (equiv_refl 0) heq).mp (sub_pos_iff_lt.mpr hyx))
    rcases hApart (x - y) hne with hneg | hpos
    · have hxy : x < y := sub_pos_iff_lt.mp (by simpa only [neg_sub] using neg_pos_iff.mpr hneg)
      exact absurd (le_of_lt hxy) hnot_le
    · exact sub_pos_iff_lt.mp hpos
  · intro hlt x hx0
    have hnot_le : ¬ (x.abs ≤ 0) := fun hle ↦ hx0 (equiv_of_not_apart fun hap ↦
      hle ((abs_pos_iff_apart_zero x).mpr hap))
    exact (abs_pos_iff_apart_zero x).mp (hlt x.abs 0 hnot_le)

/-- The Anti-Specker property `AS_[0,1]` on `BishopReal`: every sequence eventually bounded away
from each point of `[0, 1]` is uniformly eventually bounded away from `[0, 1]`. -/
def AntiSpeckerProperty : Prop :=
  ∀ x : Nat → BishopReal,
    (∀ y : BishopReal, 0 ≤ y → y ≤ 1 → EventuallyBoundedAway x y) →
    UniformlyEventuallyBoundedAwayIcc x 0 1

/-- Definitional expansion of `BishopReal.AntiSpeckerProperty`. -/
theorem antiSpeckerProperty_def :
    AntiSpeckerProperty =
      (∀ x : Nat → BishopReal,
        (∀ y : BishopReal, 0 ≤ y → y ≤ 1 → EventuallyBoundedAway x y) →
        UniformlyEventuallyBoundedAwayIcc x 0 1) := by rfl

/-- Logical characterization of `BishopReal.AntiSpeckerProperty`. -/
@[grind =] theorem antiSpeckerProperty_iff :
    AntiSpeckerProperty ↔
      ∀ x : Nat → BishopReal,
        (∀ y : BishopReal, 0 ≤ y → y ≤ 1 → EventuallyBoundedAway x y) →
        UniformlyEventuallyBoundedAwayIcc x 0 1 := Iff.rfl

/-- Positive-interval rescaling of `AntiSpeckerProperty`: under `AS_[0,1]`, for any `b > 0`, every
sequence eventually bounded away from each point of `[0, b]` is uniformly eventually bounded away
from `[0, b]`. -/
theorem AntiSpeckerProperty.uniformlyEventuallyBoundedAwayIcc_zero_of_pos
    (hAS : AntiSpeckerProperty) {b : BishopReal} (hb : 0 < b) {x : Nat → BishopReal}
    (hx : ∀ y : BishopReal, 0 ≤ y → y ≤ b → EventuallyBoundedAway x y) :
    UniformlyEventuallyBoundedAwayIcc x 0 b := by
  let bInv := invOfPos b hb
  have hbInv_pos : 0 < bInv := invOfPos_pos b hb
  have hbInv_nonneg : 0 ≤ bInv := le_of_lt hbInv_pos
  have hb_nonneg : 0 ≤ b := le_of_lt hb
  let z : Nat → BishopReal := fun n ↦ x n * bInv
  have hz_pt : ∀ u : BishopReal, 0 ≤ u → u ≤ 1 → EventuallyBoundedAway z u := by
    intro u hu0 hu1
    have hub0 : 0 ≤ u * b := mul_nonneg hu0 hb_nonneg
    have hub1 : u * b ≤ b :=
      (le_equiv_congr (equiv_refl _) (one_mul_equiv b)).mp
        (mul_le_mul_of_nonneg_right hu1 hb_nonneg)
    obtain ⟨δ, hδ, N, hN⟩ := eventuallyBoundedAway_iff.mp (hx (u * b) hub0 hub1)
    refine eventuallyBoundedAway_iff.mpr ⟨δ * bInv, mul_pos hδ hbInv_pos, N, fun n hn ↦ ?_⟩
    have hdiff : (z n - u) * b ≈ x n - u * b :=
      calc (x n * bInv - u) * b
          ≈ (x n * bInv) * b - u * b := sub_mul_equiv (x n * bInv) u b
        _ ≈ x n * (bInv * b) - u * b := sub_equiv_congr_left (mul_assoc_equiv (x n) bInv b)
        _ ≈ x n * 1 - u * b :=
            sub_equiv_congr_left (mul_equiv_congr_right (invOfPos_mul_equiv b hb))
        _ ≈ x n - u * b := sub_equiv_congr_left (mul_one_equiv (x n))
    have habs : (z n - u).abs * b ≈ (x n - u * b).abs :=
      calc (z n - u).abs * b
          ≈ (z n - u).abs * b.abs := mul_equiv_congr_right (equiv_symm (abs_of_nonneg hb_nonneg))
        _ ≈ ((z n - u) * b).abs := equiv_symm (abs_mul_equiv (z n - u) b)
        _ ≈ (x n - u * b).abs := abs_equiv_congr hdiff
    have hmul := mul_lt_mul_of_pos_right
      ((lt_equiv_congr (equiv_refl δ) (equiv_symm habs)).mp (hN n hn)) hbInv_pos
    have hrhs : ((z n - u).abs * b) * bInv ≈ (z n - u).abs :=
      calc ((z n - u).abs * b) * bInv
          ≈ (z n - u).abs * (b * bInv) := mul_assoc_equiv _ b bInv
        _ ≈ (z n - u).abs * 1 := mul_equiv_congr_right (mul_invOfPos_equiv b hb)
        _ ≈ (z n - u).abs := mul_one_equiv _
    exact (lt_equiv_congr (equiv_refl _) hrhs).mp hmul
  obtain ⟨ε, hε, N, hN⟩ := uniformlyEventuallyBoundedAwayIcc_iff.mp
    (antiSpeckerProperty_iff.mp hAS z hz_pt)
  refine uniformlyEventuallyBoundedAwayIcc_iff.mpr
    ⟨ε * b, mul_pos hε hb, N, fun n hn y hy0 hyb ↦ ?_⟩
  let u := y * bInv
  have hu0 : 0 ≤ u := mul_nonneg hy0 hbInv_nonneg
  have hu1 : u ≤ 1 :=
    (le_equiv_congr (equiv_refl u) (mul_invOfPos_equiv b hb)).mp
      (mul_le_mul_of_nonneg_right hyb hbInv_nonneg)
  have hlt := mul_lt_mul_of_pos_right (hN n hn u hu0 hu1) hb
  have hrhs : (z n - u).abs * b ≈ (x n - y).abs := by
    have hdiff : (z n - u) * b ≈ x n - y :=
      calc (x n * bInv - y * bInv) * b
          ≈ ((x n - y) * bInv) * b :=
            mul_equiv_congr_left (equiv_symm (sub_mul_equiv (x n) y bInv))
        _ ≈ (x n - y) * (bInv * b) := mul_assoc_equiv (x n - y) bInv b
        _ ≈ (x n - y) * 1 := mul_equiv_congr_right (invOfPos_mul_equiv b hb)
        _ ≈ x n - y := mul_one_equiv (x n - y)
    exact calc (z n - u).abs * b
        ≈ (z n - u).abs * b.abs := mul_equiv_congr_right (equiv_symm (abs_of_nonneg hb_nonneg))
      _ ≈ ((z n - u) * b).abs := equiv_symm (abs_mul_equiv (z n - u) b)
      _ ≈ (x n - y).abs := abs_equiv_congr hdiff
  exact (lt_equiv_congr (equiv_refl (ε * b)) hrhs).mp hlt

end PaperLib.BishopReal

end
