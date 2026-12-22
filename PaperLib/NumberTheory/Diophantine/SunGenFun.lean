module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.PellMatiyasevic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Pell Generating Functions for Sun's 10-Unknown Theorem

Provides the generating-function approximation machinery needed to encode both the central binomial
coefficient `Nat.centralBinom N` and the power `2 ^ N` simultaneously using a single Pell index
`N + 1` (via `Pell.xn hA (N + 1)`):

1. **Cauchy convolution of central binomial coefficients**:
   `∑ k ∈ Finset.range (n + 1), C(2 * k, k) * C(2 * (n - k), n - k) = 4 ^ n`.
2. **Telescoping Pell targets `targetS` and `targetT`**:
   exact congruences modulo `2 * A` extracting `C(2 * m + 2, m + 1) - C(2 * m, m)` and
   `3 * 2 ^ (2 * m)` respectively.
3. **Polynomial residual bounds and uniqueness (`targetS_residual_spec`, `targetT_residual_spec`)**:
   explicit degree-4 polynomial residuals `residualS` and `residualT` that pin `|S| = targetS hA N`
   and `|T| = targetT hA N` via sharp denominator-cleared inequalities.

## References

- Z.-W. Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. **64** (2021),
  no. 2, 281–306, DOI: `10.1007/s11425-020-1813-5`.
- J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic **47** (1982), no. 3,
  549–571, DOI: `10.2307/2273588`.
* Yuchen Ding, Junfeng Li, *An AI Proof of 18-Variable Undecidability for Diophantine Equations
  over $\mathbb Z[i]$*, arXiv:2606.12776 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SunGenFun

/-! ### 1. Cauchy Convolution of Central Binomial Coefficients -/

/-- Exact value of `Ring.choose (-1 / 2 : ℚ) n` in terms of `Nat.centralBinom n`. -/
private lemma ring_choose_neg_half (n : ℕ) :
    Ring.choose (-1 / 2 : ℚ) n = (-1 / 4 : ℚ) ^ n * (Nat.centralBinom n : ℚ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℚ) * Ring.choose (-1 / 2 : ℚ) (k + 1) =
        (-1 / 2 - (k : ℚ)) * Ring.choose (-1 / 2 : ℚ) k := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℚ) (k + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℚ) k
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
        Nat.factorial_succ, mul_nsmul] at h1
      simp only [nsmul_eq_mul] at h1 h2
      have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [h2] at h1
      have : (k.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) * Ring.choose (-1 / 2 : ℚ) (k + 1)) =
          (k.factorial : ℚ) * ((-1 / 2 - (k : ℚ)) * Ring.choose (-1 / 2 : ℚ) k) := by
        linarith
      exact mul_left_cancel₀ hfac_ne this
    have hcb : ((k + 1 : ℕ) : ℚ) * (Nat.centralBinom (k + 1) : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    apply mul_left_cancel₀ hk1
    rw [hstep, ih, pow_succ]
    calc (-1 / 2 - (k : ℚ)) * ((-1 / 4 : ℚ) ^ k * (Nat.centralBinom k : ℚ))
        = (-1 / 4 : ℚ) ^ k * (-1 / 4 : ℚ) *
            (2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ)) := by ring
      _ = (-1 / 4 : ℚ) ^ k * (-1 / 4 : ℚ) *
            (((k + 1 : ℕ) : ℚ) * (Nat.centralBinom (k + 1) : ℚ)) := by rw [← hcb]
      _ = ((k + 1 : ℕ) : ℚ) *
            ((-1 / 4 : ℚ) ^ k * (-1 / 4 : ℚ) * (Nat.centralBinom (k + 1) : ℚ)) := by ring

/-- Exact value of `Ring.choose (-1 : ℚ) n = (-1) ^ n`. -/
private lemma ring_choose_neg_one (n : ℕ) : Ring.choose (-1 : ℚ) n = (-1 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-1 : ℚ) (k + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-1 : ℚ) k
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
      Nat.factorial_succ, mul_nsmul] at h1
    simp only [nsmul_eq_mul] at h1 h2
    rw [h2, ih] at h1
    have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    apply mul_left_cancel₀ hk1
    apply mul_left_cancel₀ hfac_ne
    have hmul : ((k + 1 : ℕ) : ℚ) * ((k.factorial : ℚ) * Ring.choose (-1 : ℚ) (k + 1)) =
        (k.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) * Ring.choose (-1 : ℚ) (k + 1)) := by ring
    rw [pow_succ]
    push_cast at h1 ⊢
    nlinarith

/-- **Cauchy convolution of central binomial coefficients**:
`∑ k ∈ Finset.range (n + 1), C(2 * k, k) * C(2 * (n - k), n - k) = 4 ^ n`. -/
theorem sum_centralBinom_mul_centralBinom (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.centralBinom k * Nat.centralBinom (n - k) = 4 ^ n := by
  have hcv := Ring.add_choose_eq (r := (-1 / 2 : ℚ)) (s := (-1 / 2 : ℚ)) n (Commute.all _ _)
  have hhalf : (-1 / 2 : ℚ) + (-1 / 2 : ℚ) = -1 := by norm_num
  rw [hhalf, ring_choose_neg_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.choose (-1 / 2 : ℚ) i * Ring.choose (-1 / 2 : ℚ) j)] at hcv
  have hsum : ∑ k ∈ Finset.range (n + 1),
      Ring.choose (-1 / 2 : ℚ) k * Ring.choose (-1 / 2 : ℚ) (n - k) =
      (-1 / 4 : ℚ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.centralBinom k : ℚ) * (Nat.centralBinom (n - k) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ring_choose_neg_half k, ring_choose_neg_half (n - k)]
    have hpow : (-1 / 4 : ℚ) ^ k * (-1 / 4 : ℚ) ^ (n - k) = (-1 / 4 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    calc (-1 / 4 : ℚ) ^ k * (Nat.centralBinom k : ℚ) *
          ((-1 / 4 : ℚ) ^ (n - k) * (Nat.centralBinom (n - k) : ℚ))
        = ((-1 / 4 : ℚ) ^ k * (-1 / 4 : ℚ) ^ (n - k)) *
          ((Nat.centralBinom k : ℚ) * (Nat.centralBinom (n - k) : ℚ)) := by ring
      _ = (-1 / 4 : ℚ) ^ n *
          ((Nat.centralBinom k : ℚ) * (Nat.centralBinom (n - k) : ℚ)) := by rw [hpow]
  rw [hsum] at hcv
  have hq : (∑ k ∈ Finset.range (n + 1),
      (Nat.centralBinom k : ℚ) * (Nat.centralBinom (n - k) : ℚ)) = (4 : ℚ) ^ n := by
    have hmul := congrArg (fun x : ℚ ↦ (-4 : ℚ) ^ n * x) hcv.symm
    rw [← mul_assoc, ← mul_pow, ← mul_pow] at hmul
    norm_num at hmul
    exact hmul
  exact_mod_cast hq

/-! ### 2. Telescoping Pell Targets and Congruences Modulo `2 * A` -/

/-- Paired sequence `b n = a n + a (n - 2)` (with `b n = a n` for `n < 2`). -/
def pairSeq (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 2 then a n else a n + a (n - 2)

@[simp]
theorem pairSeq_zero (a : ℕ → ℕ) : pairSeq a 0 = a 0 := by
  simp [pairSeq]

/-- Explicit integer target `∑_{n=0}^{N+1} (pairSeq a n) * (2 * Pell.xn hA (N + 2 - n)) +
pairSeq a (N + 2)` approximating `4 * A * x_{N+1}(A) * ∑ a_n α^{-n}`. -/
def pellGenTarget {A : ℕ} (hA : 1 < A) (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  (∑ n ∈ Finset.range (N + 2), pairSeq a n * (2 * Pell.xn hA (N + 2 - n))) + pairSeq a (N + 2)

/-- Exact target for the central-binomial generating function (`1 / √(1 - 4/α)`). -/
def targetS {A : ℕ} (hA : 1 < A) (N : ℕ) : ℕ :=
  pellGenTarget hA Nat.centralBinom N

/-- Exact target for the power-of-two generating function (`1 / (1 - 2/α)`). -/
def targetT {A : ℕ} (hA : 1 < A) (N : ℕ) : ℕ :=
  pellGenTarget hA (fun n ↦ 2 ^ n) N

/-- Modulo `2 * A`, `2 * Pell.xn hA (2 * k) ≡ 2 * (-1) ^ k` and
`2 * Pell.xn hA (2 * k + 1) ≡ 0`. -/
private lemma two_mul_xn_modEq {A : ℕ} (hA : 1 < A) :
    ∀ k : ℕ, (2 * Pell.xn hA (2 * k) : ℤ) ≡ 2 * (-1 : ℤ) ^ k [ZMOD (2 * A : ℤ)] ∧
      (2 * Pell.xn hA (2 * k + 1) : ℤ) ≡ 0 [ZMOD (2 * A : ℤ)] := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp [Pell.xn_zero]
    · simp only [mul_zero, zero_add, Pell.xn_one]
      exact Int.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩
  | succ k ih =>
    have hrec : ∀ n : ℕ,
        (2 * Pell.xn hA (n + 2) : ℤ) ≡ -(2 * Pell.xn hA n : ℤ) [ZMOD (2 * A : ℤ)] := by
      intro n
      have hx : (Pell.xn hA (n + 2) : ℤ) + (Pell.xn hA n : ℤ) =
          (2 * A : ℤ) * (Pell.xn hA (n + 1) : ℤ) := by
        exact_mod_cast Pell.xn_succ_succ (a1 := hA) n
      rw [Int.modEq_iff_dvd]
      refine ⟨-(2 * Pell.xn hA (n + 1) : ℤ), ?_⟩
      linarith
    constructor
    · have h1 := hrec (2 * k)
      have h2 := ih.1.neg
      have heq : -(2 * (-1 : ℤ) ^ k) = 2 * (-1 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring
      rw [heq] at h2
      simpa [show 2 * (k + 1) = 2 * k + 2 by ring] using h1.trans h2
    · have h1 := hrec (2 * k + 1)
      have h2 := ih.2.neg
      simpa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] using h1.trans h2

/-- Telescoping alternating sum of `pairSeq a` on even indices. -/
private lemma sum_pairSeq_alt (a : ℕ → ℕ) :
    ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
        (pairSeq a (2 * (m - k)) : ℤ) * (-1 : ℤ) ^ (k + 1)) = -(a (2 * m) : ℤ) := by
  intro m
  induction m with
  | zero =>
    simp [pairSeq]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hfirst : (pairSeq a (2 * (m + 1 - 0)) : ℤ) * (-1 : ℤ) ^ (0 + 1) =
        -((a (2 * m + 2) : ℤ) + (a (2 * m) : ℤ)) := by
      have h2 : 2 * (m + 1 - 0) = 2 * m + 2 := by omega
      have hnot : ¬ 2 * m + 2 < 2 := by omega
      rw [h2]
      simp only [zero_add, pow_one, mul_neg_one, pairSeq, hnot, ↓reduceIte,
        show 2 * m + 2 - 2 = 2 * m by omega, Nat.cast_add]
    have hrest : (∑ k ∈ Finset.range (m + 1),
        (pairSeq a (2 * (m + 1 - (k + 1))) : ℤ) * (-1 : ℤ) ^ (k + 1 + 1)) =
        -(∑ k ∈ Finset.range (m + 1),
          (pairSeq a (2 * (m - k)) : ℤ) * (-1 : ℤ) ^ (k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, pow_succ]
      ring
    rw [hfirst, hrest, ih, show 2 * (m + 1) = 2 * m + 2 by ring]
    ring

/-- **Exact telescoping congruence modulo `2 * A`** for `pellGenTarget hA a (2 * m)`:
`(pellGenTarget hA a (2 * m) : ℤ) ≡ (a (2 * m + 2) : ℤ) - (a (2 * m) : ℤ) [ZMOD 2 * A]`. -/
theorem pellGenTarget_modEq {A : ℕ} (hA : 1 < A) (a : ℕ → ℕ) (m : ℕ) :
    (pellGenTarget hA a (2 * m) : ℤ) ≡
      (a (2 * m + 2) : ℤ) - (a (2 * m) : ℤ) [ZMOD (2 * A : ℤ)] := by
  unfold pellGenTarget
  push_cast
  have hsum_mod : (∑ n ∈ Finset.range (2 * m + 2),
      (pairSeq a n : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - n) : ℤ))) ≡
      ∑ k ∈ Finset.range (m + 1),
        (pairSeq a (2 * (m - k)) : ℤ) * (2 * (-1 : ℤ) ^ (k + 1)) [ZMOD (2 * A : ℤ)] := by
    have hsplit : ∀ r : ℕ,
        ∑ n ∈ Finset.range (2 * r),
          (pairSeq a n : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - n) : ℤ)) =
        ∑ j ∈ Finset.range r,
          ((pairSeq a (2 * j) : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - 2 * j) : ℤ)) +
           (pairSeq a (2 * j + 1) : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - (2 * j + 1)) : ℤ))) := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ihr, add_assoc]
    have h2m : Finset.range (2 * m + 2) = Finset.range (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    rw [h2m, hsplit (m + 1)]
    have hrev : ∑ k ∈ Finset.range (m + 1),
          (pairSeq a (2 * (m - k)) : ℤ) * (2 * (-1 : ℤ) ^ (k + 1)) =
        ∑ j ∈ Finset.range (m + 1),
          (pairSeq a (2 * j) : ℤ) * (2 * (-1 : ℤ) ^ (m - j + 1)) := by
      rw [← Finset.sum_range_reflect (fun j ↦ (pairSeq a (2 * j) : ℤ) *
        (2 * (-1 : ℤ) ^ (m - j + 1))) (m + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : m + 1 - 1 - k = m - k := by omega
      have h2 : m - (m - k) + 1 = k + 1 := by omega
      rw [h1, h2]
    rw [hrev]
    have hmod_sum : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ m) →
        ∑ j ∈ s, ((pairSeq a (2 * j) : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - 2 * j) : ℤ)) +
          (pairSeq a (2 * j + 1) : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - (2 * j + 1)) : ℤ))) ≡
        ∑ j ∈ s, (pairSeq a (2 * j) : ℤ) * (2 * (-1 : ℤ) ^ (m - j + 1)) [ZMOD (2 * A : ℤ)] := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [Int.ModEq.refl]
      | insert j s hj ih =>
        intro hle
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have hj_le : j ≤ m := hle j (Finset.mem_insert_self j s)
        have heven : 2 * m + 2 - 2 * j = 2 * (m - j + 1) := by omega
        have hodd : 2 * m + 2 - (2 * j + 1) = 2 * (m - j) + 1 := by omega
        have hstep : (pairSeq a (2 * j) : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - 2 * j) : ℤ)) +
            (pairSeq a (2 * j + 1) : ℤ) * (2 * (Pell.xn hA (2 * m + 2 - (2 * j + 1)) : ℤ)) ≡
            (pairSeq a (2 * j) : ℤ) * (2 * (-1 : ℤ) ^ (m - j + 1)) [ZMOD (2 * A : ℤ)] := by
          rw [heven, hodd]
          have h1 := ((two_mul_xn_modEq hA (m - j + 1)).1).mul_left (pairSeq a (2 * j) : ℤ)
          have h2 := ((two_mul_xn_modEq hA (m - j)).2).mul_left (pairSeq a (2 * j + 1) : ℤ)
          simpa only [mul_zero, add_zero] using h1.add h2
        exact hstep.add (ih fun x hx ↦ hle x (Finset.mem_insert_of_mem hx))
    exact hmod_sum (Finset.range (m + 1)) fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlast : (pairSeq a (2 * m + 2) : ℤ) = (a (2 * m + 2) : ℤ) + (a (2 * m) : ℤ) := by
    simp only [pairSeq]
    have hnot : ¬ 2 * m + 2 < 2 := by omega
    simp only [hnot, ↓reduceIte, show 2 * m + 2 - 2 = 2 * m by omega, Nat.cast_add]
  have htel : ∑ k ∈ Finset.range (m + 1),
      (pairSeq a (2 * (m - k)) : ℤ) * (2 * (-1 : ℤ) ^ (k + 1)) = -(2 * (a (2 * m) : ℤ)) := by
    have hfac : ∑ k ∈ Finset.range (m + 1),
        (pairSeq a (2 * (m - k)) : ℤ) * (2 * (-1 : ℤ) ^ (k + 1)) =
        2 * ∑ k ∈ Finset.range (m + 1),
          (pairSeq a (2 * (m - k)) : ℤ) * (-1 : ℤ) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, sum_pairSeq_alt a m]
    ring
  have hcomb := hsum_mod.add_right (pairSeq a (2 * m + 2) : ℤ)
  rw [htel, hlast] at hcomb
  have hrhs : -(2 * (a (2 * m) : ℤ)) + ((a (2 * m + 2) : ℤ) + (a (2 * m) : ℤ)) =
      (a (2 * m + 2) : ℤ) - (a (2 * m) : ℤ) := by ring
  rw [hrhs] at hcomb
  exact hcomb

/-- Exact congruence for `targetS hA (2 * m)` modulo `2 * A`. -/
theorem targetS_modEq {A : ℕ} (hA : 1 < A) (m : ℕ) :
    (targetS hA (2 * m) : ℤ) ≡
      (Nat.centralBinom (2 * m + 2) : ℤ) - (Nat.centralBinom (2 * m) : ℤ) [ZMOD (2 * A : ℤ)] :=
  pellGenTarget_modEq hA Nat.centralBinom m

/-- Exact congruence for `targetT hA (2 * m)` modulo `2 * A`:
`(targetT hA (2 * m) : ℤ) ≡ 3 * 2 ^ (2 * m) [ZMOD 2 * A]`. -/
theorem targetT_modEq {A : ℕ} (hA : 1 < A) (m : ℕ) :
    (targetT hA (2 * m) : ℤ) ≡ (3 * 2 ^ (2 * m) : ℤ) [ZMOD (2 * A : ℤ)] := by
  have h := pellGenTarget_modEq hA (fun n ↦ 2 ^ n) m
  have heq : ((2 ^ (2 * m + 2) : ℕ) : ℤ) - ((2 ^ (2 * m) : ℕ) : ℤ) =
      3 * (2 : ℤ) ^ (2 * m) := by
    push_cast
    rw [pow_add]
    ring
  rw [heq] at h
  exact h

/-! ### 3. Binet Formula and Real Approximation of `pellGenTarget` -/

/-- Closed-form Binet identity `2 * Pell.xn hA k = α ^ k + β ^ k` where
`α = A + √(A ^ 2 - 1)` and `β = A - √(A ^ 2 - 1)`. -/
private lemma two_mul_xn_eq_binet {A : ℕ} (hA : 1 < A) (k : ℕ) :
    let α : ℝ := (A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 1)
    let β : ℝ := (A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 1)
    2 * (Pell.xn hA k : ℝ) = α ^ k + β ^ k := by
  intro α β
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hsq : Real.sqrt ((A : ℝ) ^ 2 - 1) ^ 2 = (A : ℝ) ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hsum : α + β = 2 * (A : ℝ) := by simp only [α, β]; ring
  have hprod : α * β = 1 := by
    simp only [α, β]
    nlinarith [hsq]
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Pell.xn_zero]; norm_num
    | 1 =>
      simp only [Pell.xn_one, pow_one]
      linarith [hsum]
    | m + 2 =>
      have hrec : (Pell.xn hA (m + 2) : ℝ) + (Pell.xn hA m : ℝ) =
          2 * (A : ℝ) * (Pell.xn hA (m + 1) : ℝ) := by
        exact_mod_cast Pell.xn_succ_succ (a1 := hA) m
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hpow : α ^ (m + 2) + β ^ (m + 2) =
          (α + β) * (α ^ (m + 1) + β ^ (m + 1)) - (α * β) * (α ^ m + β ^ m) := by
        ring
      rw [hpow, hsum, hprod, one_mul, ← h1, ← h0]
      linarith

/-- Standard real bounds on the Pell quadratic roots `α = A + √(A^2 - 1)` and
`β = A - √(A^2 - 1)` when `1024 * 4 ^ M ≤ A`. -/
private lemma pellRoot_bounds {A M : ℕ} (hA_big : 1024 * 4 ^ M ≤ A) :
    let α : ℝ := (A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 1)
    let β : ℝ := (A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 1)
    (1024 : ℝ) ≤ (A : ℝ) ∧
    Real.sqrt ((A : ℝ) ^ 2 - 1) ^ 2 = (A : ℝ) ^ 2 - 1 ∧
    0 ≤ Real.sqrt ((A : ℝ) ^ 2 - 1) ∧
    (A : ℝ) - 1 < Real.sqrt ((A : ℝ) ^ 2 - 1) ∧
    Real.sqrt ((A : ℝ) ^ 2 - 1) < (A : ℝ) ∧
    2 * (A : ℝ) - 1 < α ∧
    0 < α ∧
    α * β = 1 ∧
    0 < β ∧
    β ≤ 1 / (1024 * (4 : ℝ) ^ M) := by
  intro α β
  have hA_big_r : 1024 * (4 : ℝ) ^ M ≤ (A : ℝ) := by exact_mod_cast hA_big
  have hA_ge : (1024 : ℝ) ≤ (A : ℝ) := by
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    nlinarith
  have hsq : Real.sqrt ((A : ℝ) ^ 2 - 1) ^ 2 = (A : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hrt_nn : 0 ≤ Real.sqrt ((A : ℝ) ^ 2 - 1) := Real.sqrt_nonneg _
  have hrt_gt : (A : ℝ) - 1 < Real.sqrt ((A : ℝ) ^ 2 - 1) := by nlinarith
  have hrt_lt : Real.sqrt ((A : ℝ) ^ 2 - 1) < (A : ℝ) := by nlinarith
  have hα_gt : 2 * (A : ℝ) - 1 < α := by simp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hprod : α * β = 1 := by simp only [α, β]; nlinarith [hsq]
  have hβ_pos : 0 < β := by nlinarith
  have hβ_le : β ≤ 1 / (1024 * (4 : ℝ) ^ M) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 1024 * (4 : ℝ) ^ M ≤ α := by linarith
    nlinarith
  exact ⟨hA_ge, hsq, hrt_nn, hrt_gt, hrt_lt, hα_gt, hα_pos, hprod, hβ_pos, hβ_le⟩

/-- Decomposition of `pellGenTarget hA a N` in terms of `α ^ (N + 2) + α ^ N` and the
finite generating polynomial `∑ n ∈ range (N + 3), a n * β ^ n`. -/
private lemma pellGenTarget_sub_approx {A : ℕ} (hA : 1 < A) (a : ℕ → ℕ) {N : ℕ}
    (ha_le : ∀ n : ℕ, a n ≤ 4 ^ n) (hA_big : 1024 * 4 ^ (N + 2) ≤ A) :
    let α : ℝ := (A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 1)
    let β : ℝ := (A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 1)
    let M : ℕ := N + 2
    let P_M : ℝ := ∑ n ∈ Finset.range (M + 1), (a n : ℝ) * β ^ n
    |(pellGenTarget hA a N : ℝ) - (α ^ M + α ^ N) * P_M| ≤ 1 / 256 := by
  intro α β M P_M
  have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  obtain ⟨_, _, _, _, _, _, _, hprod, hβ_pos, hβ_le⟩ := pellRoot_bounds hA_big
  have hβ_lt1 : β < 1 := by
    have : 1 / (1024 * (4 : ℝ) ^ M) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := M)]
    linarith
  have hpow_mul : ∀ k j : ℕ, j ≤ k → α ^ k * β ^ j = α ^ (k - j) := by
    intro k j hjk
    have : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
    conv_lhs => rw [this, pow_add, mul_assoc, ← mul_pow, hprod, one_pow, mul_one]
  have hpow_mul' : ∀ k j : ℕ, k ≤ j → α ^ k * β ^ j = β ^ (j - k) := by
    intro k j hkj
    have : j = k + (j - k) := (Nat.add_sub_cancel' hkj).symm
    conv_lhs => rw [this, pow_add, ← mul_assoc, ← mul_pow, hprod, one_pow, one_mul]
  have hexp1 : α ^ M * P_M = ∑ n ∈ Finset.range (M + 1), (a n : ℝ) * α ^ (M - n) := by
    simp only [P_M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [mul_left_comm, hpow_mul M n hn_le]
  have hexp2 : α ^ N * P_M =
      (∑ n ∈ Finset.range (N + 1), (a n : ℝ) * α ^ (N - n)) +
      (a (N + 1) : ℝ) * β + (a (N + 2) : ℝ) * β ^ 2 := by
    simp only [P_M, show M + 1 = N + 1 + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum]
    have hsum_eq : ∑ n ∈ Finset.range (N + 1), α ^ N * ((a n : ℝ) * β ^ n) =
        ∑ n ∈ Finset.range (N + 1), (a n : ℝ) * α ^ (N - n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [mul_left_comm, hpow_mul N n hn_le]
    have ht1 : α ^ N * ((a (N + 1) : ℝ) * β ^ (N + 1)) = (a (N + 1) : ℝ) * β := by
      rw [mul_left_comm, hpow_mul' N (N + 1) (by omega)]; simp
    have ht2 : α ^ N * ((a (N + 2) : ℝ) * β ^ (N + 2)) = (a (N + 2) : ℝ) * β ^ 2 := by
      rw [mul_left_comm, hpow_mul' N (N + 2) (by omega)]; simp
    rw [hsum_eq, ht1, ht2]
  have hmain_sum : ∑ n ∈ Finset.range (M + 1), (pairSeq a n : ℝ) * α ^ (M - n) =
      (∑ n ∈ Finset.range (M + 1), (a n : ℝ) * α ^ (M - n)) +
      (∑ n ∈ Finset.range (N + 1), (a n : ℝ) * α ^ (N - n)) := by
    have hsplit : ∑ n ∈ Finset.range (M + 1), (pairSeq a n : ℝ) * α ^ (M - n) =
        (∑ n ∈ Finset.range (M + 1), (a n : ℝ) * α ^ (M - n)) +
        ∑ n ∈ Finset.range (M + 1),
          (if n < 2 then (0 : ℝ) else (a (n - 2) : ℝ)) * α ^ (M - n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      unfold pairSeq
      split_ifs <;> push_cast <;> ring
    rw [hsplit]
    congr 1
    rw [show M + 1 = 2 + (N + 1) by omega, Finset.sum_range_add]
    have hfirst2 : ∑ k ∈ Finset.range 2,
        (if k < 2 then (0 : ℝ) else (a (k - 2) : ℝ)) * α ^ (M - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : k < 2 := Finset.mem_range.mp hk
      simp [hk2]
    rw [hfirst2, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hnot : ¬ 2 + n < 2 := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, show M - (2 + n) = N - n by omega]
  have htarget_eq : (pellGenTarget hA a N : ℝ) =
      (∑ n ∈ Finset.range (M + 1), (pairSeq a n : ℝ) * α ^ (M - n)) +
      (∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * β ^ (M - n)) := by
    unfold pellGenTarget
    push_cast
    have h1 : ∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * (2 * (Pell.xn hA (M - n) : ℝ)) =
        (∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * α ^ (M - n)) +
        (∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * β ^ (M - n)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [two_mul_xn_eq_binet hA (M - n)]
      ring
    rw [h1, Finset.sum_range_succ (fun n ↦ (pairSeq a n : ℝ) * α ^ (M - n)) M]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring
  have hdiff : (pellGenTarget hA a N : ℝ) - (α ^ M + α ^ N) * P_M =
      (∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * β ^ (M - n)) -
      ((a (N + 1) : ℝ) * β + (a (N + 2) : ℝ) * β ^ 2) := by
    rw [htarget_eq, add_mul, hexp1, hexp2, hmain_sum]
    ring
  rw [hdiff]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * β ^ (M - n) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hβ_pos) _)
  have htail_nn : 0 ≤ (a (N + 1) : ℝ) * β + (a (N + 2) : ℝ) * β ^ 2 := by positivity
  have hsum_le : ∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * β ^ (M - n) ≤ 1 / 256 := by
    have hterm : ∀ n ∈ Finset.range M,
        (pairSeq a n : ℝ) * β ^ (M - n) ≤ 2 * (4 : ℝ) ^ n * β := by
      intro n hn
      have hn_lt : n < M := Finset.mem_range.mp hn
      have hpn : (pairSeq a n : ℝ) ≤ 2 * (4 : ℝ) ^ n := by
        unfold pairSeq
        split_ifs with h2
        · have h1 : (a n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast ha_le n
          have : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
          linarith
        · have h1 : (a n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast ha_le n
          have h2' : (a (n - 2) : ℝ) ≤ (4 : ℝ) ^ (n - 2) := by exact_mod_cast ha_le (n - 2)
          have h3 : (4 : ℝ) ^ (n - 2) ≤ (4 : ℝ) ^ n :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 2)
          push_cast; linarith
      have hβp : β ^ (M - n) ≤ β := by
        calc β ^ (M - n) ≤ β ^ 1 :=
              pow_le_pow_of_le_one (le_of_lt hβ_pos) (le_of_lt hβ_lt1) (by omega)
          _ = β := pow_one β
      exact mul_le_mul hpn hβp (pow_nonneg (le_of_lt hβ_pos) _) (by positivity)
    have hgeom : ∑ n ∈ Finset.range M, (4 : ℝ) ^ n ≤ (4 : ℝ) ^ M := by
      have hg := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) M
      have h1 : ((4 : ℝ) ^ M - 1) / (4 - 1) ≤ (4 : ℝ) ^ M := by linarith
      linarith
    calc ∑ n ∈ Finset.range M, (pairSeq a n : ℝ) * β ^ (M - n)
        ≤ ∑ n ∈ Finset.range M, (2 * (4 : ℝ) ^ n * β) := Finset.sum_le_sum hterm
      _ = 2 * β * ∑ n ∈ Finset.range M, (4 : ℝ) ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * β * (4 : ℝ) ^ M := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 2 * (1 / (1024 * (4 : ℝ) ^ M)) * (4 : ℝ) ^ M := by nlinarith [hβ_le, h4M_pos]
      _ = 1 / 512 := by field_simp; ring
      _ ≤ 1 / 256 := by norm_num
  have htail_le : (a (N + 1) : ℝ) * β + (a (N + 2) : ℝ) * β ^ 2 ≤ 1 / 256 := by
    have h1 : (a (N + 1) : ℝ) ≤ (4 : ℝ) ^ M := by
      have : a (N + 1) ≤ 4 ^ (N + 1) := ha_le (N + 1)
      have : (a (N + 1) : ℝ) ≤ (4 : ℝ) ^ (N + 1) := by exact_mod_cast this
      exact le_trans this (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (a (N + 2) : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast ha_le (N + 2)
    have hβ2 : β ^ 2 ≤ β := by nlinarith
    calc (a (N + 1) : ℝ) * β + (a (N + 2) : ℝ) * β ^ 2
        ≤ (4 : ℝ) ^ M * β + (4 : ℝ) ^ M * β := by nlinarith
      _ ≤ 2 * (4 : ℝ) ^ M * (1 / (1024 * (4 : ℝ) ^ M)) := by nlinarith [hβ_le, h4M_pos]
      _ = 1 / 512 := by field_simp; ring
      _ ≤ 1 / 256 := by norm_num
  rw [abs_le]
  constructor <;> linarith

/-! ### 4. Polynomial Residuals and Uniqueness Theorems -/

/-- Polynomial residual for `S`: `E_S(A, x_sq, S) = (16 A^2 x_sq + (4 A - 1) S^2)^2 -
16 S^4 (A^2 - 1)`. -/
def residualS (A x_sq S : ℤ) : ℤ :=
  (16 * A ^ 2 * x_sq + (4 * A - 1) * S ^ 2) ^ 2 - 16 * S ^ 4 * (A ^ 2 - 1)

/-- Explicit formula for `residualS`. -/
theorem residualS_eq (A x_sq S : ℤ) :
    residualS A x_sq S =
      (16 * A ^ 2 * x_sq + (4 * A - 1) * S ^ 2) ^ 2 - 16 * S ^ 4 * (A ^ 2 - 1) := by
  unfold residualS; rfl

@[simp]
theorem residualS_zero (A x_sq : ℤ) :
    residualS A x_sq 0 = (16 * A ^ 2 * x_sq) ^ 2 := by
  simp [residualS]

/-- Polynomial residual for `T`: `E_T(A, x_sq, T) = ((8 A^2 - 4 A - 3) T^2 - 16 A^2 x_sq)^2 -
(4 (2 A - 1))^2 T^4 (A^2 - 1)`. -/
def residualT (A x_sq T : ℤ) : ℤ :=
  ((8 * A ^ 2 - 4 * A - 3) * T ^ 2 - 16 * A ^ 2 * x_sq) ^ 2 -
    (4 * (2 * A - 1)) ^ 2 * T ^ 4 * (A ^ 2 - 1)

/-- Explicit formula for `residualT`. -/
theorem residualT_eq (A x_sq T : ℤ) :
    residualT A x_sq T =
      ((8 * A ^ 2 - 4 * A - 3) * T ^ 2 - 16 * A ^ 2 * x_sq) ^ 2 -
        (4 * (2 * A - 1)) ^ 2 * T ^ 4 * (A ^ 2 - 1) := by
  unfold residualT; rfl

@[simp]
theorem residualT_zero (A x_sq : ℤ) :
    residualT A x_sq 0 = (16 * A ^ 2 * x_sq) ^ 2 := by
  simp [residualT]

/-- Core quadratic approximation for the central-binomial polynomial
`P_M(β) = ∑ n ∈ range (M + 1), C(2 n, n) * β ^ n`:
`|(1 - 4 * β) * P_M ^ 2 - 1| ≤ 2 * (4 * β) ^ (M + 1)` whenever `0 ≤ β` and `8 * β ≤ 1`. -/
private lemma one_sub_four_mul_sq_centralBinom_poly (M : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ8 : 8 * β ≤ 1) :
    let P_M : ℝ := ∑ n ∈ Finset.range (M + 1), (Nat.centralBinom n : ℝ) * β ^ n
    |(1 - 4 * β) * P_M ^ 2 - 1| ≤ 2 * (4 * β) ^ (M + 1) := by
  intro P_M
  let c : ℕ → ℝ := fun i ↦ if i ≤ M then (Nat.centralBinom i : ℝ) else 0
  let b : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), c i * c (k - i)
  have hP_sq : P_M ^ 2 = ∑ k ∈ Finset.range (2 * M + 1), b k * β ^ k := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hcard := Finset.sum_fiberwise_of_maps_to
      (s := Finset.range (M + 1) ×ˢ Finset.range (M + 1))
      (t := Finset.range (2 * M + 1)) (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (f := fun p : ℕ × ℕ ↦ (Nat.centralBinom p.1 : ℝ) * β ^ p.1 *
        ((Nat.centralBinom p.2 : ℝ) * β ^ p.2))
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1 h2 ⊢; omega)
    rw [← hcard]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    have hfilter : ∑ i ∈ Finset.range (k + 1), c i * c (k - i) * β ^ k =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i ≤ M ∧ k - i ≤ M),
          (Nat.centralBinom i : ℝ) * (Nat.centralBinom (k - i) : ℝ) * β ^ k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i ≤ M ∧ k - i ≤ M
      · simp [c, h]
      · simp only [h, ↓reduceIte, c]
        by_cases h1 : i ≤ M
        · have h2 : ¬ k - i ≤ M := fun h2 ↦ h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    rw [hfilter]
    refine Finset.sum_nbij' (fun p ↦ p.1) (fun i ↦ (i, k - i)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter] at hp
      ext <;> [rfl; omega]
    · intro i _; rfl
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hsub : k - p.1 = p.2 := by omega
      rw [hsub, ← hp.2, pow_add]
      ring
  have hb_eq : ∀ k ≤ M, b k = (4 : ℝ) ^ k := fun k hk ↦ by
    have : b k = ∑ i ∈ Finset.range (k + 1),
        (Nat.centralBinom i : ℝ) * (Nat.centralBinom (k - i) : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [c, show i ≤ M by omega, show k - i ≤ M by omega, ↓reduceIte]
    rw [this]
    exact_mod_cast sum_centralBinom_mul_centralBinom k
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by unfold c; split_ifs <;> positivity)
      (by unfold c; split_ifs <;> positivity)
  have hb_le : ∀ k, b k ≤ (4 : ℝ) ^ k := fun k ↦ by
    have h1 : b k ≤ ∑ i ∈ Finset.range (k + 1),
        (Nat.centralBinom i : ℝ) * (Nat.centralBinom (k - i) : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc1 : c i ≤ (Nat.centralBinom i : ℝ) := by
        dsimp only [c]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      have hc2 : c (k - i) ≤ (Nat.centralBinom (k - i) : ℝ) := by
        dsimp only [c]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      exact mul_le_mul hc1 hc2 (by dsimp only [c]; split_ifs <;> positivity) (Nat.cast_nonneg _)
    have h2 : (∑ i ∈ Finset.range (k + 1),
        (Nat.centralBinom i : ℝ) * (Nat.centralBinom (k - i) : ℝ)) = (4 : ℝ) ^ k := by
      exact_mod_cast sum_centralBinom_mul_centralBinom k
    linarith
  have hmul_sub : (1 - 4 * β) * P_M ^ 2 - 1 =
      (∑ k ∈ Finset.Icc (M + 1) (2 * M), (b k - 4 * b (k - 1)) * β ^ k) -
      4 * b (2 * M) * β ^ (2 * M + 1) := by
    rw [hP_sq, sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range (2 * M + 1), 4 * β * (b k * β ^ k) =
        ∑ k ∈ Finset.Icc 1 (2 * M + 1), 4 * b (k - 1) * β ^ k := by
      refine Finset.sum_nbij' (· + 1) (· - 1)
        (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun _ _ ↦ by omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
        (fun k _ ↦ by simp only [Nat.add_sub_cancel, pow_succ]; ring)
    have hsplit1 : ∑ k ∈ Finset.range (2 * M + 1), b k * β ^ k =
        b 0 * β ^ 0 + (∑ k ∈ Finset.Icc 1 M, b k * β ^ k) +
        (∑ k ∈ Finset.Icc (M + 1) (2 * M), b k * β ^ k) := by
      rw [show 2 * M + 1 = (M + 1) + M by omega, Finset.sum_range_add]
      have h1 : ∑ k ∈ Finset.range (M + 1), b k * β ^ k =
          b 0 * β ^ 0 + ∑ k ∈ Finset.Icc 1 M, b k * β ^ k := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        refine Finset.sum_nbij' (· + 1) (· - 1)
          (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun _ _ ↦ by omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
          (fun _ _ ↦ rfl)
      have h2 : ∑ x ∈ Finset.range M, b (M + 1 + x) * β ^ (M + 1 + x) =
          ∑ k ∈ Finset.Icc (M + 1) (2 * M), b k * β ^ k := by
        refine Finset.sum_nbij' (fun x ↦ M + 1 + x) (fun k ↦ k - (M + 1))
          (fun x hx ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun _ _ ↦ by omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
          (fun _ _ ↦ rfl)
      rw [h1, h2]
    have hsplit2 : ∑ k ∈ Finset.Icc 1 (2 * M + 1), 4 * b (k - 1) * β ^ k =
        (∑ k ∈ Finset.Icc 1 M, 4 * b (k - 1) * β ^ k) +
        (∑ k ∈ Finset.Icc (M + 1) (2 * M), 4 * b (k - 1) * β ^ k) +
        4 * b (2 * M) * β ^ (2 * M + 1) := by
      have htop : Finset.Icc 1 (2 * M + 1) =
          insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [htop, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show 2 * M + 1 - 1 = 2 * M by omega, add_comm]
      congr 1
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) = Finset.Icc 1 (2 * M) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]
    have hcancel : ∑ k ∈ Finset.Icc 1 M, b k * β ^ k =
        ∑ k ∈ Finset.Icc 1 M, 4 * b (k - 1) * β ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [hb_eq k hk.2, hb_eq (k - 1) (by omega)]
      have : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk.1, pow_succ']
      rw [this]
    have hb0 : b 0 * β ^ 0 = 1 := by rw [hb_eq 0 (Nat.zero_le M)]; simp
    have hsub_eq : (∑ k ∈ Finset.Icc (M + 1) (2 * M), b k * β ^ k) -
        (∑ k ∈ Finset.Icc (M + 1) (2 * M), 4 * b (k - 1) * β ^ k) =
        ∑ k ∈ Finset.Icc (M + 1) (2 * M), (b k - 4 * b (k - 1)) * β ^ k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hshift, hsplit1, hsplit2, hb0, hcancel]
    linarith
  rw [hmul_sub]
  have hterm_le : ∀ k ∈ Finset.Icc (M + 1) (2 * M),
      |(b k - 4 * b (k - 1)) * β ^ k| ≤ (4 * β) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 k), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hβ0 k)
    have h1 := hb_nn k
    have h2 := hb_le k
    have h3 := hb_nn (k - 1)
    have h4 : 4 * b (k - 1) ≤ (4 : ℝ) ^ k := by
      have hpow : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      rw [hpow]
      linarith [hb_le (k - 1)]
    rw [abs_le]
    constructor <;> linarith
  have hlast_le : |4 * b (2 * M) * β ^ (2 * M + 1)| ≤ (4 * β) ^ (2 * M + 1) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hb_nn _)) (pow_nonneg hβ0 _)),
      mul_pow]
    have h1 := hb_le (2 * M)
    have hnn : 0 ≤ β ^ (2 * M + 1) := pow_nonneg hβ0 _
    have hpow : (4 : ℝ) ^ (2 * M + 1) = 4 * (4 : ℝ) ^ (2 * M) := by rw [pow_succ']
    nlinarith only [h1, hnn, hpow]
  have htri : |(∑ k ∈ Finset.Icc (M + 1) (2 * M), (b k - 4 * b (k - 1)) * β ^ k) -
      4 * b (2 * M) * β ^ (2 * M + 1)| ≤
      (∑ k ∈ Finset.Icc (M + 1) (2 * M), (4 * β) ^ k) + (4 * β) ^ (2 * M + 1) := by
    calc |(∑ k ∈ Finset.Icc (M + 1) (2 * M), (b k - 4 * b (k - 1)) * β ^ k) -
          4 * b (2 * M) * β ^ (2 * M + 1)|
        ≤ |∑ k ∈ Finset.Icc (M + 1) (2 * M), (b k - 4 * b (k - 1)) * β ^ k| +
          |4 * b (2 * M) * β ^ (2 * M + 1)| := abs_sub _ _
      _ ≤ (∑ k ∈ Finset.Icc (M + 1) (2 * M), |(b k - 4 * b (k - 1)) * β ^ k|) +
          (4 * β) ^ (2 * M + 1) := add_le_add (Finset.abs_sum_le_sum_abs _ _) hlast_le
      _ ≤ (∑ k ∈ Finset.Icc (M + 1) (2 * M), (4 * β) ^ k) + (4 * β) ^ (2 * M + 1) :=
          add_le_add (Finset.sum_le_sum hterm_le) le_rfl
  have hgeom_sum : (∑ k ∈ Finset.Icc (M + 1) (2 * M), (4 * β) ^ k) + (4 * β) ^ (2 * M + 1) ≤
      2 * (4 * β) ^ (M + 1) := by
    have hcomb : (∑ k ∈ Finset.Icc (M + 1) (2 * M), (4 * β) ^ k) + (4 * β) ^ (2 * M + 1) =
        (4 * β) ^ (M + 1) * ∑ j ∈ Finset.range (M + 1), (4 * β) ^ j := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · refine (Finset.sum_nbij' (fun j ↦ M + 1 + j) (fun k ↦ k - (M + 1))
          (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun _ _ ↦ by omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
          (fun j _ ↦ by rw [← pow_add])).symm
      · rw [← pow_add]; congr 1; omega
    rw [hcomb]
    have hle2 : ∑ j ∈ Finset.range (M + 1), (4 * β) ^ j ≤ 2 := by
      have hhalf : 4 * β ≤ 1 / 2 := by linarith
      calc ∑ j ∈ Finset.range (M + 1), (4 * β) ^ j
          ≤ ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by linarith) hhalf j
        _ = ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) (M + 1)
        _ ≤ 2 := by
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
            have hdiv : ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by ring
            linarith only [hnn, hdiv]
    have hnn : 0 ≤ (4 * β) ^ (M + 1) := pow_nonneg (by linarith) _
    nlinarith
  exact le_trans htri hgeom_sum

private lemma abs_lt_of_sq_lt_sq' {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : |a| < b := by
  by_contra hle
  push Not at hle
  nlinarith only [sq_abs a, h, hle, hb]

/-- **Residual bound and uniqueness for `targetS`**:
When `4 ≤ N` and `1024 * 4 ^ (N + 2) ≤ A` (with `x := Pell.xn hA (N + 1)`):
1. `targetS hA N` is strictly positive and satisfies
   `16 * (residualS A (x ^ 2) (targetS hA N)) ^ 2 < (4 * A * (targetS hA N) ^ 3) ^ 2`;
2. Conversely, any nonzero integer `S` satisfying
   `(residualS A (x ^ 2) S) ^ 2 < (4 * A * S ^ 3) ^ 2` must satisfy `|S| = (targetS hA N : ℤ)`. -/
theorem targetS_residual_spec {A N : ℕ} (hA : 1 < A) (hN : 4 ≤ N)
    (hA_big : 1024 * 4 ^ (N + 2) ≤ A) :
    let x : ℤ := (Pell.xn hA (N + 1) : ℤ)
    let S₀ : ℤ := (targetS hA N : ℤ)
    0 < S₀ ∧
    16 * (residualS (A : ℤ) (x ^ 2) S₀) ^ 2 < (4 * (A : ℤ) * S₀ ^ 3) ^ 2 ∧
    ∀ S : ℤ, S ≠ 0 → (residualS (A : ℤ) (x ^ 2) S) ^ 2 < (4 * (A : ℤ) * S ^ 3) ^ 2 →
      |S| = S₀ := by
  intro x S₀
  set M : ℕ := N + 2
  set α : ℝ := (A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 1)
  set β : ℝ := (A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 1)
  set P_M : ℝ := ∑ n ∈ Finset.range (M + 1), (Nat.centralBinom n : ℝ) * β ^ n
  have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  have h4M_ge : (4096 : ℝ) ≤ (4 : ℝ) ^ M := by
    have : (4 : ℝ) ^ 6 ≤ (4 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  obtain ⟨hA_ge, hsq, hrt_nn, hrt_gt, hrt_lt, hα_gt, hα_pos, hprod, hβ_pos, hβ_le⟩ :=
    pellRoot_bounds hA_big
  have hβ_small : β ≤ 1 / 4000 := by
    have : 1 / (1024 * (4 : ℝ) ^ M) ≤ 1 / 4000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hβ8 : 8 * β ≤ 1 := by linarith
  have h1m4β : 99 / 100 ≤ 1 - 4 * β := by linarith
  have h1m4β_le : 1 - 4 * β ≤ 1 := by linarith
  have h4Ax : 4 * (A : ℝ) * (x : ℝ) = α ^ M + α ^ N + (β ^ M + β ^ N) := by
    have hrec : (Pell.xn hA M : ℝ) + (Pell.xn hA N : ℝ) =
        2 * (A : ℝ) * (Pell.xn hA (N + 1) : ℝ) := by
      exact_mod_cast Pell.xn_succ_succ (a1 := hA) N
    have hM := two_mul_xn_eq_binet hA M
    have hN' := two_mul_xn_eq_binet hA N
    have hx_eq : (x : ℝ) = (Pell.xn hA (N + 1) : ℝ) := by simp [x]
    rw [hx_eq]; linarith
  have happrox := pellGenTarget_sub_approx hA Nat.centralBinom Nat.centralBinom_le_four_pow hA_big
  have hS0_r : (S₀ : ℝ) = (pellGenTarget hA Nat.centralBinom N : ℝ) := by simp [S₀, targetS]
  set S_ap : ℝ := (α ^ M + α ^ N) * P_M
  have hPM_ge1 : 1 ≤ P_M := by
    have h0 : (Nat.centralBinom 0 : ℝ) * β ^ 0 ≤ P_M :=
      Finset.single_le_sum (f := fun n ↦ (Nat.centralBinom n : ℝ) * β ^ n)
        (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hβ_pos) _))
        (Finset.mem_range.mpr (Nat.succ_pos M))
    simpa using h0
  have hPM_le2 : P_M ≤ 2 := by
    calc P_M ≤ ∑ n ∈ Finset.range (M + 1), (4 * β) ^ n := Finset.sum_le_sum fun n _ ↦ by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.centralBinom_le_four_pow n)
            (pow_nonneg (le_of_lt hβ_pos) n)
      _ ≤ ∑ n ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) (M + 1)
      _ ≤ 2 := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
          have hdiv : ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by ring
          linarith only [hnn, hdiv]
  have hαM_ge : (1000 : ℝ) ≤ α ^ M := by
    have h1 : (1000 : ℝ) ≤ α := by linarith only [hα_gt, hA_ge]
    calc (1000 : ℝ) = 1000 ^ 1 := by norm_num
      _ ≤ α ^ 1 := by linarith only [h1]
      _ ≤ α ^ M := pow_le_pow_right₀ (by linarith only [h1]) (by omega)
  have hαM_pos : 0 < α ^ M := pow_pos hα_pos M
  have hαN_le : α ^ N ≤ α ^ M / 1000 := by
    have h1 : α ^ M = α ^ 2 * α ^ N := by rw [← pow_add]; congr 1; omega
    have h2 : (1000 : ℝ) ≤ α ^ 2 := by nlinarith only [hα_gt, hA_ge]
    have h3 : 0 < α ^ N := pow_pos hα_pos N
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [h1, h2, h3]
  have hS0_ge : α ^ M ≤ (S₀ : ℝ) + 1 := by
    rw [hS0_r]
    have h1 : α ^ M ≤ S_ap := by
      have : 0 < α ^ N := pow_pos hα_pos N
      nlinarith only [hPM_ge1, hαM_pos, this]
    have h2 := (abs_le.mp happrox).1
    linarith only [h1, h2]
  have hS0_pos_r : (100 : ℝ) < (S₀ : ℝ) := by linarith only [hαM_ge, hS0_ge]
  have hS0_pos : 0 < S₀ := by exact_mod_cast (show (0 : ℝ) < (S₀ : ℝ) by linarith only [hS0_pos_r])
  have hS_ap_le : S_ap ≤ 3 * α ^ M := by
    have h1 : 0 < α ^ M + α ^ N := by positivity
    nlinarith only [hPM_le2, hαN_le, h1, hαM_pos]
  have hS0_le : (S₀ : ℝ) ≤ 3 * α ^ M := by
    rw [hS0_r]
    have h1 : S_ap ≤ 2 * (α ^ M + α ^ N) := by
      have : 0 < α ^ M + α ^ N := by positivity
      nlinarith only [hPM_le2, this]
    have h2 := (abs_le.mp happrox).2
    linarith only [h1, h2, hαN_le, hαM_ge]
  -- Core bound: |(1 - 4 * β) * S₀ ^ 2 - (4 * A * x) ^ 2| ≤ (1 / 20) * S₀
  have hcore_S0 : |(1 - 4 * β) * (S₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2| ≤
      (1 / 20 : ℝ) * (S₀ : ℝ) := by
    have hS_ap_nn : 0 ≤ S_ap := mul_nonneg (by positivity) (by linarith only [hPM_ge1])
    have hS0_add_nn : 0 ≤ (S₀ : ℝ) + S_ap := by linarith only [hS0_pos_r, hS_ap_nn]
    have hterm1 : |(1 - 4 * β) * ((S₀ : ℝ) ^ 2 - S_ap ^ 2)| ≤ (6 / 256 : ℝ) * α ^ M := by
      rw [abs_mul, abs_of_nonneg (by linarith only [h1m4β]), sq_sub_sq, abs_mul,
        abs_of_nonneg hS0_add_nn]
      have hdiff_le : |(S₀ : ℝ) - S_ap| ≤ 1 / 256 := by rw [hS0_r]; exact happrox
      have hsum_le : (S₀ : ℝ) + S_ap ≤ 6 * α ^ M := by linarith only [hS0_le, hS_ap_le]
      have h1 : |(S₀ : ℝ) - S_ap| * ((S₀ : ℝ) + S_ap) ≤ (1 / 256 : ℝ) * (6 * α ^ M) :=
        mul_le_mul hdiff_le hsum_le hS0_add_nn (by norm_num)
      have hnn : 0 ≤ |(S₀ : ℝ) - S_ap| * ((S₀ : ℝ) + S_ap) :=
        mul_nonneg (abs_nonneg _) hS0_add_nn
      nlinarith only [h1, hnn, h1m4β_le]
    have hterm2 : |(1 - 4 * β) * S_ap ^ 2 - (α ^ M + α ^ N) ^ 2| ≤ (1 / 64 : ℝ) * α ^ M := by
      have hpoly := one_sub_four_mul_sq_centralBinom_poly M (le_of_lt hβ_pos) hβ8
      have heq : (1 - 4 * β) * S_ap ^ 2 - (α ^ M + α ^ N) ^ 2 =
          (α ^ M + α ^ N) ^ 2 * ((1 - 4 * β) * P_M ^ 2 - 1) := by ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hpow_red : α ^ (2 * M) * β ^ (M + 1) = α ^ M * β := by
        calc α ^ (2 * M) * β ^ (M + 1)
            = α ^ M * (α ^ M * β ^ M) * β := by
                rw [show 2 * M = M + M by ring, pow_add, pow_succ]; ring
          _ = α ^ M * (α * β) ^ M * β := by rw [mul_pow]
          _ = α ^ M * β := by rw [hprod, one_pow, mul_one]
      have hsq_le : (α ^ M + α ^ N) ^ 2 ≤ 2 * α ^ (2 * M) := by
        have h2M : α ^ (2 * M) = (α ^ M) ^ 2 := by rw [← pow_mul]; congr 1; ring
        have hαN_nn : 0 ≤ α ^ N := pow_nonneg (le_of_lt hα_pos) N
        nlinarith only [h2M, hαN_nn, hαN_le, hαM_pos]
      have h4β_bound : (2 * α ^ (2 * M)) * (2 * (4 * β) ^ (M + 1)) =
          16 * (4 : ℝ) ^ M * β * α ^ M := by
        rw [mul_pow, pow_succ (4 : ℝ) M]
        calc (2 * α ^ (2 * M)) * (2 * ((4 : ℝ) ^ M * 4 * β ^ (M + 1)))
            = 16 * (4 : ℝ) ^ M * (α ^ (2 * M) * β ^ (M + 1)) := by ring
          _ = 16 * (4 : ℝ) ^ M * (α ^ M * β) := by rw [hpow_red]
          _ = 16 * (4 : ℝ) ^ M * β * α ^ M := by ring
      have h16_le : 16 * (4 : ℝ) ^ M * β ≤ 1 / 64 := by
        calc 16 * (4 : ℝ) ^ M * β ≤ 16 * (4 : ℝ) ^ M * (1 / (1024 * (4 : ℝ) ^ M)) := by
              nlinarith only [hβ_le, h4M_pos]
          _ = 1 / 64 := by field_simp; ring
      have hle_prod := mul_le_mul hsq_le hpoly (abs_nonneg _) (by positivity)
      rw [h4β_bound] at hle_prod
      nlinarith only [hle_prod, h16_le, hαM_pos]
    have hterm3 : |(α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2| ≤
        (3 / 2000 : ℝ) * α ^ M := by
      have hβM : β ^ M ≤ β := by
        calc β ^ M ≤ β ^ 1 :=
              pow_le_pow_of_le_one (le_of_lt hβ_pos) (by linarith only [hβ_small]) (by omega)
          _ = β := pow_one β
      have hβN : β ^ N ≤ β := by
        calc β ^ N ≤ β ^ 1 :=
              pow_le_pow_of_le_one (le_of_lt hβ_pos) (by linarith only [hβ_small]) (by omega)
          _ = β := pow_one β
      have hδ_pos : 0 ≤ β ^ M + β ^ N := by positivity
      have hδ_le : β ^ M + β ^ N ≤ 1 / 2000 := by linarith only [hβM, hβN, hβ_small]
      have heq : (α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2 =
          -((β ^ M + β ^ N) * (2 * (α ^ M + α ^ N) + (β ^ M + β ^ N))) := by
        rw [h4Ax]; ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hδ_pos (by positivity))]
      have hsum_le : 2 * (α ^ M + α ^ N) + (β ^ M + β ^ N) ≤ 3 * α ^ M := by
        linarith only [hαN_le, hδ_le, hαM_ge]
      nlinarith only [hδ_pos, hδ_le, hsum_le, hαM_pos]
    have hsplit : (1 - 4 * β) * (S₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2 =
        (1 - 4 * β) * ((S₀ : ℝ) ^ 2 - S_ap ^ 2) +
        ((1 - 4 * β) * S_ap ^ 2 - (α ^ M + α ^ N) ^ 2) +
        ((α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2) := by ring
    have htri1 := abs_add_le
      ((1 - 4 * β) * ((S₀ : ℝ) ^ 2 - S_ap ^ 2) + ((1 - 4 * β) * S_ap ^ 2 - (α ^ M + α ^ N) ^ 2))
      ((α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2)
    have htri2 := abs_add_le
      ((1 - 4 * β) * ((S₀ : ℝ) ^ 2 - S_ap ^ 2))
      ((1 - 4 * β) * S_ap ^ 2 - (α ^ M + α ^ N) ^ 2)
    rw [hsplit]
    linarith only [htri1, htri2, hterm1, hterm2, hterm3, hS0_ge, hS0_pos_r]
  have hres_fac : ∀ S : ℤ,
      (residualS (A : ℤ) (x ^ 2) S : ℝ) =
        ((4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * (S : ℝ) ^ 2) *
        (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S : ℝ) ^ 2 +
          4 * (S : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)) := by
    intro S
    unfold residualS
    push_cast
    have h1 : (4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * (S : ℝ) ^ 2 =
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S : ℝ) ^ 2 -
          4 * (S : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
      simp only [β]; ring
    rw [h1]
    have hsq2 : (4 * (S : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)) ^ 2 =
        16 * (S : ℝ) ^ 4 * ((A : ℝ) ^ 2 - 1) := by
      rw [mul_pow, mul_pow, hsq]; ring
    nlinarith only [hsq2]
  refine ⟨hS0_pos, ?_, ?_⟩
  · have hsum_le : 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S₀ : ℝ) ^ 2 +
        4 * (S₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) ≤ 9 * (A : ℝ) * (S₀ : ℝ) ^ 2 := by
      have h4Ax_sq : (4 * (A : ℝ) * (x : ℝ)) ^ 2 ≤ (S₀ : ℝ) ^ 2 + (1 / 20 : ℝ) * (S₀ : ℝ) := by
        have h1 := (abs_le.mp hcore_S0).1
        have h2 : (1 - 4 * β) * (S₀ : ℝ) ^ 2 ≤ (S₀ : ℝ) ^ 2 := by
          nlinarith only [h1m4β_le, sq_nonneg (S₀ : ℝ)]
        linarith only [h1, h2]
      have h16_eq : 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 = (4 * (A : ℝ) * (x : ℝ)) ^ 2 := by ring
      rw [h16_eq]
      nlinarith only [h4Ax_sq, hrt_lt, hA_ge, hS0_pos_r, sq_nonneg (S₀ : ℝ)]
    have hsum_nn : 0 ≤ 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S₀ : ℝ) ^ 2 +
        4 * (S₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
      have h1 : 0 ≤ 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 := by positivity
      nlinarith only [h1, hA_ge, hrt_nn, sq_nonneg (S₀ : ℝ)]
    have habs_res : |(residualS (A : ℤ) (x ^ 2) S₀ : ℝ)| < (A : ℝ) * (S₀ : ℝ) ^ 3 := by
      rw [hres_fac S₀, abs_mul, abs_of_nonneg hsum_nn, abs_sub_comm]
      have hprod_le := mul_le_mul hcore_S0 hsum_le hsum_nn (by positivity)
      have h1 : (1 / 20 : ℝ) * (S₀ : ℝ) * (9 * (A : ℝ) * (S₀ : ℝ) ^ 2) <
          (A : ℝ) * (S₀ : ℝ) ^ 3 := by
        have hpos : 0 < (A : ℝ) * (S₀ : ℝ) ^ 3 := by positivity
        linarith only [hpos]
      linarith only [hprod_le, h1]
    have hsq_lt : (residualS (A : ℤ) (x ^ 2) S₀ : ℝ) ^ 2 < ((A : ℝ) * (S₀ : ℝ) ^ 3) ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq'
        (by linarith only [abs_nonneg (residualS (A : ℤ) (x ^ 2) S₀ : ℝ), habs_res]) habs_res
    have h16_lt : 16 * (residualS (A : ℤ) (x ^ 2) S₀ : ℝ) ^ 2 <
        (4 * (A : ℝ) * (S₀ : ℝ) ^ 3) ^ 2 := by
      have h1 : (4 * (A : ℝ) * (S₀ : ℝ) ^ 3) ^ 2 = 16 * ((A : ℝ) * (S₀ : ℝ) ^ 3) ^ 2 := by ring
      linarith only [hsq_lt, h1]
    exact_mod_cast h16_lt
  · intro S hS_ne hlt_z
    have hlt_r : (residualS (A : ℤ) (x ^ 2) S : ℝ) ^ 2 < (4 * (A : ℝ) * (S : ℝ) ^ 3) ^ 2 := by
      exact_mod_cast hlt_z
    have hS_abs_pos : (0 : ℝ) < |(S : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hS_ne)
    have hsum_ge : 7 * (A : ℝ) * (S : ℝ) ^ 2 ≤
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S : ℝ) ^ 2 +
          4 * (S : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
      have h1 : 0 ≤ 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 := by positivity
      have h2 : 0 ≤ (S : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, hrt_gt, hA_ge]
    have habs_res : |(residualS (A : ℤ) (x ^ 2) S : ℝ)| < 4 * (A : ℝ) * |(S : ℝ)| ^ 3 := by
      have h1 : (4 * (A : ℝ) * (S : ℝ) ^ 3) ^ 2 = (4 * (A : ℝ) * |(S : ℝ)| ^ 3) ^ 2 := by
        have hS2 : (S : ℝ) ^ 2 = |(S : ℝ)| ^ 2 := (sq_abs _).symm
        calc (4 * (A : ℝ) * (S : ℝ) ^ 3) ^ 2
            = 16 * (A : ℝ) ^ 2 * ((S : ℝ) ^ 2) ^ 3 := by ring
          _ = 16 * (A : ℝ) ^ 2 * (|(S : ℝ)| ^ 2) ^ 3 := by rw [hS2]
          _ = (4 * (A : ℝ) * |(S : ℝ)| ^ 3) ^ 2 := by ring
      rw [h1] at hlt_r
      exact abs_lt_of_sq_lt_sq' hlt_r (by positivity)
    have hpos_fac : |16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S : ℝ) ^ 2 +
        4 * (S : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)| =
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 + (4 * (A : ℝ) - 1) * (S : ℝ) ^ 2 +
        4 * (S : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) :=
      abs_of_nonneg (by nlinarith only [hsum_ge, sq_nonneg (S : ℝ), hA_ge])
    rw [hres_fac S, abs_mul, hpos_fac] at habs_res
    have hdiff_S : |(4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * (S : ℝ) ^ 2| <
        (4 / 7 : ℝ) * |(S : ℝ)| := by
      have hmul_lt : |(4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * (S : ℝ) ^ 2| *
          (7 * (A : ℝ) * |(S : ℝ)| ^ 2) < (4 / 7 : ℝ) * |(S : ℝ)| *
          (7 * (A : ℝ) * |(S : ℝ)| ^ 2) := by
        have hsq_eq : (S : ℝ) ^ 2 = |(S : ℝ)| ^ 2 := (sq_abs _).symm
        rw [hsq_eq] at hsum_ge habs_res ⊢
        have hle := mul_le_mul_of_nonneg_left hsum_ge
          (abs_nonneg ((4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * |(S : ℝ)| ^ 2))
        have hrhs : (4 / 7 : ℝ) * |(S : ℝ)| * (7 * (A : ℝ) * |(S : ℝ)| ^ 2) =
            4 * (A : ℝ) * |(S : ℝ)| ^ 3 := by ring
        linarith only [hle, habs_res, hrhs]
      exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
    have htri : (1 - 4 * β) * |(S₀ : ℝ) ^ 2 - (S : ℝ) ^ 2| <
        (1 / 20 : ℝ) * (S₀ : ℝ) + (4 / 7 : ℝ) * |(S : ℝ)| := by
      have heq : (1 - 4 * β) * ((S₀ : ℝ) ^ 2 - (S : ℝ) ^ 2) =
          ((1 - 4 * β) * (S₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2) +
          ((4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * (S : ℝ) ^ 2) := by ring
      rw [← abs_of_nonneg (by linarith only [h1m4β] : (0 : ℝ) ≤ 1 - 4 * β), ← abs_mul, heq]
      linarith only [hcore_S0, hdiff_S,
        abs_add_le ((1 - 4 * β) * (S₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2)
          ((4 * (A : ℝ) * (x : ℝ)) ^ 2 - (1 - 4 * β) * (S : ℝ) ^ 2)]
    have hfac : |(S₀ : ℝ) ^ 2 - (S : ℝ) ^ 2| =
        ((S₀ : ℝ) + |(S : ℝ)|) * |((S₀ : ℝ) - |(S : ℝ)|)| := by
      rw [← sq_abs (S : ℝ), sq_sub_sq, abs_mul,
        abs_of_nonneg (by linarith only [hS0_pos_r, hS_abs_pos])]
    rw [hfac] at htri
    have hlt1 : |((S₀ : ℝ) - |(S : ℝ)|)| < 1 := by
      by_contra hge1
      push Not at hge1
      have h1 : (S₀ : ℝ) + |(S : ℝ)| ≤
          ((S₀ : ℝ) + |(S : ℝ)|) * |((S₀ : ℝ) - |(S : ℝ)|)| := by
        nlinarith only [hge1, hS0_pos_r, hS_abs_pos]
      nlinarith only [htri, h1, h1m4β, hS0_pos_r, hS_abs_pos]
    have hlt1_z : |(S₀ - |S|)| < 1 := by
      have : ((|(S₀ - |S|)| : ℤ) : ℝ) < 1 := by push_cast; exact hlt1
      exact_mod_cast this
    have h0 : S₀ - |S| = 0 := by rcases abs_lt.mp hlt1_z with ⟨h1, h2⟩; omega
    omega

private lemma targetT_core_bound {A N : ℕ} (hA : 1 < A) (hN : 4 ≤ N)
    (hA_big : 1024 * 4 ^ (N + 2) ≤ A) :
    let x : ℝ := (Pell.xn hA (N + 1) : ℝ)
    let T₀ : ℝ := (targetT hA N : ℝ)
    let β : ℝ := (A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 1)
    (100 : ℝ) < T₀ ∧
    |(1 - 2 * β) ^ 2 * T₀ ^ 2 - (4 * (A : ℝ) * x) ^ 2| ≤ (1 / 20 : ℝ) * T₀ := by
  intro x T₀ β
  set M : ℕ := N + 2
  set α : ℝ := (A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 1)
  set Q_M : ℝ := ∑ n ∈ Finset.range (M + 1), ((2 ^ n : ℕ) : ℝ) * β ^ n
  have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  have h4M_ge : (4096 : ℝ) ≤ (4 : ℝ) ^ M := by
    have : (4 : ℝ) ^ 6 ≤ (4 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  obtain ⟨hA_ge, _, _, _, _, hα_gt, hα_pos, hprod, hβ_pos, hβ_le⟩ := pellRoot_bounds hA_big
  have hβ_small : β ≤ 1 / 4000 := by
    have : 1 / (1024 * (4 : ℝ) ^ M) ≤ 1 / 4000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1m2β : 99 / 100 ≤ 1 - 2 * β := by linarith
  have h1m2β_sq_le : (1 - 2 * β) ^ 2 ≤ 1 := by nlinarith
  have h4Ax : 4 * (A : ℝ) * x = α ^ M + α ^ N + (β ^ M + β ^ N) := by
    have hrec : (Pell.xn hA M : ℝ) + (Pell.xn hA N : ℝ) =
        2 * (A : ℝ) * (Pell.xn hA (N + 1) : ℝ) := by
      exact_mod_cast Pell.xn_succ_succ (a1 := hA) N
    have hM := two_mul_xn_eq_binet hA M
    have hN' := two_mul_xn_eq_binet hA N
    have hx_eq : x = (Pell.xn hA (N + 1) : ℝ) := rfl
    rw [hx_eq]; linarith
  have ha_le : ∀ n : ℕ, 2 ^ n ≤ 4 ^ n := fun n ↦ Nat.pow_le_pow_left (by omega) n
  have happrox := pellGenTarget_sub_approx hA (fun n ↦ 2 ^ n) ha_le hA_big
  have hT0_r : T₀ = (pellGenTarget hA (fun n ↦ 2 ^ n) N : ℝ) := rfl
  set T_ap : ℝ := (α ^ M + α ^ N) * Q_M
  have hQM_eq : Q_M = ∑ n ∈ Finset.range (M + 1), (2 * β) ^ n := by
    refine Finset.sum_congr rfl fun n _ ↦ by push_cast; rw [mul_pow]
  have hQM_geom : (1 - 2 * β) * Q_M = 1 - (2 * β) ^ (M + 1) := by
    rw [hQM_eq, geom_sum_eq (by linarith : 2 * β ≠ 1)]
    have hne : (2 * β - 1 : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hQM_ge1 : 1 ≤ Q_M := by
    have h0 : ((2 ^ 0 : ℕ) : ℝ) * β ^ 0 ≤ Q_M :=
      Finset.single_le_sum (f := fun n ↦ ((2 ^ n : ℕ) : ℝ) * β ^ n)
        (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hβ_pos) _))
        (Finset.mem_range.mpr (Nat.succ_pos M))
    simpa using h0
  have hQM_le2 : Q_M ≤ 2 := by
    have hnn : 0 ≤ (2 * β) ^ (M + 1) := by positivity
    nlinarith only [hQM_geom, h1m2β, hnn]
  have hαM_ge : (1000 : ℝ) ≤ α ^ M := by
    have h1 : (1000 : ℝ) ≤ α := by linarith only [hα_gt, hA_ge]
    calc (1000 : ℝ) = 1000 ^ 1 := by norm_num
      _ ≤ α ^ 1 := by linarith only [h1]
      _ ≤ α ^ M := pow_le_pow_right₀ (by linarith only [h1]) (by omega)
  have hαM_pos : 0 < α ^ M := pow_pos hα_pos M
  have hαN_le : α ^ N ≤ α ^ M / 1000 := by
    have h1 : α ^ M = α ^ 2 * α ^ N := by rw [← pow_add]; congr 1; omega
    have h2 : (1000 : ℝ) ≤ α ^ 2 := by nlinarith only [hα_gt, hA_ge]
    have h3 : 0 < α ^ N := pow_pos hα_pos N
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [h1, h2, h3]
  have hT0_ge : α ^ M ≤ T₀ + 1 := by
    rw [hT0_r]
    have h1 : α ^ M ≤ T_ap := by
      have : 0 < α ^ N := pow_pos hα_pos N
      nlinarith only [hQM_ge1, hαM_pos, this]
    have h2 := (abs_le.mp happrox).1
    linarith only [h1, h2]
  have hT0_pos_r : (100 : ℝ) < T₀ := by linarith only [hαM_ge, hT0_ge]
  have hT_ap_le : T_ap ≤ 3 * α ^ M := by
    have h1 : 0 < α ^ M + α ^ N := by positivity
    nlinarith only [hQM_le2, hαN_le, h1, hαM_pos]
  have hT0_le : T₀ ≤ 3 * α ^ M := by
    rw [hT0_r]
    have h1 : T_ap ≤ 2 * (α ^ M + α ^ N) := by
      have : 0 < α ^ M + α ^ N := by positivity
      nlinarith only [hQM_le2, this]
    have h2 := (abs_le.mp happrox).2
    linarith only [h1, h2, hαN_le, hαM_ge]
  refine ⟨hT0_pos_r, ?_⟩
  have hT_ap_nn : 0 ≤ T_ap := mul_nonneg (by positivity) (by linarith only [hQM_ge1])
  have hT0_add_nn : 0 ≤ T₀ + T_ap := by linarith only [hT0_pos_r, hT_ap_nn]
  have hterm1 : |(1 - 2 * β) ^ 2 * (T₀ ^ 2 - T_ap ^ 2)| ≤ (6 / 256 : ℝ) * α ^ M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), sq_sub_sq, abs_mul, abs_of_nonneg hT0_add_nn]
    have hdiff_le : |T₀ - T_ap| ≤ 1 / 256 := by rw [hT0_r]; exact happrox
    have hsum_le : T₀ + T_ap ≤ 6 * α ^ M := by linarith only [hT0_le, hT_ap_le]
    have h1 : |T₀ - T_ap| * (T₀ + T_ap) ≤ (1 / 256 : ℝ) * (6 * α ^ M) :=
      mul_le_mul hdiff_le hsum_le hT0_add_nn (by norm_num)
    have hnn : 0 ≤ |T₀ - T_ap| * (T₀ + T_ap) := mul_nonneg (abs_nonneg _) hT0_add_nn
    nlinarith only [h1, hnn, h1m2β_sq_le]
  have hterm2 : |(1 - 2 * β) ^ 2 * T_ap ^ 2 - (α ^ M + α ^ N) ^ 2| ≤
      (1 / 64 : ℝ) * α ^ M := by
    have hpoly : |(1 - 2 * β) ^ 2 * Q_M ^ 2 - 1| ≤ 2 * (2 * β) ^ (M + 1) := by
      have heq : (1 - 2 * β) ^ 2 * Q_M ^ 2 - 1 =
          ((1 - 2 * β) * Q_M - 1) * ((1 - 2 * β) * Q_M + 1) := by ring
      rw [heq, hQM_geom]
      have h1 : 1 - (2 * β) ^ (M + 1) - 1 = -(2 * β) ^ (M + 1) := by ring
      rw [h1, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have h2 : |1 - (2 * β) ^ (M + 1) + 1| ≤ 2 := by
        have hpow_le : (2 * β) ^ (M + 1) ≤ 1 :=
          pow_le_one₀ (by positivity) (by linarith only [hβ_small])
        have hpow_nn : 0 ≤ (2 * β) ^ (M + 1) := by positivity
        rw [abs_le]
        constructor <;> linarith only [hpow_le, hpow_nn]
      have hnn : 0 ≤ (2 * β) ^ (M + 1) := by positivity
      nlinarith only [h2, hnn]
    have heq : (1 - 2 * β) ^ 2 * T_ap ^ 2 - (α ^ M + α ^ N) ^ 2 =
        (α ^ M + α ^ N) ^ 2 * ((1 - 2 * β) ^ 2 * Q_M ^ 2 - 1) := by ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hpow_red : α ^ (2 * M) * β ^ (M + 1) = α ^ M * β := by
      calc α ^ (2 * M) * β ^ (M + 1)
          = α ^ M * (α ^ M * β ^ M) * β := by
              rw [show 2 * M = M + M by ring, pow_add, pow_succ]; ring
        _ = α ^ M * (α * β) ^ M * β := by rw [mul_pow]
        _ = α ^ M * β := by rw [hprod, one_pow, mul_one]
    have hsq_le : (α ^ M + α ^ N) ^ 2 ≤ 2 * α ^ (2 * M) := by
      have h2M : α ^ (2 * M) = (α ^ M) ^ 2 := by rw [← pow_mul]; congr 1; ring
      have hαN_nn : 0 ≤ α ^ N := pow_nonneg (le_of_lt hα_pos) N
      nlinarith only [h2M, hαN_nn, hαN_le, hαM_pos]
    have h2M_le : (2 : ℝ) ^ M ≤ (4 : ℝ) ^ M :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) M
    have h2β_bound : (2 * α ^ (2 * M)) * (2 * (2 * β) ^ (M + 1)) =
        8 * (2 : ℝ) ^ M * β * α ^ M := by
      rw [mul_pow, pow_succ (2 : ℝ) M]
      calc (2 * α ^ (2 * M)) * (2 * ((2 : ℝ) ^ M * 2 * β ^ (M + 1)))
          = 8 * (2 : ℝ) ^ M * (α ^ (2 * M) * β ^ (M + 1)) := by ring
        _ = 8 * (2 : ℝ) ^ M * (α ^ M * β) := by rw [hpow_red]
        _ = 8 * (2 : ℝ) ^ M * β * α ^ M := by ring
    have h8_le : 8 * (2 : ℝ) ^ M * β ≤ 1 / 64 := by
      calc 8 * (2 : ℝ) ^ M * β ≤ 8 * (4 : ℝ) ^ M * β := by nlinarith only [h2M_le, hβ_pos]
        _ ≤ 8 * (4 : ℝ) ^ M * (1 / (1024 * (4 : ℝ) ^ M)) := by nlinarith only [hβ_le, h4M_pos]
        _ = 1 / 128 := by field_simp; ring
        _ ≤ 1 / 64 := by norm_num
    have hle_prod := mul_le_mul hsq_le hpoly (abs_nonneg _) (by positivity)
    rw [h2β_bound] at hle_prod
    nlinarith only [hle_prod, h8_le, hαM_pos]
  have hterm3 : |(α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * x) ^ 2| ≤
      (3 / 2000 : ℝ) * α ^ M := by
    have hβM : β ^ M ≤ β := by
      calc β ^ M ≤ β ^ 1 :=
            pow_le_pow_of_le_one (le_of_lt hβ_pos) (by linarith only [hβ_small]) (by omega)
        _ = β := pow_one β
    have hβN : β ^ N ≤ β := by
      calc β ^ N ≤ β ^ 1 :=
            pow_le_pow_of_le_one (le_of_lt hβ_pos) (by linarith only [hβ_small]) (by omega)
        _ = β := pow_one β
    have hδ_pos : 0 ≤ β ^ M + β ^ N := by positivity
    have hδ_le : β ^ M + β ^ N ≤ 1 / 2000 := by linarith only [hβM, hβN, hβ_small]
    have heq : (α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * x) ^ 2 =
        -((β ^ M + β ^ N) * (2 * (α ^ M + α ^ N) + (β ^ M + β ^ N))) := by
      rw [h4Ax]; ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hδ_pos (by positivity))]
    have hsum_le : 2 * (α ^ M + α ^ N) + (β ^ M + β ^ N) ≤ 3 * α ^ M := by
      linarith only [hαN_le, hδ_le, hαM_ge]
    nlinarith only [hδ_pos, hδ_le, hsum_le, hαM_pos]
  have hsplit : (1 - 2 * β) ^ 2 * T₀ ^ 2 - (4 * (A : ℝ) * x) ^ 2 =
      (1 - 2 * β) ^ 2 * (T₀ ^ 2 - T_ap ^ 2) +
      ((1 - 2 * β) ^ 2 * T_ap ^ 2 - (α ^ M + α ^ N) ^ 2) +
      ((α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * x) ^ 2) := by ring
  have htri1 := abs_add_le
    ((1 - 2 * β) ^ 2 * (T₀ ^ 2 - T_ap ^ 2) +
      ((1 - 2 * β) ^ 2 * T_ap ^ 2 - (α ^ M + α ^ N) ^ 2))
    ((α ^ M + α ^ N) ^ 2 - (4 * (A : ℝ) * x) ^ 2)
  have htri2 := abs_add_le
    ((1 - 2 * β) ^ 2 * (T₀ ^ 2 - T_ap ^ 2))
    ((1 - 2 * β) ^ 2 * T_ap ^ 2 - (α ^ M + α ^ N) ^ 2)
  rw [hsplit]
  linarith only [htri1, htri2, hterm1, hterm2, hterm3, hT0_ge, hT0_pos_r]

/-- **Residual bound and uniqueness for `targetT`**:
When `4 ≤ N` and `1024 * 4 ^ (N + 2) ≤ A` (with `x := Pell.xn hA (N + 1)`):
1. `targetT hA N` is strictly positive and satisfies both
   `16 * (residualT A (x ^ 2) (targetT hA N)) ^ 2 < (4 * A ^ 2 * (targetT hA N) ^ 3) ^ 2` and
   `16 * (16 * A ^ 2 * x ^ 2) ^ 2 < ((8 * A ^ 2 - 4 * A - 3) * (targetT hA N) ^ 2) ^ 2`;
2. Conversely, any nonzero integer `T` satisfying
   `(residualT A (x ^ 2) T) ^ 2 < (4 * A ^ 2 * T ^ 3) ^ 2` and
   `(16 * A ^ 2 * x ^ 2) ^ 2 < ((8 * A ^ 2 - 4 * A - 3) * T ^ 2) ^ 2` must satisfy
   `|T| = (targetT hA N : ℤ)`. -/
theorem targetT_residual_spec {A N : ℕ} (hA : 1 < A) (hN : 4 ≤ N)
    (hA_big : 1024 * 4 ^ (N + 2) ≤ A) :
    let x : ℤ := (Pell.xn hA (N + 1) : ℤ)
    let T₀ : ℤ := (targetT hA N : ℤ)
    0 < T₀ ∧
    16 * (residualT (A : ℤ) (x ^ 2) T₀) ^ 2 < (4 * (A : ℤ) ^ 2 * T₀ ^ 3) ^ 2 ∧
    16 * (16 * (A : ℤ) ^ 2 * x ^ 2) ^ 2 < ((8 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 3) * T₀ ^ 2) ^ 2 ∧
    ∀ T : ℤ, T ≠ 0 →
      (residualT (A : ℤ) (x ^ 2) T) ^ 2 < (4 * (A : ℤ) ^ 2 * T ^ 3) ^ 2 →
      (16 * (A : ℤ) ^ 2 * x ^ 2) ^ 2 < ((8 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 3) * T ^ 2) ^ 2 →
      |T| = T₀ := by
  intro x T₀
  set β : ℝ := (A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 1)
  obtain ⟨hA_ge, hsq, hrt_nn, hrt_gt, hrt_lt, _, _, hprod, hβ_pos, _⟩ := pellRoot_bounds hA_big
  have hβ_small : β ≤ 1 / 1000 := by
    nlinarith only [hprod, hrt_gt, hA_ge, hβ_pos]
  have h1m2β_sq : 98 / 100 ≤ (1 - 2 * β) ^ 2 := by nlinarith only [hβ_pos, hβ_small]
  have h1m2β_sq_le : (1 - 2 * β) ^ 2 ≤ 1 := by nlinarith only [hβ_pos, hβ_small]
  obtain ⟨hT0_pos_r, hcore_T0⟩ := targetT_core_bound hA hN hA_big
  have hT0_pos_r' : (100 : ℝ) < (T₀ : ℝ) := by simpa [T₀] using hT0_pos_r
  have hcore_T0' : |(1 - 2 * β) ^ 2 * (T₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2| ≤
      (1 / 20 : ℝ) * (T₀ : ℝ) := by simpa [T₀, x, β] using hcore_T0
  have hT0_pos : 0 < T₀ := by
    exact_mod_cast (show (0 : ℝ) < (T₀ : ℝ) by linarith only [hT0_pos_r'])
  have h1m2β_alg : (1 - 2 * β) ^ 2 =
      (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) -
      4 * (2 * (A : ℝ) - 1) * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
    simp only [β]
    nlinarith only [hsq]
  have hres_fac : ∀ T : ℤ,
      (residualT (A : ℤ) (x ^ 2) T : ℝ) =
        ((1 - 2 * β) ^ 2 * (T : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2) *
        ((8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 - 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
          4 * (2 * (A : ℝ) - 1) * (T : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)) := by
    intro T
    unfold residualT
    push_cast
    have h1 : (1 - 2 * β) ^ 2 * (T : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2 =
        ((8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 - 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2) -
          4 * (2 * (A : ℝ) - 1) * (T : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
      rw [h1m2β_alg]; ring
    rw [h1]
    have hsq2 : (4 * (2 * (A : ℝ) - 1) * (T : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)) ^ 2 =
        (4 * (2 * (A : ℝ) - 1)) ^ 2 * (T : ℝ) ^ 4 * ((A : ℝ) ^ 2 - 1) := by
      rw [mul_pow, mul_pow, mul_pow, hsq]; ring
    nlinarith only [hsq2]
  have h4Ax_sq_T0 : 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 ≤ 2 * (T₀ : ℝ) ^ 2 := by
    have h1 := (abs_le.mp hcore_T0').1
    have h2 : (1 - 2 * β) ^ 2 * (T₀ : ℝ) ^ 2 ≤ (T₀ : ℝ) ^ 2 := by
      nlinarith only [h1m2β_sq_le, sq_nonneg (T₀ : ℝ)]
    have h3 : 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 = (4 * (A : ℝ) * (x : ℝ)) ^ 2 := by ring
    nlinarith only [h1, h2, h3, hT0_pos_r']
  refine ⟨hT0_pos, ?_, ?_, ?_⟩
  · have hsum_nn : 0 ≤ (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2 -
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
        4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
      have hcoeff : 100 ≤ 8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3 := by nlinarith only [hA_ge]
      have hrt_term : 0 ≤ 4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 *
          Real.sqrt ((A : ℝ) ^ 2 - 1) := by
        have h1 : 0 ≤ 4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 := by
          nlinarith only [hA_ge, sq_nonneg (T₀ : ℝ)]
        exact mul_nonneg h1 hrt_nn
      nlinarith only [h4Ax_sq_T0, hcoeff, hrt_term, sq_nonneg (T₀ : ℝ)]
    have hsum_le : (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2 -
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
        4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) ≤
        16 * (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 2 := by
      have h1 : 0 ≤ 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 := by positivity
      have h2 : 4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) ≤
          4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 * (A : ℝ) := by
        have hpos : 0 ≤ 4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 := by
          nlinarith only [hA_ge, sq_nonneg (T₀ : ℝ)]
        nlinarith only [hpos, hrt_lt]
      nlinarith only [h1, h2, hA_ge, sq_nonneg (T₀ : ℝ)]
    have habs_res : |(residualT (A : ℤ) (x ^ 2) T₀ : ℝ)| < (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3 := by
      have hpos_fac : |(8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2 -
          16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
          4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)| =
          (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2 -
          16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
          4 * (2 * (A : ℝ) - 1) * (T₀ : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) :=
        abs_of_nonneg hsum_nn
      rw [hres_fac T₀, abs_mul, hpos_fac]
      have hprod_le := mul_le_mul hcore_T0' hsum_le hsum_nn (by positivity)
      have h1 : (1 / 20 : ℝ) * (T₀ : ℝ) * (16 * (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 2) <
          (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3 := by
        have hpos : 0 < (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3 := by positivity
        linarith only [hpos]
      linarith only [hprod_le, h1]
    have hsq_lt : (residualT (A : ℤ) (x ^ 2) T₀ : ℝ) ^ 2 < ((A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3) ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq'
        (by linarith only [abs_nonneg (residualT (A : ℤ) (x ^ 2) T₀ : ℝ), habs_res]) habs_res
    have h16_lt : 16 * (residualT (A : ℤ) (x ^ 2) T₀ : ℝ) ^ 2 <
        (4 * (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3) ^ 2 := by
      have h1 : (4 * (A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3) ^ 2 = 16 * ((A : ℝ) ^ 2 * (T₀ : ℝ) ^ 3) ^ 2 := by
        ring
      linarith only [hsq_lt, h1]
    exact_mod_cast h16_lt
  · have hlin : 4 * (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2) <
        (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2 := by
      have hcoeff : 100 ≤ 8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3 := by nlinarith only [hA_ge]
      have hT0_sq : 0 < (T₀ : ℝ) ^ 2 := by positivity
      nlinarith only [h4Ax_sq_T0, hcoeff, hT0_sq]
    have hsq_lt : (4 * (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2)) ^ 2 <
        ((8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2) ^ 2 := by
      have hnn : 0 ≤ 4 * (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2) := by positivity
      nlinarith only [hlin, hnn]
    have h16_lt : 16 * (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2) ^ 2 <
        ((8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T₀ : ℝ) ^ 2) ^ 2 := by
      have h1 : (4 * (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2)) ^ 2 =
          16 * (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2) ^ 2 := by ring
      linarith only [hsq_lt, h1]
    exact_mod_cast h16_lt
  · intro T hT_ne hlt_res_z hlt_pos_z
    have hlt_res_r : (residualT (A : ℤ) (x ^ 2) T : ℝ) ^ 2 <
        (4 * (A : ℝ) ^ 2 * (T : ℝ) ^ 3) ^ 2 := by exact_mod_cast hlt_res_z
    have hlt_pos_r : (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2) ^ 2 <
        ((8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2) ^ 2 := by exact_mod_cast hlt_pos_z
    have hT_abs_pos : (0 : ℝ) < |(T : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hT_ne)
    have hpos_part : 0 < (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 -
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 := by
      have hcoeff : 0 < 8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3 := by nlinarith only [hA_ge]
      have hT2_pos : 0 < (T : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hT_ne)
      have hlt' : 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 <
          (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 := by
        have h1 := abs_lt_of_sq_lt_sq' hlt_pos_r (by nlinarith only [hcoeff, hT2_pos])
        have h2 : 0 ≤ 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 := by positivity
        linarith only [h1, h2, le_abs_self (16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2)]
      linarith only [hlt']
    have hsum_ge : 7 * (A : ℝ) ^ 2 * (T : ℝ) ^ 2 ≤
        (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 - 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
          4 * (2 * (A : ℝ) - 1) * (T : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) := by
      have hT2 : 0 ≤ (T : ℝ) ^ 2 := sq_nonneg _
      have h1 : 4 * (2 * (A : ℝ) - 1) * ((A : ℝ) - 1) ≤
          4 * (2 * (A : ℝ) - 1) * Real.sqrt ((A : ℝ) ^ 2 - 1) := by nlinarith only [hrt_gt, hA_ge]
      have h2 : 7 * (A : ℝ) ^ 2 ≤ 4 * (2 * (A : ℝ) - 1) * ((A : ℝ) - 1) := by nlinarith only [hA_ge]
      nlinarith only [hpos_part, hT2, h1, h2]
    have habs_res : |(residualT (A : ℤ) (x ^ 2) T : ℝ)| < 4 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 3 := by
      have h1 : (4 * (A : ℝ) ^ 2 * (T : ℝ) ^ 3) ^ 2 = (4 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 3) ^ 2 := by
        have hT2 : (T : ℝ) ^ 2 = |(T : ℝ)| ^ 2 := (sq_abs _).symm
        calc (4 * (A : ℝ) ^ 2 * (T : ℝ) ^ 3) ^ 2
            = 16 * (A : ℝ) ^ 4 * ((T : ℝ) ^ 2) ^ 3 := by ring
          _ = 16 * (A : ℝ) ^ 4 * (|(T : ℝ)| ^ 2) ^ 3 := by rw [hT2]
          _ = (4 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 3) ^ 2 := by ring
      rw [h1] at hlt_res_r
      exact abs_lt_of_sq_lt_sq' hlt_res_r (by positivity)
    have hpos_fac : |(8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 -
        16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
        4 * (2 * (A : ℝ) - 1) * (T : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1)| =
        (8 * (A : ℝ) ^ 2 - 4 * (A : ℝ) - 3) * (T : ℝ) ^ 2 - 16 * (A : ℝ) ^ 2 * (x : ℝ) ^ 2 +
        4 * (2 * (A : ℝ) - 1) * (T : ℝ) ^ 2 * Real.sqrt ((A : ℝ) ^ 2 - 1) :=
      abs_of_nonneg (by nlinarith only [hsum_ge, sq_nonneg (T : ℝ), hA_ge])
    rw [hres_fac T, abs_mul, hpos_fac] at habs_res
    have hdiff_T : |(1 - 2 * β) ^ 2 * (T : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2| <
        (4 / 7 : ℝ) * |(T : ℝ)| := by
      have hmul_lt : |(1 - 2 * β) ^ 2 * (T : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2| *
          (7 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 2) < (4 / 7 : ℝ) * |(T : ℝ)| *
          (7 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 2) := by
        have hsq_eq : (T : ℝ) ^ 2 = |(T : ℝ)| ^ 2 := (sq_abs _).symm
        rw [hsq_eq] at hsum_ge habs_res ⊢
        have hle := mul_le_mul_of_nonneg_left hsum_ge
          (abs_nonneg ((1 - 2 * β) ^ 2 * |(T : ℝ)| ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2))
        have hrhs : (4 / 7 : ℝ) * |(T : ℝ)| * (7 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 2) =
            4 * (A : ℝ) ^ 2 * |(T : ℝ)| ^ 3 := by ring
        linarith only [hle, habs_res, hrhs]
      exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
    have htri : (1 - 2 * β) ^ 2 * |(T₀ : ℝ) ^ 2 - (T : ℝ) ^ 2| <
        (1 / 20 : ℝ) * (T₀ : ℝ) + (4 / 7 : ℝ) * |(T : ℝ)| := by
      have heq : (1 - 2 * β) ^ 2 * ((T₀ : ℝ) ^ 2 - (T : ℝ) ^ 2) =
          ((1 - 2 * β) ^ 2 * (T₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2) -
          ((1 - 2 * β) ^ 2 * (T : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2) := by ring
      rw [← abs_of_nonneg (sq_nonneg (1 - 2 * β)), ← abs_mul, heq]
      linarith only [hcore_T0', hdiff_T,
        abs_sub ((1 - 2 * β) ^ 2 * (T₀ : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2)
          ((1 - 2 * β) ^ 2 * (T : ℝ) ^ 2 - (4 * (A : ℝ) * (x : ℝ)) ^ 2)]
    have hfac : |(T₀ : ℝ) ^ 2 - (T : ℝ) ^ 2| =
        ((T₀ : ℝ) + |(T : ℝ)|) * |((T₀ : ℝ) - |(T : ℝ)|)| := by
      rw [← sq_abs (T : ℝ), sq_sub_sq, abs_mul,
        abs_of_nonneg (by linarith only [hT0_pos_r', hT_abs_pos])]
    rw [hfac] at htri
    have hlt1 : |((T₀ : ℝ) - |(T : ℝ)|)| < 1 := by
      by_contra hge1
      push Not at hge1
      have h1 : (T₀ : ℝ) + |(T : ℝ)| ≤
          ((T₀ : ℝ) + |(T : ℝ)|) * |((T₀ : ℝ) - |(T : ℝ)|)| := by
        nlinarith only [hge1, hT0_pos_r', hT_abs_pos]
      nlinarith only [htri, h1, h1m2β_sq, hT0_pos_r', hT_abs_pos]
    have hlt1_z : |(T₀ - |T|)| < 1 := by
      have : ((|(T₀ - |T|)| : ℤ) : ℝ) < 1 := by push_cast; exact hlt1
      exact_mod_cast this
    have h0 : T₀ - |T| = 0 := by rcases abs_lt.mp hlt1_z with ⟨h1, h2⟩; omega
    omega

end PaperLib.SunGenFun
