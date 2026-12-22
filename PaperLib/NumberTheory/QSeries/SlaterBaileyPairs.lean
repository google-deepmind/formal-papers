module

public import PaperLib.Analysis.QCalculus.BaileyChain
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Int.Interval

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Slater's Finite $q$-Binomial Expansions and Modulo-16 Bailey Pairs

Algebraic formalization of L. J. Slater's even- and odd-length finite $q$-binomial expansions of
$(-q; q)_m$ (Proc. London Math. Soc. (2) 54 (1952), 147--167) over arbitrary commutative rings and
the resulting modulo-16 Bailey pairs relative to $(1, q^2)$ and $(q^2, q^2)$ over arbitrary fields
under standard Lean axioms:

1. $(-q; q)_{2n} = \sum_{k = -n}^n q^{2k^2 + k} \binom{2n}{n + k}_{q^2}$,
2. $(-q; q)_{2n + 1} = \sum_{k = -n - 1}^n q^{2k^2 + 3k + 1} \binom{2n + 1}{n + 1 + k}_{q^2}$,
3. Even modulo-16 Bailey pair $(\alpha_r, \beta_n)$ relative to $(1, q^2)$ with
   $\beta_n = (q; q)_{2n}^{-1}$, $\alpha_0 = 1$, and
   $\alpha_r = q^{2r^2 - r} + q^{2r^2 + r}$ for $r \ge 1$,
4. Odd modulo-16 Bailey pair $(\alpha_r, \beta_n)$ relative to $(q^2, q^2)$ with
   $\beta_n = (1 - q) / (q; q)_{2n + 1}$ and
   $\alpha_r = q^{2r^2 + r} (1 + q^{2r + 1}) / (1 + q)$.

## Main declarations

* Finite $q$-binomial identities (`namespace QAnalogue`):
  `QAnalogue.qPochhammer_neg_two_mul`, `QAnalogue.qPochhammer_neg_two_mul_add_one`.
* Slater modulo-16 Bailey pairs and rational witnesses (`namespace QCalculus`):
  `QCalculus.slaterModSixteenEvenAlpha`, `QCalculus.slaterModSixteenEvenBeta`,
  `QCalculus.isBaileyPair_slaterModSixteenEven`, `QCalculus.slaterModSixteenOddAlpha`,
  `QCalculus.slaterModSixteenOddBeta`, `QCalculus.isBaileyPair_slaterModSixteenOdd`,
  `QCalculus.isBaileyPair_slaterModSixteen_rat_witness`.

## References

* Darlison Nyirenda, Molatelo Rapudi, *Some consequences of Glaisher's map and a generalization
  of Sylvester's theorem*, arXiv:2209.10274 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Finite $q$-binomial identities for $(-q; q)_m$ -/

namespace QAnalogue

section FiniteQBinomial

private lemma int_two_sq_add_nonneg (k : ℤ) : 0 ≤ 2 * k ^ 2 + k := by
  rcases le_or_gt 0 k with hk | hk <;> nlinarith

private lemma int_two_sq_add_three_add_one_nonneg (k : ℤ) : 0 ≤ 2 * k ^ 2 + 3 * k + 1 := by
  have hfac : 2 * k ^ 2 + 3 * k + 1 = (2 * k + 1) * (k + 1) := by ring
  rcases le_or_gt 0 k with hk | hk
  · nlinarith
  · have h1 : k ≤ -1 := by omega
    nlinarith

private lemma sum_Icc_int_bot {M : Type*} [AddCommMonoid M] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → M) : (∑ k ∈ Finset.Icc a b, f k) = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hab, Finset.sum_insert (by simp)]

private lemma sum_Icc_int_top {M : Type*} [AddCommMonoid M] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → M) : (∑ k ∈ Finset.Icc a b, f k) = (∑ k ∈ Finset.Icc a (b - 1), f k) + f b := by
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc hab, Finset.sum_insert (by simp), add_comm]

private lemma slater_even_sum_step {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (1 + q ^ (2 * n + 1)) *
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n) (n + k).toNat) =
      ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
        q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat := by
  let S1 : R := ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
    q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n) (n + 1 + k).toNat
  let S2 : R := ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    q ^ (2 * k ^ 2 + 3 * k + 1).toNat * ((q ^ 2) ^ (n - k).toNat *
      qBinom (q ^ 2) (2 * n) (n + k).toNat)
  have hrhs :
      (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
        q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat) =
      S1 + S2 := by
    rw [sum_Icc_int_bot (by omega : -(n : ℤ) - 1 ≤ n)]
    have hfirst :
        q ^ (2 * (-(n : ℤ) - 1) ^ 2 + 3 * (-(n : ℤ) - 1) + 1).toNat *
          qBinom (q ^ 2) (2 * n + 1) (n + 1 + (-(n : ℤ) - 1)).toNat =
        q ^ (2 * (-(n : ℤ) - 1) ^ 2 + 3 * (-(n : ℤ) - 1) + 1).toNat *
          qBinom (q ^ 2) (2 * n) (n + 1 + (-(n : ℤ) - 1)).toNat := by
      rw [show (n : ℤ) + 1 + (-(n : ℤ) - 1) = 0 by omega]; simp
    have htail :
        (∑ k ∈ Finset.Icc (-(n : ℤ) - 1 + 1) n,
          q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat) =
        (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n) (n + 1 + k).toNat) + S2 := by
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hsub1 : (n + 1 + k).toNat = (n + k).toNat + 1 := by omega
      have hsub2 : 2 * n - (n + k).toNat = (n - k).toNat := by omega
      rw [hsub1, qBinom_succ_succ', hsub2, ← hsub1, mul_add]
    rw [hfirst, htail, ← add_assoc]
    congr 1
    dsimp only [S1]
    rw [sum_Icc_int_bot (by omega : -(n : ℤ) - 1 ≤ n),
      show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
  have hS1 : S1 = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n) (n + k).toNat := by
    dsimp only [S1]
    rw [sum_Icc_int_top (by omega : -(n : ℤ) - 1 ≤ n)]
    have htop : qBinom (q ^ 2) (2 * n) (n + 1 + (n : ℤ)).toNat = 0 :=
      qBinom_eq_zero_of_lt (q ^ 2) (by omega)
    rw [htop, mul_zero, add_zero]
    refine Finset.sum_nbij (fun k ↦ -k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun a _ b _ h ↦ by dsimp only at h; omega)
      (fun l hl ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hl
        exact ⟨-l - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hexp : (2 * k ^ 2 + 3 * k + 1).toNat = (2 * (-k - 1) ^ 2 + (-k - 1)).toNat := by
      congr 1; ring
    have hidx : (n + (-k - 1)).toNat = 2 * n - (n + 1 + k).toNat := by omega
    have hle : (n + 1 + k).toNat ≤ 2 * n := by omega
    rw [hexp, hidx, qBinom_sub_self (q ^ 2) hle]
  have hS2 : S2 = q ^ (2 * n + 1) *
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n) (n + k).toNat) := by
    dsimp only [S2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hnn1 := int_two_sq_add_nonneg k
    have hnn2 := int_two_sq_add_three_add_one_nonneg k
    have hexp : (2 * k ^ 2 + 3 * k + 1).toNat + 2 * (n - k).toNat =
        (2 * n + 1) + (2 * k ^ 2 + k).toNat := by
      zify
      rw [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hnn1]
      ring
    rw [← pow_mul, ← mul_assoc, ← pow_add, hexp, pow_add]; ring
  rw [hrhs, hS1, hS2]; ring

private lemma slater_odd_sum_step {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (1 + q ^ (2 * n + 2)) *
        (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
          q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat) =
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1),
        q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * (n + 1)) ((n + 1 : ℕ) + k).toNat := by
  let S1 : R := ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1),
    q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat
  let S2 : R := ∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1),
    q ^ (2 * k ^ 2 + k).toNat * ((q ^ 2) ^ (n + 1 - k).toNat *
      qBinom (q ^ 2) (2 * n + 1) (n + k).toNat)
  have hrhs :
      (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1),
        q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * (n + 1)) ((n + 1 : ℕ) + k).toNat) =
      S1 + S2 := by
    rw [show (2 * (n + 1) : ℕ) = 2 * n + 2 by omega,
      show (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 by push_cast; rfl,
      sum_Icc_int_bot (by omega : -((n : ℤ) + 1) ≤ n + 1)]
    have hfirst :
        q ^ (2 * (-((n : ℤ) + 1)) ^ 2 + (-((n : ℤ) + 1))).toNat *
          qBinom (q ^ 2) (2 * n + 2) ((n : ℤ) + 1 + -((n : ℤ) + 1)).toNat =
        q ^ (2 * (-((n : ℤ) + 1)) ^ 2 + (-((n : ℤ) + 1))).toNat *
          qBinom (q ^ 2) (2 * n + 1) ((n : ℤ) + 1 + -((n : ℤ) + 1)).toNat := by
      rw [show (n : ℤ) + 1 + -((n : ℤ) + 1) = 0 by omega]; simp
    have htail :
        (∑ k ∈ Finset.Icc (-((n : ℤ) + 1) + 1) (n + 1),
          q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n + 2) ((n : ℤ) + 1 + k).toNat) =
        (∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1),
          q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat) + S2 := by
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hsub1 : ((n : ℤ) + 1 + k).toNat = (n + k).toNat + 1 := by omega
      have hsub2 : 2 * n + 1 - (n + k).toNat = (n + 1 - k).toNat := by omega
      rw [hsub1, show 2 * n + 2 = (2 * n + 1) + 1 by omega, qBinom_succ_succ', hsub2, ← hsub1,
        mul_add]
    rw [hfirst, htail, ← add_assoc]
    congr 1
    dsimp only [S1]
    rw [sum_Icc_int_bot (by omega : -((n + 1 : ℕ) : ℤ) ≤ n + 1),
      show -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by push_cast; rfl,
      show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega]
  have hS1 : S1 = ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
      q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat := by
    dsimp only [S1]
    rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; omega,
      sum_Icc_int_top (by omega : -(n : ℤ) - 1 ≤ n + 1)]
    have htop : qBinom (q ^ 2) (2 * n + 1) (n + 1 + ((n : ℤ) + 1)).toNat = 0 :=
      qBinom_eq_zero_of_lt (q ^ 2) (by omega)
    rw [show ((n : ℤ) + 1 - 1) = (n : ℤ) by omega, htop, mul_zero, add_zero]
    refine Finset.sum_nbij (fun k ↦ -k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun a _ b _ h ↦ by dsimp only at h; omega)
      (fun l hl ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hl
        exact ⟨-l - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hexp : (2 * k ^ 2 + k).toNat = (2 * (-k - 1) ^ 2 + 3 * (-k - 1) + 1).toNat := by
      congr 1; ring
    have hidx : (n + 1 + (-k - 1)).toNat = (2 * n + 1) - (n + 1 + k).toNat := by omega
    have hle : (n + 1 + k).toNat ≤ 2 * n + 1 := by omega
    rw [hexp, hidx, qBinom_sub_self (q ^ 2) hle]
  have hS2 : S2 = q ^ (2 * n + 2) *
      (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
        q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat) := by
    dsimp only [S2]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun k ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun a _ b _ h ↦ by dsimp only at h; omega)
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hnn1 := int_two_sq_add_nonneg k
    have hnn2 := int_two_sq_add_three_add_one_nonneg (k - 1)
    have hexp : (2 * k ^ 2 + k).toNat + 2 * (n + 1 - k).toNat =
        (2 * n + 2) + (2 * (k - 1) ^ 2 + 3 * (k - 1) + 1).toNat := by
      zify
      rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hnn2]
      ring
    have hidx : (n + k).toNat = (n + 1 + (k - 1)).toNat := by omega
    rw [← pow_mul, ← mul_assoc, ← pow_add, hexp, pow_add, hidx]; ring
  rw [hrhs, hS1, hS2]; ring

/-- Slater's even-length finite $q$-binomial expansion of $(-q; q)_{2n}$ in any commutative ring
`R`:
$(-q; q)_{2n} = \sum_{k = -n}^n q^{2k^2 + k} \binom{2n}{n + k}_{q^2}$. -/
theorem qPochhammer_neg_two_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer (-q) q (2 * n) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        q ^ (2 * k ^ 2 + k).toNat * qBinom (q ^ 2) (2 * n) (n + k).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hodd : qPochhammer (-q) q (2 * n + 1) =
        ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
          q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat := by
      rw [qPochhammer_succ_right, ih, show 1 - (-q) * q ^ (2 * n) = 1 + q ^ (2 * n + 1) by
        rw [pow_succ']; ring, mul_comm, slater_even_sum_step]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_succ_right, hodd,
      show 1 - (-q) * q ^ (2 * n + 1) = 1 + q ^ (2 * n + 2) by rw [pow_succ']; ring, mul_comm]
    exact slater_odd_sum_step q n

/-- Slater's odd-length finite $q$-binomial expansion of $(-q; q)_{2n + 1}$ in any commutative ring
`R`:
$(-q; q)_{2n + 1} = \sum_{k = -n - 1}^n q^{2k^2 + 3k + 1} \binom{2n + 1}{n + 1 + k}_{q^2}$. -/
theorem qPochhammer_neg_two_mul_add_one {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer (-q) q (2 * n + 1) =
      ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
        q ^ (2 * k ^ 2 + 3 * k + 1).toNat * qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat := by
  rw [qPochhammer_succ_right, qPochhammer_neg_two_mul,
    show 1 - (-q) * q ^ (2 * n) = 1 + q ^ (2 * n + 1) by rw [pow_succ']; ring, mul_comm]
  exact slater_even_sum_step q n

end FiniteQBinomial

end QAnalogue

/-! ### Slater modulo-16 Bailey pairs and rational witnesses -/

namespace QCalculus

section BaileyPairs

variable {F : Type*} [Field F]

private lemma tauCeti_qPochhammer_eq {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer a q n = QAnalogue.qPochhammer a q n := by
  rw [TauCeti.qPochhammer_def, QAnalogue.qPochhammer_def]

private lemma sum_Icc_int_bot {M : Type*} [AddCommMonoid M] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → M) : (∑ k ∈ Finset.Icc a b, f k) = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hab, Finset.sum_insert (by simp)]

private lemma sum_Icc_int_top {M : Type*} [AddCommMonoid M] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → M) : (∑ k ∈ Finset.Icc a b, f k) = (∑ k ∈ Finset.Icc a (b - 1), f k) + f b := by
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc hab, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_symm_pair {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k) =
      f 0 + ∑ r ∈ Finset.Icc 1 n, (f r + f (-r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbot : -((n + 1 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
    have htop : -(n : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
    rw [sum_Icc_int_bot hbot, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega,
      sum_Icc_int_top htop, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hneg : -((n + 1 : ℕ) : ℤ) = -((n + 1 : ℤ)) := by push_cast; rfl
    rw [hneg]
    abel

private lemma sum_Icc_neg_sub_one_pair {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n, f k) =
      ∑ r ∈ Finset.range (n + 1), (f r + f (-(r : ℤ) - 1)) := by
  induction n with
  | zero =>
    have hbot : (-(0 : ℕ) : ℤ) - 1 ≤ ((0 : ℕ) : ℤ) := by omega
    rw [sum_Icc_int_bot hbot, show (-(0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) by omega,
      Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_one]
    simp [add_comm]
  | succ n ih =>
    have hbot : -((n + 1 : ℕ) : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ) := by omega
    have htop : -(n : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ) := by omega
    rw [sum_Icc_int_bot hbot, show -((n + 1 : ℕ) : ℤ) - 1 + 1 = -(n : ℤ) - 1 by
        push_cast; omega,
      sum_Icc_int_top htop, show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hneg : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 1 : ℤ)) - 1 := by push_cast; rfl
    rw [hneg, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]
    abel

/-- Slater's even modulo-16 Bailey $\alpha$-sequence over a field `F`:
$\alpha_0 = 1$ and $\alpha_r = q^{2r^2 - r} + q^{2r^2 + r}$ for $r \ge 1$. -/
def slaterModSixteenEvenAlpha (q : F) (r : ℕ) : F :=
  if r = 0 then 1 else q ^ (2 * r ^ 2 - r) + q ^ (2 * r ^ 2 + r)

/-- Defining formula for `QCalculus.slaterModSixteenEvenAlpha`. -/
theorem slaterModSixteenEvenAlpha_def (q : F) (r : ℕ) :
    slaterModSixteenEvenAlpha q r =
      if r = 0 then 1 else q ^ (2 * r ^ 2 - r) + q ^ (2 * r ^ 2 + r) := by
  rfl

/-- Evaluation of `QCalculus.slaterModSixteenEvenAlpha` at `r = 0`. -/
@[simp, grind =]
theorem slaterModSixteenEvenAlpha_zero (q : F) : slaterModSixteenEvenAlpha q 0 = 1 := by
  rfl

/-- Evaluation of `QCalculus.slaterModSixteenEvenAlpha` at successor indices `r + 1`. -/
@[simp, grind =]
theorem slaterModSixteenEvenAlpha_succ (q : F) (r : ℕ) :
    slaterModSixteenEvenAlpha q (r + 1) =
      q ^ (2 * (r + 1) ^ 2 - (r + 1)) + q ^ (2 * (r + 1) ^ 2 + (r + 1)) := by
  rfl

/-- Slater's even modulo-16 Bailey $\beta$-sequence $\beta_n = (q; q)_{2n}^{-1}$. -/
def slaterModSixteenEvenBeta (q : F) (n : ℕ) : F :=
  (TauCeti.qPochhammer q q (2 * n))⁻¹

/-- Defining formula for `QCalculus.slaterModSixteenEvenBeta`. -/
theorem slaterModSixteenEvenBeta_def (q : F) (n : ℕ) :
    slaterModSixteenEvenBeta q n = (TauCeti.qPochhammer q q (2 * n))⁻¹ := by
  rfl

/-- Evaluation of `QCalculus.slaterModSixteenEvenBeta` at `n = 0`. -/
@[simp, grind =]
theorem slaterModSixteenEvenBeta_zero (q : F) : slaterModSixteenEvenBeta q 0 = 1 := by
  simp [slaterModSixteenEvenBeta_def]

/-- Slater's even modulo-16 Bailey pair relative to `(1, q^2)` over any field `F`. -/
theorem isBaileyPair_slaterModSixteenEven {q : F}
    (hq2 : ∀ m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hq : ∀ m : ℕ, TauCeti.qPochhammer q q (2 * m) ≠ 0) :
    IsBaileyPair 1 (q ^ 2) (slaterModSixteenEvenAlpha q) (slaterModSixteenEvenBeta q) := by
  intro n
  have hsq : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) =
      TauCeti.qPochhammer q q (2 * n) * TauCeti.qPochhammer (-q) q (2 * n) :=
    qPochhammer_sq_sq q q (2 * n)
  have hbeta : slaterModSixteenEvenBeta q n =
      TauCeti.qPochhammer (-q) q (2 * n) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) := by
    rw [slaterModSixteenEvenBeta_def, hsq]
    field_simp [hq n, right_ne_zero_of_mul (hsq ▸ hq2 (2 * n))]
  rw [hbeta, tauCeti_qPochhammer_eq, QAnalogue.qPochhammer_neg_two_mul q n, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
      q ^ (2 * k ^ 2 + k).toNat * QAnalogue.qBinom (q ^ 2) (2 * n) (n + k).toNat /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) =
      q ^ (2 * k ^ 2 + k).toNat /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - k).toNat) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hle : (n + k).toNat ≤ 2 * n := by omega
    have hsub : 2 * n - (n + k).toNat = (n - k).toNat := by omega
    rw [qBinom_eq_qPochhammer_div hle (hq2 _) (hsub ▸ hq2 _), hsub]
    field_simp [hq2 (2 * n), hq2 (n + k).toNat, hq2 (n - k).toNat]
  rw [Finset.sum_congr rfl hterm, sum_Icc_symm_pair n,
    Finset.sum_range_succ' (fun r ↦ slaterModSixteenEvenAlpha q r /
      (TauCeti.qPochhammer (1 * q ^ 2) (q ^ 2) (n + r) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - r))) n,
    add_comm]
  simp only [one_mul, slaterModSixteenEvenAlpha_zero, add_zero, Nat.sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Int.toNat_zero, pow_zero,
    Int.sub_zero, Int.toNat_natCast]
  congr 1
  symm
  refine Finset.sum_nbij (fun r ↦ r + 1)
    (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
    fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hle : r + 1 ≤ 2 * (r + 1) ^ 2 := by nlinarith
  have hexp1 : (2 * ((r + 1 : ℕ) : ℤ) ^ 2 + ((r + 1 : ℕ) : ℤ)).toNat =
      2 * (r + 1) ^ 2 + (r + 1) := by
    have h : 2 * ((r + 1 : ℕ) : ℤ) ^ 2 + ((r + 1 : ℕ) : ℤ) =
        ((2 * (r + 1) ^ 2 + (r + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  have hexp2 : (2 * (-((r + 1 : ℕ) : ℤ)) ^ 2 + -((r + 1 : ℕ) : ℤ)).toNat =
      2 * (r + 1) ^ 2 - (r + 1) := by
    have h : 2 * (-((r + 1 : ℕ) : ℤ)) ^ 2 + -((r + 1 : ℕ) : ℤ) =
        ((2 * (r + 1) ^ 2 - (r + 1) : ℕ) : ℤ) := by zify [hle]; ring
    rw [h, Int.toNat_natCast]
  have h1 : ((n : ℤ) + ((r + 1 : ℕ) : ℤ)).toNat = n + (r + 1) := by omega
  have h2 : ((n : ℤ) - ((r + 1 : ℕ) : ℤ)).toNat = n - (r + 1) := by omega
  have h3 : ((n : ℤ) + -((r + 1 : ℕ) : ℤ)).toNat = n - (r + 1) := by omega
  have h4 : ((n : ℤ) - -((r + 1 : ℕ) : ℤ)).toNat = n + (r + 1) := by omega
  rw [slaterModSixteenEvenAlpha_succ, hexp1, hexp2, h1, h2, h3, h4,
    mul_comm (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1))), ← add_div, add_comm]

/-- Slater's odd modulo-16 Bailey $\alpha$-sequence over a field `F`:
$\alpha_r = q^{2r^2 + r} (1 + q^{2r + 1}) / (1 + q)$. -/
def slaterModSixteenOddAlpha (q : F) (r : ℕ) : F :=
  q ^ (2 * r ^ 2 + r) * (1 + q ^ (2 * r + 1)) / (1 + q)

/-- Defining formula for `QCalculus.slaterModSixteenOddAlpha`. -/
theorem slaterModSixteenOddAlpha_def (q : F) (r : ℕ) :
    slaterModSixteenOddAlpha q r = q ^ (2 * r ^ 2 + r) * (1 + q ^ (2 * r + 1)) / (1 + q) := by
  rfl

/-- Evaluation of `QCalculus.slaterModSixteenOddAlpha` at `r = 0` when `1 + q ≠ 0`. -/
theorem slaterModSixteenOddAlpha_zero {q : F} (hq1 : 1 + q ≠ 0) :
    slaterModSixteenOddAlpha q 0 = 1 := by
  simp [slaterModSixteenOddAlpha_def, div_self hq1]

/-- Slater's odd modulo-16 Bailey $\beta$-sequence $\beta_n = (1 - q) / (q; q)_{2n + 1}$. -/
def slaterModSixteenOddBeta (q : F) (n : ℕ) : F :=
  (1 - q) / TauCeti.qPochhammer q q (2 * n + 1)

/-- Defining formula for `QCalculus.slaterModSixteenOddBeta`. -/
theorem slaterModSixteenOddBeta_def (q : F) (n : ℕ) :
    slaterModSixteenOddBeta q n = (1 - q) / TauCeti.qPochhammer q q (2 * n + 1) := by
  rfl

/-- Evaluation of `QCalculus.slaterModSixteenOddBeta` at `n = 0` when `1 - q ≠ 0`. -/
theorem slaterModSixteenOddBeta_zero {q : F} (hq1 : 1 - q ≠ 0) :
    slaterModSixteenOddBeta q 0 = 1 := by
  simp [slaterModSixteenOddBeta_def, div_self hq1]

/-- Slater's odd modulo-16 Bailey pair relative to `(q^2, q^2)` over any field `F`. -/
theorem isBaileyPair_slaterModSixteenOdd {q : F} (hq1 : 1 + q ≠ 0)
    (hq2 : ∀ m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hq : ∀ m : ℕ, TauCeti.qPochhammer q q (2 * m + 1) ≠ 0) :
    IsBaileyPair (q ^ 2) (q ^ 2) (slaterModSixteenOddAlpha q) (slaterModSixteenOddBeta q) := by
  intro n
  have h1mq : 1 - q ≠ 0 := by simpa using hq 0
  have hsq : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) =
      TauCeti.qPochhammer q q (2 * n + 1) * TauCeti.qPochhammer (-q) q (2 * n + 1) :=
    qPochhammer_sq_sq q q (2 * n + 1)
  have hbeta : slaterModSixteenOddBeta q n =
      (1 - q) * TauCeti.qPochhammer (-q) q (2 * n + 1) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) := by
    rw [slaterModSixteenOddBeta_def, hsq]
    field_simp [hq n, right_ne_zero_of_mul (hsq ▸ hq2 (2 * n + 1))]
  rw [hbeta, tauCeti_qPochhammer_eq, QAnalogue.qPochhammer_neg_two_mul_add_one q n,
    Finset.mul_sum, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ) - 1) n,
      (1 - q) * (q ^ (2 * k ^ 2 + 3 * k + 1).toNat *
          QAnalogue.qBinom (q ^ 2) (2 * n + 1) (n + 1 + k).toNat) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) =
      (1 - q) * q ^ (2 * k ^ 2 + 3 * k + 1).toNat /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1 + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n - k).toNat) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hle : (n + 1 + k).toNat ≤ 2 * n + 1 := by omega
    have hsub : 2 * n + 1 - (n + 1 + k).toNat = (n - k).toNat := by omega
    rw [qBinom_eq_qPochhammer_div hle (hq2 _) (hsub ▸ hq2 _), hsub]
    field_simp [hq2 (2 * n + 1), hq2 (n + 1 + k).toNat, hq2 (n - k).toNat]
  rw [Finset.sum_congr rfl hterm, sum_Icc_neg_sub_one_pair n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp1 : (2 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1).toNat = 2 * r ^ 2 + 3 * r + 1 := by
    have h : 2 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1 = ((2 * r ^ 2 + 3 * r + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h, Int.toNat_natCast]
  have hexp2 : (2 * (-(r : ℤ) - 1) ^ 2 + 3 * (-(r : ℤ) - 1) + 1).toNat = 2 * r ^ 2 + r := by
    have h : 2 * (-(r : ℤ) - 1) ^ 2 + 3 * (-(r : ℤ) - 1) + 1 = ((2 * r ^ 2 + r : ℕ) : ℤ) := by
      push_cast; ring
    rw [h, Int.toNat_natCast]
  have h1 : ((n : ℤ) + 1 + (r : ℤ)).toNat = n + r + 1 := by omega
  have h2 : ((n : ℤ) - (r : ℤ)).toNat = n - r := by omega
  have h3 : ((n : ℤ) + 1 + (-(r : ℤ) - 1)).toNat = n - r := by omega
  have h4 : ((n : ℤ) - (-(r : ℤ) - 1)).toNat = n + r + 1 := by omega
  have hsucc : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + r + 1) =
      (1 - q ^ 2) * TauCeti.qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r) :=
    TauCeti.qPochhammer_succ' (q ^ 2) (q ^ 2) (n + r)
  have hne_nr : TauCeti.qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r) ≠ 0 :=
    right_ne_zero_of_mul (hsucc ▸ hq2 (n + r + 1))
  rw [hexp1, hexp2, h1, h2, h3, h4, hsucc, slaterModSixteenOddAlpha_def]
  have h1mq2 : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  have hpow : q ^ (2 * r ^ 2 + 3 * r + 1) = q ^ (2 * r ^ 2 + r) * q ^ (2 * r + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, h1mq2]
  field_simp [hq1, h1mq, hne_nr, hq2 (n - r)]
  ring

end BaileyPairs

section BaileyWitnesses

/-- Concrete rational witness at $q = 1 / 2$ instantiating both Slater modulo-16 Bailey pairs and
verifying nontrivial values at index `1`. -/
theorem isBaileyPair_slaterModSixteen_rat_witness :
    IsBaileyPair 1 ((1 / 2 : ℚ) ^ 2)
        (slaterModSixteenEvenAlpha (1 / 2)) (slaterModSixteenEvenBeta (1 / 2)) ∧
      IsBaileyPair ((1 / 2 : ℚ) ^ 2) ((1 / 2 : ℚ) ^ 2)
        (slaterModSixteenOddAlpha (1 / 2)) (slaterModSixteenOddBeta (1 / 2)) ∧
      slaterModSixteenEvenAlpha (1 / 2 : ℚ) 1 = 5 / 8 ∧
      slaterModSixteenOddAlpha (1 / 2 : ℚ) 1 = 3 / 32 := by
  have hpos : ∀ {c d : ℚ}, c < 1 → 0 ≤ d → d ≤ 1 → ∀ m : ℕ, TauCeti.qPochhammer c d m ≠ 0 :=
    fun hc hd0 hd1 m ↦ (TauCeti.qPochhammer_pos hc hd0 hd1 m).ne'
  have hq := hpos (c := (1 / 2 : ℚ)) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hq2 := hpos (c := (1 / 2 : ℚ) ^ 2) (d := (1 / 2 : ℚ) ^ 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨isBaileyPair_slaterModSixteenEven hq2 (fun m ↦ hq (2 * m)),
    isBaileyPair_slaterModSixteenOdd (by norm_num) hq2 (fun m ↦ hq (2 * m + 1)), ?_, ?_⟩
  · rw [slaterModSixteenEvenAlpha_succ]; norm_num
  · rw [slaterModSixteenOddAlpha_def]; norm_num

end BaileyWitnesses

end QCalculus
