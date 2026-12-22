module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
# Gaussian $q$-Binomial Positivity and Garsia–Gessel Bipartite Standardisation

Positivity, exact degree, specialization at $X = 1$, and cyclotomic product identities for
Gaussian $q$-binomial polynomials $\binom{n}{k}_X$; the bipartite permutation major-index numerator
polynomials `Equiv.Perm.biMajorPoly` and `Equiv.Perm.majAscentPoly`; and the Garsia–Gessel
standardisation bijections and rational generating-series identities for weak and strict bipartite
partitions of length $n$.

## Main declarations

* `QAnalogue.coeff_polyQBinom_nonneg`, `QAnalogue.eval_one_polyQBinom`,
  `QAnalogue.pos_coeff_polyQBinom_of_le`, `QAnalogue.coeff_polyQBinom_eq_zero_of_gt`,
  `QAnalogue.coeff_polyQBinom_top`, `QAnalogue.polyQBinom_mul_prod_one_sub_X_pow`.
* `Equiv.Perm.biMajorPoly`, `Equiv.Perm.majAscentPoly`, small-$n$ evaluations (`n ≤ 3`),
  `Equiv.Perm.coeff_biMajorPoly_nonneg`, `Equiv.Perm.coeff_majAscentPoly_nonneg`,
  `Equiv.Perm.coeff_zero_biMajorPoly`, `Equiv.Perm.biMajorPoly_ne_zero`,
  `Equiv.Perm.majAscentPoly_ne_zero`, `Equiv.Perm.eval_one_biMajorPoly`,
  `Equiv.Perm.eval_one_majAscentPoly`, `Equiv.Perm.natDegree_biMajorPoly`,
  `Equiv.Perm.biMajorPoly_two_ne_majAscentPoly_two`.
* `Combinatorics.IsWeakBipartiteTuple`, `Combinatorics.IsStrictBipartiteTuple`,
  `Combinatorics.bipartiteWeight`, `Combinatorics.weakBipartiteStandardEquiv`,
  `Combinatorics.bipartiteWeight_eq_of_weakBipartiteStandardEquiv`,
  `Combinatorics.strictBipartiteStandardEquiv`,
  `Combinatorics.bipartiteWeight_eq_of_strictBipartiteStandardEquiv`,
  `Combinatorics.antitoneTupleDiffEquiv`, `Combinatorics.antitoneTupleSeries`,
  `Combinatorics.mul_antitoneTupleSeries`, `Combinatorics.weakBipartiteSeries`,
  `Combinatorics.strictBipartiteSeries`, `Combinatorics.mul_weakBipartiteSeries`,
  `Combinatorics.mul_strictBipartiteSeries`, `Combinatorics.exists_strictBipartiteTuple`,
  `Combinatorics.exists_weakBipartite_not_strict`.

## References

* Peter Lindqvist, *Two formulas for plane paritions*, arXiv:2105.08385 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial PowerSeries

/-! ### Gaussian $q$-binomial polynomial positivity, degree, and product identity -/

namespace QAnalogue

section PolyQBinomPositivity

private lemma coeff_one_int_nonneg (d : ℕ) : 0 ≤ ((1 : ℤ[X]).coeff d) := by
  rw [Polynomial.coeff_one]; split_ifs <;> omega

private lemma succ_mul_sub_succ {n k : ℕ} (hk : k + 1 ≤ n) :
    (k + 1) * (n - (k + 1)) + (k + 1) = (k + 1) * (n - k) := by
  rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.mul_add, mul_one]

/-- Every coefficient of $\binom{n}{k}_X \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_polyQBinom_nonneg (n k d : ℕ) : 0 ≤ (polyQBinom ℤ n k).coeff d := by
  induction n generalizing k d with
  | zero => cases k with | zero => simpa using coeff_one_int_nonneg d | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simpa using coeff_one_int_nonneg d
    | succ k =>
      rw [polyQBinom_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      refine add_nonneg ?_ (ih k d)
      split_ifs
      · exact ih (k + 1) (d - (k + 1))
      · exact le_rfl

/-- Evaluating $\binom{n}{k}_X \in R[X]$ at $X = 1$ yields $\binom{n}{k}$. -/
theorem eval_one_polyQBinom (R : Type*) [CommRing R] (n k : ℕ) :
    (polyQBinom R n k).eval 1 = (n.choose k : R) :=
  polyQBinom_eval_one n k

/-- For $k \le n$ and $0 \le d \le k(n - k)$, `(polyQBinom ℤ n k).coeff d` is strictly positive. -/
theorem pos_coeff_polyQBinom_of_le {n k d : ℕ} (hk : k ≤ n) (hd : d ≤ k * (n - k)) :
    0 < (polyQBinom ℤ n k).coeff d := by
  induction n generalizing k d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk; obtain rfl := Nat.eq_zero_of_le_zero hd; simp
  | succ n ih =>
    cases k with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero (by simpa using hd); simp
    | succ k =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl := Nat.succ.inj heq
        obtain rfl := Nat.eq_zero_of_le_zero (by simpa using hd); simp [polyQBinom_def]
      · have hk1 : k + 1 ≤ n := Nat.le_of_lt_succ hlt
        rw [Nat.succ_sub_succ_eq_sub] at hd
        rw [polyQBinom_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        rcases le_or_gt d (k * (n - k)) with hd_low | hd_high
        · have hpos2 := ih (Nat.le_of_succ_le hk1) hd_low
          have hnn1 : 0 ≤
              if k + 1 ≤ d then (polyQBinom ℤ n (k + 1)).coeff (d - (k + 1)) else 0 := by
            split_ifs
            · exact coeff_polyQBinom_nonneg _ _ _
            · exact le_rfl
          linarith
        · have hkle : k ≤ k * (n - k) := by
            simpa using Nat.mul_le_mul_left k (by omega : 1 ≤ n - k)
          have hkd : k + 1 ≤ d := by omega
          have hmul := succ_mul_sub_succ hk1
          rw [ite_eq_left hkd]
          have hpos1 := ih hk1 (d := d - (k + 1)) (by omega)
          have hnn2 := coeff_polyQBinom_nonneg n k d
          linarith

/-- For $k \le n$ and $d > k(n - k)$, `(polyQBinom R n k).coeff d = 0` over any commutative ring. -/
theorem coeff_polyQBinom_eq_zero_of_gt {R : Type*} [CommRing R] {n k d : ℕ}
    (hk : k ≤ n) (hd : k * (n - k) < d) :
    (polyQBinom R n k).coeff d = 0 := by
  induction n generalizing k d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [polyQBinom_zero_right, Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ n ih =>
    cases k with
    | zero => rw [polyQBinom_zero_right, Polynomial.coeff_one, ite_eq_right (by simpa using hd.ne')]
    | succ k =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl := Nat.succ.inj heq
        rw [polyQBinom_def, qBinom_self, Polynomial.coeff_one, ite_eq_right (by simpa using hd.ne')]
      · have hk1 : k + 1 ≤ n := Nat.le_of_lt_succ hlt
        rw [Nat.succ_sub_succ_eq_sub] at hd
        rw [polyQBinom_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        have h2 := ih (Nat.le_of_succ_le hk1)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hd)
        have h1 :
            (if k + 1 ≤ d then (polyQBinom R n (k + 1)).coeff (d - (k + 1)) else 0) = 0 := by
          split_ifs with hkd
          · have := succ_mul_sub_succ hk1; exact ih hk1 (by omega)
          · rfl
        rw [h1, h2, add_zero]

/-- For $k \le n$, the degree-$k(n - k)$ coefficient of $\binom{n}{k}_X \in R[X]$ equals $1$. -/
theorem coeff_polyQBinom_top (R : Type*) [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    (polyQBinom R n k).coeff (k * (n - k)) = 1 := by
  induction n generalizing k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl := Nat.succ.inj heq; simp [polyQBinom_def]
      · have hk1 : k + 1 ≤ n := Nat.le_of_lt_succ hlt
        have hkd : k + 1 ≤ (k + 1) * (n - k) := by
          simpa using Nat.mul_le_mul_left (k + 1) (by omega : 1 ≤ n - k)
        have := succ_mul_sub_succ hk1
        have hgt : k * (n - k) < (k + 1) * (n - k) := by rw [Nat.succ_mul]; omega
        rw [Nat.succ_sub_succ_eq_sub, polyQBinom_succ_succ, Polynomial.coeff_add,
          Polynomial.coeff_X_pow_mul', ite_eq_left hkd,
          coeff_polyQBinom_eq_zero_of_gt (Nat.le_of_succ_le hk1) hgt, add_zero,
          show (k + 1) * (n - k) - (k + 1) = (k + 1) * (n - (k + 1)) by omega, ih hk1]

private lemma prod_Icc_one_succ_shift {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 (k + 1), f j) = f 1 * ∏ j ∈ Finset.Icc 1 k, f (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1 + 1), ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), mul_assoc]

/-- Cleared-denominator cyclotomic product identity: for $k \le n$,
$\binom{n}{k}_X \prod_{j = 1}^k (1 - X^j) = \prod_{j = 1}^k (1 - X^{n - k + j})$. -/
theorem polyQBinom_mul_prod_one_sub_X_pow (R : Type*) [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    polyQBinom R n k * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : R[X]) ^ j)) =
      ∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : R[X]) ^ (n - k + j)) := by
  induction n generalizing k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl := Nat.succ.inj heq; simp [polyQBinom_def]
      · have hk1 : k + 1 ≤ n := Nat.le_of_lt_succ hlt
        have hshift :
            (∏ j ∈ Finset.Icc 1 (k + 1), (1 - (Polynomial.X : R[X]) ^ (n - (k + 1) + j))) =
              (1 - (Polynomial.X : R[X]) ^ (n - k)) *
                ∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : R[X]) ^ (n - k + j)) := by
          rw [prod_Icc_one_succ_shift]; congr 1
          · rw [show n - (k + 1) + 1 = n - k by omega]
          · exact Finset.prod_congr rfl fun j _ ↦ by
              rw [show n - (k + 1) + (j + 1) = n - k + j by omega]
        rw [polyQBinom_succ_succ, add_mul, mul_assoc, ih hk1, hshift,
          Finset.prod_Icc_succ_top (Nat.succ_pos k), ← mul_assoc (polyQBinom R n k),
          ih (Nat.le_of_succ_le hk1), Nat.succ_sub_succ_eq_sub,
          Finset.prod_Icc_succ_top (Nat.succ_pos k)]
        set P : R[X] := ∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : R[X]) ^ (n - k + j))
        calc
          (Polynomial.X : R[X]) ^ (k + 1) * ((1 - Polynomial.X ^ (n - k)) * P) +
              P * (1 - Polynomial.X ^ (k + 1))
            = P * (1 - Polynomial.X ^ (k + 1) * Polynomial.X ^ (n - k)) := by ring
          _ = P * (1 - Polynomial.X ^ (n - k + (k + 1))) := by
              rw [← pow_add, add_comm (k + 1)]

end PolyQBinomPositivity

end QAnalogue

/-! ### Bipartite permutation major-index polynomials -/

namespace Equiv.Perm

attribute [local instance] instDecidablePredIsDescentAt

section BiMajorPoly

/-- The joint $(\mathrm{maj}, \mathrm{imaj})$ numerator polynomial
$\sum_{\sigma \in \mathfrak{S}_n} X^{\mathrm{maj}(\sigma) + \mathrm{maj}(\sigma^{-1})} \in
\mathbb{Z}[X]$. -/
noncomputable def biMajorPoly (n : ℕ) : ℤ[X] :=
  ∑ σ : Perm (Fin n), Polynomial.X ^ (σ.majorIndex + (σ⁻¹).majorIndex)

/-- Definitional unfolding of `Equiv.Perm.biMajorPoly`. -/
theorem biMajorPoly_def (n : ℕ) :
    biMajorPoly n = ∑ σ : Perm (Fin n), Polynomial.X ^ (σ.majorIndex + (σ⁻¹).majorIndex) := rfl

/-- The joint $(\mathrm{maj}, \mathrm{iamaj})$ numerator polynomial
$\sum_{\sigma \in \mathfrak{S}_n} X^{\mathrm{maj}(\sigma) + \mathrm{amaj}(\sigma^{-1})} \in
\mathbb{Z}[X]$. -/
noncomputable def majAscentPoly (n : ℕ) : ℤ[X] :=
  ∑ σ : Perm (Fin n), Polynomial.X ^ (σ.majorIndex + (σ⁻¹).ascentIndexSum)

/-- Definitional unfolding of `Equiv.Perm.majAscentPoly`. -/
theorem majAscentPoly_def (n : ℕ) :
    majAscentPoly n = ∑ σ : Perm (Fin n), Polynomial.X ^ (σ.majorIndex + (σ⁻¹).ascentIndexSum) :=
  rfl

private lemma coeff_sum_perm_X_pow {n : ℕ} (f : Perm (Fin n) → ℕ) (d : ℕ) :
    (∑ σ : Perm (Fin n), (Polynomial.X : ℤ[X]) ^ f σ).coeff d =
      ((Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = d).card : ℤ) := by
  have hsum : ∀ s : Finset (Perm (Fin n)),
      (∑ σ ∈ s, (Polynomial.X : ℤ[X]) ^ f σ).coeff d =
        ∑ σ ∈ s, ((Polynomial.X : ℤ[X]) ^ f σ).coeff d := fun s ↦ by
    classical
    exact Finset.induction_on s (by simp) fun _ _ ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [hsum]; simp_rw [Polynomial.coeff_X_pow, eq_comm (a := d)]; simp

/-- Base evaluation `biMajorPoly 0 = 1`. -/
@[simp, grind =] theorem biMajorPoly_zero : biMajorPoly 0 = 1 := by simp [biMajorPoly_def]

/-- Base evaluation `biMajorPoly 1 = 1`. -/
@[simp, grind =] theorem biMajorPoly_one : biMajorPoly 1 = 1 := by simp [biMajorPoly_def]

/-- Base evaluation `majAscentPoly 0 = 1`. -/
@[simp, grind =] theorem majAscentPoly_zero : majAscentPoly 0 = 1 := by simp [majAscentPoly_def]

/-- Base evaluation `majAscentPoly 1 = 1`. -/
@[simp, grind =] theorem majAscentPoly_one : majAscentPoly 1 = 1 := by simp [majAscentPoly_def]

private lemma sum_perm_X_pow_eq_sum_range {n B : ℕ} {f : Perm (Fin n) → ℕ}
    (hf : ∀ σ : Perm (Fin n), f σ < B) :
    (∑ σ : Perm (Fin n), (Polynomial.X : ℤ[X]) ^ f σ) =
      ∑ d ∈ Finset.range B,
        ((Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = d).card : ℤ[X]) * Polynomial.X ^ d := by
  ext m
  have hsum : ∀ s : Finset ℕ,
      (∑ d ∈ s, ((Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = d).card : ℤ[X]) *
        Polynomial.X ^ d).coeff m =
      ∑ d ∈ s, (((Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = d).card : ℤ[X]) *
        Polynomial.X ^ d).coeff m := fun s ↦
    Finset.induction_on s (by simp) fun _ _ ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [coeff_sum_perm_X_pow, hsum]
  simp_rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases lt_or_ge m B with hlt | hge
  · rw [Finset.sum_ite_eq (Finset.range B) m, ite_eq_left (Finset.mem_range.mpr hlt)]
  · rw [Finset.sum_ite_eq (Finset.range B) m, ite_eq_right (by simp [hge])]
    suffices (Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = m) = ∅ by simp [this]
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := hf σ; omega

private lemma card_stat_cast {n : ℕ} (f : Perm (Fin n) → ℕ) (d c : ℕ)
    (h : (Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = d).card = c) :
    ((Finset.univ.filter fun σ : Perm (Fin n) ↦ f σ = d).card : ℤ[X]) = (c : ℤ[X]) := by
  rw [h]

private lemma perm_stat_lt_of_decide {n B : ℕ} {f : Perm (Fin n) → ℕ}
    (hemp : (Finset.univ.filter fun σ : Perm (Fin n) ↦ B ≤ f σ) = ∅) (σ : Perm (Fin n)) :
    f σ < B := by
  by_contra hge; push Not at hge
  have hm : σ ∈ Finset.univ.filter (fun τ : Perm (Fin n) ↦ B ≤ f τ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hge⟩
  rw [hemp] at hm; exact Finset.notMem_empty σ hm

/-- Explicit evaluation `biMajorPoly 2 = 1 + X ^ 2`. -/
theorem biMajorPoly_two : biMajorPoly 2 = 1 + Polynomial.X ^ 2 := by
  rw [biMajorPoly_def, sum_perm_X_pow_eq_sum_range (B := 3) (perm_stat_lt_of_decide (by decide))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [card_stat_cast _ 0 1 (by decide), card_stat_cast _ 1 0 (by decide),
    card_stat_cast _ 2 1 (by decide)]; push_cast; ring

/-- Explicit evaluation `biMajorPoly 3 = 1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6`. -/
theorem biMajorPoly_three :
    biMajorPoly 3 =
      1 + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [biMajorPoly_def, sum_perm_X_pow_eq_sum_range (B := 7) (perm_stat_lt_of_decide (by decide))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [card_stat_cast _ 0 1 (by decide), card_stat_cast _ 1 0 (by decide),
    card_stat_cast _ 2 1 (by decide), card_stat_cast _ 3 2 (by decide),
    card_stat_cast _ 4 1 (by decide), card_stat_cast _ 5 0 (by decide),
    card_stat_cast _ 6 1 (by decide)]; push_cast; ring

/-- Explicit evaluation `majAscentPoly 2 = 2 * X`. -/
theorem majAscentPoly_two : majAscentPoly 2 = 2 * Polynomial.X := by
  rw [majAscentPoly_def, sum_perm_X_pow_eq_sum_range (B := 2) (perm_stat_lt_of_decide (by decide))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [card_stat_cast _ 0 0 (by decide), card_stat_cast _ 1 2 (by decide)]; push_cast; ring

/-- Explicit evaluation `majAscentPoly 3 = X ^ 2 * (1 + 4 * X + X ^ 2)`. -/
theorem majAscentPoly_three :
    majAscentPoly 3 = Polynomial.X ^ 2 * (1 + 4 * Polynomial.X + Polynomial.X ^ 2) := by
  rw [majAscentPoly_def, sum_perm_X_pow_eq_sum_range (B := 5) (perm_stat_lt_of_decide (by decide))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [card_stat_cast _ 0 0 (by decide), card_stat_cast _ 1 0 (by decide),
    card_stat_cast _ 2 1 (by decide), card_stat_cast _ 3 4 (by decide),
    card_stat_cast _ 4 1 (by decide)]; push_cast; ring

/-- Separation witness at $n = 2$: `biMajorPoly 2 ≠ majAscentPoly 2`. -/
theorem biMajorPoly_two_ne_majAscentPoly_two : biMajorPoly 2 ≠ majAscentPoly 2 := fun h ↦ by
  have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h
  rw [biMajorPoly_two, majAscentPoly_two, Polynomial.coeff_add, Polynomial.coeff_one] at h0
  simp at h0

/-- Every coefficient of `biMajorPoly n` is nonnegative. -/
theorem coeff_biMajorPoly_nonneg (n d : ℕ) : 0 ≤ (biMajorPoly n).coeff d := by
  rw [biMajorPoly_def, coeff_sum_perm_X_pow]; exact Nat.cast_nonneg _

/-- Every coefficient of `majAscentPoly n` is nonnegative. -/
theorem coeff_majAscentPoly_nonneg (n d : ℕ) : 0 ≤ (majAscentPoly n).coeff d := by
  rw [majAscentPoly_def, coeff_sum_perm_X_pow]; exact Nat.cast_nonneg _

private lemma majorIndex_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.majorIndex = 0 ↔ σ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ majorIndex_perm_one n⟩
  rw [majorIndex_def, Finset.sum_eq_zero_iff] at h0
  rcases n with _ | m
  · exact Subsingleton.elim σ 1
  · rw [← Equiv.Perm.monotone_iff, Fin.monotone_iff_le_succ]
    intro j; by_contra hlt; push Not at hlt
    have := h0 j.castSucc ((castSucc_mem_descentSet_iff σ j).mpr hlt); omega

/-- The constant term of `biMajorPoly n` equals $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeff_zero_biMajorPoly (n : ℕ) : (biMajorPoly n).coeff 0 = 1 := by
  rw [biMajorPoly_def, coeff_sum_perm_X_pow]
  have hfilt :
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.majorIndex + (σ⁻¹).majorIndex = 0) = {1} := by
    ext σ; simp [Nat.add_eq_zero_iff, majorIndex_eq_zero_iff]
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- `biMajorPoly n` is nonzero for every $n \in \mathbb{N}$. -/
theorem biMajorPoly_ne_zero (n : ℕ) : biMajorPoly n ≠ 0 := fun h ↦ by
  have h0 := coeff_zero_biMajorPoly n; rw [h, Polynomial.coeff_zero] at h0; exact zero_ne_one h0

/-- Evaluating `biMajorPoly n` at $X = 1$ yields $n!$. -/
@[simp, grind =]
theorem eval_one_biMajorPoly (n : ℕ) : (biMajorPoly n).eval 1 = (n.factorial : ℤ) := by
  rw [biMajorPoly_def, ← Polynomial.coe_evalRingHom, map_sum]; simp [Fintype.card_perm]

/-- Evaluating `majAscentPoly n` at $X = 1$ yields $n!$. -/
@[simp, grind =]
theorem eval_one_majAscentPoly (n : ℕ) : (majAscentPoly n).eval 1 = (n.factorial : ℤ) := by
  rw [majAscentPoly_def, ← Polynomial.coe_evalRingHom, map_sum]; simp [Fintype.card_perm]

/-- `majAscentPoly n` is nonzero for every $n \in \mathbb{N}$. -/
theorem majAscentPoly_ne_zero (n : ℕ) : majAscentPoly n ≠ 0 := fun h ↦ by
  have h1 := eval_one_majAscentPoly n; rw [h, Polynomial.eval_zero] at h1
  have : (0 : ℤ) < (n.factorial : ℤ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  omega

private lemma majorIndex_revPerm (n : ℕ) :
    (Fin.revPerm : Perm (Fin n)).majorIndex = n.choose 2 := by
  have hd : (Fin.revPerm : Perm (Fin n)).descentSet = (1 : Perm (Fin n)).ascentSet := by
    simpa using descentSet_revPerm_mul (1 : Perm (Fin n))
  rw [majorIndex_def, hd, ← ascentIndexSum_def, ascentIndexSum_perm_one]

/-- For $n \ge 1$, `biMajorPoly n` has exact degree $n(n - 1)$. -/
theorem natDegree_biMajorPoly {n : ℕ} (hn : 1 ≤ n) :
    (biMajorPoly n).natDegree = n * (n - 1) := by
  rcases n with _ | m
  · omega
  · rw [Nat.add_sub_cancel]
    have hchoose : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
      rw [biMajorPoly_def, coeff_sum_perm_X_pow]
      suffices (Finset.univ.filter
          fun σ : Perm (Fin (m + 1)) ↦ σ.majorIndex + (σ⁻¹).majorIndex = d) = ∅ by simp [this]
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have h1 := majorIndex_le_choose_two σ; have h2 := majorIndex_le_choose_two (σ⁻¹); omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [biMajorPoly_def, coeff_sum_perm_X_pow]
      have hmem : (Fin.revPerm : Perm (Fin (m + 1))) ∈ Finset.univ.filter
          (fun σ : Perm (Fin (m + 1)) ↦ σ.majorIndex + (σ⁻¹).majorIndex = (m + 1) * m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hinv : (Fin.revPerm : Perm (Fin (m + 1)))⁻¹ = Fin.revPerm := by ext i; simp
        rw [hinv, majorIndex_revPerm]; omega
      exact_mod_cast (Finset.card_pos.mpr ⟨Fin.revPerm, hmem⟩).ne'

end BiMajorPoly

end Equiv.Perm

/-! ### Garsia–Gessel bipartite standardisation and rational numerator series -/

namespace Combinatorics

attribute [local instance] Equiv.Perm.instDecidablePredIsDescentAt

section BipartiteDefs

/-- A length-$n$ tuple $p : \mathrm{Fin}\ n \to \mathbb{N} \times \mathbb{N}$ is a weak bipartite
tuple if $(p_i)_1 \ge 1$ for all $i$ and $p$ is antitone in the lexicographic order. -/
def IsWeakBipartiteTuple (n : ℕ) (p : Fin n → ℕ × ℕ) : Prop :=
  (∀ i, 1 ≤ (p i).1) ∧ Antitone (toLex ∘ p)

/-- Definitional unfolding of `Combinatorics.IsWeakBipartiteTuple`. -/
theorem isWeakBipartiteTuple_def (n : ℕ) (p : Fin n → ℕ × ℕ) :
    IsWeakBipartiteTuple n p ↔ (∀ i, 1 ≤ (p i).1) ∧ Antitone (toLex ∘ p) := Iff.rfl

@[simp, grind =] theorem isWeakBipartiteTuple_iff (n : ℕ) (p : Fin n → ℕ × ℕ) :
    IsWeakBipartiteTuple n p ↔ (∀ i, 1 ≤ (p i).1) ∧ Antitone (toLex ∘ p) := Iff.rfl

/-- A length-$n$ tuple $p : \mathrm{Fin}\ n \to \mathbb{N} \times \mathbb{N}$ is a strict bipartite
tuple if $(p_i)_1 \ge 1$ for all $i$ and $p$ is strictly antitone in the lexicographic order. -/
def IsStrictBipartiteTuple (n : ℕ) (p : Fin n → ℕ × ℕ) : Prop :=
  (∀ i, 1 ≤ (p i).1) ∧ StrictAnti (toLex ∘ p)

/-- Definitional unfolding of `Combinatorics.IsStrictBipartiteTuple`. -/
theorem isStrictBipartiteTuple_def (n : ℕ) (p : Fin n → ℕ × ℕ) :
    IsStrictBipartiteTuple n p ↔ (∀ i, 1 ≤ (p i).1) ∧ StrictAnti (toLex ∘ p) := Iff.rfl

@[simp, grind =] theorem isStrictBipartiteTuple_iff (n : ℕ) (p : Fin n → ℕ × ℕ) :
    IsStrictBipartiteTuple n p ↔ (∀ i, 1 ≤ (p i).1) ∧ StrictAnti (toLex ∘ p) := Iff.rfl

/-- Every strict bipartite tuple is a weak bipartite tuple. -/
theorem IsStrictBipartiteTuple.isWeakBipartiteTuple {n : ℕ} {p : Fin n → ℕ × ℕ}
    (h : IsStrictBipartiteTuple n p) : IsWeakBipartiteTuple n p := ⟨h.1, h.2.antitone⟩

/-- The total bipartite weight $\sum_{i : \mathrm{Fin}\ n} ((p_i)_1 + (p_i)_2)$. -/
def bipartiteWeight {n : ℕ} (p : Fin n → ℕ × ℕ) : ℕ := ∑ i : Fin n, ((p i).1 + (p i).2)

/-- Definitional unfolding of `Combinatorics.bipartiteWeight`. -/
theorem bipartiteWeight_def {n : ℕ} (p : Fin n → ℕ × ℕ) :
    bipartiteWeight p = ∑ i : Fin n, ((p i).1 + (p i).2) := rfl

@[simp, grind =] theorem bipartiteWeight_zero (p : Fin 0 → ℕ × ℕ) : bipartiteWeight p = 0 := by
  simp [bipartiteWeight_def]

private lemma finite_bipartiteWeight_fiber {n : ℕ} (P : (Fin n → ℕ × ℕ) → Prop) (m : ℕ) :
    Finite {p : Fin n → ℕ × ℕ // P p ∧ bipartiteWeight p = m} := by
  have hb : ∀ (x : {p : Fin n → ℕ × ℕ // P p ∧ bipartiteWeight p = m}) (i : Fin n),
      (x.val i).1 + (x.val i).2 ≤ m := fun x i ↦
    (Finset.single_le_sum (f := fun j : Fin n ↦ (x.val j).1 + (x.val j).2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.property.2
  exact Finite.of_injective
    (fun (x : {p : Fin n → ℕ × ℕ // P p ∧ bipartiteWeight p = m}) (i : Fin n) ↦
      ((⟨(x.val i).1, Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (hb x i))⟩,
        ⟨(x.val i).2, Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans (hb x i))⟩) :
          Fin (m + 1) × Fin (m + 1))) fun _ _ hxy ↦
    Subtype.ext (funext fun i ↦ Prod.ext
      (congrArg (fun q : Fin (m + 1) × Fin (m + 1) ↦ q.1.val) (congrFun hxy i))
      (congrArg (fun q : Fin (m + 1) × Fin (m + 1) ↦ q.2.val) (congrFun hxy i)))

/-- Every weight fiber of weak bipartite $n$-tuples is finite. -/
instance instFiniteWeakBipartiteWeight (n m : ℕ) :
    Finite {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p ∧ bipartiteWeight p = m} :=
  finite_bipartiteWeight_fiber (IsWeakBipartiteTuple n) m

/-- Every weight fiber of strict bipartite $n$-tuples is finite. -/
instance instFiniteStrictBipartiteWeight (n m : ℕ) :
    Finite {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p ∧ bipartiteWeight p = m} :=
  finite_bipartiteWeight_fiber (IsStrictBipartiteTuple n) m

end BipartiteDefs

section SuffixToolkit

private def suffixCard {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (S.filter fun r ↦ i ≤ r).card

private lemma suffixCard_antitone {n : ℕ} (S : Finset (Fin n)) : Antitone (suffixCard S) :=
  fun _ _ hij ↦ Finset.card_le_card fun _ hr ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hij.trans (Finset.mem_filter.mp hr).2⟩

private lemma suffixCard_last {m : ℕ} {S : Finset (Fin (m + 1))} (hlast : Fin.last m ∉ S) :
    suffixCard S (Fin.last m) = 0 := by
  rw [suffixCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun r hr hle ↦ hlast (le_antisymm (Fin.le_last r) hle ▸ hr)

private lemma suffixCard_castSucc {m : ℕ} (S : Finset (Fin (m + 1))) (j : Fin m) :
    suffixCard S j.castSucc = suffixCard S j.succ + if j.castSucc ∈ S then 1 else 0 := by
  by_cases hj : j.castSucc ∈ S
  · rw [ite_eq_left hj, suffixCard, suffixCard]
    have hins : S.filter (fun r ↦ j.castSucc ≤ r) =
        insert j.castSucc (S.filter fun r ↦ j.succ ≤ r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hr, hle⟩ ↦ (eq_or_lt_of_le hle).elim (fun h ↦ Or.inl h.symm)
          (fun hlt ↦ Or.inr ⟨hr, Fin.castSucc_lt_iff_succ_le.mp hlt⟩),
        fun h ↦ h.elim (fun he ↦ ⟨he ▸ hj, he ▸ le_rfl⟩)
          (fun ⟨hr, hle⟩ ↦ ⟨hr, j.castSucc_le_succ.trans hle⟩)⟩
    rw [hins, Finset.card_insert_of_notMem (by simp [not_le.mpr j.castSucc_lt_succ])]
  · rw [ite_eq_right hj, add_zero, suffixCard, suffixCard]; congr 1; ext r
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hr, hle⟩ ↦ ⟨hr, Fin.castSucc_lt_iff_succ_le.mp
        (lt_of_le_of_ne hle fun h ↦ hj (h ▸ hr))⟩,
      fun ⟨hr, hle⟩ ↦ ⟨hr, j.castSucc_le_succ.trans hle⟩⟩

private lemma le_and_antitone_sub_suffixCard {n : ℕ} {f : Fin n → ℕ} {S : Finset (Fin n)}
    (hf : Antitone f) (hS : ∀ r ∈ S, (r : ℕ) + 1 < n)
    (hstep : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), i ∈ S → f ⟨(i : ℕ) + 1, hi⟩ + 1 ≤ f i) :
    (∀ i : Fin n, suffixCard S i ≤ f i) ∧ Antitone (fun i ↦ f i - suffixCard S i) := by
  rcases n with _ | m
  · exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · have hlast : Fin.last m ∉ S := fun h ↦ by have := hS (Fin.last m) h; simp at this
    have hle : ∀ i : Fin (m + 1), suffixCard S i ≤ f i := fun i ↦ by
      induction i using Fin.reverseInduction with
      | last => rw [suffixCard_last hlast]; exact Nat.zero_le _
      | cast j ih =>
        rw [suffixCard_castSucc]
        by_cases hj : j.castSucc ∈ S
        · rw [ite_eq_left hj]
          exact (Nat.add_le_add ih (le_refl 1)).trans (hstep j.castSucc j.succ.isLt hj)
        · rw [ite_eq_right hj, add_zero]; exact ih.trans (hf j.castSucc_le_succ)
    refine ⟨hle, Fin.antitone_iff_succ_le.mpr fun j ↦ ?_⟩
    have hj_le := hle j.succ; have hf_le := hf j.castSucc_le_succ; rw [suffixCard_castSucc]
    by_cases hj : j.castSucc ∈ S
    · rw [ite_eq_left hj]; have : f j.succ + 1 ≤ f j.castSucc := hstep j.castSucc j.succ.isLt hj
      omega
    · rw [ite_eq_right hj, add_zero]; omega

private lemma sum_suffixCard {n : ℕ} (S : Finset (Fin n)) :
    (∑ i : Fin n, suffixCard S i) = ∑ r ∈ S, ((r : ℕ) + 1) := by
  calc
    (∑ i : Fin n, (S.filter fun r ↦ i ≤ r).card)
      = ∑ r ∈ S, ∑ i : Fin n, if i ≤ r then 1 else 0 := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ r ∈ S, (Finset.Iic r).card := Finset.sum_congr rfl fun r _ ↦ by
          rw [← Finset.card_filter]; congr 1; ext i; simp
    _ = ∑ r ∈ S, ((r : ℕ) + 1) := by simp [Fin.card_Iic]

private lemma not_mem_of_suffixCard_eq {n : ℕ} {S : Finset (Fin n)} {j₁ j₂ : Fin n}
    (hle : j₁ ≤ j₂) (heq : suffixCard S j₁ = suffixCard S j₂) {r : Fin n}
    (hr1 : j₁ ≤ r) (hr2 : r < j₂) : r ∉ S := fun hrS ↦ by
  have hsub : S.filter (fun x ↦ j₂ ≤ x) ⊆ S.filter (fun x ↦ j₁ ≤ x) := fun _ hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hle.trans (Finset.mem_filter.mp hx).2⟩
  have hfeq := Finset.eq_of_subset_of_card_le hsub heq.le
  have hmem : r ∈ S.filter (fun x ↦ j₁ ≤ x) := Finset.mem_filter.mpr ⟨hrS, hr1⟩
  rw [← hfeq, Finset.mem_filter] at hmem; exact not_le.mpr hr2 hmem.2

private lemma perm_le_of_suffixCard_descentSet_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    {j₁ j₂ : Fin n} (hle : j₁ ≤ j₂)
    (heq : suffixCard σ.descentSet j₁ = suffixCard σ.descentSet j₂) : σ j₁ ≤ σ j₂ := by
  rcases n with _ | m
  · exact j₁.elim0
  · suffices ∀ k : Fin (m + 1), j₁ ≤ k →
        (∀ r : Fin (m + 1), j₁ ≤ r → r < k → r ∉ σ.descentSet) → σ j₁ ≤ σ k from
      this j₂ hle fun _ ↦ not_mem_of_suffixCard_eq hle heq
    intro k; refine Fin.induction (fun hle0 _ ↦ ?_) (fun r ih hle_succ hno ↦ ?_) k
    · obtain rfl : j₁ = 0 := Fin.le_zero_iff.mp hle0; exact le_rfl
    · rcases eq_or_lt_of_le hle_succ with rfl | hlt
      · exact le_rfl
      · have hjr : j₁ ≤ r.castSucc := Fin.le_castSucc_iff.mpr hlt
        have hnot := hno r.castSucc hjr r.castSucc_lt_succ
        rw [Equiv.Perm.castSucc_mem_descentSet_iff, not_lt] at hnot
        exact (ih hjr fun x hx1 hx2 ↦ hno x hx1 (hx2.trans r.castSucc_lt_succ)).trans hnot

private lemma perm_gt_of_suffixCard_ascentSet_eq {n : ℕ} (τ : Equiv.Perm (Fin n))
    {j₁ j₂ : Fin n} (hlt : j₁ < j₂)
    (heq : suffixCard τ.ascentSet j₁ = suffixCard τ.ascentSet j₂) : τ j₂ < τ j₁ := by
  rcases n with _ | m
  · exact j₁.elim0
  · suffices ∀ k : Fin (m + 1), j₁ < k →
        (∀ r : Fin (m + 1), j₁ ≤ r → r < k → r ∉ τ.ascentSet) → τ k < τ j₁ from
      this j₂ hlt fun _ ↦ not_mem_of_suffixCard_eq hlt.le heq
    intro k; refine Fin.induction (fun hlt0 _ ↦ absurd hlt0 (Fin.not_lt_zero j₁))
      (fun r ih hlt_succ hno ↦ ?_) k
    have hjr : j₁ ≤ r.castSucc := Fin.le_castSucc_iff.mpr hlt_succ
    have hnot := hno r.castSucc hjr r.castSucc_lt_succ
    rw [Equiv.Perm.castSucc_mem_ascentSet_iff, not_lt] at hnot
    have hdesc : τ r.succ < τ r.castSucc :=
      lt_of_le_of_ne hnot fun he ↦ r.castSucc_lt_succ.ne (τ.injective he).symm
    rcases eq_or_lt_of_le hjr with rfl | hlt'
    · exact hdesc
    · exact hdesc.trans (ih hlt' fun x hx1 hx2 ↦ hno x hx1 (hx2.trans r.castSucc_lt_succ))

private lemma sum_reconstruct_weight {n : ℕ} (π : Equiv.Perm (Fin n))
    (S₁ S₂ : Finset (Fin n)) (u w : Fin n → ℕ) :
    bipartiteWeight (fun i : Fin n ↦
      (u i + 1 + (S₁.filter fun r ↦ i ≤ r).card,
        w (π i) + (S₂.filter fun r ↦ π i ≤ r).card)) =
      n + (∑ r ∈ S₁, ((r : ℕ) + 1)) + (∑ r ∈ S₂, ((r : ℕ) + 1)) +
        (∑ i : Fin n, u i) + (∑ j : Fin n, w j) := by
  rw [bipartiteWeight_def, Finset.sum_add_distrib]
  change (∑ i : Fin n, (u i + 1 + suffixCard S₁ i)) +
      (∑ i : Fin n, (w (π i) + suffixCard S₂ (π i))) = _
  rw [Equiv.sum_comp π (fun j ↦ w j + suffixCard S₂ j), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_suffixCard, sum_suffixCard]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega

end SuffixToolkit

section WeakStandardisation

private lemma weak_fst_antitone {n : ℕ} {p : Fin n → ℕ × ℕ} (hp : IsWeakBipartiteTuple n p) :
    Antitone fun i ↦ (p i).1 := fun _ _ hij ↦ Prod.Lex.monotone_fst _ _ (hp.2 hij)

private lemma weak_u_prop {n : ℕ} {p : Fin n → ℕ × ℕ} (hp : IsWeakBipartiteTuple n p) :
    let σ := Tuple.sortDesc (Prod.snd ∘ p)
    (∀ i : Fin n, 1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card ≤ (p i).1) ∧
      Antitone (fun i ↦ (p i).1 - (1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card)) := by
  let σ := Tuple.sortDesc (Prod.snd ∘ p)
  have hf_anti : Antitone (fun i ↦ (p i).1 - 1) := fun _ _ hij ↦
    Nat.sub_le_sub_right (weak_fst_antitone hp hij) 1
  have hres := le_and_antitone_sub_suffixCard (f := fun i ↦ (p i).1 - 1)
    (S := (σ⁻¹).descentSet) hf_anti
    (fun r hr ↦ ((Equiv.Perm.mem_descentSet_iff _ _).mp hr).1) ?_
  · refine ⟨fun i ↦ ?_, ?_⟩
    · have := hp.1 i; have hi := hres.1 i; dsimp only [suffixCard, σ] at hi ⊢; omega
    · convert hres.2 using 1; ext i; dsimp only [suffixCard, σ]; omega
  · intro i hi hmem; set i' : Fin n := ⟨(i : ℕ) + 1, hi⟩
    have hinv_lt : σ⁻¹ i' < σ⁻¹ i := ((Equiv.Perm.mem_descentSet_iff _ _).mp hmem).2
    have hcancel : ∀ x, σ (σ⁻¹ x) = x := σ.apply_symm_apply
    have hb_le : (p i).2 ≤ (p i').2 := by
      have h := Tuple.antitone_sortDesc (Prod.snd ∘ p) hinv_lt.le
      simpa only [Function.comp_apply, show Tuple.sortDesc (Prod.snd ∘ p) = σ from rfl, hcancel]
        using h
    have hb_ne : (p i).2 ≠ (p i').2 := fun heq ↦ by
      have hstab := Tuple.isStable_sortDesc (Prod.snd ∘ p) hinv_lt.le
        (by simpa only [Function.comp_apply, show Tuple.sortDesc (Prod.snd ∘ p) = σ from rfl,
              hcancel] using heq.symm)
      rw [show Tuple.sortDesc (Prod.snd ∘ p) = σ from rfl, hcancel, hcancel] at hstab
      exact not_le.mpr (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)) : i < i') hstab
    have hlex := (Prod.Lex.toLex_le_toLex.mp
      (hp.2 (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)) : i < i').le))
    rcases hlex with _ | ⟨_, hb_ge⟩
    · have := hp.1 i; have := hp.1 i'; omega
    · exact absurd (lt_of_le_of_ne hb_le hb_ne) (not_lt.mpr hb_ge)

private lemma weak_w_prop {n : ℕ} (p : Fin n → ℕ × ℕ) :
    let σ := Tuple.sortDesc (Prod.snd ∘ p)
    (∀ j : Fin n, (σ.descentSet.filter fun r ↦ j ≤ r).card ≤ (p (σ j)).2) ∧
      Antitone (fun j ↦ (p (σ j)).2 - (σ.descentSet.filter fun r ↦ j ≤ r).card) := by
  set σ := Tuple.sortDesc (Prod.snd ∘ p)
  exact le_and_antitone_sub_suffixCard (f := fun j ↦ (p (σ j)).2) (S := σ.descentSet)
    (Tuple.antitone_sortDesc (Prod.snd ∘ p))
    (fun r hr ↦ ((Equiv.Perm.mem_descentSet_iff _ _).mp hr).1) fun j hj hmem ↦ by
      set j' : Fin n := ⟨(j : ℕ) + 1, hj⟩
      have hσ_lt : σ j' < σ j := ((Equiv.Perm.mem_descentSet_iff _ _).mp hmem).2
      have hj_le : j ≤ j' := (Fin.lt_def.mpr (Nat.lt_succ_self (j : ℕ)) : j < j').le
      have hb_le : (p (σ j')).2 ≤ (p (σ j)).2 :=
        Tuple.antitone_sortDesc (Prod.snd ∘ p) hj_le
      have hb_ne : (p (σ j)).2 ≠ (p (σ j')).2 := fun heq ↦
        not_le.mpr hσ_lt (Tuple.isStable_sortDesc (Prod.snd ∘ p) hj_le heq)
      omega

private lemma isWeakBipartiteTuple_reconstruct {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u w : Fin n → ℕ} (hu : Antitone u) (hw : Antitone w) :
    IsWeakBipartiteTuple n (fun i ↦
      (u i + 1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card,
        w (σ⁻¹ i) + (σ.descentSet.filter fun r ↦ σ⁻¹ i ≤ r).card)) := by
  refine ⟨fun i ↦ by dsimp only; omega, ?_⟩
  rcases n with _ | m
  · exact fun i ↦ i.elim0
  · refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, Prod.Lex.toLex_le_toLex]
    have hu_le := hu i.castSucc_le_succ
    have hsc := suffixCard_castSucc (σ⁻¹).descentSet i; dsimp only [suffixCard] at hsc; rw [hsc]
    by_cases hmem : i.castSucc ∈ (σ⁻¹).descentSet
    · rw [ite_eq_left hmem]; left; omega
    · rw [ite_eq_right hmem, add_zero]
      rcases lt_or_eq_of_le hu_le with _ | _
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        have hasc : i.castSucc ∈ (σ⁻¹).ascentSet := by
          rw [Equiv.Perm.mem_ascentSet_iff,
            Equiv.Perm.isAscentAt_iff_not_isDescentAt _ i.succ.isLt]
          rwa [← Equiv.Perm.mem_descentSet_iff]
        rw [Equiv.Perm.castSucc_mem_ascentSet_iff] at hasc
        exact add_le_add (hw hasc.le) (suffixCard_antitone σ.descentSet hasc.le)

private lemma sortDesc_snd_weakReconstruct {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u w : Fin n → ℕ} (hw : Antitone w) :
    Tuple.sortDesc (Prod.snd ∘ fun i ↦
      (u i + 1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card,
        w (σ⁻¹ i) + (σ.descentSet.filter fun r ↦ σ⁻¹ i ≤ r).card)) = σ := by
  symm; rw [Tuple.eq_sortDesc_iff]
  have hcomp : (Prod.snd ∘ fun i ↦
      (u i + 1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card,
        w (σ⁻¹ i) + (σ.descentSet.filter fun r ↦ σ⁻¹ i ≤ r).card)) ∘ σ =
      fun j ↦ w j + suffixCard σ.descentSet j := by ext j; simp [suffixCard]
  refine ⟨hcomp ▸ fun _ _ hj ↦ add_le_add (hw hj) (suffixCard_antitone σ.descentSet hj),
    fun j₁ j₂ hj heq ↦ ?_⟩
  have heq' : w j₁ + suffixCard σ.descentSet j₁ = w j₂ + suffixCard σ.descentSet j₂ := by
    simpa [suffixCard] using heq
  have := hw hj; have := suffixCard_antitone σ.descentSet hj
  exact perm_le_of_suffixCard_descentSet_eq σ hj (by omega)

/-- Explicit Garsia–Gessel standardisation equivalence for weak bipartite $n$-tuples via
`Tuple.sortDesc` and suffix descent subtraction. -/
def weakBipartiteStandardEquiv (n : ℕ) :
    {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p} ≃
      Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w} where
  toFun p :=
    let σ := Tuple.sortDesc (Prod.snd ∘ p.val)
    (σ,
      ⟨fun i ↦ (p.val i).1 - (1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card),
        by exact (weak_u_prop p.property).2⟩,
      ⟨fun j ↦ (p.val (σ j)).2 - (σ.descentSet.filter fun r ↦ j ≤ r).card,
        by exact (weak_w_prop p.val).2⟩)
  invFun x :=
    ⟨fun i ↦ (x.2.1.val i + 1 + ((x.1⁻¹).descentSet.filter fun r ↦ i ≤ r).card,
        x.2.2.val (x.1⁻¹ i) + (x.1.descentSet.filter fun r ↦ x.1⁻¹ i ≤ r).card),
      by exact isWeakBipartiteTuple_reconstruct x.1 x.2.1.property x.2.2.property⟩
  left_inv p := by
    refine Subtype.ext (funext fun i ↦ Prod.ext ?_ ?_)
    · dsimp only; have := (weak_u_prop p.property).1 i; omega
    · dsimp only; let σ := Tuple.sortDesc (Prod.snd ∘ p.val)
      have hw := (weak_w_prop p.val).1 (σ⁻¹ i); have hc : σ (σ⁻¹ i) = i := by simp
      dsimp only [σ] at hw hc; rw [hc] at hw ⊢; omega
  right_inv x := by
    rcases x with ⟨σ, ⟨u, hu⟩, ⟨w, hw⟩⟩
    have hσ := sortDesc_snd_weakReconstruct σ (u := u) hw
    have hc (j : Fin n) : σ⁻¹ (σ j) = j := by simp
    refine Prod.ext hσ (Prod.ext (Subtype.ext (funext fun i ↦ ?_))
      (Subtype.ext (funext fun j ↦ ?_)))
    · dsimp only; rw [hσ]; omega
    · dsimp only; rw [hσ, hc]; omega

@[simp, grind =] theorem weakBipartiteStandardEquiv_apply_fst (n : ℕ)
    (p : {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p}) :
    (weakBipartiteStandardEquiv n p).1 = Tuple.sortDesc (Prod.snd ∘ p.val) := rfl

@[simp, grind =] theorem weakBipartiteStandardEquiv_symm_apply_fst (n : ℕ)
    (x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w})
    (i : Fin n) :
    (((weakBipartiteStandardEquiv n).symm x).val i).1 =
      x.2.1.val i + 1 + ((x.1⁻¹).descentSet.filter fun r ↦ i ≤ r).card := rfl

@[simp, grind =] theorem weakBipartiteStandardEquiv_symm_apply_snd (n : ℕ)
    (x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w})
    (i : Fin n) :
    (((weakBipartiteStandardEquiv n).symm x).val i).2 =
      x.2.2.val (x.1⁻¹ i) + (x.1.descentSet.filter fun r ↦ x.1⁻¹ i ≤ r).card := rfl

/-- Weight decomposition under `weakBipartiteStandardEquiv.symm`. -/
theorem bipartiteWeight_weakBipartiteStandardEquiv_symm (n : ℕ)
    (x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w}) :
    bipartiteWeight ((weakBipartiteStandardEquiv n).symm x).val =
      n + x.1.majorIndex + (x.1⁻¹).majorIndex +
        (∑ i : Fin n, x.2.1.val i) + (∑ j : Fin n, x.2.2.val j) := by
  rcases x with ⟨σ, ⟨u, hu⟩, ⟨w, hw⟩⟩
  have h := sum_reconstruct_weight (σ⁻¹) (σ⁻¹).descentSet σ.descentSet u w
  rw [← Equiv.Perm.majorIndex_def, ← Equiv.Perm.majorIndex_def] at h
  change bipartiteWeight (fun i : Fin n ↦
    (u i + 1 + ((σ⁻¹).descentSet.filter fun r ↦ i ≤ r).card,
      w (σ⁻¹ i) + (σ.descentSet.filter fun r ↦ σ⁻¹ i ≤ r).card)) = _
  rw [h]; dsimp only; omega

/-- Exact Garsia–Gessel weight identity for weak bipartite $n$-tuples. -/
theorem bipartiteWeight_eq_of_weakBipartiteStandardEquiv (n : ℕ)
    (p : {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p}) :
    bipartiteWeight p.val =
      n + (weakBipartiteStandardEquiv n p).1.majorIndex +
        ((weakBipartiteStandardEquiv n p).1⁻¹).majorIndex +
        (∑ i : Fin n, (weakBipartiteStandardEquiv n p).2.1.val i) +
        (∑ j : Fin n, (weakBipartiteStandardEquiv n p).2.2.val j) := by
  have h := bipartiteWeight_weakBipartiteStandardEquiv_symm n (weakBipartiteStandardEquiv n p)
  rwa [Equiv.symm_apply_apply] at h

end WeakStandardisation

section StrictStandardisation

private lemma strict_u_prop {n : ℕ} {p : Fin n → ℕ × ℕ} (hp : IsStrictBipartiteTuple n p) :
    let σ := (Tuple.sort (Prod.snd ∘ p) * Fin.revPerm)⁻¹
    (∀ i : Fin n, 1 + (σ.descentSet.filter fun r ↦ i ≤ r).card ≤ (p i).1) ∧
      Antitone (fun i ↦ (p i).1 - (1 + (σ.descentSet.filter fun r ↦ i ≤ r).card)) := by
  let τ := Tuple.sort (Prod.snd ∘ p) * Fin.revPerm; let σ := τ⁻¹
  have hf_anti : Antitone (fun i ↦ (p i).1 - 1) := fun _ _ hij ↦
    Nat.sub_le_sub_right (weak_fst_antitone hp.isWeakBipartiteTuple hij) 1
  have hres := le_and_antitone_sub_suffixCard (f := fun i ↦ (p i).1 - 1)
    (S := σ.descentSet) hf_anti
    (fun r hr ↦ ((Equiv.Perm.mem_descentSet_iff _ _).mp hr).1) ?_
  · refine ⟨fun i ↦ ?_, ?_⟩
    · have := hp.1 i; have hi := hres.1 i; dsimp only [suffixCard, σ, τ] at hi ⊢; omega
    · convert hres.2 using 1; ext i; dsimp only [suffixCard, σ, τ]; omega
  · intro i hi hmem; set i' : Fin n := ⟨(i : ℕ) + 1, hi⟩
    have hσ_lt : σ i' < σ i := ((Equiv.Perm.mem_descentSet_iff _ _).mp hmem).2
    have hb_anti : Antitone ((Prod.snd ∘ p) ∘ τ) :=
      (Tuple.monotone_sort (Prod.snd ∘ p)).comp_antitone Fin.rev_anti
    have hcancel : ∀ x, τ (σ x) = x := τ.apply_symm_apply
    have hb_le : (p i).2 ≤ (p i').2 := by
      have h := hb_anti hσ_lt.le; simpa only [Function.comp_apply, hcancel] using h
    have hlex := Prod.Lex.toLex_lt_toLex.mp
      (hp.2 (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)) : i < i'))
    rcases hlex with _ | ⟨_, hb_lt⟩
    · have := hp.1 i; have := hp.1 i'; omega
    · exact absurd hb_lt (not_lt.mpr hb_le)

private lemma strict_w_prop {n : ℕ} (p : Fin n → ℕ × ℕ) :
    let τ := Tuple.sort (Prod.snd ∘ p) * Fin.revPerm
    (∀ j : Fin n, (τ.ascentSet.filter fun r ↦ j ≤ r).card ≤ (p (τ j)).2) ∧
      Antitone (fun j ↦ (p (τ j)).2 - (τ.ascentSet.filter fun r ↦ j ≤ r).card) := by
  let τ := Tuple.sort (Prod.snd ∘ p) * Fin.revPerm
  exact le_and_antitone_sub_suffixCard (f := fun j ↦ (p (τ j)).2) (S := τ.ascentSet)
    ((Tuple.monotone_sort (Prod.snd ∘ p)).comp_antitone Fin.rev_anti)
    (fun r hr ↦ ((Equiv.Perm.mem_ascentSet_iff _ _).mp hr).1) fun j hj hmem ↦ by
      set j' : Fin n := ⟨(j : ℕ) + 1, hj⟩
      have hτ_lt : τ j < τ j' := ((Equiv.Perm.mem_ascentSet_iff _ _).mp hmem).2
      have hj_lt : j < j' := Fin.lt_def.mpr (Nat.lt_succ_self (j : ℕ))
      have hb_le : (p (τ j')).2 ≤ (p (τ j)).2 :=
        ((Tuple.monotone_sort (Prod.snd ∘ p)).comp_antitone Fin.rev_anti) hj_lt.le
      have hb_ne : (p (τ j)).2 ≠ (p (τ j')).2 := fun heq ↦ by
        have hstab := Tuple.isStable_sort (Prod.snd ∘ p) (Fin.rev_anti hj_lt.le)
          (by simpa [Function.comp_apply, τ] using heq.symm)
        exact not_le.mpr hτ_lt (by simpa [τ] using hstab)
      omega

private lemma isStrictBipartiteTuple_reconstruct {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u w : Fin n → ℕ} (hu : Antitone u) (hw : Antitone w) :
    IsStrictBipartiteTuple n (fun i ↦
      (u i + 1 + (σ.descentSet.filter fun r ↦ i ≤ r).card,
        w (σ i) + ((σ⁻¹).ascentSet.filter fun r ↦ σ i ≤ r).card)) := by
  refine ⟨fun i ↦ by dsimp only; omega, ?_⟩
  rcases n with _ | m
  · exact fun i ↦ i.elim0
  · refine Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, Prod.Lex.toLex_lt_toLex]
    have hu_le := hu i.castSucc_le_succ
    have hsc := suffixCard_castSucc σ.descentSet i; dsimp only [suffixCard] at hsc; rw [hsc]
    by_cases hmem : i.castSucc ∈ σ.descentSet
    · rw [ite_eq_left hmem]; left; omega
    · rw [ite_eq_right hmem, add_zero]
      rcases lt_or_eq_of_le hu_le with _ | _
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        have hasc : i.castSucc ∈ σ.ascentSet := by
          rw [Equiv.Perm.mem_ascentSet_iff,
            Equiv.Perm.isAscentAt_iff_not_isDescentAt _ i.succ.isLt]
          rwa [← Equiv.Perm.mem_descentSet_iff]
        rw [Equiv.Perm.castSucc_mem_ascentSet_iff] at hasc
        have hb_le := add_le_add (hw hasc.le) (suffixCard_antitone (σ⁻¹).ascentSet hasc.le)
        refine lt_of_le_of_ne hb_le fun heq ↦ ?_
        have h1 := hw hasc.le; have h2 := suffixCard_antitone (σ⁻¹).ascentSet hasc.le
        have hgt := perm_gt_of_suffixCard_ascentSet_eq (σ⁻¹) hasc
          (by dsimp only [suffixCard] at h2 heq ⊢; omega)
        have hc (k : Fin (m + 1)) : σ⁻¹ (σ k) = k := by simp
        rw [hc, hc] at hgt; exact lt_asymm i.castSucc_lt_succ hgt

private lemma sort_antiStable_snd_strictReconstruct {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u w : Fin n → ℕ} (hw : Antitone w) :
    (Tuple.sort (Prod.snd ∘ fun i ↦
      (u i + 1 + (σ.descentSet.filter fun r ↦ i ≤ r).card,
        w (σ i) + ((σ⁻¹).ascentSet.filter fun r ↦ σ i ≤ r).card)) * Fin.revPerm)⁻¹ = σ := by
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext k; simp
  suffices Tuple.sort (Prod.snd ∘ fun i ↦
      (u i + 1 + (σ.descentSet.filter fun r ↦ i ≤ r).card,
        w (σ i) + ((σ⁻¹).ascentSet.filter fun r ↦ σ i ≤ r).card)) = σ⁻¹ * Fin.revPerm by
    rw [this, mul_assoc, hrev_inv, mul_one, inv_inv]
  symm; rw [Tuple.eq_sort_iff]
  have hcomp :
      (Prod.snd ∘ fun i ↦
        (u i + 1 + (σ.descentSet.filter fun r ↦ i ≤ r).card,
          w (σ i) + ((σ⁻¹).ascentSet.filter fun r ↦ σ i ≤ r).card)) ∘
        (σ⁻¹ * Fin.revPerm : Equiv.Perm (Fin n)) =
      fun k ↦ w k.rev + suffixCard (σ⁻¹).ascentSet k.rev := by ext k; simp [suffixCard]
  refine ⟨hcomp ▸ fun _ _ hk ↦
      add_le_add (hw (Fin.rev_anti hk)) (suffixCard_antitone (σ⁻¹).ascentSet (Fin.rev_anti hk)),
    fun k₁ k₂ hk heq ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · have hrev_lt : k₂.rev < k₁.rev := Fin.rev_lt_rev.mpr hlt
    have heq' : w k₂.rev + suffixCard (σ⁻¹).ascentSet k₂.rev =
        w k₁.rev + suffixCard (σ⁻¹).ascentSet k₁.rev := by simpa [suffixCard] using heq.symm
    have := hw hrev_lt.le; have := suffixCard_antitone (σ⁻¹).ascentSet hrev_lt.le
    exact (perm_gt_of_suffixCard_ascentSet_eq (σ⁻¹) hrev_lt (by omega)).le

/-- Explicit Garsia–Gessel standardisation equivalence for strict bipartite $n$-tuples via
anti-stable descending sort `τ := Tuple.sort (Prod.snd ∘ p) * Fin.revPerm` (`σ := τ⁻¹`). -/
def strictBipartiteStandardEquiv (n : ℕ) :
    {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p} ≃
      Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w} where
  toFun p :=
    let τ := Tuple.sort (Prod.snd ∘ p.val) * Fin.revPerm; let σ := τ⁻¹
    (σ,
      ⟨fun i ↦ (p.val i).1 - (1 + (σ.descentSet.filter fun r ↦ i ≤ r).card),
        by exact (strict_u_prop p.property).2⟩,
      ⟨fun j ↦ (p.val (τ j)).2 - (τ.ascentSet.filter fun r ↦ j ≤ r).card,
        by exact (strict_w_prop p.val).2⟩)
  invFun x :=
    ⟨fun i ↦ (x.2.1.val i + 1 + (x.1.descentSet.filter fun r ↦ i ≤ r).card,
        x.2.2.val (x.1 i) + ((x.1⁻¹).ascentSet.filter fun r ↦ x.1 i ≤ r).card),
      by exact isStrictBipartiteTuple_reconstruct x.1 x.2.1.property x.2.2.property⟩
  left_inv p := by
    refine Subtype.ext (funext fun i ↦ Prod.ext ?_ ?_)
    · dsimp only; have := (strict_u_prop p.property).1 i; omega
    · dsimp only; let τ := Tuple.sort (Prod.snd ∘ p.val) * Fin.revPerm
      have hw := (strict_w_prop p.val).1 (τ⁻¹ i); have hc : τ (τ⁻¹ i) = i := by simp
      dsimp only [τ] at hw hc; rw [inv_inv, hc]; rw [hc] at hw; omega
  right_inv x := by
    rcases x with ⟨σ, ⟨u, hu⟩, ⟨w, hw⟩⟩
    have hσ := sort_antiStable_snd_strictReconstruct σ (u := u) hw
    have hτ := inv_eq_iff_eq_inv.mp hσ; have hc (j : Fin n) : σ (σ⁻¹ j) = j := by simp
    refine Prod.ext hσ (Prod.ext (Subtype.ext (funext fun i ↦ ?_))
      (Subtype.ext (funext fun j ↦ ?_)))
    · dsimp only; rw [hσ]; omega
    · dsimp only; rw [hτ, hc]; omega

@[simp, grind =] theorem strictBipartiteStandardEquiv_apply_fst (n : ℕ)
    (p : {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p}) :
    (strictBipartiteStandardEquiv n p).1 = (Tuple.sort (Prod.snd ∘ p.val) * Fin.revPerm)⁻¹ := rfl

@[simp, grind =] theorem strictBipartiteStandardEquiv_symm_apply_fst (n : ℕ)
    (x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w})
    (i : Fin n) :
    (((strictBipartiteStandardEquiv n).symm x).val i).1 =
      x.2.1.val i + 1 + (x.1.descentSet.filter fun r ↦ i ≤ r).card := rfl

@[simp, grind =] theorem strictBipartiteStandardEquiv_symm_apply_snd (n : ℕ)
    (x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w})
    (i : Fin n) :
    (((strictBipartiteStandardEquiv n).symm x).val i).2 =
      x.2.2.val (x.1 i) + ((x.1⁻¹).ascentSet.filter fun r ↦ x.1 i ≤ r).card := rfl

/-- Weight decomposition under `strictBipartiteStandardEquiv.symm`. -/
theorem bipartiteWeight_strictBipartiteStandardEquiv_symm (n : ℕ)
    (x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w}) :
    bipartiteWeight ((strictBipartiteStandardEquiv n).symm x).val =
      n + x.1.majorIndex + (x.1⁻¹).ascentIndexSum +
        (∑ i : Fin n, x.2.1.val i) + (∑ j : Fin n, x.2.2.val j) := by
  rcases x with ⟨σ, ⟨u, hu⟩, ⟨w, hw⟩⟩
  have h := sum_reconstruct_weight σ σ.descentSet (σ⁻¹).ascentSet u w
  rw [← Equiv.Perm.majorIndex_def, ← Equiv.Perm.ascentIndexSum_def] at h
  exact h

/-- Exact Garsia–Gessel weight identity for strict bipartite $n$-tuples. -/
theorem bipartiteWeight_eq_of_strictBipartiteStandardEquiv (n : ℕ)
    (p : {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p}) :
    bipartiteWeight p.val =
      n + (strictBipartiteStandardEquiv n p).1.majorIndex +
        ((strictBipartiteStandardEquiv n p).1⁻¹).ascentIndexSum +
        (∑ i : Fin n, (strictBipartiteStandardEquiv n p).2.1.val i) +
        (∑ j : Fin n, (strictBipartiteStandardEquiv n p).2.2.val j) := by
  have h := bipartiteWeight_strictBipartiteStandardEquiv_symm n (strictBipartiteStandardEquiv n p)
  rwa [Equiv.symm_apply_apply] at h

end StrictStandardisation

section AntitoneSeriesAndNumerator

/-- Consecutive-difference bijection between antitone $n$-tuples $u : \mathrm{Fin}\ n \to
\mathbb{N}$ and unconstrained $n$-tuples $d : \mathrm{Fin}\ n \to \mathbb{N}$. -/
def antitoneTupleDiffEquiv (n : ℕ) : {u : Fin n → ℕ // Antitone u} ≃ (Fin n → ℕ) where
  toFun u k := if hk : (k : ℕ) + 1 < n then u.val k - u.val ⟨(k : ℕ) + 1, hk⟩ else u.val k
  invFun d :=
    ⟨fun i ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k), d k,
      fun _ _ hij ↦ Finset.sum_le_sum_of_subset fun _ hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hk).2⟩⟩
  left_inv u := by
    refine Subtype.ext (funext fun i ↦ ?_)
    rcases n with _ | m
    · exact i.elim0
    · induction i using Fin.reverseInduction with
      | last =>
        have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦ Fin.last m ≤ k) = {Fin.last m} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ le_antisymm (Fin.le_last k) h, fun h ↦ h ▸ le_rfl⟩
        dsimp only; rw [hfilt, Finset.sum_singleton, dite_eq_right (by simp)]
      | cast j ih =>
        have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦ j.castSucc ≤ k) =
            insert j.castSucc (Finset.univ.filter fun k : Fin (m + 1) ↦ j.succ ≤ k) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h ↦ (eq_or_lt_of_le h).elim (Or.inl ∘ Eq.symm)
              (Or.inr ∘ Fin.castSucc_lt_iff_succ_le.mp),
            fun h ↦ h.elim (fun he ↦ he ▸ le_rfl) (j.castSucc_le_succ.trans ·)⟩
        have hlt : (j.castSucc : ℕ) + 1 < m + 1 := by simp
        dsimp only at ih ⊢
        rw [hfilt, Finset.sum_insert (by simp [not_le.mpr j.castSucc_lt_succ]), ih,
          dite_eq_left hlt, show (⟨(j.castSucc : ℕ) + 1, hlt⟩ : Fin (m + 1)) = j.succ by ext; simp]
        exact Nat.sub_add_cancel (u.property j.castSucc_le_succ)
  right_inv d := funext fun k ↦ by
    dsimp only
    by_cases hk : (k : ℕ) + 1 < n
    · rw [dite_eq_left hk]; set k' : Fin n := ⟨(k : ℕ) + 1, hk⟩
      have hfilt : (Finset.univ.filter fun x : Fin n ↦ k ≤ x) =
          insert k (Finset.univ.filter fun x : Fin n ↦ k' ≤ x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, k']
        omega
      rw [hfilt, Finset.sum_insert (by simp [Fin.le_def, k']), Nat.add_sub_cancel]
    · rw [dite_eq_right hk]
      have hfilt : (Finset.univ.filter fun x : Fin n ↦ k ≤ x) = {k} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def]
        exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
      rw [hfilt, Finset.sum_singleton]

@[simp, grind =] theorem antitoneTupleDiffEquiv_symm_apply (n : ℕ) (d : Fin n → ℕ) (i : Fin n) :
    ((antitoneTupleDiffEquiv n).symm d).val i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k), d k := rfl

/-- Sum-weight identity under `antitoneTupleDiffEquiv.symm`:
$\sum_{i : \mathrm{Fin}\ n} u_i = \sum_{k : \mathrm{Fin}\ n} (k + 1) d_k$. -/
theorem sum_antitoneTupleDiffEquiv_symm (n : ℕ) (d : Fin n → ℕ) :
    (∑ i : Fin n, ((antitoneTupleDiffEquiv n).symm d).val i) =
      ∑ k : Fin n, ((k : ℕ) + 1) * d k := by
  calc
    (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k), d k)
      = ∑ k : Fin n, ∑ i : Fin n, if i ≤ k then d k else 0 := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    _ = ∑ k : Fin n, (Finset.Iic k).card * d k := Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_filter]
          have hIic : (Finset.univ.filter fun i : Fin n ↦ i ≤ k) = Finset.Iic k := by ext i; simp
          rw [hIic, Finset.sum_const, smul_eq_mul]
    _ = ∑ k : Fin n, ((k : ℕ) + 1) * d k := by simp [Fin.card_Iic]

private def weightedTupleSum {n : ℕ} (d : Fin n → ℕ) : ℕ := ∑ k : Fin n, ((k : ℕ) + 1) * d k

private instance instFiniteWeightedTupleSum (n m : ℕ) :
    Finite {d : Fin n → ℕ // weightedTupleSum d = m} := by
  have hb : ∀ (x : {d : Fin n → ℕ // weightedTupleSum d = m}) (k : Fin n), x.val k ≤ m := fun x k ↦
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      ((Finset.single_le_sum (f := fun j : Fin n ↦ ((j : ℕ) + 1) * x.val j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans_eq x.property)
  exact Finite.of_injective
    (fun (x : {d : Fin n → ℕ // weightedTupleSum d = m}) (k : Fin n) ↦
      (⟨x.val k, Nat.lt_succ_of_le (hb x k)⟩ : Fin (m + 1)))
    fun _ _ hxy ↦ Subtype.ext (funext fun k ↦ congrArg Fin.val (congrFun hxy k))

private def antitoneSumEquivWeighted (n m : ℕ) :
    {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = m} ≃
      {d : Fin n → ℕ // weightedTupleSum d = m} where
  toFun u := ⟨antitoneTupleDiffEquiv n ⟨u.val, u.property.1⟩, by
    rw [weightedTupleSum, ← sum_antitoneTupleDiffEquiv_symm, Equiv.symm_apply_apply]; exact
        u.property.2⟩
  invFun d := ⟨((antitoneTupleDiffEquiv n).symm d.val).val,
    ((antitoneTupleDiffEquiv n).symm d.val).property,
        (sum_antitoneTupleDiffEquiv_symm n d.val).trans d.property⟩
  left_inv u := Subtype.ext <| funext fun i ↦
    congrFun (congrArg Subtype.val
        ((antitoneTupleDiffEquiv n).symm_apply_apply ⟨u.val, u.property.1⟩)) i
  right_inv d := Subtype.ext <| funext fun k ↦
    congrFun ((antitoneTupleDiffEquiv n).apply_symm_apply d.val) k

/-- Every sum fiber of antitone $n$-tuples is finite. -/
instance instFiniteAntitoneTupleSum (n m : ℕ) :
    Finite {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = m} :=
  Finite.of_equiv _ (antitoneSumEquivWeighted n m).symm

/-- Formal power series enumerating antitone $n$-tuples $u : \mathrm{Fin}\ n \to \mathbb{N}$ by
total sum $\sum_i u_i$ over a commutative ring `R`. -/
noncomputable def antitoneTupleSeries (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (Nat.card {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = m} : R)

/-- Definitional unfolding of `Combinatorics.antitoneTupleSeries`. -/
theorem antitoneTupleSeries_def (R : Type*) [CommRing R] (n : ℕ) :
    antitoneTupleSeries R n =
      PowerSeries.mk fun m ↦
        (Nat.card {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = m} : R) := rfl

@[simp, grind =] theorem coeff_antitoneTupleSeries (R : Type*) [CommRing R] (n m : ℕ) :
    PowerSeries.coeff m (antitoneTupleSeries R n) =
      (Nat.card {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = m} : R) :=
  PowerSeries.coeff_mk m _

private def weightedSnocEquiv (n m : ℕ) :
    {x : ℕ × (Fin n → ℕ) // weightedTupleSum x.2 + (n + 1) * x.1 = m} ≃
      {d : Fin (n + 1) → ℕ // weightedTupleSum d = m} :=
  (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ℕ)).subtypeEquiv fun x ↦ by
    simp only [Fin.snocEquiv_apply, weightedTupleSum, Fin.sum_univ_castSucc, Fin.val_last,
      Fin.snoc_last]
    rw [Finset.sum_congr rfl fun i _ ↦ ?_]
    simp [Fin.snoc_castSucc]

private lemma card_weightedTupleSum_zero (m : ℕ) :
    Nat.card {d : Fin 0 → ℕ // weightedTupleSum d = m} = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    exact @Nat.card_unique _ ⟨⟨Fin.elim0, rfl⟩⟩
      ⟨fun _ _ ↦ Subtype.ext (funext fun k ↦ k.elim0)⟩
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ hm
      (by simpa [weightedTupleSum] using x.property.symm)⟩)

private lemma card_weightedTupleSum_succ_lt {n m : ℕ} (hm : m < n + 1) :
    Nat.card {d : Fin (n + 1) → ℕ // weightedTupleSum d = m} =
      Nat.card {d' : Fin n → ℕ // weightedTupleSum d' = m} := by
  rw [← Nat.card_congr (weightedSnocEquiv n m)]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.2, by
        have hx := x.property
        have hc0 : x.val.1 = 0 := by
          by_contra hne
          have := Nat.le_mul_of_pos_right (n + 1) (Nat.pos_iff_ne_zero.mpr hne); omega
        rw [hc0, mul_zero, add_zero] at hx; exact hx⟩
      invFun := fun d' ↦ ⟨(0, d'.val), by dsimp only; rw [mul_zero, add_zero, d'.property]⟩
      left_inv := fun x ↦ Subtype.ext <| Prod.ext (by
        dsimp only; symm; by_contra hne; have hx := x.property
        have := Nat.le_mul_of_pos_right (n + 1) (Nat.pos_iff_ne_zero.mpr hne); omega) rfl
      right_inv := fun _ ↦ rfl }

private lemma card_weightedTupleSum_succ_ge {n m : ℕ} (hm : n + 1 ≤ m) :
    Nat.card {d : Fin (n + 1) → ℕ // weightedTupleSum d = m} =
      Nat.card {d' : Fin n → ℕ // weightedTupleSum d' = m} +
        Nat.card {d : Fin (n + 1) → ℕ // weightedTupleSum d = m - (n + 1)} := by
  have : Finite {x : ℕ × (Fin n → ℕ) // weightedTupleSum x.2 + (n + 1) * x.1 = m - (n + 1)} :=
    Finite.of_equiv _ (weightedSnocEquiv n (m - (n + 1))).symm
  rw [← Nat.card_congr (weightedSnocEquiv n m),
    ← Nat.card_congr (weightedSnocEquiv n (m - (n + 1))), ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨⟨c, d'⟩, hx⟩ ↦ match c with
        | 0 => Sum.inl ⟨d', by dsimp only at hx; omega⟩
        | c + 1 => Sum.inr ⟨(c, d'), by dsimp only at hx ⊢; rw [Nat.mul_add, mul_one] at hx; omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl d' => ⟨(0, d'.val), by dsimp only; rw [mul_zero, add_zero, d'.property]⟩
        | Sum.inr x => ⟨(x.val.1 + 1, x.val.2), by
            have hx := x.property; dsimp only at hx ⊢; rw [Nat.mul_add, mul_one]; omega⟩
      left_inv := fun ⟨⟨c, _⟩, _⟩ ↦ by cases c <;> rfl
      right_inv := fun s ↦ by rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> rfl }

private lemma one_sub_X_pow_mul_antitoneTupleSeries (R : Type*) [CommRing R] (n : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * antitoneTupleSeries R (n + 1) =
      antitoneTupleSeries R n := by
  ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  split_ifs with hm
  · simp only [coeff_antitoneTupleSeries]
    rw [Nat.card_congr (antitoneSumEquivWeighted (n + 1) m),
      Nat.card_congr (antitoneSumEquivWeighted (n + 1) (m - (n + 1))),
      Nat.card_congr (antitoneSumEquivWeighted n m),
      card_weightedTupleSum_succ_ge hm, Nat.cast_add, add_sub_cancel_right]
  · simp only [coeff_antitoneTupleSeries, sub_zero]
    rw [Nat.card_congr (antitoneSumEquivWeighted (n + 1) m),
      Nat.card_congr (antitoneSumEquivWeighted n m), card_weightedTupleSum_succ_lt (not_le.mp hm)]

/-- Denominator-cleared product identity for `antitoneTupleSeries`:
$\left(\prod_{j = 1}^n (1 - X^j)\right) \mathrm{antitoneTupleSeries}(R, n) = 1$. -/
theorem mul_antitoneTupleSeries (R : Type*) [CommRing R] (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) * antitoneTupleSeries R n = 1 := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.prod_empty, one_mul]; ext m
    rw [coeff_antitoneTupleSeries, Nat.card_congr (antitoneSumEquivWeighted 0 m),
      card_weightedTupleSum_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), mul_assoc,
      one_sub_X_pow_mul_antitoneTupleSeries, ih]

/-- Formal generating series of weak bipartite $n$-tuples by total weight over `R`. -/
noncomputable def weakBipartiteSeries (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    (Nat.card {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p ∧ bipartiteWeight p = m} : R)

/-- Definitional unfolding of `Combinatorics.weakBipartiteSeries`. -/
theorem weakBipartiteSeries_def (R : Type*) [CommRing R] (n : ℕ) :
    weakBipartiteSeries R n =
      PowerSeries.mk fun m ↦
        (Nat.card {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p ∧ bipartiteWeight p = m} : R) :=
  rfl

@[simp, grind =] theorem coeff_weakBipartiteSeries (R : Type*) [CommRing R] (n m : ℕ) :
    PowerSeries.coeff m (weakBipartiteSeries R n) =
      (Nat.card {p : Fin n → ℕ × ℕ // IsWeakBipartiteTuple n p ∧ bipartiteWeight p = m} : R) :=
  PowerSeries.coeff_mk m _

/-- Formal generating series of strict bipartite $n$-tuples by total weight over `R`. -/
noncomputable def strictBipartiteSeries (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    (Nat.card {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p ∧ bipartiteWeight p = m} : R)

/-- Definitional unfolding of `Combinatorics.strictBipartiteSeries`. -/
theorem strictBipartiteSeries_def (R : Type*) [CommRing R] (n : ℕ) :
    strictBipartiteSeries R n =
      PowerSeries.mk fun m ↦
        (Nat.card
          {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p ∧ bipartiteWeight p = m} : R) := rfl

@[simp, grind =] theorem coeff_strictBipartiteSeries (R : Type*) [CommRing R] (n m : ℕ) :
    PowerSeries.coeff m (strictBipartiteSeries R n) =
      (Nat.card {p : Fin n → ℕ × ℕ // IsStrictBipartiteTuple n p ∧ bipartiteWeight p = m} : R) :=
  PowerSeries.coeff_mk m _

private abbrev AntitonePairSum (n r : ℕ) :=
  {uw : {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w} //
    (∑ i : Fin n, uw.1.val i) + (∑ j : Fin n, uw.2.val j) = r}

private def antitonePairSumEquivSigma (n r : ℕ) :
    AntitonePairSum n r ≃
      Σ kl : Finset.antidiagonal r,
        {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = kl.val.1} ×
          {w : Fin n → ℕ // Antitone w ∧ (∑ j : Fin n, w j) = kl.val.2} where
  toFun x :=
    ⟨⟨(∑ i : Fin n, x.val.1.val i, ∑ j : Fin n, x.val.2.val j), Finset.mem_antidiagonal.mpr
        x.property⟩,
      ⟨x.val.1.val, x.val.1.property, rfl⟩, ⟨x.val.2.val, x.val.2.property, rfl⟩⟩
  invFun y := ⟨(⟨y.2.1.val, y.2.1.property.1⟩, ⟨y.2.2.val, y.2.2.property.1⟩), by
    dsimp only; rw [y.2.1.property.2, y.2.2.property.2]; exact Finset.mem_antidiagonal.mp
        y.1.property⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, hk⟩, ⟨_, _, hl⟩⟩ ↦ by
    dsimp only at hk hl; subst hk hl; rfl

private instance instFiniteAntitonePairSum (n r : ℕ) : Finite (AntitonePairSum n r) :=
  Finite.of_equiv _ (antitonePairSumEquivSigma n r).symm

private lemma coeff_antitoneTupleSeries_sq (R : Type*) [CommRing R] (n r : ℕ) :
    PowerSeries.coeff r (antitoneTupleSeries R n ^ 2) = (Nat.card (AntitonePairSum n r) : R) := by
  rw [sq, PowerSeries.coeff_mul, Nat.card_congr (antitonePairSumEquivSigma n r), Nat.card_sigma]
  simp_rw [Nat.card_prod, coeff_antitoneTupleSeries]; push_cast
  exact (Finset.sum_coe_sort (Finset.antidiagonal r)
    (fun kl ↦ (Nat.card {u : Fin n → ℕ // Antitone u ∧ (∑ i : Fin n, u i) = kl.1} : R) *
      (Nat.card {w : Fin n → ℕ // Antitone w ∧ (∑ j : Fin n, w j) = kl.2} : R))).symm

private lemma mul_standardTripleSeries (R : Type*) [CommRing R] {n : ℕ}
    {P : (Fin n → ℕ × ℕ) → Prop} (f : Equiv.Perm (Fin n) → ℕ)
    (e : {p : Fin n → ℕ × ℕ // P p} ≃
      Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w})
    (hw : ∀ p : {p : Fin n → ℕ × ℕ // P p},
      bipartiteWeight p.val =
        n + f (e p).1 + (∑ i : Fin n, (e p).2.1.val i) + (∑ j : Fin n, (e p).2.2.val j)) :
    ((∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) ^ 2) *
        (PowerSeries.mk fun m ↦ (Nat.card {p : Fin n → ℕ × ℕ // P p ∧ bipartiteWeight p = m} : R)) =
      (((∑ σ : Equiv.Perm (Fin n), (Polynomial.X : ℤ[X]) ^ f σ).map
          (Int.castRingHom R)).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n) := by
  suffices hser :
      (PowerSeries.mk fun m ↦ (Nat.card {p : Fin n → ℕ × ℕ // P p ∧ bipartiteWeight p = m} : R)) =
      (((∑ σ : Equiv.Perm (Fin n), (Polynomial.X : ℤ[X]) ^ f σ).map
          (Int.castRingHom R)).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n) *
        antitoneTupleSeries R n ^ 2 by
    set Q : R⟦X⟧ := ∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)
    set N : R⟦X⟧ := ((∑ σ : Equiv.Perm (Fin n), (Polynomial.X : ℤ[X]) ^ f σ).map
      (Int.castRingHom R)).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n
    calc Q ^ 2 * _ = N * (Q * antitoneTupleSeries R n) ^ 2 := by rw [hser]; ring
      _ = N := by rw [mul_antitoneTupleSeries R n, one_pow, mul_one]
  have hnum : (((∑ σ : Equiv.Perm (Fin n), (Polynomial.X : ℤ[X]) ^ f σ).map
        (Int.castRingHom R)).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n) =
      ∑ σ : Equiv.Perm (Fin n), (PowerSeries.X : R⟦X⟧) ^ (n + f σ) := by
    rw [Polynomial.map_sum]; simp_rw [Polynomial.map_pow, Polynomial.map_X]
    change Polynomial.coeToPowerSeries.ringHom
      (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : R[X]) ^ f σ) * (PowerSeries.X : R⟦X⟧) ^ n = _
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      simp [Polynomial.coeToPowerSeries.ringHom, pow_add, mul_comm]
  rw [hnum, Finset.sum_mul]; ext m; rw [PowerSeries.coeff_mk, map_sum]
  let Fiber (σ : Equiv.Perm (Fin n)) : Type :=
    {uw : {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w} //
      n + f σ + (∑ i : Fin n, uw.1.val i) + (∑ j : Fin n, uw.2.val j) = m}
  have hfib_equiv : ∀ (σ : Equiv.Perm (Fin n)) (hle : n + f σ ≤ m),
      Fiber σ ≃ AntitonePairSum n (m - (n + f σ)) := fun _ _ ↦
    { toFun := fun x ↦ ⟨x.val, by have := x.property; omega⟩
      invFun := fun y ↦ ⟨y.val, by have := y.property; omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hfib_empty : ∀ σ : Equiv.Perm (Fin n), ¬ (n + f σ ≤ m) → IsEmpty (Fiber σ) :=
    fun _ hle ↦ ⟨fun x ↦ hle (by have := x.property; omega)⟩
  have hfib_fin : ∀ σ : Equiv.Perm (Fin n), Finite (Fiber σ) := fun σ ↦
    if hle : n + f σ ≤ m then Finite.of_equiv _ (hfib_equiv σ hle).symm
    else @Finite.of_fintype _ (@Fintype.ofIsEmpty _ (hfib_empty σ hle))
  have he1 : {p : Fin n → ℕ × ℕ // P p ∧ bipartiteWeight p = m} ≃
      {x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w} //
        n + f x.1 + (∑ i : Fin n, x.2.1.val i) + (∑ j : Fin n, x.2.2.val j) = m} :=
    { toFun := fun p ↦ ⟨e ⟨p.val, p.property.1⟩, (hw ⟨p.val, p.property.1⟩).symm.trans p.property.2⟩
      invFun := fun x ↦ ⟨(e.symm x.val).val, (e.symm x.val).property, by
        have h1 := hw (e.symm x.val); rw [e.apply_symm_apply] at h1; exact h1.trans x.property⟩
      left_inv := fun p ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨p.val, p.property.1⟩))
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.val) }
  have he2 :
      {x : Equiv.Perm (Fin n) × {u : Fin n → ℕ // Antitone u} × {w : Fin n → ℕ // Antitone w} //
        n + f x.1 + (∑ i : Fin n, x.2.1.val i) + (∑ j : Fin n, x.2.2.val j) = m} ≃
      Σ σ : Equiv.Perm (Fin n), Fiber σ :=
    { toFun := fun x ↦ ⟨x.val.1, x.val.2, x.property⟩
      invFun := fun y ↦ ⟨(y.1, y.2.val), y.2.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr (he1.trans he2), @Nat.card_sigma _ _ _ hfib_fin, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hle
  · rw [coeff_antitoneTupleSeries_sq, Nat.card_congr (hfib_equiv σ hle)]
  · rw [Nat.card_eq_zero.mpr (Or.inl (hfib_empty σ hle)), Nat.cast_zero]

/-- Rational generating-series numerator identity for weak bipartite $n$-tuples (Garsia–Gessel). -/
theorem mul_weakBipartiteSeries (R : Type*) [CommRing R] (n : ℕ) :
    ((∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) ^ 2) * weakBipartiteSeries R n =
      ((Equiv.Perm.biMajorPoly n).map (Int.castRingHom R)).toPowerSeries *
        (PowerSeries.X : R⟦X⟧) ^ n := by
  rw [weakBipartiteSeries_def, Equiv.Perm.biMajorPoly_def]
  exact mul_standardTripleSeries R (fun σ ↦ σ.majorIndex + (σ⁻¹).majorIndex)
    (weakBipartiteStandardEquiv n) fun p ↦ by
      have := bipartiteWeight_eq_of_weakBipartiteStandardEquiv n p; omega

/-- Rational generating-series numerator identity for strict bipartite $n$-tuples
(Garsia–Gessel). -/
theorem mul_strictBipartiteSeries (R : Type*) [CommRing R] (n : ℕ) :
    ((∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) ^ 2) * strictBipartiteSeries R n =
      ((Equiv.Perm.majAscentPoly n).map (Int.castRingHom R)).toPowerSeries *
        (PowerSeries.X : R⟦X⟧) ^ n := by
  rw [strictBipartiteSeries_def, Equiv.Perm.majAscentPoly_def]
  exact mul_standardTripleSeries R (fun σ ↦ σ.majorIndex + (σ⁻¹).ascentIndexSum)
    (strictBipartiteStandardEquiv n) fun p ↦ by
      have := bipartiteWeight_eq_of_strictBipartiteStandardEquiv n p; omega

end AntitoneSeriesAndNumerator

section Witnesses

/-- Concrete non-vacuity witness for `IsStrictBipartiteTuple` on `Fin 2`. -/
theorem exists_strictBipartiteTuple : ∃ p : Fin 2 → ℕ × ℕ, IsStrictBipartiteTuple 2 p := by
  refine ⟨![(2, 1), (1, 2)], fun i ↦ by fin_cases i <;> decide, ?_⟩
  rw [Fin.strictAnti_iff_succ_lt]; intro i; fin_cases i; simp [Prod.Lex.toLex_lt_toLex]

/-- Concrete separation witness: there exists a weak bipartite $2$-tuple that is not strictly
decreasing. -/
theorem exists_weakBipartite_not_strict :
    ∃ p : Fin 2 → ℕ × ℕ, IsWeakBipartiteTuple 2 p ∧ ¬ IsStrictBipartiteTuple 2 p := by
  refine ⟨fun _ ↦ (1, 0), ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩, ?_⟩
  rintro ⟨_, hstrict⟩
  have hlt := hstrict (by decide : (0 : Fin 2) < 1)
  exact lt_irrefl _ hlt

end Witnesses

end Combinatorics
