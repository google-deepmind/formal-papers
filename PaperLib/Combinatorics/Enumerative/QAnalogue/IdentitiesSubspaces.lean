module

public import PaperLib.Combinatorics.Enumerative.QAnalogue.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $q$-Binomial Identities, Finite-Field Subspace Counting, and Euler $q$-Pochhammer Bounds

This module builds on `PaperLib.Combinatorics.Enumerative.QAnalogue.GaussianBinomial` to
establish the core enumerative, algebraic, linear-algebraic, and analytic theorems for Gaussian
$q$-binomial coefficients and Euler's $q$-Pochhammer product.

## Main declarations

- `Combinatorics.QAnalogue.cauchy_qBinomial_thm`,
  `Combinatorics.QAnalogue.cauchy_qBinomial_choose_two`,
  `Combinatorics.QAnalogue.qPochhammerFin_eq_sum_qChoose`: Cauchy's finite $q$-binomial theorem
  $\prod_{i = 0}^{n - 1} (1 + q^i x) = \sum_{k = 0}^n q^{k(k-1)/2} \binom{n}{k}_q x^k$ and its
  signed $q$-Pochhammer expansion.
- `Combinatorics.QAnalogue.subsetInversions`,
  `Combinatorics.QAnalogue.sum_eq_subsetInversions_add_choose_two`,
  `Combinatorics.QAnalogue.qChoose_eq_sum_pow_subsetInversions`,
  `Combinatorics.QAnalogue.qChoosePoly_eq_sum_pow_subsetInversions`,
  `Combinatorics.QAnalogue.sum_pow_sum_eq_pow_mul_qChoose`: Rothe's inversion-counting
  interpretation of $\binom{n}{k}_q$ over $k$-subsets of $\{0, \dots, n - 1\}$.
- `Combinatorics.QAnalogue.qChoosePoly_add`, `Combinatorics.QAnalogue.qVandermonde`,
  `Combinatorics.QAnalogue.qVandermonde_symm`: the $q$-Chu--Vandermonde convolution identity in
  $\mathbb{N}[X]$ and in every semiring $R$.
- `Combinatorics.QAnalogue.mul_pow_of_qCommute`, `Combinatorics.QAnalogue.qBinomial_noncomm`,
  `Combinatorics.QAnalogue.qBinomial_noncomm_algebra`: the noncommutative quantum-plane
  $q$-binomial theorem ($y x = q x y \implies (x + y)^n = \sum_{k=0}^n \binom{n}{k}_q x^k y^{n-k}$).
- `Combinatorics.QAnalogue.card_generalLinearGroup_eq_prod`,
  `Combinatorics.QAnalogue.card_generalLinearGroup_eq_pow_mul_qFact`,
  `Combinatorics.QAnalogue.qChoose_mul_prod_pow_sub`,
  `Combinatorics.QAnalogue.card_linearIndependent_eq_qChoose_mul_card_GL`,
  `Combinatorics.QAnalogue.card_submodule_finrank_eq_qChoose`,
  `Combinatorics.QAnalogue.card_submodule_finrank_zmod2_three_one`: finite-field cardinality
  formulas for $\mathrm{GL}_n(\mathbb{F}_q)$ and for the Grassmannian of $k$-dimensional subspaces
  of an $n$-dimensional vector space over $\mathbb{F}_q$.
- `Combinatorics.QAnalogue.multipliable_euler_qPochhammer`,
  `Combinatorics.QAnalogue.tendsto_qPochhammerFin_self_euler`,
  `Combinatorics.QAnalogue.euler_qPochhammer_pos`,
  `Combinatorics.QAnalogue.euler_qPochhammer_lt_one_sub`,
  `Combinatorics.QAnalogue.euler_qPochhammer_inv_eq_tprod_inv`,
  `Combinatorics.QAnalogue.qPochhammerFin_self_bound`,
  `Combinatorics.QAnalogue.euler_qPochhammer_bound`,
  `Combinatorics.QAnalogue.euler_qPochhammer_inv_bound`,
  `Combinatorics.QAnalogue.euler_qPochhammer_inv_gt_one`,
  `Combinatorics.QAnalogue.euler_qPochhammer_inv_eq_qBinomConst_inv`,
  `Combinatorics.QAnalogue.euler_qPochhammer_half_bounds`: convergence, positivity, and two-sided
  exponential bounds for $\prod_{k \ge 1} (1 - q^k)$ and its reciprocal for $q \in [0, 1)$.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.QAnalogue

section CauchyQBinomial

private theorem tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ m =>
    have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.succ_sub_one, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Cauchy's finite $q$-binomial theorem over any commutative semiring `R`:
$\prod_{i = 0}^{n - 1} (1 + q^i x) = \sum_{k = 0}^n q^{k(k-1)/2} \binom{n}{k}_q x^k$. -/
theorem cauchy_qBinomial_thm {R : Type*} [CommSemiring R] (q x : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + q ^ i * x) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k * (k - 1) / 2) * qChoose q n k * x ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
    have hfirst :
        ∑ k ∈ Finset.range (n + 1), q ^ (k * (k - 1) / 2) * qChoose q n k * x ^ k =
          (∑ k ∈ Finset.range (n + 1),
            q ^ ((k + 1) * k / 2) * qChoose q n (k + 1) * x ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp
    rw [hfirst, add_right_comm, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : k * (k - 1) / 2 + n = (k + 1) * k / 2 + (n - k) := by
        rw [tri_succ]
        omega
      calc
        q ^ ((k + 1) * k / 2) * qChoose q n (k + 1) * x ^ (k + 1) +
            q ^ (k * (k - 1) / 2) * qChoose q n k * x ^ k * (q ^ n * x)
          = q ^ ((k + 1) * k / 2) * qChoose q n (k + 1) * x ^ (k + 1) +
              q ^ (k * (k - 1) / 2 + n) * qChoose q n k * x ^ (k + 1) := by
            rw [pow_add, pow_succ]
            ring
        _ = q ^ ((k + 1) * k / 2) * (q ^ (n - k) * qChoose q n k + qChoose q n (k + 1)) *
              x ^ (k + 1) := by
            rw [hexp, pow_add]
            ring
        _ = q ^ ((k + 1) * k / 2) * qChoose q (n + 1) (k + 1) * x ^ (k + 1) := by
            rw [qChoose_succ_succ_dual]
    · simp

/-- Cauchy's finite $q$-binomial theorem written with $\binom{k}{2}$ in the exponent. -/
theorem cauchy_qBinomial_choose_two {R : Type*} [CommSemiring R] (q x : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + q ^ i * x) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * qChoose q n k * x ^ k := by
  simpa only [Nat.choose_two_right] using cauchy_qBinomial_thm q x n

/-- Signed expansion of the finite $q$-Pochhammer symbol over any commutative ring `R`:
$(a; q)_n = \sum_{k = 0}^n (-1)^k q^{k(k-1)/2} \binom{n}{k}_q a^k$. -/
theorem qPochhammerFin_eq_sum_qChoose {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    qPochhammerFin a q n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k * (k - 1) / 2) * qChoose q n k * a ^ k := by
  have hprod : qPochhammerFin a q n = ∏ i ∈ Finset.range n, (1 + q ^ i * (-a)) := by
    rw [qPochhammerFin_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, cauchy_qBinomial_thm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

end CauchyQBinomial

section InversionCounting

/-- The inversion number of a subset $S \subseteq \{0, \dots, n - 1\}$, defined as the number of
pairs $(i, j)$ with $i \in S$, $j \in \{0, \dots, n - 1\} \setminus S$, and $j < i$. -/
def subsetInversions (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((S ×ˢ (Finset.range n \ S)).filter fun p ↦ p.2 < p.1).card

/-- Explicit unfolding of `Combinatorics.QAnalogue.subsetInversions`. -/
theorem subsetInversions_def (n : ℕ) (S : Finset ℕ) :
    subsetInversions n S = ((S ×ˢ (Finset.range n \ S)).filter fun p ↦ p.2 < p.1).card := by rfl

/-- The empty subset has zero inversions. -/
@[simp, grind =]
theorem subsetInversions_empty (n : ℕ) : subsetInversions n ∅ = 0 := by
  simp [subsetInversions_def]

/-- Every subset has zero inversions in ambient length $0$. -/
@[simp, grind =]
theorem subsetInversions_zero (S : Finset ℕ) : subsetInversions 0 S = 0 := by
  simp [subsetInversions_def]

/-- Extending the ambient range from $n$ to $n + 1$ does not change `subsetInversions` for a
subset $S \subseteq \{0, \dots, n - 1\}$. -/
theorem subsetInversions_succ_of_notMem {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    subsetInversions (n + 1) S = subsetInversions n S := by
  rw [subsetInversions_def, subsetInversions_def]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, _, hjS⟩, hji⟩
    have hin : i < n := Finset.mem_range.mp (hS hi)
    exact ⟨⟨hi, by omega, hjS⟩, hji⟩
  · rintro ⟨⟨hi, hjn, hjS⟩, hji⟩
    exact ⟨⟨hi, by omega, hjS⟩, hji⟩

/-- Inserting the top element $n$ into $T \subseteq \{0, \dots, n - 1\}$ increases the inversion
count by $n - |T|$. -/
theorem subsetInversions_succ_insert {n : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range n) :
    subsetInversions (n + 1) (insert n T) = subsetInversions n T + (n - T.card) := by
  have hnT : n ∉ T := fun h ↦ Nat.lt_irrefl n (Finset.mem_range.mp (hT h))
  have hsdiff : Finset.range (n + 1) \ insert n T = Finset.range n \ T := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hj, hne, hjT⟩
      exact ⟨by omega, hjT⟩
    · rintro ⟨hj, hjT⟩
      exact ⟨by omega, by omega, hjT⟩
  have hfilter :
      ((insert n T ×ˢ (Finset.range (n + 1) \ insert n T)).filter fun p ↦ p.2 < p.1) =
        ((T ×ˢ (Finset.range n \ T)).filter fun p ↦ p.2 < p.1) ∪
          ({n} ×ˢ (Finset.range n \ T)) := by
    rw [hsdiff]
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨rfl | hi, hjn, hjT⟩, hji⟩
      · exact Or.inr ⟨rfl, hjn, hjT⟩
      · exact Or.inl ⟨⟨hi, hjn, hjT⟩, hji⟩
    · rintro (⟨⟨hi, hjn, hjT⟩, hji⟩ | ⟨rfl, hjn, hjT⟩)
      · exact ⟨⟨Or.inr hi, hjn, hjT⟩, hji⟩
      · exact ⟨⟨Or.inl rfl, hjn, hjT⟩, hjn⟩
  have hdisj :
      Disjoint ((T ×ˢ (Finset.range n \ T)).filter fun p ↦ p.2 < p.1)
        ({n} ×ˢ (Finset.range n \ T)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hnT (h2.1 ▸ h1.1.1)
  rw [subsetInversions_def, subsetInversions_def, hfilter, Finset.card_union_of_disjoint hdisj,
    Finset.card_product, Finset.card_singleton, one_mul, Finset.card_sdiff_of_subset hT,
    Finset.card_range]

/-- Exact relation between element-sum and inversion count for any subset
$S \subseteq \{0, \dots, n - 1\}$:
$\sum_{i \in S} i = \mathrm{inv}_n(S) + |S|(|S| - 1)/2$. -/
theorem sum_eq_subsetInversions_add_choose_two {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    ∑ i ∈ S, i = subsetInversions n S + S.card * (S.card - 1) / 2 := by
  induction n generalizing S with
  | zero =>
    have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hSe
    simp
  | succ n ih =>
    by_cases hn : n ∈ S
    · set T := S.erase n
      have hTn : n ∉ T := Finset.notMem_erase n S
      have hS_eq : insert n T = S := Finset.insert_erase hn
      have hTsub : T ⊆ Finset.range n := by
        intro x hx
        have hxs : x ∈ S := Finset.mem_of_mem_erase hx
        have hne : x ≠ n := Finset.ne_of_mem_erase hx
        have hlt : x < n + 1 := Finset.mem_range.mp (hS hxs)
        exact Finset.mem_range.mpr (by omega)
      have hTle : T.card ≤ n := by
        simpa [Finset.card_range] using Finset.card_le_card hTsub
      rw [← hS_eq, Finset.sum_insert hTn, subsetInversions_succ_insert hTsub,
        Finset.card_insert_of_notMem hTn, Nat.succ_sub_one, tri_succ, ih hTsub]
      omega
    · have hSsub : S ⊆ Finset.range n := by
        intro x hx
        have hlt : x < n + 1 := Finset.mem_range.mp (hS hx)
        have hne : x ≠ n := fun h ↦ hn (h ▸ hx)
        exact Finset.mem_range.mpr (by omega)
      rw [subsetInversions_succ_of_notMem hSsub, ih hSsub]

/-- Rothe's inversion-counting interpretation of Gaussian $q$-binomial coefficients over any
semiring `R`:
$\binom{n}{k}_q = \sum_{S \in \binom{\{0,\dots,n-1\}}{k}} q^{\mathrm{inv}_n(S)}$. -/
theorem qChoose_eq_sum_pow_subsetInversions {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = ∑ S ∈ (Finset.range n).powersetCard k, q ^ subsetInversions n S := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hrange : Finset.range (n + 1) = insert n (Finset.range n) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      have hnot : n ∉ Finset.range n := Finset.notMem_range_self
      rw [hrange, Finset.powersetCard_succ_insert hnot]
      have hdisj :
          Disjoint ((Finset.range n).powersetCard (k + 1))
            (((Finset.range n).powersetCard k).image (insert n)) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        rcases Finset.mem_image.mp h2 with ⟨T, _, rfl⟩
        have hsub : insert n T ⊆ Finset.range n := (Finset.mem_powersetCard.mp h1).1
        exact hnot (hsub (Finset.mem_insert_self n T))
      rw [Finset.sum_union hdisj]
      rw [Finset.sum_image]
      · have hsum1 :
            ∑ S ∈ (Finset.range n).powersetCard (k + 1), q ^ subsetInversions (n + 1) S =
              ∑ S ∈ (Finset.range n).powersetCard (k + 1), q ^ subsetInversions n S := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [subsetInversions_succ_of_notMem (Finset.mem_powersetCard.mp hS).1]
        have hsum2 :
            ∑ T ∈ (Finset.range n).powersetCard k, q ^ subsetInversions (n + 1) (insert n T) =
              q ^ (n - k) * ∑ T ∈ (Finset.range n).powersetCard k, q ^ subsetInversions n T := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
          rw [subsetInversions_succ_insert hTsub, hTcard, add_comm, pow_add]
        rw [hsum1, hsum2, ← ih (k + 1), ← ih k, qChoose_succ_succ_dual, add_comm]
      · intro T₁ h1 T₂ h2 heq
        have h1' : n ∉ T₁ := fun h ↦ hnot ((Finset.mem_powersetCard.mp h1).1 h)
        have h2' : n ∉ T₂ := fun h ↦ hnot ((Finset.mem_powersetCard.mp h2).1 h)
        have h := congrArg (fun U ↦ U.erase n) heq
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using h

/-- Polynomial inversion-counting formula for `qChoosePoly n k` in $\mathbb{N}[X]$. -/
theorem qChoosePoly_eq_sum_pow_subsetInversions (n k : ℕ) :
    qChoosePoly n k =
      ∑ S ∈ (Finset.range n).powersetCard k, Polynomial.X ^ subsetInversions n S := by
  have h := qChoose_eq_sum_pow_subsetInversions (Polynomial.X : Polynomial ℕ) n k
  have hX : qChoose (Polynomial.X : Polynomial ℕ) n k = qChoosePoly n k := by
    simpa using (map_qChoosePoly_eq_qChoose_X ℕ n k).symm
  rwa [hX] at h

/-- Subset-sum generating formula over any semiring `R`:
$\sum_{S \in \binom{\{0,\dots,n-1\}}{k}} q^{\sum_{i \in S} i} =
q^{k(k-1)/2} \binom{n}{k}_q$. -/
theorem sum_pow_sum_eq_pow_mul_qChoose {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    ∑ S ∈ (Finset.range n).powersetCard k, q ^ (∑ i ∈ S, i) =
      q ^ (k * (k - 1) / 2) * qChoose q n k := by
  rw [qChoose_eq_sum_pow_subsetInversions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  rw [sum_eq_subsetInversions_add_choose_two hSsub, hScard, add_comm, pow_add]

end InversionCounting

section QVandermonde

open scoped Polynomial

/-- Universal polynomial $q$-Chu--Vandermonde identity in $\mathbb{N}[X]$:
$\binom{m + n}{r}_X = \sum_{k = 0}^r X^{(m - k)(r - k)} \binom{m}{k}_X \binom{n}{r - k}_X$. -/
theorem qChoosePoly_add (m n r : ℕ) :
    qChoosePoly (m + n) r =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.X ^ ((m - k) * (r - k)) * qChoosePoly m k * qChoosePoly n (r - k) := by
  let Q : (ℕ[X])[X] := Polynomial.C Polynomial.X
  let Y : (ℕ[X])[X] := Polynomial.X
  have hQchoose : ∀ a b : ℕ, qChoose Q a b = Polynomial.C (qChoosePoly a b) := by
    intro a b
    have h := map_qChoose (Polynomial.C : ℕ[X] →+* (ℕ[X])[X]) (Polynomial.X : ℕ[X]) a b
    have hX : qChoose (Polynomial.X : ℕ[X]) a b = qChoosePoly a b := by
      simpa using (map_qChoosePoly_eq_qChoose_X ℕ a b).symm
    rw [hX] at h
    exact h.symm
  have hprod :
      ∏ i ∈ Finset.range (m + n), (1 + Q ^ i * Y) =
        (∏ i ∈ Finset.range m, (1 + Q ^ i * Y)) *
          (∏ j ∈ Finset.range n, (1 + Q ^ j * (Q ^ m * Y))) := by
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  rw [cauchy_qBinomial_thm Q Y (m + n), cauchy_qBinomial_thm Q Y m,
    cauchy_qBinomial_thm Q (Q ^ m * Y) n] at hprod
  have hcoeff := congrArg (fun p : (ℕ[X])[X] ↦ p.coeff r) hprod
  have hcoeff_single : ∀ (N : ℕ) (f : ℕ → ℕ[X]) (d : ℕ),
      (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Y ^ k).coeff d =
        if d ≤ N then f d else 0 := by
    intro N f d
    change Polynomial.lcoeff ℕ[X] d (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Y ^ k) =
      if d ≤ N then f d else 0
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        Polynomial.lcoeff ℕ[X] d (Polynomial.C (f k) * Y ^ k) = if k = d then f k else 0 := by
      intro k _
      change (Polynomial.C (f k) * Y ^ k).coeff d = if k = d then f k else 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : k = d
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range]
  have hLHS :
      (∑ k ∈ Finset.range (m + n + 1),
        Q ^ (k * (k - 1) / 2) * qChoose Q (m + n) k * Y ^ k).coeff r =
        Polynomial.X ^ (r * (r - 1) / 2) * qChoosePoly (m + n) r := by
    have hrew :
        (∑ k ∈ Finset.range (m + n + 1),
          Q ^ (k * (k - 1) / 2) * qChoose Q (m + n) k * Y ^ k) =
          ∑ k ∈ Finset.range (m + n + 1),
            Polynomial.C (Polynomial.X ^ (k * (k - 1) / 2) * qChoosePoly (m + n) k) * Y ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hQchoose, map_mul, map_pow]
    rw [hrew, hcoeff_single]
    split_ifs with hr
    · rfl
    · have hgt : m + n < r := Nat.lt_of_not_ge hr
      rw [qChoosePoly_eq_zero_of_lt hgt, mul_zero]
  have hRHS :
      ((∑ k ∈ Finset.range (m + 1), Q ^ (k * (k - 1) / 2) * qChoose Q m k * Y ^ k) *
        (∑ l ∈ Finset.range (n + 1),
          Q ^ (l * (l - 1) / 2) * qChoose Q n l * (Q ^ m * Y) ^ l)).coeff r =
        Polynomial.X ^ (r * (r - 1) / 2) *
          ∑ k ∈ Finset.range (r + 1),
            Polynomial.X ^ ((m - k) * (r - k)) * qChoosePoly m k * qChoosePoly n (r - k) := by
    let p1 : (ℕ[X])[X] :=
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (Polynomial.X ^ (k * (k - 1) / 2) * qChoosePoly m k) * Y ^ k
    let p2 : (ℕ[X])[X] :=
      ∑ l ∈ Finset.range (n + 1),
        Polynomial.C (Polynomial.X ^ (l * (l - 1) / 2 + m * l) * qChoosePoly n l) * Y ^ l
    have hrew1 :
        (∑ k ∈ Finset.range (m + 1), Q ^ (k * (k - 1) / 2) * qChoose Q m k * Y ^ k) = p1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hQchoose, map_mul, map_pow]
    have hrew2 :
        (∑ l ∈ Finset.range (n + 1),
          Q ^ (l * (l - 1) / 2) * qChoose Q n l * (Q ^ m * Y) ^ l) = p2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hQchoose, mul_pow, ← pow_mul, map_mul, map_pow, pow_add]
      ring
    rw [hrew1, hrew2, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p1.coeff a * p2.coeff b),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [p1, p2]
    rw [hcoeff_single, hcoeff_single]
    by_cases hkm : k ≤ m
    · by_cases hrn : r - k ≤ n
      · simp only [hkm, hrn, ↓reduceIte]
        have htri :
            k * (k - 1) / 2 + ((r - k) * (r - k - 1) / 2 + m * (r - k)) =
              r * (r - 1) / 2 + (m - k) * (r - k) := by
          have h2 :
              2 * (k * (k - 1) / 2 + (r - k) * (r - k - 1) / 2 + k * (r - k)) =
                2 * (r * (r - 1) / 2) := by
            have he1 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
            have he2 : 2 ∣ (r - k) * (r - k - 1) :=
              (Nat.even_mul_pred_self (r - k)).two_dvd
            have he3 : 2 ∣ r * (r - 1) := (Nat.even_mul_pred_self r).two_dvd
            rw [mul_add, mul_add, Nat.mul_div_cancel' he1, Nat.mul_div_cancel' he2,
              Nat.mul_div_cancel' he3]
            cases k with
            | zero => simp
            | succ k' =>
              cases r with
              | zero => omega
              | succ r' =>
                rcases eq_or_lt_of_le hkr with heq | hlt
                · rw [heq]
                  simp
                · have hsub : r' + 1 - (k' + 1) = r' - k' := by omega
                  have hle1 : 1 ≤ r' - k' := by omega
                  have hle2 : k' ≤ r' := by omega
                  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub]
                  zify [hle1, hle2]
                  ring
          have h3 :
              k * (k - 1) / 2 + (r - k) * (r - k - 1) / 2 + k * (r - k) = r * (r - 1) / 2 :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
          have hm : m * (r - k) = k * (r - k) + (m - k) * (r - k) := by
            rw [← add_mul, Nat.add_sub_of_le hkm]
          omega
        calc
          Polynomial.X ^ (k * (k - 1) / 2) * qChoosePoly m k *
              (Polynomial.X ^ ((r - k) * (r - k - 1) / 2 + m * (r - k)) *
                qChoosePoly n (r - k))
            = Polynomial.X ^ (k * (k - 1) / 2 + ((r - k) * (r - k - 1) / 2 + m * (r - k))) *
                qChoosePoly m k * qChoosePoly n (r - k) := by
              rw [pow_add]
              ring
          _ = Polynomial.X ^ (r * (r - 1) / 2) *
                (Polynomial.X ^ ((m - k) * (r - k)) * qChoosePoly m k *
                  qChoosePoly n (r - k)) := by
              rw [htri, pow_add]
              ring
      · simp only [hkm, hrn, ↓reduceIte, mul_zero,
          qChoosePoly_eq_zero_of_lt (Nat.lt_of_not_ge hrn)]
    · simp only [hkm, ↓reduceIte, zero_mul, qChoosePoly_eq_zero_of_lt (Nat.lt_of_not_ge hkm),
        mul_zero]
  rw [hLHS, hRHS] at hcoeff
  ext j
  have hc := congrArg (fun p : ℕ[X] ↦ p.coeff (j + r * (r - 1) / 2)) hcoeff
  rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_pow_mul] at hc
  exact hc

/-- The $q$-Chu--Vandermonde convolution identity over any semiring `R`:
$\binom{m + n}{r}_q = \sum_{k = 0}^r q^{(m - k)(r - k)} \binom{m}{k}_q \binom{n}{r - k}_q$. -/
theorem qVandermonde {R : Type*} [Semiring R] (q : R) (m n r : ℕ) :
    qChoose q (m + n) r =
      ∑ k ∈ Finset.range (r + 1),
        q ^ ((m - k) * (r - k)) * qChoose q m k * qChoose q n (r - k) := by
  have h := congrArg (Polynomial.aeval q) (qChoosePoly_add m n r)
  simpa only [qChoose_def, map_sum, map_mul, map_pow, Polynomial.aeval_X] using h

/-- Dual form of the $q$-Chu--Vandermonde convolution identity over any semiring `R`:
$\binom{m + n}{r}_q = \sum_{k = 0}^r q^{k (n - (r - k))} \binom{m}{k}_q \binom{n}{r - k}_q$. -/
theorem qVandermonde_symm {R : Type*} [Semiring R] (q : R) (m n r : ℕ) :
    qChoose q (m + n) r =
      ∑ k ∈ Finset.range (r + 1),
        q ^ (k * (n - (r - k))) * qChoose q m k * qChoose q n (r - k) := by
  rw [add_comm m n, qVandermonde q n m r, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : r + 1 - 1 - k = r - k := by omega
  have hsub2 : r - (r - k) = k := by omega
  have hcomm : qChoose q n (r - k) * qChoose q m k = qChoose q m k * qChoose q n (r - k) := by
    rw [qChoose_def, qChoose_def, ← map_mul, mul_comm, map_mul]
  rw [hsub1, hsub2, mul_comm (n - (r - k)) k, mul_assoc, hcomm, ← mul_assoc]

end QVandermonde

section QuantumPlane

/-- Commutation of $y$ across a power $x^k$ in a quantum plane satisfying $y x = q (x y)$ with
$q$ commuting with $x$. -/
theorem mul_pow_of_qCommute {A : Type*} [Semiring A] {q x y : A}
    (hcomm : y * x = q * (x * y)) (hqx : Commute q x) (k : ℕ) :
    y * x ^ k = q ^ k * (x ^ k * y) :=
  _root_.QAnalogue.mul_pow_of_qCommute hcomm hqx k

/-- Noncommutative quantum-plane $q$-binomial theorem: in any semiring `A`, if $y x = q (x y)$
and $q$ commutes with both $x$ and $y$, then
$(x + y)^n = \sum_{k = 0}^n \binom{n}{k}_q x^k y^{n - k}$. -/
theorem qBinomial_noncomm {A : Type*} [Semiring A] {q x y : A}
    (hcomm : y * x = q * (x * y)) (hqx : Commute q x) (hqy : Commute q y) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), qChoose q n k * x ^ k * y ^ (n - k) :=
  _root_.QAnalogue.qBinom_add_pow_of_qCommute hcomm hqx hqy n

/-- Algebra formulation of the quantum-plane $q$-binomial theorem: for an `R`-algebra `A` over a
commutative semiring `R` and $q \in R$, if $y x = q \cdot (x y)$ in `A`, then
$(x + y)^n = \sum_{k = 0}^n \binom{n}{k}_q \cdot (x^k y^{n - k})$. -/
theorem qBinomial_noncomm_algebra {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {q : R} {x y : A} (hcomm : y * x = q • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), qChoose q n k • (x ^ k * y ^ (n - k)) :=
  _root_.QAnalogue.qBinom_add_pow_of_mul_eq_smul hcomm n

-- Non-degenerate $3 \times 3$ matrix witness for the quantum-plane $q$-binomial identity at
-- $q = 2$ and $n = 3$ over $\mathbb{Z}$, where $D N = 2 (N D)$, $D N \ne N D$, and $N^2 \ne 0$.
example :
    let D : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 0; 0, 2, 0; 0, 0, 1]
    let N : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    D * N = (2 : ℤ) • (N * D) ∧ D * N ≠ N * D ∧ N ^ 2 ≠ 0 ∧
      (N + D) ^ 3 = ∑ k ∈ Finset.range 4, qChoose (2 : ℤ) 3 k • (N ^ k * D ^ (3 - k)) := by
  intro D N
  have hDN : D * N = (2 : ℤ) • (N * D) := by decide
  refine ⟨hDN, ?_, ?_, qBinomial_noncomm_algebra hDN 3⟩
  · decide
  · decide

end QuantumPlane

section SubspacesAndGL

/-- Exact cardinality of $\mathrm{GL}_n(\mathbb{F}_q)$ as a range product:
$|\mathrm{GL}_n(\mathbb{F}_q)| = \prod_{i = 0}^{n - 1} (q^n - q^i)$. -/
theorem card_generalLinearGroup_eq_prod {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (n : ℕ) :
    Nat.card (GL (Fin n) 𝔽) = ∏ i ∈ Finset.range n, (Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ i) := by
  rw [Matrix.card_GL_field,
    Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ i)]

private theorem pow_sub_pow_eq_mul_qNat (q : ℕ) {m i : ℕ} (hi : i ≤ m) :
    q ^ m - q ^ i = q ^ i * ((q - 1) * qNat q (m - i)) := by
  have hq : qNat q (m - i) * (q - 1) = q ^ (m - i) - 1 := by
    rw [← qChoose_one_right, qChoose_eq_qBinom]
    exact qBinom_one_right_mul_sub_one q (m - i)
  rw [mul_comm (q - 1), hq, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
    Nat.add_sub_of_le hi]

private theorem prod_pow_sub_pow_eq (q : ℕ) {m k : ℕ} (hk : k ≤ m) :
    ∏ i ∈ Finset.range k, (q ^ m - q ^ i) =
      q ^ (k * (k - 1) / 2) * (q - 1) ^ k * ∏ i ∈ Finset.range k, qNat q (m - i) := by
  have h1 :
      ∏ i ∈ Finset.range k, (q ^ m - q ^ i) =
        ∏ i ∈ Finset.range k, (q ^ i * ((q - 1) * qNat q (m - i))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact pow_sub_pow_eq_mul_qNat q (le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hk)
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, mul_assoc]

private theorem prod_range_qNat_sub_self (q k : ℕ) :
    ∏ i ∈ Finset.range k, qNat q (k - i) = qFact q k := by
  rw [qFact_eq_prod_range, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  congr 1
  omega

private theorem prod_range_qNat_sub_mul_qFact (q : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (∏ i ∈ Finset.range k, qNat q (n - i)) * qFact q (n - k) = qFact q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Finset.prod_range_succ, mul_assoc, hsub, mul_comm (qNat q ((n - (k + 1)) + 1)),
      ← qFact_succ, ← hsub, ih hkn]

/-- $q$-factorial factorization of $|\mathrm{GL}_n(\mathbb{F}_q)|$:
$|\mathrm{GL}_n(\mathbb{F}_q)| = q^{n(n-1)/2} (q - 1)^n [n]_q!$. -/
theorem card_generalLinearGroup_eq_pow_mul_qFact {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (n : ℕ) :
    Nat.card (GL (Fin n) 𝔽) =
      Fintype.card 𝔽 ^ (n * (n - 1) / 2) * (Fintype.card 𝔽 - 1) ^ n *
        qFact (Fintype.card 𝔽) n := by
  rw [card_generalLinearGroup_eq_prod, prod_pow_sub_pow_eq _ (le_refl n),
    prod_range_qNat_sub_self]

/-- Multiplicative identity connecting $\binom{n}{k}_q$ to finite-field frame products over
$\mathbb{N}$: for all $q \in \mathbb{N}$ and $k \le n$,
$\binom{n}{k}_q \prod_{i = 0}^{k - 1} (q^k - q^i) = \prod_{i = 0}^{k - 1} (q^n - q^i)$. -/
theorem qChoose_mul_prod_pow_sub (q : ℕ) {n k : ℕ} (hk : k ≤ n) :
    qChoose q n k * ∏ i ∈ Finset.range k, (q ^ k - q ^ i) =
      ∏ i ∈ Finset.range k, (q ^ n - q ^ i) := by
  refine Nat.eq_of_mul_eq_mul_right (qFact_pos q (n - k)) ?_
  rw [prod_pow_sub_pow_eq q (le_refl k), prod_range_qNat_sub_self, prod_pow_sub_pow_eq q hk]
  calc
    qChoose q n k * (q ^ (k * (k - 1) / 2) * (q - 1) ^ k * qFact q k) * qFact q (n - k)
      = q ^ (k * (k - 1) / 2) * (q - 1) ^ k *
          (qChoose q n k * qFact q k * qFact q (n - k)) := by ring
    _ = q ^ (k * (k - 1) / 2) * (q - 1) ^ k * qFact q n := by
        rw [qChoose_mul_qFact_mul_qFact q hk]
    _ = q ^ (k * (k - 1) / 2) * (q - 1) ^ k *
          ((∏ i ∈ Finset.range k, qNat q (n - i)) * qFact q (n - k)) := by
        rw [prod_range_qNat_sub_mul_qFact q hk]
    _ = q ^ (k * (k - 1) / 2) * (q - 1) ^ k * (∏ i ∈ Finset.range k, qNat q (n - i)) *
          qFact q (n - k) := by ring

/-- Counting ordered linearly independent $k$-tuples in a finite-dimensional vector space $V$ over
a finite field $\mathbb{F}$ in terms of $\binom{\dim V}{k}_{|\mathbb{F}|}$ and
$|\mathrm{GL}_k(\mathbb{F})|$. -/
theorem card_linearIndependent_eq_qChoose_mul_card_GL {𝔽 V : Type*} [Field 𝔽] [Fintype 𝔽]
    [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V] (k : ℕ) :
    Nat.card {s : Fin k → V // LinearIndependent 𝔽 s} =
      qChoose (Fintype.card 𝔽) (Module.finrank 𝔽 V) k * Nat.card (GL (Fin k) 𝔽) := by
  have : Finite V := Module.finite_of_finite 𝔽
  rcases le_or_gt k (Module.finrank 𝔽 V) with hle | hlt
  · rw [card_linearIndependent hle,
      Fin.prod_univ_eq_prod_range
        (fun i ↦ Fintype.card 𝔽 ^ Module.finrank 𝔽 V - Fintype.card 𝔽 ^ i),
      card_generalLinearGroup_eq_prod, qChoose_mul_prod_pow_sub _ hle]
  · rw [qChoose_eq_zero_of_lt _ hlt, zero_mul]
    have : IsEmpty {s : Fin k → V // LinearIndependent 𝔽 s} := by
      refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
      have hcard := hs.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard
      omega
    simp

/-- Exact Grassmannian counting theorem: the number of $k$-dimensional subspaces of a
finite-dimensional vector space $V$ over a finite field $\mathbb{F}$ equals the Gaussian
$q$-binomial coefficient $\binom{\dim_{\mathbb{F}} V}{k}_{|\mathbb{F}|}$. -/
theorem card_submodule_finrank_eq_qChoose {𝔽 V : Type*} [Field 𝔽] [Fintype 𝔽]
    [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V] (k : ℕ) :
    Nat.card {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k} =
      qChoose (Fintype.card 𝔽) (Module.finrank 𝔽 V) k := by
  have : Finite V := Module.finite_of_finite 𝔽
  rcases le_or_gt k (Module.finrank 𝔽 V) with hle | hlt
  · let spanMap :
        {s : Fin k → V // LinearIndependent 𝔽 s} →
          {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k} :=
      fun s ↦ ⟨Submodule.span 𝔽 (Set.range s.val), by
        rw [finrank_span_eq_card s.property, Fintype.card_fin]⟩
    have hfiber : ∀ W : {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k},
        Nat.card {s : {s : Fin k → V // LinearIndependent 𝔽 s} // spanMap s = W} =
          Nat.card (GL (Fin k) 𝔽) := by
      intro W
      have : Finite W.val := Subtype.finite
      let e :
          {s : {s : Fin k → V // LinearIndependent 𝔽 s} // spanMap s = W} ≃
            {t : Fin k → W.val // LinearIndependent 𝔽 t} :=
        { toFun := fun ⟨⟨s, hs⟩, hW⟩ ↦
            ⟨fun i ↦ ⟨s i, by
                have hmem : s i ∈ Submodule.span 𝔽 (Set.range s) :=
                  Submodule.subset_span (Set.mem_range_self i)
                have hWeq : Submodule.span 𝔽 (Set.range s) = W.val := congrArg Subtype.val hW
                rwa [hWeq] at hmem⟩,
              hs.of_comp W.val.subtype⟩
          invFun := fun ⟨t, ht⟩ ↦
            ⟨⟨W.val.subtype ∘ t, ht.map' W.val.subtype W.val.ker_subtype⟩, by
              apply Subtype.ext
              have hleW : Submodule.span 𝔽 (Set.range (W.val.subtype ∘ t)) ≤ W.val := by
                rw [Submodule.span_le]
                rintro _ ⟨i, rfl⟩
                exact (t i).property
              have hfin :
                  Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range (W.val.subtype ∘ t))) =
                    Module.finrank 𝔽 W.val := by
                rw [finrank_span_eq_card (ht.map' W.val.subtype W.val.ker_subtype),
                  Fintype.card_fin, W.property]
              exact Submodule.eq_of_le_of_finrank_eq hleW hfin⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr e, card_linearIndependent (by rw [W.property]), W.property,
        Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card 𝔽 ^ k - Fintype.card 𝔽 ^ i),
        card_generalLinearGroup_eq_prod]
    have : Finite {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k} := by
      have : Finite (Submodule 𝔽 V) := Finite.of_injective (fun W : Submodule 𝔽 V ↦ (W : Set V))
        SetLike.coe_injective
      exact Subtype.finite
    have : Finite {s : Fin k → V // LinearIndependent 𝔽 s} := Subtype.finite
    have htotal :
        Nat.card {s : Fin k → V // LinearIndependent 𝔽 s} =
          Nat.card {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k} * Nat.card (GL (Fin k) 𝔽) := by
      have : Fintype {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k} := Fintype.ofFinite _
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv spanMap), Nat.card_sigma]
      simp [hfiber, Nat.card_eq_fintype_card]
    have hGLpos : 0 < Nat.card (GL (Fin k) 𝔽) := by
      rw [card_generalLinearGroup_eq_prod]
      refine Finset.prod_pos fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hq : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
      exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq hik)
    exact Nat.eq_of_mul_eq_mul_right hGLpos
      (htotal.symm.trans (card_linearIndependent_eq_qChoose_mul_card_GL k))
  · rw [qChoose_eq_zero_of_lt _ hlt]
    have : IsEmpty {W : Submodule 𝔽 V // Module.finrank 𝔽 W = k} := by
      refine ⟨fun ⟨W, hW⟩ ↦ ?_⟩
      have hleW : Module.finrank 𝔽 W ≤ Module.finrank 𝔽 V := Submodule.finrank_le W
      omega
    simp

/-- Concrete subspace-counting witness (the Fano plane): $\mathbb{F}_2^3$ contains exactly
$7 = \binom{3}{1}_2$ one-dimensional subspaces. -/
theorem card_submodule_finrank_zmod2_three_one :
    Nat.card {W : Submodule (ZMod 2) (Fin 3 → ZMod 2) // Module.finrank (ZMod 2) W = 1} = 7 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := card_submodule_finrank_eq_qChoose (𝔽 := ZMod 2) (V := Fin 3 → ZMod 2) 1
  rw [Module.finrank_fin_fun, ZMod.card, qChoose_eq_qBinom, qBinom_two_three_one] at h
  exact h

end SubspacesAndGL

section EulerQPochhammerBounds

private theorem log_one_sub_le_neg {x : ℝ} (hx1 : x < 1) : Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  calc
    Real.log (1 - x) ≤ (1 - x) - 1 := Real.log_le_sub_one_of_pos hpos
    _ = -x := by ring

private theorem neg_div_le_log_one_sub {x : ℝ} (hx1 : x < 1) :
    -(x / (1 - x)) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  have hle : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
    rw [hinv, add_comm]
    exact Real.add_one_le_exp (x / (1 - x))
  have hlog : Real.log (1 - x)⁻¹ ≤ x / (1 - x) := by
    calc
      Real.log (1 - x)⁻¹ ≤ Real.log (Real.exp (x / (1 - x))) :=
        Real.log_le_log (inv_pos.mpr hpos) hle
      _ = x / (1 - x) := Real.log_exp _
  rw [Real.log_inv] at hlog
  linarith

private theorem hasSum_pow_succ_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦ q ^ (k + 1)) (q / (1 - q)) := by
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hfun : (fun k : ℕ ↦ q * q ^ k) = (fun k : ℕ ↦ q ^ (k + 1)) := by
    ext k
    exact (pow_succ' q k).symm
  rw [hfun, ← div_eq_mul_inv] at h
  exact h

private theorem summable_log_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ Real.log (1 - q ^ (k + 1))) := by
  have hgeom : Summable (fun k : ℕ ↦ q ^ (k + 1) / (1 - q)) :=
    (hasSum_pow_succ_geom hq0 hq1).summable.div_const (1 - q)
  have hneg : Summable (fun k : ℕ ↦ -Real.log (1 - q ^ (k + 1))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
    · have hpow_lt : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)
      have h1 : 1 - q ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hq0 (k + 1)]
      have hlog_nonpos : Real.log (1 - q ^ (k + 1)) ≤ 0 :=
        Real.log_nonpos (sub_pos.mpr hpow_lt).le h1
      linarith
    · have hpow0 : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 (k + 1)
      have hpow_le_q : q ^ (k + 1) ≤ q := by
        simpa using pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos k)
      have hpow_lt : q ^ (k + 1) < 1 := lt_of_le_of_lt hpow_le_q hq1
      have h1 : -Real.log (1 - q ^ (k + 1)) ≤ q ^ (k + 1) / (1 - q ^ (k + 1)) := by
        linarith [neg_div_le_log_one_sub hpow_lt]
      have h2 : q ^ (k + 1) / (1 - q ^ (k + 1)) ≤ q ^ (k + 1) / (1 - q) :=
        div_le_div_of_nonneg_left hpow0 (sub_pos.mpr hq1) (by linarith)
      exact h1.trans h2
  simpa using hneg.neg

private theorem hasProd_euler_qPochhammer_exp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1))
      (Real.exp (∑' k : ℕ, Real.log (1 - q ^ (k + 1)))) := by
  have hs := (summable_log_one_sub_pow hq0 hq1).hasSum
  have hexp : HasProd (fun k : ℕ ↦ Real.exp (Real.log (1 - q ^ (k + 1))))
      (Real.exp (∑' k : ℕ, Real.log (1 - q ^ (k + 1)))) := hs.rexp
  refine hexp.congr_fun fun k ↦ ?_
  exact (Real.exp_log (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)))).symm

/-- For every $q \in [0, 1)$, the infinite Euler $q$-Pochhammer product
$\prod_{k \ge 1} (1 - q^k)$ is multipliable in $\mathbb{R}$. -/
theorem multipliable_euler_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) :=
  (hasProd_euler_qPochhammer_exp hq0 hq1).multipliable

/-- For every $q \in [0, 1)$, the finite $q$-Pochhammer partial products $(q; q)_n$ converge to
$\prod_{k \ge 1} (1 - q^k)$ as $n \to \infty$. -/
theorem tendsto_qPochhammerFin_self_euler {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun n : ℕ ↦ qPochhammerFin q q n) Filter.atTop
      (nhds (∏' k : ℕ, (1 - q ^ (k + 1)))) := by
  have h := (multipliable_euler_qPochhammer hq0 hq1).hasProd.tendsto_prod_nat
  refine h.congr fun n ↦ ?_
  rw [qPochhammerFin_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']

/-- For every $q \in [0, 1)$, Euler's infinite $q$-Pochhammer product $\prod_{k \ge 1} (1 - q^k)$
is strictly positive. -/
theorem euler_qPochhammer_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < ∏' k : ℕ, (1 - q ^ (k + 1)) := by
  rw [(hasProd_euler_qPochhammer_exp hq0 hq1).tprod_eq]
  exact Real.exp_pos _

/-- For every $q \in (0, 1)$, $\prod_{k \ge 1} (1 - q^k) < 1 - q$. -/
theorem euler_qPochhammer_lt_one_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∏' k : ℕ, (1 - q ^ (k + 1)) < 1 - q := by
  rw [(hasProd_euler_qPochhammer_exp hq0.le hq1).tprod_eq]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [← Real.exp_log h1q]
  apply Real.exp_lt_exp.mpr
  have hsum := summable_log_one_sub_pow hq0.le hq1
  rw [hsum.tsum_eq_zero_add]
  simp only [zero_add, pow_one]
  have htail_neg : ∑' k : ℕ, Real.log (1 - q ^ (k + 1 + 1)) < 0 := by
    have htail_sum : Summable (fun k : ℕ ↦ Real.log (1 - q ^ (k + 1 + 1))) :=
      (summable_nat_add_iff 1).mpr hsum
    have hterm_nonpos : ∀ k : ℕ, Real.log (1 - q ^ (k + 1 + 1)) ≤ 0 := fun k ↦
      Real.log_nonpos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).le
        (by linarith [pow_nonneg hq0.le (k + 1 + 1)])
    have h0 : Real.log (1 - q ^ (0 + 1 + 1)) < 0 := by
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
      have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
      change Real.log (1 - q ^ 2) < 0
      exact Real.log_neg (sub_pos.mpr hq2_lt) (by linarith)
    have hle : ∑' k : ℕ, Real.log (1 - q ^ (k + 1 + 1)) ≤ Real.log (1 - q ^ (0 + 1 + 1)) := by
      have h1 := htail_sum.tsum_eq_zero_add
      have hrest : ∑' k : ℕ, Real.log (1 - q ^ (k + 1 + 1 + 1)) ≤ 0 :=
        tsum_nonpos fun k ↦ hterm_nonpos (k + 1)
      linarith
    exact lt_of_le_of_lt hle h0
  linarith

/-- For every $q \in [0, 1)$, the reciprocal of Euler's $q$-Pochhammer product equals the infinite
product of reciprocals:
$\bigl(\prod_{k \ge 1} (1 - q^k)\bigr)^{-1} = \prod_{k \ge 1} (1 - q^k)^{-1}$. -/
theorem euler_qPochhammer_inv_eq_tprod_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ = ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
  rw [(hasProd_euler_qPochhammer_exp hq0 hq1).tprod_eq, ← Real.exp_neg]
  have hneg : HasSum (fun k : ℕ ↦ -Real.log (1 - q ^ (k + 1)))
      (-(∑' k : ℕ, Real.log (1 - q ^ (k + 1)))) :=
    (summable_log_one_sub_pow hq0 hq1).hasSum.neg
  have hinv : HasProd (fun k : ℕ ↦ (1 - q ^ (k + 1))⁻¹)
      (Real.exp (-(∑' k : ℕ, Real.log (1 - q ^ (k + 1))))) := by
    refine hneg.rexp.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [Real.exp_neg, Real.exp_log (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)))]
  exact hinv.tprod_eq.symm

/-- Two-sided finite partial-product exponential bounds for $(q; q)_n$ when $q \in [0, 1)$:
$\exp\bigl(-q / (1 - q)^2\bigr) \le (q; q)_n \le \exp\bigl(-\sum_{k = 1}^n q^k\bigr)$. -/
theorem qPochhammerFin_self_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    Real.exp (-q / (1 - q) ^ 2) ≤ qPochhammerFin q q n ∧
      qPochhammerFin q q n ≤ Real.exp (-∑ k ∈ Finset.range n, q ^ (k + 1)) := by
  have hpos_factor : ∀ k : ℕ, 0 < 1 - q ^ (k + 1) := fun k ↦
    sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k))
  have hlog_eq :
      qPochhammerFin q q n = Real.exp (∑ k ∈ Finset.range n, Real.log (1 - q ^ (k + 1))) := by
    rw [qPochhammerFin_def, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← pow_succ', Real.exp_log (hpos_factor k)]
  rw [hlog_eq]
  constructor
  · apply Real.exp_le_exp.mpr
    have hsum_le :
        ∑ k ∈ Finset.range n, (-(q ^ (k + 1) / (1 - q))) ≤
          ∑ k ∈ Finset.range n, Real.log (1 - q ^ (k + 1)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpow0 : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 (k + 1)
      have hpow_le_q : q ^ (k + 1) ≤ q := by
        simpa using pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos k)
      have hpow_lt : q ^ (k + 1) < 1 := lt_of_le_of_lt hpow_le_q hq1
      have h1 := neg_div_le_log_one_sub hpow_lt
      have h2 : q ^ (k + 1) / (1 - q ^ (k + 1)) ≤ q ^ (k + 1) / (1 - q) :=
        div_le_div_of_nonneg_left hpow0 (sub_pos.mpr hq1) (by linarith)
      linarith
    have htail :
        -q / (1 - q) ^ 2 ≤ ∑ k ∈ Finset.range n, (-(q ^ (k + 1) / (1 - q))) := by
      have hgeom :
          ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ q / (1 - q) := by
        have h := (hasSum_pow_succ_geom hq0 hq1).summable.sum_le_tsum (Finset.range n)
          (fun k _ ↦ pow_nonneg hq0 (k + 1))
        rwa [(hasSum_pow_succ_geom hq0 hq1).tsum_eq] at h
      have hdiv :
          (∑ k ∈ Finset.range n, q ^ (k + 1)) / (1 - q) ≤ (q / (1 - q)) / (1 - q) :=
        div_le_div_of_nonneg_right hgeom (sub_pos.mpr hq1).le
      have hsum_div :
          ∑ k ∈ Finset.range n, q ^ (k + 1) / (1 - q) =
            (∑ k ∈ Finset.range n, q ^ (k + 1)) / (1 - q) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      rw [Finset.sum_neg_distrib, hsum_div, neg_div]
      have hsq : (q / (1 - q)) / (1 - q) = q / (1 - q) ^ 2 := by
        rw [div_div, sq]
      rw [hsq] at hdiv
      linarith
    exact htail.trans hsum_le
  · apply Real.exp_le_exp.mpr
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact log_one_sub_le_neg (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k))

/-- Two-sided real exponential bounds on Euler's infinite $q$-Pochhammer product for $q \in [0, 1)$:
$\exp\bigl(-q / (1 - q)^2\bigr) \le \prod_{k \ge 1} (1 - q^k) \le \exp\bigl(-q / (1 - q)\bigr)$. -/
theorem euler_qPochhammer_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Real.exp (-q / (1 - q) ^ 2) ≤ ∏' k : ℕ, (1 - q ^ (k + 1)) ∧
      ∏' k : ℕ, (1 - q ^ (k + 1)) ≤ Real.exp (-q / (1 - q)) := by
  rw [(hasProd_euler_qPochhammer_exp hq0 hq1).tprod_eq]
  have hlog_summable := summable_log_one_sub_pow hq0 hq1
  have hgeom := hasSum_pow_succ_geom hq0 hq1
  constructor
  · apply Real.exp_le_exp.mpr
    have hlow_sum : HasSum (fun k : ℕ ↦ -(q ^ (k + 1) / (1 - q))) (-q / (1 - q) ^ 2) := by
      have h1 := (hgeom.div_const (1 - q)).neg
      have heq : -(q / (1 - q) / (1 - q)) = -q / (1 - q) ^ 2 := by
        rw [div_div, sq, neg_div]
      rwa [heq] at h1
    rw [← hlow_sum.tsum_eq]
    refine hlow_sum.summable.tsum_le_tsum (fun k ↦ ?_) hlog_summable
    have hpow0 : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 (k + 1)
    have hpow_le_q : q ^ (k + 1) ≤ q := by
      simpa using pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos k)
    have hpow_lt : q ^ (k + 1) < 1 := lt_of_le_of_lt hpow_le_q hq1
    have h1 := neg_div_le_log_one_sub hpow_lt
    have h2 : q ^ (k + 1) / (1 - q ^ (k + 1)) ≤ q ^ (k + 1) / (1 - q) :=
      div_le_div_of_nonneg_left hpow0 (sub_pos.mpr hq1) (by linarith)
    linarith
  · apply Real.exp_le_exp.mpr
    have hup_sum : HasSum (fun k : ℕ ↦ -q ^ (k + 1)) (-q / (1 - q)) := by
      simpa [neg_div] using hgeom.neg
    rw [← hup_sum.tsum_eq]
    refine hlog_summable.tsum_le_tsum (fun k ↦ ?_) hup_sum.summable
    exact log_one_sub_le_neg (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k))

/-- Two-sided real exponential bounds on the reciprocal of Euler's infinite $q$-Pochhammer product
for $q \in [0, 1)$:
$\exp\bigl(q / (1 - q)\bigr) \le \bigl(\prod_{k \ge 1} (1 - q^k)\bigr)^{-1} \le
\exp\bigl(q / (1 - q)^2\bigr)$. -/
theorem euler_qPochhammer_inv_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Real.exp (q / (1 - q)) ≤ (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ ∧
      (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ ≤ Real.exp (q / (1 - q) ^ 2) := by
  obtain ⟨hlow, hup⟩ := euler_qPochhammer_bound hq0 hq1
  have hpos := euler_qPochhammer_pos hq0 hq1
  constructor
  · have h1 : (Real.exp (-q / (1 - q)))⁻¹ ≤ (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ :=
      inv_anti₀ hpos hup
    rwa [← Real.exp_neg, neg_div, neg_neg] at h1
  · have h2 : (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ ≤ (Real.exp (-q / (1 - q) ^ 2))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hlow
    rwa [← Real.exp_neg, neg_div, neg_neg] at h2

/-- Strict lower bound $1 < \bigl(\prod_{k \ge 1} (1 - q^k)\bigr)^{-1}$ for $q \in (0, 1)$. -/
theorem euler_qPochhammer_inv_gt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 < (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ := by
  have hlow := (euler_qPochhammer_inv_bound hq0.le hq1).1
  have hpos : 0 < q / (1 - q) := div_pos hq0 (sub_pos.mpr hq1)
  exact lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hpos) hlow

/-- Bridge identifying the reciprocal Euler $q$-Pochhammer product at $q \in (0, 1)$ with the
Gaussian-binomial asymptotic constant `qBinomConst q⁻¹`. -/
theorem euler_qPochhammer_inv_eq_qBinomConst_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ = qBinomConst q⁻¹ := by
  rw [euler_qPochhammer_inv_eq_tprod_inv hq0.le hq1, qBinomConst_def, inv_inv]

/-- Concrete real-analytic witness at $q = 1/2$:
$e^{-2} \le \prod_{k \ge 1} (1 - 2^{-k}) \le e^{-1}$ and
$e \le \bigl(\prod_{k \ge 1} (1 - 2^{-k})\bigr)^{-1} \le e^2$. -/
theorem euler_qPochhammer_half_bounds :
    Real.exp (-2) ≤ ∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (k + 1)) ∧
      ∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤ Real.exp (-1) ∧
      Real.exp 1 ≤ (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (k + 1)))⁻¹ ∧
      (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (k + 1)))⁻¹ ≤ Real.exp 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hb1, hb2⟩ := euler_qPochhammer_bound h0 h1
  obtain ⟨hi1, hi2⟩ := euler_qPochhammer_inv_bound h0 h1
  norm_num at hb1 hb2 hi1 hi2
  exact ⟨hb1, hb2, hi1, hi2⟩

end EulerQPochhammerBounds

end Combinatorics.QAnalogue
