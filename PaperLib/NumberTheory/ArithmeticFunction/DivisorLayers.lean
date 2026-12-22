/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.Zumkeller
public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.NumberTheory.FactorisationProperties

import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Stewart
import Mathlib.Data.Finset.NatDivisors

/-!
# Multiperfect, $k$-Layered, and Practical Numbers

Combinatorial and multiplicative divisor theory of multiperfect ($k$-perfect) numbers,
$k$-layered numbers (Joukar 2019; Mahanta–Saikia–Yaqubi 2020), interval-covering and
pseudoperfectness properties of practical numbers (`PaperLib.Nat.IsPractical` from
`PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic`; Srinivasan 1948; Stewart 1954;
Peng–Bhaskara Rao 2013), the Mahanta–Saikia–Yaqubi coprime product theorem generating $k$-layered
numbers from practical and $(k - 1)$-layered factors, and the classical Erdős–Sierpiński
equal-divisor-sum conjecture $\sigma_1(n + 1) = \sigma_1(n)$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Nat.IsKPerfect`: predicate asserting `0 < n` and `σ 1 n = k * n` (multiperfect numbers).
* `Nat.IsKLayered`: predicate asserting `0 < n`, `0 < k`, and that `n.divisors` admits a
  partition into `k` disjoint finsets `P i` each satisfying `k * (∑ d ∈ P i, d) = σ 1 n`.
* `Nat.ErdosSierpinskiConjecture`: open conjecture asserting that
  `{n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n}` is infinite.

## Main results

* `Nat.isKPerfect_one_iff`, `Nat.isKPerfect_two_iff_perfect`,
  `Nat.IsKPerfect.abundant_of_three_le`, `Nat.isKPerfect_succ_iff_sigma_one_eq_of_prime`:
  basic characterizations, abundancy for `3 ≤ k`, prime-shift criterion, and witnesses (`6`, `28`,
  `120`, `672`).
* `Nat.isKLayered_iff_div`, `Nat.isKLayered_iff_sum_eq`, `Nat.isKLayered_one_iff`,
  `Nat.isKLayered_two_iff_isZumkeller`, `Nat.Perfect.isZumkeller`, `Nat.Perfect.isKLayered_two`,
  `Nat.IsKLayered.pseudoperfect_of_isKPerfect`, `Nat.IsKLayered.mul_of_coprime`:
  exact-quotient and equal-sum characterizations, equivalence with Zumkeller numbers at `k = 2`,
  pseudoperfectness of `k`-perfect `k`-layered numbers, coprime multiplicative closure, and
  concrete witnesses and obstructions (`12`, `18`, `70`, `120`, `738`).
* `Nat.isPractical_iff_finset_subsetSum`, `Nat.IsPractical.Icc_subset_subsetSum_filter_le`,
  `Nat.isPractical_iff_Icc_subset_subsetSum`, `Nat.isPractical_iff_forall_divisors_le_sum_add_one`,
  `Nat.IsPractical.subsetSum_divisors_eq_Icc`,
  `Nat.IsPractical.Icc_subset_subsetSum_properDivisors`, `Nat.IsPractical.not_weird`:
  Stewart's prefix and full interval-covering characterizations of practical numbers and
  pseudoperfectness / non-weirdness.
* `Nat.IsPractical.isKLayered_mul`, `Nat.IsPractical.isZumkeller_mul`,
  `Nat.IsPractical.isZumkeller_of_even_sigma_one`: Mahanta–Saikia–Yaqubi coprime product theorem
  and Zumkeller specializations.
* `Nat.erdosSierpinskiConjecture_iff_sigma_one_succ_eq`,
  `Nat.erdosSierpinskiConjecture_iff_forall_exists_ge`, `Nat.not_prime_of_sigma_one_succ_eq`,
  `Nat.ErdosSierpinskiConjecture.infinite_composite_pairs`: equivalent formulations of the
  Erdős–Sierpiński conjecture, composite-pair property, and witnesses (`14`, `206`).

## References

* P. Erdős, *Some Unconventional Problems in Number Theory*, Math. Mag. **52** (1979), no. 2,
  67–70, `doi:10.1080/0025570x.1979.11976756`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, New York, 2004,
  `doi:10.1007/978-0-387-26677-0`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* D. R. Heath-Brown, *The divisor function at consecutive integers*, Mathematika **31** (1984),
  no. 1, 141–149, `doi:10.1112/s0025579300010743`.
* P. J. Mahanta, M. P. Saikia, and D. Yaqubi, *Some properties of Zumkeller numbers and
  $k$-layered numbers*, J. Number Theory **217** (2020), 218–236,
  `doi:10.1016/j.jnt.2020.05.003`.
* Y. Peng and K. P. S. Bhaskara Rao, *On Zumkeller numbers*, J. Number Theory **133** (2013),
  no. 4, 1135–1155, `doi:10.1016/j.jnt.2012.09.020`.
* B. M. Stewart, *Sums of distinct divisors*, Amer. J. Math. **76** (1954), no. 4, 779–785,
  `doi:10.2307/2372651`.
* A. Weingartner, *Practical numbers and the distribution of divisors*, Q. J. Math. **66** (2015),
  no. 2, 743–758, `doi:10.1093/qmath/hav006`.
* Amirali Fatehizadeh, *A generalization of the Erdős-Sierpiński conjecture*, arXiv:2605.21524
  (2026) (source licensed under CC BY 4.0).

## Tags

multiperfect numbers, k-layered numbers, Zumkeller numbers, practical numbers, divisor sums
-/

public section

namespace Nat

open Finset Function
open scoped ArithmeticFunction.sigma

/-! ### Multiperfect ($k$-Perfect) Numbers -/

section KPerfect

/-- A natural number `n` is *`k`-perfect* (or *multiperfect* of multiplicity `k`) if `0 < n`
and the sum of its positive divisors satisfies `σ 1 n = k * n`. -/
@[expose]
def IsKPerfect (n k : ℕ) : Prop :=
  0 < n ∧ σ 1 n = k * n
deriving Decidable

/-- Definitional equality for `Nat.IsKPerfect`. -/
theorem isKPerfect_def (n k : ℕ) : IsKPerfect n k = (0 < n ∧ σ 1 n = k * n) := rfl

/-- Characterization of `Nat.IsKPerfect`. -/
@[simp, grind =]
theorem isKPerfect_iff {n k : ℕ} : n.IsKPerfect k ↔ 0 < n ∧ σ 1 n = k * n := Iff.rfl

/-- Every `k`-perfect number is positive. -/
theorem IsKPerfect.pos {n k : ℕ} (h : n.IsKPerfect k) : 0 < n := h.1

/-- For a `k`-perfect number `n`, `σ 1 n = k * n`. -/
theorem IsKPerfect.sigma_one_eq {n k : ℕ} (h : n.IsKPerfect k) : σ 1 n = k * n := h.2

/-- If `n` is `k`-perfect, then `k` divides `σ 1 n`. -/
theorem IsKPerfect.dvd_sigma_one {n k : ℕ} (h : n.IsKPerfect k) : k ∣ σ 1 n := ⟨n, h.2⟩

/-- If `n` is `k`-perfect, then `n` divides `σ 1 n`. -/
theorem IsKPerfect.self_dvd_sigma_one {n k : ℕ} (h : n.IsKPerfect k) : n ∣ σ 1 n :=
  ⟨k, by rw [h.2, mul_comm]⟩

/-- The multiplicity `k` of any `k`-perfect number is positive. -/
theorem IsKPerfect.pos_right {n k : ℕ} (h : n.IsKPerfect k) : 0 < k := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : n = 0 := by simpa using h.2
    exact absurd h0 h.pos.ne'
  · exact Nat.pos_of_ne_zero hk

/-- `0` is not `k`-perfect for any `k`. -/
theorem not_isKPerfect_zero_left (k : ℕ) : ¬ (0 : ℕ).IsKPerfect k := fun h ↦ Nat.lt_irrefl 0 h.pos

/-- No natural number is `0`-perfect. -/
theorem not_isKPerfect_zero_right (n : ℕ) : ¬ n.IsKPerfect 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos_right

/-- A natural number `n` is `1`-perfect if and only if `n = 1`. -/
theorem isKPerfect_one_iff {n : ℕ} : n.IsKPerfect 1 ↔ n = 1 := by
  refine ⟨fun ⟨hn, hσ⟩ ↦ ?_, fun h ↦ by subst h; decide⟩
  rw [one_mul, ArithmeticFunction.sigma_one_apply,
    sum_divisors_eq_sum_properDivisors_add_self] at hσ
  by_contra hne
  have h1 : 1 ∈ n.properDivisors := one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have hle : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) h1
  omega

/-- A natural number `n` is `2`-perfect if and only if `n` is perfect (`Nat.Perfect`). -/
theorem isKPerfect_two_iff_perfect {n : ℕ} : n.IsKPerfect 2 ↔ n.Perfect := by
  refine ⟨fun ⟨hn, hσ⟩ ↦ ?_, fun hp ↦ ⟨hp.2, ?_⟩⟩
  · rw [ArithmeticFunction.sigma_one_apply] at hσ
    exact (perfect_iff_sum_divisors_eq_two_mul hn).mpr hσ
  · rw [ArithmeticFunction.sigma_one_apply]
    exact (perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp

/-- Every `k`-perfect number with `3 ≤ k` is abundant. -/
theorem IsKPerfect.abundant_of_three_le {n k : ℕ} (hk : 3 ≤ k) (h : n.IsKPerfect k) :
    n.Abundant := by
  rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply, h.2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) h.pos

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm, add_comm]

/-- For any prime `p` and any `k : ℕ`, `p + 1` is `k`-perfect if and only if
`σ 1 (p + 1) = k * σ 1 p`. -/
theorem isKPerfect_succ_iff_sigma_one_eq_of_prime {p k : ℕ} (hp : p.Prime) :
    (p + 1).IsKPerfect k ↔ σ 1 (p + 1) = k * σ 1 p := by
  rw [isKPerfect_iff, sigma_one_prime hp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_pos p, h⟩⟩

private theorem sigma_one_120 : σ 1 120 = 360 := by
  have h2 : σ 1 (2 ^ 3) = 15 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_two]; decide
  rw [show (120 : ℕ) = 2 ^ 3 * (3 * 5) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    h2, sigma_one_prime (by decide), sigma_one_prime (by decide)]
  norm_num

private theorem sigma_one_672 : σ 1 672 = 2016 := by
  have h2 : σ 1 (2 ^ 5) = 63 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_two]; decide
  rw [show (672 : ℕ) = 2 ^ 5 * (3 * 7) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    h2, sigma_one_prime (by decide), sigma_one_prime (by decide)]
  norm_num

/-- `6` is `2`-perfect. -/
theorem isKPerfect_six : (6 : ℕ).IsKPerfect 2 := by decide

/-- `28` is `2`-perfect. -/
theorem isKPerfect_twenty_eight : (28 : ℕ).IsKPerfect 2 := by decide

/-- `120` is `3`-perfect (the smallest triperfect number, `σ 1 120 = 360 = 3 * 120`). -/
theorem isKPerfect_one_hundred_twenty : (120 : ℕ).IsKPerfect 3 :=
  ⟨by norm_num, by rw [sigma_one_120]⟩

/-- `672` is `3`-perfect (`σ 1 672 = 2016 = 3 * 672`). -/
theorem isKPerfect_six_hundred_seventy_two : (672 : ℕ).IsKPerfect 3 :=
  ⟨by norm_num, by rw [sigma_one_672]⟩

end KPerfect

/-! ### Coprime Divisor-Product Helpers -/

section CoprimeDivisorHelpers

private theorem injOn_mul_of_coprime_subsets {m n : ℕ} (hcop : m.Coprime n)
    {S T : Finset ℕ} (hS : S ⊆ m.divisors) (hT : T ⊆ n.divisors) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) ((S ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  hcop.mul_injOn_divisors.mono (coe_subset.mpr (product_subset_product hS hT))

private theorem sum_image_mul_of_coprime_subsets {m n : ℕ} (hcop : m.Coprime n)
    {S T : Finset ℕ} (hS : S ⊆ m.divisors) (hT : T ⊆ n.divisors) :
    ∑ d ∈ (S ×ˢ T).image (fun p : ℕ × ℕ ↦ p.1 * p.2), d =
      (∑ a ∈ S, a) * (∑ b ∈ T, b) := by
  rw [sum_image (injOn_mul_of_coprime_subsets hcop hS hT), sum_product]
  have hinner : ∀ a ∈ S, ∑ b ∈ T, a * b = a * ∑ b ∈ T, b :=
    fun a _ ↦ (mul_sum T id a).symm
  rw [sum_congr rfl hinner, ← sum_mul]

private theorem disjoint_image_mul_of_coprime_subsets {m n : ℕ} (hcop : m.Coprime n)
    {S₁ S₂ T₁ T₂ : Finset ℕ} (hS₁ : S₁ ⊆ m.divisors) (hS₂ : S₂ ⊆ m.divisors)
    (hT₁ : T₁ ⊆ n.divisors) (hT₂ : T₂ ⊆ n.divisors)
    (hdisj : Disjoint (S₁ ×ˢ T₁) (S₂ ×ˢ T₂)) :
    Disjoint ((S₁ ×ˢ T₁).image (fun p : ℕ × ℕ ↦ p.1 * p.2))
      ((S₂ ×ˢ T₂).image (fun p : ℕ × ℕ ↦ p.1 * p.2)) := by
  rw [disjoint_left]
  intro d hd₁ hd₂
  rcases mem_image.mp hd₁ with ⟨p₁, hp₁, rfl⟩
  rcases mem_image.mp hd₂ with ⟨p₂, hp₂, heq⟩
  have hp₁' : p₁ ∈ ((m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    mem_coe.mpr (product_subset_product hS₁ hT₁ hp₁)
  have hp₂' : p₂ ∈ ((m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    mem_coe.mpr (product_subset_product hS₂ hT₂ hp₂)
  have hp_eq : p₁ = p₂ := hcop.mul_injOn_divisors hp₁' hp₂' heq.symm
  exact disjoint_left.mp hdisj hp₁ (hp_eq ▸ hp₂)

private theorem image_mul_divisors_eq (m n : ℕ) :
    (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) = (m * n).divisors := by
  rw [← Finset.mul_def, ← Nat.divisors_mul]

end CoprimeDivisorHelpers

/-! ### $k$-Layered Numbers -/

section KLayered

/-- A natural number `n` is *`k`-layered* if `0 < n`, `0 < k`, and its positive divisors admit
a partition into `k` pairwise disjoint finsets `P i` (`i : Fin k`) each satisfying
`k * (∑ d ∈ P i, d) = σ 1 n`. -/
@[expose]
def IsKLayered (n k : ℕ) : Prop :=
  0 < n ∧ 0 < k ∧ ∃ P : Fin k → Finset ℕ,
    Pairwise (Disjoint on P) ∧ univ.biUnion P = n.divisors ∧
      ∀ i : Fin k, k * (∑ d ∈ P i, d) = σ 1 n

/-- Definitional equality for `Nat.IsKLayered`. -/
theorem isKLayered_def (n k : ℕ) :
    IsKLayered n k = (0 < n ∧ 0 < k ∧ ∃ P : Fin k → Finset ℕ,
      Pairwise (Disjoint on P) ∧ univ.biUnion P = n.divisors ∧
        ∀ i : Fin k, k * (∑ d ∈ P i, d) = σ 1 n) := rfl

/-- Characterization of `Nat.IsKLayered`. -/
@[grind =]
theorem isKLayered_iff {n k : ℕ} :
    n.IsKLayered k ↔ 0 < n ∧ 0 < k ∧ ∃ P : Fin k → Finset ℕ,
      Pairwise (Disjoint on P) ∧ univ.biUnion P = n.divisors ∧
        ∀ i : Fin k, k * (∑ d ∈ P i, d) = σ 1 n := Iff.rfl

/-- Every `k`-layered number is positive. -/
theorem IsKLayered.pos {n k : ℕ} (h : n.IsKLayered k) : 0 < n := h.1

/-- The layer count `k` of a `k`-layered number is positive. -/
theorem IsKLayered.pos_right {n k : ℕ} (h : n.IsKLayered k) : 0 < k := h.2.1

/-- If `n` is `k`-layered, then `k` divides `σ 1 n`. -/
theorem IsKLayered.dvd_sigma_one {n k : ℕ} (h : n.IsKLayered k) : k ∣ σ 1 n := by
  rcases h with ⟨_, hk, P, _, _, hsum⟩
  exact ⟨∑ d ∈ P ⟨0, hk⟩, d, (hsum ⟨0, hk⟩).symm⟩

/-- Exact-quotient characterization of `k`-layered numbers: `n` is `k`-layered if and only if
`0 < n`, `0 < k`, `k ∣ σ 1 n`, and `n.divisors` admits a `k`-partition whose blocks each sum to
`σ 1 n / k`. -/
theorem isKLayered_iff_div {n k : ℕ} :
    n.IsKLayered k ↔ 0 < n ∧ 0 < k ∧ k ∣ σ 1 n ∧
      ∃ P : Fin k → Finset ℕ, Pairwise (Disjoint on P) ∧ univ.biUnion P = n.divisors ∧
        ∀ i : Fin k, ∑ d ∈ P i, d = σ 1 n / k := by
  constructor
  · intro h
    have hdvd : k ∣ σ 1 n := h.dvd_sigma_one
    rcases h with ⟨hn, hk, P, hdisj, hunion, hsum⟩
    refine ⟨hn, hk, hdvd, P, hdisj, hunion, fun i ↦ ?_⟩
    rw [← hsum i, Nat.mul_div_right _ hk]
  · rintro ⟨hn, hk, hdvd, P, hdisj, hunion, hsum⟩
    refine ⟨hn, hk, P, hdisj, hunion, fun i ↦ ?_⟩
    rw [hsum i, Nat.mul_div_cancel' hdvd]

/-- Equal-sums characterization of `k`-layered numbers: `n` is `k`-layered if and only if
`0 < n`, `0 < k`, and `n.divisors` admits a `k`-partition whose blocks all have equal sum. -/
theorem isKLayered_iff_sum_eq {n k : ℕ} :
    n.IsKLayered k ↔ 0 < n ∧ 0 < k ∧
      ∃ P : Fin k → Finset ℕ, Pairwise (Disjoint on P) ∧ univ.biUnion P = n.divisors ∧
        ∀ i j : Fin k, ∑ d ∈ P i, d = ∑ d ∈ P j, d := by
  constructor
  · rintro ⟨hn, hk, P, hdisj, hunion, hsum⟩
    refine ⟨hn, hk, P, hdisj, hunion, fun i j ↦ ?_⟩
    exact Nat.eq_of_mul_eq_mul_left hk ((hsum i).trans (hsum j).symm)
  · rintro ⟨hn, hk, P, hdisj, hunion, heq⟩
    refine ⟨hn, hk, P, hdisj, hunion, fun i ↦ ?_⟩
    have hpwd : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint P :=
      fun _ _ _ _ hab ↦ hdisj hab
    calc k * ∑ d ∈ P i, d
      _ = ∑ _j : Fin k, ∑ d ∈ P i, d := by simp [sum_const]
      _ = ∑ j : Fin k, ∑ d ∈ P j, d := sum_congr rfl fun j _ ↦ heq i j
      _ = ∑ d ∈ univ.biUnion P, d := (sum_biUnion hpwd).symm
      _ = σ 1 n := by rw [hunion, ArithmeticFunction.sigma_one_apply]

/-- Computable decidability of `Nat.IsKLayered` by searching `k`-tuples in
`n.divisors.powerset`. -/
instance instDecidableIsKLayered (n k : ℕ) : Decidable (n.IsKLayered k) :=
  decidable_of_iff
    (0 < n ∧ 0 < k ∧ ∃ Q : Fin k → {S : Finset ℕ // S ∈ n.divisors.powerset},
      (∀ i j : Fin k, i ≠ j → Disjoint (Q i).val (Q j).val) ∧
      univ.biUnion (fun i ↦ (Q i).val) = n.divisors ∧
      ∀ i : Fin k, k * (∑ d ∈ (Q i).val, d) = σ 1 n)
    (by
      rw [isKLayered_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨Q, hdisj, hunion, hsum⟩
        exact ⟨fun i ↦ (Q i).val, fun i j hij ↦ hdisj i j hij, hunion, hsum⟩
      · rintro ⟨P, hdisj, hunion, hsum⟩
        have hsub : ∀ i : Fin k, P i ∈ n.divisors.powerset := fun i ↦
          mem_powerset.mpr (hunion ▸ subset_biUnion_of_mem P (mem_univ i))
        exact ⟨fun i ↦ ⟨P i, hsub i⟩, fun i j hij ↦ hdisj hij, hunion, hsum⟩)

/-- `0` is not `k`-layered for any `k`. -/
theorem not_isKLayered_zero_left (k : ℕ) : ¬ (0 : ℕ).IsKLayered k :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- No natural number is `0`-layered. -/
theorem not_isKLayered_zero_right (n : ℕ) : ¬ n.IsKLayered 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos_right

/-- A natural number `n` is `1`-layered if and only if `0 < n`. -/
theorem isKLayered_one_iff {n : ℕ} : n.IsKLayered 1 ↔ 0 < n := by
  refine ⟨IsKLayered.pos, fun hn ↦ ⟨hn, Nat.one_pos, fun _ ↦ n.divisors, ?_, ?_, ?_⟩⟩
  · exact Subsingleton.pairwise
  · ext d; simp
  · intro _; simp [ArithmeticFunction.sigma_one_apply]

/-- A natural number `n` is `2`-layered if and only if `n` is a Zumkeller number. -/
theorem isKLayered_two_iff_isZumkeller {n : ℕ} : n.IsKLayered 2 ↔ n.IsZumkeller := by
  constructor
  · rintro ⟨hn, _, P, _, hunion, hsum⟩
    have hsub : P 0 ⊆ n.divisors := hunion ▸ subset_biUnion_of_mem P (mem_univ 0)
    exact isZumkeller_iff_sigma_one.mpr ⟨hn, P 0, hsub, hsum 0⟩
  · intro hz
    rcases isZumkeller_iff_exists_disjoint_union.mp hz with ⟨hn, A, B, hdisj, hunion, hAB⟩
    let P : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then A else B
    have hσ : σ 1 n = ∑ d ∈ A, d + ∑ d ∈ B, d := by
      rw [ArithmeticFunction.sigma_one_apply, ← hunion, sum_union hdisj]
    refine ⟨hn, by norm_num, P, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [Function.onFun, P]
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h ↦ hij (hi.trans h.symm)
        simp only [hi, ↓reduceIte, hj]
        exact hdisj
      · have hj : j = 0 := by omega
        simp only [hi, ↓reduceIte, hj]
        exact hdisj.symm
    · ext d
      simp only [mem_biUnion, mem_univ, true_and, P, ← hunion, mem_union]
      exact ⟨fun ⟨i, hi⟩ ↦ by by_cases h : i = 0 <;> simp_all,
        fun hd ↦ hd.elim (fun hA ↦ ⟨0, by simp [hA]⟩) (fun hB ↦ ⟨1, by simp [hB]⟩)⟩
    · intro i
      dsimp only [P]
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> omega

/-- Every perfect number is a Zumkeller number. -/
theorem Perfect.isZumkeller {n : ℕ} (h : n.Perfect) : n.IsZumkeller := by
  refine ⟨h.2, {n}, singleton_subset_iff.mpr (mem_divisors_self n h.2.ne'), ?_⟩
  rw [sum_singleton, (perfect_iff_sum_divisors_eq_two_mul h.2).mp h]

/-- Every perfect number is `2`-layered. -/
theorem Perfect.isKLayered_two {n : ℕ} (h : n.Perfect) : n.IsKLayered 2 :=
  isKLayered_two_iff_isZumkeller.mpr h.isZumkeller

/-- `12` is `2`-layered (Zumkeller) but not perfect, showing the converse of
`Nat.Perfect.isKLayered_two` does not hold. -/
theorem isKLayered_twelve_and_not_perfect :
    (12 : ℕ).IsKLayered 2 ∧ ¬ (12 : ℕ).Perfect :=
  ⟨isKLayered_two_iff_isZumkeller.mpr isZumkeller_twelve, by decide⟩

/-- Every `k`-layered number satisfies `k * n ≤ σ 1 n`. -/
theorem IsKLayered.mul_le_sigma_one {n k : ℕ} (h : n.IsKLayered k) : k * n ≤ σ 1 n := by
  rcases h with ⟨hn, _, P, _, hunion, hsum⟩
  have hn_mem : n ∈ univ.biUnion P := hunion ▸ mem_divisors_self n hn.ne'
  rcases mem_biUnion.mp hn_mem with ⟨i, _, hnPi⟩
  have hle : n ≤ ∑ d ∈ P i, d := single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hnPi
  calc k * n ≤ k * ∑ d ∈ P i, d := Nat.mul_le_mul_left k hle
    _ = σ 1 n := hsum i

/-- Every `k`-layered number with `2 ≤ k` is either perfect or abundant. -/
theorem IsKLayered.perfect_or_abundant_of_two_le {n k : ℕ} (hk : 2 ≤ k) (h : n.IsKLayered k) :
    n.Perfect ∨ n.Abundant := by
  have hle : 2 * n ≤ ∑ d ∈ n.divisors, d := by
    rw [← ArithmeticFunction.sigma_one_apply]
    exact (Nat.mul_le_mul_right n hk).trans h.mul_le_sigma_one
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inr (abundant_iff_sum_divisors.mpr hlt)
  · exact Or.inl ((perfect_iff_sum_divisors_eq_two_mul h.pos).mpr heq.symm)

/-- Every `k`-layered number with `3 ≤ k` is abundant. -/
theorem IsKLayered.abundant_of_three_le {n k : ℕ} (hk : 3 ≤ k) (h : n.IsKLayered k) :
    n.Abundant := by
  rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply]
  calc 2 * n < 3 * n := Nat.mul_lt_mul_of_pos_right (by omega) h.pos
    _ ≤ k * n := Nat.mul_le_mul_right n hk
    _ ≤ σ 1 n := h.mul_le_sigma_one

/-- Every `k`-perfect `k`-layered number with `2 ≤ k` is pseudoperfect. -/
theorem IsKLayered.pseudoperfect_of_isKPerfect {n k : ℕ} (hperf : n.IsKPerfect k)
    (hlay : n.IsKLayered k) (hk : 2 ≤ k) : n.Pseudoperfect := by
  rcases hlay with ⟨hn, hkpos, P, hdisj, hunion, hsum⟩
  have hn_mem : n ∈ univ.biUnion P := hunion ▸ mem_divisors_self n hn.ne'
  rcases mem_biUnion.mp hn_mem with ⟨i₀, _, hni₀⟩
  let j : Fin k := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, hkpos⟩
  have hji₀ : j ≠ i₀ := by
    intro heq
    have hval : j.val = i₀.val := congrArg Fin.val heq
    by_cases h0 : i₀.val = 0 <;> simp only [j, h0, ↓reduceIte] at hval <;> omega
  have hnj : n ∉ P j := disjoint_right.mp (hdisj hji₀) hni₀
  have hPj_div : P j ⊆ n.divisors := hunion ▸ subset_biUnion_of_mem P (mem_univ j)
  have hPj_prop : P j ⊆ n.properDivisors := fun d hd ↦ by
    have hd_mem := hPj_div hd
    have hd_ne : d ≠ n := fun heq ↦ hnj (heq ▸ hd)
    exact mem_properDivisors.mpr ⟨dvd_of_mem_divisors hd_mem,
      lt_of_le_of_ne (divisor_le hd_mem) hd_ne⟩
  have hPj_sum : ∑ d ∈ P j, d = n := by
    have hmul : k * (∑ d ∈ P j, d) = k * n := (hsum j).trans hperf.2
    exact Nat.eq_of_mul_eq_mul_left hkpos hmul
  exact ⟨hn, P j, hPj_prop, hPj_sum⟩

/-- Coprime multiplicative closure of `k`-layered numbers: if `m` is `k`-layered, `0 < n`, and
`m` is coprime to `n`, then `m * n` is `k`-layered. -/
theorem IsKLayered.mul_of_coprime {m n k : ℕ} (hm : m.IsKLayered k) (hn : 0 < n)
    (hcop : m.Coprime n) : (m * n).IsKLayered k := by
  rcases hm with ⟨hmpos, hkpos, P, hdisj, hunion, hsum⟩
  have hPsub : ∀ i : Fin k, P i ⊆ m.divisors := fun i ↦
    hunion ▸ subset_biUnion_of_mem P (mem_univ i)
  let Q : Fin k → Finset ℕ :=
    fun i ↦ (P i ×ˢ n.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2)
  refine ⟨Nat.mul_pos hmpos hn, hkpos, Q, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_image_mul_of_coprime_subsets hcop (hPsub i) (hPsub j)
      Subset.rfl Subset.rfl (disjoint_product.mpr (Or.inl (hdisj hij)))
  · apply Subset.antisymm
    · rw [← image_mul_divisors_eq]
      refine biUnion_subset.mpr fun i _ ↦ ?_
      exact image_subset_image (product_subset_product (hPsub i) Subset.rfl)
    · rw [← image_mul_divisors_eq]
      intro d hd
      rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
      rw [mem_product, ← hunion, mem_biUnion] at hab
      rcases hab with ⟨⟨i, _, haPi⟩, hb⟩
      exact mem_biUnion.mpr ⟨i, mem_univ i,
        mem_image.mpr ⟨(a, b), mem_product.mpr ⟨haPi, hb⟩, rfl⟩⟩
  · intro i
    rw [sum_image_mul_of_coprime_subsets hcop (hPsub i) Subset.rfl, ← mul_assoc, hsum i,
      ← ArithmeticFunction.sigma_one_apply n,
      ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]

/-- `120` is `3`-layered, witnessed explicitly by the divisor partition `{120}`,
`{60, 40, 20}`, and `{30, 24, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1}`. -/
theorem isKLayered_one_hundred_twenty_three : (120 : ℕ).IsKLayered 3 := by
  let P : Fin 3 → Finset ℕ := fun i ↦
    match i.val with
    | 0 => {120}
    | 1 => {60, 40, 20}
    | _ => {30, 24, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1}
  refine ⟨by norm_num, by norm_num, P, ?_, by decide, by rw [sigma_one_120]; decide⟩
  intro i j hij
  revert i j hij
  decide

/-- `70` is `2`-layered (witnessed by `{70, 2}` and `{35, 14, 10, 7, 5, 1}`) and weird (hence
not pseudoperfect), showing that `IsKPerfect` cannot be omitted in
`Nat.IsKLayered.pseudoperfect_of_isKPerfect`. -/
theorem isKLayered_seventy_two_and_weird : (70 : ℕ).IsKLayered 2 ∧ (70 : ℕ).Weird := by
  refine ⟨isKLayered_two_iff_isZumkeller.mpr ?_, weird_seventy⟩
  rw [isZumkeller_iff]
  refine ⟨by norm_num, {70, 2}, by decide, by decide⟩

/-- `70` is not `3`-layered (`3 * 70 = 210 > 144 = σ 1 70`). -/
theorem not_isKLayered_seventy_three : ¬ (70 : ℕ).IsKLayered 3 := by
  intro h
  have hle := h.mul_le_sigma_one
  have hσ : σ 1 70 = 144 := by decide
  omega

/-- `18` is abundant (`σ 1 18 = 39 > 36`) but not `2`-layered because `σ 1 18` is odd. -/
theorem not_isKLayered_eighteen_two : (18 : ℕ).Abundant ∧ ¬ (18 : ℕ).IsKLayered 2 := by
  refine ⟨by decide, fun h ↦ ?_⟩
  have hdvd : 2 ∣ σ 1 18 := h.dvd_sigma_one
  have hσ : σ 1 18 = 39 := by decide
  omega

/-- `738 = 2 * 3 ^ 2 * 41` is abundant and has even divisor sum `σ 1 738 = 1638`, yet is not
`2`-layered. -/
theorem not_isKLayered_seven_hundred_thirty_eight_two :
    (738 : ℕ).Abundant ∧ Even (σ 1 738) ∧ ¬ (738 : ℕ).IsKLayered 2 := by
  have hdiv18 : (18 : ℕ).divisors = {1, 2, 3, 6, 9, 18} := by decide
  have hdiv41 : (41 : ℕ).divisors = {1, 41} := (by decide : Nat.Prime 41).divisors
  have hdiv738 : (738 : ℕ).divisors = {1, 2, 3, 6, 9, 18, 41, 82, 123, 246, 369, 738} := by
    rw [show (738 : ℕ) = 18 * 41 by norm_num, Nat.divisors_mul, hdiv18, hdiv41]
    decide
  have hσ738 : σ 1 738 = 1638 := by
    rw [ArithmeticFunction.sigma_one_apply, hdiv738]
    decide
  refine ⟨?_, ⟨819, by omega⟩, fun hlay ↦ ?_⟩
  · rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply, hσ738]
    norm_num
  · rcases isZumkeller_iff_exists_disjoint_union.mp (isKLayered_two_iff_isZumkeller.mp hlay)
      with ⟨_, A, B, hdisj, hunion, hAB⟩
    have hsumAB : ∑ d ∈ A, d + ∑ d ∈ B, d = 1638 := by
      rw [← sum_union hdisj, hunion, ← ArithmeticFunction.sigma_one_apply, hσ738]
    have hmem : 738 ∈ A ∪ B := by rw [hunion, hdiv738]; decide
    have hex : ∃ Z ⊆ (738 : ℕ).divisors, 738 ∈ Z ∧ ∑ d ∈ Z, d = 819 := by
      rcases mem_union.mp hmem with hA | hB
      · exact ⟨A, hunion ▸ subset_union_left, hA, by omega⟩
      · exact ⟨B, hunion ▸ subset_union_right, hB, by omega⟩
    rcases hex with ⟨Z, hZsub, h738Z, hZsum⟩
    let Z' := Z.erase 738
    have hZ'sum : ∑ d ∈ Z', d = 81 := by
      have h1 : 738 + ∑ d ∈ Z', d = ∑ d ∈ Z, d := by simpa [Z'] using add_sum_erase Z id h738Z
      omega
    have hZ'sub : Z' ⊆ ({1, 2, 3, 6, 9, 18, 41} : Finset ℕ) := fun d hd ↦ by
      have hd_le : d ≤ 81 := hZ'sum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
      have hd_div : d ∈ ({1, 2, 3, 6, 9, 18, 41, 82, 123, 246, 369, 738} : Finset ℕ) :=
        hdiv738 ▸ hZsub (mem_of_mem_erase hd)
      simp only [mem_insert, mem_singleton] at hd_div ⊢
      omega
    have hle80 : ∑ d ∈ Z', d ≤ 80 := by
      calc ∑ d ∈ Z', d ≤ ∑ d ∈ ({1, 2, 3, 6, 9, 18, 41} : Finset ℕ), d :=
            sum_le_sum_of_subset hZ'sub
        _ = 80 := by decide
    omega

end KLayered

/-! ### Practical Number Interval-Covering and Pseudoperfectness -/

section Practical

open PaperLib.Nat (IsPractical isPractical_iff isPractical_iff_forall_le_sigma)

/-- Finset-level characterization of `PaperLib.Nat.IsPractical` in terms of `Finset.subsetSum`. -/
theorem isPractical_iff_finset_subsetSum {n : ℕ} :
    IsPractical n ↔ 0 < n ∧ ∀ m : ℕ, 1 ≤ m → m < n → m ∈ subsetSum n.divisors := by
  rw [isPractical_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hm1 hmn ↦ ?_, fun h m hm0 hmn ↦ ?_⟩
  · exact Finset.mem_subsetSum_iff.mpr (subsetSum_iff.mp (h m (by omega) hmn))
  · exact subsetSum_iff.mpr (Finset.mem_subsetSum_iff.mp (h m (by omega) hmn))

/-- Every divisor `d` of a practical number `n` is at most `1` plus the sum of all strictly
smaller positive divisors of `n`. -/
theorem IsPractical.le_sum_filter_lt_add_one {n d : ℕ} (hn : IsPractical n)
    (hd : d ∈ n.divisors) : d ≤ (∑ e ∈ n.divisors.filter (· < d), e) + 1 := by
  by_contra hgt
  set S_lt := n.divisors.filter (· < d)
  set m := (∑ e ∈ S_lt, e) + 1
  have hd_le : d ≤ n := divisor_le hd
  rcases subsetSum_iff.mp ((isPractical_iff.mp hn).2 m (by omega) (by omega)) with
    ⟨T, hTdiv, hTsum⟩
  have hTS : T ⊆ S_lt := fun x hx ↦ by
    have hxle : x ≤ m := hTsum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
    exact mem_filter.mpr ⟨hTdiv hx, by omega⟩
  have hle : m ≤ ∑ e ∈ S_lt, e := hTsum ▸ sum_le_sum_of_subset hTS
  omega

/-- Prefix interval-covering theorem for practical numbers: for any practical number `n` and
any cutoff `B : ℕ`, the subset sums of `n.divisors.filter (· ≤ B)` cover the entire integer
interval `[0, ∑ d ∈ n.divisors.filter (· ≤ B), d]`. -/
theorem IsPractical.Icc_subset_subsetSum_filter_le {n : ℕ} (hn : IsPractical n) (B : ℕ) :
    Icc 0 (∑ d ∈ n.divisors.filter (· ≤ B), d) ⊆
      subsetSum (n.divisors.filter (· ≤ B)) := by
  set D := n.divisors.filter (· ≤ B)
  have hstep : ∀ d ∈ D, d ≤ (0 - 0) + (∑ e ∈ D.filter (· < d), e) + 1 := fun d hd ↦ by
    have hd_mem : d ∈ n.divisors ∧ d ≤ B := mem_filter.mp hd
    have hfilt : D.filter (· < d) = n.divisors.filter (· < d) := by
      ext e; simp only [mem_filter, D]
      exact ⟨fun ⟨⟨he, _⟩, hlt⟩ ↦ ⟨he, hlt⟩, fun ⟨he, hlt⟩ ↦ ⟨⟨he, by omega⟩, hlt⟩⟩
    simpa [hfilt] using IsPractical.le_sum_filter_lt_add_one hn hd_mem.1
  have hcov := subsetSum_union_Icc_of_le_sum (A := ∅) (B := D) (L := 0) (U := 0)
    (fun m hm ↦ by rw [Icc_self, mem_singleton] at hm; subst hm; exact subsetSum_zero ∅)
    le_rfl (disjoint_empty_left _) hstep
  rw [empty_union, zero_add] at hcov
  exact fun m hm ↦ Finset.mem_subsetSum_iff.mpr (subsetSum_iff.mp (hcov m hm))

/-- Full interval-covering characterization (Stewart 1954): `n` is practical if and only if
`0 < n` and `Icc 0 (σ 1 n) ⊆ subsetSum n.divisors`. -/
theorem isPractical_iff_Icc_subset_subsetSum {n : ℕ} :
    IsPractical n ↔ 0 < n ∧ Icc 0 (σ 1 n) ⊆ subsetSum n.divisors := by
  rw [isPractical_iff_forall_le_sigma]
  refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · exact Finset.mem_subsetSum_iff.mpr (subsetSum_iff.mp (h m (mem_Icc.mp hm).2))
  · exact subsetSum_iff.mpr (Finset.mem_subsetSum_iff.mp (h (mem_Icc.mpr ⟨Nat.zero_le m, hm⟩)))

/-- Divisor-prefix criterion for practical numbers (Stewart 1954): `n` is practical if and only
if `0 < n` and every `d ∈ n.divisors` satisfies
`d ≤ (∑ e ∈ n.divisors.filter (· < d), e) + 1`. -/
theorem isPractical_iff_forall_divisors_le_sum_add_one {n : ℕ} :
    IsPractical n ↔
      0 < n ∧ ∀ d ∈ n.divisors, d ≤ (∑ e ∈ n.divisors.filter (· < d), e) + 1 := by
  refine ⟨fun hn ↦ ⟨hn.pos, fun d hd ↦ IsPractical.le_sum_filter_lt_add_one hn hd⟩, ?_⟩
  rintro ⟨hn, hstep⟩
  have hcov := subsetSum_union_Icc_of_le_sum (A := ∅) (B := n.divisors) (L := 0) (U := 0)
    (fun m hm ↦ by rw [Icc_self, mem_singleton] at hm; subst hm; exact subsetSum_zero ∅)
    le_rfl (disjoint_empty_left _) (fun d hd ↦ by simpa using hstep d hd)
  rw [empty_union, zero_add, ← ArithmeticFunction.sigma_one_apply] at hcov
  exact isPractical_iff_Icc_subset_subsetSum.mpr
    ⟨hn, fun m hm ↦ Finset.mem_subsetSum_iff.mpr (subsetSum_iff.mp (hcov m hm))⟩

/-- For a practical number `n`, the subset-sum finset of `n.divisors` equals the full interval
`Icc 0 (σ 1 n)`. -/
theorem IsPractical.subsetSum_divisors_eq_Icc {n : ℕ} (hn : IsPractical n) :
    subsetSum n.divisors = Icc 0 (σ 1 n) := by
  refine Subset.antisymm (fun m hm ↦ ?_) (isPractical_iff_Icc_subset_subsetSum.mp hn).2
  rcases Finset.mem_subsetSum_iff.mp hm with ⟨S, hS, rfl⟩
  rw [mem_Icc, ArithmeticFunction.sigma_one_apply]
  exact ⟨Nat.zero_le _, sum_le_sum_of_subset hS⟩

/-- For a practical number `n`, the subset sums of `n.properDivisors` cover the full interval
`Icc 0 (σ 1 n - n)`. -/
theorem IsPractical.Icc_subset_subsetSum_properDivisors {n : ℕ} (hn : IsPractical n) :
    Icc 0 (σ 1 n - n) ⊆ subsetSum n.properDivisors := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hfilt : n.divisors.filter (· ≤ n - 1) = n.properDivisors := by
    ext d
    simp only [mem_filter, mem_divisors, mem_properDivisors]
    exact ⟨fun ⟨⟨hd, _⟩, hle⟩ ↦ ⟨hd, Nat.lt_of_le_pred (Nat.pos_of_ne_zero hn0) hle⟩,
      fun ⟨hd, hlt⟩ ↦ ⟨⟨hd, hn0⟩, Nat.le_pred_of_lt hlt⟩⟩
  have hsum : ∑ d ∈ n.properDivisors, d = σ 1 n - n := by
    have h := sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← ArithmeticFunction.sigma_one_apply] at h
    omega
  have hcov := IsPractical.Icc_subset_subsetSum_filter_le hn (n - 1)
  rwa [hfilt, hsum] at hcov

/-- Every practical number `n ≥ 2` is even. -/
theorem IsPractical.even_of_two_le {n : ℕ} (hn : IsPractical n) (h2 : 2 ≤ n) : Even n :=
  hn.even_of_one_lt (by omega)

/-- Every practical number satisfying `2 * n ≤ σ 1 n` is pseudoperfect. -/
theorem IsPractical.pseudoperfect_of_two_mul_le_sigma_one {n : ℕ} (hn : IsPractical n)
    (hle : 2 * n ≤ σ 1 n) : n.Pseudoperfect := by
  have hmem : n ∈ subsetSum n.properDivisors :=
    IsPractical.Icc_subset_subsetSum_properDivisors hn (mem_Icc.mpr ⟨Nat.zero_le n, by omega⟩)
  exact ⟨hn.pos, Finset.mem_subsetSum_iff.mp hmem⟩

/-- Every practical number that is perfect or abundant is pseudoperfect. -/
theorem IsPractical.pseudoperfect_of_perfect_or_abundant {n : ℕ} (hn : IsPractical n)
    (hpa : n.Perfect ∨ n.Abundant) : n.Pseudoperfect := by
  rcases hpa with hp | ha
  · exact hp.pseudoperfect
  · refine IsPractical.pseudoperfect_of_two_mul_le_sigma_one hn ?_
    rw [ArithmeticFunction.sigma_one_apply]
    exact (abundant_iff_sum_divisors.mp ha).le

/-- No practical number is weird. -/
theorem IsPractical.not_weird {n : ℕ} (hn : IsPractical n) : ¬ n.Weird :=
  fun ⟨hab, hnp⟩ ↦ hnp (IsPractical.pseudoperfect_of_perfect_or_abundant hn (Or.inr hab))

/-- `18` is a practical number. -/
theorem isPractical_eighteen : IsPractical 18 := by decide

/-- `20` is a practical number. -/
theorem isPractical_twenty : IsPractical 20 := by decide

/-- `24` is a practical number. -/
theorem isPractical_twenty_four : IsPractical 24 := by decide

/-- `70` is not a practical number (since `70` is weird). -/
theorem not_isPractical_seventy : ¬ IsPractical 70 :=
  fun h ↦ IsPractical.not_weird h weird_seventy

end Practical

/-! ### Mahanta–Saikia–Yaqubi Generative Theorem -/

section Generative

open PaperLib.Nat (IsPractical)

/-- **Mahanta–Saikia–Yaqubi generative theorem**: if `n` is a practical number with `k ∣ σ 1 n`
and `x` is a `(k - 1)`-layered number coprime to `n`, then `n * x` is a `k`-layered number. -/
theorem IsPractical.isKLayered_mul {n x k : ℕ} (hn : IsPractical n) (hdvd : k ∣ σ 1 n)
    (hx : x.IsKLayered (k - 1)) (hcop : n.Coprime x) : (n * x).IsKLayered k := by
  rcases hx with ⟨hxpos, hk1pos, P, hPdisj, hPunion, hPsum⟩
  have hk2 : 2 ≤ k := by omega
  have hkpos : 0 < k := by omega
  rcases hdvd with ⟨q, hσn⟩
  have hmem : (k - 1) * q ∈ subsetSum n.divisors := by
    refine (isPractical_iff_Icc_subset_subsetSum.mp hn).2 (mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩)
    rw [hσn]
    exact Nat.mul_le_mul_right q (by omega)
  rcases Finset.mem_subsetSum_iff.mp hmem with ⟨A, hAsub, hAsum⟩
  set B : Finset ℕ := n.divisors \ A
  have hBsub : B ⊆ n.divisors := sdiff_subset
  have hABdisj : Disjoint A B := disjoint_sdiff
  have hABunion : A ∪ B = n.divisors := union_sdiff_of_subset hAsub
  have hBsum : ∑ a ∈ B, a = q := by
    have hadd := sum_sdiff hAsub (f := id)
    dsimp only [id] at hadd
    have hkq : q + (k - 1) * q = k * q := by
      calc q + (k - 1) * q = (k - 1 + 1) * q := by ring
        _ = k * q := by rw [Nat.sub_add_cancel (by omega)]
    rw [← ArithmeticFunction.sigma_one_apply, hσn, hAsum, ← hkq] at hadd
    exact Nat.add_right_cancel hadd
  have hPsub : ∀ i : Fin (k - 1), P i ⊆ x.divisors := fun i ↦
    hPunion ▸ subset_biUnion_of_mem P (mem_univ i)
  let mulPair : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  let Q : Fin k → Finset ℕ := fun j ↦
    if hj : j.val < k - 1 then
      (A ×ˢ P ⟨j.val, hj⟩).image mulPair
    else
      (B ×ˢ x.divisors).image mulPair
  refine ⟨Nat.mul_pos hn.pos hxpos, hkpos, Q, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [Function.onFun, Q]
    split_ifs with hi hj hj
    · have hij' : (⟨i.val, hi⟩ : Fin (k - 1)) ≠ ⟨j.val, hj⟩ :=
        fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h))
      exact disjoint_image_mul_of_coprime_subsets hcop hAsub hAsub (hPsub _) (hPsub _)
        (disjoint_product.mpr (Or.inr (hPdisj hij')))
    · exact disjoint_image_mul_of_coprime_subsets hcop hAsub hBsub (hPsub _) Subset.rfl
        (disjoint_product.mpr (Or.inl hABdisj))
    · exact disjoint_image_mul_of_coprime_subsets hcop hBsub hAsub Subset.rfl (hPsub _)
        (disjoint_product.mpr (Or.inl hABdisj.symm))
    · exfalso
      exact hij (Fin.ext (by omega))
  · apply Subset.antisymm
    · rw [← image_mul_divisors_eq]
      refine biUnion_subset.mpr fun j _ ↦ ?_
      dsimp only [Q]
      split_ifs with hj
      · exact image_subset_image (product_subset_product hAsub (hPsub _))
      · exact image_subset_image (product_subset_product hBsub Subset.rfl)
    · rw [← image_mul_divisors_eq]
      intro d hd
      rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
      rw [mem_product, ← hABunion, mem_union] at hab
      rcases hab with ⟨haA | haB, hbx⟩
      · rw [← hPunion, mem_biUnion] at hbx
        rcases hbx with ⟨i, _, hbPi⟩
        let j : Fin k := ⟨i.val, by omega⟩
        refine mem_biUnion.mpr ⟨j, mem_univ j, ?_⟩
        have hj : j.val < k - 1 := i.isLt
        simp only [Q, hj, ↓reduceDIte]
        exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨haA, hbPi⟩, rfl⟩
      · let j : Fin k := ⟨k - 1, by omega⟩
        refine mem_biUnion.mpr ⟨j, mem_univ j, ?_⟩
        have hj : ¬ j.val < k - 1 := Nat.lt_irrefl (k - 1)
        simp only [Q, hj, ↓reduceDIte]
        exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨haB, hbx⟩, rfl⟩
  · intro j
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hσn]
    dsimp only [Q]
    split_ifs with hj
    · rw [sum_image_mul_of_coprime_subsets hcop hAsub (hPsub _), hAsum]
      calc k * ((k - 1) * q * ∑ b ∈ P ⟨j.val, hj⟩, b)
        _ = k * q * ((k - 1) * ∑ b ∈ P ⟨j.val, hj⟩, b) := by ring
        _ = k * q * σ 1 x := by rw [hPsum ⟨j.val, hj⟩]
    · rw [sum_image_mul_of_coprime_subsets hcop hBsub Subset.rfl, hBsum,
        ← ArithmeticFunction.sigma_one_apply x, mul_assoc]

/-- Specialization of `Nat.IsPractical.isKLayered_mul` to `k = 2`: if `n` is a practical number
with `Even (σ 1 n)` and `x` is a positive integer coprime to `n`, then `n * x` is a Zumkeller
number. -/
theorem IsPractical.isZumkeller_mul {n x : ℕ} (hn : IsPractical n) (heven : Even (σ 1 n))
    (hx : 0 < x) (hcop : n.Coprime x) : (n * x).IsZumkeller :=
  isKLayered_two_iff_isZumkeller.mp <|
    IsPractical.isKLayered_mul hn (even_iff_two_dvd.mp heven) (isKLayered_one_iff.mpr hx) hcop

/-- Every practical number whose divisor sum `σ 1 n` is even is a Zumkeller number. -/
theorem IsPractical.isZumkeller_of_even_sigma_one {n : ℕ} (hn : IsPractical n)
    (heven : Even (σ 1 n)) : n.IsZumkeller := by
  simpa using IsPractical.isZumkeller_mul hn heven Nat.one_pos (Nat.coprime_one_right n)

end Generative

/-! ### Classical Erdős–Sierpiński Conjecture -/

section ErdosSierpinski

/-- The **Erdős–Sierpiński conjecture** (Erdős; Sierpiński; cf. Erdős–Pomerance–Sárközy 1987,
Guy–Shanks 1974) asserts that there exist infinitely many positive integers `n` (`1 ≤ n`)
satisfying `σ 1 (n + 1) = σ 1 n`. -/
@[expose]
def ErdosSierpinskiConjecture : Prop :=
  {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n}.Infinite

/-- Definitional equality for `Nat.ErdosSierpinskiConjecture`. -/
theorem erdosSierpinskiConjecture_def :
    ErdosSierpinskiConjecture = {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n}.Infinite := rfl

/-- Characterization of `Nat.ErdosSierpinskiConjecture`. -/
@[simp, grind =]
theorem erdosSierpinskiConjecture_iff :
    ErdosSierpinskiConjecture ↔ {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n}.Infinite := Iff.rfl

/-- Since `σ 1 1 = 1 ≠ 0 = σ 1 0`, dropping the guard `1 ≤ n` leaves the solution set of
`σ 1 (n + 1) = σ 1 n` unchanged. -/
theorem setOf_one_le_and_sigma_one_succ_eq :
    {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n} = {n : ℕ | σ 1 (n + 1) = σ 1 n} := by
  ext n
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro h
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
  · omega

/-- Equivalent formulation of `Nat.ErdosSierpinskiConjecture` omitting `1 ≤ n`. -/
theorem erdosSierpinskiConjecture_iff_sigma_one_succ_eq :
    ErdosSierpinskiConjecture ↔ {n : ℕ | σ 1 (n + 1) = σ 1 n}.Infinite := by
  rw [erdosSierpinskiConjecture_iff, setOf_one_le_and_sigma_one_succ_eq]

/-- Unboundedness characterization of `Nat.ErdosSierpinskiConjecture`. -/
theorem erdosSierpinskiConjecture_iff_forall_exists_ge :
    ErdosSierpinskiConjecture ↔ ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n := by
  rw [erdosSierpinskiConjecture_iff, Set.infinite_iff_exists_gt]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h N ↦ let ⟨n, hn, hgt⟩ := h N; ⟨n, hgt.le, hn⟩,
    fun h N ↦ let ⟨n, hge, hn⟩ := h (N + 1); ⟨n, hn, by omega⟩⟩

/-- For every natural number `n` satisfying `σ 1 (n + 1) = σ 1 n`, we have `2 ≤ n` and neither
`n` nor `n + 1` is prime. -/
theorem not_prime_of_sigma_one_succ_eq {n : ℕ} (h : σ 1 (n + 1) = σ 1 n) :
    2 ≤ n ∧ ¬ n.Prime ∧ ¬ (n + 1).Prime := by
  have hn2 : 2 ≤ n := by
    rcases n with _ | _ | n
    · simp at h
    · exfalso; revert h; decide
    · omega
  refine ⟨hn2, fun hpn ↦ ?_, fun hps ↦ ?_⟩
  · have hσn : σ 1 n = n + 1 := sigma_one_prime hpn
    have hsub : ({1, n + 1} : Finset ℕ) ⊆ (n + 1).divisors := fun d hd ↦ by
      rcases mem_insert.mp hd with rfl | hd'
      · exact one_mem_divisors.mpr (by omega)
      · exact mem_singleton.mp hd' ▸ mem_divisors_self (n + 1) (by omega)
    have hge : n + 2 ≤ σ 1 (n + 1) := by
      rw [ArithmeticFunction.sigma_one_apply]
      calc n + 2 = ∑ d ∈ ({1, n + 1} : Finset ℕ), d := by rw [sum_pair (by omega)]; omega
        _ ≤ ∑ d ∈ (n + 1).divisors, d := sum_le_sum_of_subset hsub
    omega
  · have hσs : σ 1 (n + 1) = n + 2 := sigma_one_prime hps
    rcases eq_or_lt_of_le hn2 with rfl | hgt2
    · exfalso; revert h; decide
    · rcases hps.odd_of_ne_two (by omega) with ⟨r, hr⟩
      have hdvd2 : 2 ∣ n := ⟨r, by omega⟩
      have hsub : ({1, 2, n} : Finset ℕ) ⊆ n.divisors := fun d hd ↦ by
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | hd'
        · exact one_mem_divisors.mpr (by omega)
        · exact mem_divisors.mpr ⟨hdvd2, by omega⟩
        · exact hd' ▸ mem_divisors_self n (by omega)
      have hge : n + 3 ≤ σ 1 n := by
        rw [ArithmeticFunction.sigma_one_apply]
        calc n + 3 = ∑ d ∈ ({1, 2, n} : Finset ℕ), d := by
              rw [sum_insert (by simp; omega), sum_pair (by omega)]; omega
          _ ≤ ∑ d ∈ n.divisors, d := sum_le_sum_of_subset hsub
      omega

/-- Under the Erdős–Sierpiński conjecture, there exist infinitely many integers `n ≥ 2` such
that both `n` and `n + 1` are non-prime and `σ 1 (n + 1) = σ 1 n`. -/
theorem ErdosSierpinskiConjecture.infinite_composite_pairs (h : ErdosSierpinskiConjecture) :
    {n : ℕ | 2 ≤ n ∧ ¬ n.Prime ∧ ¬ (n + 1).Prime ∧ σ 1 (n + 1) = σ 1 n}.Infinite := by
  rw [erdosSierpinskiConjecture_iff] at h
  refine h.mono ?_
  rintro n ⟨_, hσ⟩
  obtain ⟨hn2, hnp, hnsp⟩ := not_prime_of_sigma_one_succ_eq hσ
  exact ⟨hn2, hnp, hnsp, hσ⟩

/-- First Erdős–Sierpiński witness `n = 14`: `σ 1 15 = 24 = σ 1 14`. -/
theorem sigma_one_succ_eq_fourteen : σ 1 15 = 24 ∧ σ 1 14 = 24 ∧ σ 1 (14 + 1) = σ 1 14 := by
  decide

/-- Second Erdős–Sierpiński witness `n = 206`: `σ 1 207 = 312 = σ 1 206`. -/
theorem sigma_one_succ_eq_two_hundred_six :
    σ 1 207 = 312 ∧ σ 1 206 = 312 ∧ σ 1 (206 + 1) = σ 1 206 := by
  have h206 : σ 1 206 = 312 := by
    rw [show (206 : ℕ) = 2 * 103 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_prime prime_two, sigma_one_prime (by decide)]
    norm_num
  have h207 : σ 1 207 = 312 := by
    have h9 : σ 1 (3 ^ 2) = 13 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide
    rw [show (207 : ℕ) = 3 ^ 2 * 23 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      h9, sigma_one_prime (by decide)]
    norm_num
  exact ⟨h207, h206, h207.trans h206.symm⟩

/-- The Erdős–Sierpiński solution set `{n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n}` is nonempty. -/
theorem nonempty_setOf_sigma_one_succ_eq :
    {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = σ 1 n}.Nonempty :=
  ⟨14, by norm_num, sigma_one_succ_eq_fourteen.2.2⟩

end ErdosSierpinski

end Nat
