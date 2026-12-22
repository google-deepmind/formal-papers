module

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic

import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters

/-!
# The Maynard–Tao Prime Clusters Theorem, Bounded Prime Gaps, and Prime Differences

This module proves the Maynard–Tao prime clusters theorem
(`Nat.maynard_tao_admissible_prime_clusters`) unconditionally under standard Lean axioms on
prime-admissible finite subsets of `ℕ` by specializing the arithmetic-progression prime-cluster
theorem (`Nat.maynard_tao_admissible_prime_clusters_modEq`) at modulus `W₀ = 1` and residue
`b₀ = 0`, and derives its classical consequences:
* **Maynard–Tao prime clusters (`Nat.maynard_tao_admissible_prime_clusters`)**: for every `m : ℕ`,
  there exists `k ≥ m` such that every prime-admissible `H : Finset ℕ` of cardinality `k` yields at
  least `m` primes in `n + H` for arbitrarily large `n` (Maynard 2015; Tao; Polymath8b 2014);
* **Monotone cardinality form (`Nat.maynard_tao_admissible_prime_clusters_ge`)**: extension from
  `H.card = k` to `k ≤ H.card` by downward subset heredity of `Finset.IsPrimeAdmissible`;
* **Bounded-length prime clusters and bounded prime gaps** (`Nat.exists_bounded_prime_cluster`,
  `Nat.exists_bounded_prime_gap`): existence of `B ≥ 1` such that `[n, n + B]` contains at least
  `m` primes for infinitely many `n`, and existence of `B ≥ 2` such that arbitrarily large prime
  pairs `p < q` satisfy `q ≤ p + B`;
* **Huang–Wu prime-difference theorem**
  (`Int.exists_forall_finset_card_exists_sub_mem_primeSet_sub_self`): existence of `r ≥ 3` such
  that every `r`-element subset `S ⊆ ℕ` determines a positive difference in
  `Int.primeSet - Int.primeSet` (Huang–Wu 2017).

Elementary base cases (`m = 0, 1`), parity obstructions (`7 ∉ Int.primeSet - Int.primeSet` and the
`2`-element obstruction `{1, 8}`), and hypothesis-sharpness counterexamples proved under standard
Lean axioms live in `PaperLib.NumberTheory.BoundedPrimeGaps.Basic`.

## Main declarations

* `Nat.maynard_tao_admissible_prime_clusters`: unconditional Maynard–Tao prime clusters theorem.
* `Nat.maynard_tao_admissible_prime_clusters_ge`: monotone cardinality corollary (`k ≤ H.card`).
* `Nat.exists_bounded_prime_cluster`: bounded-diameter prime `m`-clusters (`1 ≤ m`).
* `Nat.exists_bounded_prime_gap`: bounded gaps between primes (`2 ≤ B`).
* `Int.exists_forall_finset_card_exists_sub_mem_primeSet_sub_self`: Huang–Wu prime-difference
  intersection theorem (`3 ≤ r`).

## References

* Sayan Goswami, *Product of difference sets of set of primes*, arXiv:2211.08994 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### 1. The Maynard–Tao Prime Clusters Theorem and Bounded Prime Gaps -/

namespace Nat

/-- **Maynard–Tao Prime Clusters Theorem** (J. Maynard, *Ann. of Math.* (2) 181 (2015), no. 1,
383–413; Polymath8b, *Res. Math. Sci.* 1 (2014), Art. 12): for every `m : ℕ`, there exists a
finite tuple size `k ≥ m` such that for every prime-admissible finite set `H ⊆ ℕ` of cardinality
`k` and every threshold `N : ℕ`, there exists `n ≥ N` for which at least `m` elements of
`{n + h : h ∈ H}` are prime. -/
theorem maynard_tao_admissible_prime_clusters (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∀ H : Finset ℕ, H.card = k → H.IsPrimeAdmissible →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  obtain ⟨k, hmk, hk⟩ := maynard_tao_admissible_prime_clusters_modEq m
  refine ⟨k, hmk, fun H hcard hadm N ↦ ?_⟩
  obtain ⟨n, hnN, _, hm⟩ :=
    hk H hcard hadm (W₀ := 1) (b₀ := 0) le_rfl (fun _ _ ↦ Nat.coprime_one_right _) N
  exact ⟨n, hnN, hm⟩

/-- Monotone cardinality form of the Maynard–Tao prime clusters theorem: for every `m : ℕ`, there
exists `k ≥ m` such that every prime-admissible finite set `H ⊆ ℕ` with `k ≤ H.card` produces at
least `m` primes in `n + H` for arbitrarily large `n`. -/
theorem maynard_tao_admissible_prime_clusters_ge (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  obtain ⟨k, hmk, hk⟩ := maynard_tao_admissible_prime_clusters m
  refine ⟨k, hmk, fun H hcard hadm N ↦ ?_⟩
  obtain ⟨H₀, hsub, hcard₀⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨n, hnN, hm⟩ := hk H₀ hcard₀ (hadm.subset hsub) N
  exact ⟨n, hnN, hm.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))⟩

/-- **Bounded-length prime clusters**: for every `m ≥ 1`, there exists an interval length `B ≥ 1`
such that for every `N : ℕ`, some discrete interval `Finset.Icc n (n + B)` with `N ≤ n` contains at
least `m` primes. -/
theorem exists_bounded_prime_cluster {m : ℕ} (hm : 1 ≤ m) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m ≤ ((Finset.Icc n (n + B)).filter Nat.Prime).card := by
  obtain ⟨k, hmk, hk⟩ := maynard_tao_admissible_prime_clusters m
  obtain ⟨H, hcard, hadm⟩ := exists_isPrimeAdmissible_card_eq k
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  let B := max 1 (H.max' hne)
  refine ⟨B, le_max_left 1 _, fun N ↦ ?_⟩
  obtain ⟨n, hnN, hm_card⟩ := hk H hcard hadm N
  refine ⟨n, hnN, ?_⟩
  have hsub : (H.filter (fun h ↦ Nat.Prime (n + h))).image (fun h ↦ n + h) ⊆
      (Finset.Icc n (n + B)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h, hh_filt, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hhH, hh_prime⟩ := Finset.mem_filter.mp hh_filt
    have hh_le : h ≤ B := (H.le_max' h hhH).trans (le_max_right 1 _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hh_prime⟩
  have hinj : Function.Injective (fun h : ℕ ↦ n + h) := add_right_injective n
  calc
    m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := hm_card
    _ = ((H.filter (fun h ↦ Nat.Prime (n + h))).image (fun h ↦ n + h)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Icc n (n + B)).filter Nat.Prime).card := Finset.card_le_card hsub

/-- **Bounded gaps between primes** (Y. Zhang, *Ann. of Math.* (2) 179 (2014), 1121–1174;
J. Maynard, *Ann. of Math.* (2) 181 (2015), 383–413; Polymath8b, *Res. Math. Sci.* 1 (2014),
Art. 12): there exists an integer `B ≥ 2` such that for every `N : ℕ`, there exist primes `p` and
`q` satisfying `N ≤ p`, `p < q`, and `q ≤ p + B`. -/
theorem exists_bounded_prime_gap :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q ≤ p + B ∧ p.Prime ∧ q.Prime := by
  obtain ⟨B₀, _, hB₀⟩ := exists_bounded_prime_cluster (m := 2) (by decide)
  refine ⟨max 2 B₀, le_max_left 2 B₀, fun N ↦ ?_⟩
  obtain ⟨n, hnN, hcard⟩ := hB₀ N
  let P := (Finset.Icc n (n + B₀)).filter Nat.Prime
  have hcard_gt : 1 < P.card := lt_of_lt_of_le (by decide) hcard
  obtain ⟨a, haP, b, hbP, hab⟩ := Finset.one_lt_card.mp hcard_gt
  let p := min a b
  let q := max a b
  have hpP : p ∈ P := by
    rcases min_choice a b with hmin | hmin <;> simpa only [p, hmin]
  have hqP : q ∈ P := by
    rcases max_choice a b with hmax | hmax <;> simpa only [q, hmax]
  obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hpP
  obtain ⟨hqIcc, hqPrime⟩ := Finset.mem_filter.mp hqP
  obtain ⟨hnp, _⟩ := Finset.mem_Icc.mp hpIcc
  obtain ⟨_, hqnB⟩ := Finset.mem_Icc.mp hqIcc
  have hpq : p < q := min_lt_max.mpr hab
  have hB₀_le : B₀ ≤ max 2 B₀ := le_max_right 2 B₀
  exact ⟨p, q, hnN.trans hnp, hpq, by omega, hpPrime, hqPrime⟩

end Nat

/-! ### 2. The Huang–Wu Prime-Difference Theorem -/

namespace Int

/-- **Huang–Wu Prime-Difference Theorem** (W. Huang and X. Wu, *Proc. Amer. Math. Soc.* 145 (2017),
no. 9, 3787–3793): there exists an integer `r ≥ 3` such that every `r`-element subset `S ⊆ ℕ`
contains two elements `t < s` whose difference `s - t` belongs to the prime difference set
`Int.primeSet - Int.primeSet`. -/
theorem exists_forall_finset_card_exists_sub_mem_primeSet_sub_self :
    ∃ r : ℕ, 3 ≤ r ∧ ∀ S : Finset ℕ, S.card = r →
      ∃ s ∈ S, ∃ t ∈ S, t < s ∧ ((s : ℤ) - (t : ℤ)) ∈ Int.primeSet - Int.primeSet := by
  obtain ⟨k, hk2, hk⟩ := Nat.maynard_tao_admissible_prime_clusters 2
  let r := primorial k * (k - 1) + 1
  have hprim_ge : 2 ≤ primorial k := by
    have hmono := primorial_mono hk2
    rwa [primorial_two] at hmono
  have hr3 : 3 ≤ r := by
    have hmul : 2 * 1 ≤ primorial k * (k - 1) := Nat.mul_le_mul hprim_ge (by omega)
    dsimp only [r]
    omega
  refine ⟨r, hr3, fun S hS ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hS_ge : primorial k * (k - 1) + 1 ≤ S.card := by omega
  obtain ⟨t₀, _, T, hTS, hTcard, ht₀_le, hadm⟩ :=
    Finset.exists_translate_isPrimeAdmissible_of_primorial hk1 hS_ge
  let H := T.image (· - t₀)
  have hHcard : H.card = k := by
    dsimp only [H]
    rw [Finset.card_image_of_injOn]
    · exact hTcard
    · intro u₁ hu₁ u₂ hu₂ hsub
      dsimp only at hsub
      have h1 := ht₀_le u₁ hu₁
      have h2 := ht₀_le u₂ hu₂
      omega
  obtain ⟨n, _, hprime_card⟩ := hk H hHcard hadm 0
  have hcard_gt : 1 < (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
    lt_of_lt_of_le (by decide) hprime_card
  obtain ⟨h₁, hh₁, h₂, hh₂, hh_ne⟩ := Finset.one_lt_card.mp hcard_gt
  obtain ⟨hh₁H, hp₁⟩ := Finset.mem_filter.mp hh₁
  obtain ⟨hh₂H, hp₂⟩ := Finset.mem_filter.mp hh₂
  obtain ⟨u₁, hu₁T, rfl⟩ := Finset.mem_image.mp hh₁H
  obtain ⟨u₂, hu₂T, rfl⟩ := Finset.mem_image.mp hh₂H
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ hh_ne (heq ▸ rfl)
  let t := min u₁ u₂
  let s := max u₁ u₂
  have htT : t ∈ T := by
    rcases min_choice u₁ u₂ with hmin | hmin <;> simpa only [t, hmin]
  have hsT : s ∈ T := by
    rcases max_choice u₁ u₂ with hmax | hmax <;> simpa only [s, hmax]
  have hts : t < s := min_lt_max.mpr hu_ne
  have hs_prime : Nat.Prime (n + (s - t₀)) := by
    rcases max_choice u₁ u₂ with hmax | hmax <;> simpa only [s, hmax]
  have ht_prime : Nat.Prime (n + (t - t₀)) := by
    rcases min_choice u₁ u₂ with hmin | hmin <;> simpa only [t, hmin]
  have ht_ge : t₀ ≤ t := ht₀_le t htT
  have hs_ge : t₀ ≤ s := ht₀_le s hsT
  refine ⟨s, hTS hsT, t, hTS htT, hts, mem_primeSet_sub_self_iff.mpr
    ⟨n + (s - t₀), n + (t - t₀), hs_prime, ht_prime, by omega⟩⟩

end Int
