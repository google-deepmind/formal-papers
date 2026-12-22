module

public import PaperLib.NumberTheory.ArithmeticFunction.Zumkeller
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct

/-!
# Primitive Weird Numbers and Open Conjectures on Weird Numbers

Arithmetic theory of primitive weird natural numbers built on Mathlib's `Nat.Weird`,
`Nat.Pseudoperfect`, `Nat.Abundant`, and `Nat.Deficient`, reusing
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct`
(`Nat.PrimitiveNonDeficient`) and `PaperLib.NumberTheory.ArithmeticFunction.Zumkeller`
(`Nat.SubsetSum`).

## Main declarations

- Predicate, unfolding API, and decidability: `Nat.PrimitiveWeird`, `Nat.primitiveWeird_def`,
  `Nat.primitiveWeird_iff`, `Nat.primitiveWeird_iff_forall_dvd`,
  `Nat.instDecidablePredPrimitiveWeird`, and projection lemmas.
- Excess subset-sum and primitivity characterizations:
  `Nat.weird_iff_abundant_and_not_subsetSum_abundance`,
  `Nat.abundant_weird_iff_not_subsetSum_abundance`,
  `Nat.primitiveWeird_iff_weird_and_primitiveNonDeficient`,
  `Nat.Weird.mul_prime_of_sigma_lt`.
- Basic exclusions and witnesses: `Nat.not_primitiveWeird_zero`, `Nat.not_primitiveWeird_one`,
  `Nat.not_primitiveWeird_prime_pow`, `Nat.primitiveWeird_seventy`, `Nat.exists_primitiveWeird`,
  `Nat.exists_weird_not_primitiveWeird`.
- Canonical open conjectures: `Nat.InfinitelyManyPrimitiveWeirdConjecture`,
  `Nat.WeirdAbundancyBoundedConjecture`.

## References

* Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, Maurizio Parton, *Primitive abundant and
  weird numbers with many prime factors*, arXiv:1802.07178 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma

section DefinitionAndAPI

/-- A natural number `n` is *primitive weird* if it is weird (`Nat.Weird n`) and no proper
divisor of `n` is weird. -/
@[expose] def PrimitiveWeird (n : ℕ) : Prop :=
  n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird

/-- Definitional unfolding of `Nat.PrimitiveWeird`. -/
theorem primitiveWeird_def (n : ℕ) :
    PrimitiveWeird n = (n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird) := rfl

/-- Characterization of `Nat.PrimitiveWeird`. -/
theorem primitiveWeird_iff {n : ℕ} :
    PrimitiveWeird n ↔ n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird := Iff.rfl

/-- Divisibility characterization of `Nat.PrimitiveWeird`. -/
theorem primitiveWeird_iff_forall_dvd {n : ℕ} :
    PrimitiveWeird n ↔ n.Weird ∧ ∀ d : ℕ, d ∣ n → d < n → ¬ d.Weird := by
  rw [primitiveWeird_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h d hd hlt
    exact h d (mem_properDivisors.mpr ⟨hd, hlt⟩)
  · intro h d hd
    rw [mem_properDivisors] at hd
    exact h d hd.1 hd.2

/-- Computable decidability instance for `Nat.PrimitiveWeird`. -/
instance instDecidablePredPrimitiveWeird : DecidablePred PrimitiveWeird :=
  fun _ ↦ decidable_of_iff' _ primitiveWeird_iff

/-- A primitive weird number is weird. -/
theorem PrimitiveWeird.weird {n : ℕ} (h : PrimitiveWeird n) : n.Weird :=
  (primitiveWeird_iff.mp h).1

/-- A primitive weird number is positive. -/
theorem PrimitiveWeird.pos {n : ℕ} (h : PrimitiveWeird n) : 0 < n :=
  h.weird.pos

/-- A primitive weird number is nonzero. -/
theorem PrimitiveWeird.ne_zero {n : ℕ} (h : PrimitiveWeird n) : n ≠ 0 :=
  h.pos.ne'

/-- A primitive weird number is abundant. -/
theorem PrimitiveWeird.abundant {n : ℕ} (h : PrimitiveWeird n) : n.Abundant :=
  h.weird.1

/-- A primitive weird number is not pseudoperfect. -/
theorem PrimitiveWeird.not_pseudoperfect {n : ℕ} (h : PrimitiveWeird n) : ¬ n.Pseudoperfect :=
  h.weird.2

/-- Every proper divisor of a primitive weird number is not weird. -/
theorem PrimitiveWeird.not_weird_of_mem_properDivisors {n d : ℕ} (h : PrimitiveWeird n)
    (hd : d ∈ n.properDivisors) : ¬ d.Weird :=
  (primitiveWeird_iff.mp h).2 d hd

end DefinitionAndAPI

section Characterizations

/-- An abundant number `n` is weird if and only if its abundance `σ 1 n - 2 * n` cannot be
written as a sum of distinct proper divisors of `n`. -/
theorem abundant_weird_iff_not_subsetSum_abundance {n : ℕ} (ha : n.Abundant) :
    n.Weird ↔ ¬ SubsetSum n.properDivisors (σ 1 n - 2 * n) := by
  have hsum_all : ∑ x ∈ n.properDivisors, x = n + (σ 1 n - 2 * n) := by
    have hlt : 2 * n < σ 1 n := by
      rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply] at ha
      exact ha
    rw [ArithmeticFunction.sigma_one_apply,
      sum_divisors_eq_sum_properDivisors_add_self] at hlt ⊢
    omega
  have hpseudo : n.Pseudoperfect ↔ SubsetSum n.properDivisors (σ 1 n - 2 * n) := by
    constructor
    · rintro ⟨_, S, hS, hSsum⟩
      refine ⟨n.properDivisors \ S, sdiff_subset, ?_⟩
      have hadd := Finset.sum_sdiff (f := fun x : ℕ ↦ x) hS
      rw [hSsum, hsum_all] at hadd
      omega
    · rintro ⟨T, hT, hTsum⟩
      refine ⟨ha.pos, n.properDivisors \ T, sdiff_subset, ?_⟩
      have hadd := Finset.sum_sdiff (f := fun x : ℕ ↦ x) hT
      rw [hTsum, hsum_all] at hadd
      omega
  constructor
  · intro hw hsub
    exact hw.2 (hpseudo.mpr hsub)
  · intro hnsub
    exact ⟨ha, fun hp ↦ hnsub (hpseudo.mp hp)⟩

/-- A natural number `n` is weird if and only if `n` is abundant and `σ 1 n - 2 * n` is not a
subset sum of the proper divisors of `n`. -/
theorem weird_iff_abundant_and_not_subsetSum_abundance {n : ℕ} :
    n.Weird ↔ n.Abundant ∧ ¬ SubsetSum n.properDivisors (σ 1 n - 2 * n) := by
  constructor
  · intro hw
    exact ⟨hw.1, (abundant_weird_iff_not_subsetSum_abundance hw.1).mp hw⟩
  · rintro ⟨ha, hnsub⟩
    exact (abundant_weird_iff_not_subsetSum_abundance ha).mpr hnsub

/-- A natural number `n` is primitive weird if and only if `n` is weird and primitive
non-deficient (equivalently, weird and primitive abundant). -/
theorem primitiveWeird_iff_weird_and_primitiveNonDeficient {n : ℕ} :
    PrimitiveWeird n ↔ n.Weird ∧ n.PrimitiveNonDeficient := by
  constructor
  · intro hpw
    refine ⟨hpw.weird, primitiveNonDeficient_iff.mpr ⟨hpw.pos, ?_, fun m hm ↦ ?_⟩⟩
    · exact ((abundant_iff_not_perfect_and_not_deficient hpw.pos.ne).mp hpw.abundant).2
    · by_contra hnd
      have hm_pos : 0 < m := pos_of_mem_properDivisors hm
      have hm_pseudo : m.Pseudoperfect := by
        rcases deficient_or_perfect_or_abundant hm_pos.ne with hdef | hab | hperf
        · exact absurd hdef hnd
        · by_contra hnp
          exact hpw.not_weird_of_mem_properDivisors hm ⟨hab, hnp⟩
        · exact hperf.pseudoperfect
      rcases hm_pseudo with ⟨_, S, hS, hSsum⟩
      obtain ⟨⟨k, hk⟩, hlt⟩ := mem_properDivisors.mp hm
      have hk1 : 1 < k := by
        by_contra hkle
        have hkle' : k ≤ 1 := by omega
        have : n ≤ m := by
          calc n = m * k := hk
            _ ≤ m * 1 := Nat.mul_le_mul_left m hkle'
            _ = m := mul_one m
        omega
      let S' : Finset ℕ := S.image (· * k)
      have hS'_sub : S' ⊆ n.properDivisors := by
        intro x hx
        rcases mem_image.mp hx with ⟨d, hd, rfl⟩
        rcases mem_properDivisors.mp (hS hd) with ⟨hdm, hdlt⟩
        refine mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hk]
          exact mul_dvd_mul_right hdm k
        · rw [hk]
          exact Nat.mul_lt_mul_of_pos_right hdlt (by omega)
      have hinj : Set.InjOn (· * k) (S : Set ℕ) :=
        fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right (by omega) heq
      have hS'_sum : ∑ x ∈ S', x = n := by
        rw [Finset.sum_image hinj, ← Finset.sum_mul, hSsum, hk]
      exact hpw.not_pseudoperfect ⟨hpw.pos, S', hS'_sub, hS'_sum⟩
  · rintro ⟨hw, hpnd⟩
    refine primitiveWeird_iff.mpr ⟨hw, fun d hd hdw ↦ ?_⟩
    have hd_def : d.Deficient := hpnd.deficient_of_mem_properDivisors hd
    exact ((abundant_iff_not_perfect_and_not_deficient hdw.pos.ne).mp hdw.1).2 hd_def

/-- Every primitive weird number is primitive non-deficient. -/
theorem PrimitiveWeird.primitiveNonDeficient {n : ℕ} (h : PrimitiveWeird n) :
    n.PrimitiveNonDeficient :=
  (primitiveWeird_iff_weird_and_primitiveNonDeficient.mp h).2

/-- Every proper divisor of a primitive weird number is deficient. -/
theorem PrimitiveWeird.deficient_of_mem_properDivisors {n d : ℕ} (h : PrimitiveWeird n)
    (hd : d ∈ n.properDivisors) : d.Deficient :=
  h.primitiveNonDeficient.deficient_of_mem_properDivisors hd

/-- Every proper multiple `n * k` (`1 < k`) of a primitive weird number `n` is not primitive
weird. -/
theorem PrimitiveWeird.not_primitiveWeird_mul {n k : ℕ} (h : PrimitiveWeird n) (hk : 1 < k) :
    ¬ PrimitiveWeird (n * k) := by
  intro hnk
  have hmem : n ∈ (n * k).properDivisors :=
    mem_properDivisors.mpr ⟨dvd_mul_right n k, lt_mul_of_one_lt_right h.pos hk⟩
  exact hnk.not_weird_of_mem_properDivisors hmem h.weird

/-- If `n` is weird and `p` is a prime exceeding `σ 1 n`, then `n * p` is weird (and hence not
primitive weird). -/
theorem Weird.mul_prime_of_sigma_lt {n p : ℕ} (hn : n.Weird) (hp : p.Prime)
    (hσ : σ 1 n < p) : (n * p).Weird ∧ ¬ PrimitiveWeird (n * p) := by
  have hab_np : (n * p).Abundant := by
    rw [mul_comm]
    exact hn.1.mul_left hp.pos.ne'
  have hnot_pseudo : ¬ (n * p).Pseudoperfect := by
    rintro ⟨_, S, hS, hSsum⟩
    let S₁ := S.filter (fun d ↦ ¬ p ∣ d)
    let S₂ := S.filter (fun d ↦ p ∣ d)
    have hsplit : ∑ d ∈ S, d = ∑ d ∈ S₁, d + ∑ d ∈ S₂, d := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun d ↦ p ∣ d) (f := fun x : ℕ ↦ x)
      rw [← h, Nat.add_comm]
    have hS₁_sub : S₁ ⊆ n.divisors := by
      intro d hd
      have hdS : d ∈ S := (mem_filter.mp hd).1
      have hndvd : ¬ p ∣ d := (mem_filter.mp hd).2
      rcases mem_properDivisors.mp (hS hdS) with ⟨hd_np, _⟩
      have hd_cop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      exact mem_divisors.mpr ⟨hd_cop.dvd_of_dvd_mul_right hd_np, hn.pos.ne'⟩
    have hS₁_lt : ∑ d ∈ S₁, d < p :=
      (Finset.sum_le_sum_of_subset hS₁_sub).trans_lt
        (by simpa only [ArithmeticFunction.sigma_one_apply] using hσ)
    have hp_dvd_S₂ : p ∣ ∑ d ∈ S₂, d := Finset.dvd_sum fun d hd ↦ (mem_filter.mp hd).2
    have hp_dvd_S : p ∣ ∑ d ∈ S, d := hSsum ▸ dvd_mul_left p n
    have hp_dvd_S₁ : p ∣ ∑ d ∈ S₁, d := by
      have : ∑ d ∈ S₁, d = ∑ d ∈ S, d - ∑ d ∈ S₂, d := by omega
      rw [this]
      exact Nat.dvd_sub hp_dvd_S hp_dvd_S₂
    have hS₁_zero : ∑ d ∈ S₁, d = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd_S₁ hS₁_lt
    have hS₁_empty : S₁ = ∅ := by
      by_contra hne
      obtain ⟨d, hd⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hd_pos : 0 < d := pos_of_mem_divisors (hS₁_sub hd)
      have hd_le : d ≤ ∑ x ∈ S₁, x :=
        Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hd
      omega
    have hS_eq : S = S₂ := by
      ext d
      simp only [S₂, mem_filter]
      constructor
      · intro hd
        refine ⟨hd, ?_⟩
        by_contra hndvd
        have : d ∈ S₁ := mem_filter.mpr ⟨hd, hndvd⟩
        rw [hS₁_empty] at this
        exact notMem_empty d this
      · intro hd
        exact hd.1
    have hS_dvd : ∀ d ∈ S, p ∣ d := fun d hd ↦ by
      rw [hS_eq] at hd
      exact (mem_filter.mp hd).2
    let T : Finset ℕ := S.image (· / p)
    have hT_sub : T ⊆ n.properDivisors := by
      intro e he
      rcases mem_image.mp he with ⟨d, hd, rfl⟩
      rcases mem_properDivisors.mp (hS hd) with ⟨hd_np, hd_lt⟩
      have hd_div_p : p ∣ d := hS_dvd d hd
      have hdeq : d / p * p = d := Nat.div_mul_cancel hd_div_p
      refine mem_properDivisors.mpr ⟨?_, ?_⟩
      · have hmul : (d / p) * p ∣ n * p := hdeq.symm ▸ hd_np
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hmul
      · exact Nat.lt_of_mul_lt_mul_right (hdeq.symm ▸ hd_lt)
    have hinj : Set.InjOn (· / p) (S : Set ℕ) := by
      intro x hx y hy hxy
      have hxp := Nat.div_mul_cancel (hS_dvd x hx)
      have hyp := Nat.div_mul_cancel (hS_dvd y hy)
      dsimp only at hxy
      rw [← hxp, ← hyp, hxy]
    have hT_sum : ∑ e ∈ T, e = n := by
      have hmul_sum : (∑ e ∈ T, e) * p = ∑ d ∈ S, d := by
        rw [Finset.sum_image hinj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd ↦ Nat.div_mul_cancel (hS_dvd d hd)
      rw [hSsum] at hmul_sum
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul_sum
    exact hn.2 ⟨hn.pos, T, hT_sub, hT_sum⟩
  refine ⟨⟨hab_np, hnot_pseudo⟩, fun hpw ↦ ?_⟩
  have hmem : n ∈ (n * p).properDivisors :=
    mem_properDivisors.mpr ⟨dvd_mul_right n p, lt_mul_of_one_lt_right hn.pos hp.one_lt⟩
  exact hpw.not_weird_of_mem_properDivisors hmem hn

end Characterizations

section WitnessesAndExclusions

/-- `0` is not primitive weird. -/
theorem not_primitiveWeird_zero : ¬ PrimitiveWeird 0 := fun h ↦
  not_weird_zero h.weird

/-- `1` is not primitive weird. -/
theorem not_primitiveWeird_one : ¬ PrimitiveWeird 1 := fun h ↦
  ((abundant_iff_not_perfect_and_not_deficient h.pos.ne).mp h.abundant).2 deficient_one

/-- No prime power `p ^ k` is primitive weird. -/
theorem not_primitiveWeird_prime_pow {p k : ℕ} (hp : p.Prime) : ¬ PrimitiveWeird (p ^ k) :=
  fun h ↦ ((abundant_iff_not_perfect_and_not_deficient h.pos.ne).mp h.abundant).2
    (hp.deficient_pow)

/-- `70` is primitive weird (the smallest primitive weird number). -/
theorem primitiveWeird_seventy : PrimitiveWeird 70 := by
  refine primitiveWeird_iff_weird_and_primitiveNonDeficient.mpr ⟨weird_seventy, ?_⟩
  refine primitiveNonDeficient_iff.mpr ⟨by decide, by decide, ?_⟩
  decide

/-- There exists a primitive weird number (`70`). -/
theorem exists_primitiveWeird : ∃ n : ℕ, PrimitiveWeird n :=
  ⟨70, primitiveWeird_seventy⟩

/-- There exists a weird number (`70 * 149`) that is not primitive weird. -/
theorem exists_weird_not_primitiveWeird : ∃ n : ℕ, n.Weird ∧ ¬ PrimitiveWeird n := by
  have h149 : Nat.Prime 149 := by decide
  have hσ70 : σ 1 70 = 144 := by decide
  exact ⟨70 * 149, weird_seventy.mul_prime_of_sigma_lt h149 (by omega)⟩

end WitnessesAndExclusions

section OpenConjectures

/-- **Benkoski–Erdős Conjecture (1974)** on primitive weird numbers: there exist infinitely
many primitive weird natural numbers.

See S. T. Benkoski and P. Erdős, *On weird and pseudoperfect numbers*, Math. Comp. 28 (1974),
617–623 (end of p. 621). -/
@[expose] def InfinitelyManyPrimitiveWeirdConjecture : Prop :=
  {n : ℕ | PrimitiveWeird n}.Infinite

/-- Definitional unfolding of `Nat.InfinitelyManyPrimitiveWeirdConjecture`. -/
theorem infinitelyManyPrimitiveWeirdConjecture_def :
    InfinitelyManyPrimitiveWeirdConjecture = {n : ℕ | PrimitiveWeird n}.Infinite := rfl

/-- Characterization of `Nat.InfinitelyManyPrimitiveWeirdConjecture`. -/
theorem infinitelyManyPrimitiveWeirdConjecture_iff :
    InfinitelyManyPrimitiveWeirdConjecture ↔ {n : ℕ | PrimitiveWeird n}.Infinite := Iff.rfl

/-- Unbounded existential characterization of `Nat.InfinitelyManyPrimitiveWeirdConjecture`. -/
theorem infinitelyManyPrimitiveWeirdConjecture_iff_forall_exists_ge :
    InfinitelyManyPrimitiveWeirdConjecture ↔ ∀ N : ℕ, ∃ n ≥ N, PrimitiveWeird n :=
  Set.infinite_iff_exists_gt.trans
    ⟨fun h N ↦ let ⟨n, hn, hgt⟩ := h N; ⟨n, hgt.le, hn⟩,
      fun h N ↦ let ⟨n, hge, hn⟩ := h (N + 1); ⟨n, hn, by omega⟩⟩

/-- **Erdős Problem on Abundancy of Weird Numbers**: the abundancy index `σ 1 n / n` is
bounded over all weird numbers `n`.

See S. T. Benkoski, *Solutions of Elementary Problems: E2308*, Amer. Math. Monthly 79 (1972),
774 (editor's comment). -/
@[expose] def WeirdAbundancyBoundedConjecture : Prop :=
  ∃ C : ℚ, ∀ n : ℕ, n.Weird → n.abundancyIndex ≤ C

/-- Definitional unfolding of `Nat.WeirdAbundancyBoundedConjecture`. -/
theorem weirdAbundancyBoundedConjecture_def :
    WeirdAbundancyBoundedConjecture = (∃ C : ℚ, ∀ n : ℕ, n.Weird → n.abundancyIndex ≤ C) := rfl

/-- Characterization of `Nat.WeirdAbundancyBoundedConjecture`. -/
theorem weirdAbundancyBoundedConjecture_iff :
    WeirdAbundancyBoundedConjecture ↔ ∃ C : ℚ, ∀ n : ℕ, n.Weird → n.abundancyIndex ≤ C :=
  Iff.rfl

/-- Real-valued equivalence for `Nat.WeirdAbundancyBoundedConjecture`. -/
theorem weirdAbundancyBoundedConjecture_iff_real :
    WeirdAbundancyBoundedConjecture ↔ ∃ C : ℝ, ∀ n : ℕ, n.Weird → (n.abundancyIndex : ℝ) ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨(C : ℝ), fun n hn ↦ Rat.cast_le.mpr (hC n hn)⟩
  · rintro ⟨C, hC⟩
    obtain ⟨q, hCq⟩ := exists_rat_gt C
    refine ⟨q, fun n hn ↦ Rat.cast_le (K := ℝ).mp ((hC n hn).trans hCq.le)⟩

end OpenConjectures

end Nat
