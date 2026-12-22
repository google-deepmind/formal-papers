module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Hardy–Littlewood Goldbach Asymptotic Conjecture and Singular Series

This module develops the counting function for ordered odd-prime Goldbach representations, the
twin-prime / Hardy–Littlewood singular-series Euler product, the canonical open-conjecture
predicate `Nat.HardyLittlewoodGoldbachConjecture`, and unconditional Euler-totient monotonicity
identities.

## Main declarations

- `Nat.goldbachPrimePairCount`, `Nat.goldbachPrimePairCount_def`,
  `Nat.goldbachPrimePairCount_eq_sum`, `Nat.goldbachPrimePairCount_eq_sum_primes`,
  `Nat.goldbachPrimePairCount_eq_ncard`, `Nat.goldbachPrimePairCount_eq_card_upper`,
  `Nat.goldbachPrimePairCount_eq_zero_of_lt`, `Nat.goldbachPrimePairCount_eq_zero_of_odd`,
  `Nat.goldbachPrimePairCount_zero`, `Nat.goldbachPrimePairCount_four`,
  `Nat.goldbachPrimePairCount_five`, `Nat.goldbachPrimePairCount_six`,
  `Nat.goldbachPrimePairCount_eight`, `Nat.goldbachPrimePairCount_ten`: ordered odd-prime Goldbach
  pair count $R_{\mathrm{odd}}(N)$, sum and cardinality identities, parity/small-argument vanishing,
  and concrete evaluation witnesses.
- `Real.twinPrimeConstant`, `Real.twinPrimeConstant_def`, `Real.multipliable_twinPrimeFactor`,
  `Real.twinPrimeConstant_pos`, `Real.twinPrimeConstant_le_one`: the twin-prime constant
  $C_2 = \prod_{p \ge 3} (1 - (p - 1)^{-2}) \in (0, 1]$.
- `Nat.goldbachCoprimeEulerProd`, `Nat.goldbachCoprimeEulerProd_def`,
  `Nat.goldbachCoprimeEulerProd_zero`, `Nat.goldbachCoprimeEulerProd_two`,
  `Nat.goldbachCoprimeEulerProd_eq_zero_of_odd`, `Nat.multipliable_goldbachCoprimeEulerFactor`,
  `Nat.twinPrimeConstant_le_goldbachCoprimeEulerProd`, `Nat.goldbachCoprimeEulerProd_pos_of_even`,
  `Nat.goldbachCoprimeEulerProd_le_one`, `Nat.goldbachAsymptoticModel`,
  `Nat.goldbachAsymptoticModel_def`, `Nat.goldbachAsymptoticModel_pos`: the coprime Euler product
  $\prod_{p \nmid N} (1 - (p - 1)^{-2})$ and Hardy–Littlewood asymptotic main term.
- `Nat.HardyLittlewoodGoldbachConjecture`, `Nat.hardyLittlewoodGoldbachConjecture_def`,
  `Nat.hardyLittlewoodGoldbachConjecture_iff`,
  `Nat.hardyLittlewoodGoldbachConjecture_iff_tendsto_even`,
  `Nat.hardyLittlewoodGoldbachConjecture_iff_forall_eps`,
  `Nat.HardyLittlewoodGoldbachConjecture.eventually_half_le`: canonical open-conjecture `Prop`
  predicate (Hardy and Littlewood, *Acta Math.* **44** (1923), Conjecture A) and filter /
  $\varepsilon$-asymptotic characterizations.
- `Nat.div_totient_le_div_totient_mul`, `Nat.div_totient_two_mul_of_odd`: multiplicative
  monotonicity and odd-doubling identity for Euler's totient ratio $n / \varphi(n)$.

## References

* JinHua Fei, *Hardy-Littlewood Conjecture and Exceptional real Zero*, arXiv:1407.7289 (2014)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

/-! ### 1. Odd-Prime Goldbach Pair Count -/

namespace Nat

/-- The number of ordered pairs `(p₁, p₂)` of odd primes (`3 ≤ p₁, p₂`) summing to `N`. -/
def goldbachPrimePairCount (N : ℕ) : ℕ :=
  ((Finset.Icc 3 N ×ˢ Finset.Icc 3 N).filter
    fun p ↦ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N).card

/-- Definitional unfolding of `Nat.goldbachPrimePairCount`. -/
theorem goldbachPrimePairCount_def (N : ℕ) :
    goldbachPrimePairCount N =
      ((Finset.Icc 3 N ×ˢ Finset.Icc 3 N).filter
        fun p ↦ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N).card := by rfl

/-- Single-sum expression for `Nat.goldbachPrimePairCount` over `Finset.Icc 3 N`. -/
theorem goldbachPrimePairCount_eq_sum (N : ℕ) :
    goldbachPrimePairCount N =
      ∑ p ∈ Finset.Icc 3 N, if p.Prime ∧ 3 ≤ N - p ∧ (N - p).Prime then 1 else 0 := by
  rw [goldbachPrimePairCount_def, ← Finset.card_filter]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hp3, hpN⟩, ⟨hq3, _⟩⟩, hp_pr, hq_pr, hpq⟩
    have hsub : p.2 = N - p.1 := by omega
    rw [← hsub]
    exact ⟨⟨hp3, hpN⟩, hp_pr, hq3, hq_pr⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    ext
    · exact h
    · omega
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp3, hpN⟩, hp_pr, hsub3, hsub_pr⟩
    refine ⟨(p, N - p), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hp3, hpN⟩, ⟨hsub3, Nat.sub_le N p⟩⟩, hp_pr, hsub_pr, Nat.add_sub_of_le hpN⟩

/-- Prime-indexed sum expression for `Nat.goldbachPrimePairCount`. -/
theorem goldbachPrimePairCount_eq_sum_primes (N : ℕ) :
    goldbachPrimePairCount N =
      ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
        if 3 ≤ N - p ∧ (N - p).Prime then 1 else 0 := by
  rw [goldbachPrimePairCount_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp_all

/-- Set-cardinality (`Set.ncard`) expression for `Nat.goldbachPrimePairCount`. -/
theorem goldbachPrimePairCount_eq_ncard (N : ℕ) :
    goldbachPrimePairCount N =
      {p : ℕ × ℕ | 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N}.ncard := by
  have hcoe :
      (((Finset.Icc 3 N ×ˢ Finset.Icc 3 N).filter
          fun p ↦ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) =
        {p : ℕ × ℕ | 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N} := by
    ext ⟨p, q⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      Set.mem_ofPred_eq]
    dsimp only
    constructor
    · rintro ⟨⟨⟨hp3, _⟩, ⟨hq3, _⟩⟩, hp, hq, hpq⟩
      exact ⟨hp3, hq3, hp, hq, hpq⟩
    · rintro ⟨hp3, hq3, hp, hq, hpq⟩
      exact ⟨⟨⟨hp3, by omega⟩, ⟨hq3, by omega⟩⟩, hp, hq, hpq⟩
  rw [goldbachPrimePairCount_def, ← Set.ncard_coe_finset, hcoe]

/-- Invariance of `Nat.goldbachPrimePairCount` when enlarging the ambient box `[3, N]` to
`[3, M]` for any `N ≤ M`. -/
theorem goldbachPrimePairCount_eq_card_upper {N M : ℕ} (hNM : N ≤ M) :
    goldbachPrimePairCount N =
      ((Finset.Icc 3 M ×ˢ Finset.Icc 3 M).filter
        fun p ↦ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N).card := by
  rw [goldbachPrimePairCount_def]
  congr 1
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp3, _⟩, ⟨hq3, _⟩⟩, hp, hq, hpq⟩
    exact ⟨⟨⟨hp3, by omega⟩, ⟨hq3, by omega⟩⟩, hp, hq, hpq⟩
  · rintro ⟨⟨⟨hp3, _⟩, ⟨hq3, _⟩⟩, hp, hq, hpq⟩
    exact ⟨⟨⟨hp3, by omega⟩, ⟨hq3, by omega⟩⟩, hp, hq, hpq⟩

/-- Every integer `N < 6` has zero ordered odd-prime Goldbach representations. -/
theorem goldbachPrimePairCount_eq_zero_of_lt {N : ℕ} (hN : N < 6) :
    goldbachPrimePairCount N = 0 := by
  rw [goldbachPrimePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨p, q⟩ hpq
  simp only [Finset.mem_product, Finset.mem_Icc] at hpq
  rintro ⟨_, _, hsum⟩
  omega

/-- Every odd integer has zero ordered odd-prime Goldbach representations. -/
theorem goldbachPrimePairCount_eq_zero_of_odd {N : ℕ} (hN : Odd N) :
    goldbachPrimePairCount N = 0 := by
  rw [goldbachPrimePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨p, q⟩ hpq
  simp only [Finset.mem_product, Finset.mem_Icc] at hpq
  rintro ⟨hp, hq, hsum⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have heven : Even N := hsum ▸ hp_odd.add_odd hq_odd
  exact Nat.not_even_iff_odd.mpr hN heven

@[simp]
theorem goldbachPrimePairCount_zero : goldbachPrimePairCount 0 = 0 := by decide

/-- Concrete evaluation witness: `goldbachPrimePairCount 4 = 0`. -/
theorem goldbachPrimePairCount_four : goldbachPrimePairCount 4 = 0 := by decide

/-- Concrete evaluation witness: `goldbachPrimePairCount 5 = 0` (since `2` is excluded). -/
theorem goldbachPrimePairCount_five : goldbachPrimePairCount 5 = 0 := by decide

/-- Concrete evaluation witness: `goldbachPrimePairCount 6 = 1` from `(3, 3)`. -/
theorem goldbachPrimePairCount_six : goldbachPrimePairCount 6 = 1 := by decide

/-- Concrete evaluation witness: `goldbachPrimePairCount 8 = 2` from `(3, 5)` and `(5, 3)`. -/
theorem goldbachPrimePairCount_eight : goldbachPrimePairCount 8 = 2 := by decide

/-- Concrete evaluation witness: `goldbachPrimePairCount 10 = 3` from `(3, 7)`, `(5, 5)`, and
`(7, 3)`. -/
theorem goldbachPrimePairCount_ten : goldbachPrimePairCount 10 = 3 := by decide

end Nat

/-! ### 2. Twin-Prime Constant and Coprime Singular-Series Euler Product -/

private lemma summable_norm_twinPrimeDefect :
    Summable (fun p : Nat.Primes ↦
      ‖if 3 ≤ (p : ℕ) then ((p : ℝ) - 1)⁻¹ ^ 2 else 0‖) := by
  have hsum_nat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsum_p : Summable (fun p : Nat.Primes ↦ (4 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (hsum_nat.subtype (fun n : ℕ ↦ n.Prime)).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum_p
  split_ifs with hp
  · have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hinv_le : ((p : ℝ) - 1)⁻¹ ≤ 2 / (p : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hsub_pos hp_pos]
      linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ((p : ℝ) - 1)⁻¹ ^ 2
        ≤ (2 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hsub_pos.le) hinv_le 2
      _ = (4 : ℝ) * (1 / (p : ℝ) ^ 2) := by ring
  · simp only [norm_zero]
    positivity

private lemma twinPrimeFactor_pos (p : Nat.Primes) :
    0 < if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1 := by
  split_ifs with hp
  · have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hinv_lt : ((p : ℝ) - 1)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      exact Or.inr (by linarith)
    have hsq_lt : ((p : ℝ) - 1)⁻¹ ^ 2 < 1 := by
      nlinarith [inv_nonneg.mpr hsub_pos.le]
    linarith
  · exact zero_lt_one

private lemma twinPrimeFactor_le_one (p : Nat.Primes) :
    (if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) ≤ 1 := by
  split_ifs
  · exact sub_le_self _ (sq_nonneg _)
  · exact le_rfl

namespace Real

/-- The twin-prime / Hardy–Littlewood constant `C₂ = ∏_{p ≥ 3} (1 - 1 / (p - 1)²)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1

/-- Definitional unfolding of `Real.twinPrimeConstant`. -/
theorem twinPrimeConstant_def :
    twinPrimeConstant =
      ∏' p : Nat.Primes, if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1 := by rfl

/-- Unconditional convergence of the Euler product defining `Real.twinPrimeConstant`. -/
theorem multipliable_twinPrimeFactor :
    Multipliable (fun p : Nat.Primes ↦
      if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) := by
  have heq :
      (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) =
        fun p : Nat.Primes ↦ 1 - (if 3 ≤ (p : ℕ) then ((p : ℝ) - 1)⁻¹ ^ 2 else 0) := by
    ext p
    split_ifs <;> ring
  rw [heq]
  exact multipliable_one_sub_of_summable summable_norm_twinPrimeDefect

/-- Strict positivity of `Real.twinPrimeConstant`. -/
theorem twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  have hnonneg : 0 ≤ twinPrimeConstant :=
    multipliable_twinPrimeFactor.hasProd.nonneg fun p ↦ (twinPrimeFactor_pos p).le
  have hne : twinPrimeConstant ≠ 0 := by
    let g : Nat.Primes → ℝ := fun p ↦ -(if 3 ≤ (p : ℕ) then ((p : ℝ) - 1)⁻¹ ^ 2 else 0)
    have heq :
        (fun p : Nat.Primes ↦ if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) =
          fun p : Nat.Primes ↦ 1 + g p := by
      ext p
      dsimp [g]
      split_ifs <;> ring
    rw [twinPrimeConstant_def, heq]
    refine tprod_one_add_ne_zero_of_summable (fun p ↦ ?_) ?_
    · have hpos := twinPrimeFactor_pos p
      have hfac : 1 + g p = if 3 ≤ (p : ℕ) then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1 := by
        dsimp [g]
        split_ifs <;> ring
      linarith
    · simpa [g] using summable_norm_twinPrimeDefect
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Upper bound `Real.twinPrimeConstant ≤ 1`. -/
theorem twinPrimeConstant_le_one : twinPrimeConstant ≤ 1 := by
  exact le_of_tendsto multipliable_twinPrimeFactor.hasProd
    (Eventually.of_forall fun _ ↦ Finset.prod_le_one₀
      (fun p _ ↦ (twinPrimeFactor_pos p).le) (fun p _ ↦ twinPrimeFactor_le_one p))

end Real

namespace Nat

/-- The coprime singular-series Euler product `∏_{p ∤ N} (1 - 1 / (p - 1)²)`. -/
noncomputable def goldbachCoprimeEulerProd (N : ℕ) : ℝ :=
  ∏' p : Nat.Primes, if ¬ (p : ℕ) ∣ N then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1

/-- Definitional unfolding of `Nat.goldbachCoprimeEulerProd`. -/
theorem goldbachCoprimeEulerProd_def (N : ℕ) :
    goldbachCoprimeEulerProd N =
      ∏' p : Nat.Primes, if ¬ (p : ℕ) ∣ N then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1 := by rfl

@[simp]
theorem goldbachCoprimeEulerProd_zero : goldbachCoprimeEulerProd 0 = 1 := by
  have heq :
      (fun p : Nat.Primes ↦ if ¬ (p : ℕ) ∣ 0 then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) =
        fun _ : Nat.Primes ↦ (1 : ℝ) := by
    ext p
    simp
  rw [goldbachCoprimeEulerProd_def, heq, tprod_one]

@[simp]
theorem goldbachCoprimeEulerProd_two : goldbachCoprimeEulerProd 2 = Real.twinPrimeConstant := by
  rw [goldbachCoprimeEulerProd_def, Real.twinPrimeConstant_def]
  refine tprod_congr fun p ↦ ?_
  have hp2 : 2 ≤ (p : ℕ) := p.property.two_le
  have hdvd : ¬ (p : ℕ) ∣ 2 ↔ 3 ≤ (p : ℕ) := by
    rw [Nat.dvd_prime Nat.prime_two]
    have hne1 : (p : ℕ) ≠ 1 := p.property.ne_one
    omega
  simp [hdvd]

/-- For every odd integer `N`, `Nat.goldbachCoprimeEulerProd N` vanishes because the `p = 2` factor
is `1 - (2 - 1)⁻¹ ^ 2 = 0`. -/
theorem goldbachCoprimeEulerProd_eq_zero_of_odd {N : ℕ} (hN : Odd N) :
    goldbachCoprimeEulerProd N = 0 := by
  rw [goldbachCoprimeEulerProd_def]
  refine tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, ?_⟩
  simp only [hN.not_two_dvd_nat, not_false_eq_true, ↓reduceIte, Nat.cast_ofNat]
  norm_num

/-- Unconditional convergence of the Euler product defining `Nat.goldbachCoprimeEulerProd N` for
every even integer `N`. -/
theorem multipliable_goldbachCoprimeEulerFactor {N : ℕ} (hN : Even N) :
    Multipliable (fun p : Nat.Primes ↦
      if ¬ (p : ℕ) ∣ N then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) := by
  let f : Nat.Primes → ℝ := fun p ↦ if ¬ (p : ℕ) ∣ N then ((p : ℝ) - 1)⁻¹ ^ 2 else 0
  have heq :
      (fun p : Nat.Primes ↦ if ¬ (p : ℕ) ∣ N then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) =
        fun p : Nat.Primes ↦ 1 - f p := by
    ext p
    dsimp [f]
    split_ifs <;> ring
  rw [heq]
  refine multipliable_one_sub_of_summable
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) summable_norm_twinPrimeDefect)
  dsimp [f]
  by_cases hdvd : (p : ℕ) ∣ N
  · simp only [hdvd, not_true_eq_false, ↓reduceIte, abs_zero]
    exact abs_nonneg _
  · have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hdvd (h ▸ even_iff_two_dvd.mp hN)
    have hp3 : 3 ≤ (p : ℕ) := by have := p.property.two_le; omega
    simp only [hdvd, not_false_eq_true, ↓reduceIte, hp3]
    exact le_rfl

/-- Comparison between `Real.twinPrimeConstant` and `Nat.goldbachCoprimeEulerProd N` for even
`N`. -/
theorem twinPrimeConstant_le_goldbachCoprimeEulerProd {N : ℕ} (hN : Even N) :
    Real.twinPrimeConstant ≤ goldbachCoprimeEulerProd N := by
  rw [Real.twinPrimeConstant_def, goldbachCoprimeEulerProd_def]
  refine le_of_tendsto_of_tendsto Real.multipliable_twinPrimeFactor.hasProd
    (multipliable_goldbachCoprimeEulerFactor hN).hasProd (Eventually.of_forall fun _ ↦ ?_)
  refine Finset.prod_le_prod₀ (fun p _ ↦ (twinPrimeFactor_pos p).le) (fun p _ ↦ ?_)
  by_cases hdvd : (p : ℕ) ∣ N
  · simp only [hdvd, not_true_eq_false, ↓reduceIte]
    exact twinPrimeFactor_le_one p
  · have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hdvd (h ▸ even_iff_two_dvd.mp hN)
    have hp3 : 3 ≤ (p : ℕ) := by have := p.property.two_le; omega
    simp only [hdvd, not_false_eq_true, ↓reduceIte, hp3]
    exact le_rfl

/-- Strict positivity of `Nat.goldbachCoprimeEulerProd N` for every even integer `N`. -/
theorem goldbachCoprimeEulerProd_pos_of_even {N : ℕ} (hN : Even N) :
    0 < goldbachCoprimeEulerProd N :=
  Real.twinPrimeConstant_pos.trans_le (twinPrimeConstant_le_goldbachCoprimeEulerProd hN)

/-- Upper bound `Nat.goldbachCoprimeEulerProd N ≤ 1` for every `N : ℕ`. -/
theorem goldbachCoprimeEulerProd_le_one (N : ℕ) :
    goldbachCoprimeEulerProd N ≤ 1 := by
  rcases Nat.even_or_odd N with hN | hN
  · have hprod :
        ∀ s : Finset Nat.Primes,
          (∏ p ∈ s, if ¬ (p : ℕ) ∣ N then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) ≤ 1 := by
      intro s
      have h0 : ∀ p ∈ s,
          (0 : ℝ) ≤ if ¬ (p : ℕ) ∣ N then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1 := by
        intro p _
        by_cases hdvd : (p : ℕ) ∣ N
        · simp [hdvd]
        · have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hdvd (h ▸ even_iff_two_dvd.mp hN)
          have hp3 : 3 ≤ (p : ℕ) := by have := p.property.two_le; omega
          have hpos := twinPrimeFactor_pos p
          simp only [hp3, ↓reduceIte] at hpos
          simp only [hdvd, not_false_eq_true, ↓reduceIte]
          exact hpos.le
      have h1 : ∀ p ∈ s,
          (if ¬ (p : ℕ) ∣ N then (1 : ℝ) - ((p : ℝ) - 1)⁻¹ ^ 2 else 1) ≤ 1 := by
        intro p _
        by_cases hdvd : (p : ℕ) ∣ N
        · simp [hdvd]
        · simp only [hdvd, not_false_eq_true, ↓reduceIte]
          exact sub_le_self _ (sq_nonneg _)
      exact Finset.prod_le_one₀ h0 h1
    exact le_of_tendsto (multipliable_goldbachCoprimeEulerFactor hN).hasProd
      (Eventually.of_forall hprod)
  · rw [goldbachCoprimeEulerProd_eq_zero_of_odd hN]
    norm_num

/-- The Hardy–Littlewood asymptotic main term
`(N / φ(N)) * (∏_{p ∤ N} (1 - 1 / (p - 1)²)) * (N / (log N)²)` for ordered odd-prime Goldbach
representations of `N`. -/
noncomputable def goldbachAsymptoticModel (N : ℕ) : ℝ :=
  ((N : ℝ) / (N.totient : ℝ)) * goldbachCoprimeEulerProd N * ((N : ℝ) / Real.log N ^ 2)

/-- Definitional unfolding of `Nat.goldbachAsymptoticModel`. -/
theorem goldbachAsymptoticModel_def (N : ℕ) :
    goldbachAsymptoticModel N =
      ((N : ℝ) / (N.totient : ℝ)) * goldbachCoprimeEulerProd N *
        ((N : ℝ) / Real.log N ^ 2) := by rfl

/-- Strict positivity of `Nat.goldbachAsymptoticModel N` for all even `N ≥ 6`. -/
theorem goldbachAsymptoticModel_pos {N : ℕ} (hNeven : Even N) (hN : 6 ≤ N) :
    0 < goldbachAsymptoticModel N := by
  rw [goldbachAsymptoticModel_def]
  have hN_pos : (0 : ℝ) < N := by positivity
  have htot_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have heuler_pos : 0 < goldbachCoprimeEulerProd N := goldbachCoprimeEulerProd_pos_of_even hNeven
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  positivity

/-! ### 3. The Hardy–Littlewood Goldbach Asymptotic Conjecture -/

/-- The Hardy–Littlewood Goldbach asymptotic conjecture (Hardy and Littlewood,
*Some problems of 'Partitio Numerorum'; III: On the expression of a number as a sum of primes*,
*Acta Math.* **44** (1923), Conjecture A): for even integers `N = 2k → ∞`, the number
`Nat.goldbachPrimePairCount (2 * k)` of ordered odd-prime representations `2k = p₁ + p₂` is
asymptotic to `Nat.goldbachAsymptoticModel (2 * k)`. -/
def HardyLittlewoodGoldbachConjecture : Prop :=
  Filter.Tendsto
    (fun k : ℕ ↦
      (Nat.goldbachPrimePairCount (2 * k) : ℝ) / Nat.goldbachAsymptoticModel (2 * k))
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `Nat.HardyLittlewoodGoldbachConjecture`. -/
theorem hardyLittlewoodGoldbachConjecture_def :
    HardyLittlewoodGoldbachConjecture =
      Filter.Tendsto
        (fun k : ℕ ↦
          (Nat.goldbachPrimePairCount (2 * k) : ℝ) / Nat.goldbachAsymptoticModel (2 * k))
        Filter.atTop (nhds 1) := by rfl

/-- Definitional equivalence for `Nat.HardyLittlewoodGoldbachConjecture`. -/
theorem hardyLittlewoodGoldbachConjecture_iff :
    HardyLittlewoodGoldbachConjecture ↔
      Filter.Tendsto
        (fun k : ℕ ↦
          (Nat.goldbachPrimePairCount (2 * k) : ℝ) / Nat.goldbachAsymptoticModel (2 * k))
        Filter.atTop (nhds 1) := by rfl

/-- Characterization of `Nat.HardyLittlewoodGoldbachConjecture` along the filter
`atTop ⊓ Filter.principal {N : ℕ | Even N}` of large even integers. -/
theorem hardyLittlewoodGoldbachConjecture_iff_tendsto_even :
    HardyLittlewoodGoldbachConjecture ↔
      Filter.Tendsto
        (fun N : ℕ ↦ (Nat.goldbachPrimePairCount N : ℝ) / Nat.goldbachAsymptoticModel N)
        (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) (nhds 1) := by
  rw [hardyLittlewoodGoldbachConjecture_iff]
  constructor
  · intro h
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ N / 2)
        (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) Filter.atTop :=
      (Nat.tendsto_div_const_atTop (by norm_num)).mono_left inf_le_left
    refine (h.comp hdiv).congr' ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self {N : ℕ | Even N})]
      with N hN
    dsimp only [Function.comp_apply]
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp hN)]
  · intro h
    have hmul : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop
        (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) := by
      refine tendsto_inf.mpr ⟨?_, Filter.tendsto_principal.mpr (Eventually.of_forall even_two_mul)⟩
      exact Filter.tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k (by norm_num))
        Filter.tendsto_id
    exact h.comp hmul

/-- Quantitative `ε`-asymptotic characterization of `Nat.HardyLittlewoodGoldbachConjecture`. -/
theorem hardyLittlewoodGoldbachConjecture_iff_forall_eps :
    HardyLittlewoodGoldbachConjecture ↔
      ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
        |(Nat.goldbachPrimePairCount N : ℝ) - Nat.goldbachAsymptoticModel N| ≤
          ε * Nat.goldbachAsymptoticModel N := by
  rw [hardyLittlewoodGoldbachConjecture_iff_tendsto_even]
  constructor
  · intro h ε hε
    have hev := (Metric.tendsto_nhds.mp h) ε hε
    simp only [Filter.eventually_inf_principal, Filter.eventually_atTop, Real.dist_eq,
      Set.mem_ofPred_eq] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨max N₀ 6, fun N hNeven hN ↦ ?_⟩
    have hlt := hN₀ N (le_trans (le_max_left _ _) hN) hNeven
    have hM_pos : 0 < Nat.goldbachAsymptoticModel N :=
      Nat.goldbachAsymptoticModel_pos hNeven (le_trans (le_max_right _ _) hN)
    have hsub :
        (Nat.goldbachPrimePairCount N : ℝ) - Nat.goldbachAsymptoticModel N =
          ((Nat.goldbachPrimePairCount N : ℝ) / Nat.goldbachAsymptoticModel N - 1) *
            Nat.goldbachAsymptoticModel N := by
      rw [sub_mul, div_mul_cancel₀ _ hM_pos.ne', one_mul]
    rw [hsub, abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_right hlt.le hM_pos.le
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := h (ε / 2) (half_pos hε)
    simp only [Filter.eventually_inf_principal, Filter.eventually_atTop, Real.dist_eq,
      Set.mem_ofPred_eq]
    refine ⟨max N₀ 6, fun N hN hNeven ↦ ?_⟩
    have hle := hN₀ N hNeven (le_trans (le_max_left _ _) hN)
    have hM_pos : 0 < Nat.goldbachAsymptoticModel N :=
      Nat.goldbachAsymptoticModel_pos hNeven (le_trans (le_max_right _ _) hN)
    have hdiv :
        (Nat.goldbachPrimePairCount N : ℝ) / Nat.goldbachAsymptoticModel N - 1 =
          ((Nat.goldbachPrimePairCount N : ℝ) - Nat.goldbachAsymptoticModel N) /
            Nat.goldbachAsymptoticModel N := by
      rw [sub_div, div_self hM_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hM_pos]
    calc
      |(Nat.goldbachPrimePairCount N : ℝ) - Nat.goldbachAsymptoticModel N| /
          Nat.goldbachAsymptoticModel N
          ≤ (ε / 2 * Nat.goldbachAsymptoticModel N) / Nat.goldbachAsymptoticModel N :=
            div_le_div_of_nonneg_right hle hM_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hM_pos.ne'
      _ < ε := half_lt_self hε

/-- Under `Nat.HardyLittlewoodGoldbachConjecture`, every sufficiently large even integer `N`
satisfies `(1 / 2) * goldbachAsymptoticModel N ≤ goldbachPrimePairCount N`. -/
theorem HardyLittlewoodGoldbachConjecture.eventually_half_le
    (hHL : HardyLittlewoodGoldbachConjecture) :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (1 / 2 : ℝ) * Nat.goldbachAsymptoticModel N ≤ (Nat.goldbachPrimePairCount N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ :=
    (hardyLittlewoodGoldbachConjecture_iff_forall_eps.mp hHL) (1 / 2) (by norm_num)
  refine ⟨N₀, fun N hNeven hN ↦ ?_⟩
  have habs := hN₀ N hNeven hN
  linarith [(abs_le.mp habs).1]

/-! ### 4. Multiplicative Monotonicity of Euler's Totient Ratio -/

private lemma totient_mul_le (a b : ℕ) : (a * b).totient ≤ a * b.totient := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hsub : b.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left b a) hab0
  have hmul_ab := Nat.totient_mul_prod_primeFactors (a * b)
  have hmul_b := Nat.totient_mul_prod_primeFactors b
  have hprod_p :
      (∏ p ∈ (a * b).primeFactors, p) =
        (∏ p ∈ (a * b).primeFactors \ b.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
    (Finset.prod_sdiff hsub).symm
  have hprod_sub :
      (∏ p ∈ (a * b).primeFactors, (p - 1)) =
        (∏ p ∈ (a * b).primeFactors \ b.primeFactors, (p - 1)) *
          (∏ p ∈ b.primeFactors, (p - 1)) :=
    (Finset.prod_sdiff hsub).symm
  have hdiff_le :
      (∏ p ∈ (a * b).primeFactors \ b.primeFactors, (p - 1)) ≤
        ∏ p ∈ (a * b).primeFactors \ b.primeFactors, p :=
    Finset.prod_le_prod (fun p _ ↦ Nat.sub_le p 1)
  have hpos1 : 0 < ∏ p ∈ (a * b).primeFactors \ b.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  have hpos2 : 0 < ∏ p ∈ b.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hineq :
      (a * b).totient *
          ((∏ p ∈ (a * b).primeFactors \ b.primeFactors, p) * (∏ p ∈ b.primeFactors, p)) ≤
        (a * b.totient) *
          ((∏ p ∈ (a * b).primeFactors \ b.primeFactors, p) * (∏ p ∈ b.primeFactors, p)) := by
    calc
      (a * b).totient *
          ((∏ p ∈ (a * b).primeFactors \ b.primeFactors, p) * (∏ p ∈ b.primeFactors, p))
          = (a * b).totient * ∏ p ∈ (a * b).primeFactors, p := by rw [← hprod_p]
      _ = (a * b) * ∏ p ∈ (a * b).primeFactors, (p - 1) := hmul_ab
      _ = (a * b) *
            ((∏ p ∈ (a * b).primeFactors \ b.primeFactors, (p - 1)) *
              (∏ p ∈ b.primeFactors, (p - 1))) := by rw [hprod_sub]
      _ = a * (∏ p ∈ (a * b).primeFactors \ b.primeFactors, (p - 1)) *
            (b * ∏ p ∈ b.primeFactors, (p - 1)) := by ring
      _ = a * (∏ p ∈ (a * b).primeFactors \ b.primeFactors, (p - 1)) *
            (b.totient * ∏ p ∈ b.primeFactors, p) := by rw [hmul_b]
      _ ≤ a * (∏ p ∈ (a * b).primeFactors \ b.primeFactors, p) *
            (b.totient * ∏ p ∈ b.primeFactors, p) := by gcongr
      _ = (a * b.totient) *
            ((∏ p ∈ (a * b).primeFactors \ b.primeFactors, p) * (∏ p ∈ b.primeFactors, p)) := by
          ring
  exact Nat.le_of_mul_le_mul_right hineq (mul_pos hpos1 hpos2)

/-- Monotonicity of `n / φ(n)` under positive multiplication: `b / φ(b) ≤ (a * b) / φ(a * b)` for
all `a, b > 0`. -/
theorem div_totient_le_div_totient_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (b : ℝ) / b.totient ≤ ((a * b : ℕ) : ℝ) / (a * b).totient := by
  have htot_b : (0 : ℝ) < b.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hb)
  have htot_ab : (0 : ℝ) < (a * b).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos ha hb))
  rw [div_le_div_iff₀ htot_b htot_ab]
  have hmul : (a * b).totient ≤ a * b.totient := totient_mul_le a b
  have hmulR : ((a * b).totient : ℝ) ≤ (a : ℝ) * (b.totient : ℝ) := by exact_mod_cast hmul
  calc
    (b : ℝ) * ((a * b).totient : ℝ)
        ≤ (b : ℝ) * ((a : ℝ) * (b.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hmulR (Nat.cast_nonneg b)
    _ = ((a * b : ℕ) : ℝ) * (b.totient : ℝ) := by
          push_cast
          ring

/-- Exact doubling identity `(2 * q) / φ(2 * q) = 2 * (q / φ(q))` for odd `q`. -/
theorem div_totient_two_mul_of_odd {q : ℕ} (hq : Odd q) :
    ((2 * q : ℕ) : ℝ) / (2 * q).totient = 2 * ((q : ℝ) / q.totient) := by
  rw [Nat.totient_two_mul_of_odd hq]
  push_cast
  ring

end Nat
