module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT

/-!
# Prime-Reciprocal Riemann Sums and Dyadic Prime Asymptotics for Sono's Sieve

This module proves the prime-distribution asymptotics used in Sono's multidimensional sieve:

1. Quantitative Mertens difference bound `sum_prime_Ioc_inv_sub_log_div_le`.
2. Prime-reciprocal Riemann-sum convergence `tendsto_sum_prime_inv_mul_continuous`.
3. Dyadic Prime Number Theorem `tendsto_piFlat_div`.
4. Coprime $E_2$-minorant asymptotic `tendsto_piBetaCoprime_one_div`.

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory SemiprimeSieve
open scoped Topology

namespace PaperLib.SemiprimeSieve

/-! ### Prime-reciprocal Riemann sums and dyadic Prime Number Theorem -/

/-- Quantitative Mertens difference bound for $\sum_{N^a < p \le N^b} 1/p$. -/
theorem sum_prime_Ioc_inv_sub_log_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {N : ℕ}
    (hNa : 2 ≤ (N : ℝ) ^ a) :
    |(∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
      Real.log (b / a)| ≤ 30 / (a * Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by
    by_contra hle; push Not at hle
    have hN0 : N = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg N)
    subst hN0; rw [Nat.cast_zero, Real.zero_rpow ha.ne'] at hNa; linarith
  have hN1 : (1 : ℝ) < N := by
    by_contra hle; push Not at hle
    have hN1' : (N : ℝ) ≤ 1 := hle
    have : (N : ℝ) ^ a ≤ 1 := Real.rpow_le_one hN_pos.le hN1' ha.le
    linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hNb : 2 ≤ (N : ℝ) ^ b := hNa.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hab)
  have hsum_eq :
      (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) =
      EulerProduct.mertensSecondSum ((N : ℝ) ^ b) -
        EulerProduct.mertensSecondSum ((N : ℝ) ^ a) := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
    have hfl : ⌊(N : ℝ) ^ a⌋₊ ≤ ⌊(N : ℝ) ^ b⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1.le hab)
    have hsub : Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ ⊆ Nat.primesLE ⌊(N : ℝ) ^ b⌋₊ := fun p hp ↦ by
      rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hfl, hp.2⟩
    have hsdiff : Nat.primesLE ⌊(N : ℝ) ^ b⌋₊ \ Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ =
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, hp⟩, hnot⟩
        refine ⟨⟨?_, h1⟩, hp⟩
        by_contra hle; push Not at hle; exact hnot ⟨hle, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨h2, hp⟩, fun ⟨hle, _⟩ ↦ by omega⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
    exact Finset.sum_congr rfl fun _ _ ↦ (one_div _).symm
  rw [hsum_eq]
  have hma := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hNa
  have hmb := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hNb
  have hlog_a : Real.log ((N : ℝ) ^ a) = a * Real.log (N : ℝ) := Real.log_rpow hN_pos a
  have hlog_b : Real.log ((N : ℝ) ^ b) = b * Real.log (N : ℝ) := Real.log_rpow hN_pos b
  rw [hlog_a] at hma; rw [hlog_b] at hmb
  have hlog_diff : Real.log (b * Real.log (N : ℝ)) - Real.log (a * Real.log (N : ℝ)) =
      Real.log (b / a) := by
    rw [Real.log_mul (by linarith) hlogN.ne', Real.log_mul ha.ne' hlogN.ne',
      Real.log_div (by linarith) ha.ne']
    ring
  have halg : EulerProduct.mertensSecondSum ((N : ℝ) ^ b) -
      EulerProduct.mertensSecondSum ((N : ℝ) ^ a) - Real.log (b / a) =
      (EulerProduct.mertensSecondSum ((N : ℝ) ^ b) - Real.log (b * Real.log (N : ℝ)) -
        EulerProduct.meisselMertensConstant) -
      (EulerProduct.mertensSecondSum ((N : ℝ) ^ a) - Real.log (a * Real.log (N : ℝ)) -
        EulerProduct.meisselMertensConstant) := by linarith
  rw [halg]
  have hle_b : 15 / (b * Real.log (N : ℝ)) ≤ 15 / (a * Real.log (N : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos ha hlogN)
      (mul_le_mul_of_nonneg_right hab hlogN.le)
  have h15 : 15 / (a * Real.log (N : ℝ)) + 15 / (a * Real.log (N : ℝ)) =
      30 / (a * Real.log (N : ℝ)) := by ring
  calc _ ≤ |EulerProduct.mertensSecondSum ((N : ℝ) ^ b) - Real.log (b * Real.log (N : ℝ)) -
            EulerProduct.meisselMertensConstant| +
          |EulerProduct.mertensSecondSum ((N : ℝ) ^ a) - Real.log (a * Real.log (N : ℝ)) -
            EulerProduct.meisselMertensConstant| := abs_sub _ _
    _ ≤ 15 / (b * Real.log (N : ℝ)) + 15 / (a * Real.log (N : ℝ)) := add_le_add hmb hma
    _ ≤ 30 / (a * Real.log (N : ℝ)) := by linarith

/-- Prime-reciprocal Riemann-sum convergence: for $0 < a < b$ and continuous $g$ on $[a, b]$,
$\sum_{N^a < p \le N^b} g(\log p / \log N) / p \to \int_a^b g(\xi) / \xi \, d\xi$. -/
theorem tendsto_sum_prime_inv_mul_continuous {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (fun N : ℕ ↦
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
        g (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ))
      atTop (𝓝 (∫ ξ in a..b, g ξ / ξ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hε' : 0 < ε / (4 * Real.log (b / a)) := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * Real.log (b / a))) hε'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M₀ : ℝ := max 1 M
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ (b - a) / (m : ℝ) < δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨max 1 m, le_max_left _ _, ?_⟩
    have hm' : (b - a) / δ < (max 1 m : ℕ) :=
      hm.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))]
    rw [div_lt_iff₀ hδ] at hm'
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      2 ≤ (N : ℝ) ^ a ∧
      (m : ℝ) * (M₀ * (30 / (a * Real.log (N : ℝ)))) < ε / 4 ∧
      (m : ℝ) * ((ε / (4 * Real.log (b / a))) * (30 / (a * Real.log (N : ℝ)))) < ε / 4 := by
    have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ ↦ 30 / (a * Real.log (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
    have h1 := ((hinv.const_mul M₀).const_mul (m : ℝ))
    have h2 := ((hinv.const_mul (ε / (4 * Real.log (b / a)))).const_mul (m : ℝ))
    simp only [mul_zero] at h1 h2
    exact ((hrpow.eventually (eventually_ge_atTop (2 : ℝ))).and
      ((tendsto_order.mp h1).2 (ε / 4) (by positivity))).and
      ((tendsto_order.mp h2).2 (ε / 4) (by positivity)) |>.mono
      fun N ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨N₀, hN₀⟩ := hN_ev
  refine ⟨max N₀ 3, fun N hN ↦ ?_⟩
  obtain ⟨hNa, herr1, herr2⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.dist_eq]
  let ξ : ℕ → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))
  have hξ_mono : ∀ j : ℕ, ξ j ≤ ξ (j + 1) := fun j ↦ by
    dsimp [ξ]; rw [Nat.cast_add, Nat.cast_one]
    nlinarith [div_nonneg (sub_nonneg.mpr hab.le) hm_pos.le]
  have hξ_mem : ∀ j ≤ m, ξ j ∈ Set.Icc a b := fun j hj ↦ by
    dsimp [ξ]
    refine ⟨by nlinarith [div_nonneg (sub_nonneg.mpr hab.le) hm_pos.le], ?_⟩
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have : (j : ℝ) * ((b - a) / (m : ℝ)) ≤ (m : ℝ) * ((b - a) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hj' (div_nonneg (sub_nonneg.mpr hab.le) hm_pos.le)
    rw [mul_div_cancel₀ _ hm_pos.ne'] at this
    linarith
  have hξ0 : ξ 0 = a := by simp [ξ]
  have hξm : ξ m = b := by dsimp [ξ]; rw [mul_div_cancel₀ _ hm_pos.ne']; ring
  let bin (j : ℕ) : Finset ℕ :=
    (Finset.Ioc ⌊(N : ℝ) ^ (ξ j)⌋₊ ⌊(N : ℝ) ^ (ξ (j + 1))⌋₊).filter Nat.Prime
  have hbin_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) bin := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (bin j₁) (bin j₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hj₂ hj₁ hne.symm hp₂ hp₁ (by omega)
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1
    have hfl : ⌊(N : ℝ) ^ (ξ (j₁ + 1))⌋₊ ≤ ⌊(N : ℝ) ^ (ξ j₂)⌋₊ := by
      refine Nat.floor_mono
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_)
      dsimp [ξ]
      have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ j₂ := by exact_mod_cast hlt
      have hstep_nn : 0 ≤ (b - a) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hab.le) hm_pos.le
      linarith [mul_le_mul_of_nonneg_right hle hstep_nn]
    omega
  have hbin_union : (Finset.range m).biUnion bin =
      (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc, bin]
    constructor
    · rintro ⟨j, hj, ⟨hgt, hle⟩, hp⟩
      have hfl1 : ⌊(N : ℝ) ^ a⌋₊ ≤ ⌊(N : ℝ) ^ (ξ j)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (hξ_mem j (le_of_lt hj)).1)
      have hfl2 : ⌊(N : ℝ) ^ (ξ (j + 1))⌋₊ ≤ ⌊(N : ℝ) ^ b⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (hξ_mem (j + 1) hj).2)
      exact ⟨⟨lt_of_le_of_lt hfl1 hgt, hle.trans hfl2⟩, hp⟩
    · rintro ⟨⟨hgt, hle⟩, hp⟩
      have hex : ∃ j < m, p ≤ ⌊(N : ℝ) ^ (ξ (j + 1))⌋₊ := by
        refine ⟨m - 1, Nat.sub_lt hm.1 zero_lt_one, ?_⟩
        rw [Nat.sub_add_cancel hm.1, hξm]; exact hle
      classical
      let j₀ := Nat.find hex
      have hj₀ := Nat.find_spec hex
      refine ⟨j₀, hj₀.1, ⟨?_, hj₀.2⟩, hp⟩
      by_cases h0 : j₀ = 0
      · rwa [h0, hξ0]
      · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one)
        push Not at hmin
        have hltm : j₀ - 1 < m :=
          lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one) hj₀.1
        have hnot : ⌊(N : ℝ) ^ (ξ (j₀ - 1 + 1))⌋₊ < p := hmin hltm
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hnot
  have hcont_div : ContinuousOn (fun t : ℝ ↦ g t / t) (Set.Icc a b) :=
    hg.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne'
  have hint_split : (∫ t in a..b, g t / t) =
      ∑ j ∈ Finset.range m, ∫ t in ξ j..ξ (j + 1), g t / t := by
    have hind : ∀ n ≤ m, (∫ t in a..ξ n, g t / t) =
        ∑ j ∈ Finset.range n, ∫ t in ξ j..ξ (j + 1), g t / t := by
      intro n hn
      induction n with
      | zero => simp [hξ0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn)]
        have hi1 : IntervalIntegrable (fun t ↦ g t / t) volume a (ξ n) :=
          (hcont_div.mono (by
            rw [Set.uIcc_of_le (hξ_mem n (Nat.le_of_succ_le hn)).1]
            exact Set.Icc_subset_Icc_right (hξ_mem n (Nat.le_of_succ_le hn)).2)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun t ↦ g t / t) volume (ξ n) (ξ (n + 1)) :=
          (hcont_div.mono (by
            rw [Set.uIcc_of_le (hξ_mono n)]
            exact Set.Icc_subset_Icc (hξ_mem n (Nat.le_of_succ_le hn)).1
              (hξ_mem (n + 1) hn).2)).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    simpa [hξm] using hind m le_rfl
  rw [← hbin_union, Finset.sum_biUnion hbin_disj, hint_split, ← Finset.sum_sub_distrib]
  have hbin_bd : ∀ j ∈ Finset.range m,
      |(∑ p ∈ bin j, g (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ)) -
        ∫ t in ξ j..ξ (j + 1), g t / t| ≤
      2 * (ε / (4 * Real.log (b / a))) * Real.log (ξ (j + 1) / ξ j) +
      (M₀ + ε / (4 * Real.log (b / a))) * (30 / (a * Real.log (N : ℝ))) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hξj_mem := hξ_mem j (le_of_lt hj_lt)
    have hξj1_mem := hξ_mem (j + 1) hj_lt
    have hξj_pos : 0 < ξ j := lt_of_lt_of_le ha hξj_mem.1
    have hlog_inv : ∫ t in ξ j..ξ (j + 1), (1 / t) = Real.log (ξ (j + 1) / ξ j) := by
      have hmem0 : (0 : ℝ) ∉ Set.uIcc (ξ j) (ξ (j + 1)) := by
        rw [Set.uIcc_of_le (hξ_mono j)]; intro h0; linarith [h0.1]
      simpa using integral_one_div hmem0
    have hNa_j : 2 ≤ (N : ℝ) ^ (ξ j) :=
      hNa.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hξj_mem.1)
    have hmert_j : |(∑ p ∈ bin j, (p : ℝ)⁻¹) - Real.log (ξ (j + 1) / ξ j)| ≤
        30 / (a * Real.log (N : ℝ)) := by
      refine (sum_prime_Ioc_inv_sub_log_div_le hξj_pos (hξ_mono j) hNa_j).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos ha hlogN)
        (mul_le_mul_of_nonneg_right hξj_mem.1 hlogN.le)
    have hsum_inv_le : (∑ p ∈ bin j, (p : ℝ)⁻¹) ≤
        Real.log (ξ (j + 1) / ξ j) + 30 / (a * Real.log (N : ℝ)) := by
      linarith [(abs_le.mp hmert_j).2]
    have hp1 : |(∑ p ∈ bin j, g (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ)) -
        g (ξ j) * ∑ p ∈ bin j, (p : ℝ)⁻¹| ≤
        (ε / (4 * Real.log (b / a))) * ∑ p ∈ bin j, (p : ℝ)⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      have hp_ioc := (Finset.mem_filter.mp hp).1
      have hp_gt : (N : ℝ) ^ (ξ j) < (p : ℝ) := by
        have h1 : ⌊(N : ℝ) ^ (ξ j)⌋₊ < p := (Finset.mem_Ioc.mp hp_ioc).1
        have h2 : (N : ℝ) ^ (ξ j) < (⌊(N : ℝ) ^ (ξ j)⌋₊ + 1 : ℕ) := by
          push_cast; exact Nat.lt_floor_add_one _
        exact lt_of_lt_of_le h2 (Nat.cast_le.mpr h1)
      have hp_le : (p : ℝ) ≤ (N : ℝ) ^ (ξ (j + 1)) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp_ioc).2).trans
          (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
      have ht_lo : ξ j ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
        rw [le_div_iff₀ hlogN, ← Real.log_rpow hN_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hp_gt.le
      have ht_hi : Real.log (p : ℝ) / Real.log (N : ℝ) ≤ ξ (j + 1) := by
        rw [div_le_iff₀ hlogN, ← Real.log_rpow hN_pos]
        exact Real.log_le_log (lt_trans (Real.rpow_pos_of_pos hN_pos _) hp_gt) hp_le
      have ht_mem : Real.log (p : ℝ) / Real.log (N : ℝ) ∈ Set.Icc a b :=
        ⟨hξj_mem.1.trans ht_lo, ht_hi.trans hξj1_mem.2⟩
      have hdist : dist (Real.log (p : ℝ) / Real.log (N : ℝ)) (ξ j) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_lo)]
        have hstep : ξ (j + 1) - ξ j = (b - a) / (m : ℝ) := by
          dsimp [ξ]; rw [Nat.cast_add, Nat.cast_one]; ring
        linarith [hm.2]
      have hgd : |g (Real.log (p : ℝ) / Real.log (N : ℝ)) - g (ξ j)| ≤
          ε / (4 * Real.log (b / a)) :=
        (Real.dist_eq _ _ ▸ hδ_uc _ ht_mem (ξ j) hξj_mem hdist).le
      rw [div_eq_mul_inv, ← sub_mul, abs_mul,
        abs_of_nonneg (a := (p : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_right hgd (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hp2 : |g (ξ j) * (∑ p ∈ bin j, (p : ℝ)⁻¹) -
        g (ξ j) * Real.log (ξ (j + 1) / ξ j)| ≤ M₀ * (30 / (a * Real.log (N : ℝ))) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM (ξ j) hξj_mem).trans (le_max_right _ _))
        hmert_j (abs_nonneg _) hM₀_pos.le
    have hp3 : |g (ξ j) * Real.log (ξ (j + 1) / ξ j) - ∫ t in ξ j..ξ (j + 1), g t / t| ≤
        (ε / (4 * Real.log (b / a))) * Real.log (ξ (j + 1) / ξ j) := by
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ g (ξ j) / t) volume (ξ j) (ξ (j + 1)) := by
        refine (ContinuousOn.div continuousOn_const continuousOn_id
          fun t ht ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le (hξ_mono j)] at ht; change t ≠ 0; linarith [ht.1]
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ g t / t) volume (ξ j) (ξ (j + 1)) :=
        (hcont_div.mono (by
          rw [Set.uIcc_of_le (hξ_mono j)]
          exact Set.Icc_subset_Icc hξj_mem.1 hξj1_mem.2)).intervalIntegrable
      have hconst_int : g (ξ j) * Real.log (ξ (j + 1) / ξ j) =
          ∫ t in ξ j..ξ (j + 1), g (ξ j) / t := by
        rw [← hlog_inv, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hconst_int, ← intervalIntegral.integral_sub hi1 hi2]
      have hle_int : |∫ t in ξ j..ξ (j + 1), (g (ξ j) / t - g t / t)| ≤
          ∫ t in ξ j..ξ (j + 1), (ε / (4 * Real.log (b / a))) * (1 / t) := by
        rw [intervalIntegral.integral_of_le (hξ_mono j),
          intervalIntegral.integral_of_le (hξ_mono j)]
        refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
        refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht ↦ ?_
        · exact (hi1.sub hi2).abs.1
        · exact ((ContinuousOn.mul continuousOn_const (continuousOn_const.div continuousOn_id
            fun t ht' ↦ by
              rw [Set.uIcc_of_le (hξ_mono j)] at ht'
              change t ≠ 0; linarith [ht'.1])).intervalIntegrable).1
        · have ht_mem : t ∈ Set.Icc a b := ⟨hξj_mem.1.trans ht.1.le, ht.2.trans hξj1_mem.2⟩
          have hdist : dist (ξ j) t < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
            have hstep : ξ (j + 1) - ξ j = (b - a) / (m : ℝ) := by
              dsimp [ξ]; rw [Nat.cast_add, Nat.cast_one]; ring
            linarith [ht.2, hm.2]
          have hgd : |g (ξ j) - g t| ≤ ε / (4 * Real.log (b / a)) :=
            (Real.dist_eq _ _ ▸ hδ_uc (ξ j) hξj_mem t ht_mem hdist).le
          rw [← sub_div, abs_div, abs_of_pos (lt_trans hξj_pos ht.1)]
          calc |g (ξ j) - g t| / t ≤ (ε / (4 * Real.log (b / a))) / t :=
                div_le_div_of_nonneg_right hgd (lt_trans hξj_pos ht.1).le
            _ = (ε / (4 * Real.log (b / a))) * (1 / t) := by ring
      calc _ ≤ ∫ t in ξ j..ξ (j + 1), (ε / (4 * Real.log (b / a))) * (1 / t) := hle_int
        _ = (ε / (4 * Real.log (b / a))) * Real.log (ξ (j + 1) / ξ j) := by
            rw [intervalIntegral.integral_const_mul, hlog_inv]
    have htri := (abs_sub_le _ (g (ξ j) * ∑ p ∈ bin j, (p : ℝ)⁻¹) _).trans
      (add_le_add hp1 ((abs_sub_le _ (g (ξ j) * Real.log (ξ (j + 1) / ξ j)) _).trans
        (add_le_add hp2 hp3)))
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_inv_le hε'.le
    linarith
  have hlog_tele : ∑ j ∈ Finset.range m, Real.log (ξ (j + 1) / ξ j) = Real.log (b / a) := by
    have hstep : ∀ j ∈ Finset.range m,
        Real.log (ξ (j + 1) / ξ j) = Real.log (ξ (j + 1)) - Real.log (ξ j) := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      exact Real.log_div (lt_of_lt_of_le ha (hξ_mem (j + 1) hj_lt).1).ne'
        (lt_of_lt_of_le ha (hξ_mem j (le_of_lt hj_lt)).1).ne'
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun j ↦ Real.log (ξ j)), hξ0, hξm,
      Real.log_div (lt_trans ha hab).ne' ha.ne']
  calc _ ≤ ∑ j ∈ Finset.range m,
          |(∑ p ∈ bin j, g (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ)) -
            ∫ t in ξ j..ξ (j + 1), g t / t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m,
          (2 * (ε / (4 * Real.log (b / a))) * Real.log (ξ (j + 1) / ξ j) +
            (M₀ + ε / (4 * Real.log (b / a))) * (30 / (a * Real.log (N : ℝ)))) :=
          Finset.sum_le_sum hbin_bd
    _ = 2 * (ε / (4 * Real.log (b / a))) * Real.log (b / a) +
        (m : ℝ) * (M₀ * (30 / (a * Real.log (N : ℝ)))) +
        (m : ℝ) * ((ε / (4 * Real.log (b / a))) * (30 / (a * Real.log (N : ℝ)))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlog_tele, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; ring
    _ = ε / 2 + (m : ℝ) * (M₀ * (30 / (a * Real.log (N : ℝ)))) +
        (m : ℝ) * ((ε / (4 * Real.log (b / a))) * (30 / (a * Real.log (N : ℝ)))) := by
          congr 2; field_simp [hlog_pos.ne']; ring
    _ < ε := by linarith

/-- Dyadic Prime Number Theorem: $\pi^\flat(M) / (M / \log M) \to 1$ as $M \to \infty$. -/
theorem tendsto_piFlat_div :
    Tendsto (fun M : ℕ ↦ (piFlat M : ℝ) / ((M : ℝ) / Real.log (M : ℝ))) atTop (𝓝 1) := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  have htheta_diff : Tendsto (fun M : ℕ ↦
      (Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ)) / (M : ℝ))
      atTop (𝓝 1) := by
    have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_atTop_atBot.mpr fun b ↦ ?_).comp
          (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
    · have h1 : Tendsto (fun M : ℕ ↦
          3 * C * Real.exp (-c * Real.sqrt (Real.log ((M - 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
        have hsub : Tendsto (fun M : ℕ ↦ ((M - 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
        simpa using (hexp_zero.comp hsub).const_mul (3 * C)
      rw [Metric.tendsto_atTop] at h1 ⊢
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := h1 ε hε
      refine ⟨max M₀ 4, fun M hM ↦ ?_⟩
      have hM4 : 4 ≤ M := le_trans (le_max_right _ _) hM
      have hM_pos : (0 : ℝ) < M := by positivity
      have h2m1 : (2 : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * M - 1)
      have hm1 : (2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
      have hb1 := htheta _ h2m1
      have hb2 := htheta _ hm1
      have hmono : Real.exp (-c * Real.sqrt (Real.log ((2 * M - 1 : ℕ) : ℝ))) ≤
          Real.exp (-c * Real.sqrt (Real.log ((M - 1 : ℕ) : ℝ))) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Real.sqrt_le_sqrt (Real.log_le_log (by linarith)
            (by exact_mod_cast (by omega : M - 1 ≤ 2 * M - 1)))) (by linarith))
      have hdiff_eq : ((2 * M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ) = (M : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
      have herr : |(Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ)) /
          (M : ℝ) - 1| ≤ 3 * C * Real.exp (-c * Real.sqrt (Real.log ((M - 1 : ℕ) : ℝ))) := by
        rw [show (Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ)) /
            (M : ℝ) - 1 =
            ((Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - ((2 * M - 1 : ℕ) : ℝ)) -
              (Chebyshev.theta ((M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ))) / (M : ℝ) by
          field_simp [hM_pos.ne']; linarith]
        rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
        have htri := (abs_sub _ _).trans (add_le_add hb1 hb2)
        have hle1 : ((2 * M - 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; linarith
        have hle2 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        calc _ ≤ C * (2 * (M : ℝ)) * Real.exp (-c * Real.sqrt (Real.log ((M - 1 : ℕ) : ℝ))) +
              C * (M : ℝ) * Real.exp (-c * Real.sqrt (Real.log ((M - 1 : ℕ) : ℝ))) :=
              htri.trans (add_le_add
                (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hC.le) hmono (Real.exp_pos _).le
                  (by positivity))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hC.le)
                  (Real.exp_pos _).le))
          _ = 3 * C * Real.exp (-c * Real.sqrt (Real.log ((M - 1 : ℕ) : ℝ))) * (M : ℝ) := by ring
      have hM_lt := hM₀ M (le_trans (le_max_left _ _) hM)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM_lt
      rw [Real.dist_eq]
      exact herr.trans_lt hM_lt
    · refine ⟨max 0 (-b / c), fun y hy ↦ ?_⟩
      have h1 : -b / c ≤ y := (le_max_right _ _).trans hy
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h2
      linarith
  have hlog_ratio : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / Real.log ((2 * M : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ ↦ Real.log 2 / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun M : ℕ ↦ (1 + Real.log 2 / Real.log (M : ℝ))⁻¹) atTop (𝓝 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add h1
      have hinv := hadd.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa using hinv
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with M hM
    have hlogM : Real.log (M : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < M))).ne'
    have hlog2M : Real.log ((2 * M : ℕ) : ℝ) = Real.log 2 + Real.log (M : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero (by positivity)]
    rw [hlog2M]
    field_simp [hlogM, show Real.log 2 + Real.log (M : ℝ) ≠ 0 by
      have : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      linarith]
    ring
  have htd : ∀ M : ℕ, 1 ≤ M →
      Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ) =
        ∑ p ∈ (Finset.Ico M (2 * M)).filter Nat.Prime, Real.log (p : ℝ) := by
    intro M hM
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.floor_natCast]
    have hsub : (Finset.Icc 0 (M - 1)).filter Nat.Prime ⊆
        (Finset.Icc 0 (2 * M - 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega))
    have hsdiff : (Finset.Icc 0 (2 * M - 1)).filter Nat.Prime \
        (Finset.Icc 0 (M - 1)).filter Nat.Prime = (Finset.Ico M (2 * M)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
        refine ⟨⟨?_, by omega⟩, hp⟩
        by_contra hlt; exact hnot ⟨⟨Nat.zero_le p, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨⟨Nat.zero_le p, by omega⟩, hp⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
  have hlower : Tendsto (fun M : ℕ ↦
      ((Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ)) / (M : ℝ)) *
        (Real.log (M : ℝ) / Real.log ((2 * M : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa using htheta_diff.mul hlog_ratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower htheta_diff ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with M hM
    have hM_pos : (0 : ℝ) < M := by positivity
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlog2M : 0 < Real.log ((2 * M : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * M))
    have hle_sum : Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ) ≤
        (piFlat M : ℝ) * Real.log ((2 * M : ℕ) : ℝ) := by
      rw [htd M (by omega), piFlat_def, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp ↦ Real.log_le_log
        (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
        (by exact_mod_cast le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2)
    rw [div_div_eq_mul_div]
    calc _ = (Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ)) *
            Real.log (M : ℝ) / ((M : ℝ) * Real.log ((2 * M : ℕ) : ℝ)) := by ring
      _ ≤ ((piFlat M : ℝ) * Real.log ((2 * M : ℕ) : ℝ)) * Real.log (M : ℝ) /
            ((M : ℝ) * Real.log ((2 * M : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_sum hlogM.le) (by positivity)
      _ = (piFlat M : ℝ) * Real.log (M : ℝ) / (M : ℝ) := by
          field_simp [hM_pos.ne', hlog2M.ne']
  · filter_upwards [eventually_ge_atTop 4] with M hM
    have hM_pos : (0 : ℝ) < M := by positivity
    have hge_sum : (piFlat M : ℝ) * Real.log (M : ℝ) ≤
        Chebyshev.theta ((2 * M - 1 : ℕ) : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ) := by
      rw [htd M (by omega), piFlat_def, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp ↦ Real.log_le_log hM_pos
        (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right hge_sum hM_pos.le

private lemma natFloor_div (N p : ℕ) : ⌊(N : ℝ) / (p : ℝ)⌋₊ = N / p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hpR]
    exact_mod_cast Nat.div_mul_le_self N p
  · rw [div_lt_iff₀ hpR]
    have hlt : N < (N / p + 1) * p := by
      have := Nat.lt_div_mul_add hp_pos (a := N)
      linarith
    exact_mod_cast hlt

private lemma piBetaCoprime_one_eq_sum_primes {N : ℕ} {η : ℝ} (hN : 1 ≤ N) :
    piBetaCoprime N η 1 =
      ∑ p₁ ∈ (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime,
        (((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set P₁ := (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  rw [piBetaCoprime_def]
  have hcop1 : (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime 1) = Finset.Ioc N (2 * N) := by
    ext n; simp
  rw [hcop1]
  classical
  have hsum_card : (∑ n ∈ Finset.Ioc N (2 * N), sonoMinorant N η n) =
      (((Finset.Ioc N (2 * N)).filter (IsSonoMinorantNumber N η)).card : ℝ) := by
    simp_rw [sonoMinorant_def]
    rw [Finset.sum_boole]
  rw [hsum_card, ← Nat.cast_sum]
  congr 1
  let S2 (p₁ : ℕ) : Finset ℕ := (Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime
  have hbij : (Finset.Ioc N (2 * N)).filter (IsSonoMinorantNumber N η) =
      (P₁.sigma S2).image (fun x ↦ x.1 * x.2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_sigma,
      isSonoMinorantNumber_iff, P₁, S2]
    constructor
    · rintro ⟨⟨hgt, hle⟩, p₁, p₂, hp₁, hp₂, hp1_lo, hp1_hi, hp2_lo, rfl⟩
      have hp1_fl1 : ⌊(N : ℝ) ^ η⌋₊ < p₁ := by
        by_contra h; push Not at h
        have : (p₁ : ℝ) ≤ (N : ℝ) ^ η :=
          (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
        linarith
      have hp1_fl2 : p₁ ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := Nat.le_floor hp1_hi
      have hp2_lo' : N / p₁ < p₂ := by rw [Nat.div_lt_iff_lt_mul hp₁.pos]; linarith
      have hp2_hi' : p₂ ≤ 2 * N / p₁ := by rw [Nat.le_div_iff_mul_le hp₁.pos]; linarith
      exact ⟨⟨p₁, p₂⟩, ⟨⟨⟨hp1_fl1, hp1_fl2⟩, hp₁⟩, ⟨⟨hp2_lo', hp2_hi'⟩, hp₂⟩⟩, rfl⟩
    · rintro ⟨⟨p₁, p₂⟩, ⟨⟨⟨h1, h2⟩, hp₁⟩, ⟨⟨h3, h4⟩, hp₂⟩⟩, rfl⟩
      have hp1_lo : (N : ℝ) ^ η < (p₁ : ℝ) := by
        have : (N : ℝ) ^ η < (⌊(N : ℝ) ^ η⌋₊ + 1 : ℕ) := by
          push_cast; exact Nat.lt_floor_add_one _
        exact lt_of_lt_of_le this (Nat.cast_le.mpr h1)
      have hp1_hi : (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        (Nat.cast_le.mpr h2).trans (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
      have hgt : N < p₁ * p₂ := by have := (Nat.div_lt_iff_lt_mul hp₁.pos).mp h3; linarith
      have hle : p₁ * p₂ ≤ 2 * N := by have := (Nat.le_div_iff_mul_le hp₁.pos).mp h4; linarith
      have hp2_lo : (N : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) := by
        have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        have hmul : (N : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)]
      exact ⟨⟨hgt, hle⟩, p₁, p₂, hp₁, hp₂, hp1_lo, hp1_hi, hp2_lo, rfl⟩
  have hinj : Set.InjOn (fun x : (Σ _p₁ : ℕ, ℕ) ↦ x.1 * x.2)
      ((P₁.sigma S2 : Finset _) : Set _) := by
    rintro ⟨p₁, p₂⟩ h₁ ⟨q₁, q₂⟩ h₂ heq
    rcases Finset.mem_sigma.mp h₁ with ⟨hp₁, hp₂⟩
    rcases Finset.mem_sigma.mp h₂ with ⟨hq₁, hq₂⟩
    have hp1_pr := (Finset.mem_filter.mp hp₁).2
    have hq1_pr := (Finset.mem_filter.mp hq₁).2
    have hq2_pr := (Finset.mem_filter.mp hq₂).2
    have hp1_le : (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2).trans
        (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
    have hq1_le : (q₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).2).trans
        (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
    have hq2_gt : (N : ℝ) ^ (1 / 2 : ℝ) < (q₂ : ℝ) := by
      have hgt : N < q₁ * q₂ := by
        have := (Nat.div_lt_iff_lt_mul hq1_pr.pos).mp
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1
        linarith
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hmul : (N : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hgt
      nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)]
    have hp1_dvd : p₁ ∣ q₁ * q₂ := ⟨p₂, heq.symm⟩
    rcases (hp1_pr.dvd_mul.mp hp1_dvd) with h1 | h2
    · have hpq : p₁ = q₁ := (Nat.prime_dvd_prime_iff_eq hp1_pr hq1_pr).mp h1
      subst hpq
      have hp2q2 : p₂ = q₂ := Nat.eq_of_mul_eq_mul_left hp1_pr.pos heq
      subst hp2q2; rfl
    · have hpq : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp1_pr hq2_pr).mp h2
      subst hpq; linarith
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_sigma]

private lemma abs_card_prime_Ioc_div_sub_piFlat_le {N p₁ : ℕ} (hp1_pos : 0 < p₁) :
    |((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) -
      (piFlat (N / p₁) : ℝ)| ≤ 3 := by
  have h2M_le : 2 * (N / p₁) ≤ 2 * N / p₁ := by
    have : 2 * (N / p₁) * p₁ ≤ 2 * N := by
      calc 2 * (N / p₁) * p₁ = 2 * ((N / p₁) * p₁) := by ring
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N p₁)
    exact (Nat.le_div_iff_mul_le hp1_pos).mpr this
  have h2M_ge : 2 * N / p₁ ≤ 2 * (N / p₁) + 1 := by
    have hdiv : N < (N / p₁ + 1) * p₁ := by
      have := Nat.lt_div_mul_add hp1_pos (a := N)
      linarith
    have h2 : 2 * N < (2 * (N / p₁) + 2) * p₁ := by
      have : (2 * (N / p₁) + 2) * p₁ = 2 * ((N / p₁ + 1) * p₁) := by ring
      linarith
    have := (Nat.div_lt_iff_lt_mul hp1_pos).mpr h2
    omega
  have h1 : (((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) ≤
      piFlat (N / p₁) + 2 := by
    rw [piFlat_def]
    have hsub : (Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime ⊆
        (Finset.Ico (N / p₁) (2 * (N / p₁))).filter Nat.Prime ∪
          {2 * (N / p₁), 2 * (N / p₁) + 1} := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hioc, hqp⟩
      rcases Finset.mem_Ioc.mp hioc with ⟨hgt, hle⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hlt : q < 2 * (N / p₁)
      · exact Or.inl ⟨⟨by omega, hlt⟩, hqp⟩
      · exact Or.inr (by omega)
    calc _ ≤ ((Finset.Ico (N / p₁) (2 * (N / p₁))).filter Nat.Prime ∪
            {2 * (N / p₁), 2 * (N / p₁) + 1}).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Ico (N / p₁) (2 * (N / p₁))).filter Nat.Prime).card +
            ({2 * (N / p₁), 2 * (N / p₁) + 1} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ ≤ _ + 2 := Nat.add_le_add_left Finset.card_le_two _
  have h2 : piFlat (N / p₁) ≤
      (((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) + 1 := by
    rw [piFlat_def]
    have hsub : (Finset.Ico (N / p₁) (2 * (N / p₁))).filter Nat.Prime ⊆
        (Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime ∪ {N / p₁} := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hico, hqp⟩
      rcases Finset.mem_Ico.mp hico with ⟨hge, hlt⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      by_cases heq : q = N / p₁
      · exact Or.inr heq
      · exact Or.inl ⟨⟨by omega, by omega⟩, hqp⟩
    calc _ ≤ ((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime ∪ {N / p₁}).card :=
          Finset.card_le_card hsub
      _ ≤ _ + ({N / p₁} : Finset ℕ).card := Finset.card_union_le _ _
      _ = _ + 1 := by simp
  rw [abs_le]
  have h1R : ((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) ≤
      (piFlat (N / p₁) : ℝ) + 2 := by exact_mod_cast h1
  have h2R : (piFlat (N / p₁) : ℝ) ≤
      ((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) + 1 := by
    exact_mod_cast h2
  constructor <;> linarith

private lemma piBetaCoprime_term_bound {N p₁ : ℕ} {δ : ℝ} (hN16 : 16 ≤ N) (hδ : 0 < δ)
    (hp1_pos : 0 < p₁) (hp1_le : (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hM_ge4 : 4 ≤ N / p₁)
    (hpi_err : |(piFlat (N / p₁) : ℝ) / (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) - 1| <
      δ) :
    |((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) /
        ((N : ℝ) / Real.log (N : ℝ)) -
      (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)| ≤
    3 * Real.log (N : ℝ) / (N : ℝ) +
      (δ * 3 + 3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) +
        6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) * (p₁ : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hp1R : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp1_pos
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_ge : (8 / 3 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN16)
    linarith
  have hsqrtN_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN16) (by norm_num)
  have hden_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) - 1 := by linarith
  have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hNp1_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (p₁ : ℝ) := by
    rw [le_div_iff₀ hp1R]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hp1_le (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) := hsq
  have hM_pos : (0 : ℝ) < (N / p₁ : ℕ) := by exact_mod_cast (by omega : 0 < N / p₁)
  have hM_ge4R : (4 : ℝ) ≤ (N / p₁ : ℕ) := by exact_mod_cast hM_ge4
  have hlogM : 0 < Real.log ((N / p₁ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogNp1 : Real.log ((N : ℝ) / (p₁ : ℝ)) =
      (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
    rw [Real.log_div hN_pos.ne' hp1R.ne']; field_simp [hlogN.ne']
  have h1mξ : (1 / 2 : ℝ) ≤ 1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ) := by
    have hlogp : Real.log (p₁ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
      rw [← Real.log_rpow hN_pos]
      exact Real.log_le_log hp1R hp1_le
    have : Real.log (p₁ : ℝ) / Real.log (N : ℝ) ≤ 1 / 2 := (div_le_iff₀ hlogN).mpr hlogp
    linarith
  have hlog_ge_half : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (p₁ : ℝ)) := by
    rw [hlogNp1]; nlinarith
  have hM_lo : (N : ℝ) / (p₁ : ℝ) - 1 ≤ ((N / p₁ : ℕ) : ℝ) := by
    rw [← natFloor_div N p₁]; linarith [Nat.lt_floor_add_one ((N : ℝ) / (p₁ : ℝ))]
  have hM_hi : ((N / p₁ : ℕ) : ℝ) ≤ (N : ℝ) / (p₁ : ℝ) := by
    rw [← natFloor_div N p₁]; exact Nat.floor_le (by positivity)
  have hsub_log : Real.log ((N : ℝ) / (p₁ : ℝ)) - Real.log ((N / p₁ : ℕ) : ℝ) ≤
      1 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) := by
    rw [← Real.log_div (by positivity) hM_pos.ne']
    calc Real.log (((N : ℝ) / (p₁ : ℝ)) / ((N / p₁ : ℕ) : ℝ))
        ≤ ((N : ℝ) / (p₁ : ℝ)) / ((N / p₁ : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ = ((N : ℝ) / (p₁ : ℝ) - ((N / p₁ : ℕ) : ℝ)) / ((N / p₁ : ℕ) : ℝ) := by
          field_simp [hM_pos.ne']
      _ ≤ 1 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) :=
          div_le_div₀ zero_le_one (by linarith) hden_pos (by linarith)
  have hsub_log_nn : 0 ≤ Real.log ((N : ℝ) / (p₁ : ℝ)) - Real.log ((N / p₁ : ℕ) : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hM_pos hM_hi)
  have hlogM_ge38 : (3 / 8 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / p₁ : ℕ) : ℝ) := by
    have h13 : 1 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) ≤ (1 / 3 : ℝ) := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  have ht1 : |((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) /
        ((N : ℝ) / Real.log (N : ℝ)) -
      (piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))| ≤
      3 * Real.log (N : ℝ) / (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos (div_pos hN_pos hlogN), div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_card_prime_Ioc_div_sub_piFlat_le hp1_pos) hlogN.le) hN_pos.le
  have hM_logM_le : (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
        ((N : ℝ) / Real.log (N : ℝ)) ≤ 3 * (p₁ : ℝ)⁻¹ := by
    have hnum : ((N / p₁ : ℕ) : ℝ) * Real.log (N : ℝ) ≤
        ((N : ℝ) / (p₁ : ℝ)) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hM_hi hlogN.le
    have hden : (N : ℝ) * ((3 / 8 : ℝ) * Real.log (N : ℝ)) ≤
        (N : ℝ) * Real.log ((N / p₁ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogM_ge38 hN_pos.le
    calc (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ))
        = (((N / p₁ : ℕ) : ℝ) * Real.log (N : ℝ)) /
            ((N : ℝ) * Real.log ((N / p₁ : ℕ) : ℝ)) := by
          field_simp [hlogM.ne', hN_pos.ne', hlogN.ne']
      _ ≤ (((N : ℝ) / (p₁ : ℝ)) * Real.log (N : ℝ)) /
            ((N : ℝ) * ((3 / 8 : ℝ) * Real.log (N : ℝ))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (8 / 3 : ℝ) * (p₁ : ℝ)⁻¹ := by field_simp [hp1R.ne', hN_pos.ne', hlogN.ne']
      _ ≤ 3 * (p₁ : ℝ)⁻¹ := by gcongr; norm_num
  have ht2 : |(piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) -
        (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ))| ≤ (δ * 3) * (p₁ : ℝ)⁻¹ := by
    have halg : (piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) -
        (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ)) =
        ((piFlat (N / p₁) : ℝ) / (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) - 1) *
          ((((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
            ((N : ℝ) / Real.log (N : ℝ))) := by
      have hpos : (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) ≠ 0 :=
        (div_pos hM_pos hlogM).ne'
      field_simp [hpos, hN_pos.ne', hlogN.ne']
    rw [halg, abs_mul,
      abs_of_nonneg (a := (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
        ((N : ℝ) / Real.log (N : ℝ))) (by positivity)]
    calc _ ≤ δ * (3 * (p₁ : ℝ)⁻¹) := mul_le_mul hpi_err.le hM_logM_le (by positivity) hδ.le
      _ = _ := by ring
  have ht3a : |(((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ)) -
        (((N : ℝ) / (p₁ : ℝ)) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ))| ≤
      (3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) * (p₁ : ℝ)⁻¹ := by
    have halg : (((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ)) -
        (((N : ℝ) / (p₁ : ℝ)) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ)) =
        -((((N : ℝ) / (p₁ : ℝ) - ((N / p₁ : ℕ) : ℝ)) * Real.log (N : ℝ)) /
          ((N : ℝ) * Real.log ((N / p₁ : ℕ) : ℝ))) := by
      field_simp [hlogM.ne', hN_pos.ne', hlogN.ne', hp1R.ne']; ring
    rw [halg, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hlogN.le)
      (by positivity))]
    calc _ ≤ (1 * Real.log (N : ℝ)) / ((N : ℝ) * ((3 / 8 : ℝ) * Real.log (N : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hlogN.le)
            (by positivity) (mul_le_mul_of_nonneg_left hlogM_ge38 hN_pos.le)
      _ = (8 / 3 : ℝ) / (N : ℝ) := by field_simp [hlogN.ne', hN_pos.ne']
      _ ≤ 3 / (((N : ℝ) ^ (1 / 2 : ℝ) - 1) * (p₁ : ℝ)) := by
          have hprod : ((N : ℝ) ^ (1 / 2 : ℝ) - 1) * (p₁ : ℝ) ≤ (N : ℝ) := by
            calc ((N : ℝ) ^ (1 / 2 : ℝ) - 1) * (p₁ : ℝ)
                ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                  mul_le_mul (by linarith) hp1_le hp1R.le (by positivity)
              _ = (N : ℝ) := hsq
          exact div_le_div₀ (by norm_num) (by norm_num) (mul_pos hden_pos hp1R) hprod
      _ = (3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) * (p₁ : ℝ)⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
  have ht3b : |(((N : ℝ) / (p₁ : ℝ)) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ)) -
        (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)| ≤
      (6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) * (p₁ : ℝ)⁻¹ := by
    have htarget : (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ) =
        (((N : ℝ) / (p₁ : ℝ)) / Real.log ((N : ℝ) / (p₁ : ℝ))) /
          ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [hlogNp1]
      have h1m0 : 1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ) ≠ 0 := by linarith
      field_simp [hp1R.ne', hN_pos.ne', hlogN.ne', h1m0]
    rw [htarget]
    have hlogNp1_pos : 0 < Real.log ((N : ℝ) / (p₁ : ℝ)) := by linarith
    have halg : (((N : ℝ) / (p₁ : ℝ)) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ)) -
        (((N : ℝ) / (p₁ : ℝ)) / Real.log ((N : ℝ) / (p₁ : ℝ))) /
          ((N : ℝ) / Real.log (N : ℝ)) =
        (p₁ : ℝ)⁻¹ * (Real.log (N : ℝ) *
          (Real.log ((N : ℝ) / (p₁ : ℝ)) - Real.log ((N / p₁ : ℕ) : ℝ)) /
            (Real.log ((N / p₁ : ℕ) : ℝ) * Real.log ((N : ℝ) / (p₁ : ℝ)))) := by
      field_simp [hp1R.ne', hN_pos.ne', hlogN.ne', hlogM.ne', hlogNp1_pos.ne']
    rw [halg, abs_mul, abs_of_pos (inv_pos.mpr hp1R),
      abs_of_nonneg (div_nonneg (mul_nonneg hlogN.le hsub_log_nn) (by positivity)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hp1R.le)
    have hden_prod : (3 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        Real.log ((N / p₁ : ℕ) : ℝ) * Real.log ((N : ℝ) / (p₁ : ℝ)) := by
      calc (3 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2
          = ((3 / 8 : ℝ) * Real.log (N : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by ring
        _ ≤ Real.log ((N / p₁ : ℕ) : ℝ) * Real.log ((N : ℝ) / (p₁ : ℝ)) :=
            mul_le_mul hlogM_ge38 hlog_ge_half (by positivity) hlogM.le
    calc _ ≤ (Real.log (N : ℝ) * (1 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) /
            ((3 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hsub_log hlogN.le) (by positivity) hden_prod
      _ = (16 / 3 : ℝ) / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) := by
          field_simp [hlogN.ne', hden_pos.ne']
      _ ≤ 6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) := by gcongr; norm_num
  have htri := (abs_sub_le _ ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))) _).trans
    (add_le_add ht1
      ((abs_sub_le _ ((((N / p₁ : ℕ) : ℝ) / Real.log ((N / p₁ : ℕ) : ℝ)) /
          ((N : ℝ) / Real.log (N : ℝ))) _).trans
        (add_le_add ht2
          ((abs_sub_le _ ((((N : ℝ) / (p₁ : ℝ)) / Real.log ((N / p₁ : ℕ) : ℝ)) /
              ((N : ℝ) / Real.log (N : ℝ))) _).trans
            (add_le_add ht3a ht3b)))))
  linarith

/-- Asymptotic of Sono's coprime minorant count at $q = 1$:
$\pi_{\beta,1}(N) / (N / \log N) \to \log((1 - \eta) / \eta)$ for $0 < \eta < 1/4$. -/
theorem tendsto_piBetaCoprime_one_div {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4) :
    Tendsto (fun N : ℕ ↦ piBetaCoprime N η 1 / ((N : ℝ) / Real.log (N : ℝ)))
      atTop (𝓝 (Real.log ((1 - η) / η))) := by
  have hint_val : (∫ ξ in η..(1 / 2 : ℝ), (1 / (1 - ξ)) / ξ) = Real.log ((1 - η) / η) := by
    have hderiv : ∀ ξ ∈ Set.uIcc η (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ Real.log t - Real.log (1 - t)) ((1 / (1 - ξ)) / ξ) ξ := by
      intro ξ hξ
      rw [Set.uIcc_of_le (by linarith)] at hξ
      have hξ0 : ξ ≠ 0 := by linarith [hξ.1]
      have h1ξ : 1 - ξ ≠ 0 := by linarith [hξ.2]
      have h1 : HasDerivAt Real.log ξ⁻¹ ξ := Real.hasDerivAt_log hξ0
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - ξ)⁻¹ * (-1)) ξ := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ξ := by
          have h := (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)
          rw [zero_sub] at h
          exact h
        exact (Real.hasDerivAt_log h1ξ).comp ξ hsub
      refine (h1.sub h2).congr_deriv ?_
      field_simp [hξ0, h1ξ]; ring
    have hcont : ContinuousOn (fun ξ : ℝ ↦ (1 / (1 - ξ)) / ξ) (Set.Icc η (1 / 2 : ℝ)) := by
      refine (ContinuousOn.div (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ by linarith [ht.2]) continuousOn_id fun t ht ↦ by change t ≠ 0; linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_sub, neg_sub,
      Real.log_div (by linarith) hη₀.ne']
  have hmain := tendsto_sum_prime_inv_mul_continuous hη₀ (by linarith : η < 1 / 2)
    (g := fun ξ ↦ 1 / (1 - ξ))
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ by linarith [ht.2])
  rw [hint_val] at hmain
  rw [Metric.tendsto_atTop] at hmain ⊢
  intro ε hε
  have hpi_t := Metric.tendsto_atTop.mp tendsto_piFlat_div
  have hlog_bound : 0 < Real.log ((1 / 2 : ℝ) / η) :=
    Real.log_pos ((one_lt_div hη₀).mpr (by linarith))
  have hε1 : 0 < ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) := by positivity
  obtain ⟨M₁, hM₁⟩ := hpi_t (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1))) hε1
  obtain ⟨N₁, hN₁⟩ := hmain (ε / 2) (by positivity)
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      N₁ ≤ N ∧
      2 ≤ (N : ℝ) ^ η ∧
      30 / (η * Real.log (N : ℝ)) ≤ 1 ∧
      max M₁ 4 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ ∧
      (4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) / (N : ℝ) < ε / 8 ∧
      (8 : ℝ) * (Real.log ((1 / 2 : ℝ) / η) + 1) / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) < ε / 8 ∧
      (8 : ℝ) * (Real.log ((1 / 2 : ℝ) / η) + 1) /
          (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) < ε / 8 := by
    have hrpow_η : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ η) atTop atTop :=
      (tendsto_rpow_atTop hη₀).comp tendsto_natCast_atTop_atTop
    have hrpow_h : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hfl_h : Tendsto (fun N : ℕ ↦ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro K
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp (hrpow_h.eventually (eventually_ge_atTop (K : ℝ)))
      exact ⟨N₀, fun N hN ↦ Nat.le_floor (hN₀ N hN)⟩
    have hlog_inv : Tendsto (fun N : ℕ ↦ 30 / (η * Real.log (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη₀)
    have hsqrt_log : Tendsto (fun N : ℕ ↦
        (4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 := (h.comp tendsto_natCast_atTop_atTop).const_mul 4
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      simp only [Function.comp_apply]
      have hN_pos : (0 : ℝ) < N := by positivity
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hne : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      calc 4 * (Real.log (N : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))
          = 4 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) /
              ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by field_simp [hne]
        _ = 4 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by rw [hsq]
    have hsub1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) - 1) atTop atTop :=
      hrpow_h.atTop_add tendsto_const_nhds
    have hinv_s1 : Tendsto (fun N : ℕ ↦
        (8 : ℝ) * (Real.log ((1 / 2 : ℝ) / η) + 1) / ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub1
    have hinv_s2 : Tendsto (fun N : ℕ ↦
        (8 : ℝ) * (Real.log ((1 / 2 : ℝ) / η) + 1) /
          (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀ hsub1)
    filter_upwards [eventually_ge_atTop N₁,
      hrpow_η.eventually (eventually_ge_atTop (2 : ℝ)),
      (tendsto_order.mp hlog_inv).2 1 zero_lt_one,
      hfl_h.eventually (eventually_ge_atTop (max M₁ 4)),
      (tendsto_order.mp hsqrt_log).2 (ε / 8) (by positivity),
      (tendsto_order.mp hinv_s1).2 (ε / 8) (by positivity),
      (tendsto_order.mp hinv_s2).2 (ε / 8) (by positivity)]
      with N h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3.le, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨N₀, hN₀⟩ := hN_ev
  refine ⟨max N₀ 16, fun N hN ↦ ?_⟩
  obtain ⟨hN1, hNa, h30, hfl_ge, herr_bdy, herr_fl1, herr_fl2⟩ :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set P₁ := (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  have hP1_sum_inv : ∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹ ≤ Real.log ((1 / 2 : ℝ) / η) + 1 := by
    have hmert := sum_prime_Ioc_inv_sub_log_div_le hη₀ (by linarith : η ≤ 1 / 2) hNa
    linarith [(abs_le.mp hmert).2, h30]
  have hP1_card : (P₁.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsub : P₁ ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_le,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
    have hc : P₁.card ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
  have hstep_diff :
      |piBetaCoprime N η 1 / ((N : ℝ) / Real.log (N : ℝ)) -
        ∑ p₁ ∈ P₁, (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)| < ε / 2 := by
    rw [piBetaCoprime_one_eq_sum_primes (by omega), Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hpt : ∀ p₁ ∈ P₁,
        |((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) -
          (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)| ≤
        3 * Real.log (N : ℝ) / (N : ℝ) +
          (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3 +
            3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) +
            6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) * (p₁ : ℝ)⁻¹ := by
      intro p₁ hp₁
      have hp1_pr := (Finset.mem_filter.mp hp₁).2
      have hp1_le : (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2).trans
          (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
      have hNp1_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (p₁ : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hp1_pr.pos)]
        calc (N : ℝ) ^ (1 / 2 : ℝ) * (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hp1_le (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      have hM_ge : max M₁ 4 ≤ N / p₁ := by
        rw [← natFloor_div N p₁]; exact hfl_ge.trans (Nat.floor_mono hNp1_ge)
      have hpi_err := hM₁ (N / p₁) (le_trans (le_max_left _ _) hM_ge)
      rw [Real.dist_eq] at hpi_err
      exact piBetaCoprime_term_bound hN16 hε1 hp1_pr.pos hp1_le (le_trans (le_max_right _ _) hM_ge)
        hpi_err
    have hsqrt_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) - 1 := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN16) (by norm_num)
      linarith
    calc ∑ p₁ ∈ P₁,
          |((((Finset.Ioc (N / p₁) (2 * N / p₁)).filter Nat.Prime).card : ℕ) : ℝ) /
              ((N : ℝ) / Real.log (N : ℝ)) -
            (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)|
        ≤ ∑ p₁ ∈ P₁, (3 * Real.log (N : ℝ) / (N : ℝ) +
            (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3 +
              3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) +
              6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) * (p₁ : ℝ)⁻¹) :=
          Finset.sum_le_sum hpt
      _ = (P₁.card : ℝ) * (3 * Real.log (N : ℝ) / (N : ℝ)) +
            (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3 +
              3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) +
              6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) *
              ∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.log (N : ℝ) / (N : ℝ)) +
            (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3 +
              3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) +
              6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) *
              (Real.log ((1 / 2 : ℝ) / η) + 1) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hP1_card (by positivity))
            (mul_le_mul_of_nonneg_left hP1_sum_inv (by positivity))
      _ < ε / 2 := by
          have hb1 : (N : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.log (N : ℝ) / (N : ℝ)) < ε / 8 := by
            have hle : (N : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.log (N : ℝ) / (N : ℝ)) ≤
                (4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
              rw [show (N : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.log (N : ℝ) / (N : ℝ)) =
                3 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) / (N : ℝ) by ring]
              gcongr; norm_num
            exact hle.trans_lt herr_bdy
          have hb2 : (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3) *
              (Real.log ((1 / 2 : ℝ) / η) + 1) = 3 * ε / 16 := by
            set L : ℝ := Real.log ((1 / 2 : ℝ) / η) + 1
            have hne : L ≠ 0 := by dsimp [L]; linarith
            field_simp [hne]
          have hb3 : (3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) * (Real.log ((1 / 2 : ℝ) / η) + 1) <
              ε / 16 := by
            have : (3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) * (Real.log ((1 / 2 : ℝ) / η) + 1) =
                (3 / 8 : ℝ) * ((8 : ℝ) * (Real.log ((1 / 2 : ℝ) / η) + 1) /
                  ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) := by ring
            rw [this]; linarith
          have hb4 : (6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) *
              (Real.log ((1 / 2 : ℝ) / η) + 1) < 3 * ε / 32 := by
            have : (6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) *
                (Real.log ((1 / 2 : ℝ) / η) + 1) =
                (3 / 4 : ℝ) * ((8 : ℝ) * (Real.log ((1 / 2 : ℝ) / η) + 1) /
                  (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) := by ring
            rw [this]; linarith
          have hexp :
              (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3 +
                3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1) +
                6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) *
                (Real.log ((1 / 2 : ℝ) / η) + 1) =
              (ε / (16 * (Real.log ((1 / 2 : ℝ) / η) + 1)) * 3) *
                  (Real.log ((1 / 2 : ℝ) / η) + 1) +
                (3 / ((N : ℝ) ^ (1 / 2 : ℝ) - 1)) * (Real.log ((1 / 2 : ℝ) / η) + 1) +
                (6 / (Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) - 1))) *
                  (Real.log ((1 / 2 : ℝ) / η) + 1) := by ring
          linarith
  have hmain_N := hN₁ N hN1
  rw [Real.dist_eq] at hmain_N ⊢
  calc |piBetaCoprime N η 1 / ((N : ℝ) / Real.log (N : ℝ)) - Real.log ((1 - η) / η)|
      ≤ |piBetaCoprime N η 1 / ((N : ℝ) / Real.log (N : ℝ)) -
          ∑ p₁ ∈ P₁, (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)| +
        |(∑ p₁ ∈ P₁, (1 / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (p₁ : ℝ)) -
          Real.log ((1 - η) / η)| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hstep_diff hmain_N
    _ = ε := by ring

end PaperLib.SemiprimeSieve
