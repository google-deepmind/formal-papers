/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.Transcendental.SixExponentials
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card

/-!
# Tied-Prime Multiplicity, Wu's CA1 Descent, and the Sharp 5040 Bridge

Standard Lean axioms completing the Alaoglu–Erdős tied-prime multiplicity theory, Wu's backwards
descent out of $\mathrm{CA1}$, and the sharp $n > 5040$ colossally abundant bridge for Robin's
criterion:
* irrationality of every critical transition parameter `Nat.caCriticalParam p a` ($p$ prime,
  $a \ge 1$), combined with Lang's six exponentials (`Real.exists_transcendental_prime_rpow`)
  to establish the Alaoglu–Erdős / Siegel bound `(caTiedPrimes ε).ncard ≤ 2` and the exact
  maximizer-multiplicity classification `{n | IsColossallyAbundantAt ε n}.ncard ∈ {1, 2, 4}`;
* single-prime colossally abundant predecessor `Nat.exists_prime_div_isColossallyAbundantAt`
  and Wu's backwards descent `Nat.exists_isCA2_or_isCA3_lt_and_robinQuotient_lt_of_isCA1` from any
  $N \in \mathrm{CA1}$ above a non-$\mathrm{CA1}$ anchor $B \ge 3$ to a strictly dominating
  $K \in \mathrm{CA2} \cup \mathrm{CA3}$;
* concrete threshold certificates at $720720$ (`Nat.isColossallyAbundantAt_720720`,
  `Nat.isColossallyAbundant_720720`, `Nat.isCA2_720720`, `Nat.eq_720720_of_isColossallyAbundantAt`)
  and $55440$ (`Nat.robinQuotient_55440_lt_exp_gamma`), the consecutive colossally abundant gap
  `Nat.le_55440_or_720720_le_of_isColossallyAbundant`, the intermediate-window Robin inequality
  `Nat.robinQuotient_lt_exp_gamma_of_Ioo_5040_55440` on $(5040, 55440]$, and the sharp reduction
  `Nat.forall_gt_5040_robinQuotient_lt_exp_gamma_iff_ca`.

## Main declarations

- Irrationality & Alaoglu–Erdős / Siegel tied-primes bound:
  `Nat.irrational_caCriticalParam`, `Nat.not_exists_three_primes_mem_caTiedPrimes`,
  `Nat.ncard_caTiedPrimes_le_two`, `Nat.ncard_isColossallyAbundantAt_le_four`,
  `Nat.ncard_isColossallyAbundantAt_mem`.
- Single-prime CA predecessor & Wu's $\mathrm{CA1}$ backwards descent:
  `Nat.exists_prime_div_isColossallyAbundantAt`,
  `Nat.exists_isCA2_or_isCA3_lt_and_robinQuotient_lt_of_isCA1`.
- Small-threshold certificates & sharp $5040$ CA reduction:
  `Nat.isColossallyAbundantAt_720720`, `Nat.isColossallyAbundant_720720`, `Nat.isCA2_720720`,
  `Nat.eq_720720_of_isColossallyAbundantAt`, `Nat.robinQuotient_55440_lt_exp_gamma`,
  `Nat.le_55440_or_720720_le_of_isColossallyAbundant`,
  `Nat.robinQuotient_lt_exp_gamma_of_Ioo_5040_55440`,
  `Nat.forall_gt_5040_robinQuotient_lt_exp_gamma_iff_ca`.

## References

* Dmitry R. Leshchiner, Oleg R. Musin, James Thompson, *CA2 numbers and the Riemann hypothesis:
  a numerical investigation of Ramanujan's inequalities*, arXiv:2610.39120 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset Filter Set
open scoped Topology

/-! ### 1. Irrationality and the Alaoglu–Erdős / Siegel Tied-Primes Bound -/

section TiedPrimesBound

/-- For every prime $p$ and exponent $a \ge 1$, the critical transition parameter
$\varepsilon(p, a) = \log((p^{a+1} - 1) / (p^{a+1} - p)) / \log p$ is irrational. -/
theorem irrational_caCriticalParam {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Irrational (caCriticalParam p a) := by
  intro ⟨q, hq⟩
  have hpos : 0 < caCriticalParam p a := caCriticalParam_pos hp ha
  have hq_pos : 0 < q := by exact_mod_cast hpos.trans_eq hq.symm
  set r : ℕ := q.num.toNat
  set s : ℕ := q.den
  have hr_pos : 1 ≤ r := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    omega
  have hs_pos : 0 < s := q.den_pos
  have hqr : (q : ℝ) = (r : ℝ) / (s : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have hnum_nonneg : 0 ≤ q.num := (Rat.num_pos.mpr hq_pos).le
    exact_mod_cast (Int.toNat_of_nonneg hnum_nonneg).symm
  have heq_rs : caCriticalParam p a = (r : ℝ) / (s : ℝ) := hq.symm.trans hqr
  have hle1 : p ^ r * (p ^ (a + 1) - p) ^ s ≤ (p ^ (a + 1) - 1) ^ s :=
    (rat_div_le_caCriticalParam_iff hp ha hs_pos).mp heq_rs.symm.le
  have hle2 : (p ^ (a + 1) - 1) ^ s ≤ p ^ r * (p ^ (a + 1) - p) ^ s :=
    (caCriticalParam_le_rat_div_iff hp ha hs_pos).mp heq_rs.le
  have hpow_eq : (p ^ (a + 1) - 1) ^ s = p ^ r * (p ^ (a + 1) - p) ^ s := le_antisymm hle2 hle1
  have hp_dvd_r : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hp_dvd_pow : p ∣ (p ^ (a + 1) - 1) ^ s := by
    rw [hpow_eq]
    exact dvd_mul_of_dvd_left hp_dvd_r _
  have hp_dvd_sub : p ∣ p ^ (a + 1) - 1 := hp.dvd_of_dvd_pow hp_dvd_pow
  have hp_dvd_pa1 : p ∣ p ^ (a + 1) := dvd_pow_self p (by omega)
  have h1le : 1 ≤ p ^ (a + 1) := one_le_pow₀ hp.one_le
  have hp_dvd_one : p ∣ 1 := by
    have hsub := Nat.dvd_sub hp_dvd_pa1 hp_dvd_sub
    rwa [Nat.sub_sub_self h1le] at hsub
  exact hp.not_dvd_one hp_dvd_one

private lemma isAlgebraic_rat_prime_rpow_of_mem_caTiedPrimes {ε : ℝ} {p : ℕ}
    (h : p ∈ caTiedPrimes ε) : IsAlgebraic ℚ ((p : ℝ) ^ ε) := by
  rw [caTiedPrimes_def] at h
  obtain ⟨hp, a, ha, heq⟩ := h
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow_lt : (p : ℝ) < (p : ℝ) ^ (a + 1) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ < (p : ℝ) ^ (a + 1) := pow_lt_pow_right₀ hp1 (by omega)
  have hden_pos : 0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := sub_pos.mpr hpow_lt
  have hnum_pos : 0 < (p : ℝ) ^ (a + 1) - 1 := by linarith
  have hrpow : (p : ℝ) ^ ε = ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) := by
    rw [← heq, caCriticalParam_def, Real.rpow_def_of_pos hp_pos, mul_div_cancel₀ _ hlogp,
      Real.exp_log (_root_.div_pos hnum_pos hden_pos)]
  rw [hrpow]
  set q : ℚ := ((p : ℚ) ^ (a + 1) - 1) / ((p : ℚ) ^ (a + 1) - (p : ℚ))
  have hq : ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) = (q : ℝ) := by
    simp [q]
  rw [hq]
  exact isAlgebraic_algebraMap q

/-- **Alaoglu–Erdős / Siegel three-tied-primes impossibility**: for every real parameter
$\varepsilon \in \mathbb{R}$, no three strictly increasing primes $p_1 < p_2 < p_3$ can
simultaneously belong to `caTiedPrimes ε`. -/
theorem not_exists_three_primes_mem_caTiedPrimes (ε : ℝ) :
    ¬ ∃ p₁ p₂ p₃ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧
      p₁ ∈ caTiedPrimes ε ∧ p₂ ∈ caTiedPrimes ε ∧ p₃ ∈ caTiedPrimes ε := by
  rintro ⟨p₁, p₂, p₃, h12, h23, hm₁, hm₂, hm₃⟩
  have hε_irr : Irrational ε := by
    rw [caTiedPrimes_def] at hm₁
    obtain ⟨hp₁, a₁, ha₁, rfl⟩ := hm₁
    exact irrational_caCriticalParam hp₁ ha₁
  let p : Fin 3 → ℕ := ![p₁, p₂, p₃]
  have hp_mem : ∀ k : Fin 3, p k ∈ caTiedPrimes ε := by
    intro k; fin_cases k <;> assumption
  have hp_pr : ∀ k : Fin 3, (p k).Prime := fun k ↦ by
    have hm := hp_mem k; rw [caTiedPrimes_def] at hm; exact hm.1
  have hp_inj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd ( hij : p₁ = p₂) h12.ne
    · exact absurd ( hij : p₁ = p₃) (h12.trans h23).ne
    · exact absurd ( hij : p₂ = p₁) h12.ne'
    · rfl
    · exact absurd ( hij : p₂ = p₃) h23.ne
    · exact absurd ( hij : p₃ = p₁) (h12.trans h23).ne'
    · exact absurd ( hij : p₃ = p₂) h23.ne'
    · rfl
  obtain ⟨k, htr⟩ := Real.exists_transcendental_prime_rpow hp_pr hp_inj hε_irr
  exact htr (isAlgebraic_rat_prime_rpow_of_mem_caTiedPrimes (hp_mem k))

private lemma exists_strict_triple_of_distinct {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧
      x ∈ ({a, b, c} : Set ℕ) ∧ y ∈ ({a, b, c} : Set ℕ) ∧ z ∈ ({a, b, c} : Set ℕ) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, by simp, by simp, by simp⟩
  · exact ⟨a, c, b, h2, h3, by simp, by simp, by simp⟩
  · omega
  · exact ⟨c, a, b, h2, h1, by simp, by simp, by simp⟩
  · exact ⟨b, a, c, h1, h2, by simp, by simp, by simp⟩
  · omega
  · exact ⟨b, c, a, h3, h2, by simp, by simp, by simp⟩
  · exact ⟨c, b, a, h3, h1, by simp, by simp, by simp⟩

/-- **Alaoglu–Erdős / Siegel two-tied-primes bound**: for every $\varepsilon \in \mathbb{R}$, at
most two primes have a critical parameter equal to $\varepsilon$. -/
theorem ncard_caTiedPrimes_le_two (ε : ℝ) : (caTiedPrimes ε).ncard ≤ 2 := by
  by_cases hε : 0 < ε
  · by_contra! hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard (caTiedPrimes_finite hε)).mp hgt
    obtain ⟨p₁, p₂, p₃, h12, h23, hm₁, hm₂, hm₃⟩ := exists_strict_triple_of_distinct hab hac hbc
    have hsub : ({a, b, c} : Set ℕ) ⊆ caTiedPrimes ε := by
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact not_exists_three_primes_mem_caTiedPrimes ε
      ⟨p₁, p₂, p₃, h12, h23, hsub hm₁, hsub hm₂, hsub hm₃⟩
  · have hemp : caTiedPrimes ε = ∅ := by
      ext p
      simp only [caTiedPrimes_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hp, a, ha, rfl⟩
      exact hε (caCriticalParam_pos hp ha)
    simp [hemp]

private lemma factorization_prod_primes_finset {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (p : ℕ) :
    (∏ q ∈ T, q).factorization p = if p ∈ T then 1 else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hq_pr : q.Prime := hT q (Finset.mem_insert_self q s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    have hs_ne : (∏ r ∈ s, r) ≠ 0 := (Finset.prod_pos fun r hr ↦ (hs_pr r hr).pos).ne'
    rw [Finset.prod_insert hqs, Nat.factorization_mul hq_pr.ne_zero hs_ne, add_apply,
      ih hs_pr]
    by_cases hpq : p = q
    · subst hpq; simp [hq_pr.factorization_self, hqs]
    · by_cases hp_pr : p.Prime
      · have hnd : ¬ p ∣ q := fun hdvd ↦ hpq ((prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdvd)
        simp [factorization_eq_zero_of_not_dvd hnd, hpq]
      · simp [factorization_eq_zero_of_not_prime _ hp_pr, hpq]

/-- **Exact maximizer-multiplicity formula**: for every $\varepsilon > 0$, the number of
colossally abundant maximizers at $\varepsilon$ equals $2^{|\mathrm{caTiedPrimes}(\varepsilon)|}$,
and hence lies in $\{1, 2, 4\}$. -/
theorem ncard_isColossallyAbundantAt_mem {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | IsColossallyAbundantAt ε n}.ncard ∈ ({1, 2, 4} : Set ℕ) := by
  classical
  obtain ⟨N₀, hN₀, hset⟩ := isColossallyAbundantAt_eq_image_powerset hε
  have hfin := caTiedPrimes_finite hε
  set S := hfin.toFinset
  have hsub_eq : {T : Finset ℕ | (T : Set ℕ) ⊆ caTiedPrimes ε} = (S.powerset : Set (Finset ℕ)) := by
    ext T
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_powerset]
    refine ⟨fun h p hp ↦ hfin.mem_toFinset.mpr (h hp), fun h p hp ↦ hfin.mem_toFinset.mp (h hp)⟩
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ N₀ * ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hT₁_pr : ∀ p ∈ T₁, p.Prime := fun p hp ↦ by
      have hm := hfin.mem_toFinset.mp ((Finset.mem_powerset.mp hT₁) hp)
      rw [caTiedPrimes_def] at hm; exact hm.1
    have hT₂_pr : ∀ p ∈ T₂, p.Prime := fun p hp ↦ by
      have hm := hfin.mem_toFinset.mp ((Finset.mem_powerset.mp hT₂) hp)
      rw [caTiedPrimes_def] at hm; exact hm.1
    have hprod_eq : (∏ p ∈ T₁, p) = ∏ p ∈ T₂, p := Nat.eq_of_mul_eq_mul_left hN₀.pos heq
    ext p
    have hfac := congrArg (fun m : ℕ ↦ m.factorization p) hprod_eq
    rw [factorization_prod_primes_finset hT₁_pr p,
      factorization_prod_primes_finset hT₂_pr p] at hfac
    by_cases hp₁ : p ∈ T₁ <;> by_cases hp₂ : p ∈ T₂ <;> simp_all
  have hncard_eq : {n : ℕ | IsColossallyAbundantAt ε n}.ncard = 2 ^ (caTiedPrimes ε).ncard := by
    rw [hset, hsub_eq, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powerset,
      ← Set.ncard_eq_toFinset_card _ hfin]
  rw [hncard_eq]
  have hle2 := ncard_caTiedPrimes_le_two ε
  set k := (caTiedPrimes ε).ncard
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with hk0 | hk1 | hk2
  · simp [hk0]
  · simp [hk1]
  · simp [hk2]

/-- **Alaoglu–Erdős four-maximizers bound**: for every $\varepsilon > 0$, at most four positive
integers maximize `caScore ε`. -/
theorem ncard_isColossallyAbundantAt_le_four {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | IsColossallyAbundantAt ε n}.ncard ≤ 4 := by
  have hmem := ncard_isColossallyAbundantAt_mem hε
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> omega

end TiedPrimesBound

/-! ### 2. Single-Prime CA Predecessor and Wu's CA1 Backwards Descent -/

section WuCA1Descent

/-- **Single-prime CA predecessor existence**: for every colossally abundant number $K \ge 2$,
there exist $\varepsilon > 0$ and a prime factor $r \mid K$ such that both $K / r$ and $K$ are
colossally abundant at parameter $\varepsilon$. -/
theorem exists_prime_div_isColossallyAbundantAt {K : ℕ} (hca : K.IsColossallyAbundant)
    (hK2 : 2 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, r.Prime ∧ r ∣ K ∧
      IsColossallyAbundantAt ε (K / r) ∧ IsColossallyAbundantAt ε K := by
  rw [isColossallyAbundant_def] at hca
  obtain ⟨ε₀, hε₀, hK_ε₀⟩ := hca
  have hpf_ne : K.primeFactors.Nonempty := nonempty_primeFactors.mpr (by omega)
  obtain ⟨r, hr_mem, hr_min⟩ :=
    Finset.exists_min_image K.primeFactors (fun p ↦ caCriticalParam p (K.factorization p)) hpf_ne
  have hr_pr : r.Prime := prime_of_mem_primeFactors hr_mem
  have hr_dvd : r ∣ K := dvd_of_mem_primeFactors hr_mem
  have hr_fac_pos : 1 ≤ K.factorization r :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization K ▸ hr_mem))
  set ε := caCriticalParam r (K.factorization r)
  have hε_pos : 0 < ε := caCriticalParam_pos hr_pr hr_fac_pos
  have hloc₀ := (isColossallyAbundantAt_iff_factorization (by omega : 0 < K)).mp hK_ε₀
  have hε₀_le : ε₀ ≤ ε := (hloc₀ r hr_pr).1 hr_fac_pos
  have hK_ca : IsColossallyAbundantAt ε K := by
    rw [isColossallyAbundantAt_iff_factorization (by omega)]
    intro p hp
    refine ⟨fun ha1 ↦ ?_, ?_⟩
    · have hp_mem : p ∈ K.primeFactors :=
        support_factorization K ▸ Finsupp.mem_support_iff.mpr (by omega)
      exact hr_min p hp_mem
    · exact (hloc₀ p hp).2.trans hε₀_le
  have hKr_pos : 0 < K / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_pr.pos
  have hK_eq : K = r * (K / r) := (Nat.mul_div_cancel' hr_dvd).symm
  have hKr_ca : IsColossallyAbundantAt ε (K / r) := by
    rw [isColossallyAbundantAt_iff_factorization hKr_pos]
    intro p hp
    have hfac_rel : K.factorization p = (if p = r then 1 else 0) + (K / r).factorization p := by
      conv_lhs => rw [hK_eq]
      rw [Nat.factorization_mul hr_pr.ne_zero hKr_pos.ne', add_apply]
      by_cases hpr : p = r
      · subst hpr; simp [hr_pr.factorization_self]
      · have hnd : ¬ p ∣ r := fun hdvd ↦ hpr ((prime_dvd_prime_iff_eq hp hr_pr).mp hdvd)
        simp [factorization_eq_zero_of_not_dvd hnd, hpr]
    by_cases hpr : p = r
    · subst hpr
      have hfac_sub : (K / p).factorization p + 1 = K.factorization p := by
        simp only [↓reduceIte] at hfac_rel; omega
      refine ⟨fun ha1 ↦ ?_, ?_⟩
      · have hlt : (K / p).factorization p < K.factorization p := by omega
        exact (caCriticalParam_strictAnti_right hp ha1 hlt).le
      · rw [hfac_sub]
    · have hfac_eq : (K / r).factorization p = K.factorization p := by
        simp only [hpr, ↓reduceIte, zero_add] at hfac_rel; exact hfac_rel.symm
      rw [hfac_eq]
      exact (isColossallyAbundantAt_iff_factorization (by omega)).mp hK_ca p hp
  exact ⟨ε, hε_pos, r, hr_pr, hr_dvd, hKr_ca, hK_ca⟩

private lemma anchor_le_pred_of_isColossallyAbundantAt {ε₀ ε : ℝ} {B K K' : ℕ}
    (hB_ca : IsColossallyAbundantAt ε₀ B)
    (hB_min : ∀ m : ℕ, IsColossallyAbundantAt ε₀ m → B ≤ m)
    (hK_ca : IsColossallyAbundantAt ε K) (hK'_ca : IsColossallyAbundantAt ε K')
    (hBK : B < K) : B ≤ K' := by
  rcases lt_trichotomy ε ε₀ with hlt | rfl | hgt
  · exact le_of_isColossallyAbundantAt_lt hlt hK'_ca hB_ca
  · exact hB_min K' hK'_ca
  · exfalso
    exact (le_of_isColossallyAbundantAt_lt hgt hB_ca hK_ca).not_gt hBK

/-- **Wu's $\mathrm{CA1}$ backwards descent**: let $B \ge 3$ be the least colossally abundant
maximizer at some parameter $\varepsilon_0 \in \mathbb{R}$, with $B \notin \mathrm{CA1}$. Then for
every $N \in \mathrm{CA1}$ with $B < N$, there exists a colossally abundant number $K$ with
$B \le K < N$, $K \in \mathrm{CA2} \cup \mathrm{CA3}$, and $G(N) < G(K)$. -/
theorem exists_isCA2_or_isCA3_lt_and_robinQuotient_lt_of_isCA1 {ε₀ : ℝ} {B N : ℕ}
    (hB3 : 3 ≤ B) (hB_ca : IsColossallyAbundantAt ε₀ B)
    (hB_min : ∀ m : ℕ, IsColossallyAbundantAt ε₀ m → B ≤ m) (hB_not_ca1 : ¬ B.IsCA1)
    (hN_ca1 : N.IsCA1) (hBN : B < N) :
    ∃ K : ℕ, B ≤ K ∧ K < N ∧ (K.IsCA2 ∨ K.IsCA3) ∧ N.robinQuotient < K.robinQuotient := by
  classical
  rw [isCA1_def] at hN_ca1
  obtain ⟨hN_ca, hN2, hN_log⟩ := hN_ca1
  obtain ⟨ε₁, hε₁_pos, r₁, hr₁_pr, hr₁_dvd, hN₁_ca, hN_ε₁⟩ :=
    exists_prime_div_isColossallyAbundantAt hN_ca hN2
  set N₁ := N / r₁
  have hN_eq : r₁ * N₁ = N := Nat.mul_div_cancel' hr₁_dvd
  have hB_le_N₁ : B ≤ N₁ :=
    anchor_le_pred_of_isColossallyAbundantAt hB_ca hB_min hN_ε₁ hN₁_ca hBN
  have hN₁_lt_N : N₁ < N := Nat.div_lt_self (by omega) hr₁_pr.one_lt
  have hN_lt_N₁ : N.robinQuotient < N₁.robinQuotient := by
    have hstep := robinQuotient_mul_prime_lt_of_isCA1 (hB3.trans hB_le_N₁) hr₁_pr hN₁_ca
      (hN_eq.symm ▸ hN_ε₁) (hN_eq.symm ▸ (isCA1_def.mpr ⟨hN_ca, hN2, hN_log⟩))
    rwa [hN_eq] at hstep
  set F : Finset ℕ :=
    (Finset.Icc B N₁).filter (fun m ↦ m.IsColossallyAbundant ∧ N₁.robinQuotient ≤ m.robinQuotient)
  have hN₁_mem : N₁ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hB_le_N₁, le_rfl⟩, isColossallyAbundant_def.mpr ⟨ε₁, hε₁_pos, hN₁_ca⟩,
      le_rfl⟩
  set K := F.min' ⟨N₁, hN₁_mem⟩
  have hK_mem : K ∈ F := Finset.min'_mem F ⟨N₁, hN₁_mem⟩
  obtain ⟨hK_Icc, hK_ca, hN₁_le_K⟩ := Finset.mem_filter.mp hK_mem
  obtain ⟨hBK, hKN₁⟩ := Finset.mem_Icc.mp hK_Icc
  have hK_not_ca1 : ¬ K.IsCA1 := by
    intro hK_ca1
    have hB_lt_K : B < K := lt_of_le_of_ne hBK fun heq ↦ hB_not_ca1 (heq ▸ hK_ca1)
    obtain ⟨ε₂, hε₂_pos, r₂, hr₂_pr, hr₂_dvd, hK'_ca, hK_ε₂⟩ :=
      exists_prime_div_isColossallyAbundantAt hK_ca (by omega)
    set K' := K / r₂
    have hK_eq : r₂ * K' = K := Nat.mul_div_cancel' hr₂_dvd
    have hB_le_K' : B ≤ K' :=
      anchor_le_pred_of_isColossallyAbundantAt hB_ca hB_min hK_ε₂ hK'_ca hB_lt_K
    have hK'_lt_K : K' < K := Nat.div_lt_self (by omega) hr₂_pr.one_lt
    have hK_lt_K' : K.robinQuotient < K'.robinQuotient := by
      have hstep := robinQuotient_mul_prime_lt_of_isCA1 (hB3.trans hB_le_K') hr₂_pr hK'_ca
        (hK_eq.symm ▸ hK_ε₂) (hK_eq.symm ▸ hK_ca1)
      rwa [hK_eq] at hstep
    have hK'_mem : K' ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hB_le_K', hK'_lt_K.le.trans hKN₁⟩,
        isColossallyAbundant_def.mpr ⟨ε₂, hε₂_pos, hK'_ca⟩, hN₁_le_K.trans hK_lt_K'.le⟩
    exact (Finset.min'_le F K' hK'_mem).not_gt hK'_lt_K
  have hK_23 : K.IsCA2 ∨ K.IsCA3 := by
    rcases isCA1_or_isCA2_or_isCA3 hK_ca (by omega) with h1 | h23
    · exact absurd h1 hK_not_ca1
    · exact h23
  exact ⟨K, hBK, hKN₁.trans_lt hN₁_lt_N, hK_23, hN_lt_N₁.trans_le hN₁_le_K⟩

end WuCA1Descent

/-! ### 3. Small-Threshold Certificates and the Sharp 5040 Bridge -/

section SmallBridge

private lemma factorization_eq_of_pow_dvd {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have hge : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
  have hlt : n.factorization p < k + 1 := by
    by_contra h; exact h2 ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  omega

private lemma ca_prime_check_at_inv {n s p k : ℕ} (hn : n ≠ 0) (hs : 0 < s) (hp : p.Prime)
    (hk : 1 ≤ k) (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n)
    (hlo : p ^ 1 * (p ^ (k + 1) - p) ^ s ≤ (p ^ (k + 1) - 1) ^ s)
    (hhi : (p ^ (k + 2) - 1) ^ s ≤ p ^ 1 * (p ^ (k + 2) - p) ^ s) :
    (1 ≤ n.factorization p → (1 : ℝ) / (s : ℝ) ≤ caCriticalParam p (n.factorization p)) ∧
      caCriticalParam p (n.factorization p + 1) ≤ (1 : ℝ) / (s : ℝ) := by
  rw [factorization_eq_of_pow_dvd hn hp h1 h2]
  have hcast : ((1 : ℕ) : ℝ) / (s : ℝ) = (1 : ℝ) / (s : ℝ) := by norm_num
  rw [← hcast]
  exact ⟨fun _ ↦ (rat_div_le_caCriticalParam_iff hp hk hs).mpr hlo,
    (caCriticalParam_le_rat_div_iff hp (by omega) hs).mpr hhi⟩

private lemma prime_dvd_720720_le_13 {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 720720) : p ≤ 13 := by
  rw [show (720720 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 * (7 * (11 * 13)))) by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h
  · have := (prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h2); omega
  rcases hp.dvd_mul.mp h with h3 | h
  · have := (prime_dvd_prime_iff_eq hp prime_three).mp (hp.dvd_of_dvd_pow h3); omega
  rcases hp.dvd_mul.mp h with h5 | h
  · have := (prime_dvd_prime_iff_eq hp prime_five).mp h5; omega
  rcases hp.dvd_mul.mp h with h7 | h
  · have := (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7; omega
  rcases hp.dvd_mul.mp h with h11 | h13
  · have := (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11; omega
  · have := (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13; omega

/-- $720720 = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ is colossally abundant at parameter
$\varepsilon = 1 / 40$. -/
theorem isColossallyAbundantAt_720720 : IsColossallyAbundantAt (1 / 40 : ℝ) 720720 := by
  rw [show (1 / 40 : ℝ) = (1 : ℝ) / ((40 : ℕ) : ℝ) by norm_num,
    isColossallyAbundantAt_iff_factorization (by decide)]
  intro p hp
  by_cases h17 : p < 17
  · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      have hp2 := hp.two_le
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ca_prime_check_at_inv (k := 4) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 2) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 1) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 1) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 1) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 1) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
  · have hndvd : ¬ p ∣ 720720 := fun hdvd ↦ by have := prime_dvd_720720_le_13 hp hdvd; omega
    rw [factorization_eq_zero_of_not_dvd hndvd, zero_add]
    refine ⟨fun ha ↦ by omega, ?_⟩
    have hq : Nat.Prime 17 := by decide
    have hq_le : caCriticalParam 17 1 ≤ ((1 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) :=
      (caCriticalParam_le_rat_div_iff hq le_rfl (by decide)).mpr (by norm_num)
    have h1 : (1 : ℝ) / ((40 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) := by norm_num
    rw [h1]
    rcases eq_or_lt_of_le (le_of_not_gt h17) with rfl | hgt
    · exact hq_le
    · exact (caCriticalParam_strictAnti_left hq hp hgt le_rfl).le.trans hq_le

/-- $720720$ is colossally abundant. -/
theorem isColossallyAbundant_720720 : (720720 : ℕ).IsColossallyAbundant :=
  isColossallyAbundant_def.mpr ⟨1 / 40, by norm_num, isColossallyAbundantAt_720720⟩

/-- $720720 \in \mathrm{CA2}$ ($P^+(720720) = 13$, $\mathrm{nextPrime}(13) = 17$, and
$13 < \log 720720 < 17$). -/
theorem isCA2_720720 : (720720 : ℕ).IsCA2 := by
  have hg : (720720 : ℕ).greatestPrimeFactor = 13 := by
    rw [greatestPrimeFactor_eq_iff (by decide)]
    exact ⟨mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩, fun q hq ↦
      prime_dvd_720720_le_13 (prime_of_mem_primeFactors hq) (dvd_of_mem_primeFactors hq)⟩
  rw [isCA2_def]
  refine ⟨isColossallyAbundant_720720, by decide, ?_, ?_⟩
  · rw [hg, Real.lt_log_iff_exp_lt (by norm_num), ← Real.exp_one_rpow, Real.rpow_natCast]
    have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he.le 13).trans_lt (by norm_num)
  · rw [hg, nextPrime_13, Real.log_lt_iff_lt_exp (by norm_num), ← Real.exp_one_rpow,
      Real.rpow_natCast]
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (by norm_num : (720720 : ℝ) < (2718 / 1000 : ℝ) ^ 17).trans_le
      (pow_le_pow_left₀ (by norm_num) he.le 17)

/-- $720720$ is the unique colossally abundant maximizer at parameter $\varepsilon = 1 / 40$. -/
theorem eq_720720_of_isColossallyAbundantAt {m : ℕ} (hm : IsColossallyAbundantAt (1 / 40 : ℝ) m) :
    m = 720720 := by
  have hemp : caTiedPrimes (1 / 40 : ℝ) = ∅ := by
    ext p
    simp only [caTiedPrimes_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hp, a, ha, heq⟩
    refine irrational_caCriticalParam hp ha ⟨1 / 40, ?_⟩
    rw [heq]; norm_num
  obtain ⟨_, _, huniq⟩ := existsUnique_isColossallyAbundantAt (by norm_num : (0 : ℝ) < 1 / 40) hemp
  exact (huniq m hm).trans (huniq 720720 isColossallyAbundantAt_720720).symm

private lemma exp_eulerMascheroniConstant_gt_178_div_100 :
    (178 / 100 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have hγ : (577 / 1000 : ℝ) < Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_gt_d6]
  have h1 := Real.exp_lt_exp.mpr hγ
  have h2 := Real.sum_le_exp_of_nonneg (x := (577 / 1000 : ℝ)) (by norm_num) 6
  have h3 : (178 / 100 : ℝ) <
      ∑ k ∈ Finset.range 6, (577 / 1000 : ℝ) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma rat_lt_log_of_pow_lt {a b : ℕ} {x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : (27183 / 10000 : ℝ) ^ a < x ^ b) : (a : ℝ) / (b : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have he_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp ((a : ℝ) / (b : ℝ))) ^ b < x ^ b := by
    rw [← Real.exp_natCast_mul]
    have hmul : (b : ℕ) * ((a : ℝ) / (b : ℝ)) = (a : ℕ) := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      field_simp [hb0]
    rw [hmul, ← Real.exp_one_rpow, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le a).trans_lt h
  exact lt_of_pow_lt_pow_left₀ b hx.le hpow

private lemma log_log_55440_gt : (19 / 8 : ℝ) < Real.log (Real.log (55440 : ℝ)) := by
  have hlog55440 : (54 / 5 : ℝ) < Real.log (55440 : ℝ) := by
    simpa using rat_lt_log_of_pow_lt (a := 54) (b := 5) (x := (55440 : ℝ))
      (by decide) (by norm_num) (by norm_num)
  have hlog_mid : (19 / 8 : ℝ) < Real.log (54 / 5 : ℝ) := by
    simpa using rat_lt_log_of_pow_lt (a := 19) (b := 8) (x := (54 / 5 : ℝ))
      (by decide) (by norm_num) (by norm_num)
  exact hlog_mid.trans (Real.log_lt_log (by norm_num) hlog55440)

/-- Robin's inequality holds at the colossally abundant number $55440$:
$G(55440) < e^{\gamma}$. -/
theorem robinQuotient_55440_lt_exp_gamma :
    (55440 : ℕ).robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hI : ((55440 : ℕ).abundancyIndex : ℝ) = 1612 / 385 := by
    have hq : (55440 : ℕ).abundancyIndex = 1612 / 385 := by
      rw [show (55440 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * 11 ^ 1))) by norm_num,
        (by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * 11 ^ 1)))).abundancyIndex_mul,
        (by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * 11 ^ 1))).abundancyIndex_mul,
        (by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * 11 ^ 1)).abundancyIndex_mul,
        (by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).abundancyIndex_mul,
        prime_two.abundancyIndex_pow_eq_sub_div 4,
        prime_three.abundancyIndex_pow_eq_sub_div 2,
        prime_five.abundancyIndex_pow_eq_sub_div 1,
        (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1,
        (by decide : Nat.Prime 11).abundancyIndex_pow_eq_sub_div 1]
      norm_num
    rw [hq]; norm_num
  have hll := log_log_55440_gt
  rw [robinQuotient_def, hI, Nat.cast_ofNat, div_lt_iff₀ (by linarith)]
  nlinarith [exp_eulerMascheroniConstant_gt_178_div_100]

private lemma caCriticalParam_13_1_bounds :
    (1 : ℝ) / 35 < caCriticalParam 13 1 ∧ caCriticalParam 13 1 < (1 : ℝ) / 34 := by
  have hp13 : Nat.Prime 13 := by decide
  have hlo : ((1 : ℕ) : ℝ) / ((35 : ℕ) : ℝ) ≤ caCriticalParam 13 1 :=
    (rat_div_le_caCriticalParam_iff hp13 le_rfl (by decide)).mpr (by norm_num)
  have hhi : caCriticalParam 13 1 ≤ ((1 : ℕ) : ℝ) / ((34 : ℕ) : ℝ) :=
    (caCriticalParam_le_rat_div_iff hp13 le_rfl (by decide)).mpr (by norm_num)
  have hne35 : caCriticalParam 13 1 ≠ (1 : ℝ) / 35 := fun h ↦
    irrational_caCriticalParam hp13 le_rfl ⟨1 / 35, by rw [h]; norm_num⟩
  have hne34 : caCriticalParam 13 1 ≠ (1 : ℝ) / 34 := fun h ↦
    irrational_caCriticalParam hp13 le_rfl ⟨1 / 34, by rw [h]; norm_num⟩
  refine ⟨lt_of_le_of_ne (by simpa using hlo) hne35.symm, lt_of_le_of_ne (by simpa using hhi) hne34⟩

private lemma prime_sep_at_13_1 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hlo : p ^ 1 * (p ^ (k + 1) - p) ^ 34 ≤ (p ^ (k + 1) - 1) ^ 34)
    (hhi : (p ^ (k + 2) - 1) ^ 35 ≤ p ^ 1 * (p ^ (k + 2) - p) ^ 35) :
    caCriticalParam p (k + 1) < caCriticalParam 13 1 ∧
      caCriticalParam 13 1 < caCriticalParam p k := by
  obtain ⟨h35, h34⟩ := caCriticalParam_13_1_bounds
  have h1 : ((1 : ℕ) : ℝ) / ((34 : ℕ) : ℝ) ≤ caCriticalParam p k :=
    (rat_div_le_caCriticalParam_iff hp hk (by decide)).mpr hlo
  have h2 : caCriticalParam p (k + 1) ≤ ((1 : ℕ) : ℝ) / ((35 : ℕ) : ℝ) :=
    (caCriticalParam_le_rat_div_iff hp (by omega) (by decide)).mpr hhi
  exact ⟨lt_of_le_of_lt (by simpa using h2) h35, lt_of_lt_of_le h34 (by simpa using h1)⟩

private lemma prime_dvd_55440_le_11 {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 55440) : p ≤ 11 := by
  rw [show (55440 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 * (7 * 11))) by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h
  · have := (prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h2); omega
  rcases hp.dvd_mul.mp h with h3 | h
  · have := (prime_dvd_prime_iff_eq hp prime_three).mp (hp.dvd_of_dvd_pow h3); omega
  rcases hp.dvd_mul.mp h with h5 | h
  · have := (prime_dvd_prime_iff_eq hp prime_five).mp h5; omega
  rcases hp.dvd_mul.mp h with h7 | h11
  · have := (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7; omega
  · have := (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11; omega

private lemma isColossallyAbundantAt_55440_at_13_1 :
    IsColossallyAbundantAt (caCriticalParam 13 1) 55440 := by
  rw [isColossallyAbundantAt_iff_factorization (by decide)]
  intro p hp
  by_cases h13 : p < 13
  · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      have hp2 := hp.two_le
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [factorization_eq_of_pow_dvd (by decide) hp (k := 4) (by decide) (by decide)]
      obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 4) (by decide) (by norm_num) (by norm_num)
      exact ⟨fun _ ↦ h2.le, h1.le⟩
    · rw [factorization_eq_of_pow_dvd (by decide) hp (k := 2) (by decide) (by decide)]
      obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 2) (by decide) (by norm_num) (by norm_num)
      exact ⟨fun _ ↦ h2.le, h1.le⟩
    · rw [factorization_eq_of_pow_dvd (by decide) hp (k := 1) (by decide) (by decide)]
      obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 1) (by decide) (by norm_num) (by norm_num)
      exact ⟨fun _ ↦ h2.le, h1.le⟩
    · rw [factorization_eq_of_pow_dvd (by decide) hp (k := 1) (by decide) (by decide)]
      obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 1) (by decide) (by norm_num) (by norm_num)
      exact ⟨fun _ ↦ h2.le, h1.le⟩
    · rw [factorization_eq_of_pow_dvd (by decide) hp (k := 1) (by decide) (by decide)]
      obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 1) (by decide) (by norm_num) (by norm_num)
      exact ⟨fun _ ↦ h2.le, h1.le⟩
  · have hndvd : ¬ p ∣ 55440 := fun hdvd ↦ by have := prime_dvd_55440_le_11 hp hdvd; omega
    rw [factorization_eq_zero_of_not_dvd hndvd, zero_add]
    refine ⟨fun ha ↦ by omega, ?_⟩
    rcases eq_or_lt_of_le (le_of_not_gt h13) with rfl | hgt
    · exact le_rfl
    · exact (caCriticalParam_strictAnti_left (by decide) hp hgt le_rfl).le

private lemma caTiedPrimes_caCriticalParam_13_1 :
    caTiedPrimes (caCriticalParam 13 1) = {13} := by
  ext p
  simp only [caTiedPrimes_def, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hp, a, ha, heq⟩
    by_cases h13 : p < 13
    · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
        have hp2 := hp.two_le
        interval_cases p <;> first | exact absurd hp (by decide) | omega
      have hsep : ∀ k : ℕ, 1 ≤ k →
          caCriticalParam p (k + 1) < caCriticalParam 13 1 →
          caCriticalParam 13 1 < caCriticalParam p k → False := fun k hk hlo hhi ↦ by
        rcases le_or_gt a k with hak | hka
        · rcases eq_or_lt_of_le hak with rfl | hlt
          · exact hhi.ne' heq
          · exact (hhi.trans (caCriticalParam_strictAnti_right hp ha hlt)).ne' heq
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hka) with heq_a | hlt
          · have hk1_eq : k + 1 = a := heq_a
            rw [← hk1_eq] at heq
            exact hlo.ne heq
          · exact ((caCriticalParam_strictAnti_right hp (by omega) hlt).trans hlo).ne heq
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 4) (by decide) (by norm_num) (by norm_num)
        exact False.elim (hsep 4 (by decide) h1 h2)
      · obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 2) (by decide) (by norm_num) (by norm_num)
        exact False.elim (hsep 2 (by decide) h1 h2)
      · obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 1) (by decide) (by norm_num) (by norm_num)
        exact False.elim (hsep 1 (by decide) h1 h2)
      · obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 1) (by decide) (by norm_num) (by norm_num)
        exact False.elim (hsep 1 (by decide) h1 h2)
      · obtain ⟨h1, h2⟩ := prime_sep_at_13_1 hp (k := 1) (by decide) (by norm_num) (by norm_num)
        exact False.elim (hsep 1 (by decide) h1 h2)
    · rcases eq_or_lt_of_le (le_of_not_gt h13) with rfl | hgt
      · rfl
      · exfalso
        have hlt1 : caCriticalParam p 1 < caCriticalParam 13 1 :=
          caCriticalParam_strictAnti_left (by decide) hp hgt le_rfl
        rcases eq_or_lt_of_le ha with rfl | ha_gt
        · exact hlt1.ne heq
        · exact ((caCriticalParam_strictAnti_right hp le_rfl ha_gt).trans hlt1).ne heq
  · rintro rfl
    exact ⟨by decide, 1, le_rfl, rfl⟩

/-- **Consecutive colossally abundant gap**: every colossally abundant number $n$ satisfies either
$n \le 55440$ or $720720 \le n$ (there are no colossally abundant numbers strictly between $55440$
and $720720$). -/
theorem le_55440_or_720720_le_of_isColossallyAbundant {n : ℕ} (hn : n.IsColossallyAbundant) :
    n ≤ 55440 ∨ 720720 ≤ n := by
  have hε₁₃ : 0 < caCriticalParam 13 1 := caCriticalParam_pos (by decide) le_rfl
  obtain ⟨N₀, _, hlt_mul, hset⟩ :=
    isColossallyAbundantAt_of_caTiedPrimes_singleton hε₁₃ caTiedPrimes_caCriticalParam_13_1
  have h55440_mem : 55440 ∈ {m : ℕ | IsColossallyAbundantAt (caCriticalParam 13 1) m} :=
    isColossallyAbundantAt_55440_at_13_1
  rw [hset, mem_insert_iff, mem_singleton_iff] at h55440_mem
  have hN₀_eq : N₀ = 55440 := by
    rcases h55440_mem with h | h
    · exact h.symm
    · exfalso
      have h13_dvd : 13 ∣ 55440 := ⟨N₀, h⟩
      exact absurd h13_dvd (by decide)
  subst hN₀_eq
  have h720720_ca : IsColossallyAbundantAt (caCriticalParam 13 1) 720720 := by
    have hmem : 13 * 55440 ∈ ({55440, 13 * 55440} : Set ℕ) := Or.inr rfl
    rw [← hset] at hmem
    simpa using hmem
  rw [isColossallyAbundant_def] at hn
  obtain ⟨ε, _, hn_ca⟩ := hn
  rcases lt_trichotomy ε (caCriticalParam 13 1) with hlt | rfl | hgt
  · exact Or.inr (le_of_isColossallyAbundantAt_lt hlt hn_ca h720720_ca)
  · have hn_mem : n ∈ {m : ℕ | IsColossallyAbundantAt (caCriticalParam 13 1) m} := hn_ca
    rw [hset, mem_insert_iff, mem_singleton_iff] at hn_mem
    rcases hn_mem with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr (by norm_num)
  · exact Or.inl (le_of_isColossallyAbundantAt_lt hgt isColossallyAbundantAt_55440_at_13_1 hn_ca)

private lemma prime_dvd_5040_le_7 {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 5040) : p ≤ 7 := by
  rw [show (5040 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 * 7)) by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h
  · have := (prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h2); omega
  rcases hp.dvd_mul.mp h with h3 | h
  · have := (prime_dvd_prime_iff_eq hp prime_three).mp (hp.dvd_of_dvd_pow h3); omega
  rcases hp.dvd_mul.mp h with h5 | h7
  · have := (prime_dvd_prime_iff_eq hp prime_five).mp h5; omega
  · have := (prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7; omega

private lemma isColossallyAbundantAt_5040_at_27 :
    IsColossallyAbundantAt (1 / 27 : ℝ) 5040 := by
  rw [show (1 / 27 : ℝ) = (1 : ℝ) / ((27 : ℕ) : ℝ) by norm_num,
    isColossallyAbundantAt_iff_factorization (by decide)]
  intro p hp
  by_cases h11 : p < 11
  · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hp2 := hp.two_le
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ca_prime_check_at_inv (k := 4) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 2) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 1) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
    · exact ca_prime_check_at_inv (k := 1) (by decide) (by decide) hp (by decide) (by decide)
        (by decide) (by norm_num) (by norm_num)
  · have hndvd : ¬ p ∣ 5040 := fun hdvd ↦ by have := prime_dvd_5040_le_7 hp hdvd; omega
    rw [factorization_eq_zero_of_not_dvd hndvd, zero_add]
    refine ⟨fun ha ↦ by omega, ?_⟩
    have hq : Nat.Prime 11 := by decide
    have hq_le : caCriticalParam 11 1 ≤ ((1 : ℕ) : ℝ) / ((27 : ℕ) : ℝ) :=
      (caCriticalParam_le_rat_div_iff hq le_rfl (by decide)).mpr (by norm_num)
    have h1 : (1 : ℝ) / ((27 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) / ((27 : ℕ) : ℝ) := by norm_num
    rw [h1]
    rcases eq_or_lt_of_le (le_of_not_gt h11) with rfl | hgt
    · exact hq_le
    · exact (caCriticalParam_strictAnti_left hq hp hgt le_rfl).le.trans hq_le

private lemma caScore_prime_pow_antitone_above_5040 {p : ℕ} (hp : p.Prime) :
    ∀ {k m : ℕ}, (5040 : ℕ).factorization p ≤ k → k ≤ m →
      caScore (1 / 27 : ℝ) (p ^ m) ≤ caScore (1 / 27 : ℝ) (p ^ k) := by
  intro k m h5040 hkm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ j ih =>
    have hloc := ((isColossallyAbundantAt_iff_factorization (by decide : 0 < 5040)).mp
      isColossallyAbundantAt_5040_at_27 p hp).2
    have hle_crit : caCriticalParam p (k + j + 1) ≤ (1 / 27 : ℝ) := by
      rcases eq_or_lt_of_le (show (5040 : ℕ).factorization p + 1 ≤ k + j + 1 by omega) with
        heq | hlt
      · rwa [← heq]
      · exact (caCriticalParam_strictAnti_right hp (by omega) hlt).le.trans hloc
    have hstep : caScore (1 / 27 : ℝ) (p ^ (k + j + 1)) ≤ caScore (1 / 27 : ℝ) (p ^ (k + j)) := by
      by_contra! hgt
      have hlt_c := (caScore_prime_pow_lt_succ_iff hp (1 / 27) (k + j)).mp hgt
      linarith
    exact hstep.trans (ih (by omega))

private lemma caScore_prime_pow_monotone_below_5040 {p : ℕ} (hp : p.Prime) :
    ∀ {k m : ℕ}, k ≤ m → m ≤ (5040 : ℕ).factorization p →
      caScore (1 / 27 : ℝ) (p ^ k) ≤ caScore (1 / 27 : ℝ) (p ^ m) := by
  intro k m hkm h5040
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ j ih =>
    have hloc := ((isColossallyAbundantAt_iff_factorization (by decide : 0 < 5040)).mp
      isColossallyAbundantAt_5040_at_27 p hp).1 (by omega)
    have hge_crit : (1 / 27 : ℝ) ≤ caCriticalParam p (k + j + 1) := by
      rcases eq_or_lt_of_le (show k + j + 1 ≤ (5040 : ℕ).factorization p by omega) with heq | hlt
      · rwa [heq]
      · exact hloc.trans (caCriticalParam_strictAnti_right hp (by omega) hlt).le
    have hstep : caScore (1 / 27 : ℝ) (p ^ (k + j)) ≤ caScore (1 / 27 : ℝ) (p ^ (k + j + 1)) := by
      by_contra! hgt
      have hlt_c := (caScore_prime_pow_succ_lt_iff hp (1 / 27) (k + j)).mp hgt
      linarith
    exact (ih (by omega) (by omega)).trans hstep

private lemma caScore_27_ratio_eq_2520 :
    caScore (1 / 27 : ℝ) 2520 / caScore (1 / 27 : ℝ) 5040 =
      caScore (1 / 27 : ℝ) (2 ^ 3) / caScore (1 / 27 : ℝ) (2 ^ 4) := by
  have h2520 : (2520 : ℕ) = 2 ^ 3 * 315 := by norm_num
  have h5040 : (5040 : ℕ) = 2 ^ 4 * 315 := by norm_num
  have hc1 : (2 ^ 3 : ℕ).Coprime 315 := by decide
  have hc2 : (2 ^ 4 : ℕ).Coprime 315 := by decide
  have hpos : caScore (1 / 27 : ℝ) 315 ≠ 0 := (caScore_pos (by decide)).ne'
  rw [h2520, h5040, caScore_coprime_mul hc1, caScore_coprime_mul hc2,
    mul_div_mul_right _ _ hpos]

private lemma caScore_27_pow_27 {n : ℕ} :
    (caScore (1 / 27 : ℝ) n) ^ 27 = (n.abundancyIndex : ℝ) ^ 27 / (n : ℝ) := by
  rw [caScore_def, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 27 : ℝ)) 27,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma caScore_27_prime_pow_ratio_le {p k a : ℕ} (hp : p.Prime)
    (hpow : (((p ^ k).abundancyIndex : ℝ) / ((p ^ a).abundancyIndex : ℝ)) ^ 27 *
        ((p ^ a : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ≤
      (((2 ^ 3).abundancyIndex : ℝ) / ((2 ^ 4).abundancyIndex : ℝ)) ^ 27 * 2) :
    caScore (1 / 27 : ℝ) (p ^ k) / caScore (1 / 27 : ℝ) (p ^ a) ≤
      caScore (1 / 27 : ℝ) (2 ^ 3) / caScore (1 / 27 : ℝ) (2 ^ 4) := by
  set x := caScore (1 / 27 : ℝ) (p ^ k) / caScore (1 / 27 : ℝ) (p ^ a)
  set y := caScore (1 / 27 : ℝ) (2 ^ 3) / caScore (1 / 27 : ℝ) (2 ^ 4)
  have hx_pos : 0 < x := _root_.div_pos (caScore_pos (pow_pos hp.pos k))
    (caScore_pos (pow_pos hp.pos a))
  have hy_pos : 0 < y := _root_.div_pos (caScore_pos (by decide)) (caScore_pos (by decide))
  have hx27 : x ^ 27 = (((p ^ k).abundancyIndex : ℝ) / ((p ^ a).abundancyIndex : ℝ)) ^ 27 *
      ((p ^ a : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) := by
    have hpk0 : ((p ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
    have hpa0 : ((p ^ a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a hp.ne_zero)
    have hIa0 : ((p ^ a).abundancyIndex : ℝ) ≠ 0 := by
      exact_mod_cast (abundancyIndex_pos (pow_pos hp.pos a)).ne'
    simp only [x, div_pow, caScore_27_pow_27]
    field_simp [hpk0, hpa0, hIa0]
  have hy27 : y ^ 27 = (((2 ^ 3).abundancyIndex : ℝ) / ((2 ^ 4).abundancyIndex : ℝ)) ^ 27 * 2 := by
    have hIa0 : ((2 ^ 4 : ℕ).abundancyIndex : ℝ) ≠ 0 := by
      exact_mod_cast (abundancyIndex_pos (by decide : 0 < 2 ^ 4)).ne'
    simp only [y, div_pow, caScore_27_pow_27]
    push_cast
    field_simp [hIa0]
    ring
  by_contra! hgt
  have hpow_gt : y ^ 27 < x ^ 27 := pow_lt_pow_left₀ hgt hy_pos.le (by decide)
  linarith

private lemma caScore_27_single_prime_defect {p k : ℕ} (hp : p.Prime)
    (hp11 : p ≠ 11 ∨ 2 ≤ k) (hne : k ≠ (5040 : ℕ).factorization p) :
    caScore (1 / 27 : ℝ) (p ^ k) / caScore (1 / 27 : ℝ) (p ^ (5040 : ℕ).factorization p) ≤
      caScore (1 / 27 : ℝ) 2520 / caScore (1 / 27 : ℝ) 5040 := by
  rw [caScore_27_ratio_eq_2520]
  have hI2_3 : ((2 ^ 3 : ℕ).abundancyIndex : ℝ) = 15 / 8 := by
    rw [prime_two.abundancyIndex_pow_eq_sub_div 3]; norm_num
  have hI2_4 : ((2 ^ 4 : ℕ).abundancyIndex : ℝ) = 31 / 16 := by
    rw [prime_two.abundancyIndex_pow_eq_sub_div 4]; norm_num
  by_cases h13 : p < 13
  · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      have hp2 := hp.two_le
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hfac : (5040 : ℕ).factorization 2 = 4 :=
        factorization_eq_of_pow_dvd (by decide) hp (by decide) (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : caScore (1 / 27 : ℝ) (2 ^ k) ≤ caScore (1 / 27 : ℝ) (2 ^ 3) :=
          caScore_prime_pow_monotone_below_5040 hp (by omega) (by omega)
        rw [hfac]
        exact div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le
      · have hle : caScore (1 / 27 : ℝ) (2 ^ k) ≤ caScore (1 / 27 : ℝ) (2 ^ 5) :=
          caScore_prime_pow_antitone_above_5040 hp (by omega) (by omega)
        rw [hfac]
        refine (div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le).trans ?_
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [prime_two.abundancyIndex_pow_eq_sub_div 5, Rat.cast_div, hI2_4, hI2_3]
        norm_num
    · have hfac : (5040 : ℕ).factorization 3 = 2 :=
        factorization_eq_of_pow_dvd (by decide) hp (by decide) (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : caScore (1 / 27 : ℝ) (3 ^ k) ≤ caScore (1 / 27 : ℝ) (3 ^ 1) :=
          caScore_prime_pow_monotone_below_5040 hp (by omega) (by omega)
        rw [hfac]
        refine (div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le).trans ?_
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [prime_three.abundancyIndex_pow_eq_sub_div 1,
          prime_three.abundancyIndex_pow_eq_sub_div 2, hI2_3, hI2_4]
        push_cast; norm_num
      · have hle : caScore (1 / 27 : ℝ) (3 ^ k) ≤ caScore (1 / 27 : ℝ) (3 ^ 3) :=
          caScore_prime_pow_antitone_above_5040 hp (by omega) (by omega)
        rw [hfac]
        refine (div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le).trans ?_
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [prime_three.abundancyIndex_pow_eq_sub_div 3,
          prime_three.abundancyIndex_pow_eq_sub_div 2, hI2_3, hI2_4]
        push_cast; norm_num
    · have hfac : (5040 : ℕ).factorization 5 = 1 :=
        factorization_eq_of_pow_dvd (by decide) hp (by decide) (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk0 : k = 0 := by omega
        rw [hk0, hfac]
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [pow_zero, abundancyIndex_one, prime_five.abundancyIndex_pow_eq_sub_div 1, hI2_3, hI2_4]
        push_cast; norm_num
      · have hle : caScore (1 / 27 : ℝ) (5 ^ k) ≤ caScore (1 / 27 : ℝ) (5 ^ 2) :=
          caScore_prime_pow_antitone_above_5040 hp (by omega) (by omega)
        rw [hfac]
        refine (div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le).trans ?_
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [prime_five.abundancyIndex_pow_eq_sub_div 2,
          prime_five.abundancyIndex_pow_eq_sub_div 1, hI2_3, hI2_4]
        push_cast; norm_num
    · have hfac : (5040 : ℕ).factorization 7 = 1 :=
        factorization_eq_of_pow_dvd (by decide) hp (by decide) (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk0 : k = 0 := by omega
        rw [hk0, hfac]
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [pow_zero, abundancyIndex_one,
          (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1, hI2_3, hI2_4]
        push_cast; norm_num
      · have hle : caScore (1 / 27 : ℝ) (7 ^ k) ≤ caScore (1 / 27 : ℝ) (7 ^ 2) :=
          caScore_prime_pow_antitone_above_5040 hp (by omega) (by omega)
        rw [hfac]
        refine (div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le).trans ?_
        refine caScore_27_prime_pow_ratio_le hp ?_
        rw [(by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 2,
          (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1, hI2_3, hI2_4]
        push_cast; norm_num
    · have hfac : (5040 : ℕ).factorization 11 = 0 :=
        factorization_eq_zero_of_not_dvd (by decide)
      have hk2 : 2 ≤ k := by
        rcases hp11 with h | h
        · exact absurd rfl h
        · exact h
      have hle : caScore (1 / 27 : ℝ) (11 ^ k) ≤ caScore (1 / 27 : ℝ) (11 ^ 2) :=
        caScore_prime_pow_antitone_above_5040 hp (by omega) hk2
      rw [hfac]
      refine (div_le_div_of_nonneg_right hle (caScore_pos (by decide)).le).trans ?_
      refine caScore_27_prime_pow_ratio_le hp ?_
      rw [pow_zero, abundancyIndex_one,
        (by decide : Nat.Prime 11).abundancyIndex_pow_eq_sub_div 2, hI2_3, hI2_4]
      push_cast; norm_num
  · have hndvd : ¬ p ∣ 5040 := fun hdvd ↦ by have := prime_dvd_5040_le_7 hp hdvd; omega
    have hfac : (5040 : ℕ).factorization p = 0 := factorization_eq_zero_of_not_dvd hndvd
    have hk1 : 1 ≤ k := by omega
    have hle : caScore (1 / 27 : ℝ) (p ^ k) ≤ caScore (1 / 27 : ℝ) (p ^ 1) :=
      caScore_prime_pow_antitone_above_5040 hp (by omega) hk1
    rw [hfac, pow_zero, caScore_one, div_one]
    refine hle.trans ?_
    have hp13_le : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_not_gt h13
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hIp : ((p ^ 1).abundancyIndex : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by
      rw [hp.abundancyIndex_pow_eq_sub_div 1]
      push_cast
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]
      ring
    have hratio_le : ((p ^ 1).abundancyIndex : ℝ) ≤ 14 / 13 := by
      rw [hIp, div_le_iff₀ hp_pos]; linarith
    have hrpow_ge : (13 : ℝ) ^ (1 / 27 : ℝ) ≤ (p : ℝ) ^ (1 / 27 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hp13_le (by norm_num)
    have hI13 : ((13 : ℕ).abundancyIndex : ℝ) = 14 / 13 := by
      have h13_1 := (by decide : Nat.Prime 13).abundancyIndex_pow_eq_sub_div 1
      rw [pow_one] at h13_1
      rw [h13_1]; norm_num
    have h13_score : caScore (1 / 27 : ℝ) (p ^ 1) ≤ caScore (1 / 27 : ℝ) (13 ^ 1) := by
      rw [pow_one, pow_one, caScore_def, caScore_def]
      rw [pow_one] at hratio_le
      rw [hI13, show ((13 : ℕ) : ℝ) = (13 : ℝ) by norm_num]
      exact div_le_div₀ (by norm_num) hratio_le
        (Real.rpow_pos_of_pos (by norm_num) _) hrpow_ge
    refine h13_score.trans ?_
    simpa [pow_zero, caScore_one, div_one] using
      caScore_27_prime_pow_ratio_le (p := 13) (k := 1) (a := 0) (by decide) (by
        rw [pow_zero, abundancyIndex_one,
          (by decide : Nat.Prime 13).abundancyIndex_pow_eq_sub_div 1, hI2_3, hI2_4]
        push_cast; norm_num)

private lemma caScore_27_le_2520_of_ne {n : ℕ} (hn : 0 < n) (hne5040 : n ≠ 5040)
    (hne55440 : n ≠ 55440) :
    caScore (1 / 27 : ℝ) n ≤ caScore (1 / 27 : ℝ) 2520 := by
  have hex_bad : ∃ q : ℕ, q.Prime ∧ (q ≠ 11 ∨ 2 ≤ n.factorization q) ∧
      n.factorization q ≠ (5040 : ℕ).factorization q := by
    by_contra hall
    push Not at hall
    have h11_zero : (5040 : ℕ).factorization 11 = 0 :=
      factorization_eq_zero_of_not_dvd (by decide)
    by_cases h11 : n.factorization 11 = 0
    · apply hne5040
      refine eq_of_factorization_eq hn.ne' (by decide) fun p ↦ ?_
      by_cases hp : p.Prime
      · by_cases hp11 : p = 11
        · rw [hp11, h11, h11_zero]
        · exact hall p hp (Or.inl hp11)
      · simp [factorization_eq_zero_of_not_prime _ hp]
    · have h11_lt2 : n.factorization 11 < 2 := by
        by_contra hge2
        have heq0 := hall 11 (by decide) (Or.inr (le_of_not_gt hge2))
        omega
      have h11_eq1 : n.factorization 11 = 1 := by omega
      apply hne55440
      have h55440 : (55440 : ℕ) = 11 * 5040 := by norm_num
      refine eq_of_factorization_eq hn.ne' (by decide) fun p ↦ ?_
      by_cases hp : p.Prime
      · rw [h55440, factorization_mul (by decide) (by decide), add_apply]
        by_cases hp11 : p = 11
        · subst hp11
          rw [(by decide : Nat.Prime 11).factorization_self, h11_eq1, h11_zero]
        · have hnd : ¬ p ∣ 11 := fun hdvd ↦ hp11 ((prime_dvd_prime_iff_eq hp (by decide)).mp hdvd)
          rw [factorization_eq_zero_of_not_dvd hnd, zero_add, hall p hp (Or.inl hp11)]
      · simp [factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨q, hq_pr, hq11, hq_ne⟩ := hex_bad
  set S : Finset ℕ := insert q (n.primeFactors ∪ (5040 : ℕ).primeFactors)
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hpS ↦ by
    rcases Finset.mem_insert.mp hpS with rfl | hpU
    · exact hq_pr
    · rcases Finset.mem_union.mp hpU with h | h <;> exact prime_of_mem_primeFactors h
  have hn_prod :
      caScore (1 / 27 : ℝ) n = ∏ p ∈ S, caScore (1 / 27 : ℝ) (p ^ n.factorization p) := by
    rw [caScore_eq_prod_primeFactors _ hn.ne']
    refine Finset.prod_subset (fun p hp ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
      fun p _ hp_not ↦ ?_
    have hzero : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (support_factorization n ▸ hp_not)
    simp [hzero]
  have h5040_prod : caScore (1 / 27 : ℝ) 5040 =
      ∏ p ∈ S, caScore (1 / 27 : ℝ) (p ^ (5040 : ℕ).factorization p) := by
    rw [caScore_eq_prod_primeFactors _ (by decide : 5040 ≠ 0)]
    refine Finset.prod_subset (fun p hp ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
      fun p _ hp_not ↦ ?_
    have hzero : (5040 : ℕ).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (support_factorization 5040 ▸ hp_not)
    simp [hzero]
  have hqS : q ∈ S := Finset.mem_insert_self q _
  rw [← Finset.mul_prod_erase S _ hqS] at hn_prod h5040_prod
  have herase_le : (∏ p ∈ S.erase q, caScore (1 / 27 : ℝ) (p ^ n.factorization p)) ≤
      ∏ p ∈ S.erase q, caScore (1 / 27 : ℝ) (p ^ (5040 : ℕ).factorization p) := by
    refine Finset.prod_le_prod₀ (fun p hpE ↦ (caScore_pos
      (pow_pos (hS_pr p (Finset.mem_of_mem_erase hpE)).pos _)).le) fun p hpE ↦ ?_
    have hp_pr := hS_pr p (Finset.mem_of_mem_erase hpE)
    rcases le_total (n.factorization p) ((5040 : ℕ).factorization p) with hle | hge
    · exact caScore_prime_pow_monotone_below_5040 hp_pr hle le_rfl
    · exact caScore_prime_pow_antitone_above_5040 hp_pr le_rfl hge
  have hq_def := caScore_27_single_prime_defect hq_pr hq11 hq_ne
  have hq5040_pos : 0 < caScore (1 / 27 : ℝ) (q ^ (5040 : ℕ).factorization q) :=
    caScore_pos (pow_pos hq_pr.pos _)
  have h5040_pos : 0 < caScore (1 / 27 : ℝ) 5040 := caScore_pos (by decide)
  have hq_le : caScore (1 / 27 : ℝ) (q ^ n.factorization q) ≤
      (caScore (1 / 27 : ℝ) 2520 / caScore (1 / 27 : ℝ) 5040) *
        caScore (1 / 27 : ℝ) (q ^ (5040 : ℕ).factorization q) :=
    (div_le_iff₀ hq5040_pos).mp hq_def
  rw [hn_prod]
  calc caScore (1 / 27 : ℝ) (q ^ n.factorization q) *
        ∏ p ∈ S.erase q, caScore (1 / 27 : ℝ) (p ^ n.factorization p)
      ≤ ((caScore (1 / 27 : ℝ) 2520 / caScore (1 / 27 : ℝ) 5040) *
          caScore (1 / 27 : ℝ) (q ^ (5040 : ℕ).factorization q)) *
          ∏ p ∈ S.erase q, caScore (1 / 27 : ℝ) (p ^ (5040 : ℕ).factorization p) :=
        mul_le_mul hq_le herase_le
          (Finset.prod_nonneg fun p hpE ↦ (caScore_pos
            (pow_pos (hS_pr p (Finset.mem_of_mem_erase hpE)).pos _)).le)
          (mul_nonneg (_root_.div_pos (caScore_pos (by decide)) h5040_pos).le hq5040_pos.le)
    _ = (caScore (1 / 27 : ℝ) 2520 / caScore (1 / 27 : ℝ) 5040) * caScore (1 / 27 : ℝ) 5040 := by
        rw [h5040_prod]; ring
    _ = caScore (1 / 27 : ℝ) 2520 := div_mul_cancel₀ _ h5040_pos.ne'

private lemma log_log_5041_gt : (15 / 7 : ℝ) < Real.log (Real.log (5041 : ℝ)) := by
  have hexp1 : Real.exp (2075 / 10000 : ℝ) < (5041 : ℝ) / 4096 := by
    have hb := Real.exp_bound (x := (2075 / 10000 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    have hnum : ∑ m ∈ Finset.range 5, (2075 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(2075 / 10000 : ℝ)| ^ 5 * ((5 : ℕ).succ / ((5 : ℕ).factorial * (5 : ℕ))) <
        5041 / 4096 := by norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_sub_le_iff.mp hb).1]
  have hlog_div1 : (2075 / 10000 : ℝ) < Real.log ((5041 : ℝ) / 4096) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
  have hlog5041 : (8525 / 1000 : ℝ) < Real.log (5041 : ℝ) := by
    have hsplit : Real.log (5041 : ℝ) = 12 * Real.log 2 + Real.log ((5041 : ℝ) / 4096) := by
      rw [show (5041 : ℝ) = (2 : ℝ) ^ (12 : ℕ) * ((5041 : ℝ) / 4096) by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      norm_num
    rw [hsplit]
    linarith [Real.log_two_gt_d9]
  have hexp2 : Real.exp (635 / 10000 : ℝ) < (8525 / 1000 : ℝ) / 8 := by
    have hb := Real.exp_bound (x := (635 / 10000 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    have hnum : ∑ m ∈ Finset.range 4, (635 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(635 / 10000 : ℝ)| ^ 4 * ((4 : ℕ).succ / ((4 : ℕ).factorial * (4 : ℕ))) <
        (8525 / 1000) / 8 := by norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_sub_le_iff.mp hb).1]
  have hlog_div2 : (635 / 10000 : ℝ) < Real.log ((8525 / 1000 : ℝ) / 8) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hlog_mid : (15 / 7 : ℝ) < Real.log (8525 / 1000 : ℝ) := by
    have hsplit : Real.log (8525 / 1000 : ℝ) =
        3 * Real.log 2 + Real.log ((8525 / 1000 : ℝ) / 8) := by
      rw [show (8525 / 1000 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * ((8525 / 1000 : ℝ) / 8) by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      norm_num
    rw [hsplit]
    linarith [Real.log_two_gt_d9]
  exact hlog_mid.trans (Real.log_lt_log (by norm_num) hlog5041)

private lemma rpow_27_lt_of_pow_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x < y ^ 27) :
    x ^ (1 / 27 : ℝ) < y := by
  have h27 : (0 : ℝ) < 27 := by norm_num
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_pos_of_pos hx _).le hy.le h27,
    ← Real.rpow_mul hx.le, show (1 / 27 : ℝ) * 27 = 1 by norm_num, Real.rpow_one,
    show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

/-- **Intermediate-window Robin inequality**: for every integer $n$ with $5040 < n \le 55440$,
$G(n) < e^{\gamma}$. -/
theorem robinQuotient_lt_exp_gamma_of_Ioo_5040_55440 {n : ℕ} (h1 : 5040 < n) (h2 : n ≤ 55440) :
    n.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  rcases eq_or_lt_of_le h2 with rfl | hlt55440
  · exact robinQuotient_55440_lt_exp_gamma
  have hn5041 : 5041 ≤ n := by omega
  have hsc_le : caScore (1 / 27 : ℝ) n ≤ caScore (1 / 27 : ℝ) 2520 :=
    caScore_27_le_2520_of_ne (by omega) (by omega) hlt55440.ne
  let h : ℝ → ℝ := fun t ↦ (1 / 27 : ℝ) * t - Real.log (Real.log t)
  have hu5041 : 1 < Real.log (5041 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hu55440_1 : 1 < Real.log (55440 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hun : Real.log (5041 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn5041)
  have hu55440 : Real.log (n : ℝ) ≤ Real.log (55440 : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt55440.le)
  have hconv_max :
      h (Real.log (n : ℝ)) ≤ max (h (Real.log (5041 : ℝ))) (h (Real.log (55440 : ℝ))) := by
    rcases eq_or_lt_of_le hun with heq | hlt1
    · rw [← heq]; exact le_max_left _ _
    · have hlt2 : Real.log (n : ℝ) < Real.log (55440 : ℝ) :=
        Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt55440)
      set d := Real.log (55440 : ℝ) - Real.log (5041 : ℝ)
      have hd : 0 < d := by linarith
      set θ := (Real.log (n : ℝ) - Real.log (5041 : ℝ)) / d
      have hθ0 : 0 < θ := _root_.div_pos (by linarith) hd
      have h1θ0 : 0 < 1 - θ := by
        have : θ < 1 := (div_lt_one hd).mpr (by linarith)
        linarith
      have hcomb :
          (1 - θ) * Real.log (5041 : ℝ) + θ * Real.log (55440 : ℝ) = Real.log (n : ℝ) := by
        have hd_ne : d ≠ 0 := hd.ne'
        calc (1 - θ) * Real.log (5041 : ℝ) + θ * Real.log (55440 : ℝ)
            = ((d - (Real.log (n : ℝ) - Real.log (5041 : ℝ))) * Real.log (5041 : ℝ) +
                (Real.log (n : ℝ) - Real.log (5041 : ℝ)) * Real.log (55440 : ℝ)) / d := by
                simp only [θ]; field_simp [hd_ne]
          _ = Real.log (n : ℝ) * d / d := by simp only [d]; ring
          _ = Real.log (n : ℝ) := mul_div_cancel_right₀ _ hd_ne
      have hc := (strictConvexOn_mul_sub_log_log (1 / 27 : ℝ)).2
        (mem_Ioi.mpr hu5041) (mem_Ioi.mpr hu55440_1) (by linarith) h1θ0 hθ0 (by ring)
      simp only [smul_eq_mul, hcomb] at hc
      set a := (1 / 27 : ℝ) * Real.log (5041 : ℝ) - Real.log (Real.log (Real.log (5041 : ℝ)))
      set b := (1 / 27 : ℝ) * Real.log (55440 : ℝ) - Real.log (Real.log (Real.log (55440 : ℝ)))
      have hm1 : a ≤ max a b := le_max_left a b
      have hm2 : b ≤ max a b := le_max_right a b
      change (1 / 27 : ℝ) * Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ))) ≤ max a b
      nlinarith
  have hexp_h : ∀ m : ℕ, 5041 ≤ m →
      Real.exp (h (Real.log (m : ℝ))) =
        (m : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hllm : 0 < Real.log (Real.log (m : ℝ)) := by
      have hle_m : Real.log (5041 : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm)
      exact Real.log_pos (hu5041.trans_le hle_m)
    simp only [h, Real.exp_sub, Real.exp_log hllm]
    rw [mul_comm, ← Real.rpow_def_of_pos hm_pos]
  have hn_bound : n.robinQuotient ≤
      caScore (1 / 27 : ℝ) 2520 *
        max ((5041 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (5041 : ℝ)))
          ((55440 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (55440 : ℝ))) := by
    rw [robinQuotient_eq_caScore_mul (ε := 1 / 27) (by omega), mul_div_assoc]
    have hexp_le : Real.exp (h (Real.log (n : ℝ))) ≤
        max (Real.exp (h (Real.log (5041 : ℝ)))) (Real.exp (h (Real.log (55440 : ℝ)))) := by
      rcases le_max_iff.mp hconv_max with h1_le | h2_le
      · exact (Real.exp_le_exp.mpr h1_le).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr h2_le).trans (le_max_right _ _)
    have he_n := hexp_h n hn5041
    have he_5041 := hexp_h 5041 le_rfl
    have he_55440 := hexp_h 55440 (by decide)
    have hcast5041 : ((5041 : ℕ) : ℝ) = (5041 : ℝ) := by norm_num
    have hcast55440 : ((55440 : ℕ) : ℝ) = (55440 : ℝ) := by norm_num
    rw [hcast5041] at he_5041
    rw [hcast55440] at he_55440
    have hterm_pos : 0 ≤ (n : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (n : ℝ)) :=
      he_n ▸ (Real.exp_pos _).le
    rw [he_n, he_5041, he_55440] at hexp_le
    exact mul_le_mul hsc_le hexp_le hterm_pos (caScore_pos (by decide)).le
  have hI2520 : ((2520 : ℕ).abundancyIndex : ℝ) = 26 / 7 := by
    have hq : (2520 : ℕ).abundancyIndex = 26 / 7 := by
      rw [show (2520 : ℕ) = 2 ^ 3 * (3 ^ 2 * (5 ^ 1 * 7 ^ 1)) by norm_num,
        (by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * 7 ^ 1))).abundancyIndex_mul,
        (by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * 7 ^ 1)).abundancyIndex_mul,
        (by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).abundancyIndex_mul,
        prime_two.abundancyIndex_pow_eq_sub_div 3,
        prime_three.abundancyIndex_pow_eq_sub_div 2,
        prime_five.abundancyIndex_pow_eq_sub_div 1,
        (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1]
      norm_num
    rw [hq]; norm_num
  have hb5041 : caScore (1 / 27 : ℝ) 2520 *
      ((5041 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (5041 : ℝ))) < 178 / 100 := by
    rw [caScore_def, hI2520]
    have hcast : ((2520 : ℕ) : ℝ) = (2520 : ℝ) := by norm_num
    rw [hcast]
    have hratio_rpow : (5041 : ℝ) ^ (1 / 27 : ℝ) / (2520 : ℝ) ^ (1 / 27 : ℝ) < 39 / 38 := by
      rw [← Real.div_rpow (by norm_num) (by norm_num)]
      exact rpow_27_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    have hll := log_log_5041_gt
    have heq : (26 / 7 : ℝ) / (2520 : ℝ) ^ (1 / 27 : ℝ) *
        ((5041 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (5041 : ℝ))) =
        (26 / 7 : ℝ) * ((5041 : ℝ) ^ (1 / 27 : ℝ) / (2520 : ℝ) ^ (1 / 27 : ℝ)) /
          Real.log (Real.log (5041 : ℝ)) := by ring
    rw [heq, div_lt_iff₀ (by linarith)]
    nlinarith
  have hb55440 : caScore (1 / 27 : ℝ) 2520 *
      ((55440 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (55440 : ℝ))) < 178 / 100 := by
    rw [caScore_def, hI2520]
    have hcast : ((2520 : ℕ) : ℝ) = (2520 : ℝ) := by norm_num
    rw [hcast]
    have hratio_rpow : (55440 : ℝ) ^ (1 / 27 : ℝ) / (2520 : ℝ) ^ (1 / 27 : ℝ) < 9 / 8 := by
      rw [← Real.div_rpow (by norm_num) (by norm_num),
        show (55440 : ℝ) / 2520 = 22 by norm_num]
      exact rpow_27_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
    have hll := log_log_55440_gt
    have heq : (26 / 7 : ℝ) / (2520 : ℝ) ^ (1 / 27 : ℝ) *
        ((55440 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (55440 : ℝ))) =
        (26 / 7 : ℝ) * ((55440 : ℝ) ^ (1 / 27 : ℝ) / (2520 : ℝ) ^ (1 / 27 : ℝ)) /
          Real.log (Real.log (55440 : ℝ)) := by ring
    rw [heq, div_lt_iff₀ (by linarith)]
    nlinarith
  have hmax_lt : caScore (1 / 27 : ℝ) 2520 *
      max ((5041 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (5041 : ℝ)))
        ((55440 : ℝ) ^ (1 / 27 : ℝ) / Real.log (Real.log (55440 : ℝ))) < 178 / 100 := by
    rw [mul_max_of_nonneg _ _ (caScore_pos (by decide)).le]
    exact max_lt hb5041 hb55440
  exact (hn_bound.trans_lt hmax_lt).trans exp_eulerMascheroniConstant_gt_178_div_100

/-- **Sharp $5040$ colossally abundant equivalence for Robin's inequality**: $G(n) < e^{\gamma}$
holds for all integers $n > 5040$ if and only if it holds for all colossally abundant numbers
$n > 5040$. -/
theorem forall_gt_5040_robinQuotient_lt_exp_gamma_iff_ca :
    (∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant) ↔
      (∀ n : ℕ, n.IsColossallyAbundant → 5040 < n →
        n.robinQuotient < Real.exp Real.eulerMascheroniConstant) := by
  constructor
  · exact fun h n _ hn ↦ h n hn
  · intro hca n hn
    by_cases hle : n ≤ 55440
    · exact robinQuotient_lt_exp_gamma_of_Ioo_5040_55440 hn hle
    · exact robinQuotient_lt_exp_gamma_of_forall_ca_ge_55440
        (fun M hM hM_ca ↦ hca M hM_ca (by omega)) (le_of_not_ge hle)

end SmallBridge

end Nat
