module

public import PaperLib.NumberTheory.Sieve.CoprimeMatching.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.BrunPureSieve
import PaperLib.NumberTheory.Sieve.CoprimeMatching.HighThreshold
import PaperLib.NumberTheory.Sieve.CoprimeMatching.MediumThreshold
import PaperLib.NumberTheory.Sieve.CoprimeMatching.PrimeInterval
import PaperLib.NumberTheory.Sieve.CoprimeMatching.SmallSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Threshold Sieving and Robertson--Small Coprime Matchings

This module completes the unconditional degree-distribution threshold bound
`Nat.le_card_filter_coprimeIntervalLB` in the remaining asymptotic small-threshold regime
$\log(2n) > 56$ and $1.65\, n / \log(2n) < m < n / 33$, using the filtered Bonferroni sieve bound
from `PaperLib.NumberTheory.Sieve.CoprimeMatching.SmallSieve`, and combines it with the Hall
threshold criterion and CRT progression reduction
(`PaperLib.NumberTheory.Sieve.CoprimeMatching.Basic`) to establish the full Robertson--Small
coprime matching theorems (`Int.exists_perm_isCoprime_odd_add`, `Nat.exists_perm_coprime_odd_add`,
`Int.exists_perm_isCoprime_odd_add_mul`, `Nat.exists_perm_coprime_odd_add_mul`,
`Nat.exists_perm_coprime_odd_block`).

## Main declarations

- `Nat.le_card_filter_coprimeIntervalLB`
- `Int.exists_perm_isCoprime_odd_add`
- `Nat.exists_perm_coprime_odd_add`
- `Int.exists_perm_isCoprime_odd_add_mul`
- `Nat.exists_perm_coprime_odd_add_mul`
- `Nat.exists_perm_coprime_odd_block`

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### 1. Asymptotic Cofactor and Small-Threshold Sieve Estimates -/

private lemma log_thirtyThree_gt : (34657 / 10000 : ℝ) < Real.log 33 := by
  have hl2 : (69314 / 100000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h32 : 5 * Real.log 2 < Real.log 33 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 5) (by norm_num : (2 : ℝ) ^ 5 < 33)
    rwa [Real.log_pow] at h
  linarith

private lemma log_two_hundred_gt : (529 / 100 : ℝ) < Real.log 200 := by
  have hl2 : (69314 / 100000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl3 : (19 / 12 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 19)
      (by norm_num : (2 : ℝ) ^ 19 ≤ 3 ^ 12)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have hl5 : 2 * Real.log 2 + (1 / 5 : ℝ) * Real.log 3 ≤ Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 10 * 3)
      (by norm_num : (2 : ℝ) ^ 10 * 3 ≤ 5 ^ 5)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have h200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  linarith

private lemma x_gt_200_of_L0_gt {x : ℝ} (hx33 : 33 < x)
    (hL0 : (155 / 100 : ℝ) < Real.log (Real.log (6 * x * (Real.log x) ^ 2)) - 4 / 5) :
    200 < x := by
  by_contra! hxle
  have hl2 : Real.log 2 < (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have he1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hu5 : Real.log 5 ≤ (7 / 3 : ℝ) * Real.log 2 - 1 / 128 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 5 ^ 3)
      (by norm_num : (5 : ℝ) ^ 3 ≤ 2 ^ 7 * (125 / 128))
    rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
    norm_num at h
    linarith
  have hlog200_ub : Real.log 200 < (530 / 100 : ℝ) := by
    have h200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    linarith
  have hlogx_ub : Real.log x < (530 / 100 : ℝ) :=
    (Real.log_le_log (by linarith) hxle).trans_lt hlog200_ub
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hz_ub : 6 * x * (Real.log x) ^ 2 < 33800 := by
    have h1 : (Real.log x) ^ 2 < (530 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlogx_ub hlogx_pos.le (by norm_num)
    nlinarith
  have hz_pos : 0 < 6 * x * (Real.log x) ^ 2 := by positivity
  have hexp2 : (7389 / 1000 : ℝ) ≤ Real.exp 2 := by
    have h1 : (7389 / 1000 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 2 := by norm_num
    have h2 : (271828 / 100000 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) he1 2
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h2
    exact h1.trans h2
  have hexp035 : (1419 / 1000 : ℝ) ≤ Real.exp (35 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 100) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h
    linarith
  have hexp0484 : (1622 / 1000 : ℝ) ≤ Real.exp (484 / 1000) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 484 / 1000) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h
    linarith
  have hexp235_ge : (10484 / 1000 : ℝ) ≤ Real.exp (235 / 100) := by
    rw [show (235 / 100 : ℝ) = 2 + 35 / 100 by norm_num, Real.exp_add]
    nlinarith
  have hexp10484 : 33800 < Real.exp (10484 / 1000) := by
    have hexp10 : (22025 : ℝ) ≤ Real.exp 10 := by
      have h1 : (22025 : ℝ) ≤ (7389 / 1000 : ℝ) ^ 5 := by norm_num
      have h2 : (7389 / 1000 : ℝ) ^ 5 ≤ (Real.exp 2) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hexp2 5
      rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * 2 = 10 by norm_num] at h2
      exact h1.trans h2
    rw [show (10484 / 1000 : ℝ) = 10 + 484 / 1000 by norm_num, Real.exp_add]
    nlinarith
  have hlogz_lt : Real.log (6 * x * (Real.log x) ^ 2) < 10484 / 1000 := by
    rw [← Real.log_exp (10484 / 1000)]
    exact Real.log_lt_log hz_pos (hz_ub.trans hexp10484)
  have hlogz_gt1 : 1 < Real.log (6 * x * (Real.log x) ^ 2) := by
    have h33 : (34657 / 10000 : ℝ) < Real.log x :=
      log_thirtyThree_gt.trans (Real.log_lt_log (by norm_num) hx33)
    have hz_gt : 2350 < 6 * x * (Real.log x) ^ 2 := by nlinarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hloglogz_lt : Real.log (Real.log (6 * x * (Real.log x) ^ 2)) < 235 / 100 := by
    rw [← Real.log_exp (235 / 100)]
    exact Real.log_lt_log (by linarith) (hlogz_lt.trans_le hexp235_ge)
  linarith

private lemma bad_cp_card_mul_m_le {n m : ℕ} (hn1 : 1 ≤ n) (hm_pos : 0 < m)
    {z : ℝ} (hz1 : 1 ≤ z) (hz_gt_x : (n : ℝ) / (m : ℝ) < z) :
    (((Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z) ∧
          coprimeIntervalLB n (2 * i + 1) < n - m)).card : ℝ) * (m : ℝ) ≤
      2 * (1 / 2 : ℝ) * (1 + 2 / ((⌊z⌋₊ + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 *
        ∑ p ∈ (Finset.Ico (⌊z⌋₊ + 1) (2 * n / (⌊z⌋₊ + 1) + 1)).filter Nat.Prime,
          1 / (p : ℝ) ^ 2 := by
  set P := Nat.siftingPrimeProd ∅ z
  set Ubad_cp := (Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) P ∧ coprimeIntervalLB n (2 * i + 1) < n - m)
  set M_odd := Nat.siftingPrimeProd {2} z
  have hz_pos : 0 < z := by linarith
  have hm_pos_R : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hM_dvd_P : M_odd ∣ P := by
    dsimp only [M_odd, P]
    rw [Nat.siftingPrimeProd_def, Nat.siftingPrimeProd_def]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
    rw [Nat.mem_siftingPrimes_iff] at hp ⊢
    exact ⟨hp.1, hp.2.1, Finset.notMem_empty p⟩
  have hbad_comp_only : ∀ i ∈ Ubad_cp,
      Nat.Coprime (2 * i + 1) M_odd ∧ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hcopP, hlt_lb⟩
    have hcopM : Nat.Coprime (2 * i + 1) M_odd := hcopP.coprime_dvd_right hM_dvd_P
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp only [mul_zero, zero_add, coprimeIntervalLB_one] at hlt_lb
      omega
    refine ⟨hcopM, by omega, fun hpr ↦ ?_⟩
    have hnot_sift : 2 * i + 1 ∉ Nat.siftingPrimes ∅ z := fun hm ↦ by
      have hdvd := (Nat.dvd_siftingPrimeProd_iff_of_prime hpr).mpr hm
      have h1 : 2 * i + 1 ∣ Nat.gcd (2 * i + 1) P := Nat.dvd_gcd dvd_rfl hdvd
      rw [hcopP.gcd_eq_one] at h1
      exact hpr.not_dvd_one h1
    have hgt_z : z < ((2 * i + 1 : ℕ) : ℝ) := by
      by_contra hle
      exact hnot_sift ((Nat.mem_siftingPrimes_iff_le hz_pos.le).mpr
        ⟨hpr, Finset.notMem_empty _, by linarith⟩)
    have hgt_xm : (n : ℝ) / (m : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := hz_gt_x.trans hgt_z
    have hmul_nat : n < (2 * i + 1) * m := by
      exact_mod_cast (div_lt_iff₀ hm_pos_R).mp hgt_xm
    have hceil_le : Nat.primeCeilSum n (2 * i + 1) ≤ m := by
      rw [Nat.primeCeilSum_prime n hpr]
      have hlt : n + (2 * i + 1) - 1 < (m + 1) * (2 * i + 1) := by
        rw [Nat.mul_comm (m + 1), Nat.mul_add_one]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * i + 1)).mpr hlt)
    have hlb_ge : n - m ≤ coprimeIntervalLB n (2 * i + 1) := by
      have : n - m ≤ Nat.coprimeUnionLB n (2 * i + 1) := by
        rw [Nat.coprimeUnionLB_def]; omega
      exact this.trans (Nat.coprimeUnionLB_le_coprimeIntervalLB n (2 * i + 1))
    omega
  set Ucomp := (Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) M_odd ∧ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime)
  have hUbad_sub_comp : Ubad_cp ⊆ Ucomp := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hbad_comp_only i hi⟩
  have hcomp_sum_lb : (Ubad_cp.card : ℝ) * (m : ℝ) ≤
      ∑ i ∈ Ucomp, (Nat.primeCeilSum n (2 * i + 1) : ℝ) := by
    have h1 : ∀ i ∈ Ubad_cp, m ≤ Nat.primeCeilSum n (2 * i + 1) := fun i hi ↦ by
      have hlt_lb := (Finset.mem_filter.mp hi).2.2
      have hlt_u := (Nat.coprimeUnionLB_le_coprimeIntervalLB n (2 * i + 1)).trans_lt hlt_lb
      rw [Nat.coprimeUnionLB_def] at hlt_u
      omega
    calc (Ubad_cp.card : ℝ) * (m : ℝ)
        ≤ ∑ _i ∈ Ubad_cp, (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ubad_cp, (Nat.primeCeilSum n (2 * i + 1) : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by exact_mod_cast h1 i hi
      _ ≤ ∑ i ∈ Ucomp, (Nat.primeCeilSum n (2 * i + 1) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUbad_sub_comp fun _ _ _ ↦ Nat.cast_nonneg _
  set t₀ : ℕ := ⌊z⌋₊ + 1
  have ht₀_ge : 2 ≤ t₀ := by
    have hfl1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by norm_num; exact hz1)
    dsimp [t₀]; omega
  have ht₀_spec : ∀ t ≥ 2, Nat.Coprime t (2 * M_odd) → t₀ ≤ t := by
    intro t ht hcop
    set q := t.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ t := Nat.minFac_dvd t
    have hq_cop : Nat.Coprime q (2 * M_odd) := hcop.coprime_dvd_left hq_dvd
    have hq_ne2 : q ≠ 2 := fun heq ↦ hq_pr.not_dvd_one <| by
      have : q ∣ Nat.gcd q (2 * M_odd) := Nat.dvd_gcd dvd_rfl ⟨M_odd, by rw [heq]⟩
      rwa [hq_cop.gcd_eq_one] at this
    have hq_not_mem : q ∉ Nat.siftingPrimes {2} z := fun hm ↦ hq_pr.not_dvd_one <| by
      have hdvd : q ∣ M_odd := (Nat.dvd_siftingPrimeProd_iff_of_prime hq_pr).mpr hm
      have : q ∣ Nat.gcd q (2 * M_odd) := Nat.dvd_gcd dvd_rfl (hdvd.mul_left 2)
      rwa [hq_cop.gcd_eq_one] at this
    have hq_gt : ⌊z⌋₊ < q := by
      by_contra hle
      exact hq_not_mem (Nat.mem_siftingPrimes_iff.mpr
        ⟨Nat.lt_succ_of_le (by omega), hq_pr, by simp [hq_ne2]⟩)
    exact (Nat.succ_le_of_lt hq_gt).trans (Nat.minFac_le (by omega))
  have halpha : ∀ K ≥ 1,
      (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M_odd))).card : ℝ) ≤
        (1 / 2 : ℝ) * (K : ℝ) := by
    intro K _
    have hodd_sub : (Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M_odd)) ⊆
        (Finset.Icc 2 K).filter Odd := fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨ht_icc, hcop⟩
      refine Finset.mem_filter.mpr ⟨ht_icc, ?_⟩
      by_contra heven
      rw [Nat.not_odd_iff_even] at heven
      rcases heven with ⟨q, hq⟩
      have : 2 ∣ Nat.gcd t (2 * M_odd) := Nat.dvd_gcd ⟨q, by omega⟩ ⟨M_odd, rfl⟩
      rw [hcop.gcd_eq_one] at this
      omega
    have hinj : ((Finset.Icc 2 K).filter Odd).card ≤ K / 2 := by
      rw [← Finset.card_range (K / 2)]
      refine Finset.card_le_card_of_injOn (fun t ↦ (t - 3) / 2) ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨ht_icc, hodd⟩
        rcases Finset.mem_Icc.mp ht_icc with ⟨ht2, htK⟩
        rcases hodd with ⟨j, rfl⟩
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        rw [show 2 * j + 1 - 3 = 2 * (j - 1) by omega, Nat.mul_div_right _ (by decide)]
        omega
      · intro a ha b hb hab
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2 with ⟨ja, rfl⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 with ⟨jb, rfl⟩
        have ha2 : 2 ≤ 2 * ja + 1 := (Finset.mem_Icc.mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
        have hb2 : 2 ≤ 2 * jb + 1 := (Finset.mem_Icc.mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
        dsimp only at hab
        omega
    have hnat : ((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M_odd))).card ≤ K / 2 :=
      (Finset.card_le_card hodd_sub).trans hinj
    have hcast : (((Finset.Icc 2 K).filter
        (fun t ↦ Nat.Coprime t (2 * M_odd))).card : ℝ) ≤ ((K / 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have hdiv : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self K 2
    linarith
  have hmom := (Nat.sum_primeCeilSum_composite_coprime_le (n := n) (M := M_odd) (t₀ := t₀)
    (α := 1 / 2) hn1 ht₀_ge (by norm_num) ht₀_spec halpha).2
  exact hcomp_sum_lb.trans hmom

private lemma card_bad_cp_le {n m : ℕ} (hn1 : 1 ≤ n) (hm_pos : 0 < m)
    {z : ℝ} (hz2350 : 2350 < z) (hz_eq : z = 6 * ((n : ℝ) / (m : ℝ)) *
      (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)
    (hlogx_gt : (34657 / 10000 : ℝ) < Real.log ((n : ℝ) / (m : ℝ)))
    (hz_gt_x : (n : ℝ) / (m : ℝ) < z) :
    (((Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z) ∧
          coprimeIntervalLB n (2 * i + 1) < n - m)).card : ℝ) ≤
      (80 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := by
  set x : ℝ := (n : ℝ) / (m : ℝ)
  set Ubad_cp := (Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z) ∧
      coprimeIntervalLB n (2 * i + 1) < n - m)
  set t₀ : ℕ := ⌊z⌋₊ + 1
  have hn_pos_R : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm_pos_R : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hz_pos : 0 < z := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogz_gt7 : 7 < Real.log z := by
    have he1_lt : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2e7 : (Real.exp 1) ^ 7 < 2350 := by
      have h1 : (Real.exp 1) ^ 7 ≤ (272 / 100 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1_lt 7
      linarith [h1, (by norm_num : (272 / 100 : ℝ) ^ 7 < 2350)]
    rw [← Real.exp_natCast_mul] at h2e7; norm_num at h2e7
    rw [← Real.log_exp 7]
    exact Real.log_lt_log (Real.exp_pos 7) (h2e7.trans hz2350)
  have hlogz_pos : 0 < Real.log z := by linarith
  have hinv_sq_tsum :
      ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2 ≤
        4 * Real.log 4 / (z * Real.log z) := by
    have hsum_le_tsum :
        ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2 ≤
          ∑' p : ℕ, if p.Prime ∧ z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
      have heq : ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2 =
          ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime,
            if p.Prime ∧ z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
        have hp_t0 : t₀ ≤ p := (Finset.mem_Ico.mp hp_ico).1
        have hp_z : z < (p : ℝ) := by
          have : (⌊z⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_t0
          linarith [Nat.lt_floor_add_one z]
        simp only [hp_pr, hp_z, and_self, ↓reduceIte]
      rw [heq]
      exact (EulerProduct.summable_prime_gt_one_div_sq z).sum_le_tsum _
        fun p _ ↦ by split_ifs <;> positivity
    exact hsum_le_tsum.trans (EulerProduct.tsum_prime_gt_one_div_sq_le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < z))
  have ht0_le : 1 + 2 / (t₀ : ℝ) ≤ (2352 / 2350 : ℝ) := by
    have ht0_2350 : 2350 ≤ t₀ := by
      have hK : 2350 ≤ ⌊z⌋₊ := Nat.le_floor (by norm_num; linarith)
      dsimp [t₀]; omega
    have ht0_R : (2350 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht0_2350
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) ht0_R
    linarith
  have hlog4_eq : 4 * Real.log 4 = 8 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hmom := bad_cp_card_mul_m_le hn1 hm_pos (by linarith) hz_gt_x
  have hcomp_le : (Ubad_cp.card : ℝ) * (m : ℝ) ≤
      (2352 / 2350 : ℝ) * (n : ℝ) ^ 2 * (8 * Real.log 2 / (z * Real.log z)) := by
    have h1 : 2 * (1 / 2 : ℝ) * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 *
        (∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤
        (2352 / 2350 : ℝ) * (n : ℝ) ^ 2 * (4 * Real.log 4 / (z * Real.log z)) := by
      have hfac1 : 2 * (1 / 2 : ℝ) * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 ≤
          (2352 / 2350 : ℝ) * (n : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
        nlinarith
      exact mul_le_mul hfac1 hinv_sq_tsum
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [hlog4_eq] at h1
    exact hmom.trans h1
  have hid : (2352 / 2350 : ℝ) * (n : ℝ) ^ 2 * (8 * Real.log 2 / (z * Real.log z)) / (m : ℝ) =
      (2352 / 2350 : ℝ) * (8 * Real.log 2) / (6 * (Real.log x) ^ 2 * Real.log z) * (n : ℝ) := by
    rw [hz_eq]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos_R.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos_R.ne'
    have hlx_ne : Real.log ((n : ℝ) / (m : ℝ)) ≠ 0 := hlogx_pos.ne'
    have hlz_ne : Real.log (6 * ((n : ℝ) / (m : ℝ)) * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2) ≠ 0 := by
      rw [← hz_eq]; exact hlogz_pos.ne'
    dsimp only [x]
    field_simp
  have hbad_cp_bound : (Ubad_cp.card : ℝ) ≤
      (2352 / 2350 : ℝ) * (8 * Real.log 2) / (6 * (Real.log x) ^ 2 * Real.log z) * (n : ℝ) := by
    rw [← hid]
    exact (le_div_iff₀ hm_pos_R).mpr hcomp_le
  have hlog2_ub : Real.log 2 < (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogx_sq : (34657 / 10000 : ℝ) ^ 2 < (Real.log x) ^ 2 :=
    pow_lt_pow_left₀ hlogx_gt (by norm_num) (by norm_num)
  have hden_ge : 6 * (34657 / 10000 : ℝ) ^ 2 * Real.log z ≤
      6 * (Real.log x) ^ 2 * Real.log z := by nlinarith
  have hfrac_le : (2352 / 2350 : ℝ) * (8 * Real.log 2) / (6 * (Real.log x) ^ 2 * Real.log z) ≤
      (80 / 1000 : ℝ) / Real.log z := by
    rw [div_le_div_iff₀ (by positivity) hlogz_pos]
    nlinarith
  calc (Ubad_cp.card : ℝ)
      ≤ (2352 / 2350 : ℝ) * (8 * Real.log 2) / (6 * (Real.log x) ^ 2 * Real.log z) * (n : ℝ) :=
        hbad_cp_bound
    _ ≤ ((80 / 1000 : ℝ) / Real.log z) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac_le hn_pos_R.le
    _ = (80 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := by ring

private lemma asymptotic_rem_small_L0_le {n : ℕ} {L x z : ℝ}
    (hL56 : 56 < L) (hL_eq : L = Real.log (2 * (n : ℝ)))
    (hx_pos : 0 < x) (hx_lt_L : x < L / (165 / 100))
    (hz_eq : z = 6 * x * (Real.log x) ^ 2)
    (hlogx_gt : (34657 / 10000 : ℝ) < Real.log x) :
    512 * (z + 1) ^ 5 ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
  have he1_gt : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog1024 : Real.log 512 + Real.log 2000 < 14 := by
    have hexp2 : (738 / 100 : ℝ) ≤ Real.exp 2 := by
      have h1 : (738 / 100 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 2 := by norm_num
      have h2 : (271828 / 100000 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) he1_gt 2
      rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h2
      exact h1.trans h2
    have hpow_1024 : (1024000 : ℝ) < Real.exp 14 := by
      have hnum : (1024000 : ℝ) < (738 / 100 : ℝ) ^ 7 := by norm_num
      have hep : (738 / 100 : ℝ) ^ 7 ≤ (Real.exp 2) ^ 7 :=
        pow_le_pow_left₀ (by norm_num) hexp2 7
      rw [← Real.exp_natCast_mul, show ((7 : ℕ) : ℝ) * 2 = 14 by norm_num] at hep
      exact hnum.trans_le hep
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_exp 14]
    exact Real.log_lt_log (by norm_num) (by norm_num; exact hpow_1024)
  set t : ℝ := L / (165 / 100)
  have ht_gt : (3393 / 100 : ℝ) < t := by dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hl2_ub : Real.log 2 < (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog34_lt : Real.log 34 < (3529 / 1000 : ℝ) := by
    have h34 : Real.log 34 = 5 * Real.log 2 + Real.log (34 / 32) := by
      rw [show (5 : ℝ) * Real.log 2 = ((5 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
        ← Real.log_mul (by positivity) (by norm_num)]
      norm_num
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 34 / 32)
    linarith
  have hlog_t_sub34 : Real.log t - Real.log 34 ≤ t / 34 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos ht_pos (by norm_num : (0 : ℝ) < 34))
    rwa [Real.log_div ht_pos.ne' (by norm_num)] at h1
  have hlog_t_ub : Real.log t ≤ (2529 / 1000 : ℝ) + t / 34 := by
    linarith
  have hlog34_gt : (3524 / 1000 : ℝ) < Real.log 34 := by
    have h2gt : (69314 / 100000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h34 : Real.log 34 = 5 * Real.log 2 - Real.log (32 / 34) := by
      rw [show (5 : ℝ) * Real.log 2 = ((5 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
        ← Real.log_div (by positivity) (by norm_num)]
      norm_num
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 34)
    linarith
  have hlogt_pos : 0 < Real.log t := by
    have hlt : Real.log 33 < Real.log t := Real.log_lt_log (by norm_num) (by linarith)
    linarith [log_thirtyThree_gt]
  have hloglog34_lt : Real.log (Real.log 34) < (1299 / 1000 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos
      (_root_.div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 34)) (Real.exp_pos 1))
    rw [Real.log_div (Real.log_pos (by norm_num)).ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have hdiv : Real.log 34 / Real.exp 1 ≤ (3529 / 1000 : ℝ) / (271828 / 100000 : ℝ) :=
      div_le_div₀ (by positivity) hlog34_lt.le (by norm_num) he1_gt
    linarith
  have hloglog_t_ub : Real.log (Real.log t) ≤ (1016 / 1000 : ℝ) + t / 119 := by
    by_cases hsign : 0 ≤ Real.log t - Real.log 34
    · have hne34 : Real.log 34 ≠ 0 := by linarith
      have h1 :=
        Real.log_le_sub_one_of_pos (_root_.div_pos hlogt_pos (by linarith : 0 < Real.log 34))
      rw [Real.log_div hlogt_pos.ne' hne34] at h1
      have hdiv : (Real.log t - Real.log 34) / Real.log 34 ≤ (t / 34 - 1) / (3524 / 1000) :=
        div_le_div₀ (by linarith) hlog_t_sub34 (by norm_num) (by linarith)
      rw [sub_div, div_self hne34] at hdiv
      linarith
    · have hlt_ll : Real.log (Real.log t) ≤ Real.log (Real.log 34) :=
        Real.log_le_log hlogt_pos (by linarith)
      linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_lt_t : Real.log x < Real.log t := Real.log_lt_log hx_pos hx_lt_L
  have hz1_lt : z + 1 < (601 / 100 : ℝ) * t * (Real.log t) ^ 2 := by
    have hsq : (Real.log x) ^ 2 < (Real.log t) ^ 2 :=
      pow_lt_pow_left₀ hlogx_lt_t hlogx_pos.le (by norm_num)
    have hz_lt_t : z < 6 * t * (Real.log t) ^ 2 := by rw [hz_eq]; nlinarith
    have h1_lt : 1 < (1 / 100 : ℝ) * t * (Real.log t) ^ 2 := by nlinarith
    linarith
  have hz_pos : 0 < z := by rw [hz_eq]; positivity
  have hlogz1_ub : Real.log (z + 1) ≤ (637 / 100 : ℝ) + (47 / 1000 : ℝ) * t := by
    have h1 := Real.log_lt_log (by linarith) hz1_lt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h601 : Real.log (601 / 100 : ℝ) < (180 / 100 : ℝ) := by
      have hl3 : Real.log 3 ≤ (1099 / 1000 : ℝ) := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5)
          (by norm_num : (3 : ℝ) ^ 5 ≤ 2 ^ 8 * (243 / 256))
        rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
        have hd := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 243 / 256)
        norm_num at h
        linarith
      have h601_eq : Real.log (601 / 100 : ℝ) =
          Real.log 2 + Real.log 3 + Real.log (601 / 600) := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 601 / 600)
      linarith
    linarith
  have hlog_lhs : Real.log (512 * (z + 1) ^ 5) + Real.log 2000 < L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hLeq : L = (165 / 100 : ℝ) * t := by dsimp [t]; ring
    norm_num
    linarith
  have hexp_rem := Real.exp_lt_exp.mpr hlog_lhs
  have hn_pos_R : (0 : ℝ) < n := by
    by_contra! hle
    have : L ≤ 0 := by rw [hL_eq]; exact Real.log_nonpos (by linarith) (by linarith)
    linarith
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num),
    hL_eq, Real.exp_log (by positivity)] at hexp_rem
  linarith

private lemma asymptotic_rem_large_L0_le {n k : ℕ} {L x z L₀ : ℝ}
    (hL_eq : L = Real.log (2 * (n : ℝ)))
    (hx_pos : 0 < x) (hx200 : 200 < x) (hx_lt_L : x < L / (165 / 100))
    (hz2350 : 2350 < z) (hz_eq : z = 6 * x * (Real.log x) ^ 2)
    (hlogz_pos : 0 < Real.log z)
    (hL₀_eq : L₀ = Real.log (Real.log z) - 4 / 5)
    (hk_lt_L0 : (k : ℝ) < 5 * L₀ + 3) :
    512 * (z + 1) ^ k ≤ (1 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := by
  have he1_gt : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl2_ub : Real.log 2 < (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_ub : Real.log 3 ≤ (1099 / 1000 : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5)
      (by norm_num : (3 : ℝ) ^ 5 ≤ 2 ^ 8 * (243 / 256))
    rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    have hd := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 243 / 256)
    linarith
  have hz_pos : 0 < z := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set t : ℝ := L / (165 / 100)
  have ht_gt : 200 < t := hx200.trans hx_lt_L
  set w : ℝ := Real.sqrt (Real.sqrt t)
  have hw4 : w ^ 4 = t := by
    have ht_nn : 0 ≤ t := by linarith
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (Real.sqrt t) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg t)]
      _ = t := Real.sq_sqrt ht_nn
  have hw_gt375 : (375 / 100 : ℝ) < w := by
    refine (pow_lt_pow_iff_left₀ (by norm_num) (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)).mp ?_
    rw [hw4]
    linarith [(by norm_num : (375 / 100 : ℝ) ^ 4 < 200)]
  have hw_pos : 0 < w := by linarith
  have hlog_w_le : Real.log w ≤ w / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (_root_.div_pos hw_pos (Real.exp_pos 1))
    rw [Real.log_div hw_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hlog_w_ub : Real.log w ≤ (368 / 1000 : ℝ) * w := by
    have h1 : w / Real.exp 1 ≤ w / (271828 / 100000 : ℝ) :=
      div_le_div_of_nonneg_left hw_pos.le (by norm_num) he1_gt
    have h2 : w / (271828 / 100000 : ℝ) ≤ (368 / 1000 : ℝ) * w := by linarith
    linarith
  have hlogx_ub_w : Real.log x < (1472 / 1000 : ℝ) * w := by
    have hlog_t : Real.log t = 4 * Real.log w := by
      rw [← hw4, Real.log_pow]; push_cast; ring
    have hlt := Real.log_lt_log hx_pos hx_lt_L
    change Real.log x < Real.log t at hlt
    linarith
  have hz_ub_w : z < (131 / 10 : ℝ) * w ^ 6 := by
    have hsq : (Real.log x) ^ 2 < ((1472 / 1000 : ℝ) * w) ^ 2 :=
      pow_lt_pow_left₀ hlogx_ub_w hlogx_pos.le (by norm_num)
    have hx_w4 : x < w ^ 4 := hw4.symm ▸ hx_lt_L
    have heval : 6 * w ^ 4 * ((1472 / 1000 : ℝ) * w) ^ 2 < (131 / 10 : ℝ) * w ^ 6 := by
      have : (0 : ℝ) < w ^ 6 := pow_pos hw_pos 6
      nlinarith
    have hz1 : z < 6 * w ^ 4 * ((1472 / 1000 : ℝ) * w) ^ 2 := by
      rw [hz_eq]
      exact mul_lt_mul (mul_lt_mul_of_pos_left hx_w4 (by norm_num)) hsq.le
        (by positivity) (by positivity)
    exact hz1.trans heval
  have hlog131 : Real.log (131 / 10 : ℝ) < (260 / 100 : ℝ) := by
    have h1 : Real.log (131 / 10 : ℝ) = 4 * Real.log 2 + Real.log (131 / 160) := by
      rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
        ← Real.log_mul (by positivity) (by norm_num)]
      norm_num
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 131 / 160)
    linarith
  have hlogz_ub_w : Real.log z < (291 / 100 : ℝ) * w := by
    have h1 := Real.log_lt_log hz_pos hz_ub_w
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    linarith
  have hlogz1_ub_w : Real.log (z + 1) < (292 / 100 : ℝ) * w := by
    have h1 : Real.log (z + 1) - Real.log z = Real.log ((z + 1) / z) :=
      (Real.log_div (by linarith) hz_pos.ne').symm
    have h2 := Real.log_le_sub_one_of_pos (_root_.div_pos (by linarith : 0 < z + 1) hz_pos)
    have h3 : (z + 1) / z - 1 = 1 / z := by field_simp; ring
    have h4 : 1 / z ≤ 1 / 2350 := one_div_le_one_div_of_le (by norm_num) hz2350.le
    linarith
  have hlog291 : Real.log (291 / 100 : ℝ) < (107 / 100 : ℝ) := by
    have h1 : Real.log (291 / 100 : ℝ) = Real.log 3 + Real.log (291 / 300) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 291 / 300)
    linarith
  have hloglogz_ub_w : Real.log (Real.log z) < (107 / 100 : ℝ) + (368 / 1000 : ℝ) * w := by
    have h1 := Real.log_lt_log hlogz_pos hlogz_ub_w
    rw [Real.log_mul (by norm_num) hw_pos.ne'] at h1
    linarith
  have hk_ub_w : (k : ℝ) < 3 * w := by linarith
  have hk_logz1 : (k : ℝ) * Real.log (z + 1) < (88 / 10 : ℝ) * w ^ 2 := by
    have hlogz1_pos : 0 < Real.log (z + 1) := Real.log_pos (by linarith)
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul := mul_le_mul hk_ub_w.le hlogz1_ub_w.le hlogz1_pos.le (by positivity)
    nlinarith
  have hlog1024 : Real.log 512 + Real.log 2000 < 14 := by
    have hexp2 : (738 / 100 : ℝ) ≤ Real.exp 2 := by
      have h1 : (738 / 100 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 2 := by norm_num
      have h2 : (271828 / 100000 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) he1_gt 2
      rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h2
      exact h1.trans h2
    have hpow_1024 : (1024000 : ℝ) < Real.exp 14 := by
      have hnum : (1024000 : ℝ) < (738 / 100 : ℝ) ^ 7 := by norm_num
      have hep : (738 / 100 : ℝ) ^ 7 ≤ (Real.exp 2) ^ 7 :=
        pow_le_pow_left₀ (by norm_num) hexp2 7
      rw [← Real.exp_natCast_mul, show ((7 : ℕ) : ℝ) * 2 = 14 by norm_num] at hep
      exact hnum.trans_le hep
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_exp 14]
    exact Real.log_lt_log (by norm_num) (by norm_num; exact hpow_1024)
  have hlog_lhs : Real.log (512 * (z + 1) ^ k) + Real.log (Real.log z) + Real.log 2000 < L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hLeq : L = (165 / 100 : ℝ) * w ^ 4 := by dsimp [t] at hw4; linarith
    have hw2 : (1406 / 100 : ℝ) < w ^ 2 := by nlinarith
    nlinarith
  have hexp_rem := Real.exp_lt_exp.mpr hlog_lhs
  have hn_pos_R : (0 : ℝ) < n := by
    by_contra! hle
    have : L ≤ 0 := by rw [hL_eq]; exact Real.log_nonpos (by linarith) (by linarith)
    have ht_le : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (by norm_num)
    linarith
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hlogz_pos,
    Real.exp_log (by norm_num), hL_eq, Real.exp_log (by positivity)] at hexp_rem
  rw [mul_div_assoc', le_div_iff₀ hlogz_pos]
  linarith

private lemma asymptotic_bracket_large_L0_ge {k : ℕ} {z L₀ : ℝ}
    (hlogz_pos : 0 < Real.log z) (hL₀_eq : L₀ = Real.log (Real.log z) - 4 / 5)
    (hL0_gt155 : (155 / 100 : ℝ) < L₀) (hk1_ge : 5 * L₀ + 2 ≤ ((k + 1 : ℕ) : ℝ)) :
    (199 / 100 : ℝ) / Real.log z ≤
      Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hlog3_gt : (1097 / 1000 : ℝ) ≤ Real.log 3 := by
    have hl2 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 19)
      (by norm_num : (2 : ℝ) ^ 19 ≤ 3 ^ 12)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have hL0_pos : 0 < L₀ := by linarith
  have htail_exp2 : 2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
      (2 / 9 : ℝ) * Real.exp (-2 * L₀) := by
    have hpow_fac := Real.pow_div_factorial_le_exp (3 * L₀) (by positivity) (k + 1)
    rw [mul_pow] at hpow_fac
    have h3k : (0 : ℝ) < 3 ^ (k + 1) := by positivity
    have h1 : L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        Real.exp (3 * L₀) / 3 ^ (k + 1) := by
      rw [le_div_iff₀ h3k]
      calc L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) * 3 ^ (k + 1)
          = 3 ^ (k + 1) * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) := by ring
        _ ≤ Real.exp (3 * L₀) := hpow_fac
    have h3_lb : Real.exp ((5 * Real.log 3) * L₀ + 2 * Real.log 3) ≤ 3 ^ (k + 1) := by
      have harg : (5 * L₀ + 2) * Real.log 3 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hk1_ge (Real.log_nonneg (by norm_num))
      have heq1 : (5 * Real.log 3) * L₀ + 2 * Real.log 3 = (5 * L₀ + 2) * Real.log 3 := by ring
      rw [heq1]
      calc Real.exp ((5 * L₀ + 2) * Real.log 3)
          ≤ Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 3) := Real.exp_le_exp.mpr harg
        _ = 3 ^ (k + 1) := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
    have h3_lb2 : 9 * Real.exp (5 * L₀) ≤ 3 ^ (k + 1) := by
      have h9 : Real.exp (2 * Real.log 3) = 9 := by
        rw [show (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by norm_num)]
        norm_num
      have h5 : Real.exp (5 * L₀) ≤ Real.exp ((5 * Real.log 3) * L₀) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc 9 * Real.exp (5 * L₀)
          = Real.exp (2 * Real.log 3) * Real.exp (5 * L₀) := by rw [h9]
        _ ≤ Real.exp (2 * Real.log 3) * Real.exp ((5 * Real.log 3) * L₀) :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = Real.exp ((5 * Real.log 3) * L₀ + 2 * Real.log 3) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ 3 ^ (k + 1) := h3_lb
    have hdiv_le : Real.exp (3 * L₀) / 3 ^ (k + 1) ≤
        Real.exp (3 * L₀) / (9 * Real.exp (5 * L₀)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h3_lb2
    have heq_exp : Real.exp (3 * L₀) / (9 * Real.exp (5 * L₀)) =
        (1 / 9 : ℝ) * Real.exp (-2 * L₀) := by
      rw [show (-2 * L₀ : ℝ) = 3 * L₀ - 5 * L₀ by ring, Real.exp_sub]
      ring
    have h12 : L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ (1 / 9 : ℝ) * Real.exp (-2 * L₀) :=
      h1.trans (hdiv_le.trans_eq heq_exp)
    rw [mul_div_assoc]
    linarith [h12]
  have hexp_L0 : Real.exp (-L₀) = Real.exp (4 / 5) / Real.log z := by
    rw [hL₀_eq, show -(Real.log (Real.log z) - 4 / 5) = 4 / 5 - Real.log (Real.log z) by ring,
      Real.exp_sub, Real.exp_log hlogz_pos]
  have hexp45 : (2225 / 1000 : ℝ) ≤ Real.exp (4 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h
    linarith
  have hexp_n128 : (964 / 1000 : ℝ) ≤ Real.exp (-1 / 28) := by
    linarith [Real.add_one_le_exp (-(1 / 28 : ℝ))]
  have hexp_n155 : Real.exp (-L₀) ≤ (213 / 1000 : ℝ) := by
    have h1 : Real.exp (-L₀) ≤ Real.exp (-(155 / 100 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 155 / 100) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    norm_num at hsum
    have h3 : Real.exp (-(155 / 100 : ℝ)) ≤ (213 / 1000 : ℝ) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    exact h1.trans h3
  have hfac_split : Real.exp (-L₀ - 1 / 28) - (2 / 9 : ℝ) * Real.exp (-2 * L₀) =
      Real.exp (-L₀) * (Real.exp (-1 / 28) - (2 / 9 : ℝ) * Real.exp (-L₀)) := by
    rw [show (-L₀ - 1 / 28 : ℝ) = -L₀ + -(1 / 28) by ring, Real.exp_add,
      show (-2 * L₀ : ℝ) = -L₀ + -L₀ by ring, Real.exp_add]
    ring
  have h91 : (91 / 100 : ℝ) ≤ Real.exp (-1 / 28) - (2 / 9 : ℝ) * Real.exp (-L₀) := by linarith
  have hmul := mul_le_mul hexp45 h91 (by norm_num) (by positivity)
  calc (199 / 100 : ℝ) / Real.log z
      ≤ (Real.exp (4 / 5) * (Real.exp (-1 / 28) - (2 / 9 : ℝ) * Real.exp (-L₀))) /
          Real.log z := div_le_div_of_nonneg_right (by linarith) hlogz_pos.le
    _ = Real.exp (-L₀) * (Real.exp (-1 / 28) - (2 / 9 : ℝ) * Real.exp (-L₀)) := by
        rw [hexp_L0]; ring
    _ = Real.exp (-L₀ - 1 / 28) - (2 / 9 : ℝ) * Real.exp (-2 * L₀) := hfac_split.symm
    _ ≤ Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) := by linarith

private lemma asymptotic_m_bound_logz_le {n m : ℕ} {L x z : ℝ}
    (hn_pos_R : (0 : ℝ) < n) (hm_pos_R : (0 : ℝ) < m)
    (hL56 : 56 < L) (hL_eq : L = Real.log (2 * (n : ℝ)))
    (hx_eq : x = (n : ℝ) / (m : ℝ)) (hx200 : 200 < x) (hx_lt_L : x < L)
    (hz_eq : z = 6 * x * (Real.log x) ^ 2) (hlogz_pos : 0 < Real.log z) :
    (m : ℝ) + 1 ≤ (95 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := by
  have hl2 : Real.log 2 < (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_ub : Real.log 3 ≤ (1099 / 1000 : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5)
      (by norm_num : (3 : ℝ) ^ 5 ≤ 2 ^ 8 * (243 / 256))
    rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    have hd := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 243 / 256)
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_tan : Real.log x ≤ (530 / 100 : ℝ) + (x / 200 - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (_root_.div_pos (by linarith : 0 < x) (by norm_num : (0 : ℝ) < 200))
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h5 : Real.log 5 ≤ (7 / 3 : ℝ) * Real.log 2 - 1 / 128 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 5 ^ 3)
        (by norm_num : (5 : ℝ) ^ 3 ≤ 2 ^ 7 * (125 / 128))
      rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
      have hd := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
      norm_num at h
      linarith
    have h200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    linarith
  have hlogz_ub_x : Real.log z ≤ (90 / 1000 : ℝ) * x := by
    have h6 : Real.log 6 < (180 / 100 : ℝ) := by
      have h6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    have hll : Real.log (Real.log x) ≤ Real.log x := by
      have h1 := Real.log_le_sub_one_of_pos hlogx_pos; linarith
    have hzeq : Real.log z = Real.log 6 + Real.log x + 2 * Real.log (Real.log x) := by
      rw [hz_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by linarith), Real.log_pow]
      ring
    linarith
  have hm_le_x : (m : ℝ) ≤ (90 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := by
    rw [mul_div_assoc', le_div_iff₀ hlogz_pos]
    have hmul := mul_le_mul_of_nonneg_left hlogz_ub_x hm_pos_R.le
    have hx_m : (m : ℝ) * x = (n : ℝ) := by rw [hx_eq]; field_simp
    linarith
  have h1_le : (1 : ℝ) ≤ (5 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := by
    have hexp_L : Real.exp L = 2 * (n : ℝ) := by rw [hL_eq, Real.exp_log (by positivity)]
    have hlogz_lt_3L : Real.log z < 3 * L + 2 := by
      have h6 : Real.log 6 < 2 := by
        have h6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        linarith
      have hlogx_le : Real.log x ≤ L := by
        have hL_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        have hlt := Real.log_le_log (by linarith) (hx_lt_L.le.trans hL_exp)
        rwa [Real.log_exp] at hlt
      have hll : Real.log (Real.log x) ≤ Real.log x := by
        have h1 := Real.log_le_sub_one_of_pos hlogx_pos; linarith
      rw [hz_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by linarith), Real.log_pow]
      push_cast
      linarith
    have h2n_ge : 200 * (3 * L + 2) ≤ (n : ℝ) := by
      have hL4 : L ^ 4 / 24 ≤ Real.exp L := by
        have h4 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ L) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h4
        norm_num at h4
        have hnn : 0 ≤ 1 + L + L ^ 2 / 2 + L ^ 3 / 6 := by positivity
        linarith
      have hL3 : (56 : ℝ) ^ 3 * L ≤ L ^ 4 := by
        have h1 : (56 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
        nlinarith
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hlogz_pos]
    linarith
  linarith

private lemma le_card_filter_coprimeIntervalLB_asymptotic {n m : ℕ}
    (hL56 : (56 : ℝ) < Real.log (2 * (n : ℝ)))
    (hm_lo : (165 / 100 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ)) < (m : ℝ))
    (hm_hi : m < n / 33) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  set L : ℝ := Real.log (2 * (n : ℝ))
  have hn_pos_R : (0 : ℝ) < n := by
    by_contra hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    subst hn0
    simp [L] at hL56
    linarith
  have hn1 : 1 ≤ n := by exact_mod_cast hn_pos_R
  have hL_pos : 0 < L := by linarith
  have hm_pos_R : (0 : ℝ) < m := lt_trans (by positivity) hm_lo
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_R
  set x : ℝ := (n : ℝ) / (m : ℝ)
  have hx33 : 33 < x := by
    have hm_nat : 33 * (m + 1) ≤ n := by
      have : m + 1 ≤ n / 33 := by omega
      exact (Nat.mul_le_mul_left 33 this).trans (Nat.mul_div_le n 33)
    have hmR : (33 : ℝ) * m + 33 ≤ n := by exact_mod_cast hm_nat
    rw [lt_div_iff₀ hm_pos_R]
    linarith
  have hx_lt_L : x < L / (165 / 100) := by
    dsimp [x]
    rw [div_lt_div_iff₀ hm_pos_R (by norm_num : (0 : ℝ) < 165 / 100)]
    have := (div_lt_iff₀ hL_pos).mp hm_lo
    linarith
  have hlogx_gt : (34657 / 10000 : ℝ) < Real.log x :=
    log_thirtyThree_gt.trans (Real.log_lt_log (by norm_num) hx33)
  have hlogx_pos : 0 < Real.log x := by linarith
  set z : ℝ := 6 * x * (Real.log x) ^ 2
  have hz2350 : 2350 < z := by
    have hsq : (34657 / 10000 : ℝ) ^ 2 < (Real.log x) ^ 2 :=
      pow_lt_pow_left₀ hlogx_gt (by norm_num) (by norm_num)
    dsimp [z]; nlinarith
  have hz_gt_x : x < z := by
    have hsq : 1 < 6 * (Real.log x) ^ 2 := by nlinarith
    dsimp [z]; nlinarith
  have hlogz_gt7 : 7 < Real.log z := by
    have he1_lt : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2e7 : (Real.exp 1) ^ 7 < 2350 := by
      have h1 : (Real.exp 1) ^ 7 ≤ (272 / 100 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1_lt 7
      linarith [h1, (by norm_num : (272 / 100 : ℝ) ^ 7 < 2350)]
    rw [← Real.exp_natCast_mul] at h2e7; norm_num at h2e7
    rw [← Real.log_exp 7]
    exact Real.log_lt_log (Real.exp_pos 7) (h2e7.trans hz2350)
  have hlogz_pos : 0 < Real.log z := by linarith
  set L₀ : ℝ := Real.log (Real.log z) - 4 / 5
  have hL₀_gt : 11 / 10 < L₀ := by
    have he1_lt : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 < 74 / 10 := by
      have h1 : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1_lt 2
      rw [← Real.exp_natCast_mul] at h1; norm_num at h1
      linarith [h1, (by norm_num : (272 / 100 : ℝ) ^ 2 < (74 / 10 : ℝ))]
    have hloglog_gt : (19 / 10 : ℝ) < Real.log (Real.log z) := by
      have he2_lt7 : Real.exp (19 / 10) < 7 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) 2
        have he19 : Real.exp (19 / 10) * Real.exp (1 / 10) = Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        have h11 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
          norm_num [Finset.sum_range_succ] at hsum
          exact hsum
        nlinarith [Real.exp_pos (19 / 10)]
      rw [← Real.log_exp (19 / 10)]
      exact Real.log_lt_log (Real.exp_pos _) (he2_lt7.trans hlogz_gt7)
    dsimp [L₀]; linarith
  have hL₀_pos : 0 < L₀ := by linarith
  set r : ℕ := if L₀ ≤ 155 / 100 then 2 else Nat.ceil (5 / 2 * L₀)
  set k : ℕ := 2 * r + 1
  have hratio : L₀ / ((2 * r + 3 : ℕ) : ℝ) ≤ 1 / 2 := by
    by_cases hL0_le : L₀ ≤ 155 / 100
    · have hr : r = 2 := by simp [r, hL0_le]
      rw [hr]; norm_num; linarith
    · have hr : r = Nat.ceil (5 / 2 * L₀) := by simp [r, hL0_le]
      have hceil : 5 / 2 * L₀ ≤ (r : ℝ) := by rw [hr]; exact Nat.le_ceil _
      have hk_ge : 5 * L₀ + 3 ≤ ((2 * r + 3 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_le_iff₀ (by positivity)]; linarith
  have hsift_lb := Nat.card_filter_coprime_siftingPrimeProd_ge n r (by linarith) hL₀_pos le_rfl
    hratio
  change _ ≤ (((Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z))).card : ℝ) at hsift_lb
  set U := (Finset.range n).filter (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z))
  set Ugood := (Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))
  set Ubad_cp := (Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z) ∧
      coprimeIntervalLB n (2 * i + 1) < n - m)
  have hU_sub : U ⊆ Ugood ∪ Ubad_cp := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hir, hcop⟩
    by_cases hg : n - m ≤ coprimeIntervalLB n (2 * i + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hir, hg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hir, hcop, by omega⟩)
  have hU_card : (U.card : ℝ) ≤ (Ugood.card : ℝ) + (Ubad_cp.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
  have hbad_cp_over_logz := card_bad_cp_le hn1 hm_pos hz2350 rfl hlogx_gt hz_gt_x
  by_cases hL0_le : L₀ ≤ 155 / 100
  · have hr_eq : r = 2 := by simp [r, hL0_le]
    rw [hr_eq] at hsift_lb
    have hexp_main : (200 / 1000 : ℝ) ≤ Real.exp (-L₀ - 1 / 28) := by
      have he1_lt : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hexp_le := Real.exp_le_exp.mpr (by linarith : -(8 / 5 : ℝ) ≤ -L₀ - 1 / 28)
      have h200 : (200 / 1000 : ℝ) ≤ Real.exp (-(8 / 5 : ℝ)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 5 ≠ 0)).mp ?_
        rw [← Real.exp_natCast_mul]; norm_num
        have h1 : (Real.exp 1) ^ 8 ≤ (272 / 100 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1_lt 8
        rw [← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at h1
        exact h1.trans (by norm_num)
      exact h200.trans hexp_le
    have htail_le : 2 * L₀ ^ (2 * 2 + 2) / (((2 * 2 + 2).factorial) : ℝ) ≤ (39 / 1000 : ℝ) := by
      have hp : L₀ ^ 6 ≤ (155 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ hL₀_pos.le hL0_le 6
      norm_num [Nat.factorial]; linarith
    have hrem_le_n := asymptotic_rem_small_L0_le hL56 rfl (by linarith) hx_lt_L rfl hlogx_gt
    have hm_le_33 : (m : ℝ) + 1 ≤ (n : ℝ) / 33 := by
      have hm_nat : 33 * (m + 1) ≤ n := by
        have : m + 1 ≤ n / 33 := by omega
        exact (Nat.mul_le_mul_left 33 this).trans (Nat.mul_div_le n 33)
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by linarith : (m + 1) * 33 ≤ n)
    have hbad_le_n : (Ubad_cp.card : ℝ) ≤ (80 / 7000 : ℝ) * (n : ℝ) := by
      have hdiv_le : (n : ℝ) / Real.log z ≤ (n : ℝ) / 7 :=
        div_le_div_of_nonneg_left hn_pos_R.le (by norm_num) hlogz_gt7.le
      calc (Ubad_cp.card : ℝ) ≤ (80 / 1000 : ℝ) * ((n : ℝ) / Real.log z) := hbad_cp_over_logz
        _ ≤ (80 / 1000 : ℝ) * ((n : ℝ) / 7) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ = (80 / 7000 : ℝ) * (n : ℝ) := by ring
    have hmain_ge : (52 / 1000 : ℝ) * (n : ℝ) ≤
        2 * (n : ℝ) * (110592 / 676039 : ℝ) *
          (Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (2 * 2 + 2) / (((2 * 2 + 2).factorial) : ℝ)) := by
      have hcoeff_main : (221184 / 676039 : ℝ) * ((200 / 1000 : ℝ) - (39 / 1000 : ℝ)) ≥
          (52 / 1000 : ℝ) := by norm_num
      have hbr : (200 / 1000 : ℝ) - (39 / 1000 : ℝ) ≤
          Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (2 * 2 + 2) / (((2 * 2 + 2).factorial) : ℝ) := by
        linarith
      nlinarith
    have hm_bound_n : (m : ℝ) + 1 ≤ (31 / 1000 : ℝ) * (n : ℝ) := by linarith
    have hgood_ge : (m : ℝ) + 1 ≤ (Ugood.card : ℝ) := by linarith
    exact_mod_cast hgood_ge
  · have hr_eq : r = Nat.ceil (5 / 2 * L₀) := by simp [r, hL0_le]
    have hL0_gt155 : (155 / 100 : ℝ) < L₀ := lt_of_not_ge hL0_le
    have hx200 : 200 < x := x_gt_200_of_L0_gt hx33 hL0_gt155
    have hceil_lt : (r : ℝ) < 5 / 2 * L₀ + 1 := by
      rw [hr_eq]; exact Nat.ceil_lt_add_one (by positivity)
    have hk_lt_L0 : (k : ℝ) < 5 * L₀ + 3 := by
      have : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp [k]; push_cast; ring
      linarith
    have hr_ge : 5 / 2 * L₀ ≤ (r : ℝ) := by rw [hr_eq]; exact Nat.le_ceil _
    have hk1_ge : 5 * L₀ + 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by dsimp [k]; push_cast; ring
      linarith
    have hexp_rem_div_logz := asymptotic_rem_large_L0_le rfl (by linarith) hx200 hx_lt_L
      hz2350 rfl hlogz_pos rfl hk_lt_L0
    have hbracket_lb := asymptotic_bracket_large_L0_ge hlogz_pos rfl hL0_gt155 hk1_ge
    have hm_bound_logz := asymptotic_m_bound_logz_le hn_pos_R hm_pos_R hL56 rfl rfl hx200
      (hx_lt_L.trans (by linarith)) rfl hlogz_pos
    have hmain_ge : (65 / 100 : ℝ) * ((n : ℝ) / Real.log z) ≤
        2 * (n : ℝ) * (110592 / 676039 : ℝ) *
          (Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have hnum : (65 / 100 : ℝ) ≤ (221184 / 676039 : ℝ) * (199 / 100 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hbracket_lb
        (by positivity : 0 ≤ 2 * (n : ℝ) * (110592 / 676039 : ℝ))
      have heq1 : 2 * (n : ℝ) * (110592 / 676039 : ℝ) * ((199 / 100 : ℝ) / Real.log z) =
          ((221184 / 676039 : ℝ) * (199 / 100 : ℝ)) * ((n : ℝ) / Real.log z) := by ring
      rw [heq1] at hmul
      exact (mul_le_mul_of_nonneg_right hnum (div_nonneg hn_pos_R.le hlogz_pos.le)).trans hmul
    have hk_eq : k + 1 = 2 * r + 2 := rfl
    change 2 * (n : ℝ) * (110592 / 676039 : ℝ) *
        (Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) -
      512 * (z + 1) ^ k ≤ (U.card : ℝ) at hsift_lb
    rw [← hk_eq] at hsift_lb
    have hgood_ge : (m : ℝ) + 1 ≤ (Ugood.card : ℝ) := by linarith
    exact_mod_cast hgood_ge

/-- Unconditional degree-distribution threshold bound for `Nat.coprimeIntervalLB`: for every
`n, m : ℕ` with `m < n`, at least `m + 1` indices `0 ≤ i < n` satisfy
`n - m ≤ Nat.coprimeIntervalLB n (2 * i + 1)`. -/
theorem le_card_filter_coprimeIntervalLB {n m : ℕ} (hm_lt : m < n) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  by_cases hn300 : n < 300
  · exact le_card_filter_coprimeIntervalLB_of_lt_300 hn300 hm_lt
  · have hn300_ge : 300 ≤ n := by omega
    by_cases hm1 : m ≤ 1
    · exact le_card_filter_coprimeIntervalLB_of_prime_interval hm_lt (Or.inl hm1)
    · by_cases h2m : n ≤ 2 * m
      · exact le_card_filter_coprimeIntervalLB_of_large_m hn300_ge hm_lt h2m
      · have h2m_lt : 2 * m < n := by omega
        by_cases hn6000 : n < 6000
        · by_cases hm16 : m < n / 16
          · exact le_card_filter_coprimeIntervalLB_of_prime_interval hm_lt
              (Or.inr (Or.inl ⟨hn300_ge, hn6000, hm16⟩))
          · exact le_card_filter_coprimeIntervalLB_of_div_sixteen_le hn300_ge (by omega) h2m_lt
        · have hn6000_ge : 6000 ≤ n := by omega
          by_cases hm33 : m < n / 33
          · by_cases hlog_or : Real.log (2 * (n : ℝ)) ≤ 56 ∨
                (m : ℝ) ≤ (165 / 100 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ))
            · exact le_card_filter_coprimeIntervalLB_of_prime_interval hm_lt
                (Or.inr (Or.inr ⟨hn6000_ge, hm33, hlog_or⟩))
            · push Not at hlog_or
              exact le_card_filter_coprimeIntervalLB_asymptotic hlog_or.1 hlog_or.2 hm33
          · exact le_card_filter_coprimeIntervalLB_of_div_thirtyThree_le hn6000_ge (by omega)
              h2m_lt

end Nat

/-! ### 2. Robertson--Small Coprime Matching Theorems -/

namespace Int

/-- **Robertson--Small Shift Theorem** (`ℤ`): for every `n : ℕ` and every integer `a : ℤ`, there
exists a permutation `σ : Equiv.Perm (Fin n)` such that `2 * i + 1` and `a + σ(i)` are coprime
for all `i : Fin n`. -/
theorem exists_perm_isCoprime_odd_add (n : ℕ) (a : ℤ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (a + (σ i).val) :=
  exists_perm_isCoprime_odd_add_of_threshold (fun _ hm ↦ Nat.le_card_filter_coprimeIntervalLB hm) a

/-- **Robertson--Small Progression Theorem** (`ℤ`, Theorem 3 of Robertson--Small 2009): for
every `n : ℕ` and integers `a, b : ℤ` such that no odd prime `p ≤ 2 * n - 1` divides both `a` and
`b`, there exists a permutation `σ : Equiv.Perm (Fin n)` such that `2 * i + 1` and `a + σ(i) * b`
are coprime for all `i : Fin n`. -/
theorem exists_perm_isCoprime_odd_add_mul (n : ℕ) (a b : ℤ)
    (h : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ≤ 2 * (n : ℤ) - 1 → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) (a + (σ i).val * b) :=
  exists_perm_isCoprime_odd_add_mul_of_shift a b h (exists_perm_isCoprime_odd_add n)

end Int

namespace Nat

/-- **Robertson--Small Shift Theorem** (`ℕ`): for all `n, a : ℕ`, there exists a permutation
`σ : Equiv.Perm (Fin n)` such that `Nat.Coprime (2 * i + 1) (a + σ(i))` for all `i : Fin n`. -/
theorem exists_perm_coprime_odd_add (n a : ℕ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, Nat.Coprime (2 * i.val + 1) (a + (σ i).val) := by
  obtain ⟨σ, hσ⟩ := Int.exists_perm_isCoprime_odd_add n (a : ℤ)
  refine ⟨σ, fun i ↦ ?_⟩
  have hz : IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) ((a + (σ i).val : ℕ) : ℤ) := by
    simpa [Nat.cast_add] using hσ i
  exact Nat.isCoprime_iff_coprime.mp hz

/-- **Robertson--Small Progression Theorem** (`ℕ`): for all `n, a, b : ℕ` such that no odd prime
`p ≤ 2 * n - 1` divides both `a` and `b`, there exists a permutation `σ : Equiv.Perm (Fin n)` such
that `Nat.Coprime (2 * i + 1) (a + σ(i) * b)` for all `i : Fin n`. -/
theorem exists_perm_coprime_odd_add_mul (n a b : ℕ)
    (h : ∀ p : ℕ, p.Prime → Odd p → p ≤ 2 * n - 1 → ¬ (p ∣ a ∧ p ∣ b)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, Nat.Coprime (2 * i.val + 1) (a + (σ i).val * b) := by
  have hz : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ≤ 2 * (n : ℤ) - 1 →
      ¬ ((p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ (b : ℤ)) := by
    intro p hp hodd hle ⟨ha, hb⟩
    exact h p hp hodd (by omega) ⟨Int.natCast_dvd_natCast.mp ha, Int.natCast_dvd_natCast.mp hb⟩
  obtain ⟨σ, hσ⟩ := Int.exists_perm_isCoprime_odd_add_mul n (a : ℤ) (b : ℤ) hz
  refine ⟨σ, fun i ↦ ?_⟩
  have hcop : IsCoprime ((2 * i.val + 1 : ℕ) : ℤ) ((a + (σ i).val * b : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using hσ i
  exact Nat.isCoprime_iff_coprime.mp hcop

/-- **Odd-Block Robertson--Small Matching**: for all `n, k : ℕ`, there exists a permutation
`σ : Equiv.Perm (Fin n)` pairing `{1, 3, ..., 2n - 1}` coprimely with
`{2kn + 1, 2kn + 3, ..., 2(k + 1)n - 1}`. -/
theorem exists_perm_coprime_odd_block (n k : ℕ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, Nat.Coprime (2 * i.val + 1) (2 * k * n + 2 * (σ i).val + 1) := by
  have h2 : ∀ p : ℕ, p.Prime → Odd p → p ≤ 2 * n - 1 → ¬ (p ∣ (2 * k * n + 1) ∧ p ∣ 2) := by
    rintro p hp ⟨m, rfl⟩ _ ⟨_, h2⟩
    have := hp.two_le
    have := Nat.le_of_dvd (by decide) h2
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_coprime_odd_add_mul n (2 * k * n + 1) 2 h2
  refine ⟨σ, fun i ↦ ?_⟩
  simpa [show (2 * k * n + 1) + (σ i).val * 2 = 2 * k * n + 2 * (σ i).val + 1 by ring] using hσ i

end Nat
