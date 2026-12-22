module

public import PaperLib.NumberTheory.Sieve.CoprimeMatching.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.PrimeFin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite Prime-Square Sieving and Medium-Threshold Coprime Partner Bounds

This module establishes the composite cofactor prime-square moment bound and medium-threshold
coprime partner count estimates for the unit-step coprime matching reduction:
* `Nat.sum_primeCeilSum_composite_coprime_le`: for a modulus `M` whose nontrivial coprime
  positive integers `t ≥ 2` satisfy `t ≥ t₀` and linear density bound `≤ α * K`, summing
  `Nat.primeCeilSum n (2 * i + 1)` over composite `2 * i + 1` coprime to `M` yields both a tight
  cofactor-sum estimate and a clean `∑ 1 / p ^ 2` bound without logarithmic loss;
* `Nat.le_card_filter_coprimeIntervalLB_of_div_sixteen_le`: for `n ≥ 300` and `n / 16 ≤ m < n / 2`,
  at least `m + 1` indices `i < n` satisfy `n - m ≤ Nat.coprimeIntervalLB n (2 * i + 1)` (using
  moduli `M = 3` and `M = 105`);
* `Nat.le_card_filter_coprimeIntervalLB_of_div_thirtyThree_le`: for `n ≥ 6000` and
  `n / 33 ≤ m < n / 2`, at least `m + 1` indices `i < n` satisfy
  `n - m ≤ Nat.coprimeIntervalLB n (2 * i + 1)` (using `M = 15015` on `n / 33 ≤ m < n / 16`).

## Main declarations

- `Nat.sum_primeCeilSum_composite_coprime_le`
- `Nat.le_card_filter_coprimeIntervalLB_of_div_sixteen_le`
- `Nat.le_card_filter_coprimeIntervalLB_of_div_thirtyThree_le`

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Composite Cofactor Prime-Square Moment Bound -/

/-- For a modulus `M`, `t₀ ≥ 2`, and `0 < α` such that every `t ≥ 2` coprime to `2 * M` satisfies
`t₀ ≤ t` and `|{2 ≤ t ≤ K : gcd(t, 2M) = 1}| ≤ α * K` for all `K ≥ 1`, the sum of
`Nat.primeCeilSum n (2 * i + 1)` over composite `2 * i + 1` (`0 ≤ i < n`) coprime to `M` satisfies
both the tight cofactor bound and the `1 / p^2` moment bound. -/
theorem sum_primeCeilSum_composite_coprime_le {n M t₀ : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (ht₀_ge : 2 ≤ t₀) (hα_pos : 0 < α)
    (ht₀ : ∀ t ≥ 2, Nat.Coprime t (2 * M) → t₀ ≤ t)
    (hα : ∀ K ≥ 1,
      (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M))).card : ℝ) ≤ α * (K : ℝ)) :
    (∑ i ∈ (Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) M ∧ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime),
        (primeCeilSum n (2 * i + 1) : ℝ) ≤
      ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ 2 * M),
        2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) ∧
    (∑ i ∈ (Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) M ∧ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime),
        (primeCeilSum n (2 * i + 1) : ℝ) ≤
      2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 *
        ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2) := by
  classical
  let Ucomp := (Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) M ∧ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime)
  let Pset := (Finset.Ico t₀ (2 * n / t₀ + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ 2 * M)
  have hodd_cop : ∀ x : ℕ, Odd x → Nat.Coprime x M → Nat.Coprime x (2 * M) := by
    intro x hx hxM
    have hx2 : Nat.Coprime x 2 := by
      rcases hx with ⟨k, rfl⟩
      exact (Nat.coprime_two_right).mpr ⟨k, by omega⟩
    exact hx2.mul_right hxM
  have hp_mem_Pset : ∀ i ∈ Ucomp, ∀ p ∈ (2 * i + 1).primeFactors, p ∈ Pset := by
    intro i hi p hp
    rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_cop, _, hi_np⟩
    have hi_lt : i < n := Finset.mem_range.mp hi_r
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 2 * i + 1 := Nat.dvd_of_mem_primeFactors hp
    set t := (2 * i + 1) / p
    have hpt : p * t = 2 * i + 1 := Nat.mul_div_cancel' hp_dvd
    have hodd_d : Odd (2 * i + 1) := ⟨i, by omega⟩
    have hcop_d2M : Nat.Coprime (2 * i + 1) (2 * M) := hodd_cop _ hodd_d hi_cop
    have hcop_p2M : Nat.Coprime p (2 * M) := hcop_d2M.coprime_dvd_left hp_dvd
    have hcop_t2M : Nat.Coprime t (2 * M) :=
      hcop_d2M.coprime_dvd_left ⟨p, by rw [← hpt, mul_comm]⟩
    have ht_ge2 : 2 ≤ t := by
      rcases Nat.lt_trichotomy t 1 with ht0 | ht1 | ht_gt
      · have ht_eq0 : t = 0 := Nat.lt_one_iff.mp ht0
        rw [ht_eq0, mul_zero] at hpt
        omega
      · rw [ht1, mul_one] at hpt
        exact absurd (hpt ▸ hp_pr) hi_np
      · exact ht_gt
    have ht_ge_t0 : t₀ ≤ t := ht₀ t ht_ge2 hcop_t2M
    have hp_ge_t0 : t₀ ≤ p := ht₀ p hp_pr.two_le hcop_p2M
    have hpt_lt : p * t < 2 * n := by omega
    have hpt0_lt : p * t₀ < 2 * n := lt_of_le_of_lt (Nat.mul_le_mul_left p ht_ge_t0) hpt_lt
    have hp_lt_top : p < 2 * n / t₀ + 1 := by
      have hlt_mul : 2 * n < (2 * n / t₀ + 1) * t₀ :=
        mul_comm t₀ (2 * n / t₀ + 1) ▸ Nat.lt_mul_div_succ (2 * n) (by omega)
      by_contra hge
      push Not at hge
      have hmul_le := Nat.mul_le_mul_right t₀ hge
      omega
    have hp_ndvd : ¬ p ∣ 2 * M := by
      intro hd
      have : p ∣ Nat.gcd p (2 * M) := Nat.dvd_gcd dvd_rfl hd
      rw [hcop_p2M] at this
      exact hp_pr.ne_one (Nat.dvd_one.mp this)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge_t0, hp_lt_top⟩, hp_pr, hp_ndvd⟩
  have hswap : (∑ i ∈ Ucomp, (primeCeilSum n (2 * i + 1) : ℝ)) =
      ∑ p ∈ Pset, ((Ucomp.filter (fun i ↦ p ∈ (2 * i + 1).primeFactors)).card : ℝ) *
        (((n + p - 1) / p : ℕ) : ℝ) := by
    have h1 : (∑ i ∈ Ucomp, (primeCeilSum n (2 * i + 1) : ℝ)) =
        ∑ i ∈ Ucomp, ∑ p ∈ Pset,
          if p ∈ (2 * i + 1).primeFactors then (((n + p - 1) / p : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [primeCeilSum_def, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun p _ ↦ rfl
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨hp_mem_Pset i hi p hp, hp⟩, fun h ↦ h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfiber_le : ∀ p ∈ Pset,
      ((Ucomp.filter (fun i ↦ p ∈ (2 * i + 1).primeFactors)).card : ℝ) ≤
        2 * α * ((n : ℝ) / (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp_pr, _⟩
    set S := Ucomp.filter (fun i ↦ p ∈ (2 * i + 1).primeFactors)
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · rw [hSe, Finset.card_empty, Nat.cast_zero]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      positivity
    · set K := (2 * n - 1) / p
      have hK_ge2 : 2 ≤ K := by
        rcases hSne with ⟨i₀, hi₀⟩
        rcases Finset.mem_filter.mp hi₀ with ⟨hi₀_u, hi₀_pf⟩
        rcases Finset.mem_filter.mp hi₀_u with ⟨hi₀_r, _, _, hi₀_np⟩
        have hi₀_lt : i₀ < n := Finset.mem_range.mp hi₀_r
        have hp_dvd : p ∣ 2 * i₀ + 1 := Nat.dvd_of_mem_primeFactors hi₀_pf
        set t₀' := (2 * i₀ + 1) / p
        have hpt : p * t₀' = 2 * i₀ + 1 := Nat.mul_div_cancel' hp_dvd
        have ht₀'_ge2 : 2 ≤ t₀' := by
          rcases Nat.lt_trichotomy t₀' 1 with h0 | h1 | hgt
          · have ht0 : t₀' = 0 := Nat.lt_one_iff.mp h0
            rw [ht0, mul_zero] at hpt
            omega
          · rw [h1, mul_one] at hpt
            exact absurd (hpt ▸ hp_pr) hi₀_np
          · exact hgt
        have hle_mul : p * t₀' ≤ 2 * n - 1 := by omega
        have hle_div : t₀' ≤ (2 * n - 1) / p :=
          (Nat.le_div_iff_mul_le hp_pr.pos).mpr (by rw [mul_comm]; exact hle_mul)
        omega
      let f : ℕ → ℕ := fun i ↦ (2 * i + 1) / p
      have hf_mem : ∀ i ∈ S, f i ∈ (Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_u, hi_pf⟩
        rcases Finset.mem_filter.mp hi_u with ⟨hi_r, hi_cop, hi_gt1, hi_np⟩
        have hi_lt : i < n := Finset.mem_range.mp hi_r
        have hp_dvd : p ∣ 2 * i + 1 := Nat.dvd_of_mem_primeFactors hi_pf
        have hpt : p * f i = 2 * i + 1 := Nat.mul_div_cancel' hp_dvd
        have hf_ge2 : 2 ≤ f i := by
          rcases Nat.lt_trichotomy (f i) 1 with h0 | h1 | hgt
          · have hf0 : f i = 0 := Nat.lt_one_iff.mp h0
            rw [hf0, mul_zero] at hpt
            omega
          · rw [h1, mul_one] at hpt
            exact absurd (hpt ▸ hp_pr) hi_np
          · exact hgt
        have hf_leK : f i ≤ K :=
          (Nat.le_div_iff_mul_le hp_pr.pos).mpr (by rw [mul_comm, hpt]; omega)
        have hodd_d : Odd (2 * i + 1) := ⟨i, by omega⟩
        have hcop_d2M : Nat.Coprime (2 * i + 1) (2 * M) := hodd_cop _ hodd_d hi_cop
        have hcop_f2M : Nat.Coprime (f i) (2 * M) :=
          hcop_d2M.coprime_dvd_left ⟨p, by rw [← hpt, mul_comm]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf_ge2, hf_leK⟩, hcop_f2M⟩
      have hf_inj : Set.InjOn f S := by
        intro i₁ hi₁ i₂ hi₂ hfeq
        have hd₁ : p ∣ 2 * i₁ + 1 :=
          Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hi₁).2
        have hd₂ : p ∣ 2 * i₂ + 1 :=
          Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hi₂).2
        have heq₁ : p * f i₁ = 2 * i₁ + 1 := Nat.mul_div_cancel' hd₁
        have heq₂ : p * f i₂ = 2 * i₂ + 1 := Nat.mul_div_cancel' hd₂
        have heq : 2 * i₁ + 1 = 2 * i₂ + 1 := by rw [← heq₁, ← heq₂, hfeq]
        omega
      have hcard_le : S.card ≤ ((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M))).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
      have hcard_r : (S.card : ℝ) ≤ α * (K : ℝ) :=
        le_trans (by exact_mod_cast hcard_le) (hα K (by omega))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hK_le : (K : ℝ) ≤ 2 * ((n : ℝ) / (p : ℝ)) := by
        have hnat : K * p ≤ 2 * n := (Nat.div_mul_le_self (2 * n - 1) p).trans (by omega)
        have hr : (K : ℝ) * (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
        calc (K : ℝ) ≤ (2 * (n : ℝ)) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hr
          _ = 2 * ((n : ℝ) / (p : ℝ)) := mul_div_assoc 2 (n : ℝ) (p : ℝ)
      calc (S.card : ℝ) ≤ α * (K : ℝ) := hcard_r
        _ ≤ α * (2 * ((n : ℝ) / (p : ℝ))) := mul_le_mul_of_nonneg_left hK_le hα_pos.le
        _ = 2 * α * ((n : ℝ) / (p : ℝ)) := by ring
  have hceil_le : ∀ p : ℕ, p.Prime →
      (((n + p - 1) / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) + 1 := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hnat : ((n + p - 1) / p) * p ≤ n + p - 1 := Nat.div_mul_le_self (n + p - 1) p
    have hr : (((n + p - 1) / p : ℕ) : ℝ) * (p : ℝ) ≤ (n : ℝ) + (p : ℝ) := by
      have : ((n + p - 1) / p) * p ≤ n + p := hnat.trans (by omega)
      exact_mod_cast this
    have hdiv := (le_div_iff₀ hp_pos).mpr hr
    calc (((n + p - 1) / p : ℕ) : ℝ) ≤ ((n : ℝ) + (p : ℝ)) / (p : ℝ) := hdiv
      _ = (n : ℝ) / (p : ℝ) + 1 := by rw [add_div, div_self hp_pos.ne']
  have hbound1 : (∑ i ∈ Ucomp, (primeCeilSum n (2 * i + 1) : ℝ)) ≤
      ∑ p ∈ Pset, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1) := by
    rw [hswap]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    have hc1 := hfiber_le p hp
    have hc2 := hceil_le p hp_pr
    calc ((Ucomp.filter (fun i ↦ p ∈ (2 * i + 1).primeFactors)).card : ℝ) *
          (((n + p - 1) / p : ℕ) : ℝ)
        ≤ (2 * α * ((n : ℝ) / (p : ℝ))) * (((n + p - 1) / p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg _)
      _ ≤ (2 * α * ((n : ℝ) / (p : ℝ))) * ((n : ℝ) / (p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
  refine ⟨hbound1, ?_⟩
  have hterm2 : ∀ p ∈ Pset,
      2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1) ≤
        2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr, _⟩
    have hp_lt : p < 2 * n / t₀ + 1 := (Finset.mem_Ico.mp hp_ico).2
    have hp_le : p ≤ 2 * n / t₀ := by omega
    have hmul_nat : p * t₀ ≤ 2 * n :=
      (Nat.mul_le_mul_right t₀ hp_le).trans (Nat.div_mul_le_self (2 * n) t₀)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < t₀)
    have hmul_r : (p : ℝ) * (t₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmul_nat
    have h1_le : (1 : ℝ) ≤ (2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ)) := by
      have hdiv : (1 : ℝ) ≤ (2 * (n : ℝ)) / ((t₀ : ℝ) * (p : ℝ)) :=
        (one_le_div (mul_pos ht₀_pos hp_pos)).mpr (by linarith)
      calc (1 : ℝ) ≤ (2 * (n : ℝ)) / ((t₀ : ℝ) * (p : ℝ)) := hdiv
        _ = (2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ)) := by field_simp
    have hfac : (n : ℝ) / (p : ℝ) + 1 ≤ (1 + 2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ)) := by
      linarith
    have hcoef_nn : 0 ≤ 2 * α * ((n : ℝ) / (p : ℝ)) := by positivity
    calc 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)
        ≤ 2 * α * ((n : ℝ) / (p : ℝ)) * ((1 + 2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac hcoef_nn
      _ = 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
          field_simp
  have hsub : Pset ⊆ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr, _⟩
    exact Finset.mem_filter.mpr ⟨hp_ico, hp_pr⟩
  calc (∑ i ∈ Ucomp, (primeCeilSum n (2 * i + 1) : ℝ))
      ≤ ∑ p ∈ Pset, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1) := hbound1
    _ ≤ ∑ p ∈ Pset, 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm2
    _ = 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * ∑ p ∈ Pset, 1 / (p : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 *
          ∑ p ∈ (Finset.Ico t₀ (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by positivity

/-! ### Private Auxiliary Estimates for Medium Thresholds -/

/-- Subadditivity of nonnegative sums over finset unions. -/
private lemma sum_union_le_add_of_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

/-- Concave quadratic endpoint criterion: if `a ≤ x ≤ b` with `a < b` and `(A - x) * x - C` is
strictly positive at both endpoints `a` and `b`, then `(A - x) * x > C`. -/
private lemma mul_sub_gt_of_endpoints {A C a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (ha : C < (A - a) * a) (hb : C < (A - b) * b) : C < (A - x) * x := by
  have hid : (b - a) * ((A - x) * x - C) =
      (x - a) * ((A - b) * b - C) + (b - x) * ((A - a) * a - C) +
        (b - a) * (x - a) * (b - x) := by ring
  have h1 : 0 < (x - a) * ((A - b) * b - C) + (b - x) * ((A - a) * a - C) := by
    by_cases hxa : a = x
    · subst hxa
      have hb_pos : 0 < b - a := sub_pos.mpr hab
      nlinarith
    · have hxa_pos : 0 < x - a := sub_pos.mpr (lt_of_le_of_ne hax hxa)
      have hbx_nn : 0 ≤ b - x := sub_nonneg.mpr hxb
      nlinarith
  have h3 : 0 ≤ (b - a) * (x - a) * (b - x) := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have : 0 ≤ x - a := sub_nonneg.mpr hax
    have : 0 ≤ b - x := sub_nonneg.mpr hxb
    positivity
  have hprod_pos : 0 < (b - a) * ((A - x) * x - C) := by linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  nlinarith

/-- Telescoping sum over `Finset.Ico a b`. -/
private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (f k - f (k + 1))) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      rw [Nat.Ico_succ_right_eq_insert_Ico hab', Finset.sum_insert Finset.right_notMem_Ico,
        ih hab']
      ring

/-- Telescoping prime reciprocal-square tail bound using residues `1` and `5` modulo `6`: for
`J ≥ 2` and any upper bound `B`,
`∑ p ∈ (Ico (6 * J + 1) B).filter Prime, 1 / p^2 ≤ 1 / (36 * (J - 1)) + 1 / (36 * J)`. -/
private lemma sum_Ico_prime_inv_sq_tail_le {J B : ℕ} (hJ : 2 ≤ J) :
    (∑ p ∈ (Finset.Ico (6 * J + 1) B).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤
      1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ)) := by
  by_cases hJB : 6 * J + 1 ≤ B
  · let S1 := (Finset.Ico J (B + 1)).image (fun k ↦ 6 * k + 1)
    let S5 := (Finset.Ico J (B + 1)).image (fun k ↦ 6 * k + 5)
    have hsub : (Finset.Ico (6 * J + 1) B).filter Nat.Prime ⊆ S1 ∪ S5 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
      rcases Finset.mem_Ico.mp hp_ico with ⟨hp_lo, hp_hi⟩
      have hp5 : 5 ≤ p := by omega
      have hnot2 : ¬ 2 ∣ p := fun h ↦ by
        rcases (Nat.dvd_prime hp_pr).mp h with h1 | h2 <;> omega
      have hnot3 : ¬ 3 ∣ p := fun h ↦ by
        rcases (Nat.dvd_prime hp_pr).mp h with h1 | h3 <;> omega
      have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
      have hk_hi : p / 6 < B + 1 := by omega
      rcases hmod with hm1 | hm5
      · refine Finset.mem_union_left S5 (Finset.mem_image.mpr ⟨p / 6, ?_, by omega⟩)
        exact Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩
      · refine Finset.mem_union_right S1 (Finset.mem_image.mpr ⟨p / 6, ?_, by omega⟩)
        exact Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩
    have hle_union :
        (∑ p ∈ (Finset.Ico (6 * J + 1) B).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤
          (∑ p ∈ S1, 1 / (p : ℝ) ^ 2) + (∑ p ∈ S5, 1 / (p : ℝ) ^ 2) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      exact sum_union_le_add_of_nonneg S1 S5 (fun p ↦ 1 / (p : ℝ) ^ 2) (fun _ ↦ by positivity)
    have hinj1 : Function.Injective (fun k ↦ 6 * k + 1) := fun a b hab ↦ by
      dsimp only at hab; omega
    have hinj5 : Function.Injective (fun k ↦ 6 * k + 5) := fun a b hab ↦ by
      dsimp only at hab; omega
    have hsum1 : (∑ p ∈ S1, 1 / (p : ℝ) ^ 2) ≤ 1 / (36 * ((J : ℝ) - 1)) := by
      dsimp only [S1]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj1 h)]
      have hterm : ∀ k ∈ Finset.Ico J (B + 1),
          1 / ((6 * k + 1 : ℕ) : ℝ) ^ 2 ≤
            (1 / 36 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        intro k hk
        have hkJ : J ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr hk_gt1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hcast : ((6 * k + 1 : ℕ) : ℝ) = 6 * (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hsq : 36 * ((k : ℝ) - 1) * (k : ℝ) ≤ (6 * (k : ℝ) + 1) ^ 2 := by nlinarith
        have hpos1 : 0 < 36 * ((k : ℝ) - 1) * (k : ℝ) := by positivity
        have hinv := one_div_le_one_div_of_le hpos1 hsq
        have heq : (1 / 36 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
            1 / (36 * ((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp
          ring
        linarith
      have htel := sum_Ico_sub_succ (fun k : ℕ ↦ 1 / ((k : ℝ) - 1)) (by omega : J ≤ B + 1)
      have hcast_eq :
          (∑ k ∈ Finset.Ico J (B + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
            ∑ k ∈ Finset.Ico J (B + 1), (1 / ((k : ℝ) - 1) - 1 / (((k + 1 : ℕ) : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring_nf
      have hJ1 : (1 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 1 < J)
      have hJ_sub : (0 : ℝ) < (J : ℝ) - 1 := sub_pos.mpr hJ1
      calc (∑ k ∈ Finset.Ico J (B + 1), 1 / ((6 * k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Ico J (B + 1), (1 / 36 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (1 / 36 : ℝ) * ∑ k ∈ Finset.Ico J (B + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = (1 / 36 : ℝ) *
              ∑ k ∈ Finset.Ico J (B + 1), (1 / ((k : ℝ) - 1) - 1 / (((k + 1 : ℕ) : ℝ) - 1)) := by
            rw [hcast_eq]
        _ = (1 / 36 : ℝ) * (1 / ((J : ℝ) - 1) - 1 / (((B + 1 : ℕ) : ℝ) - 1)) := by rw [htel]
        _ ≤ (1 / 36 : ℝ) * (1 / ((J : ℝ) - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (0 : ℝ) ≤ 1 / (((B + 1 : ℕ) : ℝ) - 1) := by
              have : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ B + 1)
              positivity
            linarith
        _ = 1 / (36 * ((J : ℝ) - 1)) := by field_simp
    have hsum5 : (∑ p ∈ S5, 1 / (p : ℝ) ^ 2) ≤ 1 / (36 * (J : ℝ)) := by
      dsimp only [S5]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj5 h)]
      have hterm : ∀ k ∈ Finset.Ico J (B + 1),
          1 / ((6 * k + 5 : ℕ) : ℝ) ^ 2 ≤
            (1 / 36 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        intro k hk
        have hkJ : J ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hcast : ((6 * k + 5 : ℕ) : ℝ) = 6 * (k : ℝ) + 5 := by push_cast; ring
        rw [hcast]
        have hsq : 36 * (k : ℝ) * ((k : ℝ) + 1) ≤ (6 * (k : ℝ) + 5) ^ 2 := by nlinarith
        have hpos1 : 0 < 36 * (k : ℝ) * ((k : ℝ) + 1) := by positivity
        have hinv := one_div_le_one_div_of_le hpos1 hsq
        have heq : (1 / 36 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
            1 / (36 * (k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      have htel := sum_Ico_sub_succ (fun k : ℕ ↦ 1 / (k : ℝ)) (by omega : J ≤ B + 1)
      have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
      calc (∑ k ∈ Finset.Ico J (B + 1), 1 / ((6 * k + 5 : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Ico J (B + 1), (1 / 36 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum hterm
        _ = (1 / 36 : ℝ) * ∑ k ∈ Finset.Ico J (B + 1),
              (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
            refine congrArg ((1 / 36 : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            push_cast
            rfl
        _ = (1 / 36 : ℝ) * (1 / (J : ℝ) - 1 / ((B + 1 : ℕ) : ℝ)) := by rw [htel]
        _ ≤ (1 / 36 : ℝ) * (1 / (J : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (0 : ℝ) ≤ 1 / ((B + 1 : ℕ) : ℝ) := by positivity
            linarith
        _ = 1 / (36 * (J : ℝ)) := by field_simp
    linarith
  · have hmt : Finset.Ico (6 * J + 1) B = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hmt, Finset.filter_empty, Finset.sum_empty]
    have : (1 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 1 < J)
    positivity

/-- Splitting a finite prime sum over `Finset.Ico a B` at `C`. -/
private lemma sum_Ico_prime_le_head_add_tail {a C B : ℕ} (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ (Finset.Ico a B).filter Nat.Prime, f p) ≤
      (∑ p ∈ (Finset.Ico a C).filter Nat.Prime, f p) +
        (∑ p ∈ (Finset.Ico C B).filter Nat.Prime, f p) := by
  have hsub : (Finset.Ico a B).filter Nat.Prime ⊆
      (Finset.Ico a C).filter Nat.Prime ∪ (Finset.Ico C B).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨hpa, hpB⟩
    by_cases hpC : p < C
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpa, hpC⟩, hp_pr⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hpB⟩, hp_pr⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hf p).trans ?_
  exact sum_union_le_add_of_nonneg _ _ f hf

/-- Periodic coprime-density bound from a single period `D ≥ 1`. -/
private lemma card_Icc_coprime_le_of_period {D : ℕ} (hD : 1 ≤ D) {α : ℝ}
    (hperiod : (((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) ≤ α * (D : ℝ))
    (hrem : ∀ r : Fin D, r.val ≠ 0 →
      (((Finset.Icc 2 r.val).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) ≤ α * (r.val : ℝ)) :
    ∀ K ≥ 1, (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) ≤ α * (K : ℝ) := by
  intro K hK
  have hper_eq : ∀ q : ℕ,
      ((Finset.Icc (q * D + 1) (q * D + D)).filter (fun t ↦ Nat.Coprime t D)).card =
        ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card := by
    intro q
    let f : ℕ → ℕ := fun t ↦ t + q * D
    have hbij : ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).image f =
        (Finset.Icc (q * D + 1) (q * D + D)).filter (fun t ↦ Nat.Coprime t D) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, f]
      refine ⟨fun ⟨t, ⟨⟨h1, h2⟩, hc⟩, hu⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hc⟩ ↦ ?_⟩
      · subst hu
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rwa [Nat.coprime_add_mul_right_left]
      · refine ⟨u - q * D, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have heq : (u - q * D) + q * D = u := by omega
        rwa [← heq, Nat.coprime_add_mul_right_left] at hc
    rw [← hbij, Finset.card_image_of_injective _ fun a b hab ↦ by
      dsimp only [f] at hab; omega]
  set q := K / D
  set r := K % D
  have hqr : q * D + r = K := by rw [mul_comm]; exact Nat.div_add_mod K D
  have hr_lt : r < D := Nat.mod_lt K (by omega)
  have h1_cop : Nat.Coprime 1 D := Nat.coprime_one_left D
  have hfirst_period : ∀ B : ℕ, 1 ≤ B →
      ((Finset.Icc 2 B).filter (fun t ↦ Nat.Coprime t D)).card + 1 =
        ((Finset.Icc 1 B).filter (fun t ↦ Nat.Coprime t D)).card := by
    intro B hB
    have hsplit : (Finset.Icc 1 B).filter (fun t ↦ Nat.Coprime t D) =
        insert 1 ((Finset.Icc 2 B).filter (fun t ↦ Nat.Coprime t D)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      refine ⟨fun ⟨⟨ht1, htB⟩, htc⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le ht1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hgt, htB⟩, htc⟩
      · rcases h with rfl | ⟨⟨ht2, htB⟩, htc⟩
        · exact ⟨⟨le_rfl, hB⟩, h1_cop⟩
        · exact ⟨⟨by omega, htB⟩, htc⟩
    have hnot : 1 ∉ (Finset.Icc 2 B).filter (fun t ↦ Nat.Coprime t D) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.card_insert_of_notMem hnot]
  have hblock_sum : ∀ m : ℕ,
      ((Finset.Icc 1 (m * D)).filter (fun t ↦ Nat.Coprime t D)).card =
        m * ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdisj : Disjoint
          ((Finset.Icc 1 (m * D)).filter (fun t ↦ Nat.Coprime t D))
          ((Finset.Icc (m * D + 1) (m * D + D)).filter (fun t ↦ Nat.Coprime t D)) := by
        refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1).2
        have hge := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1).1
        omega
      have hunion : (Finset.Icc 1 ((m + 1) * D)).filter (fun t ↦ Nat.Coprime t D) =
          (Finset.Icc 1 (m * D)).filter (fun t ↦ Nat.Coprime t D) ∪
            (Finset.Icc (m * D + 1) (m * D + D)).filter (fun t ↦ Nat.Coprime t D) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        have hmul : (m + 1) * D = m * D + D := by ring
        rw [hmul]
        refine ⟨fun ⟨⟨ht1, ht2⟩, htc⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hle : t ≤ m * D
          · exact Or.inl ⟨⟨ht1, hle⟩, htc⟩
          · exact Or.inr ⟨⟨by omega, ht2⟩, htc⟩
        · rcases h with ⟨⟨ht1, ht2⟩, htc⟩ | ⟨⟨ht1, ht2⟩, htc⟩
          · exact ⟨⟨ht1, by omega⟩, htc⟩
          · exact ⟨⟨by omega, ht2⟩, htc⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hper_eq m, Nat.succ_mul]
  rcases eq_or_ne q 0 with hq0 | hq_ne0
  · have hKr : K = r := by
      have : q * D = 0 := by rw [hq0, zero_mul]
      omega
    have hr0 : r ≠ 0 := by omega
    rw [hKr]
    exact hrem ⟨r, hr_lt⟩ hr0
  · have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne0
    rcases eq_or_ne r 0 with hr0 | hr_ne0
    · have hK_eq : K = q * D := by omega
      rw [hK_eq]
      have h1 : ((Finset.Icc 2 (q * D)).filter (fun t ↦ Nat.Coprime t D)).card ≤
          q * ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card := by
        have := hfirst_period (q * D) (by nlinarith)
        rw [hblock_sum q] at this
        omega
      calc (((Finset.Icc 2 (q * D)).filter (fun t ↦ Nat.Coprime t D)).card : ℝ)
          ≤ ((q * ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card : ℕ) : ℝ) := by
            exact_mod_cast h1
        _ = (q : ℝ) * (((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) := by
            push_cast; rfl
        _ ≤ (q : ℝ) * (α * (D : ℝ)) := mul_le_mul_of_nonneg_left hperiod (Nat.cast_nonneg q)
        _ = α * ((q * D : ℕ) : ℝ) := by push_cast; ring
    · have hdisj : Disjoint
          ((Finset.Icc 1 (q * D)).filter (fun t ↦ Nat.Coprime t D))
          ((Finset.Icc (q * D + 1) K).filter (fun t ↦ Nat.Coprime t D)) := by
        refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1).2
        have hge := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1).1
        omega
      have hunion : (Finset.Icc 1 K).filter (fun t ↦ Nat.Coprime t D) =
          (Finset.Icc 1 (q * D)).filter (fun t ↦ Nat.Coprime t D) ∪
            (Finset.Icc (q * D + 1) K).filter (fun t ↦ Nat.Coprime t D) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        refine ⟨fun ⟨⟨ht1, ht2⟩, htc⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hle : t ≤ q * D
          · exact Or.inl ⟨⟨ht1, hle⟩, htc⟩
          · exact Or.inr ⟨⟨by omega, ht2⟩, htc⟩
        · rcases h with ⟨⟨ht1, ht2⟩, htc⟩ | ⟨⟨ht1, ht2⟩, htc⟩
          · exact ⟨⟨ht1, by omega⟩, htc⟩
          · exact ⟨⟨by omega, ht2⟩, htc⟩
      have hshift_rem :
          ((Finset.Icc (q * D + 1) K).filter (fun t ↦ Nat.Coprime t D)).card =
            ((Finset.Icc 1 r).filter (fun t ↦ Nat.Coprime t D)).card := by
        let f : ℕ → ℕ := fun t ↦ t + q * D
        have hbij : ((Finset.Icc 1 r).filter (fun t ↦ Nat.Coprime t D)).image f =
            (Finset.Icc (q * D + 1) K).filter (fun t ↦ Nat.Coprime t D) := by
          ext u
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, f]
          refine ⟨fun ⟨t, ⟨⟨h1, h2⟩, hc⟩, hu⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hc⟩ ↦ ?_⟩
          · subst hu
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rwa [Nat.coprime_add_mul_right_left]
          · refine ⟨u - q * D, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
            have heq : (u - q * D) + q * D = u := by omega
            rwa [← heq, Nat.coprime_add_mul_right_left] at hc
        rw [← hbij, Finset.card_image_of_injective _ fun a b hab ↦ by
          dsimp only [f] at hab; omega]
      have hcard_K : ((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t D)).card =
          q * ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card +
            ((Finset.Icc 2 r).filter (fun t ↦ Nat.Coprime t D)).card := by
        have h1 := hfirst_period K hK
        have h2 := hfirst_period r (Nat.one_le_iff_ne_zero.mpr hr_ne0)
        rw [hunion, Finset.card_union_of_disjoint hdisj, hblock_sum q, hshift_rem] at h1
        omega
      rw [hcard_K]
      have hrem_r : (((Finset.Icc 2 r).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) ≤ α * (r : ℝ) :=
        hrem ⟨r, hr_lt⟩ hr_ne0
      have hmul_q : (q : ℝ) * (((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) ≤
          (q : ℝ) * (α * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hperiod (Nat.cast_nonneg q)
      calc (((q * ((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card +
              ((Finset.Icc 2 r).filter (fun t ↦ Nat.Coprime t D)).card : ℕ)) : ℝ)
          = (q : ℝ) * (((Finset.Icc 1 D).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) +
              (((Finset.Icc 2 r).filter (fun t ↦ Nat.Coprime t D)).card : ℝ) := by
            push_cast; rfl
        _ ≤ (q : ℝ) * (α * (D : ℝ)) + α * (r : ℝ) := by linarith
        _ = α * (K : ℝ) := by
            have hK_r : (K : ℝ) = (q : ℝ) * (D : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
            rw [hK_r]
            ring

/-- Counting indices `0 ≤ i < n` with `Nat.Coprime (2 * i + 1) M` via `Nat.coprimeMoebiusLB`
and the odd shift `2 * (i + (M + 1) / 2) ≡ 2 * i + 1 (mod M)`. -/
private lemma coprimeMoebiusLB_le_card_filter_coprime_odd (n : ℕ) {M : ℕ} (hModd : Odd M) :
    coprimeMoebiusLB n M ≤
      ((Finset.range n).filter (fun i ↦ Nat.Coprime (2 * i + 1) M)).card := by
  classical
  have hM1 : 1 ≤ M := by
    rcases hModd with ⟨k, rfl⟩
    omega
  set s : ℕ := (M + 1) / 2
  have hs2 : 2 * s = M + 1 := by
    rcases hModd with ⟨k, rfl⟩
    dsimp only [s]
    omega
  have hcop2M : IsCoprime (M : ℤ) 2 := by
    rcases hModd with ⟨k, rfl⟩
    refine ⟨1, -(k : ℤ), ?_⟩
    push_cast
    ring
  have hfilt : (Finset.range n).filter (fun i : ℕ ↦ IsCoprime (M : ℤ) ((s : ℤ) + (i : ℤ))) =
      (Finset.range n).filter (fun i ↦ Nat.Coprime (2 * i + 1) M) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ ↦ ?_
    have hmul2 : IsCoprime (M : ℤ) ((s : ℤ) + (i : ℤ)) ↔
        IsCoprime (M : ℤ) (2 * ((s : ℤ) + (i : ℤ))) :=
      ⟨fun h ↦ hcop2M.mul_right h, fun h ↦ h.of_mul_right_right⟩
    have heq : 2 * ((s : ℤ) + (i : ℤ)) = ((2 * i + 1 : ℕ) : ℤ) + (M : ℤ) := by
      have hs2z : (2 * s : ℤ) = (M : ℤ) + 1 := by exact_mod_cast hs2
      push_cast
      linarith
    have hadd : IsCoprime (M : ℤ) (((2 * i + 1 : ℕ) : ℤ) + (M : ℤ)) ↔
        IsCoprime (M : ℤ) ((2 * i + 1 : ℕ) : ℤ) := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simpa using h.add_mul_left_right (-1)
      · simpa using h.add_mul_left_right 1
    rw [hmul2, heq, hadd, Nat.isCoprime_iff_coprime, Nat.coprime_comm]
  convert coprimeMoebiusLB_le_card_filter_isCoprime n hM1 (s : ℤ) using 1
  rw [hfilt]

/-- Master threshold criterion combining `Nat.coprimeMoebiusLB` on odd integers coprime to `M`,
bad-prime isolation, and the composite prime-square moment bound split at `C = 6 * J + 1`. -/
private lemma le_card_filter_coprimeIntervalLB_of_medium_params
    {n m M t₀ C J K_lb : ℕ} {α ρ c_head S_head : ℝ} {badPrimes : Finset ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hm_lt : m < n) (hModd : Odd M)
    (ht₀_ge : 5 ≤ t₀) (hJ : 2 ≤ J) (hC_eq : C = 6 * J + 1)
    (hα_pos : 0 < α) (hc_head_nn : 0 ≤ c_head)
    (ht₀ : ∀ t ≥ 2, Nat.Coprime t (2 * M) → t₀ ≤ t)
    (hα : ∀ K ≥ 1,
      (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * M))).card : ℝ) ≤ α * (K : ℝ))
    (hp_head : ∀ p ∈ (Finset.Ico t₀ C).filter Nat.Prime,
      (n : ℝ) / (p : ℝ) + 1 ≤ c_head * ((n : ℝ) / (p : ℝ)))
    (hhead_sum : (∑ p ∈ (Finset.Ico t₀ C).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤ S_head)
    (hcop_lb : ρ * (n : ℝ) - (K_lb : ℝ) ≤ (coprimeMoebiusLB n M : ℝ))
    (hbad_prime : ∀ i ∈ (Finset.range n).filter
      (fun i ↦ Nat.Coprime (2 * i + 1) M ∧ (2 * i + 1).Prime ∧
        coprimeIntervalLB n (2 * i + 1) < n - m),
      2 * i + 1 ∈ badPrimes)
    (hline_ineq :
      2 * α * c_head * S_head +
        2 * α * (1 + 2 / (t₀ : ℝ)) * (1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ))) +
        ((K_lb : ℝ) + (badPrimes.card : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ) <
      (ρ - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ))) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  classical
  let Ucop := (Finset.range n).filter (fun i ↦ Nat.Coprime (2 * i + 1) M)
  let Ugood := Ucop.filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))
  let Ubad := Ucop.filter (fun i ↦ coprimeIntervalLB n (2 * i + 1) < n - m)
  have hUgood_sub :
      Ugood ⊆ (Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1)) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_u, hi_g⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi_u).1, hi_g⟩
  have hsplit : Ugood.card + Ubad.card = Ucop.card := by
    simpa only [Ugood, Ubad, not_le] using Finset.card_filter_add_card_filter_not (s := Ucop)
      (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))
  let Ubad_pr := Ubad.filter (fun i ↦ (2 * i + 1).Prime)
  let Ubad_cp := Ubad.filter (fun i ↦ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime)
  have hUbad_sub : Ubad ⊆ Ubad_pr ∪ Ubad_cp := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_u, hi_lt⟩
    have hi_ne0 : i ≠ 0 := by
      rintro rfl
      simp only [mul_zero, zero_add, coprimeIntervalLB_one] at hi_lt
      omega
    by_cases hp : (2 * i + 1).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega, hp⟩)
  have hUbad_card_le : Ubad.card ≤ Ubad_pr.card + Ubad_cp.card := by
    refine (Finset.card_le_card hUbad_sub).trans ?_
    exact Finset.card_union_le _ _
  have hUbad_pr_card : Ubad_pr.card ≤ badPrimes.card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ 2 * i + 1) ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_bad, hi_pr⟩
      rcases Finset.mem_filter.mp hi_bad with ⟨hi_u, hi_lt⟩
      rcases Finset.mem_filter.mp hi_u with ⟨hi_r, hi_cop⟩
      exact hbad_prime i (Finset.mem_filter.mpr ⟨hi_r, hi_cop, hi_pr, hi_lt⟩)
    · intro a _ b _ hab
      dsimp only at hab
      omega
  let Ucomp := (Finset.range n).filter
    (fun i ↦ Nat.Coprime (2 * i + 1) M ∧ 1 < 2 * i + 1 ∧ ¬ (2 * i + 1).Prime)
  have hUbad_cp_sub : Ubad_cp ⊆ Ucomp := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_bad, hi_gt, hi_np⟩
    rcases Finset.mem_filter.mp hi_bad with ⟨hi_u, _⟩
    rcases Finset.mem_filter.mp hi_u with ⟨hi_r, hi_cop⟩
    exact Finset.mem_filter.mpr ⟨hi_r, hi_cop, hi_gt, hi_np⟩
  have hcp_sum : (Ubad_cp.card : ℝ) * (m : ℝ) ≤
      ∑ i ∈ Ucomp, (primeCeilSum n (2 * i + 1) : ℝ) := by
    have h1 : ∀ i ∈ Ubad_cp, m ≤ primeCeilSum n (2 * i + 1) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_bad, _⟩
      have hi_lt := (Finset.mem_filter.mp hi_bad).2
      have hu_lt := (coprimeUnionLB_le_coprimeIntervalLB n (2 * i + 1)).trans_lt hi_lt
      rw [coprimeUnionLB_def] at hu_lt
      omega
    have h2 : (Ubad_cp.card : ℝ) * (m : ℝ) ≤ ∑ i ∈ Ubad_cp, (primeCeilSum n (2 * i + 1) : ℝ) := by
      calc (Ubad_cp.card : ℝ) * (m : ℝ)
          = ∑ _ ∈ Ubad_cp, (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Ubad_cp, (primeCeilSum n (2 * i + 1) : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ by exact_mod_cast h1 i hi
    exact h2.trans (Finset.sum_le_sum_of_subset_of_nonneg hUbad_cp_sub fun _ _ _ ↦ by positivity)
  let Pset := (Finset.Ico t₀ (2 * n / t₀ + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ 2 * M)
  let Phead := Pset.filter (· < C)
  let Ptail := Pset.filter (C ≤ ·)
  have hPset_sub : Pset ⊆ Phead ∪ Ptail := by
    intro p hp
    by_cases hpc : p < C
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have hPhead_sub : Phead ⊆ (Finset.Ico t₀ C).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_set, hp_c⟩
    rcases Finset.mem_filter.mp hp_set with ⟨hp_ico, hp_pr, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp_ico).1, hp_c⟩, hp_pr⟩
  have hPtail_sub : Ptail ⊆ (Finset.Ico C (2 * n / t₀ + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_set, hp_c⟩
    rcases Finset.mem_filter.mp hp_set with ⟨hp_ico, hp_pr, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hp_c, (Finset.mem_Ico.mp hp_ico).2⟩, hp_pr⟩
  have hhead_bnd :
      (∑ p ∈ Phead, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) ≤
        2 * α * c_head * S_head * (n : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ Phead,
        2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1) ≤
          2 * α * c_head * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp_mem := hPhead_sub hp
      have hp_pr := (Finset.mem_filter.mp hp_mem).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hc := hp_head p hp_mem
      have hcoef : 0 ≤ 2 * α * ((n : ℝ) / (p : ℝ)) := by positivity
      calc 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)
          ≤ 2 * α * ((n : ℝ) / (p : ℝ)) * (c_head * ((n : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hc hcoef
        _ = 2 * α * c_head * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by field_simp
    calc (∑ p ∈ Phead, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1))
        ≤ ∑ p ∈ Phead, 2 * α * c_head * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * α * c_head * (n : ℝ) ^ 2 * ∑ p ∈ Phead, 1 / (p : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * α * c_head * (n : ℝ) ^ 2 *
            ∑ p ∈ (Finset.Ico t₀ C).filter Nat.Prime, 1 / (p : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hPhead_sub fun _ _ _ ↦ by positivity
      _ ≤ 2 * α * c_head * (n : ℝ) ^ 2 * S_head :=
          mul_le_mul_of_nonneg_left hhead_sum (by positivity)
      _ = 2 * α * c_head * S_head * (n : ℝ) ^ 2 := by ring
  have htail_bnd :
      (∑ p ∈ Ptail, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) ≤
        2 * α * (1 + 2 / (t₀ : ℝ)) *
          (1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ))) * (n : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ Ptail,
        2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1) ≤
          2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp_mem := hPtail_sub hp
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_ico, hp_pr⟩
      have hp_lt : p < 2 * n / t₀ + 1 := (Finset.mem_Ico.mp hp_ico).2
      have hmul_nat : p * t₀ ≤ 2 * n :=
        (Nat.mul_le_mul_right t₀ (by omega)).trans (Nat.div_mul_le_self (2 * n) t₀)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < t₀)
      have hmul_r : (p : ℝ) * (t₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmul_nat
      have h1_le : (1 : ℝ) ≤ (2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ)) := by
        have hdiv : (1 : ℝ) ≤ (2 * (n : ℝ)) / ((t₀ : ℝ) * (p : ℝ)) :=
          (one_le_div (mul_pos ht₀_pos hp_pos)).mpr (by linarith)
        calc (1 : ℝ) ≤ (2 * (n : ℝ)) / ((t₀ : ℝ) * (p : ℝ)) := hdiv
          _ = (2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ)) := by field_simp
      have hfac : (n : ℝ) / (p : ℝ) + 1 ≤ (1 + 2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ)) := by linarith
      have hcoef : 0 ≤ 2 * α * ((n : ℝ) / (p : ℝ)) := by positivity
      calc 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)
          ≤ 2 * α * ((n : ℝ) / (p : ℝ)) * ((1 + 2 / (t₀ : ℝ)) * ((n : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hfac hcoef
        _ = 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by field_simp
    have htail_sq := hC_eq ▸ (sum_Ico_prime_inv_sq_tail_le (B := 2 * n / t₀ + 1) hJ)
    calc (∑ p ∈ Ptail, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1))
        ≤ ∑ p ∈ Ptail, 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 * ∑ p ∈ Ptail, 1 / (p : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 *
            ∑ p ∈ (Finset.Ico C (2 * n / t₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hPtail_sub fun _ _ _ ↦ by positivity
      _ ≤ 2 * α * (1 + 2 / (t₀ : ℝ)) * (n : ℝ) ^ 2 *
            (1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ))) :=
          mul_le_mul_of_nonneg_left htail_sq (by positivity)
      _ = 2 * α * (1 + 2 / (t₀ : ℝ)) *
            (1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ))) * (n : ℝ) ^ 2 := by ring
  let E : ℝ :=
    2 * α * c_head * S_head +
      2 * α * (1 + 2 / (t₀ : ℝ)) * (1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ)))
  have hmom := (sum_primeCeilSum_composite_coprime_le hn1 (by omega) hα_pos ht₀ hα).1
  have hPset_union :
      (∑ p ∈ Pset, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) ≤
        (∑ p ∈ Phead, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) +
          (∑ p ∈ Ptail, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hPset_sub fun _ _ _ ↦ by positivity).trans ?_
    exact sum_union_le_add_of_nonneg Phead Ptail _ fun _ ↦ by positivity
  have hcp_bnd : (Ubad_cp.card : ℝ) * (m : ℝ) ≤ E * (n : ℝ) ^ 2 := by
    calc (Ubad_cp.card : ℝ) * (m : ℝ)
        ≤ ∑ i ∈ Ucomp, (primeCeilSum n (2 * i + 1) : ℝ) := hcp_sum
      _ ≤ ∑ p ∈ Pset, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1) := hmom
      _ ≤ (∑ p ∈ Phead, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) +
            (∑ p ∈ Ptail, 2 * α * ((n : ℝ) / (p : ℝ)) * ((n : ℝ) / (p : ℝ) + 1)) := hPset_union
      _ ≤ 2 * α * c_head * S_head * (n : ℝ) ^ 2 +
            2 * α * (1 + 2 / (t₀ : ℝ)) *
              (1 / (36 * ((J : ℝ) - 1)) + 1 / (36 * (J : ℝ))) * (n : ℝ) ^ 2 := by
          linarith
      _ = E * (n : ℝ) ^ 2 := by dsimp only [E]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hucp_div : (Ubad_cp.card : ℝ) ≤ E * (n : ℝ) ^ 2 / (m : ℝ) :=
    (le_div_iff₀ hm_pos).mpr hcp_bnd
  have hscale : (0 : ℝ) < (n : ℝ) ^ 2 / (m : ℝ) := by positivity
  have hscaled := mul_lt_mul_of_pos_right hline_ineq hscale
  have hlhs_eq :
      (E + ((K_lb : ℝ) + (badPrimes.card : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ)) *
          ((n : ℝ) ^ 2 / (m : ℝ)) =
        E * (n : ℝ) ^ 2 / (m : ℝ) + (K_lb : ℝ) + (badPrimes.card : ℝ) := by
    dsimp only [E]
    field_simp
    ring
  have hrhs_eq :
      (ρ - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) * ((n : ℝ) ^ 2 / (m : ℝ)) =
        ρ * (n : ℝ) - (m : ℝ) := by
    field_simp
  change (E + ((K_lb : ℝ) + (badPrimes.card : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ)) *
      ((n : ℝ) ^ 2 / (m : ℝ)) <
    (ρ - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) * ((n : ℝ) ^ 2 / (m : ℝ)) at hscaled
  rw [hlhs_eq, hrhs_eq] at hscaled
  have hcop_ucop : (coprimeMoebiusLB n M : ℝ) ≤ (Ucop.card : ℝ) := by
    exact_mod_cast coprimeMoebiusLB_le_card_filter_coprime_odd n hModd
  have hUbad_r : (Ubad.card : ℝ) ≤ (badPrimes.card : ℝ) + (Ubad_cp.card : ℝ) := by
    have hnat : Ubad.card ≤ badPrimes.card + Ubad_cp.card :=
      hUbad_card_le.trans (Nat.add_le_add_right hUbad_pr_card _)
    exact_mod_cast hnat
  have hsplit_r : (Ugood.card : ℝ) + (Ubad.card : ℝ) = (Ucop.card : ℝ) := by
    exact_mod_cast hsplit
  have hm_lt_good : (m : ℝ) < (Ugood.card : ℝ) := by linarith
  have hm_lt_nat : m < Ugood.card := by exact_mod_cast hm_lt_good
  exact (Nat.succ_le_of_lt hm_lt_nat).trans (Finset.card_le_card hUgood_sub)

/-! ### Medium Threshold Bounds (`n / 16 ≤ m < n / 2` and `n / 33 ≤ m < n / 16`) -/

/-- Periodic coprime-density bound for `D = 6` with slope `α = 1 / 3`. -/
private lemma card_Icc_coprime_six_le :
    ∀ K ≥ 1, (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 3))).card : ℝ) ≤
      (1 / 3 : ℝ) * (K : ℝ) := by
  have hper_nat : ((Finset.Icc 1 6).filter (fun t ↦ Nat.Coprime t 6)).card = 2 := by decide
  have hrem_nat : ∀ r : Fin 6, r.val ≠ 0 →
      3 * ((Finset.Icc 2 r.val).filter (fun t ↦ Nat.Coprime t 6)).card ≤ r.val := by decide
  refine card_Icc_coprime_le_of_period (by omega : 1 ≤ 6) ?_ ?_
  · rw [hper_nat]; norm_num
  · intro r hr
    have h := hrem_nat r hr
    have hr_cast : ((3 * ((Finset.Icc 2 r.val).filter (fun t ↦ Nat.Coprime t 6)).card : ℕ) : ℝ) ≤
        (r.val : ℝ) := by exact_mod_cast h
    push_cast at hr_cast
    linarith

/-- Single-pass kernel checker verifying `m * |{2 ≤ r' ≤ r : gcd(r', D) = 1}| ≤ d * r` on
`[cur, cur + rem)` in `O(rem)` steps. -/
private def coprimeRemOk (D m d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, cur, acc =>
    let acc' := acc + if 2 ≤ cur ∧ Nat.Coprime cur D then 1 else 0
    (decide (cur = 0 ∨ m * acc' ≤ d * cur)) && coprimeRemOk D m d rem (cur + 1) acc'

private lemma card_filter_Ico_succ_coprime (D cur : ℕ) :
    ((Finset.Ico 2 (cur + 1)).filter (fun t ↦ Nat.Coprime t D)).card =
      ((Finset.Ico 2 cur).filter (fun t ↦ Nat.Coprime t D)).card +
        if 2 ≤ cur ∧ Nat.Coprime cur D then 1 else 0 := by
  by_cases h : 2 ≤ cur ∧ Nat.Coprime cur D
  · have hite : (if 2 ≤ cur ∧ Nat.Coprime cur D then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot
    rw [hite]
    have hsub : (Finset.Ico 2 (cur + 1)).filter (fun t ↦ Nat.Coprime t D) =
        insert cur ((Finset.Ico 2 cur).filter (fun t ↦ Nat.Coprime t D)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      refine ⟨fun ⟨⟨ht2, ht1⟩, htc⟩ ↦ ?_, fun ht ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht1) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨ht2, hlt⟩, htc⟩
      · rcases ht with rfl | ⟨⟨ht2, hlt⟩, htc⟩
        · exact ⟨⟨h.1, Nat.lt_succ_self t⟩, h.2⟩
        · exact ⟨⟨ht2, Nat.lt_succ_of_lt hlt⟩, htc⟩
    have hnot : cur ∉ (Finset.Ico 2 cur).filter (fun t ↦ Nat.Coprime t D) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hsub, Finset.card_insert_of_notMem hnot]
  · simp only [h, ↓reduceIte, add_zero]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨⟨ht2, ht1⟩, htc⟩ ↦ ?_,
      fun ⟨⟨ht2, hlt⟩, htc⟩ ↦ ⟨⟨ht2, Nat.lt_succ_of_lt hlt⟩, htc⟩⟩
    have hne : t ≠ cur := fun heq ↦ h ⟨heq ▸ ht2, heq ▸ htc⟩
    exact ⟨⟨ht2, by omega⟩, htc⟩

private lemma coprimeRemOk_spec {D m d : ℕ} :
    ∀ rem cur acc,
      acc = ((Finset.Ico 2 cur).filter (fun t ↦ Nat.Coprime t D)).card →
      coprimeRemOk D m d rem cur acc = true →
      ∀ r, cur ≤ r → r < cur + rem → r ≠ 0 →
        m * ((Finset.Icc 2 r).filter (fun t ↦ Nat.Coprime t D)).card ≤ d * r
  | 0, _, _, _, _, _, hle, hlt, _ => by omega
  | rem + 1, cur, acc, hacc, hok, r, hle, hlt, hr0 => by
    simp only [coprimeRemOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hsucc : acc + (if 2 ≤ cur ∧ Nat.Coprime cur D then 1 else 0) =
        ((Finset.Ico 2 (cur + 1)).filter (fun t ↦ Nat.Coprime t D)).card := by
      rw [hacc, card_filter_Ico_succ_coprime]
    have hcur_icc : Finset.Icc 2 cur = Finset.Ico 2 (cur + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rcases eq_or_lt_of_le hle with rfl | hr_gt
    · rcases hok.1 with rfl | hbound
      · exact absurd rfl hr0
      · rw [hcur_icc, ← hsucc]
        exact hbound
    · exact coprimeRemOk_spec rem (cur + 1) _ hsucc hok.2 r hr_gt (by omega) hr0

/-- Periodic coprime-density bound for `D = 210` with slope `α = 6 / 25`. -/
private lemma card_Icc_coprime_twoHundredTen_le :
    ∀ K ≥ 1, (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 105))).card : ℝ) ≤
      (6 / 25 : ℝ) * (K : ℝ) := by
  have hper_nat : ((Finset.Icc 1 210).filter (fun t ↦ Nat.Coprime t 210)).card = 48 := by decide
  have hok : coprimeRemOk 210 25 6 210 0 0 = true := by decide
  have hinit : (0 : ℕ) = ((Finset.Ico 2 0).filter (fun t ↦ Nat.Coprime t 210)).card := by decide
  have hrem_nat : ∀ r : Fin 210, r.val ≠ 0 →
      25 * ((Finset.Icc 2 r.val).filter (fun t ↦ Nat.Coprime t 210)).card ≤ 6 * r.val :=
    fun r hr ↦ coprimeRemOk_spec 210 0 0 hinit hok r.val (Nat.zero_le _) r.isLt hr
  refine card_Icc_coprime_le_of_period (by omega : 1 ≤ 210) ?_ ?_
  · rw [hper_nat]; norm_num
  · intro r hr
    have h := hrem_nat r hr
    have hr_cast :
        ((25 * ((Finset.Icc 2 r.val).filter (fun t ↦ Nat.Coprime t 210)).card : ℕ) : ℝ) ≤
          ((6 * r.val : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr_cast
    linarith

/-- Medium-threshold coprime partner bound for `n ≥ 300` and `n / 16 ≤ m < n / 2` (equivalently
`2 * m < n`). Splits into `[n / 16, n / 4)` using modulus `M = 105` and `[n / 4, n / 2)` using
modulus `M = 3`. -/
theorem le_card_filter_coprimeIntervalLB_of_div_sixteen_le {n m : ℕ}
    (hn : 300 ≤ n) (hm_lo : n / 16 ≤ m) (hm_hi : 2 * m < n) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge300 : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hm4 : n / 4 ≤ m
  · have ht0 : ∀ t ≥ 2, Nat.Coprime t (2 * 3) → 5 ≤ t := by
      have hsmall : ∀ t ∈ Finset.Ico 2 5, ¬ Nat.Coprime t (2 * 3) := by decide
      intro t ht hc
      by_contra hlt
      exact hsmall t (Finset.mem_Ico.mpr ⟨ht, by omega⟩) hc
    have hhead_list : (Finset.Ico 5 31).filter Nat.Prime = {5, 7, 11, 13, 17, 19, 23, 29} := by
      decide
    have hhead_sum :
        (∑ p ∈ (Finset.Ico 5 31).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤ (85 / 1000 : ℝ) := by
      rw [hhead_list]
      norm_num
    have hp_head : ∀ p ∈ (Finset.Ico 5 31).filter Nat.Prime,
        (n : ℝ) / (p : ℝ) + 1 ≤ (11 / 10 : ℝ) * ((n : ℝ) / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
      have hp_lt : p < 31 := (Finset.mem_Ico.mp hp_ico).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_r : (p : ℝ) ≤ 30 := by exact_mod_cast (by omega : p ≤ 30)
      have h1_le : (1 : ℝ) ≤ (1 / 10 : ℝ) * ((n : ℝ) / (p : ℝ)) := by
        rw [show (1 / 10 : ℝ) * ((n : ℝ) / (p : ℝ)) = (n : ℝ) / (10 * (p : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have hcop_lb : (2 / 3 : ℝ) * (n : ℝ) - (1 : ℕ) ≤ (coprimeMoebiusLB n 3 : ℝ) := by
      have hpf : (3 : ℕ).primeFactors = {3} := (by decide : Nat.Prime 3).primeFactors
      have hlb_eq : coprimeMoebiusLB n 3 = (2 * n) / 3 := by
        rw [coprimeMoebiusLB_of_ne_one n (by decide), hpf, Finset.prod_singleton,
          Finset.card_singleton, Nat.totient_prime (by decide)]
        norm_num
        rw [mul_comm]
      rw [hlb_eq]
      have hlt : 2 * n < 3 * ((2 * n) / 3 + 1) :=
        Nat.lt_mul_div_succ (2 * n) (by norm_num : 0 < 3)
      have hlt_r : ((2 * n : ℕ) : ℝ) < ((3 * ((2 * n) / 3 + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      push_cast at hlt_r
      linarith
    have hbad_prime : ∀ i ∈ (Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) 3 ∧ (2 * i + 1).Prime ∧
          coprimeIntervalLB n (2 * i + 1) < n - m),
        2 * i + 1 ∈ (∅ : Finset ℕ) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hi_cop, hi_pr, hi_lt⟩
      have hge5 : 5 ≤ 2 * i + 1 := by
        have h21 : 2 ≤ 2 * i + 1 := hi_pr.two_le
        have hnot3 : 2 * i + 1 ≠ 3 := by
          intro h3
          rw [h3] at hi_cop
          revert hi_cop
          decide
        have hne2 : 2 * i + 1 ≠ 2 := by omega
        have hne4 : 2 * i + 1 ≠ 4 := by omega
        omega
      have hu_lt := (coprimeUnionLB_le_coprimeIntervalLB n (2 * i + 1)).trans_lt hi_lt
      rw [coprimeUnionLB_def, primeCeilSum_prime n hi_pr] at hu_lt
      have hdiv_ge : m + 1 ≤ (n + (2 * i + 1) - 1) / (2 * i + 1) := by omega
      have hmul : (m + 1) * (2 * i + 1) ≤ n + (2 * i + 1) - 1 :=
        (Nat.le_div_iff_mul_le hi_pr.pos).mp hdiv_ge
      have hmul' : (2 * i + 1) * m + (2 * i + 1) ≤ n + (2 * i + 1) - 1 := by
        have : (2 * i + 1) * m + (2 * i + 1) = (m + 1) * (2 * i + 1) := by ring
        linarith
      have hpm : (2 * i + 1) * m ≤ n - 1 := by omega
      have h5m : 5 * m ≤ (2 * i + 1) * m := Nat.mul_le_mul_right m hge5
      omega
    have hx_lo : (6 / 25 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      have hm_nat : n ≤ 4 * m + 3 := by omega
      have hm_r : (n : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast hm_nat
      rw [le_div_iff₀ hn_pos]
      nlinarith
    have hx_hi : (m : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) := by
      have hm_r : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
      rw [div_le_iff₀ hn_pos]
      linarith
    have hquad : (8 / 100 : ℝ) < ((199 / 300 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) :=
      mul_sub_gt_of_endpoints (by norm_num) hx_lo hx_hi (by norm_num) (by norm_num)
    have hline_ineq :
        2 * (1 / 3 : ℝ) * (11 / 10 : ℝ) * (85 / 1000 : ℝ) +
          2 * (1 / 3 : ℝ) * (1 + 2 / ((5 : ℕ) : ℝ)) *
            (1 / (36 * (((5 : ℕ) : ℝ) - 1)) + 1 / (36 * ((5 : ℕ) : ℝ))) +
          (((1 : ℕ) : ℝ) + ((∅ : Finset ℕ).card : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ) <
        ((2 / 3 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) := by
      have h1 : (((1 : ℕ) : ℝ) + ((∅ : Finset ℕ).card : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ) ≤
          (1 / 300 : ℝ) * ((m : ℝ) / (n : ℝ)) := by
        simp only [Nat.cast_one, Finset.card_empty, Nat.cast_zero, add_zero, one_mul]
        have hpos : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
        have hdiv : ((m : ℝ) / (n : ℝ)) / (n : ℝ) ≤ ((m : ℝ) / (n : ℝ)) / 300 :=
          div_le_div_of_nonneg_left hpos (by positivity) hn_ge300
        linarith
      have hlhs :
          2 * (1 / 3 : ℝ) * (11 / 10 : ℝ) * (85 / 1000 : ℝ) +
            2 * (1 / 3 : ℝ) * (1 + 2 / ((5 : ℕ) : ℝ)) *
              (1 / (36 * (((5 : ℕ) : ℝ) - 1)) + 1 / (36 * ((5 : ℕ) : ℝ))) ≤ (8 / 100 : ℝ) := by
        norm_num
      have hsplit_q :
          ((199 / 300 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) +
            (1 / 300 : ℝ) * ((m : ℝ) / (n : ℝ)) =
          ((2 / 3 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) := by ring
      linarith
    exact le_card_filter_coprimeIntervalLB_of_medium_params (M := 3) (t₀ := 5) (C := 31) (J := 5)
      (K_lb := 1) (α := 1 / 3) (ρ := 2 / 3) (c_head := 11 / 10) (S_head := 85 / 1000)
      (badPrimes := ∅) hn1 hm1 hm_lt ⟨1, rfl⟩ le_rfl (by omega) rfl (by norm_num) (by norm_num)
      ht0 card_Icc_coprime_six_le hp_head hhead_sum hcop_lb hbad_prime hline_ineq
  · have ht0 : ∀ t ≥ 2, Nat.Coprime t (2 * 105) → 11 ≤ t := by
      have hsmall : ∀ t ∈ Finset.Ico 2 11, ¬ Nat.Coprime t (2 * 105) := by decide
      intro t ht hc
      by_contra hlt
      exact hsmall t (Finset.mem_Ico.mpr ⟨ht, by omega⟩) hc
    have hhead_list : (Finset.Ico 11 31).filter Nat.Prime = {11, 13, 17, 19, 23, 29} := by
      decide
    have hhead_sum :
        (∑ p ∈ (Finset.Ico 11 31).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤ (24 / 1000 : ℝ) := by
      rw [hhead_list]
      norm_num
    have hp_head : ∀ p ∈ (Finset.Ico 11 31).filter Nat.Prime,
        (n : ℝ) / (p : ℝ) + 1 ≤ (11 / 10 : ℝ) * ((n : ℝ) / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
      have hp_lt : p < 31 := (Finset.mem_Ico.mp hp_ico).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_r : (p : ℝ) ≤ 30 := by exact_mod_cast (by omega : p ≤ 30)
      have h1_le : (1 : ℝ) ≤ (1 / 10 : ℝ) * ((n : ℝ) / (p : ℝ)) := by
        rw [show (1 / 10 : ℝ) * ((n : ℝ) / (p : ℝ)) = (n : ℝ) / (10 * (p : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have hcop_lb : (16 / 35 : ℝ) * (n : ℝ) - (7 : ℕ) ≤ (coprimeMoebiusLB n 105 : ℝ) := by
      have hpf : (105 : ℕ).primeFactors = {3, 5, 7} := by
        rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num,
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors,
          (by decide : Nat.Prime 7).primeFactors]
        decide
      have hR : (∏ p ∈ (105 : ℕ).primeFactors, p) = 105 := by rw [hpf]; decide
      have htot : (∏ p ∈ (105 : ℕ).primeFactors, p).totient = 48 := by
        rw [hR, show (105 : ℕ) = 3 * (5 * 7) by norm_num,
          Nat.totient_mul (by decide), Nat.totient_mul (by decide),
          Nat.totient_prime (by decide), Nat.totient_prime (by decide),
          Nat.totient_prime (by decide)]
      have hcard : (105 : ℕ).primeFactors.card = 3 := by rw [hpf]; decide
      have hlb_eq : coprimeMoebiusLB n 105 = (n * 48) / 105 - 6 := by
        rw [coprimeMoebiusLB_of_ne_one n (by decide), htot, hR, hcard]
        norm_num
      rw [hlb_eq]
      have hlt : n * 48 < 105 * ((n * 48) / 105 + 1) :=
        Nat.lt_mul_div_succ (n * 48) (by norm_num : 0 < 105)
      have hlt_r : ((n * 48 : ℕ) : ℝ) < ((105 * ((n * 48) / 105 + 1) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hlt
      push_cast at hlt_r
      have hsub_nat : (n * 48) / 105 ≤ (n * 48) / 105 - 6 + 6 := by omega
      have hsub_le : (((n * 48) / 105 : ℕ) : ℝ) ≤ ((((n * 48) / 105 - 6 : ℕ)) : ℝ) + 6 := by
        exact_mod_cast hsub_nat
      push_cast
      linarith
    have hbad_prime : ∀ i ∈ (Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) 105 ∧ (2 * i + 1).Prime ∧
          coprimeIntervalLB n (2 * i + 1) < n - m),
        2 * i + 1 ∈ ({11, 13} : Finset ℕ) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hi_cop, hi_pr, hi_lt⟩
      have hcop2 : Nat.Coprime (2 * i + 1) (2 * 105) :=
        Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ⟨i, by omega⟩) hi_cop
      have hge11 : 11 ≤ 2 * i + 1 := ht0 (2 * i + 1) hi_pr.two_le hcop2
      have hu_lt := (coprimeUnionLB_le_coprimeIntervalLB n (2 * i + 1)).trans_lt hi_lt
      rw [coprimeUnionLB_def, primeCeilSum_prime n hi_pr] at hu_lt
      have hdiv_ge : m + 1 ≤ (n + (2 * i + 1) - 1) / (2 * i + 1) := by omega
      have hmul : (m + 1) * (2 * i + 1) ≤ n + (2 * i + 1) - 1 :=
        (Nat.le_div_iff_mul_le hi_pr.pos).mp hdiv_ge
      have hmul' : (2 * i + 1) * m + (2 * i + 1) ≤ n + (2 * i + 1) - 1 := by
        have : (2 * i + 1) * m + (2 * i + 1) = (m + 1) * (2 * i + 1) := by ring
        linarith
      have hpm : (2 * i + 1) * m ≤ n - 1 := by omega
      have hlt17 : 2 * i + 1 < 17 := by
        by_contra hge17
        have h17m : 17 * m ≤ (2 * i + 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hodd : Odd (2 * i + 1) := ⟨i, by omega⟩
      have hne15 : 2 * i + 1 ≠ 15 := fun h15 ↦ by
        rw [h15] at hi_pr; exact absurd hi_pr (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hodd with ⟨k, hk⟩
      omega
    have hx_lo : (1 / 17 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      have hm_nat : n ≤ 16 * m + 15 := by omega
      have hm_r : (n : ℝ) ≤ 16 * (m : ℝ) + 15 := by exact_mod_cast hm_nat
      rw [le_div_iff₀ hn_pos]
      nlinarith
    have hx_hi : (m : ℝ) / (n : ℝ) ≤ (1 / 4 : ℝ) := by
      have hm_r : 4 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * m ≤ n)
      rw [div_le_iff₀ hn_pos]
      linarith
    have hquad : (21 / 1000 : ℝ) <
        ((16 / 35 - 3 / 100 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) :=
      mul_sub_gt_of_endpoints (by norm_num) hx_lo hx_hi (by norm_num) (by norm_num)
    have hcard_bp : ({11, 13} : Finset ℕ).card = 2 := by decide
    have hline_ineq :
        2 * (6 / 25 : ℝ) * (11 / 10 : ℝ) * (24 / 1000 : ℝ) +
          2 * (6 / 25 : ℝ) * (1 + 2 / ((11 : ℕ) : ℝ)) *
            (1 / (36 * (((5 : ℕ) : ℝ) - 1)) + 1 / (36 * ((5 : ℕ) : ℝ))) +
          (((7 : ℕ) : ℝ) + (({11, 13} : Finset ℕ).card : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ) <
        ((16 / 35 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) := by
      rw [hcard_bp]
      have h1 : (((7 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ) ≤
          (3 / 100 : ℝ) * ((m : ℝ) / (n : ℝ)) := by
        rw [div_le_iff₀ hn_pos]
        have : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
        push_cast
        nlinarith
      have hlhs :
          2 * (6 / 25 : ℝ) * (11 / 10 : ℝ) * (24 / 1000 : ℝ) +
            2 * (6 / 25 : ℝ) * (1 + 2 / ((11 : ℕ) : ℝ)) *
              (1 / (36 * (((5 : ℕ) : ℝ) - 1)) + 1 / (36 * ((5 : ℕ) : ℝ))) ≤ (21 / 1000 : ℝ) := by
        norm_num
      have hsplit_q :
          ((16 / 35 - 3 / 100 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) +
            (3 / 100 : ℝ) * ((m : ℝ) / (n : ℝ)) =
          ((16 / 35 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) := by ring
      linarith
    exact le_card_filter_coprimeIntervalLB_of_medium_params (M := 105) (t₀ := 11) (C := 31)
      (J := 5) (K_lb := 7) (α := 6 / 25) (ρ := 16 / 35) (c_head := 11 / 10)
      (S_head := 24 / 1000) (badPrimes := {11, 13})
      hn1 hm1 hm_lt ⟨52, rfl⟩ (by omega) (by omega) rfl (by norm_num) (by norm_num)
      ht0 card_Icc_coprime_twoHundredTen_le hp_head hhead_sum hcop_lb hbad_prime hline_ineq

/-- Medium-threshold coprime partner bound for `n ≥ 6000` and `n / 33 ≤ m < n / 2` (equivalently
`2 * m < n`). Delegates `n / 16 ≤ m` to `le_card_filter_coprimeIntervalLB_of_div_sixteen_le`
and handles `n / 33 ≤ m < n / 16` via modulus `M = 15015` (reusing the `D = 210` density bound
since `210 ∣ 30030`). -/
theorem le_card_filter_coprimeIntervalLB_of_div_thirtyThree_le {n m : ℕ}
    (hn : 6000 ≤ n) (hm_lo : n / 33 ≤ m) (hm_hi : 2 * m < n) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  by_cases hm16 : n / 16 ≤ m
  · exact le_card_filter_coprimeIntervalLB_of_div_sixteen_le (by omega) hm16 hm_hi
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge6000 : (6000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht0 : ∀ t ≥ 2, Nat.Coprime t (2 * 15015) → 17 ≤ t := by
    have hsmall : ∀ t ∈ Finset.Ico 2 17, ¬ Nat.Coprime t (2 * 15015) := by decide
    intro t ht hc
    by_contra hlt
    exact hsmall t (Finset.mem_Ico.mpr ⟨ht, by omega⟩) hc
  have halpha : ∀ K ≥ 1,
      (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 15015))).card : ℝ) ≤
        (6 / 25 : ℝ) * (K : ℝ) := by
    intro K hK
    have hsub : (Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 15015)) ⊆
        (Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 105)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_icc, ht_cop⟩
      exact Finset.mem_filter.mpr ⟨ht_icc, ht_cop.coprime_dvd_right ⟨143, by norm_num⟩⟩
    exact (by exact_mod_cast Finset.card_le_card hsub :
      (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 15015))).card : ℝ) ≤
        (((Finset.Icc 2 K).filter (fun t ↦ Nat.Coprime t (2 * 105))).card : ℝ)).trans
      (card_Icc_coprime_twoHundredTen_le K hK)
  have hhead_list : (Finset.Ico 17 61).filter Nat.Prime =
      {17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} := by decide
  have hhead_sum :
      (∑ p ∈ (Finset.Ico 17 61).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤ (135 / 10000 : ℝ) := by
    rw [hhead_list]
    norm_num
  have hp_head : ∀ p ∈ (Finset.Ico 17 61).filter Nat.Prime,
      (n : ℝ) / (p : ℝ) + 1 ≤ (101 / 100 : ℝ) * ((n : ℝ) / (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    have hp_lt : p < 61 := (Finset.mem_Ico.mp hp_ico).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp_r : (p : ℝ) ≤ 60 := by exact_mod_cast (by omega : p ≤ 60)
    have h1_le : (1 : ℝ) ≤ (1 / 100 : ℝ) * ((n : ℝ) / (p : ℝ)) := by
      rw [show (1 / 100 : ℝ) * ((n : ℝ) / (p : ℝ)) = (n : ℝ) / (100 * (p : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcop_lb : (384 / 1001 : ℝ) * (n : ℝ) - (31 : ℕ) ≤ (coprimeMoebiusLB n 15015 : ℝ) := by
    have hpf : (15015 : ℕ).primeFactors = {3, 5, 7, 11, 13} := by
      rw [show (15015 : ℕ) = 3 * (5 * (7 * (11 * 13))) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors,
        (by decide : Nat.Prime 7).primeFactors, (by decide : Nat.Prime 11).primeFactors,
        (by decide : Nat.Prime 13).primeFactors]
      decide
    have hR : (∏ p ∈ (15015 : ℕ).primeFactors, p) = 15015 := by rw [hpf]; decide
    have htot : (∏ p ∈ (15015 : ℕ).primeFactors, p).totient = 5760 := by
      rw [hR, show (15015 : ℕ) = 3 * (5 * (7 * (11 * 13))) by norm_num,
        Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_prime (by decide), Nat.totient_prime (by decide),
        Nat.totient_prime (by decide), Nat.totient_prime (by decide),
        Nat.totient_prime (by decide)]
    have hcard : (15015 : ℕ).primeFactors.card = 5 := by rw [hpf]; decide
    have hlb_eq : coprimeMoebiusLB n 15015 = (n * 5760) / 15015 - 30 := by
      rw [coprimeMoebiusLB_of_ne_one n (by decide), htot, hR, hcard]
      norm_num
    rw [hlb_eq]
    have hlt : n * 5760 < 15015 * ((n * 5760) / 15015 + 1) :=
      Nat.lt_mul_div_succ (n * 5760) (by norm_num : 0 < 15015)
    have hlt_r : ((n * 5760 : ℕ) : ℝ) < ((15015 * ((n * 5760) / 15015 + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt
    push_cast at hlt_r
    have hsub_nat : (n * 5760) / 15015 ≤ (n * 5760) / 15015 - 30 + 30 := by omega
    have hsub_le : (((n * 5760) / 15015 : ℕ) : ℝ) ≤
        ((((n * 5760) / 15015 - 30 : ℕ)) : ℝ) + 30 := by
      exact_mod_cast hsub_nat
    push_cast
    linarith
  have hbad_prime : ∀ i ∈ (Finset.range n).filter
      (fun i ↦ Nat.Coprime (2 * i + 1) 15015 ∧ (2 * i + 1).Prime ∧
        coprimeIntervalLB n (2 * i + 1) < n - m),
      2 * i + 1 ∈ ({17, 19, 23, 29, 31} : Finset ℕ) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hi_cop, hi_pr, hi_lt⟩
    have hcop2 : Nat.Coprime (2 * i + 1) (2 * 15015) :=
      Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ⟨i, by omega⟩) hi_cop
    have hge17 : 17 ≤ 2 * i + 1 := ht0 (2 * i + 1) hi_pr.two_le hcop2
    have hu_lt := (coprimeUnionLB_le_coprimeIntervalLB n (2 * i + 1)).trans_lt hi_lt
    rw [coprimeUnionLB_def, primeCeilSum_prime n hi_pr] at hu_lt
    have hdiv_ge : m + 1 ≤ (n + (2 * i + 1) - 1) / (2 * i + 1) := by omega
    have hmul : (m + 1) * (2 * i + 1) ≤ n + (2 * i + 1) - 1 :=
      (Nat.le_div_iff_mul_le hi_pr.pos).mp hdiv_ge
    have hmul' : (2 * i + 1) * m + (2 * i + 1) ≤ n + (2 * i + 1) - 1 := by
      have : (2 * i + 1) * m + (2 * i + 1) = (m + 1) * (2 * i + 1) := by ring
      linarith
    have hpm : (2 * i + 1) * m ≤ n - 1 := by omega
    have hlt37 : 2 * i + 1 < 37 := by
      by_contra hge37
      have h37m : 37 * m ≤ (2 * i + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hodd : Odd (2 * i + 1) := ⟨i, by omega⟩
    have hne21 : 2 * i + 1 ≠ 21 := fun h ↦ absurd (h ▸ hi_pr) (by decide)
    have hne25 : 2 * i + 1 ≠ 25 := fun h ↦ absurd (h ▸ hi_pr) (by decide)
    have hne27 : 2 * i + 1 ≠ 27 := fun h ↦ absurd (h ▸ hi_pr) (by decide)
    have hne33 : 2 * i + 1 ≠ 33 := fun h ↦ absurd (h ▸ hi_pr) (by decide)
    have hne35 : 2 * i + 1 ≠ 35 := fun h ↦ absurd (h ▸ hi_pr) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hodd with ⟨k, hk⟩
    omega
  have hx_lo : (1 / 34 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
    have hm_nat : n ≤ 33 * m + 32 := by omega
    have hm_r : (n : ℝ) ≤ 33 * (m : ℝ) + 32 := by exact_mod_cast hm_nat
    rw [le_div_iff₀ hn_pos]
    nlinarith
  have hx_hi : (m : ℝ) / (n : ℝ) ≤ (1 / 16 : ℝ) := by
    have hm_r : 16 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 * m ≤ n)
    rw [div_le_iff₀ hn_pos]
    linarith
  have hquad : (1 / 100 : ℝ) <
      ((384 / 1001 - 3 / 500 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) :=
    mul_sub_gt_of_endpoints (by norm_num) hx_lo hx_hi (by norm_num) (by norm_num)
  have hcard_bp : ({17, 19, 23, 29, 31} : Finset ℕ).card = 5 := by decide
  have hline_ineq :
      2 * (6 / 25 : ℝ) * (101 / 100 : ℝ) * (135 / 10000 : ℝ) +
        2 * (6 / 25 : ℝ) * (1 + 2 / ((17 : ℕ) : ℝ)) *
          (1 / (36 * (((10 : ℕ) : ℝ) - 1)) + 1 / (36 * ((10 : ℕ) : ℝ))) +
        (((31 : ℕ) : ℝ) + (({17, 19, 23, 29, 31} : Finset ℕ).card : ℝ)) *
          ((m : ℝ) / (n : ℝ)) / (n : ℝ) <
      ((384 / 1001 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) := by
    rw [hcard_bp]
    have h1 : (((31 : ℕ) : ℝ) + ((5 : ℕ) : ℝ)) * ((m : ℝ) / (n : ℝ)) / (n : ℝ) ≤
        (3 / 500 : ℝ) * ((m : ℝ) / (n : ℝ)) := by
      rw [div_le_iff₀ hn_pos]
      have : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
      push_cast
      nlinarith
    have hlhs :
        2 * (6 / 25 : ℝ) * (101 / 100 : ℝ) * (135 / 10000 : ℝ) +
          2 * (6 / 25 : ℝ) * (1 + 2 / ((17 : ℕ) : ℝ)) *
            (1 / (36 * (((10 : ℕ) : ℝ) - 1)) + 1 / (36 * ((10 : ℕ) : ℝ))) ≤ (1 / 100 : ℝ) := by
      norm_num
    have hsplit_q :
        ((384 / 1001 - 3 / 500 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) +
          (3 / 500 : ℝ) * ((m : ℝ) / (n : ℝ)) =
        ((384 / 1001 : ℝ) - (m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) := by ring
    linarith
  exact le_card_filter_coprimeIntervalLB_of_medium_params (M := 15015) (t₀ := 17) (C := 61)
    (J := 10) (K_lb := 31) (α := 6 / 25) (ρ := 384 / 1001) (c_head := 101 / 100)
    (S_head := 135 / 10000) (badPrimes := {17, 19, 23, 29, 31})
    hn1 hm1 hm_lt ⟨7507, rfl⟩ (by omega) (by omega) rfl (by norm_num) (by norm_num)
    ht0 halpha hp_head hhead_sum hcop_lb hbad_prime hline_ineq

end Nat
