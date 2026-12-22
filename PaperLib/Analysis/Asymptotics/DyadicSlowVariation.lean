module

public import PaperLib.Analysis.Asymptotics.RegularVariation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Dyadic Ratio Asymptotics and Geometric Sum Bounds for Slowly Varying Functions

This module develops dyadic block ratio bounds and geometric sum and tail-sum estimates for Borel
measurable slowly varying functions on top of `PaperLib.Analysis.Asymptotics.RegularVariation`.

## Main declarations

- Uniform dyadic ratio asymptotics:
  `Asymptotics.IsSlowlyVarying.eventually_pos_pow_two`,
  `Asymptotics.IsSlowlyVarying.eventually_pos_nat`,
  `Asymptotics.IsSlowlyVarying.eventually_abs_div_pow_two_sub_one_lt`,
  `Asymptotics.IsSlowlyVarying.eventually_abs_div_pow_two_sub_one_le`,
  `Asymptotics.IsSlowlyVarying.eventually_div_pow_two_mem_Icc`,
  `Asymptotics.IsSlowlyVarying.eventually_dyadic_mul_le`,
  `Asymptotics.IsSlowlyVarying.tendsto_sSup_div_pow_two`,
  `Asymptotics.IsSlowlyVarying.tendsto_sInf_div_pow_two`,
  `Asymptotics.IsSlowlyVarying.exists_dyadic_ratio_bounds_ge`,
  `Asymptotics.IsSlowlyVarying.dyadic_ratio_bounds_nat`,
  `Asymptotics.IsSlowlyVarying.dyadic_ratio_bounds`,
  `Asymptotics.IsSlowlyVarying.dyadic_ratio_bounds_of_bdd`,
  `Asymptotics.IsSlowlyVarying.dyadic_ratio_bounds_of_continuousOn`.
- Dyadic geometric sum bounds for positive exponents ($r > 0$):
  `Asymptotics.IsSlowlyVarying.exists_dyadic_sum_range_bounds_ge`,
  `Asymptotics.IsSlowlyVarying.exists_dyadic_sum_Icc_bounds_ge`,
  `Asymptotics.IsSlowlyVarying.dyadic_sum_range_bounds`,
  `Asymptotics.IsSlowlyVarying.dyadic_sum_Icc_bounds`.
- Dyadic tail-sum summability and bounds for negative exponents ($r < 0$):
  `Asymptotics.IsSlowlyVarying.summable_pow_two_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.summable_pow_two_rpow_mul_add`,
  `Asymptotics.IsSlowlyVarying.summable_pow_two_rpow_mul_Ici`,
  `Asymptotics.IsSlowlyVarying.hasSum_pow_two_rpow_mul_add`,
  `Asymptotics.tsum_subtype_Ici_pow_two_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.hasSum_subtype_Ici_pow_two_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.exists_dyadic_tail_sum_bounds_ge`,
  `Asymptotics.IsSlowlyVarying.dyadic_tail_sum_bounds`,
  `Asymptotics.IsSlowlyVarying.dyadic_tail_sum_Ici_bounds`.
- Non-vacuity and negative witnesses:
  `Asymptotics.isSlowlyVarying_log_max_two`,
  `Asymptotics.dyadic_slow_variation_witness_const`,
  `Asymptotics.dyadic_slow_variation_witness_log`,
  `Asymptotics.not_tendsto_sSup_div_pow_two_exp`,
  `Asymptotics.not_dyadic_ratio_bounds_exp`,
  `Asymptotics.not_summable_pow_two_rpow_mul_exp`.

## References

* Yi Wu, Xuejun Wang, *The von Bahr-Esseen type inequality under sub-linear expectations and
  applications*, arXiv:2312.08781 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Asymptotics

/-! ### 1. Uniform Dyadic Ratio Asymptotics -/

/-- A slowly varying function at $+\infty$ is eventually strictly positive along dyadic powers
$2^k$. -/
lemma IsSlowlyVarying.eventually_pos_pow_two {l : ℝ → ℝ} (hl : IsSlowlyVarying l) :
    ∀ᶠ k : ℕ in atTop, 0 < l ((2 : ℝ) ^ k) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually hl.1

/-- A slowly varying function at $+\infty$ is eventually strictly positive along natural numbers
$n \in \mathbb{N}$. -/
lemma IsSlowlyVarying.eventually_pos_nat {l : ℝ → ℝ} (hl : IsSlowlyVarying l) :
    ∀ᶠ n : ℕ in atTop, 0 < l (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually hl.1

/-- For a Borel measurable slowly varying function $l$ and any $\varepsilon > 0$, eventually in
$k \in \mathbb{N}$ one has $l(2^k) > 0$ and $|l(x) / l(2^k) - 1| < \varepsilon$ uniformly on the
closed dyadic interval $[2^k, 2^{k+1}]$. -/
theorem IsSlowlyVarying.eventually_abs_div_pow_two_sub_one_lt {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), |l x / l ((2 : ℝ) ^ k) - 1| < ε := by
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hl.tendstoUniformlyOn_div hmeas zero_lt_one (b := 2)) ε hε
  filter_upwards [hpow.eventually hl.1, hpow.eventually hunif] with k hk_pos hk_unif
  refine ⟨hk_pos, fun x hx ↦ ?_⟩
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hc_mem : x / (2 : ℝ) ^ k ∈ Icc (1 : ℝ) 2 := by
    refine ⟨(one_le_div h2k_pos).mpr hx.1, (div_le_iff₀ h2k_pos).mpr ?_⟩
    have hx2 := hx.2
    rw [pow_succ'] at hx2
    exact hx2
  have hdist := hk_unif (x / (2 : ℝ) ^ k) hc_mem
  rw [div_mul_cancel₀ _ h2k_pos.ne', Real.dist_eq, abs_sub_comm] at hdist
  exact hdist

/-- For a Borel measurable slowly varying function $l$ and any $\varepsilon > 0$, eventually in
$k \in \mathbb{N}$ one has $l(2^k) > 0$ and $|l(x) / l(2^k) - 1| \le \varepsilon$ uniformly on
the dyadic interval $[2^k, 2^{k+1})$. -/
theorem IsSlowlyVarying.eventually_abs_div_pow_two_sub_one_le {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), |l x / l ((2 : ℝ) ^ k) - 1| ≤ ε :=
  (hl.eventually_abs_div_pow_two_sub_one_lt hmeas hε).mono fun _ ⟨hpos, hk⟩ ↦
    ⟨hpos, fun x hx ↦ (hk x (Ico_subset_Icc_self hx)).le⟩

/-- For a Borel measurable slowly varying function $l$ and any $\varepsilon > 0$, eventually in
$k \in \mathbb{N}$ one has $l(2^k) > 0$ and $l(x) / l(2^k) \in [1 - \varepsilon, 1 + \varepsilon]$
for all $x \in [2^k, 2^{k+1})$. -/
theorem IsSlowlyVarying.eventually_div_pow_two_mem_Icc {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        l x / l ((2 : ℝ) ^ k) ∈ Icc (1 - ε) (1 + ε) := by
  refine (hl.eventually_abs_div_pow_two_sub_one_le hmeas hε).mono fun k ⟨hpos, hk⟩ ↦
    ⟨hpos, fun x hx ↦ ?_⟩
  have habs := abs_sub_le_iff.mp (hk x hx)
  exact ⟨by linarith, by linarith⟩

/-- For a Borel measurable slowly varying function $l$ and any $\varepsilon > 0$, eventually in
$k \in \mathbb{N}$ one has $l(2^k) > 0$ and
$(1 - \varepsilon) l(2^k) \le l(x) \le (1 + \varepsilon) l(2^k)$ for all $x \in [2^k, 2^{k+1})$. -/
theorem IsSlowlyVarying.eventually_dyadic_mul_le {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        (1 - ε) * l ((2 : ℝ) ^ k) ≤ l x ∧ l x ≤ (1 + ε) * l ((2 : ℝ) ^ k) := by
  refine (hl.eventually_div_pow_two_mem_Icc hmeas hε).mono fun k ⟨hpos, hk⟩ ↦
    ⟨hpos, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hk x hx
  exact ⟨(le_div_iff₀ hpos).mp hlo, (div_le_iff₀ hpos).mp hhi⟩

/-- Dyadic block supremum ratio convergence: for Borel measurable slowly varying $l$,
$\sup_{x \in [2^k, 2^{k+1})} l(x) / l(2^k) \to 1$ as $k \to \infty$. -/
theorem IsSlowlyVarying.tendsto_sSup_div_pow_two {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) :
    Tendsto
      (fun k : ℕ ↦
        sSup ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) '' Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually_div_pow_two_mem_Icc hmeas (half_pos hε)] with k ⟨hk_pos, hk⟩
  have h1_mem : (1 : ℝ) ∈ (fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    refine ⟨(2 : ℝ) ^ k, ⟨le_rfl, ?_⟩, div_self hk_pos.ne'⟩
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [pow_succ']
    linarith
  have hne : ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).Nonempty := ⟨1, h1_mem⟩
  have hbdd : BddAbove ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
    ⟨1 + ε / 2, fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hk x hx).2⟩
  have hlo : 1 ≤ sSup ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := le_csSup hbdd h1_mem
  have hhi : sSup ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) ≤ 1 + ε / 2 :=
    csSup_le hne fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hk x hx).2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Dyadic block infimum ratio convergence: for Borel measurable slowly varying $l$,
$\inf_{x \in [2^k, 2^{k+1})} l(x) / l(2^k) \to 1$ as $k \to \infty$. -/
theorem IsSlowlyVarying.tendsto_sInf_div_pow_two {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) :
    Tendsto
      (fun k : ℕ ↦
        sInf ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) '' Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually_div_pow_two_mem_Icc hmeas (half_pos hε)] with k ⟨hk_pos, hk⟩
  have h1_mem : (1 : ℝ) ∈ (fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    refine ⟨(2 : ℝ) ^ k, ⟨le_rfl, ?_⟩, div_self hk_pos.ne'⟩
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [pow_succ']
    linarith
  have hne : ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).Nonempty := ⟨1, h1_mem⟩
  have hbdd : BddBelow ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
    ⟨1 - ε / 2, fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hk x hx).1⟩
  have hlo : 1 - ε / 2 ≤ sInf ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
    le_csInf hne fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hk x hx).1
  have hhi : sInf ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) ≤ 1 := csInf_le hbdd h1_mem
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhi)]
  linarith

/-- Unconditional asymptotic two-sided dyadic block bounds: for Borel measurable slowly varying
$l$, there exist $c_1, c_2 > 0$ and $K_0 \in \mathbb{N}$ such that $l(2^k) > 0$ and
$c_1 l(2^k) \le l(x) \le c_2 l(2^k)$ for all $k \ge K_0$ and $x \in [2^k, 2^{k+1})$. -/
theorem IsSlowlyVarying.exists_dyadic_ratio_bounds_ge {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        c₁ * l ((2 : ℝ) ^ k) ≤ l x ∧ l x ≤ c₂ * l ((2 : ℝ) ^ k) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hl.eventually_dyadic_mul_le hmeas (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨1 / 2, by norm_num, 3 / 2, by norm_num, K₀, fun k hk ↦ ?_⟩
  obtain ⟨hpos, hbound⟩ := hK₀ k hk
  refine ⟨hpos, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound x hx
  exact ⟨by linarith, by linarith⟩

/-- Global discrete dyadic ratio bounds for all $k \in \mathbb{N}$ and integers
$n \in [2^k, 2^{k+1})$ when $l(n) > 0$ for all natural numbers $n \ge 1$. -/
theorem IsSlowlyVarying.dyadic_ratio_bounds_nat {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) (hpos : ∀ n : ℕ, 1 ≤ n → 0 < l (n : ℝ)) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        c₁ * l ((2 : ℝ) ^ k) ≤ l (n : ℝ) ∧ l (n : ℝ) ≤ c₂ * l ((2 : ℝ) ^ k) := by
  obtain ⟨c₁₀, hc₁₀, c₂₀, hc₂₀, K₀, hK₀⟩ := hl.exists_dyadic_ratio_bounds_ge hmeas
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (K₀ + 1)).sigma fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))
  have hS_ne : S.Nonempty := ⟨⟨0, 1⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K₀), Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  let r : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ l (p.2 : ℝ) / l ((2 : ℝ) ^ p.1)
  have hr_pos : ∀ p ∈ S, 0 < r p := fun p hp ↦ by
    obtain ⟨_, hn⟩ := Finset.mem_sigma.mp hp
    have hn1 : 1 ≤ p.2 := Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hn).1
    have hpow_pos : 0 < l ((2 : ℝ) ^ p.1) := by
      simpa using hpos (2 ^ p.1) Nat.one_le_two_pow
    exact div_pos (hpos p.2 hn1) hpow_pos
  let c₁ : ℝ := min c₁₀ (S.inf' hS_ne r)
  let c₂ : ℝ := max c₂₀ (S.sup' hS_ne r)
  have hinf_pos : 0 < S.inf' hS_ne r := (Finset.lt_inf'_iff hS_ne).mpr hr_pos
  refine ⟨c₁, lt_min hc₁₀ hinf_pos, c₂, lt_max_of_lt_left hc₂₀, fun k ↦ ?_⟩
  have hk_pos : 0 < l ((2 : ℝ) ^ k) := by
    simpa using hpos (2 ^ k) Nat.one_le_two_pow
  refine ⟨hk_pos, fun n hn ↦ ?_⟩
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
  by_cases hk : K₀ ≤ k
  · have hmem : (n : ℝ) ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) :=
      ⟨by exact_mod_cast hn_lo, by exact_mod_cast hn_hi⟩
    obtain ⟨hlo, hhi⟩ := (hK₀ k hk).2 (n : ℝ) hmem
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hk_pos.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk_pos.le)⟩
  · have hk_mem : ⟨k, n⟩ ∈ S := Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_le hk)), hn⟩
    have h1 : c₁ ≤ r ⟨k, n⟩ := (min_le_right _ _).trans (Finset.inf'_le r hk_mem)
    have h2 : r ⟨k, n⟩ ≤ c₂ := (Finset.le_sup' r hk_mem).trans (le_max_right _ _)
    exact ⟨(le_div_iff₀ hk_pos).mp h1, (div_le_iff₀ hk_pos).mp h2⟩

/-- Global discrete dyadic ratio bounds for all $k \in \mathbb{N}$ and integers
$n \in [2^k, 2^{k+1})$ when $l(x) > 0$ for all $x > 0$. -/
theorem IsSlowlyVarying.dyadic_ratio_bounds {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) (hpos : ∀ x > (0 : ℝ), 0 < l x) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        c₁ * l ((2 : ℝ) ^ k) ≤ l (n : ℝ) ∧ l (n : ℝ) ≤ c₂ * l ((2 : ℝ) ^ k) :=
  hl.dyadic_ratio_bounds_nat hmeas fun n hn ↦ hpos (n : ℝ) (by exact_mod_cast hn)

/-- Global real-interval dyadic ratio bounds for all $k \in \mathbb{N}$ and
$x \in [2^k, 2^{k+1})$ when $l$ is bounded above and bounded away from $0$ on finite intervals
$[1, R)$. -/
theorem IsSlowlyVarying.dyadic_ratio_bounds_of_bdd {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    (hbdd : ∀ R ≥ (1 : ℝ), ∃ m > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ x ∈ Ico (1 : ℝ) R, m ≤ l x ∧ l x ≤ M) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        c₁ * l ((2 : ℝ) ^ k) ≤ l x ∧ l x ≤ c₂ * l ((2 : ℝ) ^ k) := by
  obtain ⟨c₁₀, hc₁₀, c₂₀, hc₂₀, K₀, hK₀⟩ := hl.exists_dyadic_ratio_bounds_ge hmeas
  have hR_ge : (1 : ℝ) ≤ (2 : ℝ) ^ K₀ := by exact_mod_cast Nat.one_le_two_pow (n := K₀)
  obtain ⟨m, hm, M, hM, hmM⟩ := hbdd ((2 : ℝ) ^ K₀) hR_ge
  let c₁ : ℝ := min c₁₀ (m / M)
  let c₂ : ℝ := max c₂₀ (M / m)
  refine ⟨c₁, lt_min hc₁₀ (div_pos hm hM), c₂, lt_max_of_lt_left hc₂₀, fun k ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · obtain ⟨hpos, hbound⟩ := hK₀ k hk
    refine ⟨hpos, fun x hx ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hbound x hx
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)⟩
  · have hlt : k < K₀ := Nat.lt_of_not_le hk
    have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
    have h2k_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ K₀ :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K₀ :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
    obtain ⟨hm_k, hM_k⟩ := hmM ((2 : ℝ) ^ k) ⟨h2k_ge, h2k_lt⟩
    have hk_pos : 0 < l ((2 : ℝ) ^ k) := hm.trans_le hm_k
    refine ⟨hk_pos, fun x hx ↦ ?_⟩
    obtain ⟨hm_x, hM_x⟩ := hmM x ⟨h2k_ge.trans hx.1, hx.2.trans_le h2k1_le⟩
    have hlo : (m / M) * l ((2 : ℝ) ^ k) ≤ l x := by
      calc (m / M) * l ((2 : ℝ) ^ k) ≤ (m / M) * M :=
            mul_le_mul_of_nonneg_left hM_k (div_pos hm hM).le
        _ = m := div_mul_cancel₀ m hM.ne'
        _ ≤ l x := hm_x
    have hhi : l x ≤ (M / m) * l ((2 : ℝ) ^ k) := by
      calc l x ≤ M := hM_x
        _ = (M / m) * m := (div_mul_cancel₀ M hm.ne').symm
        _ ≤ (M / m) * l ((2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hm_k (div_pos hM hm).le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hk_pos.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le)⟩

/-- Global real-interval dyadic ratio bounds for Borel measurable slowly varying functions that
are continuous and strictly positive on $[1, \infty)$. -/
theorem IsSlowlyVarying.dyadic_ratio_bounds_of_continuousOn {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    (hcont : ContinuousOn l (Ici (1 : ℝ))) (hpos : ∀ x ≥ (1 : ℝ), 0 < l x) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        c₁ * l ((2 : ℝ) ^ k) ≤ l x ∧ l x ≤ c₂ * l ((2 : ℝ) ^ k) := by
  refine hl.dyadic_ratio_bounds_of_bdd hmeas fun R hR ↦ ?_
  have hcomp : IsCompact (Icc (1 : ℝ) R) := isCompact_Icc
  have hne : (Icc (1 : ℝ) R).Nonempty := nonempty_Icc.mpr hR
  have hc_sub : ContinuousOn l (Icc (1 : ℝ) R) := hcont.mono Icc_subset_Ici_self
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hcomp.exists_isMinOn hne hc_sub
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := hcomp.exists_isMaxOn hne hc_sub
  refine ⟨l xmin, hpos xmin hxmin_mem.1, l xmax, hpos xmax hxmax_mem.1, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Icc (1 : ℝ) R := Ico_subset_Icc_self hx
  exact ⟨hxmin hx_mem, hxmax hx_mem⟩

/-! ### 2. Dyadic Geometric Sum Bounds -/

private lemma dyadic_potter_le_of_pos {l : ℝ → ℝ} (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    {r : ℝ} (hr : 0 < r) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ j ∈ Finset.Ico K₀ (k + 1),
        (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
          2 * ((2 : ℝ) ^ (-(r / 2))) ^ (k - j) * ((2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k)) := by
  obtain ⟨T, hT_pos, hpos, hpot⟩ := hl.exists_potter_bound hmeas one_lt_two (half_pos hr)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop T)
  let K₀ : ℕ := max 1 K₁
  refine ⟨K₀, le_max_left 1 K₁, fun k hk ↦ ?_⟩
  have hTk : T ≤ (2 : ℝ) ^ k :=
    (hK₁ K₀ (le_max_right 1 K₁)).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hlk_pos : 0 < l ((2 : ℝ) ^ k) := hpos ((2 : ℝ) ^ k) hTk
  refine ⟨hlk_pos, fun j hj ↦ ?_⟩
  obtain ⟨hK₀j, hjk_lt⟩ := Finset.mem_Ico.mp hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp hjk_lt
  have hTj : T ≤ (2 : ℝ) ^ j :=
    (hK₁ K₀ (le_max_right 1 K₁)).trans (pow_le_pow_right₀ (by norm_num) hK₀j)
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ j / (2 : ℝ) ^ k := div_pos h2j_pos h2k_pos
  have hu_le : (2 : ℝ) ^ j / (2 : ℝ) ^ k ≤ 1 :=
    (div_le_one h2k_pos).mpr (pow_le_pow_right₀ (by norm_num) hjk)
  have h_up := hpot ((2 : ℝ) ^ k) hTk ((2 : ℝ) ^ j) hTj
  rw [max_rpow_eq_of_le_one hu_pos hu_le (half_pos hr)] at h_up
  have hd : (2 : ℝ) ^ j / (2 : ℝ) ^ k = ((2 : ℝ) ^ (k - j))⁻¹ := by
    calc (2 : ℝ) ^ j / (2 : ℝ) ^ k
        = (2 : ℝ) ^ j / ((2 : ℝ) ^ j * (2 : ℝ) ^ (k - j)) := by
          rw [← pow_add, Nat.add_sub_of_le hjk]
      _ = ((2 : ℝ) ^ (k - j))⁻¹ := by
          rw [div_mul_eq_div_div, div_self h2j_pos.ne', one_div]
  rw [hd, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv] at h_up
  have hL_le : l ((2 : ℝ) ^ j) ≤ 2 * ((2 : ℝ) ^ (k - j)) ^ (r / 2) * l ((2 : ℝ) ^ k) :=
    (div_le_iff₀ hlk_pos).mp h_up
  have h_mul := mul_le_mul_of_nonneg_left hL_le (Real.rpow_pos_of_pos two_pos ((j : ℝ) * r)).le
  have hk_eq : (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hjk).symm
  have h_alg : (2 : ℝ) ^ ((j : ℝ) * r) * (2 * ((2 : ℝ) ^ (k - j)) ^ (r / 2) * l ((2 : ℝ) ^ k)) =
      2 * ((2 : ℝ) ^ (-(r / 2))) ^ (k - j) * ((2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k)) := by
    have hpow1 : ((2 : ℝ) ^ (k - j)) ^ (r / 2) = (2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (r / 2)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k - j), ← Real.rpow_mul (by norm_num)]
    have hpow2 : ((2 : ℝ) ^ (-(r / 2))) ^ (k - j) =
        (2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (-(r / 2))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(r / 2))) (k - j),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hpow1, hpow2, hk_eq]
    calc (2 : ℝ) ^ ((j : ℝ) * r) * (2 * (2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (r / 2)) * l ((2 : ℝ) ^ k))
        = 2 * ((2 : ℝ) ^ ((j : ℝ) * r) * (2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (r / 2))) *
            l ((2 : ℝ) ^ k) := by ring
      _ = 2 * ((2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (-(r / 2))) *
            (2 : ℝ) ^ (((j : ℝ) + ((k - j : ℕ) : ℝ)) * r)) * l ((2 : ℝ) ^ k) := by
          congr 2
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; ring
      _ = 2 * (2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (-(r / 2))) *
            ((2 : ℝ) ^ (((j : ℝ) + ((k - j : ℕ) : ℝ)) * r) * l ((2 : ℝ) ^ k)) := by ring
  exact h_mul.trans_eq h_alg

private lemma dyadic_potter_tail_le_of_neg {l : ℝ → ℝ} (hl : IsSlowlyVarying l)
    (hmeas : Measurable l) {r : ℝ} (hr : r < 0) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, 0 < l ((2 : ℝ) ^ k) ∧
      ∀ m : ℕ, (2 : ℝ) ^ (((k + m : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + m)) ≤
        2 * ((2 : ℝ) ^ (r / 2)) ^ m * ((2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k)) := by
  have hδ : 0 < (-r) / 2 := by linarith
  obtain ⟨T, hT_pos, hpos, hpot⟩ := hl.exists_potter_bound hmeas one_lt_two hδ
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop T)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hTk : T ≤ (2 : ℝ) ^ k := (hK₀ K₀ le_rfl).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hlk_pos : 0 < l ((2 : ℝ) ^ k) := hpos ((2 : ℝ) ^ k) hTk
  refine ⟨hlk_pos, fun m ↦ ?_⟩
  have hTkm : T ≤ (2 : ℝ) ^ (k + m) :=
    hTk.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k m))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hu : (2 : ℝ) ^ (k + m) / (2 : ℝ) ^ k = (2 : ℝ) ^ m := by
    rw [pow_add, mul_div_cancel_left₀ _ h2k_pos.ne']
  have hu_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + m) / (2 : ℝ) ^ k := by
    rw [hu]; exact_mod_cast Nat.one_le_two_pow (n := m)
  have h_up := hpot ((2 : ℝ) ^ k) hTk ((2 : ℝ) ^ (k + m)) hTkm
  rw [max_rpow_eq_of_one_le hu_ge hδ, hu] at h_up
  have hL_le : l ((2 : ℝ) ^ (k + m)) ≤ 2 * ((2 : ℝ) ^ m) ^ ((-r) / 2) * l ((2 : ℝ) ^ k) :=
    (div_le_iff₀ hlk_pos).mp h_up
  have h_mul := mul_le_mul_of_nonneg_left hL_le
    (Real.rpow_pos_of_pos two_pos (((k + m : ℕ) : ℝ) * r)).le
  have h_alg :
      (2 : ℝ) ^ (((k + m : ℕ) : ℝ) * r) * (2 * ((2 : ℝ) ^ m) ^ ((-r) / 2) * l ((2 : ℝ) ^ k)) =
        2 * ((2 : ℝ) ^ (r / 2)) ^ m * ((2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k)) := by
    have hpow1 : ((2 : ℝ) ^ m) ^ ((-r) / 2) = (2 : ℝ) ^ ((m : ℝ) * ((-r) / 2)) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
    have hpow2 : ((2 : ℝ) ^ (r / 2)) ^ m = (2 : ℝ) ^ ((m : ℝ) * (r / 2)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (r / 2)) m, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hpow1, hpow2, Nat.cast_add]
    calc (2 : ℝ) ^ (((k : ℝ) + m) * r) * (2 * (2 : ℝ) ^ ((m : ℝ) * ((-r) / 2)) * l ((2 : ℝ) ^ k))
        = 2 * ((2 : ℝ) ^ (((k : ℝ) + m) * r) * (2 : ℝ) ^ ((m : ℝ) * ((-r) / 2))) *
            l ((2 : ℝ) ^ k) := by ring
      _ = 2 * ((2 : ℝ) ^ ((m : ℝ) * (r / 2)) * (2 : ℝ) ^ ((k : ℝ) * r)) * l ((2 : ℝ) ^ k) := by
          congr 2
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; ring
      _ = 2 * (2 : ℝ) ^ ((m : ℝ) * (r / 2)) * ((2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k)) := by ring
  exact h_mul.trans_eq h_alg

private lemma sum_Ico_geom_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K₀ k : ℕ) :
    ∑ j ∈ Finset.Ico K₀ (k + 1), q ^ (k - j) ≤ (1 - q)⁻¹ := by
  have h_inj : ∀ a ∈ Finset.Ico K₀ (k + 1), ∀ b ∈ Finset.Ico K₀ (k + 1),
      k - a = k - b → a = b := fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_Ico.mp ha).2
    have hb' := (Finset.mem_Ico.mp hb).2
    omega
  have h_sub : (Finset.Ico K₀ (k + 1)).image (fun j ↦ k - j) ⊆ Finset.range (k + 1) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (by omega)
  calc ∑ j ∈ Finset.Ico K₀ (k + 1), q ^ (k - j)
      = ∑ m ∈ (Finset.Ico K₀ (k + 1)).image (fun j ↦ k - j), q ^ m :=
        (Finset.sum_image h_inj).symm
    _ ≤ ∑ m ∈ Finset.range (k + 1), q ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub fun m _ _ ↦ pow_nonneg hq0 m
    _ = (1 - q ^ (k + 1)) / (1 - q) := by
        rw [geom_sum_eq hq1.ne (k + 1), ← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 (k + 1))) (sub_pos.mpr hq1).le
    _ = (1 - q)⁻¹ := one_div (1 - q)

private lemma dyadic_sum_bounds_core {l : ℝ → ℝ} (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      0 < l ((2 : ℝ) ^ k) ∧
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ∧
      ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ∧
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ∧
      ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨K₀, hK₀_one, hK₀⟩ := dyadic_potter_le_of_pos hl hmeas hr
  let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)
  let q : ℝ := (2 : ℝ) ^ (-(r / 2))
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ha_top : Tendsto a atTop atTop := by
    have hcomp := (hl.tendsto_rpow_mul_atTop hmeas hr).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    refine hcomp.congr fun j ↦ ?_
    dsimp only [Function.comp_apply, a]
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
  let B : ℝ := |∑ j ∈ Finset.range K₀, a j| + |∑ j ∈ Finset.Ico 1 K₀, a j| + 1
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (ha_top.eventually_ge_atTop (2 * B))
  let k₀ : ℕ := max K₀ K₁
  have hk₀_one : 1 ≤ k₀ := hK₀_one.trans (le_max_left K₀ K₁)
  refine ⟨1 / 2, by norm_num, 1 / 2 + 2 * (1 - q)⁻¹, by positivity, k₀, hk₀_one, fun k hk ↦ ?_⟩
  have hk_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk
  have hk_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk
  obtain ⟨hlk_pos, hpot_k⟩ := hK₀ k hk_K₀
  have ha_k : 2 * B ≤ a k := hK₁ k hk_K₁
  have hsplit_range : ∑ j ∈ Finset.range (k + 1), a j =
      (∑ j ∈ Finset.range K₀, a j) + ∑ j ∈ Finset.Ico K₀ (k + 1), a j := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive a (Nat.zero_le K₀) (by omega)]
  have hIcc_eq : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext j; simp [Finset.mem_Icc, Finset.mem_Ico]
  have hsplit_Icc : ∑ j ∈ Finset.Icc 1 k, a j =
      (∑ j ∈ Finset.Ico 1 K₀, a j) + ∑ j ∈ Finset.Ico K₀ (k + 1), a j := by
    rw [hIcc_eq, ← Finset.sum_Ico_consecutive a hK₀_one (by omega)]
  have htail_lo : a k ≤ ∑ j ∈ Finset.Ico K₀ (k + 1), a j :=
    Finset.single_le_sum (fun j hj ↦ ?_) (Finset.mem_Ico.mpr ⟨hk_K₀, Nat.lt_succ_self k⟩)
  · have htail_hi : ∑ j ∈ Finset.Ico K₀ (k + 1), a j ≤ 2 * (1 - q)⁻¹ * a k := by
      calc ∑ j ∈ Finset.Ico K₀ (k + 1), a j
          ≤ ∑ j ∈ Finset.Ico K₀ (k + 1), 2 * q ^ (k - j) * a k :=
            Finset.sum_le_sum hpot_k
        _ = 2 * a k * ∑ j ∈ Finset.Ico K₀ (k + 1), q ^ (k - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ ≤ 2 * a k * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_Ico_geom_sub_le hq0.le hq1 K₀ k) (by positivity)
        _ = 2 * (1 - q)⁻¹ * a k := by ring
    have hhead_range : |∑ j ∈ Finset.range K₀, a j| ≤ (1 / 2) * a k := by
      have : |∑ j ∈ Finset.range K₀, a j| ≤ B := by
        dsimp only [B]; linarith [abs_nonneg (∑ j ∈ Finset.Ico 1 K₀, a j)]
      linarith
    have hhead_Icc : |∑ j ∈ Finset.Ico 1 K₀, a j| ≤ (1 / 2) * a k := by
      have : |∑ j ∈ Finset.Ico 1 K₀, a j| ≤ B := by
        dsimp only [B]; linarith [abs_nonneg (∑ j ∈ Finset.range K₀, a j)]
      linarith
    have h1 := abs_le.mp hhead_range
    have h2 := abs_le.mp hhead_Icc
    refine ⟨hlk_pos, ?_, ?_, ?_, ?_⟩
    · rw [mul_assoc]; change (1 / 2) * a k ≤ ∑ j ∈ Finset.range (k + 1), a j
      linarith [hsplit_range, htail_lo, h1.1]
    · rw [mul_assoc]; change ∑ j ∈ Finset.range (k + 1), a j ≤ (1 / 2 + 2 * (1 - q)⁻¹) * a k
      linarith [hsplit_range, htail_hi, h1.2]
    · rw [mul_assoc]; change (1 / 2) * a k ≤ ∑ j ∈ Finset.Icc 1 k, a j
      linarith [hsplit_Icc, htail_lo, h2.1]
    · rw [mul_assoc]; change ∑ j ∈ Finset.Icc 1 k, a j ≤ (1 / 2 + 2 * (1 - q)⁻¹) * a k
      linarith [hsplit_Icc, htail_hi, h2.2]
  · obtain ⟨hK₀j, _⟩ := Finset.mem_Ico.mp hj
    exact mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (hK₀ j hK₀j).1.le

/-- Unconditional asymptotic two-sided dyadic sum bounds over `Finset.range (k + 1)` for a
Borel measurable slowly varying function $l$ and $r > 0$. -/
theorem IsSlowlyVarying.exists_dyadic_sum_range_bounds_ge {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      0 < l ((2 : ℝ) ^ k) ∧
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ∧
      ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, k₀, _, hk₀⟩ := dyadic_sum_bounds_core hl hmeas hr
  exact ⟨C₁, hC₁, C₂, hC₂, k₀, fun k hk ↦
    let ⟨hpos, hlo, hhi, _, _⟩ := hk₀ k hk
    ⟨hpos, hlo, hhi⟩⟩

/-- Unconditional asymptotic two-sided dyadic sum bounds over `Finset.Icc 1 k` for a Borel
measurable slowly varying function $l$ and $r > 0$. -/
theorem IsSlowlyVarying.exists_dyadic_sum_Icc_bounds_ge {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      0 < l ((2 : ℝ) ^ k) ∧
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ∧
      ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, k₀, hk₀_one, hk₀⟩ := dyadic_sum_bounds_core hl hmeas hr
  exact ⟨C₁, hC₁, C₂, hC₂, k₀, hk₀_one, fun k hk ↦
    let ⟨hpos, _, _, hlo, hhi⟩ := hk₀ k hk
    ⟨hpos, hlo, hhi⟩⟩

/-- Global dyadic geometric sum bounds over `Finset.range (k + 1)` for all $k \in \mathbb{N}$ when
$l(2^j) > 0$ for all $j \in \mathbb{N}$ and $r > 0$. -/
theorem IsSlowlyVarying.dyadic_sum_range_bounds {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    (hpos : ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k)) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ∧
      ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨_, _, C₂₀, hC₂₀, k₀, hk₀⟩ := hl.exists_dyadic_sum_range_bounds_ge hmeas hr
  let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦
    mul_pos (Real.rpow_pos_of_pos two_pos _) (hpos j)
  let q : ℕ → ℝ := fun k ↦ (∑ j ∈ Finset.range (k + 1), a j) / a k
  have hne : (Finset.range (k₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩
  let C₂ : ℝ := max C₂₀ ((Finset.range (k₀ + 1)).sup' hne q)
  refine ⟨1, one_pos, C₂, lt_max_of_lt_left hC₂₀, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    change 1 * a k ≤ ∑ j ∈ Finset.range (k + 1), a j
    rw [one_mul]
    exact Finset.single_le_sum (fun j _ ↦ (ha_pos j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  · rw [mul_assoc]
    change ∑ j ∈ Finset.range (k + 1), a j ≤ C₂ * a k
    by_cases hk : k₀ ≤ k
    · have hle := (hk₀ k hk).2.2
      rw [mul_assoc] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha_pos k).le)
    · have hk_mem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle : q k ≤ C₂ := (Finset.le_sup' q hk_mem).trans (le_max_right _ _)
      exact (div_le_iff₀ (ha_pos k)).mp hle

/-- Global dyadic geometric sum bounds over `Finset.Icc 1 k` when $l(2^j) > 0$ for all
$j \in \mathbb{N}$ and $r > 0$: the upper bound holds for all $k \in \mathbb{N}$ and the lower
bound holds for all $k \ge 1$. -/
theorem IsSlowlyVarying.dyadic_sum_Icc_bounds {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    (hpos : ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k)) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (∀ k : ℕ, 1 ≤ k →
        C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
          ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)) ∧
      (∀ k : ℕ,
        ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
          C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k)) := by
  obtain ⟨_, _, C₂, hC₂, hrange⟩ := hl.dyadic_sum_range_bounds hmeas hpos hr
  let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦
    mul_pos (Real.rpow_pos_of_pos two_pos _) (hpos j)
  refine ⟨1, one_pos, C₂, hC₂, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · rw [mul_assoc]
    change 1 * a k ≤ ∑ j ∈ Finset.Icc 1 k, a j
    rw [one_mul]
    exact Finset.single_le_sum (fun j _ ↦ (ha_pos j).le) (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  · have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    have hupper := (hrange k).2
    rw [mul_assoc] at hupper ⊢
    calc ∑ j ∈ Finset.Icc 1 k, a j
        ≤ ∑ j ∈ Finset.range (k + 1), a j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (ha_pos j).le
      _ ≤ C₂ * a k := hupper

/-- Dyadic geometric series summability for negative exponents: for Borel measurable slowly
varying $l$ and $r < 0$, $\sum_{j=0}^\infty 2^{j r} l(2^j)$ converges. -/
theorem IsSlowlyVarying.summable_pow_two_rpow_mul {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : r < 0) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)) := by
  obtain ⟨K₀, hK₀⟩ := dyadic_potter_tail_le_of_neg hl hmeas hr
  let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)
  let q : ℝ := (2 : ℝ) ^ (r / 2)
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos two_pos _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [← summable_nat_add_iff K₀]
  obtain ⟨_, hK₀_le⟩ := hK₀ K₀ le_rfl
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 * a K₀))
  · rw [add_comm m K₀]
    exact mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
      (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).1.le
  · rw [add_comm m K₀]
    exact (hK₀_le m).trans_eq (by ring)

/-- Shifted dyadic geometric series summability for $r < 0$. -/
theorem IsSlowlyVarying.summable_pow_two_rpow_mul_add {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : r < 0) (k : ℕ) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j))) := by
  simpa only [add_comm k] using
    (summable_nat_add_iff k).mpr (hl.summable_pow_two_rpow_mul hmeas hr)

/-- Subtype dyadic tail summability over $\{j \in \mathbb{N} \mid k \le j\}$ for $r < 0$. -/
theorem IsSlowlyVarying.summable_pow_two_rpow_mul_Ici {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : r < 0) (k : ℕ) :
    Summable (fun j : {j : ℕ | k ≤ j} ↦
      (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))) :=
  (hl.summable_pow_two_rpow_mul hmeas hr).comp_injective Subtype.val_injective

/-- Exact shifted `HasSum` tail identity for $\sum_{j=0}^\infty 2^{(k+j) r} l(2^{k+j})$ when
$r < 0$. -/
theorem IsSlowlyVarying.hasSum_pow_two_rpow_mul_add {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : r < 0) (k : ℕ) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j)))
      ((∑' j : ℕ, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)) -
        ∑ j ∈ Finset.range k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)) := by
  simpa only [add_comm k] using
    (hasSum_nat_add_iff' k).mpr (hl.summable_pow_two_rpow_mul hmeas hr).hasSum

/-- Equivalence between the subtype tail sum $\sum_{j \ge k} 2^{j r} l(2^j)$ and the shifted
tail sum $\sum_{j=0}^\infty 2^{(k+j) r} l(2^{k+j})$. -/
theorem tsum_subtype_Ici_pow_two_rpow_mul (l : ℝ → ℝ) (r : ℝ) (k : ℕ) :
    (∑' j : {j : ℕ | k ≤ j}, (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))) =
      ∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j)) := by
  let e : ℕ ≃ {j : ℕ | k ≤ j} :=
    { toFun := fun j ↦ ⟨k + j, Nat.le_add_right k j⟩
      invFun := fun j ↦ (j : ℕ) - k
      left_inv := fun j ↦ Nat.add_sub_cancel_left k j
      right_inv := fun j ↦ Subtype.ext (Nat.add_sub_of_le j.property) }
  exact (Equiv.tsum_eq e fun j : {j : ℕ | k ≤ j} ↦
    (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))).symm

/-- Subtype `HasSum` for the dyadic tail $\{j \in \mathbb{N} \mid k \le j\}$ when $r < 0$. -/
theorem IsSlowlyVarying.hasSum_subtype_Ici_pow_two_rpow_mul {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : r < 0) (k : ℕ) :
    HasSum (fun j : {j : ℕ | k ≤ j} ↦
      (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ)))
      (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j))) := by
  rw [← tsum_subtype_Ici_pow_two_rpow_mul l r k]
  exact (hl.summable_pow_two_rpow_mul_Ici hmeas hr k).hasSum

/-- Unconditional asymptotic two-sided dyadic tail-sum bounds for Borel measurable slowly varying
$l$ and $r < 0$. -/
theorem IsSlowlyVarying.exists_dyadic_tail_sum_bounds_ge {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l) {r : ℝ} (hr : r < 0) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      0 < l ((2 : ℝ) ^ k) ∧
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j))) ∧
      (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j))) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨K₀, hK₀⟩ := dyadic_potter_tail_le_of_neg hl hmeas hr
  let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)
  let q : ℝ := (2 : ℝ) ^ (r / 2)
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos two_pos _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨1, one_pos, 2 * (1 - q)⁻¹, by positivity, K₀, fun k hk ↦ ?_⟩
  obtain ⟨hlk_pos, hm_le⟩ := hK₀ k hk
  have hsum : Summable (fun j : ℕ ↦ a (k + j)) :=
    hl.summable_pow_two_rpow_mul_add hmeas hr k
  have hnonneg : ∀ j : ℕ, 0 ≤ a (k + j) := fun j ↦
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
      (hK₀ (k + j) (hk.trans (Nat.le_add_right k j))).1.le
  refine ⟨hlk_pos, ?_, ?_⟩
  · rw [mul_assoc]
    change 1 * a k ≤ ∑' j : ℕ, a (k + j)
    rw [one_mul]
    exact hsum.le_tsum 0 fun j _ ↦ hnonneg j
  · rw [mul_assoc]
    change (∑' j : ℕ, a (k + j)) ≤ 2 * (1 - q)⁻¹ * a k
    have hgeom : Summable (fun j : ℕ ↦ (2 * a k) * q ^ j) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left (2 * a k)
    calc ∑' j : ℕ, a (k + j)
        ≤ ∑' j : ℕ, (2 * a k) * q ^ j :=
          hsum.tsum_le_tsum (fun j ↦ (hm_le j).trans_eq (by ring)) hgeom
      _ = (2 * a k) * ∑' j : ℕ, q ^ j := tsum_mul_left
      _ = (2 * a k) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = 2 * (1 - q)⁻¹ * a k := by ring

/-- Global dyadic tail-sum bounds for all $k \in \mathbb{N}$ when $l(2^j) > 0$ for all
$j \in \mathbb{N}$ and $r < 0$. -/
theorem IsSlowlyVarying.dyadic_tail_sum_bounds {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    (hpos : ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k)) {r : ℝ} (hr : r < 0) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j))) ∧
      (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (k + j))) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨_, _, C₂₀, hC₂₀, k₀, hk₀⟩ := hl.exists_dyadic_tail_sum_bounds_ge hmeas hr
  let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j)
  let S : ℕ → ℝ := fun k ↦ ∑' j : ℕ, a (k + j)
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦
    mul_pos (Real.rpow_pos_of_pos two_pos _) (hpos j)
  let q : ℕ → ℝ := fun k ↦ S k / a k
  have hne : (Finset.range (k₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩
  let C₂ : ℝ := max C₂₀ ((Finset.range (k₀ + 1)).sup' hne q)
  refine ⟨1, one_pos, C₂, lt_max_of_lt_left hC₂₀, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    change 1 * a k ≤ S k
    rw [one_mul]
    have hsum := hl.summable_pow_two_rpow_mul_add hmeas hr k
    exact hsum.le_tsum 0 fun j _ ↦ (ha_pos (k + j)).le
  · rw [mul_assoc]
    change S k ≤ C₂ * a k
    by_cases hk : k₀ ≤ k
    · have hle := (hk₀ k hk).2.2
      rw [mul_assoc] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha_pos k).le)
    · have hk_mem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle : q k ≤ C₂ := (Finset.le_sup' q hk_mem).trans (le_max_right _ _)
      exact (div_le_iff₀ (ha_pos k)).mp hle

/-- Global subtype dyadic tail-sum bounds over $\{j \in \mathbb{N} \mid k \le j\}$ for all
$k \in \mathbb{N}$ when $l(2^j) > 0$ for all $j \in \mathbb{N}$ and $r < 0$. -/
theorem IsSlowlyVarying.dyadic_tail_sum_Ici_bounds {l : ℝ → ℝ}
    (hl : IsSlowlyVarying l) (hmeas : Measurable l)
    (hpos : ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k)) {r : ℝ} (hr : r < 0) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        (∑' j : {j : ℕ | k ≤ j}, (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))) ∧
      (∑' j : {j : ℕ | k ≤ j}, (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ := hl.dyadic_tail_sum_bounds hmeas hpos hr
  refine ⟨C₁, hC₁, C₂, hC₂, fun k ↦ ?_⟩
  simpa only [tsum_subtype_Ici_pow_two_rpow_mul l r k] using hbounds k

/-! ### 3. Non-Vacuity and Negative Witnesses -/

/-- The shifted logarithm $x \mapsto \log(\max(x, 2))$ is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_log_max_two : IsSlowlyVarying (fun x : ℝ ↦ Real.log (max x 2)) :=
  isSlowlyVarying_log.congr <|
    (eventually_ge_atTop (2 : ℝ)).mono fun _ hx ↦ (congrArg Real.log (max_eq_left hx)).symm

/-- Non-vacuity witness on the constant function $l(x) \equiv 1$: it satisfies dyadic supremum
and infimum ratio convergence, global dyadic block bounds, and global positive/negative exponent
geometric sum and tail-sum bounds. -/
theorem dyadic_slow_variation_witness_const :
    let l : ℝ → ℝ := fun _ ↦ 1
    IsSlowlyVarying l ∧ Measurable l ∧
      Tendsto
        (fun k : ℕ ↦
          sSup ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) '' Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
        atTop (𝓝 1) ∧
      Tendsto
        (fun k : ℕ ↦
          sInf ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) '' Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
        atTop (𝓝 1) ∧
      (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k) ∧
        ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          c₁ * l ((2 : ℝ) ^ k) ≤ l (n : ℝ) ∧ l (n : ℝ) ≤ c₂ * l ((2 : ℝ) ^ k)) ∧
      (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
        C₁ * (2 : ℝ) ^ ((k : ℝ) * 1) * l ((2 : ℝ) ^ k) ≤
          ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * 1) * l ((2 : ℝ) ^ j) ∧
        ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((j : ℝ) * 1) * l ((2 : ℝ) ^ j) ≤
          C₂ * (2 : ℝ) ^ ((k : ℝ) * 1) * l ((2 : ℝ) ^ k)) ∧
      (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
        C₁ * (2 : ℝ) ^ ((k : ℝ) * (-1)) * l ((2 : ℝ) ^ k) ≤
          (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * (-1)) * l ((2 : ℝ) ^ (k + j))) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * (-1)) * l ((2 : ℝ) ^ (k + j))) ≤
          C₂ * (2 : ℝ) ^ ((k : ℝ) * (-1)) * l ((2 : ℝ) ^ k)) := by
  have hl : IsSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) := isSlowlyVarying_const one_pos
  have hmeas : Measurable (fun _ : ℝ ↦ (1 : ℝ)) := measurable_const
  exact ⟨hl, hmeas, hl.tendsto_sSup_div_pow_two hmeas, hl.tendsto_sInf_div_pow_two hmeas,
    hl.dyadic_ratio_bounds hmeas fun _ _ ↦ one_pos,
    hl.dyadic_sum_range_bounds hmeas (fun _ ↦ one_pos) one_pos,
    hl.dyadic_tail_sum_bounds hmeas (fun _ ↦ one_pos) (by norm_num : (-1 : ℝ) < 0)⟩

/-- Non-vacuity witness on $l(x) = \log(\max(x, 2))$: a non-constant slowly varying function
satisfying uniform dyadic ratio convergence, global real-interval and discrete dyadic bounds, and
global positive/negative exponent geometric sum and tail-sum bounds. -/
theorem dyadic_slow_variation_witness_log :
    let l : ℝ → ℝ := fun x ↦ Real.log (max x 2)
    IsSlowlyVarying l ∧ Measurable l ∧ (∀ x : ℝ, 0 < l x) ∧
      Tendsto
        (fun k : ℕ ↦
          sSup ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) '' Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
        atTop (𝓝 1) ∧
      Tendsto
        (fun k : ℕ ↦
          sInf ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) '' Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
        atTop (𝓝 1) ∧
      (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 0 < l ((2 : ℝ) ^ k) ∧
        ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          c₁ * l ((2 : ℝ) ^ k) ≤ l x ∧ l x ≤ c₂ * l ((2 : ℝ) ^ k)) ∧
      (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
        (∀ k : ℕ, 1 ≤ k →
          C₁ * (2 : ℝ) ^ ((k : ℝ) * 1) * l ((2 : ℝ) ^ k) ≤
            ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * 1) * l ((2 : ℝ) ^ j)) ∧
        (∀ k : ℕ,
          ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * 1) * l ((2 : ℝ) ^ j) ≤
            C₂ * (2 : ℝ) ^ ((k : ℝ) * 1) * l ((2 : ℝ) ^ k))) ∧
      (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
        C₁ * (2 : ℝ) ^ ((k : ℝ) * (-1)) * l ((2 : ℝ) ^ k) ≤
          (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * (-1)) * l ((2 : ℝ) ^ (k + j))) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (((k + j : ℕ) : ℝ) * (-1)) * l ((2 : ℝ) ^ (k + j))) ≤
          C₂ * (2 : ℝ) ^ ((k : ℝ) * (-1)) * l ((2 : ℝ) ^ k)) := by
  have hl : IsSlowlyVarying (fun x : ℝ ↦ Real.log (max x 2)) := isSlowlyVarying_log_max_two
  have hpos : ∀ x : ℝ, 0 < Real.log (max x 2) := fun x ↦
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right x 2))
  have hcont_all : Continuous (fun x : ℝ ↦ Real.log (max x 2)) :=
    Continuous.log (continuous_id.max continuous_const) fun x ↦
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right x 2)).ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (max x 2)) (Ici (1 : ℝ)) :=
    hcont_all.continuousOn
  have hmeas : Measurable (fun x : ℝ ↦ Real.log (max x 2)) := hcont_all.measurable
  exact ⟨hl, hmeas, hpos, hl.tendsto_sSup_div_pow_two hmeas, hl.tendsto_sInf_div_pow_two hmeas,
    hl.dyadic_ratio_bounds_of_continuousOn hmeas hcont fun x _ ↦ hpos x,
    hl.dyadic_sum_Icc_bounds hmeas (fun k ↦ hpos _) one_pos,
    hl.dyadic_tail_sum_bounds hmeas (fun k ↦ hpos _) (by norm_num : (-1 : ℝ) < 0)⟩

/-- Negative witness: `Real.exp` fails dyadic block supremum ratio convergence to $1$. -/
theorem not_tendsto_sSup_div_pow_two_exp :
    ¬ Tendsto
      (fun k : ℕ ↦
        sSup ((fun x : ℝ ↦ Real.exp x / Real.exp ((2 : ℝ) ^ k)) ''
          Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
      atTop (𝓝 1) := by
  intro hlim
  have hev : ∀ᶠ k : ℕ in atTop,
      sSup ((fun x : ℝ ↦ Real.exp x / Real.exp ((2 : ℝ) ^ k)) ''
        Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) < 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hexp_top : Tendsto (fun k : ℕ ↦ Real.exp ((2 : ℝ) ^ k / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_div_const two_pos)
  obtain ⟨k, hk_lt, hk_ge⟩ := (hev.and (hexp_top.eventually_ge_atTop 2)).exists
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let x₀ : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ k
  have hx₀_mem : x₀ ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    refine ⟨by dsimp only [x₀]; linarith, ?_⟩
    dsimp only [x₀]
    rw [pow_succ']
    linarith
  have hbdd : BddAbove ((fun x : ℝ ↦ Real.exp x / Real.exp ((2 : ℝ) ^ k)) ''
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
    refine ⟨Real.exp ((2 : ℝ) ^ (k + 1)) / Real.exp ((2 : ℝ) ^ k), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx.2.le) (Real.exp_pos _).le
  have hval : Real.exp x₀ / Real.exp ((2 : ℝ) ^ k) = Real.exp ((2 : ℝ) ^ k / 2) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [x₀]
    ring
  have h_le : Real.exp ((2 : ℝ) ^ k / 2) ≤
      sSup ((fun x : ℝ ↦ Real.exp x / Real.exp ((2 : ℝ) ^ k)) ''
        Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
    hval ▸ le_csSup hbdd (mem_image_of_mem _ hx₀_mem)
  linarith

/-- Negative witness: `Real.exp` violates uniform dyadic upper ratio bounds on $[2^k, 2^{k+1})$. -/
theorem not_dyadic_ratio_bounds_exp :
    ¬ ∃ c₂ > (0 : ℝ), ∀ k : ℕ, ∀ x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
      Real.exp x ≤ c₂ * Real.exp ((2 : ℝ) ^ k) := by
  rintro ⟨c₂, hc₂, hbound⟩
  have hexp_top : Tendsto (fun k : ℕ ↦ Real.exp ((2 : ℝ) ^ k / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_div_const two_pos)
  obtain ⟨k, hk⟩ := (hexp_top.eventually_gt_atTop c₂).exists
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let x₀ : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ k
  have hx₀_mem : x₀ ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    refine ⟨by dsimp only [x₀]; linarith, ?_⟩
    dsimp only [x₀]
    rw [pow_succ']
    linarith
  have h_step := hbound k x₀ hx₀_mem
  have h_div : Real.exp ((2 : ℝ) ^ k / 2) ≤ c₂ := by
    calc Real.exp ((2 : ℝ) ^ k / 2) = Real.exp x₀ / Real.exp ((2 : ℝ) ^ k) := by
          rw [← Real.exp_sub]; congr 1; dsimp only [x₀]; ring
      _ ≤ c₂ := (div_le_iff₀ (Real.exp_pos _)).mpr h_step
  linarith

/-- Negative witness: `Real.exp` is not dyadically summable for any real exponent
$r \in \mathbb{R}$. -/
theorem not_summable_pow_two_rpow_mul_exp (r : ℝ) :
    ¬ Summable (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * r) * Real.exp ((2 : ℝ) ^ j)) := by
  intro hsum
  have h0 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * r) * Real.exp ((2 : ℝ) ^ j)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have htop :
      Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * r) * Real.exp ((2 : ℝ) ^ j)) atTop atTop := by
    have hcomp := (tendsto_exp_div_rpow_atTop (-r)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    refine hcomp.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [Real.rpow_neg h2j_pos.le, div_inv_eq_mul, mul_comm (Real.exp _),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 h0

end Asymptotics
