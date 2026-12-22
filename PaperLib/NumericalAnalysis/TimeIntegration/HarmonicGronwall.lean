/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Harmonic-Weight Discrete Grönwall–Bellman Inequalities

This module develops the closed-form Gamma-quotient representation, recurrence identities,
monotonicity, regime bounds ($\mu \in (0, 1)$, $\mu = 1$, and $\mu > 1$), asymptotics, and
discrete Grönwall–Bellman inequalities for the harmonic-weight recurrence
$e_n \le \frac{\mu}{n} \sum_{i=1}^{n-1} e_i + \delta$ ($1 \le n \le N$, $\mu > 0$).

## Main definitions

- `NumericalAnalysis.harmonicGronwallFactor`: the explicit Gamma–factorial factor
  $F_\mu(n) = \frac{\Gamma(n + \mu)}{n!} \sum_{k=0}^{n-1} \frac{k!}{\Gamma(k + 1 + \mu)}$.

## Main results

- `NumericalAnalysis.harmonicGronwallFactor_step`, `NumericalAnalysis.harmonicGronwallFactor_rec`,
  `NumericalAnalysis.harmonicGronwallFactor_eq_of_ne_one`,
  `NumericalAnalysis.harmonicGronwallFactor_eq_harmonic`,
  `NumericalAnalysis.harmonicGronwallFactor_mono`: one-step and harmonic-weight recurrence
  identities, telescoping closed form for $\mu \ne 1$, harmonic-number identity at $\mu = 1$, and
  monotonicity in $n \ge 1$ for all $\mu > 0$.
- `NumericalAnalysis.harmonicGronwallFactor_lt_of_lt_one`,
  `NumericalAnalysis.harmonicGronwallFactor_le_of_lt_one`,
  `NumericalAnalysis.harmonicGronwallFactor_le_log_add_one`,
  `NumericalAnalysis.isEquivalent_harmonicGronwallFactor_atTop`,
  `NumericalAnalysis.exists_const_mul_rpow_ge_harmonicGronwallFactor`: uniform bound
  $\frac{1}{1 - \mu}$ for $\mu \in (0, 1)$, logarithmic bound $\log n + 1$ at $\mu = 1$, and
  asymptotic equivalence $F_\mu(n) \sim \frac{n^{\mu - 1}}{(\mu - 1)\,\Gamma(\mu)}$ with uniform
  polynomial upper bound for $\mu > 1$.
- `NumericalAnalysis.harmonic_gronwall_le`, `NumericalAnalysis.harmonic_gronwall_le_of_lt_one`,
  `NumericalAnalysis.harmonic_gronwall_le_of_eq_one`,
  `NumericalAnalysis.exists_const_harmonic_gronwall_of_gt_one`: general harmonic-weight discrete
  Grönwall–Bellman inequality and its three parameter-regime bounds.
- `NumericalAnalysis.harmonicGronwallFactor_two`, `NumericalAnalysis.harmonic_gronwall_sharp`:
  exact evaluation $F_2(n) = n$ and sharpness of the general inequality for all $\mu > 0$.

## References

- H.-P. Ye, J. Gao, and Y.-S. Ding, *A generalized Gronwall inequality and its application to a
  fractional differential equation*, J. Math. Anal. Appl. 328 (2007), 1075–1081,
  `doi:10.1016/j.jmaa.2006.05.061`.
- K. Diethelm, *The Analysis of Fractional Differential Equations*, Springer-Verlag, Berlin, 2010,
  `doi:10.1007/978-3-642-14574-2`.
- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-540-78862-1`.
* Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, *Second order scheme for self-similar
  solutions of a time-fractional porous medium equation on the half-line*, arXiv:2106.05138
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

section HarmonicGronwallFactor

open scoped Nat

/-- For parameter $\mu \in \mathbb{R}$ and index $n \in \mathbb{N}$, the harmonic-weight
discrete Grönwall factor is
$F_\mu(n) = \frac{\Gamma(n + \mu)}{n!} \sum_{k=0}^{n-1} \frac{k!}{\Gamma(k + 1 + \mu)}$. -/
@[expose]
noncomputable def harmonicGronwallFactor (μ : ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma ((n : ℝ) + μ) / (n ! : ℝ)) *
    ∑ k ∈ Finset.range n, (k ! : ℝ) / Real.Gamma ((k : ℝ) + 1 + μ)

/-- Definitional unfolding of `harmonicGronwallFactor`. -/
lemma harmonicGronwallFactor_def (μ : ℝ) (n : ℕ) :
    harmonicGronwallFactor μ n =
      (Real.Gamma ((n : ℝ) + μ) / (n ! : ℝ)) *
        ∑ k ∈ Finset.range n, (k ! : ℝ) / Real.Gamma ((k : ℝ) + 1 + μ) :=
  rfl

/-- At index $n = 0$, the harmonic-weight Grönwall factor vanishes: $F_\mu(0) = 0$. -/
@[simp]
lemma harmonicGronwallFactor_zero (μ : ℝ) : harmonicGronwallFactor μ 0 = 0 := by
  simp [harmonicGronwallFactor_def]

/-- For any $\mu > 0$, at index $n = 1$ the harmonic-weight Grönwall factor equals $1$. -/
lemma harmonicGronwallFactor_one {μ : ℝ} (hμ : 0 < μ) : harmonicGronwallFactor μ 1 = 1 := by
  have hΓ : Real.Gamma ((1 : ℝ) + μ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [harmonicGronwallFactor_def, hΓ]

/-- For $\mu > 0$ and $n \ge 1$, the harmonic-weight Grönwall factor $F_\mu(n)$ is strictly
positive. -/
theorem harmonicGronwallFactor_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < harmonicGronwallFactor μ n := by
  rw [harmonicGronwallFactor_def]
  refine mul_pos (by positivity) ?_
  exact Finset.sum_pos (fun k _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hn⟩

private lemma gamma_add_one_add {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 + μ) = ((n : ℝ) + μ) * Real.Gamma ((n : ℝ) + μ) := by
  have hμn_pos : 0 < (n : ℝ) + μ := by positivity
  rw [show (n : ℝ) + 1 + μ = ((n : ℝ) + μ) + 1 by ring, Real.Gamma_add_one hμn_pos.ne']

/-- For $\mu > 0$ and $n \in \mathbb{N}$, the harmonic-weight Grönwall factor satisfies the one-step
recurrence $(n + 1) F_\mu(n + 1) = (n + \mu) F_\mu(n) + 1$. -/
theorem harmonicGronwallFactor_step {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * harmonicGronwallFactor μ (n + 1) =
      ((n : ℝ) + μ) * harmonicGronwallFactor μ n + 1 := by
  rw [harmonicGronwallFactor_def, harmonicGronwallFactor_def, Finset.sum_range_succ]
  have hΓn : Real.Gamma (((n + 1 : ℕ) : ℝ) + μ) =
      ((n : ℝ) + μ) * Real.Gamma ((n : ℝ) + μ) := by
    rw [Nat.cast_succ]
    exact gamma_add_one_add hμ n
  have hΓn1_ne : Real.Gamma ((n : ℝ) + 1 + μ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓn1_eq : Real.Gamma (((n + 1 : ℕ) : ℝ) + μ) = Real.Gamma ((n : ℝ) + 1 + μ) := by
    rw [Nat.cast_succ]
  have hfac : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  rw [mul_add, mul_add]
  congr 1
  · rw [← mul_assoc, hΓn, hfac]
    field_simp [hn1_ne, hfac_ne]
  · rw [← mul_assoc, hΓn1_eq, hfac]
    field_simp [hn1_ne, hfac_ne, hΓn1_ne]

/-- For $\mu > 0$ and $n \ge 1$, the harmonic-weight Grönwall factor satisfies the full
recurrence $F_\mu(n) = \frac{\mu}{n} \sum_{i=1}^{n-1} F_\mu(i) + 1$. -/
theorem harmonicGronwallFactor_rec {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    harmonicGronwallFactor μ n =
      μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, harmonicGronwallFactor μ i + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [harmonicGronwallFactor_one hμ, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hmul : (k : ℝ) * harmonicGronwallFactor μ k =
        μ * ∑ i ∈ Finset.Ico 1 k, harmonicGronwallFactor μ i + (k : ℝ) := by
      have h1 := congr_arg (fun t : ℝ ↦ (k : ℝ) * t) ih
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hk_pos.ne', mul_one] at h1
      exact h1
    have hstep := harmonicGronwallFactor_step hμ k
    have hstep' : ((k + 1 : ℕ) : ℝ) * harmonicGronwallFactor μ (k + 1) =
        μ * ∑ i ∈ Finset.Ico 1 (k + 1), harmonicGronwallFactor μ i + ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_Ico_succ_top hk, mul_add]
      calc
        ((k + 1 : ℕ) : ℝ) * harmonicGronwallFactor μ (k + 1)
            = ((k : ℝ) + μ) * harmonicGronwallFactor μ k + 1 := hstep
        _ = (k : ℝ) * harmonicGronwallFactor μ k + μ * harmonicGronwallFactor μ k + 1 := by ring
        _ = μ * ∑ i ∈ Finset.Ico 1 k, harmonicGronwallFactor μ i +
              μ * harmonicGronwallFactor μ k + ((k + 1 : ℕ) : ℝ) := by
          rw [hmul, Nat.cast_succ]; ring
    have hdiv := congr_arg (fun t : ℝ ↦ t / ((k + 1 : ℕ) : ℝ)) hstep'
    rw [mul_div_cancel_left₀ _ hk1_pos.ne'] at hdiv
    rw [hdiv, add_div, div_self hk1_pos.ne']
    ring

/-- For $\mu > 0$ with $\mu \ne 1$ and $n \in \mathbb{N}$, the harmonic-weight Grönwall factor
admits the closed form
$F_\mu(n) = \frac{1}{\mu - 1}\left(\frac{\Gamma(n + \mu)}{n!\,\Gamma(\mu)} - 1\right)$. -/
theorem harmonicGronwallFactor_eq_of_ne_one {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1) (n : ℕ) :
    harmonicGronwallFactor μ n =
      (Real.Gamma ((n : ℝ) + μ) / ((n ! : ℝ) * Real.Gamma μ) - 1) / (μ - 1) := by
  rw [harmonicGronwallFactor_def]
  have hμ1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have htele : ∀ k : ℕ,
      (k ! : ℝ) / Real.Gamma ((k : ℝ) + 1 + μ) =
        ((k ! : ℝ) / Real.Gamma ((k : ℝ) + μ) -
          ((k + 1 : ℕ) ! : ℝ) / Real.Gamma ((k : ℝ) + 1 + μ)) / (μ - 1) := by
    intro k
    have hkμ_pos : 0 < (k : ℝ) + μ := by positivity
    have hΓk_ne : Real.Gamma ((k : ℝ) + μ) ≠ 0 := (Real.Gamma_pos_of_pos hkμ_pos).ne'
    have hfac1 : (((k + 1 : ℕ) ! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [gamma_add_one_add hμ k, hfac1]
    field_simp [hμ1_ne, hΓk_ne, hkμ_pos.ne']
    ring
  have hsum : ∑ k ∈ Finset.range n, (k ! : ℝ) / Real.Gamma ((k : ℝ) + 1 + μ) =
      (1 / Real.Gamma μ - (n ! : ℝ) / Real.Gamma ((n : ℝ) + μ)) / (μ - 1) := by
    let a : ℕ → ℝ := fun k ↦ (k ! : ℝ) / Real.Gamma ((k : ℝ) + μ)
    have hcongr : ∑ k ∈ Finset.range n, (k ! : ℝ) / Real.Gamma ((k : ℝ) + 1 + μ) =
        (∑ k ∈ Finset.range n, (a k - a (k + 1))) / (μ - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa only [a, Nat.cast_succ, add_right_comm] using htele k
    rw [hcongr, Finset.sum_range_sub' a n]
    simp [a]
  rw [hsum]
  have hΓμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hΓn_ne : Real.Gamma ((n : ℝ) + μ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  field_simp [hμ1_ne, hΓμ_ne, hΓn_ne, hfac_ne]

private lemma one_sub_one_sub_mul_harmonicGronwallFactor {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1)
    (n : ℕ) :
    1 - (1 - μ) * harmonicGronwallFactor μ n =
      Real.Gamma ((n : ℝ) + μ) / ((n ! : ℝ) * Real.Gamma μ) := by
  rw [harmonicGronwallFactor_eq_of_ne_one hμ hμ1 n]
  have hμ1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  field_simp [hμ1_ne]
  ring

/-- At $\mu = 1$ and $n \in \mathbb{N}$, the harmonic-weight Grönwall factor equals the $n$-th
harmonic number $H_n = \sum_{k=1}^n \frac{1}{k}$. -/
theorem harmonicGronwallFactor_eq_harmonic (n : ℕ) :
    harmonicGronwallFactor 1 n = (harmonic n : ℝ) := by
  rw [harmonicGronwallFactor_def]
  have hΓn : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  rw [hΓn, div_self hfac_ne, one_mul, harmonic, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hΓk : Real.Gamma ((k : ℝ) + 1 + 1) = (((k + 1)! : ℕ) : ℝ) := by
    rw [← Nat.cast_succ]
    exact Real.Gamma_nat_eq_factorial (k + 1)
  rw [hΓk, Nat.factorial_succ, Nat.cast_mul]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkfac_ne : (k ! : ℝ) ≠ 0 := by positivity
  simp only [Rat.cast_inv, Rat.cast_natCast]
  field_simp [hk_ne, hkfac_ne]

/-- For $\mu > 0$, the harmonic-weight Grönwall factor $F_\mu(n)$ is monotone non-decreasing on
$n \ge 1$. -/
theorem harmonicGronwallFactor_mono {μ : ℝ} (hμ : 0 < μ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    harmonicGronwallFactor μ m ≤ harmonicGronwallFactor μ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have hk : 1 ≤ k := hm.trans hmk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff : ((k + 1 : ℕ) : ℝ) *
        (harmonicGronwallFactor μ (k + 1) - harmonicGronwallFactor μ k) =
        1 - (1 - μ) * harmonicGronwallFactor μ k := by
      have hstep := harmonicGronwallFactor_step hμ k
      push_cast at hstep ⊢
      linarith
    have hrhs_nn : 0 ≤ 1 - (1 - μ) * harmonicGronwallFactor μ k := by
      rcases lt_or_ge μ 1 with hμ1 | hμ1
      · rw [one_sub_one_sub_mul_harmonicGronwallFactor hμ hμ1.ne k]
        positivity
      · have hpos := harmonicGronwallFactor_pos hμ hk
        nlinarith
    have hstep_le : harmonicGronwallFactor μ k ≤ harmonicGronwallFactor μ (k + 1) := by
      nlinarith
    exact ih.trans hstep_le

end HarmonicGronwallFactor

section HarmonicGronwallBounds

open Filter Asymptotics
open scoped Nat

/-- For $0 < \mu < 1$ and $n \in \mathbb{N}$, the harmonic-weight Grönwall factor satisfies the
strict uniform bound $F_\mu(n) < \frac{1}{1 - \mu}$. -/
theorem harmonicGronwallFactor_lt_of_lt_one {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) :
    harmonicGronwallFactor μ n < 1 / (1 - μ) := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hpos : 0 < Real.Gamma ((n : ℝ) + μ) / ((n ! : ℝ) * Real.Gamma μ) := by positivity
  have hid := one_sub_one_sub_mul_harmonicGronwallFactor hμ0 hμ1.ne n
  have hlt : (1 - μ) * harmonicGronwallFactor μ n < 1 := by linarith
  exact (lt_div_iff₀' h1m).mpr hlt

/-- For $0 < \mu < 1$ and $n \in \mathbb{N}$, the harmonic-weight Grönwall factor satisfies the
uniform bound $F_\mu(n) \le \frac{1}{1 - \mu}$. -/
theorem harmonicGronwallFactor_le_of_lt_one {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) :
    harmonicGronwallFactor μ n ≤ 1 / (1 - μ) :=
  (harmonicGronwallFactor_lt_of_lt_one hμ0 hμ1 n).le

/-- For $\mu = 1$ and $n \ge 1$, the harmonic-weight Grönwall factor satisfies
$F_1(n) \le \log n + 1$. -/
theorem harmonicGronwallFactor_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    harmonicGronwallFactor 1 n ≤ Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [harmonicGronwallFactor_one zero_lt_one, Nat.cast_one, Real.log_one, zero_add]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsucc : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + (((k + 1 : ℕ) : ℝ))⁻¹ := by
      simp [harmonic, Finset.sum_range_succ]
    have hlog_step : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log (((k + 1 : ℕ) : ℝ)) - Real.log k := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [inv_div, Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have hlhs : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Nat.cast_succ]; field_simp [hk1_pos.ne']; ring
      linarith
    rw [harmonicGronwallFactor_eq_harmonic] at ih ⊢
    linarith [hsucc, hlog_step]

/-- For $\mu > 1$, the harmonic-weight Grönwall factor satisfies the asymptotic equivalence
$F_\mu(n) \sim \frac{n^{\mu - 1}}{(\mu - 1)\,\Gamma(\mu)}$ as $n \to \infty$. -/
theorem isEquivalent_harmonicGronwallFactor_atTop {μ : ℝ} (hμ : 1 < μ) :
    (fun n : ℕ ↦ harmonicGronwallFactor μ n) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ) := by
  have hμ0 : 0 < μ := by linarith
  have hμ1 : μ ≠ 1 := by linarith
  have hμ_sub : 0 < μ - 1 := sub_pos.mpr hμ
  have hΓμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ0
  have hden_pos : 0 < (μ - 1) * Real.Gamma μ := mul_pos hμ_sub hΓμ
  have hΓ := Real.isEquivalent_Gamma_natCast_add_one_add (μ - 1)
  have hΓ' : (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + μ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (μ - 1) * (n ! : ℝ) := by
    refine hΓ.congr_left (Eventually.of_forall fun n ↦ ?_)
    ring_nf
  have hdiv : (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + μ) / ((n ! : ℝ) * ((μ - 1) * Real.Gamma μ)))
      ~[atTop] fun n : ℕ ↦ (n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ) := by
    refine (hΓ'.div IsEquivalent.refl).congr_right (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Pi.div_apply]
    have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
    field_simp [hfac_ne, hμ_sub.ne', hΓμ.ne']
  have htend : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ)‖)
      atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (μ - 1)) atTop atTop :=
      (tendsto_rpow_atTop hμ_sub).comp tendsto_natCast_atTop_atTop
    have hq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ)) atTop atTop :=
      hpow.atTop_div_const hden_pos
    refine hq.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
  have ho : (fun _ : ℕ ↦ -(1 / (μ - 1))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ) :=
    isLittleO_const_left.mpr (Or.inr htend)
  refine (hdiv.add_isLittleO ho).congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with n _hn
  dsimp only [Pi.add_apply]
  rw [harmonicGronwallFactor_eq_of_ne_one hμ0 hμ1 n]
  have hΓμ_ne : Real.Gamma μ ≠ 0 := hΓμ.ne'
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  have hμ1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  field_simp [hΓμ_ne, hfac_ne, hμ1_ne]
  ring

/-- For $\mu > 1$, there exists a constant $C > 0$ depending only on $\mu$ such that
$F_\mu(n) \le C\,n^{\mu - 1}$ for all $n \ge 1$. -/
theorem exists_const_mul_rpow_ge_harmonicGronwallFactor {μ : ℝ} (hμ : 1 < μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → harmonicGronwallFactor μ n ≤ C * (n : ℝ) ^ (μ - 1) := by
  have hμ0 : 0 < μ := by linarith
  have hμ_sub : 0 < μ - 1 := sub_pos.mpr hμ
  have heq := isEquivalent_harmonicGronwallFactor_atTop hμ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (heq.bound zero_lt_one)
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  let C : ℝ := max (harmonicGronwallFactor μ N) (2 / ((μ - 1) * Real.Gamma μ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  rcases le_or_gt N n with hNn | hnN
  · have hbd := hN₀ n ((le_max_left N₀ 1).trans hNn)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hg_nn : 0 ≤ (n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ) := by positivity
    dsimp only [Pi.sub_apply] at hbd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_nn, one_mul] at hbd
    have h1 : harmonicGronwallFactor μ n ≤
        2 * ((n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ)) := by
      linarith [(abs_le.mp hbd).2]
    have h2 : 2 * ((n : ℝ) ^ (μ - 1) / ((μ - 1) * Real.Gamma μ)) =
        (2 / ((μ - 1) * Real.Gamma μ)) * (n : ℝ) ^ (μ - 1) := by ring
    have hpow_nn : 0 ≤ (n : ℝ) ^ (μ - 1) := Real.rpow_nonneg hn_pos.le _
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn)
  · have hmono : harmonicGronwallFactor μ n ≤ harmonicGronwallFactor μ N :=
      harmonicGronwallFactor_mono hμ0 hn hnN.le
    have hpow_ge1 : 1 ≤ (n : ℝ) ^ (μ - 1) :=
      Real.one_le_rpow (by exact_mod_cast hn) hμ_sub.le
    have hFN_pos : 0 < harmonicGronwallFactor μ N := harmonicGronwallFactor_pos hμ0 hN1
    have h1 : harmonicGronwallFactor μ n ≤ harmonicGronwallFactor μ N * (n : ℝ) ^ (μ - 1) :=
      hmono.trans (le_mul_of_one_le_right hFN_pos.le hpow_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

end HarmonicGronwallBounds

section HarmonicGronwallInequalities

/-- **General harmonic-weight discrete Grönwall–Bellman inequality**: if $\mu > 0$ and
$e_n \le \frac{\mu}{n} \sum_{i=1}^{n-1} e_i + \delta$ for all $n \in \{1, \dots, N\}$, then
$e_n \le \delta\,F_\mu(n)$ for all $n \in \{1, \dots, N\}$. -/
theorem harmonic_gronwall_le {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ} (hμ : 0 < μ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∀ n ∈ Finset.Icc 1 N, e n ≤ δ * harmonicGronwallFactor μ n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn_mem := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := hn_mem.1
    have hnN : n ≤ N := hn_mem.2
    have hsum : ∑ i ∈ Finset.Ico 1 n, e i ≤
        ∑ i ∈ Finset.Ico 1 n, δ * harmonicGronwallFactor μ i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem := Finset.mem_Ico.mp hi
      exact ih i hi_mem.2 (Finset.mem_Icc.mpr ⟨hi_mem.1, hi_mem.2.le.trans hnN⟩)
    have hcoef : 0 ≤ μ / (n : ℝ) := by positivity
    have h1 := (he n hn).trans (add_le_add (mul_le_mul_of_nonneg_left hsum hcoef) le_rfl)
    rw [← Finset.mul_sum] at h1
    have hrec := harmonicGronwallFactor_rec hμ hn1
    refine h1.trans_eq ?_
    rw [hrec]
    ring

/-- **Subcritical ($\mu \in (0, 1)$) harmonic-weight discrete Grönwall–Bellman inequality**: if
$0 < \mu < 1$, $\delta \ge 0$, and $e_n \le \frac{\mu}{n} \sum_{i=1}^{n-1} e_i + \delta$ for all
$n \in \{1, \dots, N\}$, then $e_n \le \frac{\delta}{1 - \mu}$ for all $n \in \{1, \dots, N\}$. -/
theorem harmonic_gronwall_le_of_lt_one {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 ≤ δ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∀ n ∈ Finset.Icc 1 N, e n ≤ δ / (1 - μ) := by
  intro n hn
  have h1 := harmonic_gronwall_le hμ0 he n hn
  have h2 := mul_le_mul_of_nonneg_left (harmonicGronwallFactor_le_of_lt_one hμ0 hμ1 n) hδ
  refine h1.trans (h2.trans_eq ?_)
  ring

/-- **Critical ($\mu = 1$) harmonic-weight discrete Grönwall–Bellman inequality**: if $\mu = 1$,
$\delta \ge 0$, and $e_n \le \frac{\mu}{n} \sum_{i=1}^{n-1} e_i + \delta$ for all
$n \in \{1, \dots, N\}$, then $e_n \le \delta (\log n + 1)$ for all $n \in \{1, \dots, N\}$. -/
theorem harmonic_gronwall_le_of_eq_one {e : ℕ → ℝ} {μ δ : ℝ} {N : ℕ}
    (hμ : μ = 1) (hδ : 0 ≤ δ)
    (he : ∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) :
    ∀ n ∈ Finset.Icc 1 N, e n ≤ δ * (Real.log n + 1) := by
  subst hμ
  intro n hn
  have h1 := harmonic_gronwall_le zero_lt_one he n hn
  have h2 := mul_le_mul_of_nonneg_left
    (harmonicGronwallFactor_le_log_add_one (Finset.mem_Icc.mp hn).1) hδ
  exact h1.trans h2

/-- **Supercritical ($\mu > 1$) harmonic-weight discrete Grönwall–Bellman inequality**: for any
$\mu > 1$, there exists $C > 0$ depending only on $\mu$ such that whenever $\delta \ge 0$ and
$e_n \le \frac{\mu}{n} \sum_{i=1}^{n-1} e_i + \delta$ for all $n \in \{1, \dots, N\}$, we have
$e_n \le C\,\delta\,n^{\mu - 1}$ for all $n \in \{1, \dots, N\}$. -/
theorem exists_const_harmonic_gronwall_of_gt_one {μ : ℝ} (hμ : 1 < μ) :
    ∃ C > 0, ∀ {e : ℕ → ℝ} {δ : ℝ} {N : ℕ}, 0 ≤ δ →
      (∀ n ∈ Finset.Icc 1 N, e n ≤ μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, e i + δ) →
      ∀ n ∈ Finset.Icc 1 N, e n ≤ C * δ * (n : ℝ) ^ (μ - 1) := by
  have hμ0 : 0 < μ := by linarith
  obtain ⟨C, hC_pos, hC⟩ := exists_const_mul_rpow_ge_harmonicGronwallFactor hμ
  refine ⟨C, hC_pos, ?_⟩
  intro e δ N hδ he n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have h1 := harmonic_gronwall_le hμ0 he n hn
  have h2 := mul_le_mul_of_nonneg_left (hC n hn1) hδ
  refine h1.trans (h2.trans_eq ?_)
  ring

end HarmonicGronwallInequalities

section HarmonicGronwallExact

open scoped Nat

/-- At $\mu = 2$ and $n \in \mathbb{N}$, the harmonic-weight Grönwall factor evaluates exactly to
$F_2(n) = n$. -/
theorem harmonicGronwallFactor_two (n : ℕ) :
    harmonicGronwallFactor 2 n = n := by
  rw [harmonicGronwallFactor_eq_of_ne_one (by norm_num) (by norm_num) n]
  have hΓ2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hΓn2 : Real.Gamma ((n : ℝ) + 2) = (((n + 1)! : ℕ) : ℝ) := by
    rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (n + 1)
  rw [hΓn2, hΓ2, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  field_simp [hfac_ne]
  push_cast
  ring

/-- **Sharpness of the harmonic-weight discrete Grönwall–Bellman bound**: for any $\mu > 0$ and
$\delta \in \mathbb{R}$, the sequence $e_n = \delta\,F_\mu(n)$ attains exact equality in the
harmonic-weight recurrence $e_n = \frac{\mu}{n} \sum_{i=1}^{n-1} e_i + \delta$ for all
$n \ge 1$. -/
theorem harmonic_gronwall_sharp {μ : ℝ} (hμ : 0 < μ) (δ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    δ * harmonicGronwallFactor μ n =
      μ / (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, (δ * harmonicGronwallFactor μ i) + δ := by
  rw [harmonicGronwallFactor_rec hμ hn, ← Finset.mul_sum]
  ring

end HarmonicGronwallExact

end NumericalAnalysis
