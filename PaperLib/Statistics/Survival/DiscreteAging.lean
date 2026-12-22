/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.MonotoneHazard

/-!
# Discrete Aging Classes, Geometric Persistence Envelopes, and Age-Replacement Optimization

Discrete-time survival functionals (`discretePmf`, `discreteHazard`, `discreteSurvRatio`),
division-free discrete aging classes (`IsDiscreteIFR`, `IsDiscreteNBU`), log-concavity and
monotone-hazard equivalences, geometric persistence upper envelopes with exact relative tightness,
discretization bridges from continuous `IsIFR`/`IsNBU` laws on `Measure ℝ`, and discrete
age-replacement renewal cost rate optimization (quasi-convexity, single-crossing optimality, and
asymptotic reactive-care limit) together with geometric, deterministic, and mixture witnesses,
established unconditionally under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.discretePmf`, `ProbabilityTheory.discreteHazard`,
  `ProbabilityTheory.discreteSurvRatio`: discrete probability mass, hazard rate, and one-step
  survival ratio of a real survival sequence `S : ℕ → ℝ`.
- `ProbabilityTheory.IsDiscreteIFR`, `ProbabilityTheory.IsDiscreteNBU`: division-free discrete
  increasing failure rate and new-better-than-used classes.
- `ProbabilityTheory.discreteTruncMean`, `ProbabilityTheory.ageReplacementCostNum`,
  `ProbabilityTheory.ageReplacementCost`: truncated mean lifetime, cycle cost numerator, and
  discrete age-replacement renewal cost rate.
- `ProbabilityTheory.detTwoSurv`, `ProbabilityTheory.twoGeomMixSurv`: deterministic two-period IFR
  and two-geometric non-IFR mixture witnesses.

## Main results

- `ProbabilityTheory.prod_one_sub_discreteHazard_eq`, `ProbabilityTheory.prod_discreteSurvRatio_eq`:
  product-limit and telescoping survival reconstructions.
- `ProbabilityTheory.isDiscreteIFR_iff_logConcave`,
  `ProbabilityTheory.isDiscreteIFR_iff_antitoneOn_survRatio`,
  `ProbabilityTheory.isDiscreteIFR_iff_monotoneOn_hazard`,
  `ProbabilityTheory.isDiscreteNBU_of_isDiscreteIFR`: equivalences and aging implication.
- `ProbabilityTheory.le_mul_discreteSurvRatio_pow_of_isDiscreteIFR`,
  `ProbabilityTheory.le_mul_discreteSurvRatio_pow_sub`,
  `ProbabilityTheory.geom_envelope_rel_tightness`: geometric persistence envelopes and exact
  relative-tightness ratio factorization.
- `ProbabilityTheory.isDiscreteIFR_survivalFun_of_isIFR`,
  `ProbabilityTheory.isDiscreteNBU_survivalFun_of_isNBU`: discretization bridges from continuous
  `IsIFR` and `IsNBU` measures on `ℝ`.
- `ProbabilityTheory.ageReplacementCost_succ_le_iff`,
  `ProbabilityTheory.ageReplacementCost_lt_succ_iff`,
  `ProbabilityTheory.ageReplacementCost_quasiconvex`,
  `ProbabilityTheory.isMinOn_ageReplacementCost_of_first_crossing`,
  `ProbabilityTheory.tendsto_ageReplacementCost_atTop`,
  `ProbabilityTheory.reactive_limit_le_ageReplacementCost_of_antitone`: exact one-step crossing
  criteria, quasi-convexity, single-crossing optimality, and reactive-care limit.

## References

* R. E. Barlow and F. Proschan, *Mathematical Theory of Reliability*, SIAM, 1996,
  doi:10.1137/1.9781611971194.
* A. W. Marshall and I. Olkin, *Life Distributions*, Springer, 2007,
  doi:10.1007/978-0-387-68477-2.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  doi:10.1007/978-0-387-34675-5.
* T. Nakagawa and S. Osaki, *Optimum preventive maintenance policies maximizing the mean time to
  the first system failure for a two-unit standby redundant system*, J. Optim. Theory Appl. (1974),
  doi:10.1007/bf00933177.
* Ye Liang, *Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided
  Discrete Monitoring Systems*, arXiv:2609.13000 (2026) (source licensed under CC BY 4.0).

## Tags

survival analysis, discrete aging, discrete IFR, discrete NBU, age replacement, renewal cost rate
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Discrete survival functionals and product reconstruction -/

section DiscreteSurvivalFunctionals

/-- Discrete probability mass $p(n) = S(n - 1) - S(n)$ for $n \ge 1$ and $p(0) = 0$. -/
def discretePmf (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else S (n - 1) - S n

/-- Definitional expansion of `discretePmf`. -/
theorem discretePmf_def (S : ℕ → ℝ) (n : ℕ) :
    discretePmf S n = if n = 0 then 0 else S (n - 1) - S n := by rfl

/-- At `n = 0`, the discrete probability mass vanishes. -/
@[simp, grind =]
theorem discretePmf_zero (S : ℕ → ℝ) : discretePmf S 0 = 0 := by rfl

/-- At `n + 1`, `discretePmf S (n + 1) = S n - S (n + 1)`. -/
@[simp, grind =]
theorem discretePmf_succ (S : ℕ → ℝ) (n : ℕ) : discretePmf S (n + 1) = S n - S (n + 1) := by rfl

/-- For an antitone survival sequence, `discretePmf S n` is everywhere nonnegative. -/
theorem discretePmf_nonneg {S : ℕ → ℝ} (hanti : Antitone S) (n : ℕ) : 0 ≤ discretePmf S n := by
  cases n with
  | zero => simp
  | succ k => rw [discretePmf_succ]; exact sub_nonneg.mpr (hanti (Nat.le_succ k))

/-- Discrete hazard rate $h(n) = (S(n - 1) - S(n)) / S(n - 1)$ for $n \ge 1$ and $h(0) = 0$. -/
noncomputable def discreteHazard (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (S (n - 1) - S n) / S (n - 1)

/-- Definitional expansion of `discreteHazard`. -/
theorem discreteHazard_def (S : ℕ → ℝ) (n : ℕ) :
    discreteHazard S n = if n = 0 then 0 else (S (n - 1) - S n) / S (n - 1) := by rfl

/-- At `n = 0`, the discrete hazard rate vanishes. -/
@[simp, grind =]
theorem discreteHazard_zero (S : ℕ → ℝ) : discreteHazard S 0 = 0 := by rfl

/-- At `n + 1`, `discreteHazard S (n + 1) = (S n - S (n + 1)) / S n`. -/
@[simp, grind =]
theorem discreteHazard_succ (S : ℕ → ℝ) (n : ℕ) :
    discreteHazard S (n + 1) = (S n - S (n + 1)) / S n := by rfl

/-- Whenever `0 < S n`, `discreteHazard S (n + 1) = 1 - S (n + 1) / S n`. -/
theorem discreteHazard_succ_eq_one_sub {S : ℕ → ℝ} {n : ℕ} (hpos : 0 < S n) :
    discreteHazard S (n + 1) = 1 - S (n + 1) / S n := by
  rw [discreteHazard_succ, sub_div, div_self hpos.ne']

/-- For an antitone nonnegative survival sequence, `discreteHazard S n` is nonnegative. -/
theorem discreteHazard_nonneg {S : ℕ → ℝ} (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (n : ℕ) :
    0 ≤ discreteHazard S n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [discreteHazard_succ]
    exact div_nonneg (sub_nonneg.mpr (hanti (Nat.le_succ k))) (hnn k)

/-- For a nonnegative survival sequence, `discreteHazard S n` is bounded above by `1`. -/
theorem discreteHazard_le_one {S : ℕ → ℝ} (hnn : ∀ n, 0 ≤ S n) (n : ℕ) :
    discreteHazard S n ≤ 1 := by
  cases n with
  | zero => simp
  | succ k =>
    rcases (hnn k).eq_or_lt with hk0 | hkpos
    · rw [discreteHazard_succ, ← hk0, div_zero]; exact zero_le_one
    · rw [discreteHazard_succ_eq_one_sub hkpos]
      exact sub_le_self 1 (div_nonneg (hnn (k + 1)) hkpos.le)

/-- One-step conditional survival ratio $r(n) = S(n + 1) / S(n)$. -/
noncomputable def discreteSurvRatio (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  S (n + 1) / S n

/-- Definitional expansion of `discreteSurvRatio`. -/
theorem discreteSurvRatio_def (S : ℕ → ℝ) (n : ℕ) :
    discreteSurvRatio S n = S (n + 1) / S n := by rfl

/-- Whenever `0 < S n`, `discreteSurvRatio S n = 1 - discreteHazard S (n + 1)`. -/
theorem discreteSurvRatio_eq_one_sub_hazard {S : ℕ → ℝ} {n : ℕ} (hpos : 0 < S n) :
    discreteSurvRatio S n = 1 - discreteHazard S (n + 1) := by
  rw [discreteSurvRatio_def, discreteHazard_succ_eq_one_sub hpos, sub_sub_cancel]

/-- For a nonnegative survival sequence, `discreteSurvRatio S n` is nonnegative. -/
theorem discreteSurvRatio_nonneg {S : ℕ → ℝ} (hnn : ∀ n, 0 ≤ S n) (n : ℕ) :
    0 ≤ discreteSurvRatio S n :=
  div_nonneg (hnn (n + 1)) (hnn n)

/-- For an antitone nonnegative survival sequence, `discreteSurvRatio S n` is at most `1`. -/
theorem discreteSurvRatio_le_one {S : ℕ → ℝ} (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (n : ℕ) :
    discreteSurvRatio S n ≤ 1 := by
  rcases (hnn n).eq_or_lt with hn0 | hnpos
  · rw [discreteSurvRatio_def, ← hn0, div_zero]; exact zero_le_one
  · rw [discreteSurvRatio_def, div_le_one hnpos]; exact hanti (Nat.le_succ n)

/-- Product-limit reconstruction of `S n` from one-step hazards `1 - discreteHazard S (j + 1)`. -/
theorem prod_one_sub_discreteHazard_eq {S : ℕ → ℝ} {n : ℕ} (hS0 : S 0 = 1)
    (hpos : ∀ j < n, 0 < S j) :
    ∏ j ∈ Finset.range n, (1 - discreteHazard S (j + 1)) = S n := by
  induction n with
  | zero => simpa using hS0.symm
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))]
    have hk : 0 < S k := hpos k (Nat.lt_succ_self k)
    rw [← discreteSurvRatio_eq_one_sub_hazard hk, discreteSurvRatio_def, mul_div_cancel₀ _ hk.ne']

/-- Telescoping survival-ratio product identity across `[n₀, H)`. -/
theorem prod_discreteSurvRatio_eq {S : ℕ → ℝ} {n₀ H : ℕ} (hle : n₀ ≤ H)
    (hpos : ∀ j ∈ Finset.Ico n₀ H, 0 < S j) :
    S n₀ * ∏ j ∈ Finset.Ico n₀ H, discreteSurvRatio S j = S H := by
  induction H, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, ← mul_assoc,
      ih (fun j hj ↦ hpos j (Finset.Ico_subset_Ico_right (Nat.le_succ k) hj))]
    have hkpos : 0 < S k := hpos k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    rw [discreteSurvRatio_def, mul_div_cancel₀ _ hkpos.ne']

end DiscreteSurvivalFunctionals

/-! ### Discrete IFR, log-concavity, discrete NBU, and geometric persistence envelopes -/

section DiscreteAgingClasses

/-- Division-free discrete increasing failure rate (IFR) aging class: for all $m \le n$,
$S(n + 1) S(m) \le S(m + 1) S(n)$. -/
def IsDiscreteIFR (S : ℕ → ℝ) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≤ n → S (n + 1) * S m ≤ S (m + 1) * S n

/-- Definitional expansion of `IsDiscreteIFR`. -/
theorem isDiscreteIFR_def {S : ℕ → ℝ} :
    IsDiscreteIFR S ↔ ∀ ⦃m n : ℕ⦄, m ≤ n → S (n + 1) * S m ≤ S (m + 1) * S n := Iff.rfl

/-- Characterization of `IsDiscreteIFR S`. -/
@[simp, grind =]
theorem isDiscreteIFR_iff {S : ℕ → ℝ} :
    IsDiscreteIFR S ↔ ∀ ⦃m n : ℕ⦄, m ≤ n → S (n + 1) * S m ≤ S (m + 1) * S n := Iff.rfl

/-- Discrete new-better-than-used (NBU) aging class: $S(s + t) \le S(s) S(t)$ for all $s, t$. -/
def IsDiscreteNBU (S : ℕ → ℝ) : Prop :=
  ∀ s t : ℕ, S (s + t) ≤ S s * S t

/-- Definitional expansion of `IsDiscreteNBU`. -/
theorem isDiscreteNBU_def {S : ℕ → ℝ} :
    IsDiscreteNBU S ↔ ∀ s t : ℕ, S (s + t) ≤ S s * S t := Iff.rfl

/-- Characterization of `IsDiscreteNBU S`. -/
@[simp, grind =]
theorem isDiscreteNBU_iff {S : ℕ → ℝ} :
    IsDiscreteNBU S ↔ ∀ s t : ℕ, S (s + t) ≤ S s * S t := Iff.rfl

/-- For an antitone nonnegative sequence, `IsDiscreteIFR S` is equivalent to antitonicity of
`discreteSurvRatio S` on the positivity domain `{n | 0 < S n}`. -/
theorem isDiscreteIFR_iff_antitoneOn_survRatio {S : ℕ → ℝ} (hanti : Antitone S)
    (hnn : ∀ n, 0 ≤ S n) :
    IsDiscreteIFR S ↔ AntitoneOn (discreteSurvRatio S) {n | 0 < S n} := by
  rw [isDiscreteIFR_iff]
  constructor
  · intro h m hm n hn hmn
    exact (div_le_div_iff₀ hn hm).mpr (h hmn)
  · intro h m n hmn
    rcases (hnn n).eq_or_lt with hn0 | hnpos
    · have hn1 : S (n + 1) = 0 :=
        le_antisymm ((hanti (Nat.le_succ n)).trans hn0.symm.le) (hnn (n + 1))
      rw [hn1, zero_mul]
      exact mul_nonneg (hnn (m + 1)) (hnn n)
    · have hmpos : 0 < S m := hnpos.trans_le (hanti hmn)
      exact (div_le_div_iff₀ hnpos hmpos).mp (h hmpos hnpos hmn)

/-- For an antitone nonnegative sequence, `IsDiscreteIFR S` is equivalent to monotonicity of the
shifted discrete hazard `n ↦ discreteHazard S (n + 1)` on `{n | 0 < S n}`. -/
theorem isDiscreteIFR_iff_monotoneOn_hazard {S : ℕ → ℝ} (hanti : Antitone S)
    (hnn : ∀ n, 0 ≤ S n) :
    IsDiscreteIFR S ↔ MonotoneOn (fun n ↦ discreteHazard S (n + 1)) {n | 0 < S n} := by
  rw [isDiscreteIFR_iff_antitoneOn_survRatio hanti hnn]
  constructor
  · intro h m hm n hn hmn
    have hle := h hm hn hmn
    rw [discreteSurvRatio_eq_one_sub_hazard hn, discreteSurvRatio_eq_one_sub_hazard hm] at hle
    linarith
  · intro h m hm n hn hmn
    have hle := h hm hn hmn
    rw [discreteSurvRatio_eq_one_sub_hazard hn, discreteSurvRatio_eq_one_sub_hazard hm]
    linarith

/-- For an antitone nonnegative sequence, `IsDiscreteIFR S` is equivalent to discrete
log-concavity `S n * S (n + 2) ≤ S (n + 1) ^ 2`. -/
theorem isDiscreteIFR_iff_logConcave {S : ℕ → ℝ} (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) :
    IsDiscreteIFR S ↔ ∀ n : ℕ, S n * S (n + 2) ≤ S (n + 1) ^ 2 := by
  rw [isDiscreteIFR_iff_antitoneOn_survRatio hanti hnn]
  constructor
  · intro h n
    rcases (hnn (n + 1)).eq_or_lt with h10 | h1pos
    · have h20 : S (n + 2) = 0 :=
        le_antisymm ((hanti (Nat.le_succ (n + 1))).trans h10.symm.le) (hnn (n + 2))
      rw [h20, mul_zero]; positivity
    · have h0pos : 0 < S n := h1pos.trans_le (hanti (Nat.le_succ n))
      have hle := (div_le_div_iff₀ h1pos h0pos).mp (h h0pos h1pos (Nat.le_succ n))
      linarith [sq (S (n + 1))]
  · intro hlc m _ n hn hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have hkpos : 0 < S k := hn.trans_le (hanti (Nat.le_succ k))
      have hstep : discreteSurvRatio S (k + 1) ≤ discreteSurvRatio S k := by
        rw [discreteSurvRatio_def, discreteSurvRatio_def, div_le_div_iff₀ hn hkpos]
        have := hlc k
        linarith [sq (S (k + 1))]
      exact hstep.trans (ih hkpos)

private theorem eq_zero_add_of_isDiscreteIFR {S : ℕ → ℝ} (hIFR : IsDiscreteIFR S)
    (hnn : ∀ n, 0 ≤ S n) (hS0 : S 0 = 1) {t : ℕ} (ht : S t = 0) (k : ℕ) : S (t + k) = 0 := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    have hle := hIFR (m := 0) (n := t + k) (Nat.zero_le _)
    rw [hS0, mul_one, ih, mul_zero] at hle
    exact le_antisymm hle (hnn (t + k + 1))

/-- Every nonnegative `IsDiscreteIFR` sequence with `S 0 = 1` satisfies `IsDiscreteNBU S`. -/
theorem isDiscreteNBU_of_isDiscreteIFR {S : ℕ → ℝ} (hIFR : IsDiscreteIFR S) (hnn : ∀ n, 0 ≤ S n)
    (hS0 : S 0 = 1) : IsDiscreteNBU S := by
  rw [isDiscreteNBU_iff]
  intro s t
  induction t with
  | zero => rw [add_zero, hS0, mul_one]
  | succ t ih =>
    rcases (hnn t).eq_or_lt with ht0 | htpos
    · have hzero : S (s + (t + 1)) = 0 := by
        rw [show s + (t + 1) = t + (s + 1) by omega]
        exact eq_zero_add_of_isDiscreteIFR hIFR hnn hS0 ht0.symm (s + 1)
      rw [hzero]
      exact mul_nonneg (hnn s) (hnn (t + 1))
    · have hcross := hIFR (m := t) (n := s + t) (Nat.le_add_left t s)
      have hmul : S (t + 1) * S (s + t) ≤ S (t + 1) * (S s * S t) :=
        mul_le_mul_of_nonneg_left ih (hnn (t + 1))
      have hcomb : S (s + (t + 1)) * S t ≤ S s * S (t + 1) * S t := by
        rw [show s + (t + 1) = s + t + 1 by omega]
        linarith
      exact le_of_mul_le_mul_right hcomb htpos

/-- Conditional survival upper bound `S (s + t) / S s ≤ S t` under `IsDiscreteNBU S`. -/
theorem div_le_of_isDiscreteNBU {S : ℕ → ℝ} (hNBU : IsDiscreteNBU S) {s t : ℕ} (hs : 0 < S s) :
    S (s + t) / S s ≤ S t :=
  (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hNBU s t)

/-- Geometric persistence upper envelope under `IsDiscreteIFR`: for `n₀ ≤ H` with `0 < S n₀`,
`S H ≤ S n₀ * (discreteSurvRatio S n₀) ^ (H - n₀)`. -/
theorem le_mul_discreteSurvRatio_pow_of_isDiscreteIFR {S : ℕ → ℝ} (hIFR : IsDiscreteIFR S)
    (hnn : ∀ n, 0 ≤ S n) {n₀ H : ℕ} (hle : n₀ ≤ H) (hpos : 0 < S n₀) :
    S H ≤ S n₀ * discreteSurvRatio S n₀ ^ (H - n₀) := by
  induction H, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : S (k + 1) ≤ S k * discreteSurvRatio S n₀ := by
      rw [discreteSurvRatio_def, ← mul_div_assoc, le_div_iff₀ hpos, mul_comm (S k)]
      exact hIFR hk
    have hsub : k + 1 - n₀ = k - n₀ + 1 := by omega
    rw [hsub, pow_succ, ← mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_right ih (discreteSurvRatio_nonneg hnn n₀))

/-- Adaptive-horizon geometric persistence envelope: for `ℓ ≤ H` with `0 < S (H - ℓ)`,
`S H ≤ S (H - ℓ) * (discreteSurvRatio S (H - ℓ)) ^ ℓ`. -/
theorem le_mul_discreteSurvRatio_pow_sub {S : ℕ → ℝ} (hIFR : IsDiscreteIFR S)
    (hnn : ∀ n, 0 ≤ S n) {ℓ H : ℕ} (hℓ : ℓ ≤ H) (hpos : 0 < S (H - ℓ)) :
    S H ≤ S (H - ℓ) * discreteSurvRatio S (H - ℓ) ^ ℓ := by
  have h := le_mul_discreteSurvRatio_pow_of_isDiscreteIFR hIFR hnn (Nat.sub_le H ℓ) hpos
  rwa [Nat.sub_sub_self hℓ] at h

/-- Exact relative-tightness factorization of the geometric persistence envelope whenever `ℓ ≤ H`
and `0 < S H` for an antitone survival sequence. -/
theorem geom_envelope_rel_ratio_eq {S : ℕ → ℝ} (hanti : Antitone S) {ℓ H : ℕ} (hℓ : ℓ ≤ H)
    (hpos : 0 < S H) :
    S (H - ℓ) * discreteSurvRatio S (H - ℓ) ^ ℓ / S H =
      ∏ j ∈ Finset.Ico (H - ℓ) H, (discreteSurvRatio S (H - ℓ) / discreteSurvRatio S j) := by
  have hS0pos : 0 < S (H - ℓ) := hpos.trans_le (hanti (Nat.sub_le H ℓ))
  have hIco_pos : ∀ j ∈ Finset.Ico (H - ℓ) H, 0 < S j := fun j hj ↦
    hpos.trans_le (hanti (Finset.mem_Ico.mp hj).2.le)
  have hprod := prod_discreteSurvRatio_eq (Nat.sub_le H ℓ) hIco_pos
  have hcard : (Finset.Ico (H - ℓ) H).card = ℓ := by rw [Nat.card_Ico]; omega
  rw [← hprod, mul_div_mul_left _ _ hS0pos.ne', Finset.prod_div_distrib, Finset.prod_const, hcard]

/-- Relative tightness of the geometric persistence envelope under `IsDiscreteIFR`: the envelope
ratio factors as the product of step-ratio quotients and is bounded below by `1`. -/
theorem geom_envelope_rel_tightness {S : ℕ → ℝ} (hIFR : IsDiscreteIFR S) (hanti : Antitone S)
    {ℓ H : ℕ} (hℓ : ℓ ≤ H) (hpos : 0 < S H) :
    S (H - ℓ) * discreteSurvRatio S (H - ℓ) ^ ℓ / S H =
        ∏ j ∈ Finset.Ico (H - ℓ) H, (discreteSurvRatio S (H - ℓ) / discreteSurvRatio S j) ∧
      1 ≤ S (H - ℓ) * discreteSurvRatio S (H - ℓ) ^ ℓ / S H := by
  have heq := geom_envelope_rel_ratio_eq hanti hℓ hpos
  refine ⟨heq, ?_⟩
  rw [heq]
  refine Finset.one_le_prod₀ fun j hj ↦ ?_
  have hj1 : j + 1 ≤ H := (Finset.mem_Ico.mp hj).2
  have hj0 : H - ℓ ≤ j := (Finset.mem_Ico.mp hj).1
  have hSj : 0 < S j := hpos.trans_le (hanti (Nat.le_of_succ_le hj1))
  have hSj1 : 0 < S (j + 1) := hpos.trans_le (hanti hj1)
  have hSbase : 0 < S (H - ℓ) := hSj.trans_le (hanti hj0)
  have hrpos : 0 < discreteSurvRatio S j := div_pos hSj1 hSj
  rw [one_le_div hrpos]
  exact (div_le_div_iff₀ hSj hSbase).mpr (hIFR hj0)

/-- Discretization bridge: evaluating `survivalFun μ` at natural numbers preserves `IsIFR`. -/
theorem isDiscreteIFR_survivalFun_of_isIFR (μ : Measure ℝ) [IsIFR μ] :
    IsDiscreteIFR (fun n : ℕ ↦ survivalFun μ n) := by
  rw [isDiscreteIFR_iff]
  intro m n hmn
  simpa only [Nat.cast_add, Nat.cast_one] using
    survivalFun_add_mul_le μ (s := (m : ℝ)) (t := (n : ℝ)) (δ := 1)
      (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) zero_le_one

/-- Discretization bridge: evaluating `survivalFun μ` at natural numbers preserves `IsNBU`. -/
theorem isDiscreteNBU_survivalFun_of_isNBU (μ : Measure ℝ) [IsNBU μ] :
    IsDiscreteNBU (fun n : ℕ ↦ survivalFun μ n) := by
  rw [isDiscreteNBU_iff]
  intro s t
  simpa only [Nat.cast_add] using
    survivalFun_add_le μ (s := (s : ℝ)) (t := (t : ℝ)) (Nat.cast_nonneg s) (Nat.cast_nonneg t)

end DiscreteAgingClasses

/-! ### Discrete age-replacement renewal cost rate and single-crossing optimality -/

section DiscreteAgeReplacement

/-- Truncated mean lifetime $M(\tau) = \sum_{n=0}^{\tau - 1} S(n)$ up to replacement age $\tau$.
-/
def discreteTruncMean (S : ℕ → ℝ) (τ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range τ, S n

/-- Definitional expansion of `discreteTruncMean`. -/
theorem discreteTruncMean_def (S : ℕ → ℝ) (τ : ℕ) :
    discreteTruncMean S τ = ∑ n ∈ Finset.range τ, S n := by rfl

/-- At horizon `0`, the truncated mean lifetime vanishes. -/
@[simp, grind =]
theorem discreteTruncMean_zero (S : ℕ → ℝ) : discreteTruncMean S 0 = 0 := by
  rw [discreteTruncMean_def, Finset.range_zero, Finset.sum_empty]

/-- One-step recursion for the truncated mean lifetime. -/
@[simp, grind =]
theorem discreteTruncMean_succ (S : ℕ → ℝ) (τ : ℕ) :
    discreteTruncMean S (τ + 1) = discreteTruncMean S τ + S τ := by
  rw [discreteTruncMean_def, Finset.sum_range_succ, discreteTruncMean_def]

/-- For a nonnegative survival sequence, `discreteTruncMean S τ` is nonnegative. -/
theorem discreteTruncMean_nonneg {S : ℕ → ℝ} (hnn : ∀ n, 0 ≤ S n) (τ : ℕ) :
    0 ≤ discreteTruncMean S τ :=
  Finset.sum_nonneg fun n _ ↦ hnn n

/-- For a nonnegative survival sequence with `0 < S 0`, `discreteTruncMean S τ` is strictly
positive for every `0 < τ`. -/
theorem discreteTruncMean_pos {S : ℕ → ℝ} (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0) {τ : ℕ}
    (hτ : 0 < τ) : 0 < discreteTruncMean S τ :=
  hS0.trans_le (Finset.single_le_sum (fun n _ ↦ hnn n) (Finset.mem_range.mpr hτ))

/-- For a nonnegative survival sequence, `discreteTruncMean S` is monotone on `ℕ`. -/
theorem monotone_discreteTruncMean {S : ℕ → ℝ} (hnn : ∀ n, 0 ≤ S n) :
    Monotone (discreteTruncMean S) := by
  intro a b hab
  rw [discreteTruncMean_def, discreteTruncMean_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ hnn _

/-- Expected cycle cost numerator $N(\tau) = c_P S(\tau) + c_F (1 - S(\tau))$ under preventive
cost `cP` and failure cost `cF`. -/
def ageReplacementCostNum (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) : ℝ :=
  cP * S τ + cF * (1 - S τ)

/-- Definitional expansion of `ageReplacementCostNum`. -/
theorem ageReplacementCostNum_def (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) :
    ageReplacementCostNum S cP cF τ = cP * S τ + cF * (1 - S τ) := by rfl

/-- Exact one-step increment of `ageReplacementCostNum`:
`N(τ + 1) - N(τ) = (cF - cP) * (S τ - S (τ + 1))`. -/
theorem ageReplacementCostNum_succ_sub (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) :
    ageReplacementCostNum S cP cF (τ + 1) - ageReplacementCostNum S cP cF τ =
      (cF - cP) * (S τ - S (τ + 1)) := by
  rw [ageReplacementCostNum_def, ageReplacementCostNum_def]; ring

/-- Discrete age-replacement long-run renewal cost rate $J(\tau) = N(\tau) / M(\tau)$. -/
noncomputable def ageReplacementCost (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) : ℝ :=
  ageReplacementCostNum S cP cF τ / discreteTruncMean S τ

/-- Definitional expansion of `ageReplacementCost`. -/
theorem ageReplacementCost_def (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) :
    ageReplacementCost S cP cF τ =
      ageReplacementCostNum S cP cF τ / discreteTruncMean S τ := by rfl

/-- One-step convex-combination identity for `ageReplacementCost`:
$J(\tau + 1) - J(\tau) = \frac{S(\tau)}{M(\tau + 1)}\bigl((c_F - c_P) h(\tau + 1) - J(\tau)\bigr)$.
-/
theorem ageReplacementCost_succ_sub_eq {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hM : 0 < discreteTruncMean S τ) (hS : 0 < S τ) :
    ageReplacementCost S cP cF (τ + 1) - ageReplacementCost S cP cF τ =
      S τ / discreteTruncMean S (τ + 1) *
        ((cF - cP) * discreteHazard S (τ + 1) - ageReplacementCost S cP cF τ) := by
  rw [ageReplacementCost_def, ageReplacementCost_def, discreteHazard_succ]
  have hN : ageReplacementCostNum S cP cF (τ + 1) =
      ageReplacementCostNum S cP cF τ + (cF - cP) * (S τ - S (τ + 1)) := by
    linarith [ageReplacementCostNum_succ_sub S cP cF τ]
  rw [hN, discreteTruncMean_succ]
  have hM1' : discreteTruncMean S τ + S τ ≠ 0 := by linarith
  have hM' : discreteTruncMean S τ ≠ 0 := hM.ne'
  have hS' : S τ ≠ 0 := hS.ne'
  field_simp [hM1', hM', hS']
  ring

/-- Exact one-step decrease criterion: $J(\tau + 1) \le J(\tau)$ if and only if
$h(\tau + 1) \le J(\tau) / (c_F - c_P)$. -/
theorem ageReplacementCost_succ_le_iff {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hM : 0 < discreteTruncMean S τ) (hS : 0 < S τ) (hC : cP < cF) :
    ageReplacementCost S cP cF (τ + 1) ≤ ageReplacementCost S cP cF τ ↔
      discreteHazard S (τ + 1) ≤ ageReplacementCost S cP cF τ / (cF - cP) := by
  have hM1 : 0 < discreteTruncMean S (τ + 1) := by rw [discreteTruncMean_succ]; linarith
  have hθ : 0 < S τ / discreteTruncMean S (τ + 1) := div_pos hS hM1
  have hCpos : 0 < cF - cP := sub_pos.mpr hC
  rw [← sub_nonpos, ageReplacementCost_succ_sub_eq hM hS, mul_nonpos_iff, le_div_iff₀' hCpos]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨hθ.le, by linarith⟩

/-- Exact one-step strict increase criterion: $J(\tau) < J(\tau + 1)$ if and only if
$J(\tau) / (c_F - c_P) < h(\tau + 1)$. -/
theorem ageReplacementCost_lt_succ_iff {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hM : 0 < discreteTruncMean S τ) (hS : 0 < S τ) (hC : cP < cF) :
    ageReplacementCost S cP cF τ < ageReplacementCost S cP cF (τ + 1) ↔
      ageReplacementCost S cP cF τ / (cF - cP) < discreteHazard S (τ + 1) := by
  rw [← not_le, ← not_le, ageReplacementCost_succ_le_iff hM hS hC]

/-- Exact one-step weak increase criterion: $J(\tau) \le J(\tau + 1)$ if and only if
$J(\tau) / (c_F - c_P) \le h(\tau + 1)$. -/
theorem ageReplacementCost_le_succ_iff {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hM : 0 < discreteTruncMean S τ) (hS : 0 < S τ) (hC : cP < cF) :
    ageReplacementCost S cP cF τ ≤ ageReplacementCost S cP cF (τ + 1) ↔
      ageReplacementCost S cP cF τ / (cF - cP) ≤ discreteHazard S (τ + 1) := by
  have hM1 : 0 < discreteTruncMean S (τ + 1) := by rw [discreteTruncMean_succ]; linarith
  have hθ : 0 < S τ / discreteTruncMean S (τ + 1) := div_pos hS hM1
  have hCpos : 0 < cF - cP := sub_pos.mpr hC
  rw [← sub_nonneg, ageReplacementCost_succ_sub_eq hM hS, mul_nonneg_iff, div_le_iff₀' hCpos]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨hθ.le, by linarith⟩

/-- Exact one-step strict decrease criterion: $J(\tau + 1) < J(\tau)$ if and only if
$h(\tau + 1) < J(\tau) / (c_F - c_P)$. -/
theorem ageReplacementCost_succ_lt_iff {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hM : 0 < discreteTruncMean S τ) (hS : 0 < S τ) (hC : cP < cF) :
    ageReplacementCost S cP cF (τ + 1) < ageReplacementCost S cP cF τ ↔
      discreteHazard S (τ + 1) < ageReplacementCost S cP cF τ / (cF - cP) := by
  rw [← not_le, ← not_le, ageReplacementCost_le_succ_iff hM hS hC]

/-- Beyond the support of `S` (when `S τ = 0` and `S (τ + 1) = 0`), the age-replacement cost rate
is constant from `τ` to `τ + 1`. -/
theorem ageReplacementCost_succ_eq_of_zero {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hτ : S τ = 0) (hτ1 : S (τ + 1) = 0) :
    ageReplacementCost S cP cF (τ + 1) = ageReplacementCost S cP cF τ := by
  rw [ageReplacementCost_def, ageReplacementCost_def, ageReplacementCostNum_def,
    ageReplacementCostNum_def, discreteTruncMean_succ, hτ, hτ1, add_zero]

/-- Single-crossing propagation under `IsDiscreteIFR`: once `J(τ) ≤ J(τ + 1)` at `τ ≥ 1`, we have
`J(τ + 1) ≤ J(τ + 2)`. -/
theorem ageReplacementCost_le_succ_of_le_succ {S : ℕ → ℝ} {cP cF : ℝ}
    (hIFR : IsDiscreteIFR S) (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0)
    (hC : cP < cF) {τ : ℕ} (hτ : 1 ≤ τ)
    (hstep : ageReplacementCost S cP cF τ ≤ ageReplacementCost S cP cF (τ + 1)) :
    ageReplacementCost S cP cF (τ + 1) ≤ ageReplacementCost S cP cF (τ + 2) := by
  rcases (hnn (τ + 1)).eq_or_lt with h10 | h1pos
  · have h20 : S (τ + 2) = 0 :=
      le_antisymm ((hanti (Nat.le_succ (τ + 1))).trans h10.symm.le) (hnn (τ + 2))
    exact (ageReplacementCost_succ_eq_of_zero h10.symm h20).ge
  · have h0pos : 0 < S τ := h1pos.trans_le (hanti (Nat.le_succ τ))
    have hM : 0 < discreteTruncMean S τ := discreteTruncMean_pos hnn hS0 (by omega)
    have hM1 : 0 < discreteTruncMean S (τ + 1) := discreteTruncMean_pos hnn hS0 (by omega)
    have hCpos : 0 < cF - cP := sub_pos.mpr hC
    have hJ0_le : ageReplacementCost S cP cF τ ≤ (cF - cP) * discreteHazard S (τ + 1) :=
      (div_le_iff₀' hCpos).mp ((ageReplacementCost_le_succ_iff hM h0pos hC).mp hstep)
    have hθ_le : S τ / discreteTruncMean S (τ + 1) ≤ 1 := by
      rw [div_le_one hM1, discreteTruncMean_succ]; linarith
    have hJ1_le : ageReplacementCost S cP cF (τ + 1) ≤ (cF - cP) * discreteHazard S (τ + 1) := by
      have hid := ageReplacementCost_succ_sub_eq (cP := cP) (cF := cF) hM h0pos
      have hnonneg : 0 ≤ (cF - cP) * discreteHazard S (τ + 1) - ageReplacementCost S cP cF τ :=
        sub_nonneg.mpr hJ0_le
      have hmul := mul_le_mul_of_nonneg_right hθ_le hnonneg
      rw [one_mul] at hmul
      linarith
    have hh_mono : discreteHazard S (τ + 1) ≤ discreteHazard S (τ + 2) :=
      (isDiscreteIFR_iff_monotoneOn_hazard hanti hnn).mp hIFR h0pos h1pos (Nat.le_succ τ)
    have hJ1_le2 : ageReplacementCost S cP cF (τ + 1) ≤ (cF - cP) * discreteHazard S (τ + 2) :=
      hJ1_le.trans (mul_le_mul_of_nonneg_left hh_mono hCpos.le)
    exact (ageReplacementCost_le_succ_iff hM1 h1pos hC).mpr ((div_le_iff₀' hCpos).mpr hJ1_le2)

/-- Post-crossing monotonicity under `IsDiscreteIFR`: if `J(τ₀) ≤ J(τ₀ + 1)` at `τ₀ ≥ 1`, then
`ageReplacementCost S cP cF` is monotone on `Set.Ici τ₀`. -/
theorem ageReplacementCost_monotoneOn_of_le_succ {S : ℕ → ℝ} {cP cF : ℝ}
    (hIFR : IsDiscreteIFR S) (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0)
    (hC : cP < cF) {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀)
    (hstep : ageReplacementCost S cP cF τ₀ ≤ ageReplacementCost S cP cF (τ₀ + 1)) :
    MonotoneOn (ageReplacementCost S cP cF) (Set.Ici τ₀) := by
  have hall : ∀ k : ℕ, ageReplacementCost S cP cF (τ₀ + k) ≤
      ageReplacementCost S cP cF (τ₀ + k + 1) := fun k ↦ by
    induction k with
    | zero => simpa using hstep
    | succ k ih =>
      exact ageReplacementCost_le_succ_of_le_succ hIFR hanti hnn hS0 hC
        (hτ₀.trans (Nat.le_add_right τ₀ k)) ih
  intro a ha b hb hab
  have ha' : τ₀ ≤ a := ha
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hkeq : k = τ₀ + (k - τ₀) := by omega
    have hnext := hall (k - τ₀)
    rw [← hkeq] at hnext
    exact (ih (ha'.trans hak)).trans hnext

/-- Discrete quasi-convexity of `ageReplacementCost` on `{τ | 1 ≤ τ}` under `IsDiscreteIFR`:
for `1 ≤ τ₁ ≤ τ₂ ≤ τ₃`, `J(τ₂) ≤ max (J(τ₁)) (J(τ₃))`. -/
theorem ageReplacementCost_quasiconvex {S : ℕ → ℝ} {cP cF : ℝ}
    (hIFR : IsDiscreteIFR S) (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0)
    (hC : cP < cF) {τ₁ τ₂ τ₃ : ℕ} (h1 : 1 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h23 : τ₂ ≤ τ₃) :
    ageReplacementCost S cP cF τ₂ ≤
      max (ageReplacementCost S cP cF τ₁) (ageReplacementCost S cP cF τ₃) := by
  by_cases hcross : ∃ k : ℕ, τ₁ ≤ k ∧ k < τ₂ ∧
      ageReplacementCost S cP cF k ≤ ageReplacementCost S cP cF (k + 1)
  · obtain ⟨k, hk1, hk2, hstep⟩ := hcross
    have hmono := ageReplacementCost_monotoneOn_of_le_succ hIFR hanti hnn hS0 hC (by omega) hstep
    exact (hmono hk2.le (hk2.le.trans h23) h23).trans (le_max_right _ _)
  · push Not at hcross
    have hdec : ∀ m : ℕ, τ₁ ≤ m → m ≤ τ₂ →
        ageReplacementCost S cP cF m ≤ ageReplacementCost S cP cF τ₁ := by
      intro m h1m hm2
      induction m, h1m using Nat.le_induction with
      | base => exact le_rfl
      | succ k h1k ih =>
        have hlt := hcross k h1k (Nat.lt_of_succ_le hm2)
        exact hlt.le.trans (ih (Nat.le_of_succ_le hm2))
    exact (hdec τ₂ h12 le_rfl).trans (le_max_left _ _)

/-- First-crossing global optimality under `IsDiscreteIFR`: if `1 ≤ τStar` satisfies
`J(τStar) ≤ J(τStar + 1)` and `J(τ + 1) ≤ J(τ)` for all `1 ≤ τ < τStar`, then `τStar` globally
minimizes `ageReplacementCost S cP cF` over all `τ ≥ 1`. -/
theorem isMinOn_ageReplacementCost_of_first_crossing {S : ℕ → ℝ} {cP cF : ℝ}
    (hIFR : IsDiscreteIFR S) (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0)
    (hC : cP < cF) {τStar : ℕ} (hτStar : 1 ≤ τStar)
    (hcross : ageReplacementCost S cP cF τStar ≤ ageReplacementCost S cP cF (τStar + 1))
    (hbefore : ∀ τ, 1 ≤ τ → τ < τStar →
      ageReplacementCost S cP cF (τ + 1) ≤ ageReplacementCost S cP cF τ) :
    ∀ τ, 1 ≤ τ → ageReplacementCost S cP cF τStar ≤ ageReplacementCost S cP cF τ := by
  have hmono := ageReplacementCost_monotoneOn_of_le_succ hIFR hanti hnn hS0 hC hτStar hcross
  intro τ hτ
  rcases le_or_gt τStar τ with hge | hlt
  · exact hmono Set.self_mem_Ici hge hge
  · have hdown : ∀ k : ℕ, τ + k ≤ τStar →
        ageReplacementCost S cP cF (τ + k) ≤ ageReplacementCost S cP cF τ := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        exact (hbefore (τ + k) (by omega) (by omega)).trans (ih (by omega))
    have heq : τ + (τStar - τ) = τStar := by omega
    simpa [heq] using hdown (τStar - τ) (by omega)

/-- Existence of a finite global minimizer of `ageReplacementCost` on `{τ | 1 ≤ τ}` under
`IsDiscreteIFR` whenever at least one non-decreasing step occurs. -/
theorem exists_min_ageReplacementCost_of_exists_le_succ {S : ℕ → ℝ} {cP cF : ℝ}
    (hIFR : IsDiscreteIFR S) (hanti : Antitone S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0)
    (hC : cP < cF)
    (hex : ∃ τ : ℕ, 1 ≤ τ ∧ ageReplacementCost S cP cF τ ≤ ageReplacementCost S cP cF (τ + 1)) :
    ∃ τStar : ℕ, 1 ≤ τStar ∧
      ∀ τ, 1 ≤ τ → ageReplacementCost S cP cF τStar ≤ ageReplacementCost S cP cF τ := by
  classical
  set τStar := Nat.find hex
  have hspec : 1 ≤ τStar ∧
      ageReplacementCost S cP cF τStar ≤ ageReplacementCost S cP cF (τStar + 1) :=
    Nat.find_spec hex
  refine ⟨τStar, hspec.1,
    isMinOn_ageReplacementCost_of_first_crossing hIFR hanti hnn hS0 hC hspec.1 hspec.2 ?_⟩
  intro τ hτ hlt
  have hnot := Nat.find_min hex hlt
  push Not at hnot
  exact (hnot hτ).le

/-- Asymptotic reactive-care limit: for a summable nonnegative survival sequence with `0 < S 0`,
`ageReplacementCost S cP cF τ` converges to `cF / ∑' n, S n` as `τ → ∞`. -/
theorem tendsto_ageReplacementCost_atTop {S : ℕ → ℝ} (cP cF : ℝ)
    (hsum : Summable S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0) :
    Tendsto (ageReplacementCost S cP cF) atTop (𝓝 (cF / ∑' n, S n)) := by
  have hS_zero : Tendsto S atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnum : Tendsto (ageReplacementCostNum S cP cF) atTop (𝓝 cF) := by
    have h1 : Tendsto (fun n ↦ cP * S n) atTop (𝓝 (cP * 0)) := tendsto_const_nhds.mul hS_zero
    have h2 : Tendsto (fun n ↦ cF * (1 - S n)) atTop (𝓝 (cF * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hS_zero)
    have h := h1.add h2
    have hfn : ageReplacementCostNum S cP cF = fun n ↦ cP * S n + cF * (1 - S n) :=
      funext (ageReplacementCostNum_def S cP cF)
    rw [hfn]
    simpa using h
  have hden : Tendsto (discreteTruncMean S) atTop (𝓝 (∑' n, S n)) := by
    have hfn : discreteTruncMean S = fun n ↦ ∑ i ∈ Finset.range n, S i :=
      funext (discreteTruncMean_def S)
    rw [hfn]
    exact hsum.hasSum.tendsto_sum_nat
  have htsum_pos : 0 < ∑' n, S n :=
    hS0.trans_le (hsum.le_tsum 0 fun n _ ↦ hnn n)
  have hdiv : ageReplacementCost S cP cF =
      fun n ↦ ageReplacementCostNum S cP cF n / discreteTruncMean S n :=
    funext (ageReplacementCost_def S cP cF)
  rw [hdiv]
  exact hnum.div hden htsum_pos.ne'

/-- When `ageReplacementCost` is globally nonincreasing on `{τ | 1 ≤ τ}`, the asymptotic
reactive-care cost rate `cF / ∑' n, S n` lower-bounds every finite replacement age `τ ≥ 1`. -/
theorem reactive_limit_le_ageReplacementCost_of_antitone {S : ℕ → ℝ} {cP cF : ℝ}
    (hsum : Summable S) (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0)
    (hdec : ∀ τ, 1 ≤ τ → ageReplacementCost S cP cF (τ + 1) ≤ ageReplacementCost S cP cF τ) :
    ∀ τ, 1 ≤ τ → cF / ∑' n, S n ≤ ageReplacementCost S cP cF τ := by
  intro τ hτ
  have hle_all : ∀ n, τ ≤ n → ageReplacementCost S cP cF n ≤ ageReplacementCost S cP cF τ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hdec k (hτ.trans hk)).trans ih
  exact le_of_tendsto (tendsto_ageReplacementCost_atTop cP cF hsum hnn hS0)
    ((eventually_ge_atTop τ).mono hle_all)

end DiscreteAgeReplacement

/-! ### Geometric, deterministic finite-support, and two-geometric mixture witnesses -/

section ConcreteWitnesses

/-- Every geometric sequence `n ↦ r ^ n` satisfies `IsDiscreteIFR` with equality. -/
theorem isDiscreteIFR_geom (r : ℝ) : IsDiscreteIFR (fun n : ℕ ↦ r ^ n) := by
  rw [isDiscreteIFR_iff]
  intro m n _
  rw [← pow_add, ← pow_add, show n + 1 + m = m + 1 + n by omega]

/-- Every geometric sequence `n ↦ r ^ n` satisfies `IsDiscreteNBU` with equality. -/
theorem isDiscreteNBU_geom (r : ℝ) : IsDiscreteNBU (fun n : ℕ ↦ r ^ n) := by
  rw [isDiscreteNBU_iff]
  intro s t
  rw [pow_add]

/-- A nonzero geometric sequence has constant one-step survival ratio `r`. -/
theorem discreteSurvRatio_geom {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    discreteSurvRatio (fun k : ℕ ↦ r ^ k) n = r := by
  rw [discreteSurvRatio_def, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n hr)]

/-- A nonzero geometric sequence has constant discrete hazard rate `1 - r` at all `n + 1`. -/
theorem discreteHazard_geom_succ {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    discreteHazard (fun k : ℕ ↦ r ^ k) (n + 1) = 1 - r := by
  rw [discreteHazard_succ, pow_succ, sub_div, div_self (pow_ne_zero n hr),
    mul_div_cancel_left₀ _ (pow_ne_zero n hr)]

/-- Closed-form truncated mean lifetime `(1 - r ^ τ) / (1 - r)` of a geometric sequence. -/
theorem discreteTruncMean_geom {r : ℝ} (hr : r ≠ 1) (τ : ℕ) :
    discreteTruncMean (fun k : ℕ ↦ r ^ k) τ = (1 - r ^ τ) / (1 - r) := by
  rw [discreteTruncMean_def, geom_sum_eq hr, ← neg_div_neg_eq]; ring

/-- Closed-form decomposition of the geometric age-replacement cost rate for `0 < r < 1` and
`1 ≤ τ`: `J(τ) = cF * (1 - r) + cP * (1 - r) * r ^ τ / (1 - r ^ τ)`. -/
theorem ageReplacementCost_geom {r cP cF : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {τ : ℕ} (hτ : 1 ≤ τ) :
    ageReplacementCost (fun k : ℕ ↦ r ^ k) cP cF τ =
      cF * (1 - r) + cP * (1 - r) * r ^ τ / (1 - r ^ τ) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have hpow_lt : r ^ τ < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have h1rτ : 1 - r ^ τ ≠ 0 := by linarith
  rw [ageReplacementCost_def, ageReplacementCostNum_def, discreteTruncMean_geom hr1.ne]
  field_simp [h1r, h1rτ]
  ring

/-- Asymptotic reactive-care limit `cF * (1 - r)` for a geometric survival sequence `0 < r < 1`. -/
theorem tendsto_ageReplacementCost_geom {r : ℝ} (cP cF : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (ageReplacementCost (fun k : ℕ ↦ r ^ k) cP cF) atTop (𝓝 (cF * (1 - r))) := by
  have hlim := tendsto_ageReplacementCost_atTop cP cF
    (summable_geometric_of_lt_one hr0.le hr1) (fun n ↦ pow_nonneg hr0.le n) (by simp)
  rwa [tsum_geometric_of_lt_one hr0.le hr1, div_inv_eq_mul] at hlim

/-- For a geometric survival sequence (`0 < r < 1`) with `0 < cP`, the reactive-care limit
`cF * (1 - r)` strictly beats every finite replacement age `τ ≥ 1`. -/
theorem reactive_limit_lt_ageReplacementCost_geom {r cP cF : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcP : 0 < cP) {τ : ℕ} (hτ : 1 ≤ τ) :
    cF * (1 - r) < ageReplacementCost (fun k : ℕ ↦ r ^ k) cP cF τ := by
  rw [ageReplacementCost_geom hr0 hr1 hτ]
  have hpos : 0 < cP * (1 - r) * r ^ τ / (1 - r ^ τ) :=
    div_pos (mul_pos (mul_pos hcP (sub_pos.mpr hr1)) (pow_pos hr0 τ))
      (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
  linarith

/-- Deterministic lifetime `T = 2` survival sequence: `1` at `n = 0, 1` and `0` for `n ≥ 2`. -/
def detTwoSurv (n : ℕ) : ℝ :=
  if n < 2 then 1 else 0

/-- Definitional expansion of `detTwoSurv`. -/
theorem detTwoSurv_def (n : ℕ) : detTwoSurv n = if n < 2 then 1 else 0 := by rfl

/-- `detTwoSurv 0 = 1`. -/
@[simp, grind =]
theorem detTwoSurv_zero : detTwoSurv 0 = 1 := by rfl

/-- `detTwoSurv 1 = 1`. -/
@[simp, grind =]
theorem detTwoSurv_one : detTwoSurv 1 = 1 := by rfl

/-- `detTwoSurv n = 0` for all `2 ≤ n`. -/
theorem detTwoSurv_of_two_le {n : ℕ} (hn : 2 ≤ n) : detTwoSurv n = 0 := by
  rw [detTwoSurv_def, ite_eq_right (not_lt.mpr hn)]

/-- `detTwoSurv` is everywhere nonnegative. -/
theorem detTwoSurv_nonneg (n : ℕ) : 0 ≤ detTwoSurv n := by
  rw [detTwoSurv_def]; split_ifs <;> norm_num

/-- `detTwoSurv` is antitone on `ℕ`. -/
theorem antitone_detTwoSurv : Antitone detTwoSurv := by
  intro m n hmn
  rw [detTwoSurv_def, detTwoSurv_def]
  split_ifs with h1 h2 <;> norm_num; omega

/-- `detTwoSurv` is a finite-support discrete IFR sequence. -/
theorem isDiscreteIFR_detTwoSurv : IsDiscreteIFR detTwoSurv := by
  rw [isDiscreteIFR_iff]
  intro m n hmn
  rw [detTwoSurv_def, detTwoSurv_def, detTwoSurv_def, detTwoSurv_def]
  split_ifs <;> norm_num at * <;> omega

/-- `detTwoSurv` is summable with total mean `∑' n, detTwoSurv n = 2`. -/
theorem hasSum_detTwoSurv : HasSum detTwoSurv 2 := by
  have h : ∀ n ∉ ({0, 1} : Finset ℕ), detTwoSurv n = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact detTwoSurv_of_two_le (by omega)
  have hsum : ∑ n ∈ ({0, 1} : Finset ℕ), detTwoSurv n = 2 := by norm_num
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero h

/-- The mean lifetime `∑' n, detTwoSurv n` equals `2`. -/
theorem tsum_detTwoSurv : ∑' n, detTwoSurv n = 2 :=
  hasSum_detTwoSurv.tsum_eq

/-- For `detTwoSurv`, preventive replacement at `τ = 1` achieves cost rate `cP`. -/
theorem ageReplacementCost_detTwoSurv_one (cP cF : ℝ) :
    ageReplacementCost detTwoSurv cP cF 1 = cP := by
  rw [ageReplacementCost_def, ageReplacementCostNum_def, discreteTruncMean_succ,
    discreteTruncMean_zero, detTwoSurv_one, detTwoSurv_zero]
  ring

/-- For `detTwoSurv`, every replacement age `τ ≥ 2` yields the reactive cost rate `cF / 2`. -/
theorem ageReplacementCost_detTwoSurv_of_two_le (cP cF : ℝ) {τ : ℕ} (hτ : 2 ≤ τ) :
    ageReplacementCost detTwoSurv cP cF τ = cF / 2 := by
  have hM : discreteTruncMean detTwoSurv τ = 2 := by
    induction τ, hτ using Nat.le_induction with
    | base =>
      rw [discreteTruncMean_succ, discreteTruncMean_succ, discreteTruncMean_zero, detTwoSurv_zero,
        detTwoSurv_one]
      norm_num
    | succ k hk ih =>
      rw [discreteTruncMean_succ, ih, detTwoSurv_of_two_le hk, add_zero]
  rw [ageReplacementCost_def, ageReplacementCostNum_def, detTwoSurv_of_two_le hτ, hM]
  ring

/-- When `cP < cF / 2`, preventive replacement at `τ = 1` strictly beats `τ = 2` (and the
reactive-care limit `cF / ∑' n, detTwoSurv n = cF / 2`) for `detTwoSurv`. -/
theorem ageReplacementCost_detTwoSurv_one_lt_two {cP cF : ℝ} (h : cP < cF / 2) :
    ageReplacementCost detTwoSurv cP cF 1 < ageReplacementCost detTwoSurv cP cF 2 ∧
      ageReplacementCost detTwoSurv cP cF 2 = cF / ∑' n, detTwoSurv n := by
  rw [ageReplacementCost_detTwoSurv_one, ageReplacementCost_detTwoSurv_of_two_le cP cF le_rfl,
    tsum_detTwoSurv]
  exact ⟨h, rfl⟩

/-- When `cP ≤ cF / 2`, `τ = 1` globally minimizes `ageReplacementCost detTwoSurv cP cF` over all
`τ ≥ 1`. -/
theorem isMinOn_ageReplacementCost_detTwoSurv_one {cP cF : ℝ} (h : cP ≤ cF / 2) :
    ∀ τ, 1 ≤ τ → ageReplacementCost detTwoSurv cP cF 1 ≤ ageReplacementCost detTwoSurv cP cF τ := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ with rfl | hgt
  · exact le_rfl
  · rw [ageReplacementCost_detTwoSurv_one, ageReplacementCost_detTwoSurv_of_two_le cP cF (by omega)]
    exact h

/-- Two-geometric survival mixture `S n = (1/2) * (1/2)^n + (1/2) * (1/4)^n`. -/
noncomputable def twoGeomMixSurv (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n

/-- Definitional expansion of `twoGeomMixSurv`. -/
theorem twoGeomMixSurv_def (n : ℕ) :
    twoGeomMixSurv n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by rfl

/-- `twoGeomMixSurv 0 = 1`. -/
@[simp, grind =]
theorem twoGeomMixSurv_zero : twoGeomMixSurv 0 = 1 := by
  rw [twoGeomMixSurv_def]; norm_num

/-- `twoGeomMixSurv` is everywhere nonnegative. -/
theorem twoGeomMixSurv_nonneg (n : ℕ) : 0 ≤ twoGeomMixSurv n := by
  rw [twoGeomMixSurv_def]; positivity

/-- `twoGeomMixSurv` is antitone on `ℕ`. -/
theorem antitone_twoGeomMixSurv : Antitone twoGeomMixSurv := by
  intro m n hmn
  rw [twoGeomMixSurv_def, twoGeomMixSurv_def]
  have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have h2 : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  linarith

/-- The two-geometric mixture `twoGeomMixSurv` is *not* discrete IFR (failing log-concavity at
`n = 0`: `S 0 * S 2 = 10 / 64 > 9 / 64 = S 1 ^ 2`). -/
theorem not_isDiscreteIFR_twoGeomMixSurv : ¬ IsDiscreteIFR twoGeomMixSurv := by
  intro hIFR
  have hle := hIFR (m := 0) (n := 1) (Nat.zero_le 1)
  rw [twoGeomMixSurv_def, twoGeomMixSurv_def, twoGeomMixSurv_def] at hle
  norm_num at hle

/-- The two-geometric mixture `twoGeomMixSurv` is *not* discrete NBU (witnessed at `s = t = 1`). -/
theorem not_isDiscreteNBU_twoGeomMixSurv : ¬ IsDiscreteNBU twoGeomMixSurv := by
  intro hNBU
  have hle := hNBU 1 1
  rw [twoGeomMixSurv_def, twoGeomMixSurv_def] at hle
  norm_num at hle

end ConcreteWitnesses

end ProbabilityTheory
