module

public import Mathlib.Probability.Martingale.Basic

import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Process.StoppedValue

/-!
# Finite-Horizon Optimal Stopping and the Snell Envelope

This module develops discrete-time finite-horizon optimal stopping via backward dynamic programming
and the Snell envelope `ProbabilityTheory.snellEnvelope`. Given a real-valued reward process
`Z : ℕ → Ω → ℝ`, a filtration `ℱ : Filtration ℕ m0`, a measure `μ`, and a finite horizon `N : ℕ`,
`snellEnvelope Z ℱ μ N` agrees with `Z` from date `N` onward and satisfies the backward Bellman
recursion `U_n(ω) = max (Z_n(ω)) (μ[U_{n + 1} | ℱ n](ω))` for `n < N`.

We establish strong measurability, integrability, majorization `Z_k ≤ U_k`, pointwise and
almost-everywhere one-step and multi-step supermartingale inequalities, the global supermartingale
property of the horizon-stopped Snell envelope, Snell minimality among dominating
supermartingale-type sequences, admissibility and Bellman optimality of the first optimal stopping
time `ProbabilityTheory.firstOptimalStoppingTime`, the conditional value identity
`μ[Z_{τ_n^*} | ℱ n] =ᵐ[μ] U_n`, conditional and unconditional optimality over all admissible
stopping times in `[n, N]`, `IsGreatest` attainment of the optimal expected reward, and explicit
sharpness witnesses on the fair-coin probability space over `Bool`.

## Main declarations

* `ProbabilityTheory.snellEnvelope`: finite-horizon Snell envelope defined by backward dynamic
  programming (`snellEnvelope_def`, `snellEnvelope_self`, `snellEnvelope_of_ge`,
  `snellEnvelope_of_lt`, `le_snellEnvelope`).
* `ProbabilityTheory.IsAdmissibleStoppingTime`: stopping times `τ` taking values in `[n, N]`
  (`isAdmissibleStoppingTime_def`, `isAdmissibleStoppingTime_iff`).
* `ProbabilityTheory.firstOptimalStoppingTime`: first date `k ∈ [n, N]` at which
  `snellEnvelope Z ℱ μ N k ω ≤ Z k ω` (`firstOptimalStoppingTime_def`,
  `le_firstOptimalStoppingTime`, `firstOptimalStoppingTime_le`, `firstOptimalStoppingTime_self`,
  `lt_firstOptimalStoppingTime_iff`, `firstOptimalStoppingTime_le_iff`,
  `stoppedValue_snellEnvelope_firstOptimalStoppingTime`).
* `ProbabilityTheory.stronglyMeasurable_snellEnvelope`,
  `ProbabilityTheory.StronglyAdapted.snellEnvelope`, `ProbabilityTheory.integrable_snellEnvelope`,
  `ProbabilityTheory.condExp_snellEnvelope_succ_le`,
  `ProbabilityTheory.condExp_snellEnvelope_succ_ae_le`,
  `ProbabilityTheory.condExp_snellEnvelope_ae_le`,
  `ProbabilityTheory.supermartingale_stoppedProcess_snellEnvelope`: regularity and supermartingale
  properties of the Snell envelope.
* `ProbabilityTheory.snellEnvelope_ae_le_of_dom`,
  `ProbabilityTheory.snellEnvelope_ae_le_of_supermartingale`: Snell minimality among dominating
  sequences with supermartingale-type conditional expectation decay.
* `ProbabilityTheory.isStoppingTime_firstOptimalStoppingTime`,
  `ProbabilityTheory.isAdmissibleStoppingTime_firstOptimalStoppingTime`,
  `ProbabilityTheory.integrable_stoppedValue_of_isAdmissibleStoppingTime`,
  `ProbabilityTheory.condExp_stoppedValue_snellEnvelope_firstOptimalStoppingTime`,
  `ProbabilityTheory.condExp_stoppedValue_firstOptimalStoppingTime`,
  `ProbabilityTheory.condExp_stoppedValue_snellEnvelope_ae_le`,
  `ProbabilityTheory.condExp_stoppedValue_ae_le_stoppedValue_snellEnvelope`,
  `ProbabilityTheory.condExp_stoppedValue_ae_le_snellEnvelope`,
  `ProbabilityTheory.condExp_stoppedValue_ae_le_firstOptimalStoppingTime`,
  `ProbabilityTheory.integral_stoppedValue_le_snellEnvelope`,
  `ProbabilityTheory.integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime`,
  `ProbabilityTheory.integral_stoppedValue_le_firstOptimalStoppingTime`,
  `ProbabilityTheory.isGreatest_integral_stoppedValue`: Bellman optimality and attainment of the
  optimal expected reward by `firstOptimalStoppingTime`.
* `ProbabilityTheory.exists_snellEnvelope_strict_continuation`,
  `ProbabilityTheory.exists_snellEnvelope_immediate_stopping`,
  `ProbabilityTheory.exists_isAdmissibleStoppingTime`,
  `ProbabilityTheory.exists_not_isAdmissibleStoppingTime`: sharpness and non-vacuity witnesses on
  `Bool`.

## References

* Krzysztof J. Szajowski, *Sequential selections with minimization of failure*, arXiv:2205.09754
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Snell envelope, admissible stopping times, and first optimal stopping time -/

section Defs

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private noncomputable def snellEnvelopeAux (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) : ℕ → Ω → ℝ
  | 0 => Z N
  | k + 1 =>
    let n := N - (k + 1)
    fun ω ↦ max (Z n ω) (μ[snellEnvelopeAux Z ℱ μ N k | ℱ n] ω)

/-- Finite-horizon **Snell envelope** of a discrete-time reward process `Z : ℕ → Ω → ℝ` over
horizon `N : ℕ` with respect to filtration `ℱ` and measure `μ`: equals `Z n` for `N ≤ n`, and
satisfies the backward Bellman recursion `U_n(ω) = max (Z n ω) (μ[U_{n + 1} | ℱ n] ω)` for
`n < N`. -/
@[no_expose]
noncomputable def snellEnvelope (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (N n : ℕ)
    (ω : Ω) : ℝ :=
  if n ≤ N then snellEnvelopeAux Z ℱ μ N (N - n) ω else Z n ω

/-- Backward dynamic programming characterization of `ProbabilityTheory.snellEnvelope`. -/
theorem snellEnvelope_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (N n : ℕ)
    (ω : Ω) :
    snellEnvelope Z ℱ μ N n ω =
      if n ≤ N then
        if n = N then Z N ω else max (Z n ω) (μ[snellEnvelope Z ℱ μ N (n + 1) | ℱ n] ω)
      else Z n ω := by
  by_cases hn : n ≤ N
  · by_cases heq : n = N
    · subst heq; simp [snellEnvelope, snellEnvelopeAux]
    · have hlt : n < N := lt_of_le_of_ne hn heq
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      have hn_eq : N - (k + 1) = n := by omega
      have hsucc_sub : N - (n + 1) = k := by omega
      have hfn : snellEnvelope Z ℱ μ N (n + 1) = snellEnvelopeAux Z ℱ μ N k := by
        ext ω'; simp [snellEnvelope, show n + 1 ≤ N from hlt, hsucc_sub]
      simp [snellEnvelope, hn, heq, hk, snellEnvelopeAux, hn_eq, hfn]
  · simp [snellEnvelope, hn]

/-- At the terminal horizon `N`, `snellEnvelope Z ℱ μ N N` coincides pointwise with `Z N`. -/
@[simp, grind =]
theorem snellEnvelope_self (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (N : ℕ) (ω : Ω) :
    snellEnvelope Z ℱ μ N N ω = Z N ω := by
  simp [snellEnvelope_def]

/-- At every date `n ≥ N` at or beyond the horizon, `snellEnvelope Z ℱ μ N n` equals `Z n`. -/
theorem snellEnvelope_of_ge (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) {N n : ℕ}
    (hn : N ≤ n) (ω : Ω) : snellEnvelope Z ℱ μ N n ω = Z n ω := by
  rw [snellEnvelope_def]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · simp [not_le_of_gt hlt]

/-- One-step backward Bellman equation for `snellEnvelope` at any pre-horizon date `n < N`. -/
theorem snellEnvelope_of_lt (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) {N n : ℕ}
    (hn : n < N) (ω : Ω) :
    snellEnvelope Z ℱ μ N n ω = max (Z n ω) (μ[snellEnvelope Z ℱ μ N (n + 1) | ℱ n] ω) := by
  rw [snellEnvelope_def]; simp [hn.le, hn.ne]

/-- For every horizon `N` and date `k`, `snellEnvelope Z ℱ μ N k` pointwise majorizes `Z k`. -/
theorem le_snellEnvelope (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (N k : ℕ) (ω : Ω) :
    Z k ω ≤ snellEnvelope Z ℱ μ N k ω := by
  rcases lt_or_ge k N with hlt | hge
  · rw [snellEnvelope_of_lt Z ℱ μ hlt]; exact le_max_left _ _
  · rw [snellEnvelope_of_ge Z ℱ μ hge]

/-- A random time `τ : Ω → WithTop ℕ` is an **admissible stopping time** on `[n, N]` for `ℱ` if
`τ` is an `ℱ`-stopping time satisfying `n ≤ τ ω ≤ N` for all `ω`. -/
def IsAdmissibleStoppingTime (ℱ : Filtration ℕ m0) (n N : ℕ) (τ : Ω → WithTop ℕ) : Prop :=
  IsStoppingTime ℱ τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ (∀ ω, τ ω ≤ (N : WithTop ℕ))

/-- Definitional unfolding of `ProbabilityTheory.IsAdmissibleStoppingTime`. -/
lemma isAdmissibleStoppingTime_def (ℱ : Filtration ℕ m0) (n N : ℕ) (τ : Ω → WithTop ℕ) :
    IsAdmissibleStoppingTime ℱ n N τ =
      (IsStoppingTime ℱ τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ (∀ ω, τ ω ≤ (N : WithTop ℕ))) :=
  rfl

/-- Equivalence characterizing `ProbabilityTheory.IsAdmissibleStoppingTime` as an `ℱ`-stopping
time taking values in `[n, N]`. -/
@[simp, grind =]
theorem isAdmissibleStoppingTime_iff {ℱ : Filtration ℕ m0} {n N : ℕ} {τ : Ω → WithTop ℕ} :
    IsAdmissibleStoppingTime ℱ n N τ ↔
      IsStoppingTime ℱ τ ∧ (∀ ω, (n : WithTop ℕ) ≤ τ ω) ∧ (∀ ω, τ ω ≤ (N : WithTop ℕ)) :=
  Iff.rfl

/-- The **first optimal stopping time** from date `n` to horizon `N`: when `n ≤ N`, the earliest
date `k ∈ Finset.Icc n N` at which `snellEnvelope Z ℱ μ N k ω ≤ Z k ω` (which is nonempty because
equality holds at `k = N`), and `(n : WithTop ℕ)` when `N < n`. -/
@[no_expose]
noncomputable def firstOptimalStoppingTime (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : WithTop ℕ := by
  classical
  exact if hn : n ≤ N then
    ((({k ∈ Finset.Icc n N | snellEnvelope Z ℱ μ N k ω ≤ Z k ω}).min'
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩,
        (snellEnvelope_self Z ℱ μ N ω).le⟩⟩ : ℕ) : WithTop ℕ)
  else (n : WithTop ℕ)

/-- Explicit unfolding of `ProbabilityTheory.firstOptimalStoppingTime`. -/
theorem firstOptimalStoppingTime_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) :
    firstOptimalStoppingTime Z ℱ μ N n ω = by
      classical
      exact if hn : n ≤ N then
        ((({k ∈ Finset.Icc n N | snellEnvelope Z ℱ μ N k ω ≤ Z k ω}).min'
          ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩,
            (snellEnvelope_self Z ℱ μ N ω).le⟩⟩ : ℕ) : WithTop ℕ)
      else (n : WithTop ℕ) := by
  simp only [firstOptimalStoppingTime]

private noncomputable def firstOptimalNat (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if hn : n ≤ N then
    ({k ∈ Finset.Icc n N | snellEnvelope Z ℱ μ N k ω ≤ Z k ω}).min'
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩,
        (snellEnvelope_self Z ℱ μ N ω).le⟩⟩
  else n

private lemma firstOptimalStoppingTime_eq_coe (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) :
    firstOptimalStoppingTime Z ℱ μ N n ω = (firstOptimalNat Z ℱ μ N n ω : WithTop ℕ) := by
  classical
  by_cases hn : n ≤ N <;> simp [firstOptimalStoppingTime, firstOptimalNat, hn]

private lemma firstOptimalNat_mem_filter {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n : ℕ} (hn : n ≤ N) (ω : Ω) :
    firstOptimalNat Z ℱ μ N n ω ∈
      by classical exact {k ∈ Finset.Icc n N | snellEnvelope Z ℱ μ N k ω ≤ Z k ω} := by
  classical
  simp only [firstOptimalNat, hn, ↓reduceDIte]; exact Finset.min'_mem _ _

/-- `firstOptimalStoppingTime Z ℱ μ N n` is pointwise bounded below by `n`. -/
theorem le_firstOptimalStoppingTime (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N n : ℕ) (ω : Ω) : (n : WithTop ℕ) ≤ firstOptimalStoppingTime Z ℱ μ N n ω := by
  classical
  rw [firstOptimalStoppingTime_eq_coe]; norm_cast
  by_cases hn : n ≤ N
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (firstOptimalNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).1).1
  · simp [firstOptimalNat, hn]

/-- When `n ≤ N`, `firstOptimalStoppingTime Z ℱ μ N n` is pointwise bounded above by `N`. -/
theorem firstOptimalStoppingTime_le (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N n : ℕ} (hn : n ≤ N) (ω : Ω) : firstOptimalStoppingTime Z ℱ μ N n ω ≤ (N : WithTop ℕ) := by
  classical
  rw [firstOptimalStoppingTime_eq_coe]; norm_cast
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (firstOptimalNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).1).2

/-- At the terminal horizon `n = N`, `firstOptimalStoppingTime Z ℱ μ N N` equals `N`. -/
@[simp, grind =]
theorem firstOptimalStoppingTime_self (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (N : ℕ) (ω : Ω) :
    firstOptimalStoppingTime Z ℱ μ N N ω = (N : WithTop ℕ) :=
  le_antisymm (firstOptimalStoppingTime_le Z ℱ μ le_rfl ω)
    (le_firstOptimalStoppingTime Z ℱ μ N N ω)

/-- Beyond the horizon (`N < n`), `firstOptimalStoppingTime Z ℱ μ N n` defaults to `n`. -/
theorem firstOptimalStoppingTime_of_gt (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    {N n : ℕ} (hn : N < n) (ω : Ω) : firstOptimalStoppingTime Z ℱ μ N n ω = (n : WithTop ℕ) := by
  simp [firstOptimalStoppingTime, not_le_of_gt hn]

/-- Characterization of strict continuation past date `m ≤ N`: `m < firstOptimalStoppingTime` if
and only if the reward strictly lags the Snell envelope at every date `k ∈ [n, m]`. -/
theorem lt_firstOptimalStoppingTime_iff {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) {ω : Ω} :
    (m : WithTop ℕ) < firstOptimalStoppingTime Z ℱ μ N n ω ↔
      ∀ k ∈ Finset.Icc n m, Z k ω < snellEnvelope Z ℱ μ N k ω := by
  classical
  rw [firstOptimalStoppingTime_eq_coe]
  norm_cast
  have hmem := firstOptimalNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω
  constructor
  · intro hlt k hk
    rw [Finset.mem_Icc] at hk
    by_contra! hle
    have hk_mem : k ∈ {j ∈ Finset.Icc n N | snellEnvelope Z ℱ μ N j ω ≤ Z j ω} :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans hm⟩, hle⟩
    have hmin : firstOptimalNat Z ℱ μ N n ω ≤ k := by
      simp only [firstOptimalNat, hn, ↓reduceDIte]
      exact Finset.min'_le _ k hk_mem
    omega
  · intro hall
    by_contra! hle
    obtain ⟨hIcc, hsnell_le⟩ := Finset.mem_filter.mp hmem
    exact not_lt_of_ge hsnell_le
      (hall _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hle⟩))

/-- Sublevel characterization of `firstOptimalStoppingTime` at any date `m ≤ N`. -/
theorem firstOptimalStoppingTime_le_iff {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) {ω : Ω} :
    firstOptimalStoppingTime Z ℱ μ N n ω ≤ (m : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc n m, snellEnvelope Z ℱ μ N k ω ≤ Z k ω := by
  rw [← not_iff_not, not_le, lt_firstOptimalStoppingTime_iff hn hm]; push Not; rfl

/-- If `snellEnvelope Z ℱ μ N n ω ≤ Z n ω` at `n ≤ N`, then `firstOptimalStoppingTime` stops
immediately at `n`. -/
theorem firstOptimalStoppingTime_eq_of_snellEnvelope_le {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N n : ℕ} (hn : n ≤ N) {ω : Ω} (h : snellEnvelope Z ℱ μ N n ω ≤ Z n ω) :
    firstOptimalStoppingTime Z ℱ μ N n ω = (n : WithTop ℕ) :=
  le_antisymm
    ((firstOptimalStoppingTime_le_iff hn hn).mpr ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, h⟩)
    (le_firstOptimalStoppingTime Z ℱ μ N n ω)

/-- On the strict continuation region `Z n ω < snellEnvelope Z ℱ μ N n ω` for `n < N`,
`firstOptimalStoppingTime` from `n` coincides with `firstOptimalStoppingTime` from `n + 1`. -/
theorem firstOptimalStoppingTime_eq_succ_of_lt {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} {N n : ℕ} (hn : n < N) {ω : Ω} (h : Z n ω < snellEnvelope Z ℱ μ N n ω) :
    firstOptimalStoppingTime Z ℱ μ N n ω = firstOptimalStoppingTime Z ℱ μ N (n + 1) ω := by
  have hn1 : n + 1 ≤ N := hn
  apply le_antisymm
  · rw [firstOptimalStoppingTime_eq_coe Z ℱ μ N (n + 1) ω]
    classical
    obtain ⟨hIcc, hle⟩ := Finset.mem_filter.mp
      (firstOptimalNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn1 ω)
    obtain ⟨_, hm_le⟩ := Finset.mem_Icc.mp hIcc
    exact (firstOptimalStoppingTime_le_iff hn.le hm_le).mpr
      ⟨_, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hIcc).1; omega, le_rfl⟩, hle⟩
  · rw [firstOptimalStoppingTime_eq_coe Z ℱ μ N n ω]
    classical
    obtain ⟨hIcc, hle⟩ := Finset.mem_filter.mp
      (firstOptimalNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn.le ω)
    obtain ⟨hge, hm_le⟩ := Finset.mem_Icc.mp hIcc
    have hne : firstOptimalNat Z ℱ μ N n ω ≠ n := fun heq ↦ not_lt_of_ge (heq ▸ hle) h
    exact (firstOptimalStoppingTime_le_iff hn1 hm_le).mpr
      ⟨_, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hle⟩

/-- At `firstOptimalStoppingTime Z ℱ μ N n`, the stopped Snell envelope equals the stopped reward
pointwise whenever `n ≤ N`. -/
theorem stoppedValue_snellEnvelope_firstOptimalStoppingTime (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) {N n : ℕ} (hn : n ≤ N) (ω : Ω) :
    stoppedValue (snellEnvelope Z ℱ μ N) (firstOptimalStoppingTime Z ℱ μ N n) ω =
      stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) ω := by
  classical
  have hcoe := firstOptimalStoppingTime_eq_coe Z ℱ μ N n ω
  rw [stoppedValue_of_eq hcoe, stoppedValue_of_eq hcoe]
  exact le_antisymm
    (Finset.mem_filter.mp (firstOptimalNat_mem_filter (Z := Z) (ℱ := ℱ) (μ := μ) hn ω)).2
    (le_snellEnvelope Z ℱ μ N _ ω)

end Defs

/-! ### Supermartingale property and Snell minimality -/

private lemma backward_induction {N : ℕ} {P : ℕ → Prop} (hbase : P N)
    (hstep : ∀ m < N, P (m + 1) → P m) {k : ℕ} (hk : k ≤ N) : P k := by
  suffices ∀ d m, m ≤ N → N - m = d → P m from this (N - k) k hk rfl
  intro d
  induction d with
  | zero => intro m _ hsub; exact (by omega : m = N) ▸ hbase
  | succ _ ih => intro m _ hsub; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

section SupermartingaleAndMinimality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}

/-- If `Z k` is `ℱ k`-strongly measurable for every `k ≤ N`, then `snellEnvelope Z ℱ μ N k` is
`ℱ k`-strongly measurable for every `k ≤ N`. -/
theorem stronglyMeasurable_snellEnvelope {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) {k : ℕ} (hk : k ≤ N) :
    StronglyMeasurable[ℱ k] (snellEnvelope Z ℱ μ N k) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [funext (snellEnvelope_self Z ℱ μ k)]; exact hZ_meas k le_rfl
  · rw [funext (snellEnvelope_of_lt Z ℱ μ hlt)]
    let : MeasurableSpace Ω := ℱ k
    exact (hZ_meas k hlt.le).sup stronglyMeasurable_condExp

/-- If `Z` is strongly adapted to `ℱ`, then `snellEnvelope Z ℱ μ N` is strongly adapted to `ℱ`. -/
theorem StronglyAdapted.snellEnvelope {Z : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (N : ℕ) :
    StronglyAdapted ℱ (ProbabilityTheory.snellEnvelope Z ℱ μ N) := fun k ↦ by
  rcases le_or_gt k N with hk | hk
  · exact stronglyMeasurable_snellEnvelope (fun j _ ↦ hZ j) hk
  · rw [funext (snellEnvelope_of_ge Z ℱ μ hk.le)]; exact hZ k

/-- If `Z k` is integrable for every `k ≤ N`, then `snellEnvelope Z ℱ μ N k` is integrable for
every `k ≤ N`. -/
theorem integrable_snellEnvelope {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) {k : ℕ} (hk : k ≤ N) :
    Integrable (snellEnvelope Z ℱ μ N k) μ := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [funext (snellEnvelope_self Z ℱ μ k)]; exact hZ_int k le_rfl
  · have hfn : snellEnvelope Z ℱ μ N k = Z k ⊔ μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] :=
      funext (snellEnvelope_of_lt Z ℱ μ hlt)
    rw [hfn]
    exact (hZ_int k hlt.le).sup integrable_condExp

/-- Pointwise one-step supermartingale inequality for the Snell envelope at any pre-horizon date
`k < N`. -/
theorem condExp_snellEnvelope_succ_le {Z : ℕ → Ω → ℝ} {N k : ℕ} (hk : k < N) (ω : Ω) :
    μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ω ≤ snellEnvelope Z ℱ μ N k ω :=
  (snellEnvelope_of_lt Z ℱ μ hk ω) ▸ le_max_right _ _

/-- Almost-everywhere one-step supermartingale inequality for the Snell envelope at any pre-horizon
date `k < N`. -/
theorem condExp_snellEnvelope_succ_ae_le {Z : ℕ → Ω → ℝ} {N k : ℕ} (hk : k < N) :
    μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] ≤ᵐ[μ] snellEnvelope Z ℱ μ N k :=
  ae_of_all μ (condExp_snellEnvelope_succ_le hk)

/-- Multi-step supermartingale inequality for the Snell envelope over `i ≤ j ≤ N`. -/
theorem condExp_snellEnvelope_ae_le [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N i j : ℕ}
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) (hij : i ≤ j) (hjN : j ≤ N) :
    μ[snellEnvelope Z ℱ μ N j | ℱ i] ≤ᵐ[μ] snellEnvelope Z ℱ μ N i := by
  induction j, hij using Nat.le_induction with
  | base =>
    refine ae_of_all μ fun ω ↦ ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le i)
      (stronglyMeasurable_snellEnvelope hZ_meas hjN) (integrable_snellEnvelope hZ_int hjN)]
  | succ m him ih =>
    have hmN : m < N := Nat.lt_of_succ_le hjN
    have hmono : μ[μ[snellEnvelope Z ℱ μ N (m + 1) | ℱ m] | ℱ i] ≤ᵐ[μ]
        μ[snellEnvelope Z ℱ μ N m | ℱ i] :=
      condExp_mono integrable_condExp (integrable_snellEnvelope hZ_int hmN.le)
        (condExp_snellEnvelope_succ_ae_le hmN)
    exact ((ℱ.condExp_condExp (snellEnvelope Z ℱ μ N (m + 1)) him).symm.trans_le hmono).trans
      (ih hmN.le)

/-- Stopping `snellEnvelope Z ℱ μ N` at the deterministic horizon `N` yields a global
`(ℱ, μ)`-supermartingale indexed by `ℕ`. -/
theorem supermartingale_stoppedProcess_snellEnvelope [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N : ℕ} (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Supermartingale
      (stoppedProcess (snellEnvelope Z ℱ μ N) (fun _ ↦ (N : WithTop ℕ))) ℱ μ := by
  have heq : stoppedProcess (snellEnvelope Z ℱ μ N) (fun _ ↦ (N : WithTop ℕ)) =
      fun k ↦ snellEnvelope Z ℱ μ N (min k N) := by
    ext k ω
    rcases le_or_gt k N with hk | hk
    · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (N : WithTop ℕ)) (WithTop.coe_le_coe.mpr hk),
        min_eq_left hk]
    · rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (N : WithTop ℕ)) (WithTop.coe_le_coe.mpr hk.le),
        min_eq_right hk.le]
      rfl
  rw [heq]
  refine ⟨fun k ↦ (stronglyMeasurable_snellEnvelope hZ_meas (min_le_right k N)).mono
      (ℱ.mono (min_le_left k N)),
    fun {i j} hij ↦ ?_,
    fun k ↦ integrable_snellEnvelope hZ_int (min_le_right k N)⟩
  rcases le_or_gt i N with hiN | hNi
  · rw [min_eq_left hiN]
    exact condExp_snellEnvelope_ae_le hZ_meas hZ_int (le_min hij hiN) (min_le_right j N)
  · rw [min_eq_right hNi.le, min_eq_right (hNi.le.trans hij)]
    refine ae_of_all μ fun ω ↦ ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le i)
      ((stronglyMeasurable_snellEnvelope hZ_meas le_rfl).mono (ℱ.mono hNi.le))
      (integrable_snellEnvelope hZ_int le_rfl)]

/-- **Snell minimality**: `snellEnvelope Z ℱ μ N` is almost everywhere the smallest process over
`k ≤ N` dominating `Z` that satisfies the one-step supermartingale inequality. -/
theorem snellEnvelope_ae_le_of_dom {Z Y : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) (hY_int : ∀ k ≤ N, Integrable (Y k) μ)
    (hZY : ∀ k ≤ N, Z k ≤ᵐ[μ] Y k) (hY_sup : ∀ k < N, μ[Y (k + 1) | ℱ k] ≤ᵐ[μ] Y k)
    {k : ℕ} (hk : k ≤ N) :
    snellEnvelope Z ℱ μ N k ≤ᵐ[μ] Y k := by
  refine backward_induction (P := fun m ↦ snellEnvelope Z ℱ μ N m ≤ᵐ[μ] Y m) ?_ ?_ hk
  · filter_upwards [hZY N le_rfl] with ω hω
    simpa only [snellEnvelope_self] using hω
  · intro m hm ih
    have hcond : μ[snellEnvelope Z ℱ μ N (m + 1) | ℱ m] ≤ᵐ[μ] μ[Y (m + 1) | ℱ m] :=
      condExp_mono (integrable_snellEnvelope hZ_int hm) (hY_int (m + 1) hm) ih
    filter_upwards [hZY m hm.le, hcond, hY_sup m hm] with ω h1 h2 h3
    rw [snellEnvelope_of_lt Z ℱ μ hm]
    exact max_le h1 (h2.trans h3)

/-- **Snell minimality for supermartingales**: any `(ℱ, μ)`-supermartingale `Y` dominating `Z`
over `[0, N]` dominates `snellEnvelope Z ℱ μ N` almost everywhere on `[0, N]`. -/
theorem snellEnvelope_ae_le_of_supermartingale {Z Y : ℕ → Ω → ℝ} {N : ℕ}
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) (hY : Supermartingale Y ℱ μ)
    (hZY : ∀ k ≤ N, Z k ≤ᵐ[μ] Y k) {k : ℕ} (hk : k ≤ N) :
    snellEnvelope Z ℱ μ N k ≤ᵐ[μ] Y k :=
  snellEnvelope_ae_le_of_dom hZ_int (fun j _ ↦ hY.integrable j) hZY
    (fun j _ ↦ hY.condExp_ae_le (Nat.le_succ j)) hk

end SupermartingaleAndMinimality

/-! ### Bellman optimality and attainment by the first optimal stopping time -/

section BellmanOptimality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}

/-- When `n ≤ N` and `Z k` is `ℱ k`-strongly measurable for `k ≤ N`,
`firstOptimalStoppingTime Z ℱ μ N n` is an `ℱ`-stopping time. -/
theorem isStoppingTime_firstOptimalStoppingTime {Z : ℕ → Ω → ℝ} {N n : ℕ}
    (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsStoppingTime ℱ (firstOptimalStoppingTime Z ℱ μ N n) := by
  intro m
  let : MeasurableSpace Ω := ℱ m
  change MeasurableSet {ω : Ω | firstOptimalStoppingTime Z ℱ μ N n ω ≤ (m : WithTop ℕ)}
  rcases lt_or_ge m n with hmn | hnm
  · have hemp : {ω : Ω | firstOptimalStoppingTime Z ℱ μ N n ω ≤ (m : WithTop ℕ)} = ∅ := by
      ext ω
      simpa using (WithTop.coe_lt_coe.mpr hmn).trans_le (le_firstOptimalStoppingTime Z ℱ μ N n ω)
    exact hemp ▸ MeasurableSet.empty
  · rcases le_or_gt m N with hmN | hNm
    · have heq : {ω : Ω | firstOptimalStoppingTime Z ℱ μ N n ω ≤ (m : WithTop ℕ)} =
          ⋃ k ∈ Finset.Icc n m, {ω : Ω | snellEnvelope Z ℱ μ N k ω ≤ Z k ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        exact firstOptimalStoppingTime_le_iff hnN hmN
      rw [heq]
      refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
      obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk
      have hkN : k ≤ N := hkm.trans hmN
      let : MeasurableSpace Ω := ℱ k
      exact ℱ.mono hkm _ (measurableSet_le
        (stronglyMeasurable_snellEnvelope hZ_meas hkN).measurable (hZ_meas k hkN).measurable)
    · have huniv :
          {ω : Ω | firstOptimalStoppingTime Z ℱ μ N n ω ≤ (m : WithTop ℕ)} = Set.univ := by
        ext ω
        simpa using (firstOptimalStoppingTime_le Z ℱ μ hnN ω).trans (WithTop.coe_le_coe.mpr hNm.le)
      exact huniv ▸ MeasurableSet.univ

/-- `firstOptimalStoppingTime Z ℱ μ N n` is an admissible stopping time on `[n, N]` whenever
`n ≤ N` and `Z` is adapted up to `N`. -/
theorem isAdmissibleStoppingTime_firstOptimalStoppingTime {Z : ℕ → Ω → ℝ} {N n : ℕ}
    (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) :
    IsAdmissibleStoppingTime ℱ n N (firstOptimalStoppingTime Z ℱ μ N n) :=
  ⟨isStoppingTime_firstOptimalStoppingTime hnN hZ_meas,
    le_firstOptimalStoppingTime Z ℱ μ N n, firstOptimalStoppingTime_le Z ℱ μ hnN⟩

/-- Finite-indicator decomposition of `stoppedValue X τ` for any admissible stopping time on
`[n, N]`. -/
theorem stoppedValue_eq_sum_of_isAdmissibleStoppingTime {E : Type*} [AddCommMonoid E]
    {X : ℕ → Ω → E} {n N : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ) :
    stoppedValue X τ = ∑ k ∈ Finset.Icc n N, {ω | τ ω = (k : WithTop ℕ)}.indicator (X k) := by
  refine stoppedValue_eq_of_mem_finset fun ω ↦ ?_
  have hge := hτ.2.1 ω
  have hle := hτ.2.2 ω
  lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with k
  simp only [Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  exact ⟨k, ⟨WithTop.coe_le_coe.mp hge, WithTop.coe_le_coe.mp hle⟩, rfl⟩

/-- If `X k` is integrable for every `k ≤ N`, then `stoppedValue X τ` is integrable for every
admissible stopping time `τ` on `[n, N]`. -/
theorem integrable_stoppedValue_of_isAdmissibleStoppingTime {X : ℕ → Ω → ℝ} {n N : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hX_int : ∀ k ≤ N, Integrable (X k) μ) : Integrable (stoppedValue X τ) μ := by
  rw [stoppedValue_eq_sum_of_isAdmissibleStoppingTime hτ]
  exact integrable_finsetSum' _ fun k hk ↦
    (hX_int k (Finset.mem_Icc.mp hk).2).indicator (ℱ.le k _ (hτ.1.measurableSet_eq k))

/-- If `Z k` is integrable for every `k ≤ N`, then `stoppedValue (snellEnvelope Z ℱ μ N) τ` is
integrable for every admissible stopping time `τ` on `[n, N]`. -/
theorem integrable_stoppedValue_snellEnvelope_of_isAdmissibleStoppingTime {Z : ℕ → Ω → ℝ}
    {n N : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Integrable (stoppedValue (snellEnvelope Z ℱ μ N) τ) μ :=
  integrable_stoppedValue_of_isAdmissibleStoppingTime hτ
    (fun j hj ↦ integrable_snellEnvelope (k := j) hZ_int hj)

/-- Integrability of `stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n)` when `n ≤ N`. -/
theorem integrable_stoppedValue_firstOptimalStoppingTime {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Integrable (stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n)) μ :=
  integrable_stoppedValue_of_isAdmissibleStoppingTime
    (isAdmissibleStoppingTime_firstOptimalStoppingTime hnN hZ_meas) hZ_int

/-- Integrability of `stoppedValue (snellEnvelope Z ℱ μ N) (firstOptimalStoppingTime Z ℱ μ N n)`
when `n ≤ N`. -/
theorem integrable_stoppedValue_snellEnvelope_firstOptimalStoppingTime {Z : ℕ → Ω → ℝ} {N n : ℕ}
    (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    Integrable (stoppedValue (snellEnvelope Z ℱ μ N) (firstOptimalStoppingTime Z ℱ μ N n)) μ :=
  integrable_stoppedValue_snellEnvelope_of_isAdmissibleStoppingTime
    (isAdmissibleStoppingTime_firstOptimalStoppingTime hnN hZ_meas) hZ_int

private lemma condExp_indicator_add_compl [SigmaFiniteFiltration μ ℱ] {m : ℕ} {A : Set Ω}
    {f g : Ω → ℝ} (hA : MeasurableSet[ℱ m] A) (hf_meas : StronglyMeasurable[ℱ m] f)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    μ[A.indicator f + Aᶜ.indicator g | ℱ m] =ᵐ[μ]
      A.indicator f + Aᶜ.indicator (μ[g | ℱ m]) := by
  have hA0 : MeasurableSet A := ℱ.le m A hA
  have hadd := condExp_add (hf_int.indicator hA0) (hg_int.indicator hA0.compl) (ℱ m)
  have h1 : μ[A.indicator f | ℱ m] =ᵐ[μ] A.indicator f := by
    refine ae_of_all μ fun ω ↦ ?_
    let : MeasurableSpace Ω := ℱ m
    rw [condExp_of_stronglyMeasurable (ℱ.le m) (hf_meas.indicator hA) (hf_int.indicator hA0)]
  exact hadd.trans (h1.add (condExp_indicator (m := ℱ m) hg_int hA.compl))

/-- Exact conditional expectation identity for the Snell envelope stopped at
`firstOptimalStoppingTime`: `μ[U_{τ_n^*} | ℱ n] =ᵐ[μ] U_n`. -/
theorem condExp_stoppedValue_snellEnvelope_firstOptimalStoppingTime [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    μ[stoppedValue (snellEnvelope Z ℱ μ N) (firstOptimalStoppingTime Z ℱ μ N n) | ℱ n]
      =ᵐ[μ] snellEnvelope Z ℱ μ N n := by
  refine backward_induction (P := fun m ↦
    μ[stoppedValue (snellEnvelope Z ℱ μ N) (firstOptimalStoppingTime Z ℱ μ N m) | ℱ m] =ᵐ[μ]
      snellEnvelope Z ℱ μ N m) ?_ ?_ hnN
  · have hτN : stoppedValue (snellEnvelope Z ℱ μ N) (firstOptimalStoppingTime Z ℱ μ N N) =
        snellEnvelope Z ℱ μ N N :=
      funext fun ω ↦ stoppedValue_of_eq (firstOptimalStoppingTime_self Z ℱ μ N ω)
    rw [hτN]
    refine ae_of_all μ fun ω ↦ ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le N)
      (stronglyMeasurable_snellEnvelope hZ_meas le_rfl) (integrable_snellEnvelope hZ_int le_rfl)]
  · intro m hm_lt ih_succ
    have hm_le : m ≤ N := hm_lt.le
    let U := snellEnvelope Z ℱ μ N
    let τ_m := firstOptimalStoppingTime Z ℱ μ N m
    let τ_succ := firstOptimalStoppingTime Z ℱ μ N (m + 1)
    let A : Set Ω := {ω | U m ω ≤ Z m ω}
    have hA_meas_Fm : MeasurableSet[ℱ m] A := by
      let : MeasurableSpace Ω := ℱ m
      exact measurableSet_le
        (stronglyMeasurable_snellEnvelope hZ_meas hm_le).measurable (hZ_meas m hm_le).measurable
    have hint_τsucc : Integrable (stoppedValue U τ_succ) μ :=
      integrable_stoppedValue_snellEnvelope_firstOptimalStoppingTime hm_lt hZ_meas hZ_int
    have hsplit : stoppedValue U τ_m =
        A.indicator (U m) + Aᶜ.indicator (stoppedValue U τ_succ) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [hω, τ_m,
          stoppedValue_of_eq (firstOptimalStoppingTime_eq_of_snellEnvelope_le hm_le hω)]
      · have hτ_eq := firstOptimalStoppingTime_eq_succ_of_lt hm_lt (not_le.mp hω)
        have hval : stoppedValue U τ_m ω = stoppedValue U τ_succ ω := by
          simp only [stoppedValue, τ_m, τ_succ, hτ_eq]
        simp [hω, hval]
    have hcond : μ[stoppedValue U τ_m | ℱ m] =ᵐ[μ]
        A.indicator (U m) + Aᶜ.indicator (μ[stoppedValue U τ_succ | ℱ m]) := by
      rw [hsplit]
      exact condExp_indicator_add_compl hA_meas_Fm
        (stronglyMeasurable_snellEnvelope hZ_meas hm_le)
        (integrable_snellEnvelope hZ_int hm_le) hint_τsucc
    have htower : μ[stoppedValue U τ_succ | ℱ m] =ᵐ[μ] μ[U (m + 1) | ℱ m] :=
      (ℱ.condExp_condExp (stoppedValue U τ_succ) (Nat.le_succ m)).symm.trans
        (condExp_congr_ae ih_succ)
    filter_upwards [hcond, htower] with ω h1 h2
    change μ[stoppedValue U τ_m | ℱ m] ω = U m ω
    rw [h1, Pi.add_apply]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (by simpa using hω), add_zero]
    · have hlt : Z m ω < U m ω := not_le.mp hω
      have hUm : U m ω = max (Z m ω) (μ[U (m + 1) | ℱ m] ω) := snellEnvelope_of_lt Z ℱ μ hm_lt ω
      have hmax : U m ω = μ[U (m + 1) | ℱ m] ω := by
        rcases le_total (Z m ω) (μ[U (m + 1) | ℱ m] ω) with hle | hge
        · rw [hUm, max_eq_right hle]
        · rw [hUm, max_eq_left hge] at hlt
          exact absurd hlt (lt_irrefl _)
      rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add, h2, hmax]

/-- Exact conditional Bellman value identity: at `firstOptimalStoppingTime Z ℱ μ N n`,
`μ[Z_{τ_n^*} | ℱ n] =ᵐ[μ] snellEnvelope Z ℱ μ N n`. -/
theorem condExp_stoppedValue_firstOptimalStoppingTime [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    μ[stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) | ℱ n]
      =ᵐ[μ] snellEnvelope Z ℱ μ N n := by
  rw [funext fun ω ↦ (stoppedValue_snellEnvelope_firstOptimalStoppingTime Z ℱ μ hnN ω).symm]
  exact condExp_stoppedValue_snellEnvelope_firstOptimalStoppingTime hnN hZ_meas hZ_int

/-- Optional sampling upper bound for the Snell envelope at any admissible stopping time `τ` on
`[n, N]`. -/
theorem condExp_stoppedValue_snellEnvelope_ae_le [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    μ[stoppedValue (snellEnvelope Z ℱ μ N) τ | ℱ n] ≤ᵐ[μ] snellEnvelope Z ℱ μ N n := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    have hnN : n ≤ N := WithTop.coe_le_coe.mp ((hτ.2.1 ω₀).trans (hτ.2.2 ω₀))
    let U := snellEnvelope Z ℱ μ N
    have hback : μ[stoppedValue U (fun ω ↦ max (n : WithTop ℕ) (τ ω)) | ℱ n] ≤ᵐ[μ] U n := by
      refine backward_induction (P := fun m ↦
        μ[stoppedValue U (fun ω ↦ max (m : WithTop ℕ) (τ ω)) | ℱ m] ≤ᵐ[μ] U m) ?_ ?_ hnN
      · have hmax : stoppedValue U (fun ω ↦ max (N : WithTop ℕ) (τ ω)) = U N :=
          funext fun ω ↦ stoppedValue_of_eq (max_eq_left (hτ.2.2 ω))
        rw [hmax]
        refine ae_of_all μ fun ω ↦ ?_
        rw [condExp_of_stronglyMeasurable (ℱ.le N)
          (stronglyMeasurable_snellEnvelope hZ_meas le_rfl)
          (integrable_snellEnvelope hZ_int le_rfl)]
      · intro m hm_lt ih
        have hm_le : m ≤ N := hm_lt.le
        let σ_m : Ω → WithTop ℕ := fun ω ↦ max (m : WithTop ℕ) (τ ω)
        let σ_succ : Ω → WithTop ℕ := fun ω ↦ max ((m + 1 : ℕ) : WithTop ℕ) (τ ω)
        have hσ_succ_adm : IsAdmissibleStoppingTime ℱ (m + 1) N σ_succ :=
          ⟨(isStoppingTime_const ℱ (m + 1)).max hτ.1, fun _ ↦ le_max_left _ _,
            fun ω ↦ max_le (WithTop.coe_le_coe.mpr hm_lt) (hτ.2.2 ω)⟩
        have hint_σsucc : Integrable (stoppedValue U σ_succ) μ :=
          integrable_stoppedValue_snellEnvelope_of_isAdmissibleStoppingTime hσ_succ_adm hZ_int
        let B : Set Ω := {ω | τ ω ≤ (m : WithTop ℕ)}
        have hB_meas_Fm : MeasurableSet[ℱ m] B := hτ.1 m
        have hsplit : stoppedValue U σ_m =
            B.indicator (U m) + Bᶜ.indicator (stoppedValue U σ_succ) := by
          ext ω
          by_cases hω : ω ∈ B
          · simp [hω, stoppedValue_of_eq (show σ_m ω = (m : WithTop ℕ) from max_eq_left hω)]
          · have hgt : (m : WithTop ℕ) < τ ω := not_le.mp hω
            have hge_succ : ((m + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
              lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτ.2.2 ω) with k
              exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hgt)
            have hval : stoppedValue U σ_m ω = stoppedValue U σ_succ ω := by
              simp only [stoppedValue, σ_m, σ_succ, max_eq_right hgt.le, max_eq_right hge_succ]
            rw [Pi.add_apply, Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add, hval]
        have hcond : μ[stoppedValue U σ_m | ℱ m] =ᵐ[μ]
            B.indicator (U m) + Bᶜ.indicator (μ[stoppedValue U σ_succ | ℱ m]) := by
          rw [hsplit]
          exact condExp_indicator_add_compl hB_meas_Fm
            (stronglyMeasurable_snellEnvelope hZ_meas hm_le)
            (integrable_snellEnvelope hZ_int hm_le) hint_σsucc
        have hle_m : μ[stoppedValue U σ_succ | ℱ m] ≤ᵐ[μ] U m :=
          ((ℱ.condExp_condExp (stoppedValue U σ_succ) (Nat.le_succ m)).symm.trans_le
            (condExp_mono integrable_condExp (integrable_snellEnvelope hZ_int hm_lt) ih)).trans
            (condExp_snellEnvelope_succ_ae_le hm_lt)
        filter_upwards [hcond, hle_m] with ω h1 h2
        rw [h1, Pi.add_apply]
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (by simpa using hω), add_zero]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add]
          exact h2
    rwa [funext fun ω ↦ max_eq_right (hτ.2.1 ω)] at hback
  · simp only [not_nonempty_iff] at hΩ
    exact ae_of_all μ fun ω ↦ False.elim (hΩ.false ω)

/-- For any admissible stopping time `τ` on `[n, N]` and reward process `Z` integrable up to `N`,
`μ[stoppedValue Z τ | ℱ n] ≤ᵐ[μ] μ[stoppedValue (snellEnvelope Z ℱ μ N) τ | ℱ n]`. -/
theorem condExp_stoppedValue_ae_le_stoppedValue_snellEnvelope {Z : ℕ → Ω → ℝ} {N n : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    μ[stoppedValue Z τ | ℱ n] ≤ᵐ[μ] μ[stoppedValue (snellEnvelope Z ℱ μ N) τ | ℱ n] := by
  refine condExp_mono (integrable_stoppedValue_of_isAdmissibleStoppingTime hτ hZ_int)
    (integrable_stoppedValue_snellEnvelope_of_isAdmissibleStoppingTime hτ hZ_int)
    (ae_of_all μ fun ω ↦ ?_)
  lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτ.2.2 ω) with k hk
  rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm]
  exact le_snellEnvelope Z ℱ μ N k ω

/-- **Conditional Bellman upper bound**: for every admissible stopping time `τ` on `[n, N]`,
`μ[stoppedValue Z τ | ℱ n] ≤ᵐ[μ] snellEnvelope Z ℱ μ N n`. -/
theorem condExp_stoppedValue_ae_le_snellEnvelope [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ}
    {N n : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    μ[stoppedValue Z τ | ℱ n] ≤ᵐ[μ] snellEnvelope Z ℱ μ N n :=
  (condExp_stoppedValue_ae_le_stoppedValue_snellEnvelope hτ hZ_int).trans
    (condExp_stoppedValue_snellEnvelope_ae_le hτ hZ_meas hZ_int)

/-- **Conditional Bellman optimality**: `firstOptimalStoppingTime Z ℱ μ N n` maximizes
`μ[stoppedValue Z τ | ℱ n]` almost everywhere among all admissible stopping times `τ` on
`[n, N]`. -/
theorem condExp_stoppedValue_ae_le_firstOptimalStoppingTime [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {τ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hτ : IsAdmissibleStoppingTime ℱ n N τ) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    μ[stoppedValue Z τ | ℱ n] ≤ᵐ[μ]
      μ[stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) | ℱ n] :=
  (condExp_stoppedValue_ae_le_snellEnvelope hτ hZ_meas hZ_int).trans_eq
    (condExp_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int).symm

/-- Expected reward at any admissible stopping time `τ` on `[n, N]` is bounded above by the
expected Snell envelope at date `n`. -/
theorem integral_stoppedValue_le_snellEnvelope [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {τ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hτ : IsAdmissibleStoppingTime ℱ n N τ) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ := by
  rw [← integral_condExp (ℱ.le n) (f := stoppedValue Z τ)]
  exact integral_mono_ae integrable_condExp (integrable_snellEnvelope hZ_int hnN)
    (condExp_stoppedValue_ae_le_snellEnvelope hτ hZ_meas hZ_int)

/-- Expected Snell envelope at date `n ≤ N` equals the expected reward stopped at
`firstOptimalStoppingTime Z ℱ μ N n`. -/
theorem integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime
    [SigmaFiniteFiltration μ ℱ] {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    ∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ =
      ∫ ω, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) ω ∂μ := by
  rw [← integral_condExp (ℱ.le n) (f := stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n))]
  exact (integral_congr_ae
    (condExp_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int)).symm

/-- **Unconditional Bellman optimality**: `firstOptimalStoppingTime Z ℱ μ N n` maximizes expected
stopped reward `∫ ω, stoppedValue Z τ ω ∂μ` over all admissible stopping times `τ` on `[n, N]`. -/
theorem integral_stoppedValue_le_firstOptimalStoppingTime [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} {τ : Ω → WithTop ℕ} (hnN : n ≤ N)
    (hτ : IsAdmissibleStoppingTime ℱ n N τ) (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    ∫ ω, stoppedValue Z τ ω ∂μ ≤
      ∫ ω, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ N n) ω ∂μ :=
  (integral_stoppedValue_le_snellEnvelope hnN hτ hZ_meas hZ_int).trans_eq
    (integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int)

/-- **Attainment of optimal expected reward**: `∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ` is the greatest
element of `{∫ ω, stoppedValue Z τ ω ∂μ | IsAdmissibleStoppingTime ℱ n N τ}`, attained by
`firstOptimalStoppingTime Z ℱ μ N n`. -/
theorem isGreatest_integral_stoppedValue [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k)) (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsGreatest
      ((fun τ ↦ ∫ ω, stoppedValue Z τ ω ∂μ) '' {τ | IsAdmissibleStoppingTime ℱ n N τ})
      (∫ ω, snellEnvelope Z ℱ μ N n ω ∂μ) :=
  ⟨⟨firstOptimalStoppingTime Z ℱ μ N n,
      isAdmissibleStoppingTime_firstOptimalStoppingTime hnN hZ_meas,
      (integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int).symm⟩,
    by rintro y ⟨τ, hτ, rfl⟩; exact integral_stoppedValue_le_snellEnvelope hnN hτ hZ_meas hZ_int⟩

end BellmanOptimality

/-! ### Nontrivial sharpness and non-vacuity witnesses on `Bool` -/

section Witnesses

private def fairCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun n ↦ if n = 0 then ⊥ else ⊤
  mono' := by
    intro i j hij
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' := fun _ _ _ ↦ trivial

private lemma fairCoinFiltration_zero : fairCoinFiltration 0 = ⊥ := rfl

private lemma fairCoinFiltration_succ (n : ℕ) : fairCoinFiltration (n + 1) = ⊤ := rfl

private lemma stronglyAdapted_fairCoinFiltration {Z : ℕ → Bool → ℝ} (c : ℝ)
    (hZ0 : ∀ b, Z 0 b = c) : StronglyAdapted fairCoinFiltration Z := fun k ↦ by
  cases k with
  | zero =>
    rw [fairCoinFiltration_zero, funext hZ0]
    exact stronglyMeasurable_const
  | succ _ =>
    rw [fairCoinFiltration_succ]
    let : MeasurableSpace Bool := ⊤
    exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

private lemma condExp_fairCoin_zero (f : Bool → ℝ) :
    (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩)[f |
      fairCoinFiltration 0] = fun _ ↦ (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairCoinFiltration_zero, condExp_bot, integral_bernoulliMeasure]
  ext _
  norm_num [smul_eq_mul]

private lemma snellEnvelope_fairCoin_zero (Z : ℕ → Bool → ℝ) (b : Bool) :
    snellEnvelope Z fairCoinFiltration
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 0 b =
      max (Z 0 b) ((1 / 2 : ℝ) * Z 1 true + (1 / 2 : ℝ) * Z 1 false) := by
  rw [snellEnvelope_of_lt Z fairCoinFiltration _ zero_lt_one, zero_add,
    funext (snellEnvelope_self Z fairCoinFiltration _ 1), condExp_fairCoin_zero]

private def strictContinuationReward : ℕ → Bool → ℝ
  | 0, _ => 0
  | _, b => if b then 2 else 0

private def immediateStoppingReward : ℕ → Bool → ℝ
  | 0, _ => 2
  | _, b => if b then 2 else 0

/-- Strict-continuation witness on the nontrivial probability space `Bool` over horizon `N = 1`:
for `Z 0 = 0` and `Z 1 b = if b then 2 else 0`, the Snell envelope at date `0` equals `1 > 0`,
`firstOptimalStoppingTime Z ℱ μ 1 0` continues to date `1`, and optimal expected reward `1`
strictly exceeds immediate-stopping reward `0`. -/
theorem exists_snellEnvelope_strict_continuation :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ Z 1 true ≠ Z 1 false ∧
      (∀ b, Z 0 b = 0) ∧ (∀ b, snellEnvelope Z ℱ μ 1 0 b = 1) ∧
      (∀ b, Z 0 b < snellEnvelope Z ℱ μ 1 0 b) ∧
      firstOptimalStoppingTime Z ℱ μ 1 0 = (fun _ ↦ (1 : WithTop ℕ)) ∧
      ∫ b, stoppedValue Z (fun _ ↦ (0 : WithTop ℕ)) b ∂μ = 0 ∧
      ∫ b, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ 1 0) b ∂μ = 1 := by
  have hsnell0 : ∀ b, snellEnvelope strictContinuationReward fairCoinFiltration
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 0 b = 1 := by
    intro b; rw [snellEnvelope_fairCoin_zero]; norm_num [strictContinuationReward]
  have hlt : ∀ b, strictContinuationReward 0 b <
      snellEnvelope strictContinuationReward fairCoinFiltration
        (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 0 b := fun b ↦ by
    rw [hsnell0 b]
    norm_num [strictContinuationReward]
  have hτ : firstOptimalStoppingTime strictContinuationReward fairCoinFiltration
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 0 =
      fun _ ↦ (1 : WithTop ℕ) := by
    ext b
    rw [firstOptimalStoppingTime_eq_succ_of_lt zero_lt_one (hlt b), zero_add,
      firstOptimalStoppingTime_self]
    rfl
  refine ⟨bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩,
    fairCoinFiltration, strictContinuationReward, inferInstance,
    stronglyAdapted_fairCoinFiltration 0 (fun _ ↦ rfl), by simp [strictContinuationReward],
    fun _ ↦ rfl, hsnell0, hlt, hτ, ?_, ?_⟩
  · change ∫ b, strictContinuationReward 0 b ∂bernoulliMeasure true false _ = 0
    rw [integral_bernoulliMeasure]; norm_num [strictContinuationReward]
  · rw [hτ]
    change ∫ b, strictContinuationReward 1 b ∂bernoulliMeasure true false _ = 1
    rw [integral_bernoulliMeasure]; norm_num [strictContinuationReward]

/-- Immediate-stopping witness on the nontrivial probability space `Bool` over horizon `N = 1`:
for `Z 0 = 2` and `Z 1 b = if b then 2 else 0`, `snellEnvelope Z ℱ μ 1 0` equals `2 = Z 0`, and
`firstOptimalStoppingTime Z ℱ μ 1 0` stops immediately at date `0` with expected reward `2 > 1`. -/
theorem exists_snellEnvelope_immediate_stopping :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ Z 1 true ≠ Z 1 false ∧
      (∀ b, Z 0 b = 2) ∧ (∀ b, snellEnvelope Z ℱ μ 1 0 b = 2) ∧
      firstOptimalStoppingTime Z ℱ μ 1 0 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ∫ b, stoppedValue Z (firstOptimalStoppingTime Z ℱ μ 1 0) b ∂μ = 2 ∧
      ∫ b, stoppedValue Z (fun _ ↦ (1 : WithTop ℕ)) b ∂μ = 1 := by
  have hsnell0 : ∀ b, snellEnvelope immediateStoppingReward fairCoinFiltration
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 0 b = 2 := by
    intro b; rw [snellEnvelope_fairCoin_zero]; norm_num [immediateStoppingReward]
  have hτ : firstOptimalStoppingTime immediateStoppingReward fairCoinFiltration
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 0 =
      fun _ ↦ (0 : WithTop ℕ) := by
    ext b
    refine firstOptimalStoppingTime_eq_of_snellEnvelope_le zero_le_one ?_
    rw [hsnell0 b]
    simp [immediateStoppingReward]
  refine ⟨bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩,
    fairCoinFiltration, immediateStoppingReward, inferInstance,
    stronglyAdapted_fairCoinFiltration 2 (fun _ ↦ rfl), by simp [immediateStoppingReward],
    fun _ ↦ rfl, hsnell0, hτ, ?_, ?_⟩
  · rw [hτ]
    change ∫ b, immediateStoppingReward 0 b ∂bernoulliMeasure true false _ = 2
    rw [integral_bernoulliMeasure]; norm_num [immediateStoppingReward]
  · change ∫ b, immediateStoppingReward 1 b ∂bernoulliMeasure true false _ = 1
    rw [integral_bernoulliMeasure]; norm_num [immediateStoppingReward]

/-- Non-constant positive witness for `ProbabilityTheory.IsAdmissibleStoppingTime` on `Bool`. -/
theorem exists_isAdmissibleStoppingTime :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (τ : Bool → WithTop ℕ),
      IsAdmissibleStoppingTime ℱ 1 2 τ ∧ τ true ≠ τ false := by
  let τ : Bool → WithTop ℕ := fun b ↦ if b then (1 : WithTop ℕ) else (2 : WithTop ℕ)
  refine ⟨fairCoinFiltration, τ, ⟨?_, fun b ↦ by cases b <;> simp [τ],
    fun b ↦ by cases b <;> simp [τ]⟩, by simp [τ]⟩
  intro m
  cases m with
  | zero =>
    have hemp : {b : Bool | τ b ≤ (0 : WithTop ℕ)} = ∅ := by ext b; cases b <;> simp [τ]
    change MeasurableSet[fairCoinFiltration 0] {b : Bool | τ b ≤ (0 : WithTop ℕ)}
    rw [hemp]
    exact @MeasurableSet.empty _ (fairCoinFiltration 0)
  | succ _ =>
    rw [fairCoinFiltration_succ]
    exact trivial

/-- Negative witness for `ProbabilityTheory.IsAdmissibleStoppingTime` on `Bool`: a random time
bounded in `[0, 1]` that violates adaptedness at date `0` is not admissible. -/
theorem exists_not_isAdmissibleStoppingTime :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (τ : Bool → WithTop ℕ),
      (∀ b, (0 : WithTop ℕ) ≤ τ b) ∧ (∀ b, τ b ≤ (1 : WithTop ℕ)) ∧
      ¬ IsAdmissibleStoppingTime ℱ 0 1 τ := by
  let τ : Bool → WithTop ℕ := fun b ↦ if b then (0 : WithTop ℕ) else (1 : WithTop ℕ)
  refine ⟨fairCoinFiltration, τ, fun b ↦ by cases b <;> simp [τ],
    fun b ↦ by cases b <;> simp [τ], fun hadm ↦ ?_⟩
  have h0 : MeasurableSet[fairCoinFiltration 0] {b : Bool | τ b ≤ (0 : WithTop ℕ)} := hadm.1 0
  have hset : {b : Bool | τ b ≤ (0 : WithTop ℕ)} = {true} := by ext b; cases b <;> simp [τ]
  rw [fairCoinFiltration_zero, hset] at h0
  rcases MeasurableSpace.measurableSet_bot_iff.mp h0 with hemp | huniv
  · exact (Set.singleton_nonempty true).ne_empty hemp
  · exact absurd (huniv ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)

end Witnesses

end ProbabilityTheory
