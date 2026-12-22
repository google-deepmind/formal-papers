/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Locally Jointly-Stationary Processes, Structural Breaks, and Sliding Autocovariance

This module develops second-order theory for piecewise-stationary and structural-break discrete-time
stochastic processes $X : \mathbb{Z} \to \Omega \to \mathbb{R}$, sliding-window empirical
autocovariance matrices, finite-sample unbiasedness and mean-centering bias away from regime
boundaries, and `AR(1)` covariance structure.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.IsJointlyWeaklyStationary`: joint weak stationarity of $(X, Y)$ on
  $S \times T \subseteq \mathbb{Z} \times \mathbb{Z}$.
- `ProbabilityTheory.piecewiseRegime`, `ProbabilityTheory.IsLocallyJointlyStationary`: regime
  partitions along break points $b : \mathrm{Fin}\, n \to \mathbb{Z}$ and local joint weak
  stationarity across regime pairs.
- `ProbabilityTheory.structuralBreakIndicator`, `ProbabilityTheory.structuralBreakProcess`:
  mean-shift structural-break model.
- `ProbabilityTheory.timeWindow`, `ProbabilityTheory.windowMean`,
  `ProbabilityTheory.windowedCrossCov`, `ProbabilityTheory.windowedSampleAutocov`,
  `ProbabilityTheory.windowedCrossCovNormalized`, `ProbabilityTheory.oracleWindowedAutocov`,
  `ProbabilityTheory.slidingAutocovMatrix`, `ProbabilityTheory.slidingAutocovMatrixNormalized`:
  backward sliding windows, oracle and sample autocovariance estimators, and sliding matrices.
- `ProbabilityTheory.evenReflectExtension`, `ProbabilityTheory.firstDifference`: even-reflection
  extension and backward first-difference operator.

## Main results

- `ProbabilityTheory.isJointlyWeaklyStationary_univ_self_iff_isWeaklyStationary`,
  `ProbabilityTheory.pairwise_disjoint_piecewiseRegime`, `ProbabilityTheory.iUnion_piecewiseRegime`,
  `ProbabilityTheory.IsWeaklyStationary.isLocallyJointlyStationary`: partition properties and
  global-to-local stationarity reduction.
- `ProbabilityTheory.isLocallyJointlyStationary_structuralBreakProcess`,
  `ProbabilityTheory.not_isWeaklyStationary_structuralBreakProcess`: local joint stationarity and
  failure of global weak stationarity under structural breaks.
- `ProbabilityTheory.posSemidef_slidingAutocovMatrix`,
  `ProbabilityTheory.posSemidef_slidingAutocovMatrixNormalized`,
  `ProbabilityTheory.posDef_slidingAutocovMatrix`,
  `ProbabilityTheory.posDef_slidingAutocovMatrixNormalized`: positive semidefiniteness and strict
  positive definiteness of sliding autocovariance matrices.
- `ProbabilityTheory.IsLocallyJointlyStationary.integral_oracleWindowedAutocov`,
  `ProbabilityTheory.IsLocallyJointlyStationary.integral_windowedCrossCovNormalized`: oracle
  unbiasedness and exact finite-sample mean-centering bias away from break points.
- `ProbabilityTheory.arOne_cov_add_nat`, `ProbabilityTheory.arOne_variance_eq`,
  `ProbabilityTheory.arOne_autocovariance_eq`: `AR(1)` Yule--Walker covariance decay, stationary
  variance, and two-sided autocovariance formula.

## References

* R. Dahlhaus, *Fitting time series models to nonstationary processes*, Ann. Statist. 25 (1997),
  1--37, doi:10.1214/aos/1034276620.
* J. Bai and P. Perron, *Estimating and Testing Linear Models with Multiple Structural Changes*,
  Econometrica 66 (1998), 47--78, doi:10.2307/2998540.
* J. D. Hamilton, *Time Series Analysis*, Princeton University Press, 1994,
  doi:10.1515/9780691218632.
* P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, Springer, 1991,
  doi:10.1007/978-1-4419-0320-4.
* R. H. Shumway and D. S. Stoffer, *Time Series Analysis and Its Applications*, Springer, 2017,
  doi:10.1007/978-3-319-52452-8.
* Hugo J. Bello, *Granger causality test for heteroskedastic and structural-break time series
  using generalized least squares*, arXiv:2301.03085 (2023) (source licensed under CC BY 4.0).

## Tags

local stationarity, structural break, sliding autocovariance, AR(1), time series
-/

public section

open Finset Function MeasureTheory
open scoped Matrix ProbabilityTheory

namespace ProbabilityTheory

/-! ### Joint weak stationarity and piecewise regime partitions -/

section JointStationarity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Joint weak stationarity of $(X, Y)$ on $S \times T \subseteq \mathbb{Z} \times \mathbb{Z}$
under $\mu$: $L^2(\mu)$ marginals, constant expectations on $S$ and $T$, and shift-invariant
cross-covariances. -/
@[expose] def IsJointlyWeaklyStationary (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) (S T : Set ℤ) : Prop :=
  (∀ t ∈ S, MemLp (X t) 2 μ) ∧ (∀ s ∈ T, MemLp (Y s) 2 μ) ∧
    (∀ t₁ ∈ S, ∀ t₂ ∈ S, ∫ ω, X t₁ ω ∂μ = ∫ ω, X t₂ ω ∂μ) ∧
    (∀ s₁ ∈ T, ∀ s₂ ∈ T, ∫ ω, Y s₁ ω ∂μ = ∫ ω, Y s₂ ω ∂μ) ∧
    (∀ t s h : ℤ, t ∈ S → t + h ∈ S → s ∈ T → s + h ∈ T →
      cov[X (t + h), Y (s + h); μ] = cov[X t, Y s; μ])

/-- Definitional equality for `ProbabilityTheory.IsJointlyWeaklyStationary`. -/
lemma isJointlyWeaklyStationary_def (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) (S T : Set ℤ) :
    IsJointlyWeaklyStationary X Y μ S T = ((∀ t ∈ S, MemLp (X t) 2 μ) ∧
      (∀ s ∈ T, MemLp (Y s) 2 μ) ∧ (∀ t₁ ∈ S, ∀ t₂ ∈ S, ∫ ω, X t₁ ω ∂μ = ∫ ω, X t₂ ω ∂μ) ∧
      (∀ s₁ ∈ T, ∀ s₂ ∈ T, ∫ ω, Y s₁ ω ∂μ = ∫ ω, Y s₂ ω ∂μ) ∧ (∀ t s h : ℤ, t ∈ S → t + h ∈ S →
        s ∈ T → s + h ∈ T → cov[X (t + h), Y (s + h); μ] = cov[X t, Y s; μ])) := rfl

@[grind =]
lemma isJointlyWeaklyStationary_iff {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} {S T : Set ℤ} :
    IsJointlyWeaklyStationary X Y μ S T ↔ (∀ t ∈ S, MemLp (X t) 2 μ) ∧
      (∀ s ∈ T, MemLp (Y s) 2 μ) ∧ (∀ t₁ ∈ S, ∀ t₂ ∈ S, ∫ ω, X t₁ ω ∂μ = ∫ ω, X t₂ ω ∂μ) ∧
      (∀ s₁ ∈ T, ∀ s₂ ∈ T, ∫ ω, Y s₁ ω ∂μ = ∫ ω, Y s₂ ω ∂μ) ∧ (∀ t s h : ℤ, t ∈ S → t + h ∈ S →
        s ∈ T → s + h ∈ T → cov[X (t + h), Y (s + h); μ] = cov[X t, Y s; μ]) := Iff.rfl

/-- Joint weak stationarity is symmetric under exchanging $(X, S)$ and $(Y, T)$. -/
theorem IsJointlyWeaklyStationary.symm {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} {S T : Set ℤ}
    (h : IsJointlyWeaklyStationary X Y μ S T) : IsJointlyWeaklyStationary Y X μ T S := by
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun s t h' hs hsh ht hth ↦ ?_⟩
  rw [covariance_comm (Y (s + h')) (X (t + h')), covariance_comm (Y s) (X t)]
  exact h.2.2.2.2 t s h' ht hth hs hsh

/-- Joint weak stationarity restricts to subsets $S' \subseteq S$ and $T' \subseteq T$. -/
theorem IsJointlyWeaklyStationary.mono {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} {S S' T T' : Set ℤ}
    (h : IsJointlyWeaklyStationary X Y μ S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    IsJointlyWeaklyStationary X Y μ S' T' :=
  ⟨fun t ht ↦ h.1 t (hS ht), fun s hs ↦ h.2.1 s (hT hs),
    fun t₁ ht₁ t₂ ht₂ ↦ h.2.2.1 t₁ (hS ht₁) t₂ (hS ht₂),
    fun s₁ hs₁ s₂ hs₂ ↦ h.2.2.2.1 s₁ (hT hs₁) s₂ (hT hs₂),
    fun t s k ht htk hs hsk ↦ h.2.2.2.2 t s k (hS ht) (hS htk) (hT hs) (hT hsk)⟩

/-- Joint weak stationarity of $(X, X)$ on $\mathbb{Z} \times \mathbb{Z}$ coincides with
`ProbabilityTheory.IsWeaklyStationary`. -/
theorem isJointlyWeaklyStationary_univ_self_iff_isWeaklyStationary
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsJointlyWeaklyStationary X X μ Set.univ Set.univ ↔ IsWeaklyStationary X μ := by
  rw [isJointlyWeaklyStationary_iff, isWeaklyStationary_iff]
  refine ⟨fun h ↦ ⟨fun t ↦ h.1 t (Set.mem_univ t),
      fun t ↦ h.2.2.1 t (Set.mem_univ t) 0 (Set.mem_univ 0), fun t s ↦ ?_⟩,
    fun h ↦ ⟨fun t _ ↦ h.1 t, fun s _ ↦ h.1 s,
      fun t₁ _ t₂ _ ↦ (h.2.1 t₁).trans (h.2.1 t₂).symm,
      fun s₁ _ s₂ _ ↦ (h.2.1 s₁).trans (h.2.1 s₂).symm, fun t s k _ _ _ _ ↦ ?_⟩⟩
  · simpa only [sub_add_cancel, zero_add] using h.2.2.2.2 (t - s) 0 s
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
  · rw [h.2.2 (t + k) (s + k), h.2.2 t s, show (t + k) - (s + k) = t - s by omega]

/-- Partition of $D \subseteq \mathbb{Z}$ into $n + 1$ regimes induced by break points
$b : \mathrm{Fin}\, n \to \mathbb{Z}$. -/
@[expose] def piecewiseRegime (D : Set ℤ) {n : ℕ} (b : Fin n → ℤ) (k : Fin (n + 1)) : Set ℤ :=
  {t ∈ D | (∀ hk : 0 < k.val, b ⟨k.val - 1, by omega⟩ ≤ t) ∧
    (∀ hkn : k.val < n, t < b ⟨k.val, hkn⟩)}

/-- Definitional equality for `ProbabilityTheory.piecewiseRegime`. -/
lemma piecewiseRegime_def (D : Set ℤ) {n : ℕ} (b : Fin n → ℤ) (k : Fin (n + 1)) :
    piecewiseRegime D b k = {t ∈ D | (∀ hk : 0 < k.val, b ⟨k.val - 1, by omega⟩ ≤ t) ∧
      (∀ hkn : k.val < n, t < b ⟨k.val, hkn⟩)} := rfl

@[simp, grind =]
lemma mem_piecewiseRegime_iff (D : Set ℤ) {n : ℕ} (b : Fin n → ℤ) (k : Fin (n + 1)) (t : ℤ) :
    t ∈ piecewiseRegime D b k ↔ t ∈ D ∧ (∀ hk : 0 < k.val, b ⟨k.val - 1, by omega⟩ ≤ t) ∧
      (∀ hkn : k.val < n, t < b ⟨k.val, hkn⟩) := Iff.rfl

/-- When $n = 0$, `piecewiseRegime D b 0` equals $D$. -/
lemma piecewiseRegime_of_zero (D : Set ℤ) (b : Fin 0 → ℤ) : piecewiseRegime D b 0 = D := by
  ext t; simp

/-- When $0 < n$, `piecewiseRegime D b 0` is $\{t \in D \mid t < b_0\}$. -/
lemma piecewiseRegime_zero_of_pos (D : Set ℤ) {n : ℕ} (hn : 0 < n) (b : Fin n → ℤ) :
    piecewiseRegime D b 0 = {t ∈ D | t < b ⟨0, hn⟩} := by
  ext t
  simp only [mem_piecewiseRegime_iff, Fin.val_zero, lt_self_iff_false, IsEmpty.forall_iff,
    true_and, Set.mem_sep_iff]
  exact ⟨fun ⟨htD, h⟩ ↦ ⟨htD, h hn⟩, fun ⟨htD, ht⟩ ↦ ⟨htD, fun _ ↦ ht⟩⟩

/-- For $i + 1 < n$, `piecewiseRegime D b i.succ` is
$\{t \in D \mid b_i \le t \wedge t < b_{i + 1}\}$. -/
lemma piecewiseRegime_succ_of_lt (D : Set ℤ) {n : ℕ} (b : Fin n → ℤ) (i : Fin n)
    (hi : i.val + 1 < n) :
    piecewiseRegime D b i.succ = {t ∈ D | b i ≤ t ∧ t < b ⟨i.val + 1, hi⟩} := by
  ext t
  simp only [mem_piecewiseRegime_iff, Fin.val_succ, Nat.zero_lt_succ, forall_true_left,
    Nat.add_sub_cancel, Fin.eta, Set.mem_sep_iff]
  exact ⟨fun ⟨htD, h1, h2⟩ ↦ ⟨htD, h1, h2 hi⟩, fun ⟨htD, h1, h2⟩ ↦ ⟨htD, h1, fun _ ↦ h2⟩⟩

/-- For $n = m + 1$, `piecewiseRegime D b (Fin.last (m + 1))` is $\{t \in D \mid b_m \le t\}$. -/
lemma piecewiseRegime_last (D : Set ℤ) {m : ℕ} (b : Fin (m + 1) → ℤ) :
    piecewiseRegime D b (Fin.last (m + 1)) = {t ∈ D | b (Fin.last m) ≤ t} := by
  ext t
  simp only [mem_piecewiseRegime_iff, Fin.val_last, Nat.zero_lt_succ, forall_true_left,
    Nat.add_sub_cancel, lt_self_iff_false, IsEmpty.forall_iff, and_true, Set.mem_sep_iff]
  rfl

private lemma not_mem_both_piecewiseRegime_of_lt {D : Set ℤ} {n : ℕ} {b : Fin n → ℤ}
    (hb : StrictMono b) {j k : Fin (n + 1)} (hlt : j < k) {t : ℤ}
    (htj : t ∈ piecewiseRegime D b j) (htk : t ∈ piecewiseRegime D b k) : False := by
  rw [mem_piecewiseRegime_iff] at htj htk
  have hj : j.val < n := by omega
  have hk : 0 < k.val := by omega
  have h1 : t < b ⟨j.val, hj⟩ := htj.2.2 hj
  have h2 : b ⟨k.val - 1, by omega⟩ ≤ t := htk.2.1 hk
  have h3 : b ⟨j.val, hj⟩ ≤ b ⟨k.val - 1, by omega⟩ :=
    hb.monotone (Fin.mk_le_mk.mpr (by omega))
  omega

/-- Distinct regimes of `piecewiseRegime D b` are pairwise disjoint for `StrictMono b`. -/
theorem pairwise_disjoint_piecewiseRegime (D : Set ℤ) {n : ℕ} {b : Fin n → ℤ}
    (hb : StrictMono b) : Pairwise (Disjoint on piecewiseRegime D b) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro t htj htk
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · exact not_mem_both_piecewiseRegime_of_lt hb hlt htj htk
  · exact not_mem_both_piecewiseRegime_of_lt hb hlt htk htj

/-- Every point $t \in D$ belongs to at least one regime `piecewiseRegime D b k`. -/
theorem exists_mem_piecewiseRegime (D : Set ℤ) {n : ℕ} (b : Fin n → ℤ) {t : ℤ} (ht : t ∈ D) :
    ∃ k : Fin (n + 1), t ∈ piecewiseRegime D b k := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t < b i)
  by_cases hS : S.Nonempty
  · let i₀ : Fin n := S.min' hS
    have hi₀ : t < b i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨i₀.castSucc, ht, fun hk ↦ ?_, fun hkn ↦ ?_⟩
    · have hval : i₀.castSucc.val = i₀.val := Fin.val_castSucc i₀
      have hj_lt : (⟨i₀.castSucc.val - 1, by omega⟩ : Fin n) < i₀ := by
        change i₀.castSucc.val - 1 < i₀.val; omega
      have hj_not : (⟨i₀.castSucc.val - 1, by omega⟩ : Fin n) ∉ S :=
        fun hj ↦ absurd (Finset.min'_le S _ hj) (not_le_of_gt hj_lt)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
      exact hj_not
    · have heq : (⟨i₀.castSucc.val, hkn⟩ : Fin n) = i₀ := Fin.ext rfl
      rw [heq]; exact hi₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨Fin.last n, ht, fun hk ↦ ?_, fun hkn ↦ by simp at hkn⟩
    have hnot : (⟨(Fin.last n).val - 1, by omega⟩ : Fin n) ∉ S := by simp [hS]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot

/-- The regimes `piecewiseRegime D b k` ($k \in \mathrm{Fin}\,(n + 1)$) cover $D$. -/
theorem iUnion_piecewiseRegime (D : Set ℤ) {n : ℕ} (b : Fin n → ℤ) :
    (⋃ k : Fin (n + 1), piecewiseRegime D b k) = D := by
  ext t; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, ht⟩ ↦ ht.1, fun ht ↦ exists_mem_piecewiseRegime D b ht⟩

/-- A process $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ is locally jointly-stationary on
$D \subseteq \mathbb{Z}$ with respect to strictly increasing break points
$b : \mathrm{Fin}\, n \to \mathbb{Z}$ under $\mu$ if $(X, X)$ is jointly weakly stationary across
every pair of regimes `(piecewiseRegime D b j, piecewiseRegime D b k)`. -/
@[expose] def IsLocallyJointlyStationary (X : ℤ → Ω → ℝ) (μ : Measure Ω) (D : Set ℤ)
    {n : ℕ} (b : Fin n → ℤ) : Prop := StrictMono b ∧ ∀ j k : Fin (n + 1),
  IsJointlyWeaklyStationary X X μ (piecewiseRegime D b j) (piecewiseRegime D b k)

/-- Definitional equality for `ProbabilityTheory.IsLocallyJointlyStationary`. -/
lemma isLocallyJointlyStationary_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) (D : Set ℤ)
    {n : ℕ} (b : Fin n → ℤ) : IsLocallyJointlyStationary X μ D b = (StrictMono b ∧
      ∀ j k : Fin (n + 1),
        IsJointlyWeaklyStationary X X μ (piecewiseRegime D b j) (piecewiseRegime D b k)) := rfl

@[grind =]
lemma isLocallyJointlyStationary_iff {X : ℤ → Ω → ℝ} {μ : Measure Ω} {D : Set ℤ}
    {n : ℕ} {b : Fin n → ℤ} : IsLocallyJointlyStationary X μ D b ↔ (StrictMono b ∧
      ∀ j k : Fin (n + 1),
        IsJointlyWeaklyStationary X X μ (piecewiseRegime D b j) (piecewiseRegime D b k)) := Iff.rfl

/-- Every globally weakly stationary process is locally jointly-stationary on any subset
$D \subseteq \mathbb{Z}$ and any strictly increasing break sequence $b$. -/
theorem IsWeaklyStationary.isLocallyJointlyStationary {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (D : Set ℤ) {n : ℕ} {b : Fin n → ℤ} (hb : StrictMono b) :
    IsLocallyJointlyStationary X μ D b :=
  ⟨hb, fun _ _ ↦ ((isJointlyWeaklyStationary_univ_self_iff_isWeaklyStationary X μ).mpr hX).mono
    (Set.subset_univ _) (Set.subset_univ _)⟩

end JointStationarity

/-! ### Structural-break processes -/

section StructuralBreak

/-- Step indicator $\mathbf{1}_{\{t \ge T_B + 1\}}$ for a structural break after time
$T_B \in \mathbb{Z}$. -/
@[expose] def structuralBreakIndicator (TB t : ℤ) : ℝ := if TB + 1 ≤ t then 1 else 0

/-- Definitional equality for `ProbabilityTheory.structuralBreakIndicator`. -/
lemma structuralBreakIndicator_def (TB : ℤ) :
    structuralBreakIndicator TB = fun t ↦ if TB + 1 ≤ t then 1 else 0 := rfl

@[simp, grind =]
lemma structuralBreakIndicator_apply (TB t : ℤ) :
    structuralBreakIndicator TB t = if TB + 1 ≤ t then 1 else 0 := rfl

/-- Mean-shift structural-break process $X_t(\omega) = \alpha + \delta \mathbf{1}_{\{t \ge T_B +
1\}} + \varepsilon_t(\omega)$. -/
@[expose] def structuralBreakProcess {Ω : Type*} (α δ : ℝ) (TB : ℤ) (ε : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) : ℝ := α + δ * structuralBreakIndicator TB t + ε t ω

/-- Definitional equality for `ProbabilityTheory.structuralBreakProcess`. -/
lemma structuralBreakProcess_def {Ω : Type*} (α δ : ℝ) (TB : ℤ) (ε : ℤ → Ω → ℝ) :
    structuralBreakProcess α δ TB ε =
      fun t ω ↦ α + δ * structuralBreakIndicator TB t + ε t ω := rfl

@[simp, grind =]
lemma structuralBreakProcess_apply {Ω : Type*} (α δ : ℝ) (TB : ℤ) (ε : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) :
    structuralBreakProcess α δ TB ε t ω = α + δ * structuralBreakIndicator TB t + ε t ω := rfl

private lemma isJointlyWeaklyStationary_of_eq_const_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) {S T : Set ℤ} (c₁ c₂ : ℝ)
    (hXS : ∀ t ∈ S, ∀ ω, X t ω = c₁ + ε t ω) (hYT : ∀ s ∈ T, ∀ ω, Y s ω = c₂ + ε s ω) :
    IsJointlyWeaklyStationary X Y μ S T := by
  have hint (t : ℤ) : Integrable (ε t) μ := (hε.memLp t).integrable one_le_two
  have hXeq (t : ℤ) (ht : t ∈ S) : X t = fun ω ↦ c₁ + ε t ω := funext (hXS t ht)
  have hYeq (s : ℤ) (hs : s ∈ T) : Y s = fun ω ↦ c₂ + ε s ω := funext (hYT s hs)
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_, fun s₁ hs₁ s₂ hs₂ ↦ ?_,
    fun t s h ht hth hs hsh ↦ ?_⟩
  · rw [hXeq t ht]; exact (memLp_const c₁).add (hε.memLp t)
  · rw [hYeq s hs]; exact (memLp_const c₂).add (hε.memLp s)
  · rw [hXeq t₁ ht₁, hXeq t₂ ht₂, integral_add (integrable_const c₁) (hint t₁),
      integral_add (integrable_const c₁) (hint t₂), hε.integral_eq t₁, hε.integral_eq t₂]
  · rw [hYeq s₁ hs₁, hYeq s₂ hs₂, integral_add (integrable_const c₂) (hint s₁),
      integral_add (integrable_const c₂) (hint s₂), hε.integral_eq s₁, hε.integral_eq s₂]
  · rw [hXeq (t + h) hth, hYeq (s + h) hsh, hXeq t ht, hYeq s hs,
      covariance_const_add_left (hint (t + h)) c₁, covariance_const_add_right (hint (s + h)) c₂,
      covariance_const_add_left (hint t) c₁, covariance_const_add_right (hint s) c₂,
      hε.cov_eq (t + h) (s + h), hε.cov_eq t s, show (t + h) - (s + h) = t - s by omega]

/-- A structural-break process `structuralBreakProcess α δ TB ε` driven by a weakly stationary
sequence $\varepsilon$ on a probability space is locally jointly-stationary on any set
$D \subseteq \mathbb{Z}$ with break point $b_0 = T_B + 1$ ($0 < b_0$ when $0 \le T_B$). -/
theorem isLocallyJointlyStationary_structuralBreakProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α δ : ℝ) (TB : ℤ) {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) (D : Set ℤ) :
    IsLocallyJointlyStationary (structuralBreakProcess α δ TB ε) μ D
      (fun _ : Fin 1 ↦ TB + 1) := by
  let b : Fin 1 → ℤ := fun _ ↦ TB + 1
  have h0 : ∀ t ∈ piecewiseRegime D b 0, ∀ ω,
      structuralBreakProcess α δ TB ε t ω = α + ε t ω := by
    intro t ht ω; rw [mem_piecewiseRegime_iff] at ht
    have hlt : t < TB + 1 := ht.2.2 (by decide : (0 : Fin 2).val < 1)
    simp only [structuralBreakProcess_apply, structuralBreakIndicator_apply,
      ite_eq_right (by omega : ¬ (TB + 1 ≤ t)), mul_zero, add_zero]
  have h1 : ∀ t ∈ piecewiseRegime D b 1, ∀ ω,
      structuralBreakProcess α δ TB ε t ω = (α + δ) + ε t ω := by
    intro t ht ω; rw [mem_piecewiseRegime_iff] at ht
    have hle : TB + 1 ≤ t := ht.2.1 (by decide : 0 < (1 : Fin 2).val)
    simp only [structuralBreakProcess_apply, structuralBreakIndicator_apply,
      ite_eq_left hle, mul_one]
  refine ⟨fun i j hij ↦ by omega, fun j k ↦ ?_⟩
  fin_cases j <;> fin_cases k
  · exact isJointlyWeaklyStationary_of_eq_const_add hε α α h0 h0
  · exact isJointlyWeaklyStationary_of_eq_const_add hε α (α + δ) h0 h1
  · exact isJointlyWeaklyStationary_of_eq_const_add hε (α + δ) α h1 h0
  · exact isJointlyWeaklyStationary_of_eq_const_add hε (α + δ) (α + δ) h1 h1

/-- Whenever $\delta \ne 0$ and $\varepsilon \subset L^2(\mu)$ has constant expectation on a
probability space, `structuralBreakProcess α δ TB ε` fails global weak stationarity. -/
theorem not_isWeaklyStationary_structuralBreakProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α δ : ℝ) (TB : ℤ) (hδ : δ ≠ 0) {ε : ℤ → Ω → ℝ}
    (hL2 : ∀ t : ℤ, MemLp (ε t) 2 μ) (hmean : ∀ t : ℤ, ∫ ω, ε t ω ∂μ = ∫ ω, ε 0 ω ∂μ) :
    ¬ IsWeaklyStationary (structuralBreakProcess α δ TB ε) μ := by
  intro hX
  have hint (t : ℤ) : Integrable (ε t) μ := (hL2 t).integrable one_le_two
  have h_eq := (hX.integral_eq (TB + 1)).trans (hX.integral_eq TB).symm
  have h_post : ∫ ω, structuralBreakProcess α δ TB ε (TB + 1) ω ∂μ =
      (α + δ) + ∫ ω, ε 0 ω ∂μ := by
    have hfn : structuralBreakProcess α δ TB ε (TB + 1) = fun ω ↦ (α + δ) + ε (TB + 1) ω := by
      ext ω; simp only [structuralBreakProcess_apply, structuralBreakIndicator_apply,
        ite_eq_left (le_refl (TB + 1)), mul_one]
    rw [hfn, integral_add (integrable_const (α + δ)) (hint (TB + 1)),
      integral_const, probReal_univ, one_smul, hmean (TB + 1)]
  have h_pre : ∫ ω, structuralBreakProcess α δ TB ε TB ω ∂μ = α + ∫ ω, ε 0 ω ∂μ := by
    have hfn : structuralBreakProcess α δ TB ε TB = fun ω ↦ α + ε TB ω := by
      ext ω; simp only [structuralBreakProcess_apply, structuralBreakIndicator_apply,
        ite_eq_right (by omega : ¬ (TB + 1 ≤ TB)), mul_zero, add_zero]
    rw [hfn, integral_add (integrable_const α) (hint TB),
      integral_const, probReal_univ, one_smul, hmean TB]
  rw [h_post, h_pre] at h_eq
  exact hδ (by linarith)

end StructuralBreak

/-! ### Windows, windowed sample autocovariance, and sliding autocovariance matrices -/

section SlidingWindows

/-- Backward time window $k \mapsto x_{t_0 - k}$ of length $\tau + 1$ ending at $t_0$. -/
@[expose] def timeWindow (x : ℤ → ℝ) (τ : ℕ) (t₀ : ℤ) (k : Fin (τ + 1)) : ℝ := x (t₀ - (k : ℤ))

/-- Definitional equality for `ProbabilityTheory.timeWindow`. -/
lemma timeWindow_def (x : ℤ → ℝ) (τ : ℕ) (t₀ : ℤ) :
    timeWindow x τ t₀ = fun k : Fin (τ + 1) ↦ x (t₀ - (k : ℤ)) := rfl

@[simp, grind =]
lemma timeWindow_apply (x : ℤ → ℝ) (τ : ℕ) (t₀ : ℤ) (k : Fin (τ + 1)) :
    timeWindow x τ t₀ k = x (t₀ - (k : ℤ)) := rfl

/-- Empirical mean $(\tau + 1)^{-1} \sum_{k = 0}^{\tau} x_{t_0 - k}$ over the backward window. -/
@[expose] noncomputable def windowMean (x : ℤ → ℝ) (τ : ℕ) (t₀ : ℤ) : ℝ :=
  ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1), timeWindow x τ t₀ k

/-- Definitional equality for `ProbabilityTheory.windowMean`. -/
lemma windowMean_def (x : ℤ → ℝ) (τ : ℕ) :
    windowMean x τ = fun t₀ ↦ ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1), timeWindow x τ t₀ k := rfl

@[simp, grind =]
lemma windowMean_apply (x : ℤ → ℝ) (τ : ℕ) (t₀ : ℤ) :
    windowMean x τ t₀ = ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1), timeWindow x τ t₀ k := rfl

/-- Bessel-corrected windowed sample cross-covariance between backward windows at $t$ and $t'$. -/
@[expose] noncomputable def windowedCrossCov (x y : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) : ℝ :=
  (τ : ℝ)⁻¹ * ∑ k : Fin (τ + 1),
    (timeWindow x τ t k - windowMean x τ t) * (timeWindow y τ t' k - windowMean y τ t')

/-- Definitional equality for `ProbabilityTheory.windowedCrossCov`. -/
lemma windowedCrossCov_def (x y : ℤ → ℝ) (τ : ℕ) :
    windowedCrossCov x y τ = fun t t' ↦ (τ : ℝ)⁻¹ * ∑ k : Fin (τ + 1),
      (timeWindow x τ t k - windowMean x τ t) * (timeWindow y τ t' k - windowMean y τ t') := rfl

@[simp, grind =]
lemma windowedCrossCov_apply (x y : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) :
    windowedCrossCov x y τ t t' = (τ : ℝ)⁻¹ * ∑ k : Fin (τ + 1),
      (timeWindow x τ t k - windowMean x τ t) * (timeWindow y τ t' k - windowMean y τ t') := rfl

/-- Bessel-corrected windowed sample autocovariance between backward windows at $t$ and $t'$. -/
@[expose] noncomputable def windowedSampleAutocov (x : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) : ℝ :=
  windowedCrossCov x x τ t t'

/-- Definitional equality for `ProbabilityTheory.windowedSampleAutocov`. -/
lemma windowedSampleAutocov_def (x : ℤ → ℝ) (τ : ℕ) :
    windowedSampleAutocov x τ = windowedCrossCov x x τ := rfl

@[simp, grind =]
lemma windowedSampleAutocov_apply (x : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) :
    windowedSampleAutocov x τ t t' = windowedCrossCov x x τ t t' := rfl

/-- Normalized (divisor $\tau + 1$) windowed sample cross-covariance between backward windows. -/
@[expose] noncomputable def windowedCrossCovNormalized (x y : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) : ℝ :=
  ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
    (timeWindow x τ t k - windowMean x τ t) * (timeWindow y τ t' k - windowMean y τ t')

/-- Definitional equality for `ProbabilityTheory.windowedCrossCovNormalized`. -/
lemma windowedCrossCovNormalized_def (x y : ℤ → ℝ) (τ : ℕ) :
    windowedCrossCovNormalized x y τ = fun t t' ↦ ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
      (timeWindow x τ t k - windowMean x τ t) * (timeWindow y τ t' k - windowMean y τ t') := rfl

@[simp, grind =]
lemma windowedCrossCovNormalized_apply (x y : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) :
    windowedCrossCovNormalized x y τ t t' = ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
      (timeWindow x τ t k - windowMean x τ t) * (timeWindow y τ t' k - windowMean y τ t') := rfl

/-- Population-mean oracle windowed autocovariance centered at $\mathbb{E}_\mu[X_{t - k}]$. -/
@[expose] noncomputable def oracleWindowedAutocov {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℕ) (t t' : ℤ) (ω : Ω) : ℝ :=
  ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
    (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
      (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ)

/-- Definitional equality for `ProbabilityTheory.oracleWindowedAutocov`. -/
lemma oracleWindowedAutocov_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℕ) (t t' : ℤ) :
    oracleWindowedAutocov X μ τ t t' = fun ω ↦ ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
      (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
        (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ) := rfl

@[simp, grind =]
lemma oracleWindowedAutocov_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℕ) (t t' : ℤ) (ω : Ω) :
    oracleWindowedAutocov X μ τ t t' ω = ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
      (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
        (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ) := rfl

/-- The $N \times N$ sliding windowed sample autocovariance matrix using Bessel divisor $\tau$. -/
@[expose] noncomputable def slidingAutocovMatrix (x : ℤ → ℝ) (τ N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ windowedSampleAutocov x τ (i : ℤ) (j : ℤ)

/-- Definitional equality for `ProbabilityTheory.slidingAutocovMatrix`. -/
lemma slidingAutocovMatrix_def (x : ℤ → ℝ) (τ N : ℕ) : slidingAutocovMatrix x τ N =
    Matrix.of fun i j : Fin N ↦ windowedSampleAutocov x τ (i : ℤ) (j : ℤ) := rfl

@[simp, grind =]
lemma slidingAutocovMatrix_apply (x : ℤ → ℝ) (τ N : ℕ) (i j : Fin N) :
    slidingAutocovMatrix x τ N i j = windowedSampleAutocov x τ (i : ℤ) (j : ℤ) := rfl

/-- The $N \times N$ normalized sliding windowed sample autocovariance matrix using divisor
$\tau + 1$. -/
@[expose] noncomputable def slidingAutocovMatrixNormalized (x : ℤ → ℝ) (τ N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ windowedCrossCovNormalized x x τ (i : ℤ) (j : ℤ)

/-- Definitional equality for `ProbabilityTheory.slidingAutocovMatrixNormalized`. -/
lemma slidingAutocovMatrixNormalized_def (x : ℤ → ℝ) (τ N : ℕ) :
    slidingAutocovMatrixNormalized x τ N =
      Matrix.of fun i j : Fin N ↦ windowedCrossCovNormalized x x τ (i : ℤ) (j : ℤ) := rfl

@[simp, grind =]
lemma slidingAutocovMatrixNormalized_apply (x : ℤ → ℝ) (τ N : ℕ) (i j : Fin N) :
    slidingAutocovMatrixNormalized x τ N i j = windowedCrossCovNormalized x x τ (i : ℤ) (j : ℤ) :=
  rfl

private noncomputable def centeredWindowMatrix (x : ℤ → ℝ) (τ N : ℕ) :
    Matrix (Fin N) (Fin (τ + 1)) ℝ :=
  Matrix.of fun i k ↦ timeWindow x τ (i : ℤ) k - windowMean x τ (i : ℤ)

private lemma slidingAutocovMatrix_eq_smul (x : ℤ → ℝ) (τ N : ℕ) : slidingAutocovMatrix x τ N =
    (τ : ℝ)⁻¹ • (centeredWindowMatrix x τ N * (centeredWindowMatrix x τ N)ᴴ) := by
  ext i j; simp [centeredWindowMatrix, Matrix.mul_apply]

private lemma slidingAutocovMatrixNormalized_eq_smul (x : ℤ → ℝ) (τ N : ℕ) :
    slidingAutocovMatrixNormalized x τ N =
      ((τ : ℝ) + 1)⁻¹ • (centeredWindowMatrix x τ N * (centeredWindowMatrix x τ N)ᴴ) := by
  ext i j; simp [centeredWindowMatrix, Matrix.mul_apply]

private lemma isSymm_smul_mul_conjTranspose {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • (A * Aᴴ)).IsSymm := by
  ext i j; simp [Matrix.mul_apply, mul_comm]

/-- The sliding windowed sample autocovariance matrix `slidingAutocovMatrix x τ N` is symmetric. -/
theorem isSymm_slidingAutocovMatrix (x : ℤ → ℝ) (τ N : ℕ) :
    (slidingAutocovMatrix x τ N).IsSymm := by
  rw [slidingAutocovMatrix_eq_smul]; exact isSymm_smul_mul_conjTranspose _ _

/-- The sliding windowed sample autocovariance matrix `slidingAutocovMatrix x τ N` is positive
semidefinite. -/
theorem posSemidef_slidingAutocovMatrix (x : ℤ → ℝ) (τ N : ℕ) :
    (slidingAutocovMatrix x τ N).PosSemidef := by
  rw [slidingAutocovMatrix_eq_smul]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (inv_nonneg.mpr (Nat.cast_nonneg τ))

/-- The normalized sliding windowed sample autocovariance matrix
`slidingAutocovMatrixNormalized x τ N` is symmetric. -/
theorem isSymm_slidingAutocovMatrixNormalized (x : ℤ → ℝ) (τ N : ℕ) :
    (slidingAutocovMatrixNormalized x τ N).IsSymm := by
  rw [slidingAutocovMatrixNormalized_eq_smul]; exact isSymm_smul_mul_conjTranspose _ _

/-- The normalized sliding windowed sample autocovariance matrix
`slidingAutocovMatrixNormalized x τ N` is positive semidefinite. -/
theorem posSemidef_slidingAutocovMatrixNormalized (x : ℤ → ℝ) (τ N : ℕ) :
    (slidingAutocovMatrixNormalized x τ N).PosSemidef := by
  rw [slidingAutocovMatrixNormalized_eq_smul]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

private lemma vecMul_centeredWindowMatrix_injective {x : ℤ → ℝ} {τ N : ℕ}
    (hli : LinearIndependent ℝ
      (fun i : Fin N ↦ fun k : Fin (τ + 1) ↦ timeWindow x τ (i : ℤ) k - windowMean x τ (i : ℤ))) :
    Function.Injective (centeredWindowMatrix x τ N).vecMul := by
  intro v₁ v₂ hv; rw [← sub_eq_zero]
  refine funext ((Fintype.linearIndependent_iff.mp hli) (v₁ - v₂) (funext fun k ↦ ?_))
  have hk := congr_fun hv k
  simp only [centeredWindowMatrix, Matrix.vecMul, Matrix.of_apply, dotProduct] at hk
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, sub_eq_zero, Pi.zero_apply]
  exact hk

/-- When $0 < \tau$ and the centered backward windows are linearly independent in
$\mathbb{R}^{\tau + 1}$, `slidingAutocovMatrix x τ N` is strictly positive definite. -/
theorem posDef_slidingAutocovMatrix {x : ℤ → ℝ} {τ N : ℕ} (hτ : 0 < τ)
    (hli : LinearIndependent ℝ
      (fun i : Fin N ↦ fun k : Fin (τ + 1) ↦ timeWindow x τ (i : ℤ) k - windowMean x τ (i : ℤ))) :
    (slidingAutocovMatrix x τ N).PosDef := by
  rw [slidingAutocovMatrix_eq_smul]
  exact (Matrix.PosDef.mul_conjTranspose_self _
    (vecMul_centeredWindowMatrix_injective hli)).smul (inv_pos.mpr (Nat.cast_pos.mpr hτ))

/-- When the centered backward windows are linearly independent in $\mathbb{R}^{\tau + 1}$,
`slidingAutocovMatrixNormalized x τ N` is strictly positive definite. -/
theorem posDef_slidingAutocovMatrixNormalized {x : ℤ → ℝ} {τ N : ℕ}
    (hli : LinearIndependent ℝ
      (fun i : Fin N ↦ fun k : Fin (τ + 1) ↦ timeWindow x τ (i : ℤ) k - windowMean x τ (i : ℤ))) :
    (slidingAutocovMatrixNormalized x τ N).PosDef := by
  rw [slidingAutocovMatrixNormalized_eq_smul]
  exact (Matrix.PosDef.mul_conjTranspose_self _
    (vecMul_centeredWindowMatrix_injective hli)).smul (by positivity)

/-- If $t$ lies in regime $m$ of $[0, \infty)$ at distance at least $\tau$ from $0$ and from every
break point $b_i$, then every $t - k$ ($k \le \tau$) remains in regime $m$. -/
theorem sub_mem_piecewiseRegime_of_le_dist {n : ℕ} (b : Fin n → ℤ) (m : Fin (n + 1))
    {t : ℤ} {τ : ℕ} (ht : t ∈ piecewiseRegime (Set.Ici 0) b m)
    (hτ : (τ : ℤ) ≤ t) (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i|) :
    ∀ k : Fin (τ + 1), t - (k : ℤ) ∈ piecewiseRegime (Set.Ici 0) b m := by
  intro k; rw [mem_piecewiseRegime_iff] at ht ⊢
  have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k.val
  have hk_le : (k : ℤ) ≤ (τ : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp k.isLt)
  refine ⟨?_, fun hm ↦ ?_, fun hmn ↦ ?_⟩
  · change 0 ≤ t - (k : ℤ); omega
  · let i : Fin n := ⟨m.val - 1, by omega⟩
    have hbi : b i ≤ t := ht.2.1 hm
    have habs : |t - b i| = t - b i := abs_of_nonneg (by omega)
    have hdi : (τ : ℤ) ≤ |t - b i| := hdist i
    linarith
  · have hbi : t < b ⟨m.val, hmn⟩ := ht.2.2 hmn
    omega

private lemma exists_regimes_for_windows {n : ℕ} (b : Fin n → ℤ) {t t' : ℤ} {τ : ℕ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    ∃ j j' : Fin (n + 1),
      (∀ k : Fin (τ + 1), t - (k : ℤ) ∈ piecewiseRegime (Set.Ici 0) b j) ∧
      (∀ k : Fin (τ + 1), t' - (k : ℤ) ∈ piecewiseRegime (Set.Ici 0) b j') := by
  obtain ⟨j, hj⟩ := exists_mem_piecewiseRegime (Set.Ici 0) b (show t ∈ Set.Ici 0 from ht)
  obtain ⟨j', hj'⟩ := exists_mem_piecewiseRegime (Set.Ici 0) b (show t' ∈ Set.Ici 0 from ht')
  exact ⟨j, j', sub_mem_piecewiseRegime_of_le_dist b j hj hτt fun i ↦ (hdist i).1,
    sub_mem_piecewiseRegime_of_le_dist b j' hj' hτt' fun i ↦ (hdist i).2⟩

/-- For a locally jointly-stationary process on $[0, \infty)$, whenever $t$ and $t'$ stay at
distance at least $\tau$ from $0$ and all break points $b_i$, shifting both indices backward by
$k \le \tau$ preserves $\mathrm{Cov}_\mu(X_{t - k}, X_{t' - k}) = \mathrm{Cov}_\mu(X_t, X_{t'})$. -/
theorem IsLocallyJointlyStationary.cov_sub_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {n : ℕ} {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} {τ : ℕ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    ∀ k : Fin (τ + 1), cov[X (t - (k : ℤ)), X (t' - (k : ℤ)); μ] = cov[X t, X t'; μ] := by
  obtain ⟨j, j', hj, hj'⟩ := exists_regimes_for_windows b ht ht' hτt hτt' hdist
  intro k
  have hcov := (hX.2 j j').2.2.2.2 (t - (k : ℤ)) (t' - (k : ℤ)) (k : ℤ)
    (hj k) (by simpa using hj 0) (hj' k) (by simpa using hj' 0)
  simpa only [sub_add_cancel] using hcov.symm

/-- **Unbiasedness of the oracle windowed autocovariance.** Under local joint stationarity on
$[0, \infty)$ and a finite measure $\mu$, away from $0$ and break points by at least $\tau$,
$\mathbb{E}_\mu[\mathrm{oracleWindowedAutocov}(X, \mu, \tau, t, t')] = \mathrm{Cov}_\mu(X_t,
X_{t'})$. -/
theorem IsLocallyJointlyStationary.integral_oracleWindowedAutocov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} {τ : ℕ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    ∫ ω, oracleWindowedAutocov X μ τ t t' ω ∂μ = cov[X t, X t'; μ] := by
  obtain ⟨j, j', hj, hj'⟩ := exists_regimes_for_windows b ht ht' hτt hτt' hdist
  have hLJS := hX.2 j j'
  have hint_prod : ∀ k : Fin (τ + 1), Integrable
      (fun ω ↦ (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
        (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ)) μ := fun k ↦
    ((hLJS.1 _ (hj k)).sub (memLp_const _)).integrable_mul
      ((hLJS.2.1 _ (hj' k)).sub (memLp_const _))
  simp_rw [oracleWindowedAutocov_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ ↦ hint_prod k)]
  have hterm : ∀ k : Fin (τ + 1),
      (∫ ω, (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
        (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ) ∂μ) = cov[X t, X t'; μ] :=
    fun k ↦ hX.cov_sub_eq ht ht' hτt hτt' hdist k
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  have hm : (τ : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]

private lemma window_centered_sum_eq {τ : ℕ} (u v : Fin (τ + 1) → ℝ) (u₀ v₀ : ℝ) :
    ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1),
        (u k - ((τ : ℝ) + 1)⁻¹ * ∑ i : Fin (τ + 1), u i) *
          (v k - ((τ : ℝ) + 1)⁻¹ * ∑ i : Fin (τ + 1), v i) =
      (((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1), (u k - u₀) * (v k - v₀)) -
        (((τ : ℝ) + 1)⁻¹ * ∑ i : Fin (τ + 1), u i - u₀) *
          (((τ : ℝ) + 1)⁻¹ * ∑ i : Fin (τ + 1), v i - v₀) := by
  let m : ℝ := (τ : ℝ) + 1
  have hm : m ≠ 0 := by positivity
  let uBar : ℝ := m⁻¹ * ∑ i : Fin (τ + 1), u i
  let vBar : ℝ := m⁻¹ * ∑ i : Fin (τ + 1), v i
  have hsum_eq : ∀ (w : Fin (τ + 1) → ℝ) (w₀ : ℝ),
      ∑ k : Fin (τ + 1), (w k - w₀) = m * (m⁻¹ * ∑ i : Fin (τ + 1), w i - w₀) := fun w w₀ ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change ∑ k, w k - m * w₀ = m * (m⁻¹ * ∑ i, w i - w₀); field_simp [hm]
  have hexpand : ∑ k : Fin (τ + 1), (u k - uBar) * (v k - vBar) =
      (∑ k : Fin (τ + 1), (u k - u₀) * (v k - v₀)) - m * (uBar - u₀) * (vBar - v₀) := by
    simp_rw [show ∀ k, (u k - uBar) * (v k - vBar) = (u k - u₀) * (v k - v₀) -
        (u k - u₀) * (vBar - v₀) - (uBar - u₀) * (v k - v₀) + (uBar - u₀) * (vBar - v₀)
        from fun k ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, hsum_eq u u₀, hsum_eq v v₀]
    change (∑ k, (u k - u₀) * (v k - v₀)) - m * (uBar - u₀) * (vBar - v₀) -
      (uBar - u₀) * (m * (vBar - v₀)) + m * (uBar - u₀) * (vBar - v₀) = _; ring
  change m⁻¹ * ∑ k, (u k - uBar) * (v k - vBar) =
    (m⁻¹ * ∑ k, (u k - u₀) * (v k - v₀)) - (uBar - u₀) * (vBar - v₀)
  rw [hexpand]; field_simp [hm]

private lemma memLp_windowMean_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℤ → Ω → ℝ} {t : ℤ} {τ : ℕ} (hX : ∀ k : Fin (τ + 1), MemLp (X (t - (k : ℤ))) 2 μ) :
    MemLp (fun ω ↦ windowMean (fun s ↦ X s ω) τ t) 2 μ :=
  (memLp_finsetSum Finset.univ fun k _ ↦ hX k).const_smul (((τ : ℝ) + 1)⁻¹)

private lemma integral_windowMean_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℤ → Ω → ℝ} {t : ℤ} {τ : ℕ}
    (hint : ∀ k : Fin (τ + 1), Integrable (X (t - (k : ℤ))) μ)
    (hmean : ∀ k : Fin (τ + 1), ∫ ω, X (t - (k : ℤ)) ω ∂μ = ∫ ω, X t ω ∂μ) :
    ∫ ω, windowMean (fun s ↦ X s ω) τ t ∂μ = ∫ ω, X t ω ∂μ := by
  simp only [windowMean_apply, timeWindow_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ ↦ hint k)]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  have hm : (τ : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]

/-- **Exact finite-sample expectation and mean-centering bias of `windowedCrossCovNormalized`.**
Under local joint stationarity on $[0, \infty)$ and a finite measure $\mu$, away from $0$ and
break points by at least $\tau$, the expectation of `windowedCrossCovNormalized` equals
$\mathrm{Cov}_\mu(X_t, X_{t'}) - \mathrm{Cov}_\mu(\bar{X}_{t, \tau}, \bar{X}_{t', \tau})$. -/
theorem IsLocallyJointlyStationary.integral_windowedCrossCovNormalized
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} {τ : ℕ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    ∫ ω, windowedCrossCovNormalized (fun s ↦ X s ω) (fun s ↦ X s ω) τ t t' ∂μ =
      cov[X t, X t'; μ] -
        cov[fun ω ↦ windowMean (fun s ↦ X s ω) τ t,
            fun ω ↦ windowMean (fun s ↦ X s ω) τ t'; μ] := by
  obtain ⟨j, j', hj, hj'⟩ := exists_regimes_for_windows b ht ht' hτt hτt' hdist
  have hLJS := hX.2 j j'
  have hmean_t : ∀ k : Fin (τ + 1), ∫ ω, X (t - (k : ℤ)) ω ∂μ = ∫ ω, X t ω ∂μ :=
    fun k ↦ hLJS.2.2.1 _ (hj k) t (by simpa using hj 0)
  have hmean_t' : ∀ k : Fin (τ + 1), ∫ ω, X (t' - (k : ℤ)) ω ∂μ = ∫ ω, X t' ω ∂μ :=
    fun k ↦ hLJS.2.2.2.1 _ (hj' k) t' (by simpa using hj' 0)
  let Ubar : Ω → ℝ := fun ω ↦ windowMean (fun s ↦ X s ω) τ t
  let Vbar : Ω → ℝ := fun ω ↦ windowMean (fun s ↦ X s ω) τ t'
  have hUbar_int : ∫ ω, Ubar ω ∂μ = ∫ ω, X t ω ∂μ :=
    integral_windowMean_eq (fun k ↦ (hLJS.1 _ (hj k)).integrable one_le_two) hmean_t
  have hVbar_int : ∫ ω, Vbar ω ∂μ = ∫ ω, X t' ω ∂μ :=
    integral_windowMean_eq (fun k ↦ (hLJS.2.1 _ (hj' k)).integrable one_le_two) hmean_t'
  have hpt : ∀ ω : Ω, windowedCrossCovNormalized (fun s ↦ X s ω) (fun s ↦ X s ω) τ t t' =
      oracleWindowedAutocov X μ τ t t' ω -
        (Ubar ω - ∫ ω', Ubar ω' ∂μ) * (Vbar ω - ∫ ω', Vbar ω' ∂μ) := fun ω ↦ by
    rw [hUbar_int, hVbar_int]
    simp only [windowedCrossCovNormalized_apply, windowMean_apply, timeWindow_apply,
      oracleWindowedAutocov_apply, hmean_t, hmean_t']
    exact window_centered_sum_eq (fun k : Fin (τ + 1) ↦ X (t - (k : ℤ)) ω)
      (fun k : Fin (τ + 1) ↦ X (t' - (k : ℤ)) ω) (∫ ω', X t ω' ∂μ) (∫ ω', X t' ω' ∂μ)
  have hint_oracle : Integrable (oracleWindowedAutocov X μ τ t t') μ := by
    rw [oracleWindowedAutocov_def]
    exact (integrable_finsetSum Finset.univ fun k _ ↦
      ((hLJS.1 _ (hj k)).sub (memLp_const _)).integrable_mul
        ((hLJS.2.1 _ (hj' k)).sub (memLp_const _))).const_mul _
  have hint_bias :
      Integrable (fun ω ↦ (Ubar ω - ∫ ω', Ubar ω' ∂μ) * (Vbar ω - ∫ ω', Vbar ω' ∂μ)) μ :=
    ((memLp_windowMean_sub fun k ↦ hLJS.1 _ (hj k)).sub (memLp_const _)).integrable_mul
      ((memLp_windowMean_sub fun k ↦ hLJS.2.1 _ (hj' k)).sub (memLp_const _))
  simp_rw [hpt]
  rw [integral_sub hint_oracle hint_bias,
    hX.integral_oracleWindowedAutocov ht ht' hτt hτt' hdist]; rfl

/-- Even-reflection extension of $x : \mathbb{N} \to \mathbb{R}$ to $\mathbb{Z}$, $t \mapsto
x(|t|)$. -/
@[expose] def evenReflectExtension (x : ℕ → ℝ) (t : ℤ) : ℝ := x t.natAbs

/-- Definitional equality for `ProbabilityTheory.evenReflectExtension`. -/
lemma evenReflectExtension_def (x : ℕ → ℝ) : evenReflectExtension x = fun t : ℤ ↦ x t.natAbs := rfl

@[grind =]
lemma evenReflectExtension_apply (x : ℕ → ℝ) (t : ℤ) :
    evenReflectExtension x t = x t.natAbs := rfl

/-- Reflection symmetry `evenReflectExtension x (-t) = evenReflectExtension x t`. -/
@[simp, grind =]
lemma evenReflectExtension_neg (x : ℕ → ℝ) (t : ℤ) :
    evenReflectExtension x (-t) = evenReflectExtension x t := by
  simp only [evenReflectExtension_apply, Int.natAbs_neg]

/-- Evaluation of `evenReflectExtension x` at `(n : ℤ)` recovers `x n`. -/
@[simp, grind =]
lemma evenReflectExtension_natCast (x : ℕ → ℝ) (n : ℕ) : evenReflectExtension x (n : ℤ) = x n := by
  simp only [evenReflectExtension_apply, Int.natAbs_natCast]

/-- Backward first-difference operator $(\Delta x)_t = x_t - x_{t - 1}$ on $x : \mathbb{Z} \to
\mathbb{R}$. -/
@[expose] noncomputable def firstDifference (x : ℤ → ℝ) (t : ℤ) : ℝ := x t - x (t - 1)

/-- Definitional equality for `ProbabilityTheory.firstDifference`. -/
lemma firstDifference_def (x : ℤ → ℝ) : firstDifference x = fun t ↦ x t - x (t - 1) := rfl

@[simp, grind =]
lemma firstDifference_apply (x : ℤ → ℝ) (t : ℤ) : firstDifference x t = x t - x (t - 1) := rfl

end SlidingWindows

/-! ### AR(1) autocovariance decay and nontrivial structural-break witness -/

section AR1AndWitnesses

private lemma covariance_congr_left {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {U₁ U₂ V : Ω → ℝ} (hU : U₁ =ᵐ[μ] U₂) : cov[U₁, V; μ] = cov[U₂, V; μ] := by
  simp only [covariance, integral_congr_ae hU]
  refine integral_congr_ae ?_; filter_upwards [hU] with ω hω; rw [hω]

private lemma arOne_innovation_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X ε : ℤ → Ω → ℝ} {φ : ℝ} (hL2 : ∀ t : ℤ, MemLp (X t) 2 μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ * X (t - 1) ω + ε t ω) (t : ℤ) :
    MemLp (ε t) 2 μ := by
  have hsub : (fun ω ↦ X t ω - φ * X (t - 1) ω) =ᵐ[μ] ε t := by
    filter_upwards [har t] with ω hω; linarith
  exact ((hL2 t).sub ((hL2 (t - 1)).const_mul φ)).ae_eq hsub

private lemma arOne_cov_add_nat_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X ε : ℤ → Ω → ℝ} (φ : ℝ) (hL2 : ∀ t : ℤ, MemLp (X t) 2 μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ * X (t - 1) ω + ε t ω)
    (hcov : ∀ t s : ℤ, s < t → cov[ε t, X s; μ] = 0)
    (t : ℤ) (h : ℕ) : cov[X (t + (h : ℤ)), X t; μ] = φ ^ h * Var[X t; μ] := by
  induction h with
  | zero => simpa using covariance_self (hL2 t).aemeasurable
  | succ h ih =>
    let u : ℤ := t + (h : ℤ)
    rw [show t + ((h + 1 : ℕ) : ℤ) = u + 1 by omega, covariance_congr_left (har (u + 1)),
      show (u + 1) - 1 = u by omega]
    have hadd : (fun ω ↦ φ * X u ω + ε (u + 1) ω) = (fun ω ↦ φ * X u ω) + ε (u + 1) := rfl
    rw [hadd, covariance_add_left ((hL2 u).const_mul φ) (arOne_innovation_memLp hL2 har (u + 1))
      (hL2 t), covariance_const_mul_left, hcov (u + 1) t (by omega), add_zero, ih, pow_succ']
    ring

/-- **Yule--Walker covariance decay for `AR(1)` processes.** For an $L^2(\mu)$ process satisfying
$X_t = \varphi X_{t - 1} + \varepsilon_t$ $\mu$-almost surely with integrable centered innovations
orthogonal to past states ($\mathrm{Cov}_\mu(\varepsilon_t, X_s) = 0$ for $s < t$),
$\mathrm{Cov}_\mu(X_{t + h}, X_t) = \varphi^h \mathrm{Var}_\mu(X_t)$ for all $t \in \mathbb{Z}$
and $h \in \mathbb{N}$. -/
theorem arOne_cov_add_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X ε : ℤ → Ω → ℝ} (φ : ℝ) (hL2 : ∀ t : ℤ, MemLp (X t) 2 μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ * X (t - 1) ω + ε t ω)
    (hε_int : ∀ t : ℤ, Integrable (ε t) μ) (hε_mean : ∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0)
    (hcov : ∀ t s : ℤ, s < t → cov[ε t, X s; μ] = 0) (t : ℤ) (h : ℕ) :
    cov[X (t + (h : ℤ)), X t; μ] = φ ^ h * Var[X t; μ] := by
  induction h with
  | zero => simpa using covariance_self (hL2 t).aemeasurable
  | succ h ih =>
    let u : ℤ := t + (h : ℤ)
    have hmean_step : ∫ ω, X (u + 1) ω ∂μ = φ * ∫ ω, X u ω ∂μ := by
      rw [integral_congr_ae (har (u + 1)), show (u + 1) - 1 = u by omega, integral_add
        (((hL2 u).const_mul φ).integrable one_le_two) (hε_int (u + 1)),
        integral_const_mul, hε_mean (u + 1), add_zero]
    have hYt : MemLp (fun ω ↦ X t ω - ∫ ω', X t ω' ∂μ) 2 μ := (hL2 t).sub (memLp_const _)
    have hintA : Integrable (fun ω ↦ (X u ω - ∫ ω', X u ω' ∂μ) *
        (X t ω - ∫ ω', X t ω' ∂μ)) μ := ((hL2 u).sub (memLp_const _)).integrable_mul hYt
    have hintB : Integrable (fun ω ↦ (ε (u + 1) ω - ∫ ω', ε (u + 1) ω' ∂μ) *
        (X t ω - ∫ ω', X t ω' ∂μ)) μ :=
      ((arOne_innovation_memLp hL2 har (u + 1)).sub (memLp_const _)).integrable_mul hYt
    have hae : (fun ω ↦ (X (u + 1) ω - ∫ ω', X (u + 1) ω' ∂μ) * (X t ω - ∫ ω', X t ω' ∂μ)) =ᵐ[μ]
        fun ω ↦ φ * ((X u ω - ∫ ω', X u ω' ∂μ) * (X t ω - ∫ ω', X t ω' ∂μ)) +
          (ε (u + 1) ω - ∫ ω', ε (u + 1) ω' ∂μ) * (X t ω - ∫ ω', X t ω' ∂μ) := by
      filter_upwards [har (u + 1)] with ω hω
      rw [hmean_step, hε_mean (u + 1), hω, show (u + 1) - 1 = u by omega]; ring
    have hcov_step : cov[X (u + 1), X t; μ] = φ * cov[X u, X t; μ] + cov[ε (u + 1), X t; μ] := by
      simp only [covariance]; rw [integral_congr_ae hae, integral_add (hintA.const_mul φ) hintB,
        integral_const_mul]
    rw [show t + ((h + 1 : ℕ) : ℤ) = u + 1 by omega, hcov_step, hcov (u + 1) t (by omega),
      add_zero, ih, pow_succ']; ring

/-- **Stationary `AR(1)` marginal variance.** If $X$ is weakly stationary on a finite measure space
with $X_t = \varphi X_{t - 1} + \varepsilon_t$ $\mu$-almost surely, $|\varphi| < 1$, and
$\mathrm{Cov}_\mu(\varepsilon_t, X_s) = 0$ for $s < t$, then
$\mathrm{Var}_\mu(X_t) = \mathrm{Var}_\mu(\varepsilon_t) / (1 - \varphi^2)$. -/
theorem arOne_variance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X ε : ℤ → Ω → ℝ} {φ : ℝ} (hX : IsWeaklyStationary X μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ * X (t - 1) ω + ε t ω)
    (hcov : ∀ t s : ℤ, s < t → cov[ε t, X s; μ] = 0) (hφ : |φ| < 1) (t : ℤ) :
    Var[X t; μ] = Var[ε t; μ] / (1 - φ ^ 2) := by
  have hvar : Var[X t; μ] = Var[fun ω ↦ φ * X (t - 1) ω + ε t ω; μ] :=
    variance_congr (har t)
  rw [variance_fun_add ((hX.memLp (t - 1)).const_mul φ) (arOne_innovation_memLp hX.memLp har t),
    variance_const_mul, covariance_const_mul_left, covariance_comm (X (t - 1)) (ε t),
    hcov t (t - 1) (by omega), mul_zero, mul_zero, add_zero] at hvar
  have hstat : Var[X (t - 1); μ] = Var[X t; μ] := by
    rw [← hX.autocovariance_zero_eq_variance (t - 1), hX.autocovariance_zero_eq_variance t]
  rw [hstat] at hvar
  obtain ⟨h1, h2⟩ := abs_lt.mp hφ
  have hφ_sq : φ ^ 2 < 1 := by nlinarith
  have hden : 1 - φ ^ 2 ≠ 0 := by linarith
  field_simp [hden]; linarith

/-- **Stationary `AR(1)` two-sided autocovariance formula.** Under weak stationarity with
$|\varphi| < 1$, $\gamma_X(h) = \varphi^{|h|} \mathrm{Var}_\mu(\varepsilon_0) / (1 - \varphi^2)$
for all $h \in \mathbb{Z}$. -/
theorem arOne_autocovariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X ε : ℤ → Ω → ℝ} {φ : ℝ} (hX : IsWeaklyStationary X μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ * X (t - 1) ω + ε t ω)
    (hcov : ∀ t s : ℤ, s < t → cov[ε t, X s; μ] = 0) (hφ : |φ| < 1) (h : ℤ) :
    autocovariance X μ h = φ ^ h.natAbs * (Var[ε 0; μ] / (1 - φ ^ 2)) := by
  have hpos : ∀ k : ℕ, autocovariance X μ (k : ℤ) =
      φ ^ k * (Var[ε 0; μ] / (1 - φ ^ 2)) := fun k ↦ by
    rw [autocovariance_apply, ← zero_add (k : ℤ),
      arOne_cov_add_nat_aux φ hX.memLp har hcov 0 k, arOne_variance_eq hX har hcov hφ 0]
  rcases Int.natAbs_eq h with hk | hk
  · conv_lhs => rw [hk]; exact hpos h.natAbs
  · conv_lhs => rw [hk]; rw [hX.autocovariance_neg, hpos h.natAbs]

/-- **Nontrivial Rademacher structural-break witness.** On $(\mathbb{Z} \to \mathrm{Bool},
\bigotimes_{\mathbb{Z}} \mu_{1/2})$, for any $\alpha \in \mathbb{R}$, $\delta \ne 0$, and
$T_B \ge 0$, `structuralBreakProcess α δ TB rademacherCoordProcess` is locally jointly-stationary
on $[0, \infty)$ with break $b_0 = T_B + 1 > 0$, fails global weak stationarity, has unbiased
`oracleWindowedAutocov` ($\mathbb{E} = 1$), and has exact bias $-1 / (\tau + 1)$ for
`windowedCrossCovNormalized` at $t = t'$ away from $0$ and $T_B + 1$. -/
theorem structuralBreak_rademacher_witness (α δ : ℝ) (hδ : δ ≠ 0) (TB : ℤ) (hTB : 0 ≤ TB) :
    Nontrivial (ℤ → Bool) ∧
      IsProbabilityMeasure (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) ∧
      0 < (fun _ : Fin 1 ↦ TB + 1) 0 ∧
      IsLocallyJointlyStationary (structuralBreakProcess α δ TB rademacherCoordProcess)
        (Measure.infinitePi (Function.const ℤ fairCoinMeasure))
        (Set.Ici 0) (fun _ : Fin 1 ↦ TB + 1) ∧
      ¬ IsWeaklyStationary (structuralBreakProcess α δ TB rademacherCoordProcess)
        (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) ∧
      ∀ (τ : ℕ) (t : ℤ), (τ : ℤ) ≤ t → (τ : ℤ) ≤ |t - (TB + 1)| →
        cov[structuralBreakProcess α δ TB rademacherCoordProcess t,
            structuralBreakProcess α δ TB rademacherCoordProcess t;
            Measure.infinitePi (Function.const ℤ fairCoinMeasure)] = 1 ∧
          ∫ ω, oracleWindowedAutocov (structuralBreakProcess α δ TB rademacherCoordProcess)
            (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) τ t t ω
            ∂Measure.infinitePi (Function.const ℤ fairCoinMeasure) = 1 ∧
          ∫ ω, windowedCrossCovNormalized
            (fun s ↦ structuralBreakProcess α δ TB rademacherCoordProcess s ω)
            (fun s ↦ structuralBreakProcess α δ TB rademacherCoordProcess s ω) τ t t
            ∂Measure.infinitePi (Function.const ℤ fairCoinMeasure) -
            cov[structuralBreakProcess α δ TB rademacherCoordProcess t,
                structuralBreakProcess α δ TB rademacherCoordProcess t;
                Measure.infinitePi (Function.const ℤ fairCoinMeasure)] = -1 / ((τ : ℝ) + 1) := by
  let μ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let X := structuralBreakProcess α δ TB rademacherCoordProcess
  have hε := isWhiteNoise_rademacherCoordProcess
  have hLJS := isLocallyJointlyStationary_structuralBreakProcess α δ TB hε.isWeaklyStationary
    (Set.Ici 0)
  have hnot := not_isWeaklyStationary_structuralBreakProcess α δ TB hδ hε.memLp
    (fun t ↦ by rw [hε.integral_eq_zero t, hε.integral_eq_zero 0])
  refine ⟨inferInstance, inferInstance, by simp only; omega, hLJS, hnot, fun τ t hτt hdist ↦ ?_⟩
  have hcov_one : cov[X t, X t; μ] = 1 := by
    rw [show X t = fun ω ↦ (α + δ * structuralBreakIndicator TB t) +
        rademacherCoordProcess t ω from rfl,
      covariance_const_add_left ((hε.memLp t).integrable one_le_two) _,
      covariance_const_add_right ((hε.memLp t).integrable one_le_two) _,
      covariance_self (hε.memLp t).aemeasurable, hε.variance_eq t]
  refine ⟨hcov_one, ?_, ?_⟩
  · rw [hLJS.integral_oracleWindowedAutocov (by omega) (by omega) hτt hτt
      (fun _ ↦ ⟨hdist, hdist⟩), hcov_one]
  · rw [hLJS.integral_windowedCrossCovNormalized (by omega) (by omega) hτt hτt
      (fun _ ↦ ⟨hdist, hdist⟩), show ∀ u v : ℝ, (u - v) - u = -v from fun _ _ ↦ by ring]
    let C := ((τ : ℝ) + 1)⁻¹ *
      ∑ k : Fin (τ + 1), (α + δ * structuralBreakIndicator TB (t - (k : ℤ)))
    let Z : (ℤ → Bool) → ℝ :=
      fun ω ↦ ((τ : ℝ) + 1)⁻¹ * ∑ k : Fin (τ + 1), rademacherCoordProcess (t - (k : ℤ)) ω
    have hZ_L2 : MemLp Z 2 μ := memLp_windowMean_sub fun k ↦ hε.memLp (t - (k : ℤ))
    have hmean_eq : (fun ω ↦ windowMean (fun s ↦ X s ω) τ t) = fun ω ↦ C + Z ω := by
      ext ω; simp only [windowMean_apply, timeWindow_apply, X, structuralBreakProcess_apply, C, Z]
      rw [Finset.sum_add_distrib, mul_add]
    rw [hmean_eq, covariance_const_add_left (hZ_L2.integrable one_le_two) C,
      covariance_const_add_right (hZ_L2.integrable one_le_two) C,
      covariance_self hZ_L2.aemeasurable,
      show Z = fun ω ↦ ((τ : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (τ + 1), (1 : ℝ) * rademacherCoordProcess (t - (j : ℤ)) ω by
        ext ω; simp only [Z, one_mul]
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ rademacherCoordProcess (t - (j : ℤ)) ω) (τ + 1)],
      variance_const_mul, hε.variance_fun_sum_lag (fun _ ↦ (1 : ℝ)) (Finset.range (τ + 1)) t]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    have hm : (τ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]

end AR1AndWitnesses

end ProbabilityTheory
