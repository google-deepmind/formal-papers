/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.FirstOrder.Halpern

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Metric and Weighted-Metric Quasi-Fejér Monotonicity

Deterministic quasi-Fejér monotonicity in pseudometric, proper metric, and weighted real inner
product spaces (`Optimization.IsDistQuasiFejerMonotone` and
`Optimization.IsMetricQuasiFejerMonotone`), uniform boundedness and anchor-distance convergence via
Combettes–Vũ (2013) cluster-point convergence characterization in proper metric spaces, weak
Hilbert spaces, and finite-dimensional real inner product spaces, together with `[Nontrivial]`
positive and sharpness witnesses.

## Main declarations

- **Metric quasi-Fejér monotonicity (`Optimization`)**: `Optimization.IsDistQuasiFejerMonotone`,
  `Optimization.isDistQuasiFejerMonotone_def`, `Optimization.isDistQuasiFejerMonotone_iff`,
  `Optimization.IsDistQuasiFejerMonotone.mono`, `Optimization.IsDistQuasiFejerMonotone.shift`,
  `Optimization.isDistQuasiFejerMonotone_const`, `Optimization.isDistQuasiFejerMonotone_empty`,
  `Metric.IsFejerMonotone.isDistQuasiFejerMonotone`,
  `Optimization.IsDistQuasiFejerMonotone.of_exists_dist_step`,
  `Optimization.IsDistQuasiFejerMonotone.of_dist_step`.
- **Boundedness, anchor limits, & proper-metric cluster convergence (`Optimization`)**:
  `Optimization.IsDistQuasiFejerMonotone.isBounded_range`,
  `Optimization.IsDistQuasiFejerMonotone.existsUnique_tendsto_dist`,
  `Optimization.IsDistQuasiFejerMonotone.exists_tendsto_dist`,
  `Optimization.IsDistQuasiFejerMonotone.exists_mem_and_tendsto_of_forall_cluster`,
  `Optimization.IsDistQuasiFejerMonotone.exists_mem_and_tendsto_iff_forall_cluster`.
- **Weighted $M$-metric quasi-Fejér theory (`Optimization`)**:
  `Optimization.IsMetricQuasiFejerMonotone`, `Optimization.isMetricQuasiFejerMonotone_def`,
  `Optimization.isMetricQuasiFejerMonotone_iff`,
  `Optimization.isMetricQuasiFejerMonotone_id_iff`,
  `Optimization.IsMetricQuasiFejerMonotone.mono`, `Optimization.IsMetricQuasiFejerMonotone.shift`,
  `Optimization.isMetricQuasiFejerMonotone_const`,
  `Optimization.isMetricQuasiFejerMonotone_empty`,
  `Optimization.IsMetricQuasiFejerMonotone.of_exists_norm_step`,
  `Optimization.IsMetricQuasiFejerMonotone.of_norm_step`,
  `Optimization.IsMetricQuasiFejerMonotone.existsUnique_tendsto_metricNorm_sub`,
  `Optimization.IsMetricQuasiFejerMonotone.exists_tendsto_metricNorm_sub`,
  `Optimization.IsMetricQuasiFejerMonotone.isBounded_range`,
  `Optimization.IsMetricQuasiFejerMonotone.eq_of_tendsto_subseq_toWeakSpace`,
  `Optimization.IsMetricQuasiFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace`,
  `Optimization.IsMetricQuasiFejerMonotone.exists_mem_and_tendsto_toWeakSpace_iff`,
  `Optimization.IsMetricQuasiFejerMonotone.exists_mem_and_tendsto_of_forall_cluster`,
  `Optimization.IsMetricQuasiFejerMonotone.exists_mem_and_tendsto_iff_forall_cluster`.
- **Nontrivial positive & sharpness witnesses (`Optimization`)**:
  `Optimization.quasiFejerWitnessSeq`, `Optimization.quasiFejerWitnessSeq_def`,
  `Optimization.quasiFejerWitnessSeq_zero`, `Optimization.quasiFejerWitnessSeq_one`,
  `Optimization.quasiFejerWitnessSeq_add_two`,
  `Optimization.isMetricQuasiFejerMonotone_id_quasiFejerWitnessSeq`,
  `Optimization.isDistQuasiFejerMonotone_quasiFejerWitnessSeq`,
  `Optimization.tendsto_quasiFejerWitnessSeq_zero`,
  `Optimization.not_isFejerMonotone_quasiFejerWitnessSeq`,
  `Optimization.exists_isMetricQuasiFejerMonotone_not_isFejerMonotone`,
  `Optimization.isFejerMonotone_singleton_zero_neg_one_pow_smul`,
  `Optimization.isMetricQuasiFejerMonotone_neg_one_pow_smul`,
  `Optimization.tendsto_subseq_even_neg_one_pow_smul`,
  `Optimization.not_exists_tendsto_neg_one_pow_smul`,
  `Optimization.exists_isFejerMonotone_cluster_not_mem_and_not_tendsto`.

## References

* Yingxin Zhou, Stefano Cipolla, Phan Tu Vuong, *Anderson Accelerated Primal-Dual Hybrid
  Gradient for solving LP*, arXiv:2508.08062 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Optimization

section ScalarHelpers

private lemma summable_sq_of_nonneg_of_summable {δ : ℕ → ℝ}
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ) :
    Summable (fun k ↦ δ k ^ 2) := by
  have hδ_lim : Tendsto δ atTop (𝓝 0) := hδ_sum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδ_lim).2 1 zero_lt_one)
  refine (summable_nat_add_iff N).mp <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hδ_sum)
  have hle1 : δ (k + N) ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
  nlinarith [hδ_nn (k + N)]

private lemma exists_summable_sq_add_of_add_le (a : ℕ → ℝ) {δ : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hrec : ∀ k, a (k + 1) ≤ a k + δ k) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧ ∀ k, a (k + 1) ^ 2 ≤ a k ^ 2 + ε k := by
  have ha_sum : ∀ k, a k ≤ a 0 + ∑ j ∈ range k, δ j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; linarith [hrec k]
  set R : ℝ := a 0 + ∑' j, δ j
  have hR_nn : 0 ≤ R := add_nonneg (ha_nn 0) (tsum_nonneg hδ_nn)
  have ha_le : ∀ k, a k ≤ R := fun k ↦
    (ha_sum k).trans (add_le_add_right (hδ_sum.sum_le_tsum (range k) fun j _ ↦ hδ_nn j) (a 0))
  refine ⟨fun k ↦ 2 * R * δ k + δ k ^ 2, fun k ↦ ?_,
    (hδ_sum.mul_left (2 * R)).add (summable_sq_of_nonneg_of_summable hδ_nn hδ_sum), fun k ↦ ?_⟩
  · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_nn) (hδ_nn k)) (sq_nonneg _)
  · have hsq : a (k + 1) ^ 2 ≤ (a k + δ k) ^ 2 :=
      pow_le_pow_left₀ (ha_nn (k + 1)) (hrec k) 2
    have hmul : a k * δ k ≤ R * δ k := mul_le_mul_of_nonneg_right (ha_le k) (hδ_nn k)
    linarith [show (a k + δ k) ^ 2 = a k ^ 2 + 2 * (a k * δ k) + δ k ^ 2 by ring]

private lemma exists_nonneg_bound_of_sq_rec (a : ℕ → ℝ) {ε : ℕ → ℝ}
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hrec : ∀ k, a (k + 1) ^ 2 ≤ a k ^ 2 + ε k) :
    ∃ R ≥ 0, ∀ k, a k ≤ R := by
  obtain ⟨B, hB⟩ := robbins_siegmund_bddAbove (u := fun k ↦ a k ^ 2) (α := 0) (b := 0)
    (ε := ε) (sq_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hε_nn
    (fun k ↦ by simpa only [Pi.zero_apply, add_zero, one_mul, sub_zero] using hrec k)
    summable_zero hε_sum
  refine ⟨Real.sqrt (max 0 B), Real.sqrt_nonneg _, fun k ↦ ?_⟩
  have hsq : a k ^ 2 ≤ max 0 B := (hB (mem_range_self k)).trans (le_max_right 0 B)
  exact (le_abs_self (a k)).trans
    ((Real.sqrt_sq_eq_abs (a k)).symm.trans_le (Real.sqrt_le_sqrt hsq))

private lemma existsUnique_tendsto_of_sq_rec (a : ℕ → ℝ) {ε : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hrec : ∀ k, a (k + 1) ^ 2 ≤ a k ^ 2 + ε k) :
    ∃! l : ℝ, 0 ≤ l ∧ Tendsto a atTop (𝓝 l) := by
  obtain ⟨-, -, L, -, hL_lim⟩ := quasi_fejer_additive (u := fun k ↦ a k ^ 2) (b := 0)
    (ε := ε) (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hε_nn
    (fun k ↦ by simpa only [Pi.zero_apply, sub_zero] using hrec k) hε_sum
  have ha_lim : Tendsto a atTop (𝓝 (Real.sqrt L)) :=
    ((Real.continuous_sqrt.tendsto L).comp hL_lim).congr fun k ↦ Real.sqrt_sq (ha_nn k)
  exact ⟨Real.sqrt L, ⟨Real.sqrt_nonneg L, ha_lim⟩,
    fun l' ⟨_, hl'⟩ ↦ tendsto_nhds_unique hl' ha_lim⟩

end ScalarHelpers

/-! ### 1. Metric Quasi-Fejér Monotonicity -/

section MetricQuasiFejer

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `u : ℕ → X` in a pseudometric space is *quasi-Fejér monotone* with respect to
`C : Set X` if for every anchor `z ∈ C`, there exists a summable nonnegative sequence `ε : ℕ → ℝ`
such that `dist (u (k + 1)) z ^ 2 ≤ dist (u k) z ^ 2 + ε k` for all `k : ℕ`. -/
def IsDistQuasiFejerMonotone (C : Set X) (u : ℕ → X) : Prop :=
  ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, dist (u (k + 1)) z ^ 2 ≤ dist (u k) z ^ 2 + ε k

/-- Definitional equality unfolding `Optimization.IsDistQuasiFejerMonotone`. -/
lemma isDistQuasiFejerMonotone_def (C : Set X) (u : ℕ → X) :
    IsDistQuasiFejerMonotone C u =
      (∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, dist (u (k + 1)) z ^ 2 ≤ dist (u k) z ^ 2 + ε k) :=
  rfl

/-- Pointwise characterization of `Optimization.IsDistQuasiFejerMonotone`. -/
@[simp, grind =]
lemma isDistQuasiFejerMonotone_iff {C : Set X} {u : ℕ → X} :
    IsDistQuasiFejerMonotone C u ↔
      ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, dist (u (k + 1)) z ^ 2 ≤ dist (u k) z ^ 2 + ε k :=
  Iff.rfl

/-- Subset antitonicity of `IsDistQuasiFejerMonotone`: if `C' ⊆ C` and `u` is quasi-Fejér monotone
with respect to `C`, then `u` is quasi-Fejér monotone with respect to `C'`. -/
lemma IsDistQuasiFejerMonotone.mono {C C' : Set X} {u : ℕ → X} (hsub : C' ⊆ C)
    (hu : IsDistQuasiFejerMonotone C u) : IsDistQuasiFejerMonotone C' u :=
  fun z hz ↦ hu z (hsub hz)

/-- Index-shift invariance of `IsDistQuasiFejerMonotone`: every shifted tail `fun k ↦ u (k + m)` of
a quasi-Fejér monotone sequence remains quasi-Fejér monotone with respect to `C`. -/
lemma IsDistQuasiFejerMonotone.shift {C : Set X} {u : ℕ → X} (hu : IsDistQuasiFejerMonotone C u)
    (m : ℕ) : IsDistQuasiFejerMonotone C (fun k ↦ u (k + m)) := by
  intro z hz
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hu z hz
  refine ⟨fun k ↦ ε (k + m), fun k ↦ hε_nn (k + m), (summable_nat_add_iff m).mpr hε_sum, ?_⟩
  intro k
  simpa only [Nat.add_right_comm k 1 m] using hrec (k + m)

/-- Every constant sequence is quasi-Fejér monotone with respect to any target set `C`. -/
lemma isDistQuasiFejerMonotone_const (C : Set X) (a : X) :
    IsDistQuasiFejerMonotone C (fun _ ↦ a) :=
  fun _ _ ↦ ⟨0, fun _ ↦ le_rfl, summable_zero, fun _ ↦ by rw [Pi.zero_apply, add_zero]⟩

/-- Every sequence is quasi-Fejér monotone with respect to the empty target set. -/
lemma isDistQuasiFejerMonotone_empty (u : ℕ → X) :
    IsDistQuasiFejerMonotone (∅ : Set X) u := by
  simp only [isDistQuasiFejerMonotone_iff, mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

end MetricQuasiFejer

end Optimization

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Every Fejér monotone sequence in a pseudometric space is quasi-Fejér monotone (with `ε = 0`). -/
theorem IsFejerMonotone.isDistQuasiFejerMonotone {C : Set X} {u : ℕ → X}
    (hu : Metric.IsFejerMonotone C u) : Optimization.IsDistQuasiFejerMonotone C u := by
  intro z hz
  refine ⟨0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
  rw [Pi.zero_apply, add_zero]
  exact pow_le_pow_left₀ dist_nonneg (hu z hz k) 2

end Metric

namespace Optimization

section MetricQuasiFejer

variable {X : Type*} [PseudoMetricSpace X]

/-- Anchorwise first-order distance perturbation implies `IsDistQuasiFejerMonotone`: if for each
`z ∈ C` there exists nonnegative summable `δ` with `dist (u (k + 1)) z ≤ dist (u k) z + δ k`,
then `u` is quasi-Fejér monotone with respect to `C`. -/
theorem IsDistQuasiFejerMonotone.of_exists_dist_step {C : Set X} {u : ℕ → X}
    (hstep : ∀ z ∈ C, ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
      ∀ k, dist (u (k + 1)) z ≤ dist (u k) z + δ k) :
    IsDistQuasiFejerMonotone C u := by
  intro z hz
  obtain ⟨δ, hδ_nn, hδ_sum, hrec⟩ := hstep z hz
  exact exists_summable_sq_add_of_add_le (fun k ↦ dist (u k) z)
    (fun _ ↦ dist_nonneg) hδ_nn hδ_sum hrec

/-- Uniform first-order distance perturbation implies `IsDistQuasiFejerMonotone`. -/
theorem IsDistQuasiFejerMonotone.of_dist_step {C : Set X} {u : ℕ → X} {δ : ℕ → ℝ}
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hstep : ∀ z ∈ C, ∀ k, dist (u (k + 1)) z ≤ dist (u k) z + δ k) :
    IsDistQuasiFejerMonotone C u :=
  .of_exists_dist_step fun z hz ↦ ⟨δ, hδ_nn, hδ_sum, hstep z hz⟩

/-- If `u : ℕ → X` is quasi-Fejér monotone with respect to a nonempty set `C`, then `Set.range u`
is metrically bounded. -/
theorem IsDistQuasiFejerMonotone.isBounded_range {C : Set X} {u : ℕ → X}
    (hu : IsDistQuasiFejerMonotone C u) (hC : C.Nonempty) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hu z₀ hz₀
  obtain ⟨R, -, hR⟩ := exists_nonneg_bound_of_sq_rec (fun k ↦ dist (u k) z₀) hε_nn hε_sum hrec
  rw [Metric.isBounded_iff]
  refine ⟨2 * R, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  calc dist (u m) (u n) ≤ dist (u m) z₀ + dist z₀ (u n) := dist_triangle (u m) z₀ (u n)
    _ = dist (u m) z₀ + dist (u n) z₀ := by rw [dist_comm z₀ (u n)]
    _ ≤ R + R := add_le_add (hR m) (hR n)
    _ = 2 * R := by ring

/-- For every anchor `z ∈ C`, the distance sequence `fun k ↦ dist (u k) z` of a quasi-Fejér
monotone sequence `u` converges to a unique nonnegative real limit. -/
theorem IsDistQuasiFejerMonotone.existsUnique_tendsto_dist {C : Set X} {u : ℕ → X}
    (hu : IsDistQuasiFejerMonotone C u) {z : X} (hz : z ∈ C) :
    ∃! l : ℝ, 0 ≤ l ∧ Tendsto (fun k ↦ dist (u k) z) atTop (𝓝 l) := by
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hu z hz
  exact existsUnique_tendsto_of_sq_rec (fun k ↦ dist (u k) z)
    (fun _ ↦ dist_nonneg) hε_nn hε_sum hrec

/-- Existential form of anchor-distance convergence for a quasi-Fejér monotone sequence `u` and
`z ∈ C`. -/
theorem IsDistQuasiFejerMonotone.exists_tendsto_dist {C : Set X} {u : ℕ → X}
    (hu : IsDistQuasiFejerMonotone C u) {z : X} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun k ↦ dist (u k) z) atTop (𝓝 l) := by
  obtain ⟨l, ⟨hl0, hlim⟩, -⟩ := hu.existsUnique_tendsto_dist hz
  exact ⟨l, hl0, hlim⟩

end MetricQuasiFejer

/-! ### 2. Combettes–Vũ Cluster-Point Convergence in Proper Metric Spaces -/

section ProperMetricSpace

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Combettes–Vũ (2013) cluster-point convergence (sufficient direction)**: in a proper metric
space, if `u` is quasi-Fejér monotone with respect to a nonempty set `C` and every subsequential
limit point `z` of `u` belongs to `C`, then `u` converges to some `zStar ∈ C`. -/
theorem IsDistQuasiFejerMonotone.exists_mem_and_tendsto_of_forall_cluster {C : Set X} {u : ℕ → X}
    (hu : IsDistQuasiFejerMonotone C u) (hC : C.Nonempty)
    (hcluster : ∀ z : X, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)) → z ∈ C) :
    ∃ zStar ∈ C, Tendsto u atTop (𝓝 zStar) := by
  obtain ⟨zStar, -, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    tendsto_subseq_of_bounded (hu.isBounded_range hC) fun k ↦ mem_range_self k
  have hzStar_mem : zStar ∈ C := hcluster zStar ⟨φ₀, hφ₀_mono, hφ₀_lim⟩
  obtain ⟨l, -, hl_lim⟩ := hu.exists_tendsto_dist hzStar_mem
  have hsub_dist : Tendsto (fun k ↦ dist (u (φ₀ k)) zStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ₀_lim
  have hl_eq : l = 0 := tendsto_nhds_unique (hl_lim.comp hφ₀_mono.tendsto_atTop) hsub_dist
  exact ⟨zStar, hzStar_mem, tendsto_iff_dist_tendsto_zero.mpr (hl_eq ▸ hl_lim)⟩

/-- **Combettes–Vũ (2013) Theorem 3.3 in proper metric spaces**: if `u` is quasi-Fejér monotone
with respect to a nonempty set `C` in a proper metric space, then `u` converges to some `zStar ∈ C`
if and only if every subsequential limit point `z` of `u` lies in `C`. -/
theorem IsDistQuasiFejerMonotone.exists_mem_and_tendsto_iff_forall_cluster {C : Set X} {u : ℕ → X}
    (hu : IsDistQuasiFejerMonotone C u) (hC : C.Nonempty) :
    (∃ zStar ∈ C, Tendsto u atTop (𝓝 zStar)) ↔
      ∀ z : X, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)) → z ∈ C := by
  refine ⟨?_, hu.exists_mem_and_tendsto_of_forall_cluster hC⟩
  rintro ⟨zStar, hzStar, hu_lim⟩ z ⟨φ, hφ_mono, hφ_lim⟩
  have h_eq : z = zStar := tendsto_nhds_unique hφ_lim (hu_lim.comp hφ_mono.tendsto_atTop)
  exact h_eq ▸ hzStar

end ProperMetricSpace

/-! ### 3. Weighted $M$-Metric Quasi-Fejér Monotonicity -/

section WeightedMetricQuasiFejer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A sequence `u : ℕ → H` in a real inner product space is *$M$-metric quasi-Fejér monotone*
with respect to `C : Set H` if for every anchor `z ∈ C`, there exists a summable nonnegative
sequence `ε : ℕ → ℝ` such that `metricNorm M (u (k + 1) - z) ^ 2 ≤ metricNorm M (u k - z) ^ 2 + ε k`
for all `k : ℕ`. -/
def IsMetricQuasiFejerMonotone (M : H →L[ℝ] H) (C : Set H) (u : ℕ → H) : Prop :=
  ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, metricNorm M (u (k + 1) - z) ^ 2 ≤ metricNorm M (u k - z) ^ 2 + ε k

/-- Definitional equality unfolding `Optimization.IsMetricQuasiFejerMonotone`. -/
lemma isMetricQuasiFejerMonotone_def (M : H →L[ℝ] H) (C : Set H) (u : ℕ → H) :
    IsMetricQuasiFejerMonotone M C u =
      (∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, metricNorm M (u (k + 1) - z) ^ 2 ≤ metricNorm M (u k - z) ^ 2 + ε k) :=
  rfl

/-- Pointwise characterization of `Optimization.IsMetricQuasiFejerMonotone`. -/
@[simp, grind =]
lemma isMetricQuasiFejerMonotone_iff {M : H →L[ℝ] H} {C : Set H} {u : ℕ → H} :
    IsMetricQuasiFejerMonotone M C u ↔
      ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, metricNorm M (u (k + 1) - z) ^ 2 ≤ metricNorm M (u k - z) ^ 2 + ε k :=
  Iff.rfl

/-- At `M = ContinuousLinearMap.id ℝ H`, `IsMetricQuasiFejerMonotone` coincides with
`IsDistQuasiFejerMonotone`. -/
theorem isMetricQuasiFejerMonotone_id_iff {C : Set H} {u : ℕ → H} :
    IsMetricQuasiFejerMonotone (ContinuousLinearMap.id ℝ H) C u ↔
      IsDistQuasiFejerMonotone C u := by
  simp only [isMetricQuasiFejerMonotone_iff, isDistQuasiFejerMonotone_iff, metricNorm_id,
    dist_eq_norm]

/-- Subset antitonicity of `IsMetricQuasiFejerMonotone`: if `C' ⊆ C` and `u` is $M$-metric
quasi-Fejér monotone with respect to `C`, then `u` is $M$-metric quasi-Fejér monotone with respect
to `C'`. -/
lemma IsMetricQuasiFejerMonotone.mono {M : H →L[ℝ] H} {C C' : Set H} {u : ℕ → H}
    (hsub : C' ⊆ C) (hu : IsMetricQuasiFejerMonotone M C u) :
    IsMetricQuasiFejerMonotone M C' u :=
  fun z hz ↦ hu z (hsub hz)

/-- Index-shift invariance of `IsMetricQuasiFejerMonotone`. -/
lemma IsMetricQuasiFejerMonotone.shift {M : H →L[ℝ] H} {C : Set H} {u : ℕ → H}
    (hu : IsMetricQuasiFejerMonotone M C u) (m : ℕ) :
    IsMetricQuasiFejerMonotone M C (fun k ↦ u (k + m)) := by
  intro z hz
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hu z hz
  refine ⟨fun k ↦ ε (k + m), fun k ↦ hε_nn (k + m), (summable_nat_add_iff m).mpr hε_sum, ?_⟩
  intro k
  simpa only [Nat.add_right_comm k 1 m] using hrec (k + m)

/-- Every constant sequence is $M$-metric quasi-Fejér monotone with respect to any set `C`. -/
lemma isMetricQuasiFejerMonotone_const (M : H →L[ℝ] H) (C : Set H) (a : H) :
    IsMetricQuasiFejerMonotone M C (fun _ ↦ a) :=
  fun _ _ ↦ ⟨0, fun _ ↦ le_rfl, summable_zero, fun _ ↦ by rw [Pi.zero_apply, add_zero]⟩

/-- Every sequence is $M$-metric quasi-Fejér monotone with respect to the empty set. -/
lemma isMetricQuasiFejerMonotone_empty (M : H →L[ℝ] H) (u : ℕ → H) :
    IsMetricQuasiFejerMonotone M (∅ : Set H) u := by
  simp only [isMetricQuasiFejerMonotone_iff, mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true]

/-- Anchorwise first-order weighted-norm perturbation implies `IsMetricQuasiFejerMonotone`. -/
theorem IsMetricQuasiFejerMonotone.of_exists_norm_step {M : H →L[ℝ] H} {C : Set H}
    {u : ℕ → H}
    (hstep : ∀ z ∈ C, ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
      ∀ k, metricNorm M (u (k + 1) - z) ≤ metricNorm M (u k - z) + δ k) :
    IsMetricQuasiFejerMonotone M C u := by
  intro z hz
  obtain ⟨δ, hδ_nn, hδ_sum, hrec⟩ := hstep z hz
  exact exists_summable_sq_add_of_add_le (fun k ↦ metricNorm M (u k - z))
    (fun _ ↦ metricNorm_nonneg M _) hδ_nn hδ_sum hrec

/-- First-order weighted-norm perturbation implies `IsMetricQuasiFejerMonotone`: if `δ ≥ 0` is
summable and `metricNorm M (u (k + 1) - z) ≤ metricNorm M (u k - z) + δ k` for all `z ∈ C` and
`k : ℕ`, then `u` is $M$-metric quasi-Fejér monotone with respect to `C`. -/
theorem IsMetricQuasiFejerMonotone.of_norm_step {M : H →L[ℝ] H} {C : Set H} {u : ℕ → H}
    {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hstep : ∀ z ∈ C, ∀ k, metricNorm M (u (k + 1) - z) ≤ metricNorm M (u k - z) + δ k) :
    IsMetricQuasiFejerMonotone M C u :=
  .of_exists_norm_step fun z hz ↦ ⟨δ, hδ_nn, hδ_sum, hstep z hz⟩

/-- For every anchor `z ∈ C`, the weighted distance sequence `fun k ↦ metricNorm M (u k - z)` of
an $M$-metric quasi-Fejér monotone sequence converges to a unique nonnegative real limit. -/
theorem IsMetricQuasiFejerMonotone.existsUnique_tendsto_metricNorm_sub {M : H →L[ℝ] H}
    {C : Set H} {u : ℕ → H} (hu : IsMetricQuasiFejerMonotone M C u) {z : H} (hz : z ∈ C) :
    ∃! l : ℝ, 0 ≤ l ∧ Tendsto (fun k ↦ metricNorm M (u k - z)) atTop (𝓝 l) := by
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hu z hz
  exact existsUnique_tendsto_of_sq_rec (fun k ↦ metricNorm M (u k - z))
    (fun _ ↦ metricNorm_nonneg M _) hε_nn hε_sum hrec

/-- Existential form of weighted anchor-distance convergence for `IsMetricQuasiFejerMonotone`. -/
theorem IsMetricQuasiFejerMonotone.exists_tendsto_metricNorm_sub {M : H →L[ℝ] H}
    {C : Set H} {u : ℕ → H} (hu : IsMetricQuasiFejerMonotone M C u) {z : H} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun k ↦ metricNorm M (u k - z)) atTop (𝓝 l) := by
  obtain ⟨l, ⟨hl0, hlim⟩, -⟩ := hu.existsUnique_tendsto_metricNorm_sub hz
  exact ⟨l, hl0, hlim⟩

/-- Under a metric operator `M`, any sequence that is $M$-metric quasi-Fejér monotone with respect
to a nonempty set `C` has bounded range in the ambient norm. -/
theorem IsMetricQuasiFejerMonotone.isBounded_range {M : H →L[ℝ] H} {lMin lMax : ℝ}
    {C : Set H} {u : ℕ → H} (hu : IsMetricQuasiFejerMonotone M C u)
    (hM : IsMetricOperator M lMin lMax) (hC : C.Nonempty) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hu z₀ hz₀
  obtain ⟨R, -, hR⟩ := exists_nonneg_bound_of_sq_rec (fun k ↦ metricNorm M (u k - z₀))
    hε_nn hε_sum hrec
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R / Real.sqrt lMin + ‖z₀‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hnorm_sub : ‖u k - z₀‖ ≤ R / Real.sqrt lMin :=
    (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
      ((sqrt_lower_mul_norm_le_metricNorm hM (u k - z₀)).trans (hR k))
  have htri : ‖u k‖ ≤ ‖u k - z₀‖ + ‖z₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (u k - z₀) z₀
  linarith

/-- Uniqueness of weak subsequential cluster points in `C` for an $M$-metric quasi-Fejér monotone
sequence under a metric operator `M`. -/
theorem IsMetricQuasiFejerMonotone.eq_of_tendsto_subseq_toWeakSpace {M : H →L[ℝ] H}
    {lMin lMax : ℝ} {C : Set H} {u : ℕ → H} (hu : IsMetricQuasiFejerMonotone M C u)
    (hM : IsMetricOperator M lMin lMax) {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (u (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, -, hl₁⟩ := hu.exists_tendsto_metricNorm_sub hz₁
  obtain ⟨l₂, -, hl₂⟩ := hu.exists_tendsto_metricNorm_sub hz₂
  have hdiff : Tendsto (fun n ↦ metricNorm M (u n - z₁) ^ 2 - metricNorm M (u n - z₂) ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) :
      metricNorm M (w - z₁) ^ 2 - metricNorm M (w - z₂) ^ 2 =
        metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * ⟪M (z₁ - z₂), w⟫_ℝ := by
    rw [metricNorm_sub_sq hM w z₁, metricNorm_sub_sq hM w z₂]
    have hinner : ⟪w, M z₁⟫_ℝ - ⟪w, M z₂⟫_ℝ = ⟪M (z₁ - z₂), w⟫_ℝ := by
      rw [← inner_sub_right, ← map_sub, real_inner_comm]
    linarith
  have hφ_in : Tendsto (fun k ↦ ⟪M (z₁ - z₂), u (φ k)⟫_ℝ) atTop (𝓝 ⟪M (z₁ - z₂), z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (M (z₁ - z₂)))
  have hψ_in : Tendsto (fun k ↦ ⟪M (z₁ - z₂), u (ψ k)⟫_ℝ) atTop (𝓝 ⟪M (z₁ - z₂), z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (M (z₁ - z₂)))
  have hφ_rhs :
      Tendsto (fun k ↦ metricNorm M (u (φ k) - z₁) ^ 2 - metricNorm M (u (φ k) - z₂) ^ 2)
        atTop (𝓝 (metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * ⟪M (z₁ - z₂), z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (u (φ k))).symm
  have hψ_rhs :
      Tendsto (fun k ↦ metricNorm M (u (ψ k) - z₁) ^ 2 - metricNorm M (u (ψ k) - z₂) ^ 2)
        atTop (𝓝 (metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * ⟪M (z₁ - z₂), z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (u (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 =
      metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * ⟪M (z₁ - z₂), z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop) hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 =
      metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * ⟪M (z₁ - z₂), z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop) hψ_rhs
  have hzero : ⟪z₁ - z₂, M (z₁ - z₂)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_right]
    linarith
  have hle : lMin * ‖z₁ - z₂‖ ^ 2 ≤ 0 := (hM.lower_le (z₁ - z₂)).trans hzero.le
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hM.pos_lower) (sq_nonneg _))))

/-- **Combettes–Vũ (2013) Theorem 3.3 in complete Hilbert spaces (weak convergence)**: in a
complete real inner product space, if `u` is $M$-metric quasi-Fejér monotone with respect to a
nonempty set `C` under a metric operator `M`, and every weak subsequential cluster point of `u`
belongs to `C`, then `u` converges weakly to a unique point `zStar ∈ C`. -/
theorem IsMetricQuasiFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} {C : Set H} {u : ℕ → H}
    (hu : IsMetricQuasiFejerMonotone M C u) (hM : IsMetricOperator M lMin lMax)
    (hC : C.Nonempty)
    (hcluster : ∀ z : H, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H z))) → z ∈ C) :
    ∃! zStar : H, zStar ∈ C ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  have hbdd : Bornology.IsBounded (Set.range u) := hu.isBounded_range hM hC
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨zStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hzStar_mem : zStar ∈ C := hcluster zStar ⟨φ₀, hφ₀, hlim₀⟩
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ u (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ C := hcluster z ⟨_, hψ, hlim_z⟩
    have hz_eq : z = zStar :=
      hu.eq_of_tendsto_subseq_toWeakSpace hM hψ hφ₀ hz_mem hzStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨zStar, ⟨hzStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Bidirectional weak cluster-point characterization of Combettes–Vũ (2013) Theorem 3.3 in
complete real inner product spaces. -/
theorem IsMetricQuasiFejerMonotone.exists_mem_and_tendsto_toWeakSpace_iff [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} {C : Set H} {u : ℕ → H}
    (hu : IsMetricQuasiFejerMonotone M C u) (hM : IsMetricOperator M lMin lMax)
    (hC : C.Nonempty) :
    (∃ zStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H zStar))) ↔
      ∀ z : H, (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H z))) → z ∈ C := by
  constructor
  · rintro ⟨zStar, hzStar, hu_lim⟩ z ⟨φ, hφ_mono, hφ_lim⟩
    have h_eq : toWeakSpace ℝ H z = toWeakSpace ℝ H zStar :=
      tendsto_nhds_unique hφ_lim (hu_lim.comp hφ_mono.tendsto_atTop)
    exact ((toWeakSpace ℝ H).injective h_eq) ▸ hzStar
  · intro hcluster
    obtain ⟨zStar, hmem, -⟩ := hu.existsUnique_mem_and_tendsto_toWeakSpace hM hC hcluster
    exact ⟨zStar, hmem⟩

/-- **Combettes–Vũ (2013) cluster-point convergence in finite dimensions (sufficient direction)**:
in a finite-dimensional real inner product space, if `u` is $M$-metric quasi-Fejér monotone with
respect to a nonempty set `C` under a metric operator `M` and every subsequential limit point `z` of
`u` belongs to `C`, then `u` converges to some `zStar ∈ C`. -/
theorem IsMetricQuasiFejerMonotone.exists_mem_and_tendsto_of_forall_cluster
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ} {C : Set H} {u : ℕ → H}
    (hu : IsMetricQuasiFejerMonotone M C u) (hM : IsMetricOperator M lMin lMax)
    (hC : C.Nonempty)
    (hcluster : ∀ z : H, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)) → z ∈ C) :
    ∃ zStar ∈ C, Tendsto u atTop (𝓝 zStar) := by
  obtain ⟨zStar, -, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    tendsto_subseq_of_bounded (hu.isBounded_range hM hC) fun k ↦ mem_range_self k
  have hzStar_mem : zStar ∈ C := hcluster zStar ⟨φ₀, hφ₀_mono, hφ₀_lim⟩
  obtain ⟨l, -, hl_lim⟩ := hu.exists_tendsto_metricNorm_sub hzStar_mem
  have hsub_zero : Tendsto (fun k ↦ u (φ₀ k) - zStar) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hφ₀_lim.sub_const zStar
  have hsub_mnorm : Tendsto (fun k ↦ metricNorm M (u (φ₀ k) - zStar)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, metricNorm_zero] using
      ((continuous_metricNorm M).tendsto 0).comp hsub_zero
  have hl_eq : l = 0 := tendsto_nhds_unique (hl_lim.comp hφ₀_mono.tendsto_atTop) hsub_mnorm
  have hmnorm_zero : Tendsto (fun k ↦ metricNorm M (u k - zStar)) atTop (𝓝 0) := hl_eq ▸ hl_lim
  have hnorm_zero : Tendsto (fun k ↦ ‖u k - zStar‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ metricNorm M (u k - zStar) / Real.sqrt lMin)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · exact (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
        (sqrt_lower_mul_norm_le_metricNorm hM (u k - zStar))
    · simpa only [zero_div] using hmnorm_zero.div_const (Real.sqrt lMin)
  exact ⟨zStar, hzStar_mem, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero⟩

/-- **Combettes–Vũ (2013) Theorem 3.3 in finite-dimensional real inner product spaces**: under a
metric operator `M`, if `u` is $M$-metric quasi-Fejér monotone with respect to a nonempty set `C`,
then `u` converges to some `zStar ∈ C` if and only if every subsequential limit point `z` of `u`
lies in `C`. -/
theorem IsMetricQuasiFejerMonotone.exists_mem_and_tendsto_iff_forall_cluster
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ} {C : Set H} {u : ℕ → H}
    (hu : IsMetricQuasiFejerMonotone M C u) (hM : IsMetricOperator M lMin lMax)
    (hC : C.Nonempty) :
    (∃ zStar ∈ C, Tendsto u atTop (𝓝 zStar)) ↔
      ∀ z : H, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)) → z ∈ C := by
  refine ⟨?_, hu.exists_mem_and_tendsto_of_forall_cluster hM hC⟩
  rintro ⟨zStar, hzStar, hu_lim⟩ z ⟨φ, hφ_mono, hφ_lim⟩
  have h_eq : z = zStar := tendsto_nhds_unique hφ_lim (hu_lim.comp hφ_mono.tendsto_atTop)
  exact h_eq ▸ hzStar

end WeightedMetricQuasiFejer

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive separation sequence: `u 0 = v`, `u 1 = 2 • v`, and
`u (n + 2) = (2⁻¹ : ℝ) ^ n • v`. It moves away from `0` on the first step and then contracts
geometrically to `0`. -/
noncomputable def quasiFejerWitnessSeq (v : E) : ℕ → E
  | 0 => v
  | 1 => (2 : ℝ) • v
  | n + 2 => (2⁻¹ : ℝ) ^ n • v

/-- Definitional unfolding of `Optimization.quasiFejerWitnessSeq`. -/
lemma quasiFejerWitnessSeq_def (v : E) :
    ∀ k : ℕ, quasiFejerWitnessSeq v k =
      match k with
      | 0 => v
      | 1 => (2 : ℝ) • v
      | n + 2 => (2⁻¹ : ℝ) ^ n • v
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp, grind =]
lemma quasiFejerWitnessSeq_zero (v : E) : quasiFejerWitnessSeq v 0 = v := rfl

@[simp, grind =]
lemma quasiFejerWitnessSeq_one (v : E) : quasiFejerWitnessSeq v 1 = (2 : ℝ) • v := rfl

@[simp, grind =]
lemma quasiFejerWitnessSeq_add_two (v : E) (n : ℕ) :
    quasiFejerWitnessSeq v (n + 2) = (2⁻¹ : ℝ) ^ n • v := rfl

/-- In any real inner product space, `quasiFejerWitnessSeq v` is `id`-metric quasi-Fejér monotone
with respect to `{0}`. -/
theorem isMetricQuasiFejerMonotone_id_quasiFejerWitnessSeq (v : E) :
    IsMetricQuasiFejerMonotone (ContinuousLinearMap.id ℝ E) ({0} : Set E)
      (quasiFejerWitnessSeq v) := by
  rw [isMetricQuasiFejerMonotone_iff]
  rintro z (rfl : z = 0)
  refine ⟨fun k ↦ if k = 0 then 3 * ‖v‖ ^ 2 else 0,
    fun k ↦ by dsimp only; split_ifs <;> positivity,
    (hasSum_ite_eq 0 (3 * ‖v‖ ^ 2)).summable, fun k ↦ ?_⟩
  simp only [sub_zero, metricNorm_id]
  cases k with
  | zero =>
    rw [zero_add, quasiFejerWitnessSeq_zero, quasiFejerWitnessSeq_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), norm_smul, Real.norm_ofNat]
    linarith [sq_nonneg ‖v‖]
  | succ k =>
    cases k with
    | zero =>
      rw [show (0 + 1 : ℕ) = 1 from rfl,
        quasiFejerWitnessSeq_one, quasiFejerWitnessSeq_add_two,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
        add_zero, pow_zero, one_smul, norm_smul, Real.norm_ofNat]
      nlinarith [sq_nonneg ‖v‖]
    | succ n =>
      rw [show (n + 1 + 2 : ℕ) = (n + 1) + 2 from rfl,
        show (n + 1 + 1 : ℕ) = n + 2 from rfl,
        quasiFejerWitnessSeq_add_two, quasiFejerWitnessSeq_add_two,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        add_zero, norm_smul, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _),
        Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _)]
      have hpow : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg v)) 2

/-- In any real inner product space, `quasiFejerWitnessSeq v` is quasi-Fejér monotone with respect
to `{0}`. -/
theorem isDistQuasiFejerMonotone_quasiFejerWitnessSeq (v : E) :
    IsDistQuasiFejerMonotone ({0} : Set E) (quasiFejerWitnessSeq v) :=
  isMetricQuasiFejerMonotone_id_iff.mp (isMetricQuasiFejerMonotone_id_quasiFejerWitnessSeq v)

/-- For every `v : E`, `quasiFejerWitnessSeq v` converges strongly to `0`. -/
theorem tendsto_quasiFejerWitnessSeq_zero (v : E) :
    Tendsto (quasiFejerWitnessSeq v) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [quasiFejerWitnessSeq_add_two, zero_smul] using hpow.smul_const v

/-- When `v ≠ 0`, `quasiFejerWitnessSeq v` fails to be Fejér monotone with respect to `{0}` at
index `k = 0`. -/
theorem not_isFejerMonotone_quasiFejerWitnessSeq {v : E} (hv : v ≠ 0) :
    ¬ Metric.IsFejerMonotone ({0} : Set E) (quasiFejerWitnessSeq v) := by
  rw [Metric.isFejerMonotone_iff]
  intro h
  have h0 := h 0 (mem_singleton 0) 0
  simp only [zero_add, quasiFejerWitnessSeq_one, quasiFejerWitnessSeq_zero, dist_zero_right,
    norm_smul, Real.norm_ofNat] at h0
  linarith [norm_pos_iff.mpr hv]

variable (E) in
/-- Positive separation witness on `[Nontrivial E]`: there exists `u : ℕ → E` that is `id`-metric
quasi-Fejér monotone with respect to `{0}` and converges to `0 ∈ {0}`, yet is not Fejér monotone
with respect to `{0}`. -/
theorem exists_isMetricQuasiFejerMonotone_not_isFejerMonotone [Nontrivial E] :
    ∃ u : ℕ → E,
      IsMetricQuasiFejerMonotone (ContinuousLinearMap.id ℝ E) ({0} : Set E) u ∧
        Tendsto u atTop (𝓝 0) ∧ ¬ Metric.IsFejerMonotone ({0} : Set E) u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨quasiFejerWitnessSeq v, isMetricQuasiFejerMonotone_id_quasiFejerWitnessSeq v,
    tendsto_quasiFejerWitnessSeq_zero v, not_isFejerMonotone_quasiFejerWitnessSeq hv⟩

/-- The alternating sequence `n ↦ (-1 : ℝ) ^ n • v` is Fejér monotone with respect to `{0}`. -/
theorem isFejerMonotone_singleton_zero_neg_one_pow_smul (v : E) :
    Metric.IsFejerMonotone ({0} : Set E) (fun n : ℕ ↦ (-1 : ℝ) ^ n • v) := by
  rw [Metric.isFejerMonotone_iff]
  rintro z (rfl : z = 0) n
  simp only [dist_zero_right, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, le_rfl]

/-- For every continuous linear operator `M : E →L[ℝ] E`, the alternating sequence
`n ↦ (-1 : ℝ) ^ n • v` is $M$-metric quasi-Fejér monotone with respect to `{0}`. -/
theorem isMetricQuasiFejerMonotone_neg_one_pow_smul (M : E →L[ℝ] E) (v : E) :
    IsMetricQuasiFejerMonotone M ({0} : Set E) (fun n : ℕ ↦ (-1 : ℝ) ^ n • v) := by
  rw [isMetricQuasiFejerMonotone_iff]
  rintro z (rfl : z = 0)
  refine ⟨0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
  simp only [sub_zero, Pi.zero_apply, add_zero, metricNorm_smul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, le_rfl]

/-- The even subsequence `k ↦ 2 * k` of `n ↦ (-1 : ℝ) ^ n • v` converges constantly to `v`. -/
theorem tendsto_subseq_even_neg_one_pow_smul (v : E) :
    Tendsto ((fun n : ℕ ↦ (-1 : ℝ) ^ n • v) ∘ (fun k : ℕ ↦ 2 * k)) atTop (𝓝 v) := by
  have hconst : ((fun n : ℕ ↦ (-1 : ℝ) ^ n • v) ∘ (fun k : ℕ ↦ 2 * k)) = fun _ ↦ v := by
    ext k
    simp [pow_mul]
  rw [hconst]
  exact tendsto_const_nhds

/-- When `v ≠ 0`, the alternating sequence `n ↦ (-1 : ℝ) ^ n • v` does not converge. -/
theorem not_exists_tendsto_neg_one_pow_smul {v : E} (hv : v ≠ 0) :
    ¬ ∃ w : E, Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n • v) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  have h2_mono : StrictMono (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp only; omega
  have h1_mono : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp only; omega
  have heven : Tendsto ((fun n : ℕ ↦ (-1 : ℝ) ^ n • v) ∘ (fun k : ℕ ↦ 2 * k)) atTop (𝓝 v) :=
    tendsto_subseq_even_neg_one_pow_smul v
  have hodd :
      Tendsto ((fun n : ℕ ↦ (-1 : ℝ) ^ n • v) ∘ (fun k : ℕ ↦ 2 * k + 1)) atTop (𝓝 (-v)) := by
    have hconst :
        ((fun n : ℕ ↦ (-1 : ℝ) ^ n • v) ∘ (fun k : ℕ ↦ 2 * k + 1)) = fun _ ↦ -v := by
      ext k
      simp [pow_add, pow_mul]
    rw [hconst]
    exact tendsto_const_nhds
  have hw1 : w = v := tendsto_nhds_unique (hw.comp h2_mono.tendsto_atTop) heven
  have hw2 : w = -v := tendsto_nhds_unique (hw.comp h1_mono.tendsto_atTop) hodd
  have hneg : v = -v := hw1.symm.trans hw2
  have hv_zero : (2 : ℝ) • v = 0 := by
    calc (2 : ℝ) • v = v + v := two_smul ℝ v
      _ = v + -v := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel v
  exact hv ((smul_eq_zero.mp hv_zero).resolve_left two_ne_zero)

variable (E) in
/-- Sharpness of the cluster-point hypothesis on `[Nontrivial E]`: `n ↦ (-1 : ℝ) ^ n • v`
(`v ≠ 0`) is both Fejér monotone and `id`-metric quasi-Fejér monotone with respect to `{0}`, yet
admits a subsequential limit point outside `{0}` and fails to converge. -/
theorem exists_isFejerMonotone_cluster_not_mem_and_not_tendsto [Nontrivial E] :
    ∃ u : ℕ → E,
      Metric.IsFejerMonotone ({0} : Set E) u ∧
        IsMetricQuasiFejerMonotone (ContinuousLinearMap.id ℝ E) ({0} : Set E) u ∧
        (∃ z : E, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)) ∧
          z ∉ ({0} : Set E)) ∧
        ¬ ∃ w : E, Tendsto u atTop (𝓝 w) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun n : ℕ ↦ (-1 : ℝ) ^ n • v, isFejerMonotone_singleton_zero_neg_one_pow_smul v,
    isMetricQuasiFejerMonotone_neg_one_pow_smul (ContinuousLinearMap.id ℝ E) v,
    ⟨v, ⟨fun k : ℕ ↦ 2 * k, fun a b hab ↦ by dsimp only; omega,
      tendsto_subseq_even_neg_one_pow_smul v⟩,
      by simpa only [mem_singleton_iff] using hv⟩,
    not_exists_tendsto_neg_one_pow_smul hv⟩

end Witnesses

end Optimization
