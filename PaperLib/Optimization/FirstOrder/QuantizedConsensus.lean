/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.MaxMinFlooding
public import PaperLib.Optimization.Compression.MidTreadQuantizer
public import PaperLib.Optimization.FirstOrder.TokenSplitting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed-Network Quantized Consensus State, Conservation Laws, and Stopping Accuracy

This module formalizes the state transitions, conservation laws, round-boundary max-min flooding
synchronization, and stopping-criterion accuracy of deterministic mass-splitting finite-time
quantized average consensus (FTQAC) over directed communication networks under standard Lean axioms
inside `namespace Optimization`:

- **Protocol state and multi-round transitions**: `Optimization.FtqacGraphState`,
  `Optimization.ftqacGraphInit`, `Optimization.ftqacGraphStep`, `Optimization.ftqacGraphRound`, and
  `Optimization.ftqacGraphRun`, together with `_def` and `@[simp]` coordinate evaluation APIs.
- **Mass, weight, and flooding consensus invariants**:
  `Optimization.ftqacGraphRound_preserves`, `Optimization.ftqacGraphRun_sum_conservation`, and
  `Optimization.ftqacGraphRound_bounds_consensus` (exact conservation of coordinatewise integer mass
  `2 * ∑ i, ρ i r` and total weight `2 * Fintype.card V`, plus round-boundary synchronization of
  `upper` and `lower` stopping bounds).
- **Stopping-criterion consensus and Euclidean quantization accuracy**:
  `Optimization.ftqac_stop_accuracy` and
  `Optimization.ftqacGraphRun_stopping_consensus_and_accuracy`
  (whenever `upper i₀ r - lower i₀ r ≤ 1` holds at round `m + 1`, all nodes agree on the exact same
  quantized consensus vector within `[0, Δ]` below the quantized empirical average and within
  `2 * √|ι| * Δ` of the unquantized empirical average).

## Main declarations

- `Optimization.FtqacGraphState`, `Optimization.ftqacGraphInit`, `Optimization.ftqacGraphInit_def`,
  `Optimization.ftqacGraphStep`, `Optimization.ftqacGraphStep_def`,
  `Optimization.ftqacGraphRound`, `Optimization.ftqacGraphRound_zero`,
  `Optimization.ftqacGraphRound_succ`, `Optimization.ftqacGraphRun`,
  `Optimization.ftqacGraphRun_zero`, `Optimization.ftqacGraphRun_succ`
- `Optimization.sum_finset_range_ite_eq`, `Optimization.ftqacGraphRun_sum_conservation`,
  `Optimization.ftqacGraphRound_bounds_consensus`
- `Optimization.ftqac_stop_accuracy`, `Optimization.ftqacGraphRun_stopping_consensus_and_accuracy`
- `Optimization.ftqacGraphRun_directedThreeCycle_witness`

## References

* Ruochen Wu, Xu Du, Mohammadreza Doostmohammadian, Karl H. Johansson, Apostolos I. Rikos,
  *Distributed Optimization with Nesterov Momentum and Finite-Time Quantized Averaging over
  Directed Networks: Extended Version*, arXiv:2604.16906 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Optimization

section FtqacGraphProtocol

/-- Full network state of a deterministic mass-splitting quantized consensus protocol over vertex
set `V` and coordinate set `ι`. -/
@[ext]
structure FtqacGraphState (V ι : Type*) where
  /-- Integer mass vector at each node. -/
  y : V → ι → ℤ
  /-- Nonnegative integer token weight at each node. -/
  z : V → ℕ
  /-- Upper stopping bound vector at each node. -/
  upper : V → ι → ℤ
  /-- Lower stopping bound vector at each node. -/
  lower : V → ι → ℤ

/-- Initial FTQAC network state for integer quantized inputs `ρ : V → ι → ℤ`. -/
def ftqacGraphInit {V ι : Type*} (ρ : V → ι → ℤ) : FtqacGraphState V ι where
  y := fun i r ↦ 2 * ρ i r
  z := fun _ ↦ 2
  upper := ρ
  lower := ρ

/-- Defining formula for `Optimization.ftqacGraphInit`. -/
theorem ftqacGraphInit_def {V ι : Type*} (ρ : V → ι → ℤ) :
    ftqacGraphInit ρ =
      { y := fun i r ↦ 2 * ρ i r
        z := fun _ ↦ 2
        upper := ρ
        lower := ρ } := by
  rfl

/-- Initial mass coordinate `(ftqacGraphInit ρ).y i r = 2 * ρ i r`. -/
@[simp, grind =]
theorem ftqacGraphInit_y {V ι : Type*} (ρ : V → ι → ℤ) (i : V) (r : ι) :
    (ftqacGraphInit ρ).y i r = 2 * ρ i r := by
  rfl

/-- Initial token weight `(ftqacGraphInit ρ).z i = 2`. -/
@[simp, grind =]
theorem ftqacGraphInit_z {V ι : Type*} (ρ : V → ι → ℤ) (i : V) :
    (ftqacGraphInit ρ).z i = 2 := by
  rfl

/-- Initial upper stopping bound `(ftqacGraphInit ρ).upper i r = ρ i r`. -/
@[simp, grind =]
theorem ftqacGraphInit_upper {V ι : Type*} (ρ : V → ι → ℤ) (i : V) (r : ι) :
    (ftqacGraphInit ρ).upper i r = ρ i r := by
  rfl

/-- Initial lower stopping bound `(ftqacGraphInit ρ).lower i r = ρ i r`. -/
@[simp, grind =]
theorem ftqacGraphInit_lower {V ι : Type*} (ρ : V → ι → ℤ) (i : V) (r : ι) :
    (ftqacGraphInit ρ).lower i r = ρ i r := by
  rfl

/-- Double-sum routing conservation identity: summing routed values `f i k` grouped by recipient
`dest i k = j` over `j : V` recovers `∑ i : V, ∑ k ∈ Finset.range (n i), f i k`. -/
theorem sum_finset_range_ite_eq {V α : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid α]
    (n : V → ℕ) (dest : V → ℕ → V) (f : V → ℕ → α) :
    (∑ j : V, ∑ i : V, ∑ k ∈ Finset.range (n i), if dest i k = j then f i k else 0) =
      ∑ i : V, ∑ k ∈ Finset.range (n i), f i k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp

/-- One token-routing and max-min flooding step of FTQAC over digraph `G`. When `resetBounds` is
true, `upper` and `lower` are re-initialized to `⌈y_i / z_i⌉` and `⌊y_i / z_i⌋` prior to neighbor
max-min aggregation. -/
def ftqacGraphStep {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (dest : V → ℕ → V) : FtqacGraphState V ι :=
  let u₀ : V → ι → ℤ := fun i r ↦
    if resetBounds then -Int.fdiv (-s.y i r) (s.z i : ℤ) else s.upper i r
  let l₀ : V → ι → ℤ := fun i r ↦
    if resetBounds then Int.fdiv (s.y i r) (s.z i : ℤ) else s.lower i r
  { y := fun j r ↦
      (if 1 ≤ s.z j then balancedToken (s.y j r) (s.z j) (s.z j - 1) else s.y j r) +
        ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
          if dest i k = j then balancedToken (s.y i r) (s.z i) k else 0
    z := fun j ↦
      (if 1 ≤ s.z j then 1 else 0) +
        ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
          if dest i k = j then 1 else 0
    upper := fun j r ↦ G.maxFloodStep (fun i ↦ u₀ i r) j
    lower := fun j r ↦ G.minFloodStep (fun i ↦ l₀ i r) j }

/-- Defining formula for `Optimization.ftqacGraphStep`. -/
theorem ftqacGraphStep_def {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (dest : V → ℕ → V) :
    ftqacGraphStep G resetBounds s dest =
      { y := fun j r ↦
          (if 1 ≤ s.z j then balancedToken (s.y j r) (s.z j) (s.z j - 1) else s.y j r) +
            ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
              if dest i k = j then balancedToken (s.y i r) (s.z i) k else 0
        z := fun j ↦
          (if 1 ≤ s.z j then 1 else 0) +
            ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
              if dest i k = j then 1 else 0
        upper := fun j r ↦
          G.maxFloodStep (fun i ↦
            if resetBounds then -Int.fdiv (-s.y i r) (s.z i : ℤ) else s.upper i r) j
        lower := fun j r ↦
          G.minFloodStep (fun i ↦
            if resetBounds then Int.fdiv (s.y i r) (s.z i : ℤ) else s.lower i r) j } := by
  rfl

/-- Positive node weights `1 ≤ s.z j` are preserved by every `ftqacGraphStep` transition. -/
theorem one_le_ftqacGraphStep_z {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (dest : V → ℕ → V) {j : V} (hj : 1 ≤ s.z j) :
    1 ≤ (ftqacGraphStep G resetBounds s dest).z j := by
  rw [ftqacGraphStep_def]
  dsimp only
  split_ifs
  exact Nat.le_add_right 1 _

/-- Coordinatewise integer mass conservation across one `ftqacGraphStep` transition. -/
theorem ftqacGraphStep_sum_y {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (dest : V → ℕ → V) (r : ι) :
    ∑ j : V, (ftqacGraphStep G resetBounds s dest).y j r = ∑ i : V, s.y i r := by
  rw [ftqacGraphStep_def]
  dsimp only
  rw [Finset.sum_add_distrib,
    sum_finset_range_ite_eq (fun i ↦ s.z i - 1) dest (fun i k ↦ balancedToken (s.y i r) (s.z i) k),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · have hrange :
        ∑ k ∈ Finset.range (s.z i), balancedToken (s.y i r) (s.z i) k =
          (∑ k ∈ Finset.range (s.z i - 1), balancedToken (s.y i r) (s.z i) k) +
            balancedToken (s.y i r) (s.z i) (s.z i - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hi]
      rw [Finset.sum_range_succ]
    rw [add_comm, ← hrange]
    exact sum_range_balancedToken (s.y i r) hi
  · have hi0 : s.z i = 0 := by omega
    simp [hi0]

/-- Total token weight conservation across one `ftqacGraphStep` transition. -/
theorem ftqacGraphStep_sum_z {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (dest : V → ℕ → V) :
    ∑ j : V, (ftqacGraphStep G resetBounds s dest).z j = ∑ i : V, s.z i := by
  rw [ftqacGraphStep_def]
  dsimp only
  rw [Finset.sum_add_distrib,
    sum_finset_range_ite_eq (fun i ↦ s.z i - 1) dest (fun _ _ ↦ (1 : ℕ)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · simp
    omega
  · have hi0 : s.z i = 0 := by omega
    simp [hi0]

/-- One `D`-step FTQAC round: step `0` initializes `(upper, lower)` from `(⌈y/z⌉, ⌊y/z⌋)`, and
all `D` steps propagate `maxFloodStep` / `minFloodStep` together with balanced token routing. -/
def ftqacGraphRound {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ)
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) : FtqacGraphState V ι :=
  Nat.rec s (fun t acc ↦ ftqacGraphStep G (decide (t = 0)) acc (dest t)) D

/-- Zero-step identity for `Optimization.ftqacGraphRound`. -/
@[simp, grind =]
theorem ftqacGraphRound_zero {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) :
    ftqacGraphRound G 0 s dest = s := by
  rfl

/-- Step recurrence for `Optimization.ftqacGraphRound`. -/
theorem ftqacGraphRound_succ {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (t : ℕ)
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) :
    ftqacGraphRound G (t + 1) s dest =
      ftqacGraphStep G (decide (t = 0)) (ftqacGraphRound G t s dest) (dest t) := by
  rfl

/-- Multi-round FTQAC trajectory starting from `ftqacGraphInit ρ`. -/
def ftqacGraphRun {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ)
    (ρ : V → ι → ℤ) (dest : ℕ → ℕ → V → ℕ → V) : ℕ → FtqacGraphState V ι
  | 0 => ftqacGraphInit ρ
  | m + 1 => ftqacGraphRound G D (ftqacGraphRun G D ρ dest m) (dest m)

/-- Initial-round evaluation for `Optimization.ftqacGraphRun`. -/
@[simp, grind =]
theorem ftqacGraphRun_zero {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ)
    (ρ : V → ι → ℤ) (dest : ℕ → ℕ → V → ℕ → V) :
    ftqacGraphRun G D ρ dest 0 = ftqacGraphInit ρ := by
  rfl

/-- Round-step recurrence for `Optimization.ftqacGraphRun`. -/
theorem ftqacGraphRun_succ {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ)
    (ρ : V → ι → ℤ) (dest : ℕ → ℕ → V → ℕ → V) (m : ℕ) :
    ftqacGraphRun G D ρ dest (m + 1) =
      ftqacGraphRound G D (ftqacGraphRun G D ρ dest m) (dest m) := by
  rfl

/-- Mass, weight, and positive-weight preservation across a single `D`-step round. -/
theorem ftqacGraphRound_preserves {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ)
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) (hz1 : ∀ i, 1 ≤ s.z i) :
    (∀ r : ι, ∑ i : V, (ftqacGraphRound G D s dest).y i r = ∑ i : V, s.y i r) ∧
      (∑ i : V, (ftqacGraphRound G D s dest).z i = ∑ i : V, s.z i) ∧
      (∀ i : V, 1 ≤ (ftqacGraphRound G D s dest).z i) := by
  induction D with
  | zero => exact ⟨fun _ ↦ rfl, rfl, hz1⟩
  | succ t ih =>
    rcases ih with ⟨ihy, ihz, ih1⟩
    refine ⟨fun r ↦ ?_, ?_, fun i ↦ ?_⟩
    · rw [ftqacGraphRound_succ, ftqacGraphStep_sum_y, ihy r]
    · rw [ftqacGraphRound_succ, ftqacGraphStep_sum_z, ihz]
    · rw [ftqacGraphRound_succ]
      exact one_le_ftqacGraphStep_z G _ _ _ (ih1 i)

/-- Multi-round mass, weight, and positive-weight conservation for `ftqacGraphRun`. -/
theorem ftqacGraphRun_sum_conservation {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ)
    (ρ : V → ι → ℤ) (dest : ℕ → ℕ → V → ℕ → V) (m : ℕ) :
    (∀ r : ι, ∑ i : V, (ftqacGraphRun G D ρ dest m).y i r = 2 * ∑ i : V, ρ i r) ∧
      (∑ i : V, (ftqacGraphRun G D ρ dest m).z i = 2 * Fintype.card V) ∧
      (∀ i : V, 1 ≤ (ftqacGraphRun G D ρ dest m).z i) := by
  induction m with
  | zero =>
    refine ⟨fun r ↦ ?_, ?_, fun _ ↦ by simp⟩
    · simp [Finset.mul_sum]
    · simp [mul_comm]
  | succ m ih =>
    rcases ih with ⟨ihy, ihz, ih1⟩
    obtain ⟨hy_r, hz_r, h1_r⟩ :=
      ftqacGraphRound_preserves G D (ftqacGraphRun G D ρ dest m) (dest m) ih1
    refine ⟨fun r ↦ ?_, ?_, ?_⟩
    · rw [ftqacGraphRun_succ]
      exact (hy_r r).trans (ihy r)
    · rw [ftqacGraphRun_succ]
      exact hz_r.trans ihz
    · rw [ftqacGraphRun_succ]
      exact h1_r

private theorem ftqacGraphRound_upper_lower_iterate {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (t : ℕ)
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) :
    (ftqacGraphRound G (t + 1) s dest).upper =
      (fun j r' ↦ (G.maxFloodStep^[t + 1])
        (fun i ↦ -Int.fdiv (-s.y i r') (s.z i : ℤ)) j) ∧
    (ftqacGraphRound G (t + 1) s dest).lower =
      (fun j r' ↦ (G.minFloodStep^[t + 1])
        (fun i ↦ Int.fdiv (s.y i r') (s.z i : ℤ)) j) := by
  induction t with
  | zero =>
    constructor <;> ext j r' <;> simp [ftqacGraphRound_succ, ftqacGraphStep_def]
  | succ t ih =>
    rcases ih with ⟨ihu, ihl⟩
    constructor
    · ext j r'
      rw [ftqacGraphRound_succ, ftqacGraphStep_def]
      change G.maxFloodStep
        (fun i ↦ if decide (t + 1 = 0) then _ else (ftqacGraphRound G (t + 1) s dest).upper i r')
        j = (G.maxFloodStep^[t + 2]) (fun i ↦ -Int.fdiv (-s.y i r') (s.z i : ℤ)) j
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [ihu, Function.iterate_succ_apply']
    · ext j r'
      rw [ftqacGraphRound_succ, ftqacGraphStep_def]
      change G.minFloodStep
        (fun i ↦ if decide (t + 1 = 0) then _ else (ftqacGraphRound G (t + 1) s dest).lower i r')
        j = (G.minFloodStep^[t + 2]) (fun i ↦ Int.fdiv (s.y i r') (s.z i : ℤ)) j
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [ihl, Function.iterate_succ_apply']

/-- After any `D`-step round on a strongly connected digraph with diameter bound `D ≥ 1`, all
nodes hold identical `upper` and `lower` stopping bounds equal to the round-start global max of
`⌈y_j / z_j⌉` and global min of `⌊y_j / z_j⌋`, bracketing `∑ j, s.y j r`. -/
theorem ftqacGraphRound_bounds_consensus {V ι : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : ℕ → V → ℕ → V)
    (i : V) (r : ι) :
    let s' := ftqacGraphRound G D s dest
    s'.upper i r =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -Int.fdiv (-s.y j r) (s.z j : ℤ)) ∧
      s'.lower i r =
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ Int.fdiv (s.y j r) (s.z j : ℤ)) ∧
      (∑ j : V, s'.z j : ℤ) * s'.lower i r ≤ ∑ j : V, s'.y j r ∧
      ∑ j : V, s'.y j r ≤ (∑ j : V, s'.z j : ℤ) * s'.upper i r := by
  have hG' := hG
  rw [G.isStronglyConnectedWithin_def D] at hG'
  have hD1 : 1 ≤ D := hG'.2.1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D = k + 1 := ⟨D - 1, by omega⟩
  subst hk
  intro s'
  obtain ⟨ihu, ihl⟩ := ftqacGraphRound_upper_lower_iterate G k s dest
  have hu_eq :
      s'.upper i r =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -Int.fdiv (-s.y j r) (s.z j : ℤ)) := by
    rw [ihu]
    exact G.iterate_maxFloodStep_eq_sup' hG _ i
  have hl_eq :
      s'.lower i r =
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ Int.fdiv (s.y j r) (s.z j : ℤ)) := by
    rw [ihl]
    exact G.iterate_minFloodStep_eq_inf' hG _ i
  obtain ⟨hy_eq, hz_eq, _⟩ := ftqacGraphRound_preserves G (k + 1) s dest hz1
  refine ⟨hu_eq, hl_eq, ?_, ?_⟩
  · dsimp only [s']
    rw [hy_eq r, ← Nat.cast_sum, hz_eq, Nat.cast_sum, hl_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hzj : (0 : ℤ) < (s.z j : ℤ) := by positivity [hz1 j]
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Int.fdiv (s.y u r) (s.z u : ℤ)) ≤
          Int.fdiv (s.y j r) (s.z j : ℤ) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    have hmul1 :
        (s.z j : ℤ) *
            Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Int.fdiv (s.y u r) (s.z u : ℤ)) ≤
          (s.z j : ℤ) * Int.fdiv (s.y j r) (s.z j : ℤ) :=
      mul_le_mul_of_nonneg_left hinf hzj.le
    have hmul2 : (s.z j : ℤ) * Int.fdiv (s.y j r) (s.z j : ℤ) ≤ s.y j r := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hzj.le]
      exact Int.mul_ediv_self_le hzj.ne'
    exact hmul1.trans hmul2
  · dsimp only [s']
    rw [hy_eq r, ← Nat.cast_sum, hz_eq, Nat.cast_sum, hu_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hzj : (0 : ℤ) < (s.z j : ℤ) := by positivity [hz1 j]
    have hsup :
        -Int.fdiv (-s.y j r) (s.z j : ℤ) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun u ↦ -Int.fdiv (-s.y u r) (s.z u : ℤ)) :=
      Finset.le_sup' (fun u ↦ -Int.fdiv (-s.y u r) (s.z u : ℤ)) (Finset.mem_univ j)
    have hmul1 :
        (s.z j : ℤ) * (-Int.fdiv (-s.y j r) (s.z j : ℤ)) ≤
          (s.z j : ℤ) *
            Finset.univ.sup' Finset.univ_nonempty (fun u ↦ -Int.fdiv (-s.y u r) (s.z u : ℤ)) :=
      mul_le_mul_of_nonneg_left hsup hzj.le
    have hmul2 : s.y j r ≤ (s.z j : ℤ) * (-Int.fdiv (-s.y j r) (s.z j : ℤ)) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hzj.le]
      have hneg := Int.mul_ediv_self_le (x := -s.y j r) hzj.ne'
      linarith
    exact hmul2.trans hmul1

/-- Stopping-criterion accuracy for FTQAC: if total mass equals `2 * ∑ i, ⌊zVec i r / Δ⌋` and
integer bounds `m ≤ M` with `M - m ≤ 1` bracket the total mass within `[2 * |V| * m, 2 * |V| * M]`,
then the scaled lower bound `(m : ℝ) * Δ` lies in `[0, Δ]` below the quantized empirical average
`((1 : ℝ) / |V|) * ∑ i, Δ * ⌊zVec i r / Δ⌋`. -/
theorem ftqac_stop_accuracy {V ι : Type*} [Fintype V] [Nonempty V]
    {Δ : ℝ} (hΔ : 0 < Δ) (y : V → ι → ℤ) (zVec : V → ι → ℝ) (m M : ℤ) (r : ι)
    (hy : (∑ i : V, y i r : ℝ) = 2 * ∑ i : V, (Int.floor (zVec i r / Δ) : ℝ))
    (hm : 2 * (Fintype.card V : ℤ) * m ≤ ∑ i : V, y i r)
    (hM : ∑ i : V, y i r ≤ 2 * (Fintype.card V : ℤ) * M)
    (hMm : M - m ≤ 1) :
    0 ≤ ((1 : ℝ) / Fintype.card V) * ∑ i : V, (Δ * (Int.floor (zVec i r / Δ) : ℝ)) -
        (m : ℝ) * Δ ∧
      ((1 : ℝ) / Fintype.card V) * ∑ i : V, (Δ * (Int.floor (zVec i r / Δ) : ℝ)) -
        (m : ℝ) * Δ ≤ Δ := by
  set n : ℝ := (Fintype.card V : ℝ)
  set S : ℝ := ∑ i : V, (Int.floor (zVec i r / Δ) : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hmR : 2 * n * (m : ℝ) ≤ 2 * S := by
    have hcast : ((2 * (Fintype.card V : ℤ) * m : ℤ) : ℝ) ≤ ((∑ i : V, y i r : ℤ) : ℝ) :=
      Int.cast_le.2 hm
    push_cast at hcast
    linarith
  have hMR : 2 * S ≤ 2 * n * (M : ℝ) := by
    have hcast : ((∑ i : V, y i r : ℤ) : ℝ) ≤ ((2 * (Fintype.card V : ℤ) * M : ℤ) : ℝ) :=
      Int.cast_le.2 hM
    push_cast at hcast
    linarith
  have hMmR : (M : ℝ) ≤ (m : ℝ) + 1 := by
    have : (M : ℝ) - (m : ℝ) ≤ 1 := by exact_mod_cast hMm
    linarith
  have hlow : n * (m : ℝ) ≤ S := by linarith
  have hhigh : S ≤ n * (m : ℝ) + n := by
    have hMn : n * (M : ℝ) ≤ n * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hMmR hn.le
    linarith
  have hsum : (∑ i : V, Δ * (Int.floor (zVec i r / Δ) : ℝ)) = Δ * S := by
    rw [← Finset.mul_sum]
  have hid : ((1 : ℝ) / n) * (Δ * S) - (m : ℝ) * Δ = Δ * ((S - n * (m : ℝ)) / n) := by
    field_simp [hn.ne']
  rw [hsum, hid]
  constructor
  · exact mul_nonneg hΔ.le (div_nonneg (sub_nonneg.2 hlow) hn.le)
  · have hdiv : (S - n * (m : ℝ)) / n ≤ 1 := (div_le_one hn).2 (by linarith)
    calc
      Δ * ((S - n * (m : ℝ)) / n) ≤ Δ * 1 := mul_le_mul_of_nonneg_left hdiv hΔ.le
      _ = Δ := mul_one Δ

/-- Whenever a graph-based FTQAC run satisfies the stopping condition `upper i₀ r - lower i₀ r ≤ 1`
at round `m + 1`, all nodes agree on the exact same quantized consensus vector
`x i = (lower i ·) * Δ`, which lies in `[0, Δ]` below the quantized empirical average and within
Euclidean distance `2 * √|ι| * Δ` of the unquantized empirical average. -/
theorem ftqacGraphRun_stopping_consensus_and_accuracy
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {Δ : ℝ} (hΔ : 0 < Δ) (zVec : V → EuclideanSpace ℝ ι)
    (dest : ℕ → ℕ → V → ℕ → V) (m : ℕ)
    (hstop : ∃ i₀ : V, ∀ r : ι,
      (ftqacGraphRun G D (fun j r ↦ Int.floor (zVec j r / Δ)) dest (m + 1)).upper i₀ r -
        (ftqacGraphRun G D (fun j r ↦ Int.floor (zVec j r / Δ)) dest (m + 1)).lower i₀ r ≤ 1) :
    let ρ : V → ι → ℤ := fun j r ↦ Int.floor (zVec j r / Δ)
    let s := ftqacGraphRun G D ρ dest (m + 1)
    let x : V → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (fun r ↦ (s.lower i r : ℝ) * Δ)
    (∀ i j : V, x i = x j) ∧
      (∀ (i : V) (r : ι),
        0 ≤ ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) - x i r ∧
          ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) - x i r ≤ Δ) ∧
      (∀ i : V,
        ‖x i - ((1 : ℝ) / Fintype.card V) • ∑ j : V, zVec j‖ ≤
          2 * Real.sqrt (Fintype.card ι) * Δ) := by
  intro ρ s x
  rcases hstop with ⟨i₀, hi₀⟩
  have hcons_prev := ftqacGraphRun_sum_conservation G D ρ dest m
  have hcons_curr := ftqacGraphRun_sum_conservation G D ρ dest (m + 1)
  have hbounds := fun i r ↦
    ftqacGraphRound_bounds_consensus G hG (ftqacGraphRun G D ρ dest m) hcons_prev.2.2 (dest m) i r
  have hsame : ∀ i j : V, x i = x j := by
    intro i j
    ext r
    simp only [x]
    dsimp only [s]
    rw [ftqacGraphRun_succ, (hbounds i r).2.1, (hbounds j r).2.1]
  have hacc_all : ∀ (i : V) (r : ι),
      0 ≤ ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) - x i r ∧
        ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) - x i r ≤ Δ := by
    intro i r
    have hu_eq : s.upper i r = s.upper i₀ r := by
      dsimp only [s]
      rw [ftqacGraphRun_succ, (hbounds i r).1, (hbounds i₀ r).1]
    have hl_eq : s.lower i r = s.lower i₀ r := by
      dsimp only [s]
      rw [ftqacGraphRun_succ, (hbounds i r).2.1, (hbounds i₀ r).2.1]
    have hMm : s.upper i r - s.lower i r ≤ 1 := by
      rw [hu_eq, hl_eq]
      exact hi₀ r
    have hm_le : 2 * (Fintype.card V : ℤ) * s.lower i r ≤ ∑ j : V, s.y j r := by
      have h1 := (hbounds i r).2.2.1
      rw [← ftqacGraphRun_succ] at h1
      have hz2 : (∑ j : V, s.z j : ℤ) = 2 * (Fintype.card V : ℤ) := by
        exact_mod_cast hcons_curr.2.1
      rwa [hz2] at h1
    have hM_le : ∑ j : V, s.y j r ≤ 2 * (Fintype.card V : ℤ) * s.upper i r := by
      have h1 := (hbounds i r).2.2.2
      rw [← ftqacGraphRun_succ] at h1
      have hz2 : (∑ j : V, s.z j : ℤ) = 2 * (Fintype.card V : ℤ) := by
        exact_mod_cast hcons_curr.2.1
      rwa [hz2] at h1
    have hy_real :
        (∑ j : V, s.y j r : ℝ) = 2 * ∑ j : V, (Int.floor (zVec j r / Δ) : ℝ) := by
      have hy_int := hcons_curr.1 r
      have hy_cast : ((∑ j : V, s.y j r : ℤ) : ℝ) = ((2 * ∑ j : V, ρ j r : ℤ) : ℝ) :=
        Int.cast_inj.2 hy_int
      push_cast [ρ] at hy_cast
      exact hy_cast
    have hstop_acc := ftqac_stop_accuracy hΔ s.y (fun j r' ↦ zVec j r')
      (s.lower i r) (s.upper i r) r hy_real hm_le hM_le hMm
    have hmq :
        (∑ j : V, midTreadQuant Δ (zVec j r)) =
          ∑ j : V, Δ * (Int.floor (zVec j r / Δ) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [midTreadQuant_def]
    rw [hmq]
    exact hstop_acc
  refine ⟨hsame, hacc_all, fun i ↦ ?_⟩
  set qAvg : EuclideanSpace ℝ ι :=
    ((1 : ℝ) / Fintype.card V) • ∑ j : V, midTreadQuantVec Δ (zVec j)
  set err : EuclideanSpace ℝ ι := qAvg - x i
  have hx_eq : x i = qAvg - err := by simp [err]
  have herr : ∀ r : ι, |err r| ≤ Δ := by
    intro r
    have hq_coord :
        qAvg r = ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) := by
      simp [qAvg, PiLp.smul_apply, smul_eq_mul, midTreadQuantVec_apply]
    have hacc_r := hacc_all i r
    have herr_r : err r = qAvg r - x i r := rfl
    rw [herr_r, hq_coord]
    exact abs_le.2 ⟨by linarith, hacc_r.2⟩
  exact norm_perturbed_finset_avg_midTreadQuantVec_sub_le hΔ zVec (x i) err hx_eq herr

/-- Concrete witness on the asymmetric directed $3$-cycle `Digraph.directedThreeCycle` ($D = 2$)
showing one-round stopping consensus and conservation for quantized inputs `ρ = (1, 2, 2)`. -/
theorem ftqacGraphRun_directedThreeCycle_witness :
    let ρ : Fin 3 → Fin 1 → ℤ := ![fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 2]
    let dest : ℕ → ℕ → Fin 3 → ℕ → Fin 3 := fun _ _ i _ ↦ i + 1
    let s₁ := ftqacGraphRun Digraph.directedThreeCycle 2 ρ dest 1
    (∑ i : Fin 3, s₁.y i 0 = 10) ∧
      (∑ i : Fin 3, s₁.z i = 6) ∧
      (∀ i : Fin 3, s₁.upper i 0 - s₁.lower i 0 ≤ 1) := by
  intro ρ dest s₁
  obtain ⟨hy, hz, _⟩ := ftqacGraphRun_sum_conservation Digraph.directedThreeCycle 2 ρ dest 1
  refine ⟨?_, ?_, ?_⟩
  · rw [hy 0]
    decide
  · rw [hz]
    decide
  · intro i
    have hb := ftqacGraphRound_bounds_consensus Digraph.directedThreeCycle
      Digraph.isStronglyConnectedWithin_directedThreeCycle (ftqacGraphInit ρ)
      (fun _ ↦ by simp) (dest 0) i 0
    have hs₁ : s₁ = ftqacGraphRound Digraph.directedThreeCycle 2 (ftqacGraphInit ρ) (dest 0) :=
      rfl
    rw [hs₁, hb.1, hb.2.1]
    decide

end FtqacGraphProtocol

end Optimization

end
